"""
构建开源发布级 Hugging Face 数据集（BSD-Lean：3 个标准 Config + 模块级防泄漏划分 + 100% 重构校验）

产出于 release_hf/ 目录：
  1. data/exercises/{train,validation,test}-00000-of-00001.parquet  (默认 Config: Riemann-8K 风格多题型练习)
  2. data/theorems/{train,validation,test}-00000-of-00001.parquet   (精选父定理语料库)
  3. data/benchmark/test-00000-of-00001.parquet                     (BSD-Bench-500 零污染纯 Mathlib 评测集)
  4. release_stats.json                                             (精确统计数据，供生成 Dataset Card 与核验)
"""
from __future__ import annotations

import hashlib
import json
import random
import re
from collections import Counter, defaultdict
from pathlib import Path

import pandas as pd

SOURCE_REPO = "https://github.com/openai/math"
SOURCE_COMMIT = "0364b3e06d1c3b91010358658966a9ae79491f15"
LEAN_TOOLCHAIN = "leanprover/lean4:v4.34.1"
LICENSE_NAME = "Apache-2.0"

MODIFIERS = ("public", "private", "protected", "noncomputable", "partial", "unsafe", "nonrec",
             "scoped", "local", "meta")
OPEN_BR = "([{⟨⦃"
CLOSE_BR = ")]}⟩⦄"
CONT_LINE_PREFIXES = ("|", "·", "<;>", "where", "with", ")", "}", "]", "⟩", "⦄", "--", "/-", "else", "then")

SYSTEM_PROMPTS = {
    "whole_proof": (
        "You are an expert Lean 4 formal mathematician. Given the Lean 4 header context and a theorem "
        "statement ending with `sorry`, provide a complete, rigorous, kernel-verifiable Lean 4 tactic proof."
    ),
    "continuation": (
        "You are an expert Lean 4 formal mathematician. Given a Lean 4 theorem and an unfinished proof prefix, "
        "write the exact remaining tactic steps (replacing `sorry`) to complete the proof."
    ),
    "bridge": (
        "You are an expert Lean 4 formal mathematician. Given a Lean 4 theorem with its opening proof steps "
        "and closing argument, synthesize and prove the missing intermediate lemma (`have ... := by ...`) "
        "at the `/- ?BRIDGE -/` placeholder so that the entire proof compiles."
    ),
    "hinted_proof": (
        "You are an expert Lean 4 formal mathematician. Given a Lean 4 theorem statement along with mathematical "
        "notes and key intermediate subgoal hints, provide a complete, kernel-verifiable Lean 4 tactic proof."
    ),
}


def find_assign_raw(text: str) -> int:
    """在保留原始注释与缩进的源码中定位顶层 ':='（括号深度 0、非注释、非字符串）。"""
    depth_br = 0
    depth_blk = 0
    in_str = False
    i, n = 0, len(text)
    while i < n:
        if depth_blk == 0 and not in_str and text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j + 1
            continue
        if not in_str and text.startswith("/-", i):
            depth_blk += 1
            i += 2
            continue
        if depth_blk > 0 and text.startswith("-/", i):
            depth_blk -= 1
            i += 2
            continue
        if depth_blk == 0:
            c = text[i]
            if in_str:
                if c == "\\":
                    i += 2
                    continue
                if c == '"':
                    in_str = False
            else:
                if c == '"':
                    in_str = True
                elif c in OPEN_BR:
                    depth_br += 1
                elif c in CLOSE_BR:
                    depth_br = max(0, depth_br - 1)
                elif depth_br == 0 and text.startswith(":=", i):
                    return i
        i += 1
    return -1


def clean_docstring(doc: str | None) -> str:
    if not doc:
        return ""
    s = doc.strip()
    if s.startswith("/--"):
        s = s[3:]
    if s.endswith("-/"):
        s = s[:-2]
    lines = [ln.strip() for ln in s.strip().splitlines()]
    return "\n".join(lines).strip()


def extract_file_imports(lean_root: Path, rel_file: str, cache: dict[str, list[str]]) -> list[str]:
    if rel_file in cache:
        return cache[rel_file]
    p = lean_root / rel_file
    imps = []
    if p.exists():
        for ln in p.read_text(encoding="utf-8", errors="replace").splitlines()[:120]:
            s = ln.strip()
            if s.startswith("import ") or s.startswith("public import ") or s.startswith("meta import "):
                imps.append(s.split()[-1])
            elif imps and s and not s.startswith(("--", "/-", "module")):
                if not ("import " in s):
                    break
    cache[rel_file] = imps
    return imps


def build_header(rec: dict, imports: list[str]) -> str:
    parts = []
    if imports:
        parts.extend(f"import {m}" for m in imports)
    else:
        parts.append("import Mathlib")
    parts.append("")
    for opt in rec.get("file_opts") or []:
        if opt not in parts:
            parts.append(opt)
    parts.append("noncomputable section")
    for ctx in rec.get("context") or []:
        parts.append(ctx)
    for pre in rec.get("prefix") or []:
        parts.append(pre)
    return "\n".join(parts).strip()


def split_decl_and_proof(source: str) -> tuple[str, str, list[str], int] | None:
    """
    将原始 theorem/lemma 源码切分为：
      decl_head: `theorem foo ... : Prop`（不含 `:=`）
      formal_proof: `by\n  ...`
      body_lines: `by` 内部的各行（保持原始缩进）
      base_indent: 首条实际 tactic 行的缩进空格数
    """
    pos = find_assign_raw(source)
    if pos < 0:
        return None
    decl_head = source[:pos].rstrip()
    rhs = source[pos + 2:].strip()
    if not rhs.startswith("by"):
        return None
    after_by = rhs[2:]
    if after_by and not after_by[0].isspace():
        return None
    raw_lines = rhs.splitlines()
    if len(raw_lines) == 1:
        # 单行 `by tac`
        inline_tac = raw_lines[0][2:].strip()
        if not inline_tac:
            return None
        body_lines = ["  " + inline_tac]
        formal_proof = "by\n" + body_lines[0]
        return decl_head, formal_proof, body_lines, 2

    # 第一行可能是 `by` 或 `by first_tac`
    first_rest = raw_lines[0][2:].strip()
    body_lines = []
    if first_rest and not first_rest.startswith("--"):
        body_lines.append("  " + first_rest)
    body_lines.extend(raw_lines[1:])

    # 计算基准缩进
    indents = [
        len(ln) - len(ln.lstrip(" "))
        for ln in body_lines
        if ln.strip() and not ln.strip().startswith("--")
    ]
    if not indents:
        return None
    base_indent = min(indents)
    if base_indent < 1:
        return None
    formal_proof = "by\n" + "\n".join(body_lines)
    return decl_head, formal_proof, body_lines, base_indent


def find_top_level_steps(body_lines: list[str], base_indent: int) -> list[int]:
    """
    识别 `body_lines` 中处于顶层 tactic 序列起点（indent == base_indent 且括号/注释深度为 0）的行索引。
    """
    starts = []
    br_depth = 0
    blk_depth = 0
    prev_ended_open = False
    for idx, ln in enumerate(body_lines):
        stripped = ln.strip()
        indent = len(ln) - len(ln.lstrip(" "))
        if (
            blk_depth == 0
            and br_depth == 0
            and not prev_ended_open
            and stripped
            and indent == base_indent
            and not stripped.startswith(CONT_LINE_PREFIXES)
        ):
            starts.append(idx)

        # 更新括号与块注释深度
        i, n = 0, len(ln)
        in_str = False
        line_clean_end = ""
        while i < n:
            if blk_depth == 0 and not in_str and ln.startswith("--", i):
                break
            if not in_str and ln.startswith("/-", i):
                blk_depth += 1
                i += 2
                continue
            if blk_depth > 0 and ln.startswith("-/", i):
                blk_depth -= 1
                i += 2
                continue
            if blk_depth == 0:
                c = ln[i]
                if in_str:
                    if c == "\\":
                        i += 2
                        continue
                    if c == '"':
                        in_str = False
                else:
                    if c == '"':
                        in_str = True
                    elif c in OPEN_BR:
                        br_depth += 1
                    elif c in CLOSE_BR:
                        br_depth = max(0, br_depth - 1)
                    if not c.isspace():
                        line_clean_end = (line_clean_end + c)[-6:]
            i += 1
        if stripped and not stripped.startswith("--"):
            prev_ended_open = line_clean_end.endswith((":=", "=>", "<;>", "with", "do", "in", "←", ","))
    return starts


def extract_have_blocks(body_lines: list[str], step_indices: list[int], base_indent: int) -> list[dict]:
    """
    提取顶层多行 `have <sig> := by ...` 子证明块（用于 Bridge 桥接题与 Hinted 提示提取）。
    """
    blocks = []
    for k, start_idx in enumerate(step_indices):
        end_idx = step_indices[k + 1] if k + 1 < len(step_indices) else len(body_lines)
        block_lines = body_lines[start_idx:end_idx]
        # 去掉尾部空行
        while block_lines and not block_lines[-1].strip():
            block_lines.pop()
            end_idx -= 1
        if len(block_lines) < 3:
            continue
        first = block_lines[0].strip()
        if not (first.startswith("have ") or first.startswith("haveI ")):
            continue
        block_text = "\n".join(block_lines)
        pos = find_assign_raw(block_text)
        if pos < 0:
            continue
        sig_part = block_text[:pos].strip()
        rhs_part = block_text[pos + 2:].strip()
        if ":" not in sig_part or not rhs_part.startswith("by"):
            continue
        blocks.append({
            "start_idx": start_idx,
            "end_idx": end_idx,
            "sig": re.sub(r"\s+", " ", sig_part),
            "block_text": block_text,
            "n_lines": len(block_lines),
        })
    return blocks


def difficulty_band(proof_lines: int) -> str:
    if proof_lines <= 20:
        return "medium"
    if proof_lines <= 45:
        return "hard"
    return "challenge"


def make_id(prefix: str, key: str) -> str:
    return f"{prefix}_{hashlib.sha1(key.encode('utf-8')).hexdigest()[:12]}"


def main():
    random.seed(20261230)
    lean_root = Path("openai-math/lean")
    in_dir = Path("bsd_mining/out")
    out_dir = Path("release_hf")
    for sub in ("data/exercises", "data/theorems", "data/benchmark"):
        (out_dir / sub).mkdir(parents=True, exist_ok=True)

    gold = [json.loads(l) for l in open(in_dir / "candidates_gold.jsonl", encoding="utf-8")]
    silver = [json.loads(l) for l in open(in_dir / "candidates_silver.jsonl", encoding="utf-8")]
    print(f"[load] raw Gold={len(gold)}, raw Silver={len(silver)}")

    # 1. 严格筛选高纯度战术证明（排除非 tactic 管道拼接、重度私有宏、过短/超长、超宽陈述）
    def is_clean(r: dict, is_gold: bool) -> bool:
        if not r["is_tactic"] or r["uses_sorry"] or r["is_trivial"] or r["is_wrapper"]:
            return False
        if "@_root_.OAI." in r["source"]:
            return False
        if not (6 <= r["proof_lines"] <= 350):
            return False
        if r["statement_chars"] > 3000:
            return False
        if r["custom_tactic_ratio"] > 0.20:
            return False
        if not is_gold:
            if r["score"] < 45.5 or r["grounding"] < 0.42:
                return False
        return True

    clean_pool = []
    for r in gold:
        if is_clean(r, True):
            clean_pool.append(r)
    for r in silver:
        if is_clean(r, False):
            clean_pool.append(r)

    # 按质量分排序（同分优先 pure_mathlib_ready 与高接地度），单文件限额 12 条保证全库广度
    fam_boost = {"StrongBSD_Q": 3.0, "WeakBSD_Q": 1.0, "NumberFieldBSD_AV": 0.0}
    clean_pool.sort(key=lambda r: -(
        (1000.0 if r["tier"] == "Gold" else 0.0)
        + r["score"]
        + fam_boost.get(r["family"], 0.0)
        + (1.5 if r["pure_mathlib_ready"] else 0.0)
        + r["grounding"]
    ))

    MAX_PER_FILE = 12
    file_counts = Counter()
    seen_names = set()
    seen_stmts = set()
    curated_raw = []
    for r in clean_pool:
        stmt_norm = re.sub(r"\s+", " ", r["statement"]).strip()
        key_name = (r["module"], r["full_name"])
        if key_name in seen_names or stmt_norm in seen_stmts:
            continue
        if file_counts[r["file"]] >= MAX_PER_FILE:
            continue
        parsed = split_decl_and_proof(r["source"])
        if parsed is None:
            continue
        seen_names.add(key_name)
        seen_stmts.add(stmt_norm)
        file_counts[r["file"]] += 1
        r["_parsed"] = parsed
        curated_raw.append(r)

    print(f"[filter] strictly curated tactic theorems: {len(curated_raw)} across {len(file_counts)} files")

    # 2. 模块级严格隔离划分（Benchmark/Test 500 题模块 -> Validation 模块 -> Train 模块）
    by_module: dict[str, list[dict]] = defaultdict(list)
    for r in curated_raw:
        by_module[r["module"]].append(r)

    # 挑选 BSD-Bench-500 候选模块：必须含 pure_mathlib_ready + Gold + 0 自定义 tactic + 6..180 行
    bench_eligible_mods = []
    for mod, items in by_module.items():
        elig = [
            r for r in items
            if r["tier"] == "Gold"
            and r["pure_mathlib_ready"]
            and r["custom_tactic_ratio"] == 0.0
            and 6 <= r["proof_lines"] <= 180
        ]
        if elig:
            # 优先小模块（避免划走超大模块损失过多 train 样本）且兼顾高分
            elig.sort(key=lambda x: -x["score"])
            bench_eligible_mods.append((mod, elig, len(items)))

    # 让 StrongBSD_Q 和 WeakBSD_Q 优先入选评测集，确保三条主线都有充分代表
    fam_order = {"StrongBSD_Q": 0, "WeakBSD_Q": 1, "NumberFieldBSD_AV": 2}
    bench_eligible_mods.sort(key=lambda x: (fam_order.get(x[1][0]["family"], 2), x[2] > 6, -x[1][0]["score"]))

    test_modules = set()
    benchmark_items = []
    comp_bench_cnt = Counter()
    # 第一轮：单组件限额保证覆盖面，单模块最多取 2 题进入 BSD-Bench-500
    for mod, elig, total_in_mod in bench_eligible_mods:
        if len(benchmark_items) >= 500:
            break
        comp = elig[0]["component"]
        if elig[0]["family"] == "NumberFieldBSD_AV" and comp_bench_cnt[comp] >= 180:
            continue
        take = elig[:2]
        if len(benchmark_items) + len(take) > 500:
            take = take[:500 - len(benchmark_items)]
        test_modules.add(mod)
        benchmark_items.extend(take)
        comp_bench_cnt[comp] += len(take)

    # 若不足 500，第二轮放开组件限额补齐
    if len(benchmark_items) < 500:
        for mod, elig, _ in bench_eligible_mods:
            if len(benchmark_items) >= 500:
                break
            if mod in test_modules:
                continue
            take = elig[:2]
            if len(benchmark_items) + len(take) > 500:
                take = take[:500 - len(benchmark_items)]
            test_modules.add(mod)
            benchmark_items.extend(take)

    bench_keys = {(r["module"], r["full_name"], r["decl_line"]) for r in benchmark_items}

    # 其余模块按固定哈希切分 validation (~5%) 与 train (~95%)，保证 100% 模块级零重叠
    remaining_mods = sorted(m for m in by_module if m not in test_modules)
    val_modules = set()
    val_count = 0
    target_val = max(450, int(len(curated_raw) * 0.05))
    rng_mods = list(remaining_mods)
    random.shuffle(rng_mods)
    for m in rng_mods:
        if val_count >= target_val:
            break
        if len(by_module[m]) <= 6:
            val_modules.add(m)
            val_count += len(by_module[m])
    train_modules = set(remaining_mods) - val_modules

    assert not (train_modules & val_modules)
    assert not (train_modules & test_modules)
    assert not (val_modules & test_modules)

    # 3. 构造 `theorems`、`benchmark` 与 `exercises` 三张规范表
    import_cache: dict[str, list[str]] = {}
    theorems_by_split = {"train": [], "validation": [], "test": []}
    exercises_by_split = {"train": [], "validation": [], "test": []}
    benchmark_rows = []
    recon_verified = 0

    for r in curated_raw:
        mod = r["module"]
        split = "test" if mod in test_modules else ("validation" if mod in val_modules else "train")
        decl_head, formal_proof, body_lines, base_indent = r["_parsed"]
        imports = extract_file_imports(lean_root, r["file"], import_cache)
        header = build_header(r, imports)
        doc_clean = clean_docstring(r.get("doc"))
        pad = " " * base_indent

        formal_statement = f"{decl_head} := by\n{pad}sorry"
        full_decl = f"{r['doc']}\n{r['source']}" if r.get("doc") else r["source"]
        thm_id = make_id("thm", f"{r['file']}:{r['decl_line']}:{r['full_name']}")
        diff = difficulty_band(r["proof_lines"])

        steps = find_top_level_steps(body_lines, base_indent)
        have_blocks = extract_have_blocks(body_lines, steps, base_indent)

        thm_row = {
            "theorem_id": thm_id,
            "split": split,
            "full_name": r["full_name"],
            "name": r["name"] or "",
            "kind": r["kind"],
            "tier": r["tier"],
            "quality_score": float(r["score"]),
            "difficulty": diff,
            "family": r["family"],
            "component": r["component"],
            "module": mod,
            "file_path": r["file"],
            "line_start": int(r["line_start"]),
            "line_end": int(r["line_end"]),
            "imports": imports,
            "header": header,
            "informal_doc": doc_clean,
            "formal_statement": formal_statement,
            "formal_proof": formal_proof,
            "full_declaration": full_decl,
            "proof_lines": int(r["proof_lines"]),
            "n_have": int(r["n_have"]),
            "n_obtain": int(r["n_obtain"]),
            "n_suffices": int(r["n_suffices"]),
            "n_calc": int(r["n_calc"]),
            "n_cases": int(r["n_cases"]),
            "mathlib_grounding": float(r["grounding"]),
            "refcount": int(r["refcount"]),
            "custom_tactic_ratio": float(r["custom_tactic_ratio"]),
            "pure_mathlib_ready": bool(r["pure_mathlib_ready"]),
            "is_benchmark_500": (mod, r["full_name"], r["decl_line"]) in bench_keys,
            "source_repo": SOURCE_REPO,
            "source_commit": SOURCE_COMMIT,
            "lean_toolchain": LEAN_TOOLCHAIN,
            "license": LICENSE_NAME,
        }
        theorems_by_split[split].append(thm_row)

        if thm_row["is_benchmark_500"]:
            benchmark_rows.append({
                "benchmark_id": make_id("bench", thm_id),
                "theorem_id": thm_id,
                "full_name": r["full_name"],
                "difficulty": diff,
                "quality_score": float(r["score"]),
                "family": r["family"],
                "component": r["component"],
                "module": mod,
                "file_path": r["file"],
                "line_start": int(r["line_start"]),
                "line_end": int(r["line_end"]),
                "imports": imports,
                "header": header,
                "informal_doc": doc_clean,
                "formal_statement": formal_statement,
                "reference_proof": formal_proof,
                "proof_lines": int(r["proof_lines"]),
                "mathlib_grounding": float(r["grounding"]),
                "source_repo": SOURCE_REPO,
                "source_commit": SOURCE_COMMIT,
                "lean_toolchain": LEAN_TOOLCHAIN,
                "license": LICENSE_NAME,
            })

        # ---- 构造多题型练习 (Exercises) ----
        canonical_full = f"{decl_head} := {formal_proof}"

        def add_exercise(task_type: str, tag_suffix: str, problem_code: str,
                         placeholder: str, solution: str, hint_text: str):
            nonlocal recon_verified
            reconstructed = problem_code.replace(placeholder, solution, 1)
            assert reconstructed == canonical_full, f"Reconstruction mismatch in {thm_id} ({task_type})"
            recon_verified += 1
            ex_id = make_id("ex", f"{thm_id}:{task_type}:{tag_suffix}")
            user_parts = [f"### Task: `{task_type}`"]
            if hint_text:
                user_parts.append(f"### Mathematical Notes & Strategic Hints\n{hint_text}")
            user_parts.append(f"### Lean 4 Context Header\n```lean4\n{header}\n```")
            user_parts.append(f"### Problem\nComplete the placeholder `{placeholder}` in:\n```lean4\n{problem_code}\n```")
            user_prompt = "\n\n".join(user_parts)
            assistant_reply = f"```lean4\n{solution}\n```"
            exercises_by_split[split].append({
                "exercise_id": ex_id,
                "theorem_id": thm_id,
                "split": split,
                "task_type": task_type,
                "tier": r["tier"],
                "difficulty": diff,
                "quality_score": float(r["score"]),
                "family": r["family"],
                "component": r["component"],
                "module": mod,
                "file_path": r["file"],
                "line_start": int(r["line_start"]),
                "line_end": int(r["line_end"]),
                "pure_mathlib_ready": bool(r["pure_mathlib_ready"]),
                "mathlib_grounding": float(r["grounding"]),
                "header": header,
                "hint": hint_text,
                "placeholder": placeholder,
                "problem_code": problem_code,
                "reference_solution": solution,
                "messages": [
                    {"role": "system", "content": SYSTEM_PROMPTS[task_type]},
                    {"role": "user", "content": user_prompt},
                    {"role": "assistant", "content": assistant_reply},
                ],
                "source_repo": SOURCE_REPO,
                "source_commit": SOURCE_COMMIT,
                "lean_toolchain": LEAN_TOOLCHAIN,
                "license": LICENSE_NAME,
            })

        # (A) whole_proof：100% 收录
        whole_placeholder = f"{pad}sorry"
        whole_problem = f"{decl_head} := by\n{whole_placeholder}"
        whole_sol = "\n".join(body_lines)
        add_exercise("whole_proof", "0", whole_problem, whole_placeholder, whole_sol, "")

        # (B) continuation：顶层步骤 >= 3 且总行数 >= 8，取最接近 50% 行数位置的切分点
        if len(steps) >= 3 and len(body_lines) >= 8:
            mid = len(body_lines) * 0.5
            cand_cuts = [idx for idx in steps[1:] if 3 <= idx <= len(body_lines) - 3]
            if cand_cuts:
                cut = min(cand_cuts, key=lambda idx: abs(idx - mid))
                prefix_block = "\n".join(body_lines[:cut])
                rem_block = "\n".join(body_lines[cut:])
                cont_ph = f"{pad}sorry -- ?CONTINUATION"
                cont_prob = f"{decl_head} := by\n{prefix_block}\n{cont_ph}"
                add_exercise("continuation", str(cut), cont_prob, cont_ph, rem_block, doc_clean)

        # (C) bridge：存在带显式类型签名的多行顶层 `have` 块，且后面还有至少 2 行收尾推理
        valid_bridges = [
            hb for hb in have_blocks
            if hb["end_idx"] <= len(body_lines) - 2
        ]
        if valid_bridges:
            # 选最核心（行数最多，适度上限 60 行）的中间引理块做桥接练习
            valid_bridges.sort(key=lambda hb: (hb["n_lines"] <= 60, hb["n_lines"]), reverse=True)
            hb = valid_bridges[0]
            pre_lines = body_lines[:hb["start_idx"]]
            post_lines = body_lines[hb["end_idx"]:]
            bridge_ph = f"{pad}/- ?BRIDGE: synthesize and prove intermediate lemma -/"
            parts_b = [f"{decl_head} := by"]
            if pre_lines:
                parts_b.append("\n".join(pre_lines))
            parts_b.append(bridge_ph)
            parts_b.append("\n".join(post_lines))
            bridge_prob = "\n".join(parts_b)
            add_exercise("bridge", str(hb["start_idx"]), bridge_prob, bridge_ph, hb["block_text"], doc_clean)

        # (D) hinted_proof：含有作者文档注释，或含有 >= 2 个显式类型中间引理签名
        if doc_clean or len(have_blocks) >= 2:
            hint_lines = []
            if doc_clean:
                hint_lines.append(f"Author note: {doc_clean}")
            if have_blocks:
                sigs = [f"- `{hb['sig']}`" for hb in have_blocks[:5]]
                hint_lines.append("Suggested intermediate subgoals:\n" + "\n".join(sigs))
            hint_str = "\n\n".join(hint_lines)
            hint_ph = f"{pad}sorry -- ?HINTED_PROOF"
            hint_prob = f"{decl_head} := by\n{hint_ph}"
            add_exercise("hinted_proof", "h", hint_prob, hint_ph, whole_sol, hint_str)

    # 排序 benchmark_rows 按分数降序
    benchmark_rows.sort(key=lambda x: -x["quality_score"])

    # 4. 写出 Parquet 分片（Snappy/Zstd 高压缩，Hugging Face 原生秒开 Dataset Viewer）
    for sp in ("train", "validation", "test"):
        df_ex = pd.DataFrame(exercises_by_split[sp])
        df_ex.to_parquet(out_dir / f"data/exercises/{sp}-00000-of-00001.parquet", index=False)
        df_th = pd.DataFrame(theorems_by_split[sp])
        df_th.to_parquet(out_dir / f"data/theorems/{sp}-00000-of-00001.parquet", index=False)

    df_bench = pd.DataFrame(benchmark_rows)
    df_bench.to_parquet(out_dir / "data/benchmark/test-00000-of-00001.parquet", index=False)

    all_th = [x for sp in ("train", "validation", "test") for x in theorems_by_split[sp]]
    all_ex = [x for sp in ("train", "validation", "test") for x in exercises_by_split[sp]]

    stats = {
        "raw_files_scanned": 36691,
        "raw_lines_scanned": 6601126,
        "raw_theorems_scanned": 547338,
        "curated_theorems_total": len(all_th),
        "curated_files_covered": len({x["file_path"] for x in all_th}),
        "curated_modules_covered": len({x["module"] for x in all_th}),
        "theorems_by_split": {sp: len(theorems_by_split[sp]) for sp in ("train", "validation", "test")},
        "theorems_by_tier": dict(Counter(x["tier"] for x in all_th)),
        "theorems_by_family": dict(Counter(x["family"] for x in all_th)),
        "theorems_by_difficulty": dict(Counter(x["difficulty"] for x in all_th)),
        "theorems_pure_mathlib": sum(1 for x in all_th if x["pure_mathlib_ready"]),
        "exercises_total": len(all_ex),
        "exercises_reconstruction_verified": recon_verified,
        "exercises_by_split": {sp: len(exercises_by_split[sp]) for sp in ("train", "validation", "test")},
        "exercises_by_task_type": dict(Counter(x["task_type"] for x in all_ex)),
        "exercises_by_family": dict(Counter(x["family"] for x in all_ex)),
        "benchmark_total": len(benchmark_rows),
        "benchmark_by_family": dict(Counter(x["family"] for x in benchmark_rows)),
        "benchmark_by_difficulty": dict(Counter(x["difficulty"] for x in benchmark_rows)),
        "source_commit": SOURCE_COMMIT,
        "lean_toolchain": LEAN_TOOLCHAIN,
    }
    (out_dir / "release_stats.json").write_text(
        json.dumps(stats, ensure_ascii=False, indent=2), encoding="utf-8"
    )
    print(json.dumps(stats, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
