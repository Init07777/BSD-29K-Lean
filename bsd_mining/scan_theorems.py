"""
阶段 1：源库扫描与中间定理筛选（Riemann-8K 方法论 -> BSD 猜想 Lean 库）

纯静态扫描（不需要 Lean 编译环境）：
  1. 按顶层命令切分每个 .lean 文件，跟踪 namespace / section / variable / open 作用域；
  2. 抽取 theorem / lemma 声明，拆分「命题陈述」与「证明」；
  3. 计算质量特征：证明长度、结构化步骤(have/obtain/suffices/calc/?_)、
     陈述的 Mathlib 接地度、被引用次数、文档、自定义 tactic 依赖、平凡证明检测；
  4. 打分并分层（Gold / Silver / Bronze / Excluded），给出题型适配标签；
  5. 统计 import 依赖闭包（缺失的 OAI 模块 + 外部包），为阶段 2 环境搭建做准备。

用法：
  python bsd_mining/scan_theorems.py [--root openai-math/lean] [--out bsd_mining/out]
"""
from __future__ import annotations

import argparse
import json
import math
import re
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path

# ---------------------------------------------------------------------------
# 扫描范围：BSD 三条主线
# ---------------------------------------------------------------------------
FAMILIES = {
    "WeakBSD_Q": [
        "OAI/NumberTheory/BSD", "OAI/NumberTheory/BSD.lean",
        "OAI/NumberTheory/EllipticRank", "OAI/NumberTheory/EllipticRank.lean",
    ],
    "StrongBSD_Q": [
        "OAI/NumberTheory/EllipticCurve",
        "OAI/NumberTheory/ShaFiniteness", "OAI/NumberTheory/ShaFiniteness.lean",
        "OAI/AlgebraicGeometry/EllipticCurve",
    ],
    "NumberFieldBSD_AV": [
        "OAI/NumberTheory/BirchSwinnertonDyer",
        "OAI/NumberTheory/ShaAV", "OAI/NumberTheory/ShaAV.lean",
        "OAI/AlgebraicGeometry/AbelianVariety",
    ],
}

# 始终视为「标准 Mathlib/Lean 词汇」的概念（防止被同名内部定义误判为内部词汇）
MATHLIB_ALLOW = set("""
WeierstrassCurve Affine Point IsElliptic LSeries Module finrank Finite Free NumberField Polynomial
Ideal Submodule AddSubgroup Subgroup Finset Set Nat Int Real Complex Rat Fin Function Matrix det
Field CommRing Ring Algebra AlgHom RingHom AddCommGroup Group Monoid AddMonoid Fintype Nontrivial
IsDedekindDomain HeightOneSpectrum InfinitePlace AbsoluteValue Valuation Padic PadicInt ZMod
Prime Primes Basis Cardinal ENat Filter Tendsto Topology MeasureTheory volume Measure
Differentiable AnalyticAt AnalyticOnNhd Meromorphic meromorphicOrderAt analyticOrderAt iteratedDeriv
HasDerivAt Continuous IsLocallyConstant Gal AlgebraicClosure IsAlgClosed Galois Representation
FiniteDimensional LinearMap Equiv Bijective Injective Surjective Quot Quotient Prop Type True False
Exists Unique Eq Ne Or And Not Iff List Multiset Array Option Sum Prod Sigma Subtype Units
VariableChange IsMinimal IsIntegral baseChange toAffine Nonsingular Equation map comp id
IsLocalRing IsDiscreteValuationRing IsFractionRing residue IsDomain Nat.card card factorial
Spec Scheme Over CategoryTheory AlgebraicGeometry IsProper Smooth GeometricallyIntegral
Additive Multiplicative DualNumber TrivSqZeroExt RCLike NormedField NontriviallyNormedField
IsUltrametricDist NormedAlgebra DenseRange Submodule.torsion torsion span range ker
Height naiveHeight AdmissibleAbsValues Summable HasSum HasProd tsum Real.log Real.sqrt log exp sqrt
Classical Decidable DecidableEq Inhabited Nonempty IsEmpty Countable Infinite Sort
""".split())

# 视为「平凡」的单 tactic
TRIVIAL_TACTICS = {
    "exact", "simp", "simpa", "rfl", "decide", "omega", "aesop", "norm_num", "positivity",
    "linarith", "nlinarith", "tauto", "apply", "ring", "ring_nf", "field_simp", "gcongr",
    "continuity", "measurability", "fun_prop", "infer_instance", "inferInstance", "assumption",
    "trivial", "constructor", "ext", "congr", "grind", "exact_mod_cast", "norm_cast", "push_cast",
    "simp_all", "subst", "intro", "rintro", "unfold", "dsimp", "rw", "rwa", "convert", "refine",
    "exacts", "use", "left", "right", "contradiction", "exfalso",
}

# 常见的 Lean4 / Mathlib tactic（用于识别非标准/自定义 tactic）
STANDARD_TACTICS = TRIVIAL_TACTICS | set("""
have obtain suffices calc show rcases cases induction by_cases by_contra match refine' fun
specialize generalize set let change apply_fun filter_upwards nth_rewrite nth_rw rw_mod_cast
simp_rw simp only erw split_ifs split if then else at with using in exists existsi choose
lift zify qify push_neg contrapose contrapose! by_contra! interval_cases fin_cases decide
haveI letI exact? apply? rcases' obtain' induction' cases' refine_lift classical all_goals any_goals
first try repeat iterate focus case next on_goal pick_goal swap rotate_left rotate_right
symm trans calc_step mono bound abel noncomm_ring group linear_combination polyrith
module ext1 funext congr! congrArg congr_arg gcongr? norm_num1 simp? aesop? clear clear_value
rename_i rename revert intros intro! refine? specialize! field_simp? nlinarith! positivity?
infer_param subsingleton exists_intro wlog peel tfae_have tfae_finish cancel_denoms nontriviality
measurability? continuity? fun_prop? borelize lia norm_num! simp_arith decreasing_tactic
termination_by decreasing_by done sorry admit stop skip exact! apply! nofun nomatch
by native_decide constructorm casesm rcasesm injection injections subst_vars ac_rfl
conv lhs rhs arg enter pattern ·
grw choose! convert! conv_lhs conv_rhs beta_reduce with_reducible with_reducible_and_instances
without_expected_type push Not from this show_term exact_mod_cast simp_intro rsuffices obtain!
""".split())

DECL_KEYWORDS = ("theorem", "lemma", "def", "abbrev", "instance", "structure", "class",
                 "inductive", "example", "opaque", "axiom")
MODIFIERS = ("public", "private", "protected", "noncomputable", "partial", "unsafe", "nonrec",
             "scoped", "local", "meta")
CONTINUATION_PREFIXES = ("|", "deriving", "termination_by", "decreasing_by", "where", ")", "}",
                         "]", "⟩", "--", "<;>", "with")

IDENT_RE = re.compile(r"[^\W\d][\w'!?₀-₉ₐ-ₜᵢ-ᵪ]*(?:\.[^\W\d][\w'!?₀-₉ₐ-ₜᵢ-ᵪ]*)*")
HEAD_RE = re.compile(r"[A-Za-z_][\w!?']*")
BINDER_RE = re.compile(r"[\(\{\[⦃]\s*([^\s:()\[\]{}⦃⦄]+(?:\s+[^\s:()\[\]{}⦃⦄]+)*)\s*:(?!=)")
OPEN_BR = "([{⟨⦃"
CLOSE_BR = ")]}⟩⦄"


# ---------------------------------------------------------------------------
# 基础工具
# ---------------------------------------------------------------------------
def update_block_depth(line: str, depth: int) -> int:
    """跟踪 /- -/ 块注释嵌套深度（忽略深度 0 时的 -- 行注释与字符串）。"""
    i, n = 0, len(line)
    in_str = False
    while i < n:
        c = line[i]
        if depth == 0:
            if in_str:
                if c == "\\":
                    i += 2
                    continue
                if c == '"':
                    in_str = False
            elif c == '"':
                in_str = True
            elif line.startswith("--", i):
                break
            elif line.startswith("/-", i):
                depth += 1
                i += 2
                continue
        else:
            if line.startswith("/-", i):
                depth += 1
                i += 2
                continue
            if line.startswith("-/", i):
                depth -= 1
                i += 2
                continue
        i += 1
    return depth


_BLOCK_RE = re.compile(r"/-.*?-/", re.S)
_LINE_RE = re.compile(r"--[^\n]*")


def strip_comments(text: str) -> str:
    """去除注释（快速近似版：块注释按非嵌套处理）。"""
    if "/-" in text:
        text = _BLOCK_RE.sub(" ", text)
    if "--" in text:
        text = _LINE_RE.sub("", text)
    return text


def strip_comments_exact(text: str) -> str:
    """去除 -- 行注释与 /- -/ 块注释（支持嵌套，逐字符）。"""
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        if depth == 0 and text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        if text.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth > 0 and text.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(text[i])
        i += 1
    return "".join(out)


def split_commands(lines: list[str]) -> list[tuple[int, list[str]]]:
    """按第 0 列的顶层命令切分文件。"""
    cmds: list[tuple[int, list[str]]] = []
    cur_start, cur = None, None
    depth = 0
    for i, line in enumerate(lines):
        starts = (depth == 0 and line and not line[0].isspace()
                  and not line.startswith(CONTINUATION_PREFIXES))
        if starts or cur is None:
            if cur is not None:
                cmds.append((cur_start, cur))
            cur_start, cur = i, [line]
        else:
            cur.append(line)
        depth = update_block_depth(line, depth)
    if cur is not None:
        cmds.append((cur_start, cur))
    return cmds


def strip_leading_attrs(s: str) -> tuple[str, list[str]]:
    """剥离开头的 @[...]（支持嵌套括号），返回剩余文本与属性列表。"""
    attrs = []
    s = s.lstrip()
    while s.startswith("@["):
        depth, j = 0, 1
        while j < len(s):
            if s[j] == "[":
                depth += 1
            elif s[j] == "]":
                depth -= 1
                if depth == 0:
                    break
            j += 1
        attrs.append(s[2:j])
        s = s[j + 1:].lstrip()
    return s, attrs


def find_assign(text: str) -> int:
    """找到深度 0 的第一个 ':='（命题与证明的分界）。"""
    depth, i, n = 0, 0, len(text)
    while i < n:
        c = text[i]
        if c in OPEN_BR:
            depth += 1
        elif c in CLOSE_BR:
            depth = max(0, depth - 1)
        elif depth == 0 and text.startswith(":=", i):
            return i
        i += 1
    return -1


# ---------------------------------------------------------------------------
# 单文件解析
# ---------------------------------------------------------------------------
class Scope:
    __slots__ = ("kind", "name", "ctx")

    def __init__(self, kind, name):
        self.kind, self.name, self.ctx = kind, name, []


def module_name(rel: Path) -> str:
    return ".".join(rel.with_suffix("").parts)


def parse_file(path: Path, root: Path):
    text = path.read_text(encoding="utf-8", errors="replace")
    lines = text.splitlines()
    rel = path.relative_to(root)
    mod = module_name(rel)

    imports, file_opts, custom_tactics, decls, type_names, all_decl_names = [], [], [], [], [], []
    scopes = [Scope("file", "")]
    pending_doc, pending_attrs, pending_prefix = None, [], []

    def ns_prefix():
        return ".".join(s.name for s in scopes if s.kind == "namespace" and s.name)

    for start, cmd_lines in split_commands(lines):
        first = cmd_lines[0]
        stripped = first.strip()
        if not stripped:
            continue
        # docstring / 注释
        if stripped.startswith("/--"):
            pending_doc = "\n".join(cmd_lines)
            continue
        if stripped.startswith("/-") or stripped.startswith("--"):
            continue
        body, attrs = strip_leading_attrs(stripped)
        if attrs and not body:
            pending_attrs.extend(attrs)
            continue
        # `xxx in` 前缀（set_option ... in / omit h in / open Foo in）
        if len(cmd_lines) == 1 and re.search(r"\bin\s*$", body) and not body.startswith(DECL_KEYWORDS):
            pending_prefix.append(body)
            continue

        words = body.split()
        head = words[0] if words else ""
        # 剥离修饰符
        k = 0
        while k < len(words) and words[k] in MODIFIERS:
            k += 1
        kw = words[k] if k < len(words) else ""

        if head in ("import",) or (head in ("public", "meta", "private") and "import" in words[:3]):
            imports.append(words[-1])
        elif head == "module":
            pass
        elif head == "namespace":
            for part in words[1].split("."):
                scopes.append(Scope("namespace", part))
            scopes[-1].kind = "namespace"
            # 用一个标记记录本次 namespace 压栈数量
            scopes[-1].ctx.append(("__nparts__", len(words[1].split("."))))
        elif kw == "section" or head == "section":
            scopes.append(Scope("section", words[k + 1] if len(words) > k + 1 else ""))
        elif head == "mutual":
            scopes.append(Scope("mutual", ""))
        elif head == "end":
            if len(scopes) > 1:
                top = scopes[-1]
                nparts = next((v for t, v in top.ctx if t == "__nparts__"), 1) if top.kind == "namespace" else 1
                for _ in range(nparts):
                    if len(scopes) > 1:
                        scopes.pop()
        elif head in ("variable", "open", "include", "omit") or (head in ("local", "scoped") and kw == "notation"):
            scopes[-1].ctx.append(("ctx", "\n".join(cmd_lines)))
        elif head == "set_option":
            file_opts.append(body)
        elif head in ("syntax", "macro", "elab", "macro_rules", "elab_rules") or kw in ("syntax", "macro", "elab"):
            joined = " ".join(cmd_lines)
            if ": tactic" in joined or "tactic|" in joined or "(tactic)" in joined:
                m = re.search(r'"([^"\s]+)"', joined)
                if m:
                    custom_tactics.append(m.group(1))
        elif kw in DECL_KEYWORDS:
            mods = set(words[:k])
            rest = body.split(None, k + 1)
            after_kw = rest[k + 1] if len(rest) > k + 1 else ""
            name_m = IDENT_RE.match(after_kw) if kw not in ("example",) else None
            name = name_m.group(0) if (name_m and kw != "instance") else (
                name_m.group(0) if (kw == "instance" and name_m and not after_kw.startswith(":")) else None)
            prefix = ns_prefix()
            full = name if (not name or name.startswith("_root_.")) else (f"{prefix}.{name}" if prefix else name)
            if name:
                all_decl_names.append(name.split(".")[-1])
                if kw in ("def", "abbrev", "structure", "class", "inductive", "opaque"):
                    type_names.append(name.split(".")[-1])
            if kw in ("theorem", "lemma"):
                ctx = [c for s in scopes for t, c in s.ctx if t == "ctx"]
                decls.append({
                    "kind": kw, "name": name, "full_name": full, "module": mod,
                    "file": str(rel).replace("\\", "/"),
                    "line_start": start + 1 - (pending_doc.count("\n") + 1 if pending_doc else 0),
                    "decl_line": start + 1, "line_end": start + len(cmd_lines),
                    "visibility": "private" if "private" in mods else ("protected" if "protected" in mods else "public"),
                    "attrs": pending_attrs + attrs, "prefix": pending_prefix,
                    "doc": pending_doc, "text": "\n".join(cmd_lines),
                    "context": ctx, "file_opts": list(file_opts),
                })
        # 其它命令（attribute、notation、#check ...）忽略
        pending_doc, pending_attrs, pending_prefix = None, [], []

    return {
        "module": mod, "imports": imports, "decls": decls, "custom_tactics": custom_tactics,
        "type_names": type_names, "all_decl_names": all_decl_names,
        "tokens": Counter(t.split(".")[-1] for t in IDENT_RE.findall(strip_comments(text))),
        "n_lines": len(lines),
    }


# ---------------------------------------------------------------------------
# 特征与打分
# ---------------------------------------------------------------------------
def analyze_decl(d: dict) -> dict:
    text = d["text"]
    # 去掉 'theorem name' 头部
    body, _ = strip_leading_attrs(text.strip())
    m = re.match(r"(?:(?:%s)\s+)*(?:theorem|lemma)\s+\S+" % "|".join(MODIFIERS), body)
    sig_and_proof = body[m.end():] if m else body
    clean = strip_comments(sig_and_proof)
    pos = find_assign(clean)
    if pos >= 0:
        statement, proof = clean[:pos], clean[pos + 2:]
    else:  # 模式匹配式证明
        mm = re.search(r"\n\s*\|", clean)
        statement, proof = (clean[:mm.start()], clean[mm.start():]) if mm else (clean, "")
    statement = statement.strip()
    proof_s = proof.strip()
    is_tactic = proof_s.startswith("by")

    proof_lines = [ln for ln in proof_s.splitlines() if ln.strip() and ln.strip() != "by"]
    heads = []
    for ln in proof_lines:
        s = ln.strip().lstrip("·").strip()
        s = re.sub(r"^by\s+", "", s)
        hm = HEAD_RE.match(s)
        if hm:
            heads.append(hm.group(0))

    def cnt(p):
        return len(re.findall(p, proof_s))

    feats = {
        "statement": re.sub(r"\s+", " ", statement),
        "statement_chars": len(statement),
        "proof_lines": len(proof_lines),
        "proof_chars": len(proof_s),
        "is_tactic": is_tactic,
        "n_have": cnt(r"\bhave\b"),
        "n_obtain": cnt(r"\bobtain\b"),
        "n_suffices": cnt(r"\bsuffices\b"),
        "n_calc": cnt(r"\bcalc\b"),
        "n_holes": cnt(r"\?_"),
        "n_cases": cnt(r"\b(?:rcases|cases|induction|by_cases|match|interval_cases|fin_cases)\b"),
        "n_bullets": cnt(r"·"),
        "uses_sorry": bool(re.search(r"\b(?:sorry|admit)\b", proof_s)),
        "heads": heads,
        "max_indent": max((len(ln) - len(ln.lstrip()) for ln in proof_lines), default=0),
    }
    # 平凡证明 / 包装器检测
    single = proof_lines[0].strip() if len(proof_lines) == 1 else ""
    first_head = heads[0] if heads else ""
    wrapper = bool(len(proof_lines) <= 2 and re.search(r"\b\w*(?:Impl|_impl|Aux|_aux)\b", proof_s))
    trivial = (
        len(proof_lines) == 0
        or (len(proof_lines) <= 2 and (not is_tactic or first_head in TRIVIAL_TACTICS))
        or (len(proof_lines) <= 3 and all(h in TRIVIAL_TACTICS for h in heads) and feats["n_have"] == 0)
    )
    feats["is_wrapper"] = wrapper
    feats["is_trivial"] = trivial
    feats["single_line"] = single[:200]
    return feats


def concept_tokens(statement: str, context: list[str], internal_names: set):
    """陈述中的「概念词」：大写/带点标识符、Mathlib 白名单词、以及内部定义（含小写 def）。"""
    binders = set()
    for src in [statement] + context:
        for m in BINDER_RE.finditer(src):
            binders.update(m.group(1).split())
    toks = []
    for t in IDENT_RE.findall(statement):
        parts = t.split(".")
        if parts[0] in binders or (len(parts[0]) == 1 and len(parts) > 1):
            parts = parts[1:]
        for p in parts:
            if not p or len(p) == 1 or p in binders:
                continue
            if (p[0].isupper() or len(parts) > 1 or p in MATHLIB_ALLOW
                    or (len(p) >= 3 and p in internal_names)):
                toks.append(p)
    return toks


def score_decl(f: dict) -> float:
    pl = f["proof_lines"]
    C = min(1.0, math.log2(1 + pl) / math.log2(1 + 120))
    if pl > 600:
        C *= 0.8
    steps = (f["n_have"] + f["n_obtain"] + f["n_suffices"] + f["n_calc"]
             + 0.5 * f["n_holes"] + 0.5 * f["n_cases"])
    S = min(1.0, steps / 8)
    G = f["grounding"] if f["n_concepts"] else 0.5
    I = min(1.0, math.log2(1 + f["ref_avg"]) / math.log2(1 + 20))
    D = 1.0 if f["has_doc"] else 0.0
    P = f["custom_tactic_ratio"]
    return round(30 * C + 20 * S + 25 * G + 15 * I + 10 * D - 15 * P, 2)


def tier_of(f: dict) -> str:
    if f["uses_sorry"]:
        return "Excluded:sorry"
    if f["is_wrapper"]:
        return "Excluded:wrapper"
    if f["is_trivial"]:
        return "Excluded:trivial"
    if (f["score"] >= 60 and f["grounding"] >= 0.6 and 6 <= f["proof_lines"] <= 400
            and f["custom_tactic_ratio"] <= 0.2):
        return "Gold"
    if f["score"] >= 45 and f["proof_lines"] >= 4:
        return "Silver"
    return "Bronze"


def task_tags(f: dict) -> list[str]:
    tags = []
    if f["proof_lines"] <= 60 and f["statement_chars"] <= 1500:
        tags.append("whole_proof")
    if f["is_tactic"] and f["proof_lines"] >= 6:
        tags.append("continuation")
    if f["is_tactic"] and f["n_have"] + f["n_obtain"] + f["n_suffices"] >= 2:
        tags.append("bridge")
    if f["is_tactic"] and f["proof_lines"] >= 3:
        tags.append("repair")
    if f["has_doc"]:
        tags.append("hinted")
    return tags


# ---------------------------------------------------------------------------
# 主流程
# ---------------------------------------------------------------------------
def collect_files(root: Path):
    files = []
    for fam, entries in FAMILIES.items():
        for e in entries:
            p = root / e
            if p.is_file():
                files.append((fam, p))
            elif p.is_dir():
                files.extend((fam, q) for q in sorted(p.rglob("*.lean")))
    return files


def component_of(module: str) -> str:
    parts = module.split(".")
    return ".".join(parts[1:4]) if len(parts) > 3 else ".".join(parts[1:])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default="openai-math/lean")
    ap.add_argument("--out", default="bsd_mining/out")
    ap.add_argument("--preview", type=int, default=80)
    args = ap.parse_args()
    root, out = Path(args.root), Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    t0 = time.time()

    files = collect_files(root)
    print(f"[scan] {len(files)} files", flush=True)
    present_modules = {module_name(p.relative_to(root)) for _, p in files}

    global_tokens: Counter = Counter()
    decl_name_count: Counter = Counter()
    type_names: set = set()
    custom_tactics: Counter = Counter()
    all_imports: Counter = Counter()
    mod_imports: dict[str, list[str]] = {}
    decls = []
    file_lines = defaultdict(int)
    for idx, (fam, p) in enumerate(files):
        r = parse_file(p, root)
        mod_imports[r["module"]] = r["imports"]
        global_tokens.update(r["tokens"])
        decl_name_count.update(r["all_decl_names"])
        type_names.update(r["type_names"])
        custom_tactics.update(r["custom_tactics"])
        all_imports.update(r["imports"])
        file_lines[fam] += r["n_lines"]
        for d in r["decls"]:
            d["family"] = fam
            d["component"] = component_of(d["module"])
            decls.append(d)
        if (idx + 1) % 5000 == 0:
            print(f"[scan] {idx + 1}/{len(files)} files, {len(decls)} theorems, {time.time() - t0:.0f}s", flush=True)
    print(f"[scan] parsed: {len(decls)} theorems in {time.time() - t0:.0f}s", flush=True)

    internal_names = type_names - MATHLIB_ALLOW
    known_custom = set(custom_tactics)

    # 汇总 tactic 头部频次，识别非标准 tactic
    head_counter: Counter = Counter()
    feats_list = []
    for d in decls:
        f = analyze_decl(d)
        head_counter.update(f["heads"])
        feats_list.append(f)
    # 非标准 tactic：高频、非 Mathlib 白名单、非引理名形态（无 _ / ' / 大写字母 / 下标0）、非局部假设名
    nonstandard_heads = {h for h, c in head_counter.items()
                         if h not in STANDARD_TACTICS and c >= 50 and len(h) >= 3
                         and not re.search(r"[_'A-Z₀]", h) and not re.fullmatch(r"h\w{0,2}|ih\w*", h)
                         and h not in internal_names and h not in decl_name_count}
    custom_set = (known_custom - STANDARD_TACTICS - {"[", "]"}) | nonstandard_heads | {"rwₒ"}

    tier_counter = Counter()
    fam_stats = defaultdict(Counter)
    comp_stats = defaultdict(Counter)
    records = []
    import hashlib

    def norm_hash(s: str) -> str:
        return hashlib.md5(re.sub(r"\s+", " ", s).strip().encode("utf-8")).hexdigest()[:16]

    for d, f in zip(decls, feats_list):
        toks = concept_tokens(f["statement"], d["context"], internal_names)
        n_int = sum(1 for t in toks if t in internal_names)
        f["n_concepts"] = len(toks)
        f["grounding"] = round(1 - n_int / len(toks), 3) if toks else 0.5
        f["internal_concepts"] = sorted({t for t in toks if t in internal_names})[:15]
        last = (d["name"] or "").split(".")[-1]
        refs = max(0, global_tokens.get(last, 0) - decl_name_count.get(last, 1))
        f["refcount"] = refs
        f["ref_avg"] = refs / max(1, decl_name_count.get(last, 1))
        # 短的通用英文名（support/basis/cube...）引用计数受同名词汇污染，打折
        if len(last) <= 8 and "_" not in last and not re.search(r"[A-Z']", last[1:]):
            f["ref_avg"] *= 0.2
        f["stmt_hash"] = norm_hash(f["statement"])
        f["src_hash"] = norm_hash(f["statement"] + " := " + d["text"].split(":=", 1)[-1])
        f["has_doc"] = bool(d["doc"])
        n_custom = sum(1 for h in f["heads"] if h in custom_set)
        f["custom_tactic_ratio"] = round(n_custom / len(f["heads"]), 3) if f["heads"] else 0.0
        f["score"] = score_decl(f)
        f["tier"] = tier_of(f)
        f["tags"] = task_tags(f) if f["tier"] in ("Gold", "Silver") else []
        records.append((d, f))

    # 去重：完全相同的陈述只保留得分最高的一条（其余降级为 Excluded:duplicate）
    best_by_stmt = {}
    for d, f in records:
        if f["tier"] in ("Gold", "Silver"):
            h = f["stmt_hash"]
            if h not in best_by_stmt or f["score"] > best_by_stmt[h][1]["score"]:
                best_by_stmt[h] = (d, f)
    for d, f in records:
        if f["tier"] in ("Gold", "Silver"):
            bd, bf = best_by_stmt[f["stmt_hash"]]
            if bf is not f:
                f["tier"] = "Excluded:duplicate"
                f["dup_of"] = bd["full_name"]
                f["tags"] = []

    # 计算每个模块在当前已检出文件内的传递外部依赖根（Mathlib vs 第三方包 vs 缺失OAI模块）
    dep_cache: dict[str, tuple[frozenset[str], frozenset[str]]] = {}
    visiting: set[str] = set()

    def get_closure(m: str) -> tuple[frozenset[str], frozenset[str]]:
        if m in dep_cache:
            return dep_cache[m]
        if m in visiting:
            return frozenset(), frozenset()
        visiting.add(m)
        ext_roots, miss_oai = set(), set()
        for imp in mod_imports.get(m, ()):
            if imp.startswith("OAI."):
                if imp in present_modules:
                    e2, m2 = get_closure(imp)
                    ext_roots |= e2
                    miss_oai |= m2
                else:
                    miss_oai.add(".".join(imp.split(".")[:3]))
            else:
                r0 = imp.split(".")[0]
                if r0 not in ("Mathlib", "Std", "Init", "Lean", "Aesop", "Batteries", "Qq", "ProofWidgets"):
                    ext_roots.add(r0)
        visiting.discard(m)
        res = (frozenset(ext_roots), frozenset(miss_oai))
        dep_cache[m] = res
        return res

    for m in present_modules:
        get_closure(m)

    tag_counts_gold = Counter()
    tag_counts_silver = Counter()
    pure_mathlib_gold = 0
    for d, f in records:
        ext_r, miss_m = dep_cache.get(d["module"], (frozenset(), frozenset()))
        f["ext_pkgs"] = sorted(ext_r)
        f["missing_oai_roots"] = sorted(miss_m)
        f["pure_mathlib_ready"] = (len(ext_r) == 0 and len(miss_m) == 0)
        if f["tier"] == "Gold":
            tag_counts_gold.update(f["tags"])
            if f["pure_mathlib_ready"]:
                pure_mathlib_gold += 1
        elif f["tier"] == "Silver":
            tag_counts_silver.update(f["tags"])
        tier_counter[f["tier"]] += 1
        fam_stats[d["family"]]["theorems"] += 1
        fam_stats[d["family"]][f["tier"]] += 1
        comp_stats[d["component"]]["theorems"] += 1
        comp_stats[d["component"]][f["tier"]] += 1
        comp_stats[d["component"]]["proof_lines"] += f["proof_lines"]
        comp_stats[d["component"]]["grounding_x1000"] += int(f["grounding"] * 1000)

    # ---------- 写出 ----------
    keep = ["family", "component", "module", "file", "line_start", "decl_line", "line_end",
            "kind", "name", "full_name", "visibility"]
    feat_keep = ["score", "tier", "tags", "statement_chars", "proof_lines", "is_tactic", "n_have",
                 "n_obtain", "n_suffices", "n_calc", "n_holes", "n_cases", "grounding", "n_concepts",
                 "refcount", "has_doc", "custom_tactic_ratio", "pure_mathlib_ready", "ext_pkgs",
                 "missing_oai_roots", "is_trivial", "is_wrapper", "uses_sorry"]
    with open(out / "theorems_all.jsonl", "w", encoding="utf-8") as fo:
        for d, f in records:
            rec = {k: d[k] for k in keep}
            rec.update({k: f[k] for k in feat_keep})
            rec["statement"] = f["statement"][:240]
            fo.write(json.dumps(rec, ensure_ascii=False) + "\n")

    selected = sorted(((d, f) for d, f in records if f["tier"] in ("Gold", "Silver")),
                      key=lambda x: -x[1]["score"])
    for tier_name, fname in (("Gold", "candidates_gold.jsonl"), ("Silver", "candidates_silver.jsonl")):
        with open(out / fname, "w", encoding="utf-8") as fo:
            for d, f in selected:
                if f["tier"] != tier_name:
                    continue
                rec = {k: d[k] for k in keep}
                rec.update({k: f[k] for k in feat_keep})
                rec.update({
                    "statement": f["statement"], "internal_concepts": f["internal_concepts"],
                    "doc": d["doc"], "attrs": d["attrs"], "prefix": d["prefix"],
                    "context": d["context"], "file_opts": d["file_opts"], "source": d["text"],
                })
                fo.write(json.dumps(rec, ensure_ascii=False) + "\n")

    missing_oai = sorted(m for m in all_imports if m.startswith("OAI.") and m not in present_modules)
    external = Counter()
    for m, c in all_imports.items():
        if not m.startswith("OAI."):
            external[m.split(".")[0]] += c
    missing_top = Counter(".".join(m.split(".")[:3]) for m in missing_oai)

    summary = {
        "elapsed_sec": round(time.time() - t0, 1),
        "files": len(files), "lines_by_family": dict(file_lines),
        "theorems": len(decls), "tiers": dict(tier_counter),
        "pure_mathlib_gold": pure_mathlib_gold,
        "tag_counts_gold": dict(tag_counts_gold),
        "tag_counts_silver": dict(tag_counts_silver),
        "families": {k: dict(v) for k, v in fam_stats.items()},
        "components": {k: dict(v) for k, v in sorted(comp_stats.items(), key=lambda x: -x[1]["theorems"])},
        "custom_tactics_declared": sorted(known_custom),
        "custom_tactic_set_used": sorted(custom_set),
        "nonstandard_tactic_heads": sorted(nonstandard_heads, key=lambda h: -head_counter[h]),
        "top_tactic_heads": head_counter.most_common(60),
        "missing_oai_modules_count": len(missing_oai),
        "missing_oai_groups": missing_top.most_common(),
        "external_import_roots": external.most_common(),
    }
    (out / "summary.json").write_text(json.dumps(summary, ensure_ascii=False, indent=1), encoding="utf-8")
    (out / "missing_oai_modules.txt").write_text("\n".join(missing_oai), encoding="utf-8")

    # 人工预览：Gold 前 N 条
    with open(out / "gold_preview.md", "w", encoding="utf-8") as fo:
        fo.write(f"# Gold 候选定理预览（前 {args.preview} 条，按分数排序）\n\n")
        n = 0
        for d, f in selected:
            if f["tier"] != "Gold":
                continue
            n += 1
            if n > args.preview:
                break
            fo.write(f"## {n}. `{d['full_name']}`  (score {f['score']})\n\n")
            fo.write(f"- 文件：`{d['file']}` L{d['decl_line']}-{d['line_end']} | 主线：{d['family']}\n")
            fo.write(f"- 证明 {f['proof_lines']} 行 | have/obtain/suffices/calc = "
                     f"{f['n_have']}/{f['n_obtain']}/{f['n_suffices']}/{f['n_calc']} | "
                     f"接地度 {f['grounding']} | 被引用 {f['refcount']} | 题型 {', '.join(f['tags'])}\n")
            if d["doc"]:
                doc_one = re.sub(r"\s+", " ", d["doc"])[:300]
                fo.write(f"- 文档：{doc_one}\n")
            fo.write("\n```lean\n" + d["text"][:2500] + ("\n-- ...(截断)" if len(d["text"]) > 2500 else "")
                     + "\n```\n\n")

    print(json.dumps({k: summary[k] for k in ("files", "theorems", "tiers", "elapsed_sec")},
                     ensure_ascii=False), flush=True)


if __name__ == "__main__":
    sys.exit(main())
