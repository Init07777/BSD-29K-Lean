"""
严格校验 `release_hf/` 产出的 Parquet 数据集完整性：
  1. 全部 Parquet 分片可读、无空字段、无非法 `sorry` 混入答案；
  2. 模块级零泄漏校验：train / validation / test 之间 module 与 file_path 交集严格为空；
  3. 100% 字节级重构校验：每道练习题把 placeholder 替换为 reference_solution 后与原定理完全一致；
  4. ChatML messages 结构校验（system / user / assistant 三轮非空）；
  5. 抽样打印 4 类题型（whole_proof / continuation / bridge / hinted_proof）实况样本供人工核查。
"""
from __future__ import annotations

import json
import re
from pathlib import Path

import pandas as pd


def main():
    rel = Path("release_hf")
    stats = json.loads((rel / "release_stats.json").read_text(encoding="utf-8"))

    # 1. 加载全部分片并检查文件大小
    print("=== Parquet Shards ===")
    th_dfs = {}
    ex_dfs = {}
    total_bytes = 0
    for cfg, store, splits in (
        ("exercises", ex_dfs, ("train", "validation", "test")),
        ("theorems", th_dfs, ("train", "validation", "test")),
    ):
        for sp in splits:
            p = rel / f"data/{cfg}/{sp}-00000-of-00001.parquet"
            assert p.exists(), f"Missing {p}"
            sz = p.stat().st_size
            total_bytes += sz
            df = pd.read_parquet(p)
            store[sp] = df
            print(f"  {cfg:10s} | {sp:10s} | rows={len(df):6d} | size={sz/1e6:6.2f} MB")

    p_bench = rel / "data/benchmark/test-00000-of-00001.parquet"
    assert p_bench.exists()
    sz_b = p_bench.stat().st_size
    total_bytes += sz_b
    df_bench = pd.read_parquet(p_bench)
    print(f"  {'benchmark':10s} | {'test':10s} | rows={len(df_bench):6d} | size={sz_b/1e6:6.2f} MB")
    print(f"  TOTAL Parquet Size: {total_bytes/1e6:.2f} MB")

    # 2. 模块级与文件级零泄漏检验
    for name, dfs in (("theorems", th_dfs), ("exercises", ex_dfs)):
        m_tr, m_va, m_te = (set(dfs[s]["module"]) for s in ("train", "validation", "test"))
        f_tr, f_va, f_te = (set(dfs[s]["file_path"]) for s in ("train", "validation", "test"))
        assert not (m_tr & m_va), f"{name}: train & val module overlap!"
        assert not (m_tr & m_te), f"{name}: train & test module overlap!"
        assert not (m_va & m_te), f"{name}: val & test module overlap!"
        assert not (f_tr & f_va) and not (f_tr & f_te) and not (f_va & f_te), f"{name}: file overlap!"
    m_bench = set(df_bench["module"])
    assert m_bench.issubset(set(th_dfs["test"]["module"])), "Benchmark modules not strictly inside test!"
    assert not (m_bench & set(th_dfs["train"]["module"])), "Benchmark leaked into train!"
    assert not (m_bench & set(th_dfs["validation"]["module"])), "Benchmark leaked into validation!"
    print("[PASS] 100% Zero Module/File Overlap across train / validation / test / benchmark!")

    # 3. 答案纯度校验（无 sorry / admit）与字节级重构校验
    thm_canon = {}
    for sp, df in th_dfs.items():
        for row in df.itertuples(index=False):
            assert not re.search(r"\b(?:sorry|admit)\b", row.formal_proof), f"sorry in {row.theorem_id}"
            decl_head = row.formal_statement.rsplit(":= by", 1)[0].rstrip()
            thm_canon[row.theorem_id] = f"{decl_head} := {row.formal_proof}"

    checked_ex = 0
    for sp, df in ex_dfs.items():
        for row in df.itertuples(index=False):
            assert not re.search(r"\b(?:sorry|admit)\b", row.reference_solution), f"sorry in {row.exercise_id}"
            assert row.placeholder in row.problem_code, f"missing placeholder in {row.exercise_id}"
            recon = row.problem_code.replace(row.placeholder, row.reference_solution, 1)
            assert recon == thm_canon[row.theorem_id], f"recon mismatch {row.exercise_id}"
            msgs = list(row.messages)
            assert len(msgs) == 3 and [m["role"] for m in msgs] == ["system", "user", "assistant"]
            assert all(len(m["content"]) > 20 for m in msgs)
            checked_ex += 1
    print(f"[PASS] All {checked_ex} exercises verified: 0 `sorry` in solutions, 100% byte-exact reconstruction, valid ChatML messages!")

    # 4. BSD-Bench-500 硬门槛复核
    assert len(df_bench) == 500
    bench_ids = set(df_bench["theorem_id"])
    te_map = {r.theorem_id: r for r in th_dfs["test"].itertuples(index=False)}
    for bid in bench_ids:
        tr = te_map[bid]
        assert tr.tier == "Gold" and tr.pure_mathlib_ready and tr.custom_tactic_ratio == 0.0
    print("[PASS] All 500 BSD-Bench-500 items verified: 100% Gold, 100% pure_mathlib_ready, 0% custom tactics!")

    # 5. 打印每种题型的代表样本预览
    df_tr = ex_dfs["train"]
    for ttype in ("whole_proof", "continuation", "bridge", "hinted_proof"):
        sample = df_tr[(df_tr["task_type"] == ttype) & (df_tr["tier"] == "Gold")].iloc[0]
        print(f"\n================ SAMPLE [{ttype}] ({sample['exercise_id']}) ================")
        print("Module:", sample["module"], "| Score:", sample["quality_score"])
        print("--- problem_code ---")
        print(sample["problem_code"][:500])
        print("--- reference_solution ---")
        print(sample["reference_solution"][:400])


if __name__ == "__main__":
    main()
