"""
从 candidates_gold.jsonl 和 candidates_silver.jsonl 中构建分层精选集：
1. selected_4500.jsonl：对标 Riemann-8K（4,139 个父定理 -> 8K SFT 数据），
   纳入全部高质 Gold 并按三条主线 + 单文件上限补充高接地度 Silver，共 4,500 条父定理；
2. pilot_100.jsonl：仅依赖标准 Mathlib（零缺失 OAI 模块、零第三方仓）、
   零自定义 tactic、带丰富中间步骤的 100 条精品定理，作为阶段 2 Lean Replay 的首发试验田。
"""
import json
from collections import Counter
from pathlib import Path

out = Path("bsd_mining/out")
gold = [json.loads(line) for line in open(out / "candidates_gold.jsonl", encoding="utf-8")]
silver = [json.loads(line) for line in open(out / "candidates_silver.jsonl", encoding="utf-8")]

# 1. 构建 selected_4500.jsonl（单文件最多保留 6 条，防止单一超长文件垄断分布）
MAX_PER_FILE = 6
TARGET = 4500
file_cnt = Counter()
selected = []

# 先纳入全部 Gold（按分数降序，受单文件上限约束；被卡掉的放到候补）
overflow_gold = []
for r in gold:
    if file_cnt[r["file"]] < MAX_PER_FILE:
        selected.append(r)
        file_cnt[r["file"]] += 1
    else:
        overflow_gold.append(r)

# 筛选高质量 Silver（接地度 >= 0.55，自定义 tactic <= 0.25，证明长度 6..300）
good_silver = [
    r for r in silver
    if r["grounding"] >= 0.55 and r["custom_tactic_ratio"] <= 0.25 and 6 <= r["proof_lines"] <= 300
]
# 给 StrongBSD_Q 和 WeakBSD_Q 适度加权，保证三条主线均衡覆盖
fam_bonus = {"StrongBSD_Q": 8.0, "WeakBSD_Q": 3.0, "NumberFieldBSD_AV": 0.0}
good_silver.sort(key=lambda r: -(r["score"] + fam_bonus.get(r["family"], 0.0)))

for r in good_silver:
    if len(selected) >= TARGET:
        break
    if file_cnt[r["file"]] < MAX_PER_FILE:
        selected.append(r)
        file_cnt[r["file"]] += 1

for r in overflow_gold:
    if len(selected) >= TARGET:
        break
    selected.append(r)

with open(out / "selected_4500.jsonl", "w", encoding="utf-8") as fo:
    for r in selected:
        fo.write(json.dumps(r, ensure_ascii=False) + "\n")

# 2. 构建 pilot_100.jsonl（试验田：pure_mathlib_ready + custom_tactic_ratio == 0 + bridge 适配）
pilot_pool = [
    r for r in gold
    if r["pure_mathlib_ready"]
    and r["custom_tactic_ratio"] == 0.0
    and "bridge" in r["tags"]
    and 12 <= r["proof_lines"] <= 90
]
pilot_comp_cnt = Counter()
pilot = []
for r in pilot_pool:
    if len(pilot) >= 100:
        break
    if pilot_comp_cnt[r["component"]] < 15:
        pilot.append(r)
        pilot_comp_cnt[r["component"]] += 1
# 不足 100 则放宽单组件上限补齐
if len(pilot) < 100:
    used = {(r["file"], r["decl_line"]) for r in pilot}
    for r in pilot_pool:
        if len(pilot) >= 100:
            break
        if (r["file"], r["decl_line"]) not in used:
            pilot.append(r)
            used.add((r["file"], r["decl_line"]))

with open(out / "pilot_100.jsonl", "w", encoding="utf-8") as fo:
    for r in pilot:
        fo.write(json.dumps(r, ensure_ascii=False) + "\n")

stats = {
    "selected_total": len(selected),
    "selected_by_tier": dict(Counter(r["tier"] for r in selected)),
    "selected_by_family": dict(Counter(r["family"] for r in selected)),
    "selected_pure_mathlib": sum(1 for r in selected if r["pure_mathlib_ready"]),
    "selected_tags": dict(Counter(t for r in selected for t in r["tags"])),
    "pilot_total": len(pilot),
    "pilot_by_family": dict(Counter(r["family"] for r in pilot)),
    "pilot_components": dict(Counter(r["component"] for r in pilot)),
}
print(json.dumps(stats, ensure_ascii=False, indent=2))
print("--- Sample Gold from WeakBSD_Q & StrongBSD_Q ---")
for fam in ("StrongBSD_Q", "WeakBSD_Q"):
    ex = [r for r in gold if r["family"] == fam][:3]
    for r in ex:
        print(fam, r["score"], r["full_name"], r["file"], f"lines={r['proof_lines']}", f"ground={r['grounding']}", f"pure={r['pure_mathlib_ready']}")
