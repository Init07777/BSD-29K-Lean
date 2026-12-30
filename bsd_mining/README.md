# `bsd_mining/` — BSD-29K-Lean 数据挖掘与校验脚本目录

- `scan_theorems.py`: 阶段 1 全量 AST 扫描脚本（解析 36,691 个 Lean 4 文件、6 维质量打分与传递依赖分析）
- `build_selection.py`: 分层筛选脚本（按主线均衡抽取 `selected_4500` 与纯 Mathlib 试验田 `pilot_100`）
- `build_hf_dataset.py`: Hugging Face 数据集构建器（模块级零泄漏划分、4 类过程题型切分、ChatML 封装与 Parquet 导出）
- `verify_hf_release.py`: 自动化质检脚本（校验 0% 模块重叠、0 `sorry` 与 28,841 条练习 100% 字节级重构一致性）
- `BSD_阶段1_定理扫描与精选报告.md`: 全库 660 万行代码摸底统计、打分公式与精选样本分析报告
