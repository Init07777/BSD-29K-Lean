# BSD-29K-Lean：从 660 万行 BSD 猜想 Lean 4 证明库挖掘的高质量数学推理数据集与基准

[![Hugging Face Dataset](https://img.shields.io/badge/🤗_Hugging_Face-Ying00721/BSD--29K--Lean-yellow.svg)](https://huggingface.co/datasets/Ying00721/BSD-29K-Lean)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](./LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.34.1-purple.svg)](https://lean-lang.org/)
[![Exercises](https://img.shields.io/badge/Exercises-28%2C841-brightgreen.svg)](#一核心亮点与优势)
[![Theorems](https://img.shields.io/badge/Curated_Theorems-11%2C075-orange.svg)](#一核心亮点与优势)
[![Benchmark](https://img.shields.io/badge/BSD--Bench--500-500_Gold_Problems-red.svg)](#一核心亮点与优势)

> **🤗 数据集直达链接**：[https://huggingface.co/datasets/Ying00721/BSD-29K-Lean](https://huggingface.co/datasets/Ying00721/BSD-29K-Lean)（含 `exercises` 28,841 条、`theorems` 11,075 条、`benchmark` 500 题，Parquet 格式即下即用）

本项目借鉴上海交通大学 **Riemann-8K**（[arXiv:2612.32252](https://arxiv.org/abs/2612.32252)）的过程化数据挖掘方法论，对 OpenAI 开源的 **660 万行 Birch and Swinnerton-Dyer（BSD）猜想 Lean 4 形式化证明库**（[`openai/math`](https://github.com/openai/math)，`Apache-2.0`）进行全量 AST 扫描、多维质量打分、去噪去重、模块级防泄漏划分与多题型切分，产出可直接发布至 Hugging Face 的多配置 Parquet 数据集 **`BSD-29K-Lean`** 与零污染评测集 **`BSD-Bench-500`**。

---

## 一、核心亮点与优势

1. **科研级前沿数学、严选 Top 2.02% 高纯度定理**
   - 扫描覆盖 **36,691 个 `.lean` 文件（6,601,126 行代码，547,338 条声明）**，涵盖 $\mathbb{Q}$ 上弱 BSD 秩相等、$\mathbb{Q}$ 上强 BSD 与 $\Sha$ 有限性、数域上阿贝尔簇强 BSD 三大主线，以及大量伽罗瓦理论、交换代数、有限群、矩阵与泛函分析通用定理。
   - 剔除 **301,323 条（55.1%）** 1~3 行平凡引理、薄包装器、重复命题与 `sorry`，过滤非战术拼接代码与重度私有黑盒宏，精选出 **11,075 条**（覆盖 **6,311 个独立模块**）高质量多步战术证明定理。
2. **Riemann-8K 风格 4 类过程题型（共 28,841 条，100% 字节级重构校验）**
   - **`whole_proof`（11,075 条）**：完整定理证明；
   - **`continuation`（8,463 条）**：在顶层 tactic 边界精确切分的中段续写题；
   - **`bridge`（5,311 条）**：给出开头与收尾、挖掉中间带类型签名的 `have` 子证明块，训练模型**自主提出并证明中间引理**的高阶能力；
   - **`hinted_proof`（3,992 条）**：结合原生数学文档注释 `/-- ... -/` 与中间子目标签名提示的引导式证明。
   - 全部 28,841 条练习均通过自动化断言检验：将 `placeholder` 替换为 `reference_solution` 后与原库验真代码**逐字节 100% 一致**。
3. **100% 纯 Mathlib 外部依赖 + 严格模块级防泄漏**
   - 全库依赖审计证实 BSD 模块**零第三方外部 Git 依赖**（外部仅依赖标准 `Mathlib` / `Lean` / `Std`），其中 **82.5%（9,136 / 11,075）** 的精选定理仅凭 `Mathlib` 即可构成完整闭包。
   - `train` / `validation` / `test` 按 Lean 模块与文件严格零重叠切分（交集严格为空）。
4. **附带 500 题零污染黄金评测集 `BSD-Bench-500`**
   - 规模是经典 `miniF2F-test`（244 题）的 **2 倍**；全部为 **Gold 级、100% 纯 Mathlib、0% 私有 tactic**；源自 2026 年 12 月最新代码，对所有现有大模型 **100% 零预训练污染**。

---

## 二、这个项目/数据集能用来干什么？（4 大直接用途）

| 适用人群 | 使用场景 | 怎么用（对应数据列/子集） |
| :--- | :--- | :--- |
| **模型微调玩家 / 高校实验室** | **开箱即用 SFT 微调** | 加载默认 `exercises` 子集（24,521 条训练集），直接用标准 3 角色对话列 **`messages`**（`system`/`user`/`assistant`）接入 `LLaMA-Factory`、`ms-swift`、`TRL` 或 `NeMo AutoModel` 微调 Qwen / Llama。 |
| **AI4Math 科研团队** | **教师思维链（CoT）蒸馏** | 直接取 28,841 道清洗好的 `user` 题面调用强模型补齐 `<think>...</think>` 思考过程并用 Lean 4 验真，省去全部 660 万行源码挖掘与多题型切分工程。 |
| **大模型后训练团队** | **RLVR / GRPO 强化学习** | 用 `header` + `problem_code` + `placeholder` 模板直接接入 `verl` 等强化学习框架，将模型输出回填模板交给 Lean 4 编译器打二值奖励（编译通过 `+1`，报错 `0`）。 |
| **评测 / 论文作者** | **零污染模型横向评测** | 一行代码加载 `benchmark` 子集（`BSD-Bench-500`），评测 GPT / Claude / Gemini / DeepSeek / Qwen 的真实 `pass@k` 形式化证明能力。 |

---

## 三、仓库文件说明清单

| 文件路径 | 功能与说明 |
| :--- | :--- |
| `README.md` | 项目总览、核心优势、4 大应用场景与快速上手指南 |
| `LICENSE` | Apache License 2.0 开源许可证 |
| `NOTICE` | 上游 `openai/math`（commit `0364b3e0...`）版权归属与数据清洗修改说明 |
| `release_stats.json` | 全库 547,338 条原始定理到 28,841 条练习与 500 题基准的精确统计数据 |
| `upload_to_hf.py` | Hugging Face Hub 一键上传脚本（支持 `--mirror` 国内镜像加速与 `--private` 私有预览） |
| `Riemann-8K_数据提取方法论与复用指南.md` | 提炼自上海交大 Riemann-8K 的 6 阶段通用数据挖掘方法论（可迁移至代码修复/硬件验证/科学计算） |
| `bsd_mining/scan_theorems.py` | 阶段 1 全量 AST 扫描脚本：解析 36,691 个 Lean 4 文件，执行 6 维质量打分与传递依赖闭包分析 |
| `bsd_mining/build_selection.py` | 分层筛选脚本：按主线均衡抽取 `selected_4500` 与纯 Mathlib 试验田 `pilot_100` |
| `bsd_mining/build_hf_dataset.py` | Hugging Face 数据集构建器：执行模块级零泄漏划分、4 类过程题型切分、ChatML 封装与 Parquet 导出 |
| `bsd_mining/verify_hf_release.py` | 自动化质检脚本：校验 0% 模块重叠、0 `sorry`、以及 28,841 条练习 100% 字节级重构一致性 |
| `bsd_mining/BSD_阶段1_定理扫描与精选报告.md` | BSD 猜想 660 万行形式化库摸底统计、打分公式与精选样本分析报告 |

---

## 四、快速加载与复现

### 1. 一行代码加载 Hugging Face 数据集

```python
from datasets import load_dataset

# 1) 默认子集：28,841 条多题型推理练习（含 train / validation / test 与标准 messages 对话列）
ds_ex = load_dataset("Ying00721/BSD-29K-Lean", "exercises")

# 2) 精选父定理语料库：11,075 条高质量战术证明定理
ds_th = load_dataset("Ying00721/BSD-29K-Lean", "theorems")

# 3) 零污染评测基准：BSD-Bench-500（500 题纯 Mathlib、0 私有 tactic 黄金测试集）
bench = load_dataset("Ying00721/BSD-29K-Lean", "benchmark", split="test")
```

### 2. 本地复现数据挖掘流水线

```powershell
# 1) 扫描 openai/math 中的 BSD Lean 4 源码（36,691 个文件）
python bsd_mining/scan_theorems.py --root openai-math/lean --out bsd_mining/out

# 2) 构建 3 配置 Parquet 数据集与 BSD-Bench-500
python bsd_mining/build_hf_dataset.py

# 3) 运行零泄漏与 100% 字节级重构质检
python bsd_mining/verify_hf_release.py
```

---

## 五、协议与致谢

- 本项目遵循 **Apache License 2.0**（详见 [LICENSE](./LICENSE) 与 [NOTICE](./NOTICE)）。
- 原始 Lean 4 形式化证明数据源自 [`openai/math`](https://github.com/openai/math)（commit `0364b3e06d1c3b91010358658966a9ae79491f15`，Apache-2.0）。
- 过程化多题型挖掘思路致敬上海交通大学 **Riemann-8K** 团队（[arXiv:2612.32252](https://arxiv.org/abs/2612.32252)）。
