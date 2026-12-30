# BSD 猜想形式化库 · 阶段 1 源库扫描与定理精选报告

> **对标方法论**：[Riemann-8K_数据提取方法论与复用指南.md](file:///d:/projects%20from%20antigravity/math%20conclusion/Riemann-8K_%E6%95%B0%E6%8D%AE%E6%8F%96%E5%8F%96%E6%96%B9%E6%B3%95%E8%AE%BA%E4%B8%8E%E5%A4%8D%E7%94%A8%E6%8C%87%E5%8D%97.md) 中的「阶段 1：原始代码库扫描与中间定理筛选」
> **扫描脚本**：[scan_theorems.py](file:///d:/projects%20from%20antigravity/math%20conclusion/bsd_mining/scan_theorems.py)、[build_selection.py](file:///d:/projects%20from%20antigravity/math%20conclusion/bsd_mining/build_selection.py)

---

## 一、全库家底摸底统计

对已检出的 **36,691 个** BSD 相关 `.lean` 文件（共 **660.1 万行**代码）进行了 AST 级顶层命令切分与作用域追踪，共提取出 **547,338 条** `theorem` / `lemma`：

| 主线 (Family) | 涵盖目录 | 文件行数 | 总定理数 | Gold 精品 | Silver 优质 | Bronze 普通 | 剔除 (平凡/包装/重复/sorry) |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| **WeakBSD_Q**<br/>($\mathbb{Q}$ 上弱 BSD 秩相等) | `NumberTheory/BSD`、`EllipticRank` | 2,331,134 | 203,186 | **494** | 6,943 | 79,609 | 116,140 |
| **StrongBSD_Q**<br/>($\mathbb{Q}$ 上强 BSD 与 Sha 有限性) | `EllipticCurve`、`ShaFiniteness` | 130,792 | 10,880 | **33** | 448 | 4,577 | 5,822 |
| **NumberFieldBSD_AV**<br/>(数域阿贝尔簇强 BSD) | `BirchSwinnertonDyer`、`ShaAV`、`AbelianVariety` | 4,139,200 | 333,272 | **1,927** | 16,628 | 135,356 | 179,361 |
| **合计** | **36,691 个 `.lean` 文件** | **6,601,126** | **547,338** | **2,454** | **24,019** | **219,542** | **301,323 (55.1%)** |

### 关键发现 1：超过一半是必须过滤的“噪声/水引理”
- **298,964 条（54.6%）** 为 1~3 行单步 `simp` / `exact` / `rfl` / `rw` 的平凡辅助引理（`Excluded:trivial`）；
- **2,275 条** 为直接调用 `*Impl` / `*Aux` 的薄包装器（`Excluded:wrapper`）；
- **49 条** 为跨模块完全相同的重复陈述（`Excluded:duplicate`）；
- **35 条** 含 `sorry`（`Excluded:sorry`）。
- 如果不做阶段 1 质量过滤直接抽样，超过一半算力会浪费在毫无推理深度的机械粘合代码上。

### 关键发现 2：依赖关系极其干净（重大利好！）
- 尽管 `openai-math/lean/lakefile.lean` 声明了 30+ 个外部第三方 Git 仓库（如 `iut`、`carleson`、`SphereEversion` 等），但扫描全部 36,691 个 BSD 文件的 `import` 后发现：**BSD 代码库完全不依赖任何第三方外部数学仓，外部依赖 100% 只有标准 `Mathlib`（加 `Lean`/`Std`）！**
- 在 **2,454 条 Gold 定理**中，有 **2,088 条（85.1%）** 当前在本地已拥有完整的传递 `OAI.*` 依赖闭包（`pure_mathlib_ready = true`），**只要配好单个 `Mathlib` 预编译缓存即可直接编译与回放**。
- 剩余未检出的内部 `OAI.*` 依赖共 915 个模块，其中 **89.5%** 集中在两个同仓子目录：`OAI.NumberTheory.RankCircuits`（605 个）和 `OAI.NumberTheory.HeckeWeil`（214 个），后续如需全量回放，只需一行 `git sparse-checkout add` 补齐这两个目录即可。

---

## 二、“优质有价值定理”的打分与筛选标准

为了让训出的模型具备**通用形式化数学推理能力**（而不是死记硬背该仓库特有的内部黑盒宏），我们从 6 个维度构建了满分 100 分的评分函数：

$$\text{Score} = 30 C + 20 S + 25 G + 15 I + 10 D - 15 P$$

1. **证明复杂度 $C \in [0, 1]$（权重 30）**：对数刻度衡量非空证明行数（甜点区 15~120 行，超过 600 行适度降权）。
2. **结构化推理步骤 $S \in [0, 1]$（权重 20）**：统计 `have`、`obtain`、`suffices`、`calc`、子目标占位符 `?_` 与分支归纳 `cases/induction` 的数量——**直接决定能否切分出高质量的 Bridge（桥接）与 Continuation（续写）题型**。
3. **Mathlib 概念接地度 $G \in [0, 1]$（权重 25）**：命题陈述中属于标准 Lean 4 / Mathlib 数学概念（如 `Gal(L/K)`、`CompactSpace`、`Ideal.IsMaximal`、`Matrix`、`WeierstrassCurve`、`Finset` 等）的比例。接地度越高，定理越独立、越能迁移到 `miniF2F` / `ProofNet` 等通用基准。
4. **库内重要度/被引用数 $I \in [0, 1]$（权重 15）**：该定理名在全库被调用的频次（对短通用英文名做 0.2 折防虚高校准）。
5. **自然语言文档 $D \in \{0, 1\}$（权重 10）**：是否带有 `/-- ... -/` 数学说明（天然可用于构造 **Hinted-proof** 提示题型）。
6. **私有黑盒 Tactic 惩罚 $P \in [0, 1]$（扣分项 -15）**：识别出仓库自定义的 90+ 个领域专用 tactic（如 `is_internal`、`standardize`、`rwₒ`、`trop`、`dlinarith`、`powerlog` 等），重度依赖内部宏的证明会被降权或踢出 Gold。

**Gold 分层硬门槛**：`Score >= 60`、Mathlib 接地度 `>= 0.60`、证明行数 `6..400` 行、私有 tactic 占比 `<= 20%`、非平凡、无 `sorry`、陈述去重。

---

## 三、已产出的精选数据集清单

所有产出文件均保存在 `bsd_mining/out/` 目录下：

| 文件 | 条数 | 用途说明 |
| :--- | ---: | :--- |
| [selected_4500.jsonl](file:///d:/projects%20from%20antigravity/math%20conclusion/bsd_mining/out/selected_4500.jsonl) | **4,500** | **主目标父定理集**（对标 Riemann-8K 的 4,139 个父定理）：包含 2,452 条 Gold + 2,048 条高接地度分层 Silver（单文件上限 6 条防垄断；其中 3,625 条已具备纯 Mathlib 完整依赖闭包）。经 5 类题型展开 + 多教师采样后，预计可产出 **8,000 ~ 12,000 条** 高质量验证 SFT 数据（`BSD-8K` / `BSD-10K`）。 |
| [pilot_100.jsonl](file:///d:/projects%20from%20antigravity/math%20conclusion/bsd_mining/out/pilot_100.jsonl) | **100** | **阶段 2 首发试验田**：100% 纯 Mathlib 就绪、**0 私有 tactic**、全部具备 `>=2` 个中间引理步骤（100% 适配 Bridge 题型），均匀覆盖 33 个子模块，适合先低成本跑通 Replay + 教师采样全链路。 |
| [candidates_gold.jsonl](file:///d:/projects%20from%20antigravity/math%20conclusion/bsd_mining/out/candidates_gold.jsonl) | **2,454** | 全量 Gold 级精品定理（带完整源码、局部 `variable/open` 上下文、文档注释与依赖标记）。 |
| [candidates_silver.jsonl](file:///d:/projects%20from%20antigravity/math%20conclusion/bsd_mining/out/candidates_silver.jsonl) | **24,019** | 全量 Silver 级储备定理池（后续如需扩展到 `BSD-20K+` 可随时按需抽取）。 |
| [gold_preview.md](file:///d:/projects%20from%20antigravity/math%20conclusion/bsd_mining/out/gold_preview.md) | 前 80 条 | Top-80 Gold 定理的可读 Markdown 代码预览，便于人工抽检质量。 |
| [summary.json](file:///d:/projects%20from%20antigravity/math%20conclusion/bsd_mining/out/summary.json) | 汇总指标 | 全库组件分布、tactic 频次、缺失模块清单等完整统计数据。 |

### `selected_4500.jsonl` 的 5 类 Riemann-8K 题型适配覆盖度
- **Whole-proof（完整证明）**：4,471 条（99.4%）
- **Continuation（续写证明）**：4,391 条（97.6%）
- **Bridge（桥接练习，含多个 `have/obtain/suffices` 子目标）**：4,171 条（92.7%）
- **Repair（报错修复练习）**：4,391 条（97.6%）
- **Hinted-proof（原生带 `/-- ... -/` 数学提示）**：1,317 条（29.3%，其余可由教师模型根据参考证明生成高层策略提示）

---

## 四、精选 Gold 定理样本展示（人工抽检示例）

从 [gold_preview.md](file:///d:/projects%20from%20antigravity/math%20conclusion/bsd_mining/out/gold_preview.md) 中可以看到，筛出的高分定理具备极佳的数学通用性与清晰的中间步骤：

1. **`compact_galois`（得分 90.63，接地度 1.0，44 行，7 个 `have` + 10 个 `obtain`）**
   - **命题**：`theorem compact_galois [Algebra.IsAlgebraic K L] : CompactSpace Gal(L/K)`
   - **价值**：无完美域假设下伽罗瓦群 Krull 拓扑的紧致性证明，通过超滤子（Ultrafilter）在有限子扩域上的一致性构造全局自同构，每一步 `have agree` / `have atVal` 都是绝佳的 **Bridge（中间引理构思）** 训练素材。
2. **`Residual.support`（得分 88.45，接地度 1.0，44 行，全库被引用 5,347 次）**
   - **命题**：有限群上通过线性形式非零支集的少量平移覆盖整个群的基数不等式（`Nat.card G <= m * {x | f (q x) != 0}.ncard`）。
   - **价值**：极小覆盖集选取 + 单射构造（`s -> Bool` 映射）+ 满射计数，兼具群论、线性代数与组合计数推理。
3. **`Affine.specializes`（得分 87.37，接地度 1.0，28 行，9 个 `have` + 1 个 `suffices`）**
   - **命题**：有限群作用下不变子代数与固定次数极大理想的稠密专门化存在性定理（Noether 归一化 + 整扩张与标量塔推理）。
4. **`MonodromyImpl.visible`（得分 86.48，接地度 1.0，60 行，4 个 `have` + 2 个 `suffices`）**
   - **命题**：赋范域上幂零扰动或小幂次矩阵的单值性刚性引理（利用 `suffices main` 归约 + 几何级数恒等式导出范数矛盾）。
5. **`WeakBSD_Q` 代表：`exists_coset_factor`（得分 86.16，接地度 1.0，40 行，`pure_mathlib_ready = true`）**
   - 来自弱 BSD 主线 `OAI/NumberTheory/BSD/C07/Separator/Selector.lean`，零缺失依赖，直接可编译回放。

---

## 五、下一步行动建议（进入阶段 2：轻量环境配置与 Replay 回放）

得益于阶段 1 发现**“BSD 仅依赖标准 Mathlib、无需 `lakefile.lean` 中其余 30+ 个第三方外部仓”**，阶段 2 可以采用**极简独立工程方案**，省去数小时无关依赖编译：

1. **构建精简版验证工程**（只保留 `mathlib @ d13f23b7...` 单一依赖 + `lake exe cache get` 拉取官方预编译缓存）；
2. （可选）用 `git sparse-checkout add` 补齐 `OAI/NumberTheory/RankCircuits` 与 `OAI/NumberTheory/HeckeWeil` 两个内部目录，使全量 4,500 条候选定理的传递依赖覆盖率接近 100%；
3. 先在 **[pilot_100.jsonl](file:///d:/projects%20from%20antigravity/math%20conclusion/bsd_mining/out/pilot_100.jsonl)（100 条精品试验田）** 上跑通 **Lean 4 原生 Replay 中间态提取 -> 5 类练习题自动切分**！
