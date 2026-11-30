# 《Lean 形式化导读》

**ERH 证书仓库（`erh-totally-real`）的中文阅读指南**

- 仓库快照：commit `c578e9b`（`git rev-parse HEAD` 输出 `c578e9b1b80b7d649bde82eb8f0ff02d176ae301`），与论文 Appendix A 所引提交一致。
- 对照论文：`/root/workspace/erh/erh-preprint/`（英文源）与 `/root/workspace/erh/zh/paper-zh.pdf`、`zh/sections/`（中文译本）。
- 配套中文注释版：`zh/lean-annotated/`（30 个 Lean 文件，见 §7）。
- 写作日期：2026-11-30。凡本导读无法从文件或论文核实的事实，一律标「未核实」。
- 环境说明：本机**未安装** Lean 工具链（`command -v lake`、`command -v lean` 均为空，无 `~/.elan`），仓库**未编译**（无 `.lake/`，且被 `.gitignore` 排除）。因此本导读不含任何编译或 `#print axioms` 的运行结果，只做源码与论文的静态核对。

---

## 0. 如何使用本导读

三类读者的建议路径：

1. **数学读者**（想了解形式化覆盖了什么）：读 §1、§4、§5.1、§6、§8，再按 §7.3 的顺序翻注释版 `main.lean`、`external.lean`。
2. **形式化读者**（想读 Lean 代码）：读 §2、§3、§5、§7，然后直接从 `zh/lean-annotated/main.lean` 进入，沿 import 图回溯。
3. **审稿/审计读者**（想核对证书边界）：读 §2.2、§4.3、§6、§8，并复核附录 A 中列出的核对命令。

阅读约定：

- Lean 标识符一律用反引号，如 `LiteratureERH.totallyReal_normTwist`。
- 论文结果**只用 label 引用**（如 `thm:intro-main`、`thm:lit-dk`），不硬编码定理编号——编号依赖最终排版，label 在源码中唯一且稳定。
- 「✅ 已核对 / ◐ 部分核对 / ○ 未核实」是 §6 的匹配等级，判据见 §6.0。

---

## 1. 仓库概况

### 1.1 规模（实测）

| 项目 | 数量 | 核实命令 |
|---|---|---|
| Lean 文件总数 | **2,613** | `find . -name '*.lean' -type f \| wc -l` |
| Lean 代码总行数 | **1,332,471** | `find . -name '*.lean' -type f -print0 \| xargs -0 cat \| wc -l` |
| `lean/` 下文件 | 2,611 | 同上，限制在 `lean/` |
| `lean/` 下行数 | 1,332,287 | 同上 |
| 仓库根 `main.lean` / `external.lean` | 94 / 90 行 | `wc -l` |
| `lean/Lib`（通用库层） | 1,107 文件 / 474,852 行 | `find lean/Lib ...` |
| `lean/New`（本项目层） | 1,503 文件 / 857,419 行 | `find lean/New ...` |
| `lean/Statements.lean` | 1 文件 / 16 行 | `wc -l` |
| `New/LiteratureInputs` | 25 文件 / 2,461 行 | `find ... -name '*.lean' \| wc -l` |

这与论文 Appendix A（`sec:verification`）所述「2,613 个 Lean 文件、约 133 万行」一致。规模主要来自 `Lib` 的通用数学库与 `New` 中大型证明工程，而不是证书入口本身——**证书入口与文献适配层（`main.lean` + `external.lean` + `New/LiteratureInputs`）合计只有约 2.5 千行**；归约层（`New/Reduction` 等）是另一大块，见 §5。

### 1.2 配置（逐项实测）

`lean-toolchain`：

```
leanprover/lean4:v4.36.0
```

`lakefile.toml` 关键项：

| 配置 | 值 |
|---|---|
| 项目名 | `GRH` |
| `srcDir` | `"."` |
| `defaultTargets` | `["LiteratureInputs"]` |
| `moreLeanArgs` | `["--tstack=400000"]` |
| `leanOptions` | `autoImplicit = false`、`relaxedAutoImplicit = false`、`maxSynthPendingDepth = 3`、`pp.unicode.fun = true`、`maxHeartbeats = 4000000` |
| `lean_lib` | `Lib`（`globs = ["Lib.+"]`）、`New`（`globs = ["New.+"]`）、`Statements`、`LiteratureInputs`（`srcDir = "."`，`roots = ["external", "main"]`） |
| 直接依赖 1 | `mathlib`，rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| 直接依赖 2 | `dedekind_zeta`（AxiomMath/DedekindZetaZeroFree），rev `15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4` |

`lake-manifest.json` 另外固定了传递依赖：`FiniteAbelianGlobalReciprocityv2`（`dedekind_zeta` 仓库内的 path 依赖）、`TauCeti`、`plausible`、`LeanSearchClient`、`importGraph`、`proofWidgets`、`aesop`、`Qq`、`batteries`、`Cli`（具体版本见 manifest）。论文 Appendix A 说「唯一依赖是固定版本的 Mathlib 与 Cureton–Thorner 的公开形式化」，与 lakefile 的两个直接 require 相符；更细的依赖树以 `lake-manifest.json` 为准。

### 1.3 来源与许可

- 许可：Apache 2.0（见 `LICENSE`）。
- `NOTICE`：本仓库是对 Levent Alpöge 的 GRH Lean 证明（readable edition，Copyright 2026 Anthropic, PBC）的改写；`src/Statements.lean` 与 `src/Main.lean` 中五条定理的名字与类型「原样沿用」。
- `ATTRIBUTION.md`（约 41 KB）：逐条列出从 Mathlib 改写/借用的声明与 Mathlib 对应文件（Mathlib commit `56a0058...`）。
- **路径差异（值得注意）**：`NOTICE` 与 `ATTRIBUTION.md` 使用旧布局 `src/...`，当前仓库把库放在 `lean/...`。两者的一一对应关系本导读**未核实**，引用时以当前仓库路径为准。

### 1.4 源码可得性与构建产物

仓库**不含**构建产物：`.gitignore` 排除 `.lake/`、`.build-receipts/`、`.verification/`。本机也没有 `.lake/`，即依赖（Mathlib 等）从未下载、项目从未编译。本导读所有结论来自读源码，而非运行 Lean。

---

## 2. 构建与公理审计

### 2.1 构建

标准流程（仓库 README「Building」节，需先装好 `elan` 并联网拉取依赖）：

```bash
cd /root/workspace/erh/erh-totally-real
lake build                 # 默认目标 LiteratureInputs：只构建 external.lean 与 main.lean
lake build Lib             # 构建通用库（体积与耗时大得多；命令按 lakefile 的 lean_lib 名推断）
```

`defaultTargets = ["LiteratureInputs"]` 且该 library 的 `roots = ["external", "main"]`，所以**只构建证书入口**时，Lake 会连带编译其 2,612 个依赖模块（论文 Appendix A §A.3 的原话），但不构建无人引用的模块。完整的 `lake build Lib New` 会构建约 133 万行代码，本导读**未执行**（本机无工具链）。

### 2.2 公理审计（关键检查）

审计某条公开定理用了哪些公理，标准做法是在一个 `import main` 的临时文件里使用 `#print axioms`：

```lean
-- audit.lean（放在仓库根目录，或随便一个能被 lake 解析的目录）
import main

#print axioms LiteratureERH.totallyReal_normTwist
#print axioms LiteratureERH.totallyReal_poleRemovedZeta
#print axioms LiteratureERH.totallyReal_uniformSign
#print axioms LiteratureERH.cm_normTwist
#print axioms LiteratureERH.cm_poleRemovedZeta
#print axioms LiteratureERH.centralConj_normTwist
#print axioms LiteratureERH.centralConj_poleRemovedZeta

-- 也可以直接看三条公理本身：
#print axioms External.averagedColmez
#print axioms External.dasguptaKakde
#print axioms External.dkswDyadicUnits
```

```bash
lake env lean audit.lean
```

**预期结果**（依据论文 Appendix A §A.3 的文字，本机未运行）：七条定理每条都只依赖六条公理——Lean 标准三条 `propext`、`Classical.choice`、`Quot.sound`，加上 `External.averagedColmez`、`External.dasguptaKakde`、`External.dkswDyadicUnits`；没有 `sorry`，没有其它公理。

### 2.3 本机状态

| 检查 | 结果 |
|---|---|
| `command -v lake` / `command -v lean` | 均为空（未安装/不在 PATH） |
| `~/.elan` | 不存在 |
| 仓库 `.lake/` | 不存在 |
| 能否运行 `lake build` / `#print axioms` | **不能**；本导读不含运行验证 |

### 2.4 无工具链时的静态替代检查

没有 Lean 也能做的核对（本导读实际执行过）：

1. **公理声明位置**：`grep -rn '^axiom ' --include=*.lean .` 只命中 `external.lean` 的 3 条（第 40、60、84 行）；与「唯一允许声明公理的文件」一致。
2. **`sorry` 检查**：全仓库 `grep -rn '\bsorry\b'` 仅两处，且都在注释里（`RatLevelSurj.lean`、`Targets.lean` 的「无 sorry」说明文字），代码中没有 `sorry`。
3. **注释版代码一致性**：`zh/check_lean_comments.py` 去掉注释后逐行比较，30 个中文注释版全部 PASS（见 §7）。

---

## 3. 目录分层

### 3.1 顶层

```
erh-totally-real/
├── README.md            # 主结果表、三条假设、构建与 #print axioms 说明
├── NOTICE / LICENSE / ATTRIBUTION.md
├── lakefile.toml        # 项目定义（见 §1.2）
├── lake-manifest.json   # 依赖锁定
├── lean-toolchain       # leanprover/lean4:v4.36.0
├── main.lean            # 七个公开主定理（证书出口）
├── external.lean        # 三条文献公理（唯一允许 axiom 的文件）
├── docs/averaged-colmez.md   # 平均 Colmez 的源→Lean 字典（唯一 docs 文件）
└── lean/
    ├── Lib/             # 通用数学库层
    ├── New/             # 本项目 ERH 层
    └── Statements.lean  # 沿用上游 GRH 形式化的命名命题（16 行）
```

### 3.2 三大部分

- `lean/Lib/`：**通用库层**（1,107 文件 / 474,852 行），按数学主题组织（阿代尔、CM、类域论、Galois 表示、Shimura 簇、Weil 表示……）。`Lib/Base.lean`（17 行）导出矩阵共轭转置的基础引理，除 `Lib/Speed.lean` 外所有文件都（直接或间接）导入它；`Lib/Speed.lean`（77 行）只做实例优先级与 simp 速度设置，**不引入任何公理**，其模块文档明确说「即使清空此文件，其余文件仍能编译，只是更慢」。
- `lean/New/`：**本项目 ERH 层**（1,503 文件 / 857,419 行），承载全实域扩张的新证明：CM 模型与高度、theta 截面、整除性、上界、跨度、归约与主不等式。
- `lean/Statements.lean`：4 个命名 `Prop`，沿用上游 GRH 形式化的陈述：`RiemannZetaZerosOnLine`、`DirichletLNonvanishingRightOfHalf`、`DirichletLZerosOnLine`、`PrimitiveDirichletLZerosOnLine`（注意：本文件只有 4 个 `def`；`NOTICE` 提到「五条定理」，可能是旧布局 `src/Main.lean` 的计数，**未核实**其对应关系）。

### 3.3 `Lib/` 子目录职责（18 个）

数字为「文件数/行数」，职责据各目录模块文档标题概括：

| 目录 | 规模 | 职责（概述） |
|---|---|---|
| `Lib/Adelic` | 54 / 28,912 | 阿代尔环：加法特征、Haar 测度、有理格、有限阿代尔、迹公式基础 |
| `Lib/Analytic` | 15 / 14,379 | 解析工具：整 L-函数、素数定理、Pólya–Vinogradov、零点对称性、二次扭 |
| `Lib/CM` | 160 / 44,075 | 复乘：theta 函数、Chowla–Selberg、Faltings 高度、CM 曲线/格、扭点整性（`Integrality/TorsionValues.lean` 等） |
| `Lib/ClassField` | 55 / 43,627 | 类域论：Hecke L-函数、Artin 互反、局部-整体相容、Grünwald–Wang 等 |
| `Lib/Cohomology` | 30 / 20,617 | 函子点 Ext 上同调及其比较判据 |
| `Lib/Cyclotomic` | 5 / 4,068 | Kolyvagin 导数类、Stickelberger 与奇部上界 |
| `Lib/DiscreteSeries` | 40 / 25,161 | 实酉群 G₁、幂幺坐标、Bessel 函数、Haar 测度 |
| `Lib/GLn` | 13 / 8,675 | GL(n+1)→GL(n)×GL(1) 的整分支映射与范数界 |
| `Lib/GaloisRep` | 35 / 21,807 | 基变换步骤、Hecke 算子族、Selmer 模、附着表示 |
| `Lib/General` | 137 / 53,707 | 通用代数/数论：整闭包、adic 完备化、系数环、全实基、Fitting 张量等 |
| `Lib/GroupScheme` | 101 / 35,584 | 群概形与形式群：立方结构、形式参数下的幂级数整性 |
| `Lib/LocalGL` | 13 / 9,623 | 有限域上 GL_n 的 cuspidal 类函数、Hall 代数、Mackey 公式 |
| `Lib/PadicComparison` | 18 / 11,855 | 导出完备化、adic 比较、晶体比较（étale 图表上的双射） |
| `Lib/PadicHodge` | 24 / 17,122 | W(𝔪^♭)、Artin–Schreier 序列、Bloch–Kato 晶体余类 |
| `Lib/Shimura` | 283 / 74,301 | 阿贝尔概形、CM 除法点、Shimura 簇、Néron 模型相关（最大子目录） |
| `Lib/SiegelWeil` | 27 / 15,331 | Weil 表示、Lagrangian、零项与强逼近 |
| `Lib/Tate` | 25 / 4,473 | 阿代尔基变换、按位点的局部域与完备化（该目录模块文档风格不同，职责据文件名与内容概括） |
| `Lib/Weil` | 70 / 41,441 | 定酉群间的 theta 提升、jet 的代数提升、Weil 表示与周期 |

### 3.4 `New/` 子目录职责（11 个 + 顶层文件）

| 目录 | 规模 | 职责（概述） |
|---|---|---|
| `New/Appendix` | 9 / 5,015 | 附录型技术估计：离散系列系数的 Gaussian 形状等 |
| `New/BrumerStark` | 45 / 13,043 | Brumer–Stark 相关：特征分量上的整插值、Hilbert Eisenstein 族系数 |
| `New/Colmez` | 147 / 27,997 | Colmez 侧：标记高度、共轭 Fock 坐标、平均高度与标记尺度的比较 |
| `New/Congruences` | 367 / 127,766 | 同余/奇类：Deligne–Ribet、Stickelberger、奇类上界 `Y_e`、Selmer 层（**子文件最多的目录**） |
| `New/Derivatives` | 587 / 434,482 | theta 截面的导数/整除性/真空（vacuum）、标记截面与局部形式群估计（**行数最多**） |
| `New/Determinant` | 33 / 22,997 | 行列式比较：扭格、协体积/指数、Theorem C（整形式是长的） |
| `New/LiteratureInputs` | 25 / 2,461 | **文献输入适配层**：三条公理 → 证明使用的输入（见 §5.2） |
| `New/OneLift` | 24 / 20,918 | 单个 lift 的行列式与第一列坐标、三次交换的数据 |
| `New/Reduction` | 111 / 80,308 | 归约：数据存在性（`Data/`）、格与高度（`Lattices/`）、解析端点（`Zeros/`）、主不等式、单侧界、端点装配 |
| `New/Spanning` | 95 / 71,624 | 跨度/Bessel 系统：长度与范数界、格基、判别式 |
| `New/UpperBound` | 59 / 50,399 | 上界：不变量和、p 进 gauge、theta 提升链的界 |
| 顶层 `New/Targets.lean` | 409 行 | 内部 Roadmap 的命名目标 `Prop`（Target1/2/3/5…），把尚未无条件证明的输入显式命名（见 §7） |

`New/Reduction` 的三个子目录：`Data/`（37 文件，`Parameters`、`Data`、标度、层素数与数据存在性）、`Lattices/`（4 文件，余长度、高度、扭格）、`Zeros/`（17 文件，素理想定理、凸性、对数导数、二次扭、theta fold、单侧判据）。

---

## 4. 三条公理与七个主定理

### 4.1 三条外部公理（`external.lean`，唯一允许 `axiom` 的文件）

`external.lean` 的模块文档规定：这是**唯一**允许声明数学公理的文件；每条声明必须附「确切出处 + 到 Lean 对象的受检字典」；公开结论通过适配器依赖它们，而不是把它们当作定理参数；派生项目谓词（如 `LayerUnitSpecialization`、`OddRayClassSpecializations`）**不得**被公理化。

| Lean 公理 | 数学内容 | 原始出处（文件内逐字记载） | 论文 label |
|---|---|---|---|
| `External.averagedColmez` | 对构造出的 CM 宿主，所有 CM 型上 Faltings 高度的平均等于 `-(1/2)·Re(L'/L)(0,η) - (1/4)·log(|disc F|/|disc k|)` | Yuan–Zhang, *On the averaged Colmez conjecture*, Ann. of Math. **187** (2018), Theorem 1.1；并附 2023 勘误（Ann. of Math. **198** (2023), `10.4007/annals.2023.198.2.8`） | `thm:lit-colmez` |
| `External.dasguptaKakde` | 奇素数 `ℓ ≠ 2`：光滑化 Stickelberger 元素的对合落在减号群环 `ℤ[1/2][G]/(1+c)` 上完整反线性对偶的第零 Fitting 理想中 | Dasgupta–Kakde, *On the Brumer–Stark conjecture*, Ann. of Math. **197** (2023), Theorem 1.3, equation (6)（作者 PDF 2022-02-15 版，印刷版第 3–6 页） | `thm:lit-dk` |
| `External.dkswDyadicUnits` | 二进层 `H = E(μ_{2^b})` 上：完全分裂素数存在满足 DKSW 单位定理三条性质（`|u|_w = 1`、特征读数为部分 zeta 值、`T` 处 `≡1`）的单位 | Dasgupta–Kakde–Silliman–Wang, *The Brumer–Stark Conjecture over Z*, arXiv:2310.16399v1, Theorem 1.1 与 equation (3)（印刷版第 3–4 页） | `thm:lit-dksw-unit` |

配套的「源→Lean 字典」文件：平均 Colmez 见 `New/LiteratureInputs/AveragedColmez.lean` 与 `docs/averaged-colmez.md`；DK 见 `New/LiteratureInputs/DasguptaKakdeLiteral.lean` 与 `New/LiteratureInputs/BrumerStarkTheta.lean`；DKSW 见 `New/LiteratureInputs/DyadicUnitStatement.lean` 及 `Dyadic*` 系列。

论文 Appendix A §A.2 对三条假设的叙述与上表一致：`averagedColmez` 是 Yuan–Zhang 定理在参数 `P` 上的特化；`dasguptaKakde` 按印刷版陈述（完整 `ℤ[1/2][G]/(1+c)`、完整对偶、`x ↦ x^#` 对合）；`dkswDyadicUnits` 是 DKSW 单位定理在二进层上的特化，formal proof 用单位定理（而非 DKSW 定理 1.2 的 Fitting 版本）处理素数 2。

### 4.2 七个公开主定理（`main.lean`）

`main.lean` 在命名空间 `LiteratureERH` 中陈述七个**不含文献假设参数**的定理，结论都是「半平面 `Re ρ > 1/2` 内整 L-函数非零」：

| Lean 定理 | 结论（简写） | 论文 label | README 表 |
|---|---|---|---|
| `totallyReal_normTwist` | 全实 `k`、任意 Dirichlet 特征 `χ`：`L_k(s, χ∘N_{k/ℚ}) ≠ 0` | `thm:intro-main` | 有 |
| `totallyReal_poleRemovedZeta` | 全实 `k`：`(s-1)ζ_k(s) ≠ 0`（去极点） | `cor:intro-dedekind` | 有 |
| `totallyReal_uniformSign` | 全实 `k`、一致符号（全偶/全奇）窄射线类特征 `ξ`：`L_k(s,ξ) ≠ 0` | `thm:intro-uniform` | 有 |
| `cm_normTwist` | CM 域 `K`、任意 `χ`：`L_K(s, χ∘N_{K/ℚ}) ≠ 0` | `thm:intro-cm` | 有 |
| `cm_poleRemovedZeta` | CM 域 `K`：`(s-1)ζ_K(s) ≠ 0` | `thm:intro-cm` | 有 |
| `centralConj_normTwist` | 带「每个嵌入下都是复共轭」的自同构的 `K`：同上 | `thm:intro-cm`（最一般形式） | 有 |
| `centralConj_poleRemovedZeta` | 上述 `K` 的 `(s-1)ζ_K(s) ≠ 0` | `thm:intro-cm` | 有 |

另有两条**辅助定理**（不属于七个主定理，README 也未列出）：`dyadicInput`（DKSW 单位 → `ERH.DKSWAtTwoInput`）与 `arithmeticInputs`（把二进与奇素数两条输入合并为 `ERH.IntegralBrumerStarkInput`）。它们把三条公理聚合为 §4 命题 `prop:odd-length` 所需的算术输入。

约定：`entireRayHeckeL` 是**去极点**的整 L-函数（主特征时即 `(s-1)L(s)`），不含伽马因子——这与论文 `eq:intro-entire-hecke` 的定义一致，也是 §9 讨论的一个易混点。

### 4.3 依赖边界

论文 Appendix A §A.3 的核对表（本导读未运行、只转述其结论）称七条定理各自依赖**恰好六条公理**：`propext`、`Classical.choice`、`Quot.sound` 与上述三条；无 `sorry`，无其它公理。`main.lean` 的模块文档同样声明：依赖报告中出现的具名外部公理就是本项目的条件性边界。

---

## 5. 证明链与模块导读

### 5.1 总览

```
external.lean                  三条文献公理（唯一 axiom 文件）
      │
      ▼
New/LiteratureInputs/          适配器层（25 文件 / 2,461 行）：
  ├─ 平均 Colmez 线：AveragedColmez → ExternalAdapters
  ├─ DK 线：DasguptaKakdeLiteral → DasguptaKakdeCyclic → BrumerStarkStage
  │         → BrumerStarkCofinal → DasguptaKakde
  │         对偶基础设施：BrumerStarkDual → BrumerStarkPrimaryDual
  │         → BrumerStarkFullDualFitting → FullDualAction / FullDualTensor
  │         → LayerQuotient / RayClassDualAction / RayClassFitting
  │         派生谓词：BrumerStark.lean；字面元素：BrumerStarkTheta.lean
  ├─ DKSW 线：DyadicUnitStatement → DyadicUnitAdapter → Dyadic*
  └─ Endpoints.lean（显式假设版的条件端点）
      │
      ▼
New/Reduction/ + New/Determinant/ + New/OneLift/ + New/Spanning/ + New/UpperBound/
  ├─ Reduction/Data：Parameters 与 Data 的存在性、标度与层素数
  ├─ Determinant：扭格、协体积/指数、Theorem C
  ├─ Reduction/MainInequality：主不等式（定理 A/B/C 合成）
  ├─ Reduction/Zeros：素理想定理、零点密度、theta fold、单侧判据
  ├─ Reduction/OneSidedBound：单侧界 → 半平面非零（含 CM/中心共轭归约）
  ├─ Reduction/BlockOddClasses：ERH.main_of_brumerStark（单一归约定理）
  └─ Reduction/EndpointInputs：ERH.main_of_thetaModel_cubicalSections（唯一选定端点）
      │
      ▼
main.lean                      七个公开主定理
```

### 5.2 第一层：`New/LiteratureInputs`（25 文件）

这一层是「薄适配层」，按数学来源分四组：

**（a）平均 Colmez 线（2 文件）**

- `AveragedColmez.lean`（52 行）：定义命题接口 `ERHLiteratureInputs.AveragedColmez`；它是 `External.averagedColmez` 的结论类型。
- `ExternalAdapters.lean`（15 行）：`averagedColmez_from_external`——把公理实例化并经 `averagedColmez_to_hAvg` 转为 ERH 的几何输入 `ERH.YuanZhangAveraged`（Galois 不变性由已证几何引理提供）。`main.lean` 的几何输入即来自这里。

**（b）DK（Dasgupta–Kakde，奇素数）线（15 文件）**

- `DasguptaKakdeLiteral.lean`（165 行）：DK Theorem 1.3 equation (6) 的字面转录：`DKRayClass`/`DKRayDual`（完整 `ℚ/ℤ` 对偶）、`dkRayDualRepresentation`（实际 Galois 表示）、`dkRayDualIdelicEquiv`（idèle 商等价）、`dkLayerAdmissible`（DK §1 的域/分歧/光滑化条件）、`DK13LayerStatement`（`External.dasguptaKakde` 的结论类型）。
- 字面元素与循环呈现：`BrumerStarkTheta.lean`（218 行，光滑化 Stickelberger 字 `dkClassWord` 与 `θ^#`）、`DasguptaKakdeCyclic.lean`（231 行，减号对偶 Fitting → 有限深度循环多项式呈现）。
- 对偶基础设施：`BrumerStarkDual.lean`（116 行，有限系数 ↔ `Q/Z` 系数）、`BrumerStarkPrimaryDual.lean`（173 行，完整对偶 → 有界主对偶的满射）、`BrumerStarkFullDualFitting.lean`（104 行，Fitting 传递）、`FullDualAction.lean`（128 行）、`FullDualTensor.lean`（95 行）、`LayerQuotient.lean`（62 行）、`RayClassDualAction.lean`（87 行）、`RayClassFitting.lean`（80 行）。
- 阶段与派生谓词：`BrumerStark.lean`（92 行，派生特化 `RayClassFittingSpecialization`/`LayerUnitSpecialization`/`OddRayClassSpecializations`，**不是印刷版定理**）、`BrumerStarkCofinal.lean`（69 行，完整对偶 Fitting → 有限深度特化）、`BrumerStarkStage.lean`（37 行，Parameters 阶段适配）、`DasguptaKakde.lean`（63 行，公理 → `ERH.DasguptaKakdeOddInput`）。

**（c）DKSW（素数 2）线（7 文件）**

- `DyadicUnitStatement.lean`（61 行）：DKSW 单位定理在二进层上的特化命题（`External.dkswDyadicUnits` 的结论类型）。
- `DyadicUnitAdapter.lean`（43 行）：单位定理 → `BrumerStarkStatement 2`。
- 其余：`DyadicLiterature.lean`（84 行，方程 (3) 的 Fourier 反演）、`DyadicLValueDictionary.lean`（80 行，特征读数字典）、`DyadicUnitCoefficients.lean`（69 行）、`DyadicPrimeOrbit.lean`（147 行）、`DyadicSplitStabilizer.lean`（93 行）。

**（d）汇合（1 文件）**

- `Endpoints.lean`（97 行）：显式假设版本的条件端点（`hColmez`、`h₂`、`hodd` 作为变量），证明七个结论；它**不引入公理**，是「条件性归约边界」的展示。注意不要与 `New/Reduction/EndpointInputs.lean`（`main.lean` 实际使用的端点）混淆。

### 5.3 第二层：归约（`New/Reduction` 与配套目录）

| 模块 | 规模 | 在链中的作用 |
|---|---|---|
| `New/Reduction/Data/` | 37 文件 | `New.Parameters`（`q₀`、素数 `d`、CM 宿主 `P.F`、层 `P.E s`、`quadChar`）与 `New.Data`（标度、格、层素数）；`Data/Existence.lean` 证明「每个大 `x` 存在可容许数据」 |
| `New/Determinant/` | 33 文件 | 扭格与行列式比较；Theorem C（`integral_forms_long`，整形式是长的） |
| `New/UpperBound/` | 59 文件 | 上界一侧：不变量和、p 进 gauge、theta 提升链、大小估计 |
| `New/OneLift/` | 24 文件 | 单 lift 的行列式、第一列坐标、三次交换的数据 |
| `New/Spanning/` | 95 文件 | 跨度：Bessel 系统、长度/范数界、格基、判据 |
| `New/Reduction/MainInequality.lean` | 409 行 | 主不等式：主量 ≤ (协体积+2·指数)/dim ≤ 主量 − (n/dim)·m·余项；定理 A/B/C 在此合成 |
| `New/Reduction/Zeros/` | 17 文件 | 素理想定理（`PrimeNumberTheorem`）、凸性/对数导数、二次扭、theta fold（`target1_choice_of_d` 无条件化）、单侧判据（`Criterion`） |
| `New/Reduction/OneSidedBound.lean` | 1,844 行 | 单侧界 → 半平面非零；含 `ERH.main_cm_of_totallyReal`、`ERH.main_of_centralConj_of_totallyReal` 的 CM/中心共轭归约 |
| `New/Reduction/BlockOddClasses.lean` | 3,501 行 | 单一归约定理 `ERH.main_of_brumerStark`：把 `ERH.main k` 归结为源剖面、整除性、真空、共轭数据、`IntegralBrumerStarkInput`、下界见证六个输入 |
| `New/Reduction/EndpointInputs.lean` | 534 行 | 唯一选定端点 `ERH.main_of_thetaModel_cubicalSections`：只需要几何输入 `hAvg` 与算术输入 `hBS` 两个假设；另有 `uniformSign_of_thetaModel_cubicalSections` 与仅依赖 `ThetaModel` 的基础版本 |

### 5.4 第三层：`main.lean` 的调用路径

| 定理 | 直接调用 | 输入来源 |
|---|---|---|
| `totallyReal_normTwist` | `ERH.main_of_thetaModel_cubicalSections` | 几何：`averagedColmez_from_external`（平均 Colmez 公理）；算术：`arithmeticInputs` |
| `totallyReal_poleRemovedZeta` | `totallyReal_normTwist`（`q=1, χ=1`） | 同上 |
| `totallyReal_uniformSign` | `ERH.uniformSign_of_thetaModel_cubicalSections` | 对每个全实域的几何/算术输入族 |
| `cm_normTwist` | `ERH.main_cm_of_totallyReal` + 模 `4q` 的全实域结论 | 论文 §6 的 Euler 乘积分解 |
| `cm_poleRemovedZeta` | `cm_normTwist`（`q=1, χ=1`） | 同上 |
| `centralConj_normTwist` | `ERH.main_of_centralConj_of_totallyReal` + 模 `4q` 的全实域结论 | 论文 `prop:central-ray` 的更一般自同构条件 |
| `centralConj_poleRemovedZeta` | `centralConj_normTwist`（`q=1, χ=1`） | 同上 |

### 5.5 论文 §4/§5 与 Lean 目录的对应（按模块文档推定，部分核对）

| 论文章节 | 主题 | 主要 Lean 目录 |
|---|---|---|
| §4.1（`subsec:theta-integral-readings`） | theta 线与积分读数、标记导数的高度 | `Lib/CM`、`New/Colmez`、`New/Derivatives/Vacuum`、`New/Derivatives/Field` |
| §4.2（`subsec:local-formal-groups`） | 局部形式群与标记指数 | `Lib/GroupScheme`、`New/Derivatives/Divisibility`、`New/Reduction/Physical*`、`Lib/Tate` |
| §4.3（`subsec:finite-denominators`） | 有限分母（jet 的分母与整除性） | `New/Congruences/FirstOrder/DenominatorBound.lean`、`New/Derivatives/Sharpness` |
| §4（`prop:odd-length` 等） | 奇类上界（奇 Selmer 群长度） | `New/Congruences/FirstOrder/OddClasses.lean`、`New/Congruences/FirstOrder/*`、`New/LiteratureInputs` |
| §5（`sec:reduction`） | 行列式比较、单侧估计、Landau 定理 | `New/Determinant`、`New/Reduction/MainInequality`、`New/Reduction/OneSidedBound`、`New/Reduction/Zeros`、`New/Spanning`、`New/UpperBound` |
| §6（`sec:scope`） | 一致符号、CM、中心共轭的归约 | `New/Reduction/OneSidedBound`（`main_cm_of_totallyReal` 等） |
| Appendix A（`sec:verification`） | 证书边界 | `main.lean`、`external.lean`、`New/LiteratureInputs` |

---

## 6. 论文命题/引理 ↔ Lean 声明对照

### 6.0 匹配等级与判据

- **✅ 已核对**：Lean 声明的结论与论文 statement 在文本上直接对应（同一数学断言、无中间转述），且本导读读过该声明的类型。
- **◐ 部分核对**：只能核对到「模块主题/命名/使用关系」层面，未逐字核对论文陈述；或 Lean 侧是同主题的更强/更弱形式。
- **○ 未核实**：在仓库中未定位到可对应的声明；不排除存在于未检索的模块中。

> 说明：Lean 仓库的命名体系与论文 label 完全不同（例如论文的「单个高度」引理在 Lean 中体现为具体估计定理），**完整的逐条 fidelity 对照本身是一项人工审计工作**，论文 Appendix A §A.4 也把「公理/陈述是否忠实于印刷版」列为机器无法验证的部分。本表是阅读辅助，不是审计结论。

### 6.1 论文 §1、§3（主结果与三条文献定理）

| 论文 label | 内容 | Lean 侧 | 等级 |
|---|---|---|---|
| `thm:intro-main` | 全实域上范数扭 Dirichlet L-函数非零 | `LiteratureERH.totallyReal_normTwist`（`main.lean`） | ✅ |
| `cor:intro-dedekind` | 全实域去极点 `ζ_k` 非零 | `LiteratureERH.totallyReal_poleRemovedZeta` | ✅ |
| `thm:intro-uniform` | 一致符号窄射线类特征非零 | `LiteratureERH.totallyReal_uniformSign` | ✅ |
| `thm:intro-cm` | CM/中心共轭域非零 | `LiteratureERH.cm_*`、`centralConj_*` | ✅ |
| `thm:lit-colmez` | 平均 Colmez 公式 | 公理 `External.averagedColmez`；接口 `ERHLiteratureInputs.AveragedColmez` | ✅ |
| `prop:lit-decomposition` | 标记高度分解（Yuan–Zhang Theorem 2.2 / Corollary 2.6） | 结构 `ERH.YuanZhangMarked`（`New/Reduction/Zeros/HeckeThetaFold.lean`）——是命名的**假设接口**而非该命题的证明；无同名定理 | ◐ |
| `thm:lit-dk` | DK 强 Brumer–Stark（奇素数） | 公理 `External.dasguptaKakde`；结论类型 `DK13LayerStatement` | ✅ |
| `thm:lit-dksw-unit` | DKSW 单位定理（素数 2） | 公理 `External.dkswDyadicUnits`；结论类型 `DKSWDyadicUnits` | ✅ |
| `thm:lit-dksw-fitting` | DKSW Fitting 版（Theorem 1.2） | **未被证书使用**（Appendix A §A.2 明言 formal proof 走单位定理路线）；相关派生谓词见 `BrumerStark.lean` | ◐ |

### 6.2 论文 §4（inputs）

| 论文 label | 内容 | Lean 候选 | 等级 |
|---|---|---|---|
| `lem:primitive-readings` | 本原截面的扭点值整性 | `Lib/CM/Integrality/TorsionValues.lean`（`torsionValue`、`HasIntegralValues`） | ◐ |
| `lem:marked-isogeny` | 标记同源对高度的影响 | 未定位（`grep "marked isogeny"` 仅命中 `Lib/Shimura/AbelianScheme/CMRationalDivisionPoints.lean` 的注释） | ○ |
| `lem:individual-height` | 每个 `τ` 的高度 `⟨log|s|²⟩_∞ = -log Ω_j` | `ERH.Colmez.scaleMean_of_conjugate_fock`（`New/Colmez/ColmezMarkedScaleMean.lean`，结论 `avgOverComplexEmbs ... = -log (P.bigOmega s)`） | ✅（结论文本；证明路线未核对） |
| `lem:algebraic-germ` | 标记芽的代数性/共轭传输 | 未定位（`grep "germ"` 命中 `Lib/CM/Colmez/*`，无法确认同形陈述） | ○ |
| `lem:ramified-cm-character` | 分歧 CM 特征的局部形式 | 未定位 | ○ |
| `lem:unramified-cyclic-log` | 非分歧循环标记 log 的形式 | 未定位 | ○ |
| `lem:marked-clearer` | jet 的有限分母（`C_F`） | `New/Congruences/FirstOrder/DenominatorBound.lean`（§4.3 主题：分母界） | ○（仅主题推定） |
| `prop:odd-length` | 奇 Selmer 群长度上界（`Y_e` 型） | `New/Congruences/FirstOrder/OddClasses.lean`：`New.OddPart.oddClassInt`、`oddClassInt_le`、`log_oddClassInt_le`；文献输入 `ERH.DasguptaKakdeOddInput`/`DKSWAtTwoInput` | ◐ |
| `prop:lower-coefficient` | 下界系数（有限界可达） | `New/Derivatives/Sharpness/BoundAttained.lean`（模块文档：valuation bound 的 sharpness 与存在性系数） | ◐ |

### 6.3 论文 §5（reduction）

| 论文 label | 内容 | Lean 候选 | 等级 |
|---|---|---|---|
| `lem:admissible-choice` | 每个大 `x` 存在具指定标度的数据 | `New.eventually_exists_data`、`New.eventually_exists_data_subpower`（`New/Reduction/Data/Existence.lean`） | ✅（内容/命名） |
| `lem:source-index` | 源子格指数（cycle colength）界 | `New.Determinant.Twist.LongForms` 中 `sourceColength` 与 `integral_forms_long_of_sourceColength` | ◐ |
| `lem:chain-height` | 链高度 `h((Z(1)/Z(θ_ι))_ι) ≤ d_T(b+V-𝒜)` | `HeightLe`、`heightLe_chainDeterminant_one_div`（`New/Determinant/Twist/LongForms.lean`，被 `MainInequality` 文档列为 Theorem C 的输入） | ◐ |
| `prop:det-comparison` | 选定列的行列式比较（`mΔ ≤ faL^5`） | `New.Reduction.MainInequality` 的 `star_inequality` 族（主不等式）；task-9 注释导读亦指出该对应 | ◐ |
| `prop:one-sided` | `R_Q(y) ≤ y^{-1/2+ε}` | `New.eventually_primeRemainderRay_natCast_le`（`New/Reduction/OneSidedBound.lean`）+ `New.LFunction_ne_zero_of_primeRemainder_le`（`New/Reduction/Zeros/Criterion.lean`） | ◐ |
| `lem:aux-twist-count` | 坏素数计数 `O(X^{1-θ})` | `New/Reduction/Zeros/` 的零点密度/二次扭模块（`HeckeQuadraticTwist.lean` 等），未定位同形计数引理 | ○ |
| `thm:technical-endpoint` | 全实域范数扭非零（主定理的技术端点） | `ERH.main_of_thetaModel_cubicalSections`（`New/Reduction/EndpointInputs.lean`）→ `LiteratureERH.totallyReal_normTwist` | ✅（结论） |

### 6.4 论文 §6（scope）

| 论文 label | 内容 | Lean 候选 | 等级 |
|---|---|---|---|
| `prop:abelian-norm` | 阿贝尔扩张上的范数扭非零 | 未定位到独立声明；论文 Appendix A §A.4 明言该命题**不在七个定理之列** | ○ |
| `prop:uniform-ray` | 一致符号窄射线类特征非零 | `ERH.uniformSign_of_thetaModel_cubicalSections` → `totallyReal_uniformSign` | ✅ |
| `prop:central-ray` | 中心共轭/CM 域非零 | `ERH.main_cm_of_totallyReal`、`ERH.main_of_centralConj_of_totallyReal`（`OneSidedBound.lean`）→ main.lean | ✅ |

---

## 7. 中文注释版：30 个文件清单与阅读顺序

### 7.1 生成方式与自检

`zh/lean-annotated/` 是原仓库指定文件的**注释版副本**（不修改原仓库）：

- 只改注释（`/--` 文档注释、`/-! ... -/` 模块文档、`--` 行注释），代码字符与换行一个不动。
- 自检：`python3 zh/check_lean_comments.py <原文件> <注释版>`；30 个文件全部 PASS（去掉注释后逐行一致）。
- 三份清单：`manifest-lean-cert-1.json`（12 文件：证书入口 + 10 个 LiteratureInputs）、`manifest-lean-cert-2.json`（15 文件：LiteratureInputs 其余）、`manifest-lean-cert-3.json`（3 文件：端点装配与主不等式）。
- 注释版合计 4,441 行。§7 三张表的「原→注释」行数来自 `wc -l`。

### 7.2 文件清单

**（a）证书入口（2 文件）**

| 文件 | 原→注释 | 一句话作用 |
|---|---|---|
| `main.lean` | 94→163 | 七个公开主定理 + 两个输入聚合辅助定理；与论文 §1/Appendix A 的对照见 §4.2 |
| `external.lean` | 90→101 | 三条文献公理，含精确出处、页码与 Lean 特化字典；唯一允许 `axiom` 的文件 |

**（b）`New/LiteratureInputs`（25 文件）**

| 文件 | 原→注释 | 一句话作用 |
|---|---|---|
| `ExternalAdapters.lean` | 15→35 | 平均 Colmez 公理 → ERH 几何输入（无文献前提参数） |
| `AveragedColmez.lean` | 52→62 | 定义平均 Colmez 假设接口并转成 `YuanZhangAveraged` |
| `BrumerStark.lean` | 92→121 | 派生谓词（Fitting 特化、二进单位特化）与端点输入桥；无公理 |
| `BrumerStarkTheta.lean` | 218→238 | 光滑化 Stickelberger 字 `dkClassWord` 与 `θ^#` |
| `DasguptaKakdeLiteral.lean` | 165→209 | DK Theorem 1.3 eq.(6) 的字面层陈述与可容许性 |
| `DasguptaKakdeCyclic.lean` | 231→268 | 减号对偶 Fitting → 有限深度循环多项式呈现 |
| `DasguptaKakde.lean` | 63→91 | DK 公理 → `OddRayClassSpecializations` → `DasguptaKakdeOddInput` |
| `BrumerStarkStage.lean` | 37→60 | Parameters 阶段的通用适配 |
| `BrumerStarkCofinal.lean` | 69→94 | 完整对偶 Fitting 的余极限特化 |
| `BrumerStarkDual.lean` | 116→141 | 有限系数与 `Q/Z` 系数反不变对偶的等价 |
| `BrumerStarkPrimaryDual.lean` | 173→210 | 完整对偶 → 有界主对偶的满射 |
| `BrumerStarkFullDualFitting.lean` | 104→143 | 实际逆预作用与 Fitting 传递 |
| `FullDualAction.lean` | 128→158 | 满对偶上的 Galois 作用与有限层下降 |
| `FullDualTensor.lean` | 95→120 | 群环 → 多项式呈现的 Fitting 传输 |
| `LayerQuotient.lean` | 62→85 | 有限分圆商与循环呈现 |
| `RayClassDualAction.lean` | 87→97 | 共轭作用搬到实际射线类对偶 |
| `RayClassFitting.lean` | 80→98 | 仅假设群环 Fitting 隶属的有界对偶呈现 |
| `DyadicUnitStatement.lean` | 61→70 | DKSW 单位定理的二进层特化命题 |
| `DyadicUnitAdapter.lean` | 43→58 | 单位定理 → `BrumerStarkStatement 2` |
| `DyadicLiterature.lean` | 84→92 | 方程 (3) 的 Fourier 反演 |
| `DyadicLValueDictionary.lean` | 80→89 | 二进 Stickelberger 系数的特征读数字典 |
| `DyadicUnitCoefficients.lean` | 69→82 | 完全分裂素数轨道上的原系数除子 |
| `DyadicPrimeOrbit.lean` | 147→170 | 原带符号位点过滤 = 分裂伽罗瓦轨道 |
| `DyadicSplitStabilizer.lean` | 93→99 | 完全分裂 ⇒ 稳定子平凡 |
| `Endpoints.lean` | 97→111 | 显式假设版条件端点（非公理） |

**（c）归约端点（3 文件）**

| 文件 | 原→注释 | 一句话作用 |
|---|---|---|
| `New/Reduction/EndpointInputs.lean` | 534→476 | 唯一选定端点 `main_of_thetaModel_cubicalSections` 的装配 |
| `New/Reduction/MainInequality.lean` | 409→401 | 主不等式（定理 A/B/C 合成） |
| `New/Targets.lean` | 409→299 | 内部命名目标 `Prop`（Target1/2/3/5） |

> 注：最后三个文件（task-9 产物）把原英文模块文档重写为较紧凑的中文导读，因此注释版行数少于原文；代码未变，checker 仍 PASS。

### 7.3 推荐阅读顺序

1. `main.lean` → `external.lean`：先看结论与边界（配 §4）。
2. `AveragedColmez.lean` → `ExternalAdapters.lean`：几何输入的适配。
3. `DasguptaKakdeLiteral.lean` → `DasguptaKakdeCyclic.lean` → `BrumerStarkTheta.lean`：字面 DK 陈述、循环呈现与光滑化元素。
4. `BrumerStark.lean` → `BrumerStarkCofinal.lean` → `BrumerStarkStage.lean` → `DasguptaKakde.lean`：从字面陈述到端点输入。
5. 对偶基础设施（按需）：`BrumerStarkDual` → `BrumerStarkPrimaryDual` → `BrumerStarkFullDualFitting` → `FullDualAction`/`FullDualTensor` → `LayerQuotient`/`RayClassDualAction`/`RayClassFitting`。
6. DKSW 线：`DyadicUnitStatement` → `DyadicUnitAdapter` → `DyadicLiterature`/`DyadicLValueDictionary`/`DyadicUnitCoefficients`/`DyadicPrimeOrbit`/`DyadicSplitStabilizer`。
7. 端点装配：`EndpointInputs` → `MainInequality` → `Targets`（配 §5、§6）。
8. 收尾：`Endpoints.lean`（显式假设版对照）+ 论文 Appendix A + 本导读 §8。

---

## 8. 证书边界（论文 Appendix A §A.4）

论文 Appendix A §A.4 明确列出「证书**不**覆盖」的内容，形式化证书的读者必须知道：

1. **三条文献定理本身没有被形式化**：`thm:lit-colmez`、`thm:lit-dk`、`thm:lit-dksw-unit` 的证明是深定理，作为公理引入。
2. **公理对印刷版定理的忠实性（fidelity）无法由证明助手检查**：每条公理都与其来源逐行比较过，但「Lean 语句是否等于论文语句」是阅读问题，不是机器可验证的问题。
3. **引言中的初等推论不在七定理内**：由函数方程把临界带零点反射到 `Re s = 1/2`、素数理想定理的误差项，这些是论文 §1 的推论，不是 Lean 的定理；`prop:abelian-norm` 同样不在七定理内（可从 `thm:intro-main` 型结论推出，但不是独立的 Lean 定理）。
4. **其余被覆盖**：论文 §4–§6 的推导被证书覆盖——七定理从三条公理推出，中间所有适配器都是已证步骤。

补充边界（本导读据仓库与论文核对）：

- 依赖报告：每条公开定理恰好六条公理（三条标准 + 三条具名），无 `sorry`、无其它公理（论文 Appendix A §A.3；本机未运行，见 §2.3）。
- 七条定理是**条件性结果**：它们依赖三条未在此仓库证明的文献定理；README 与 `external.lean` 都明确写出这一点。
- 注释版（`zh/lean-annotated/`）与中译本不是证书的一部分，只是阅读辅助；核对结论以原仓库与论文为准。

---

## 9. 常见疑问

**Q1：既然用了公理，为什么还能说「证明了」？**
公开定理的陈述**不含**文献假设参数，它们是「若三条文献定理成立，则结论成立」的定理；三条假设以公理形式固定，任何审计都能看到依赖。论文摘要与 Appendix A 的措辞是「相对于三条已发表结果的完整证明」，这是数学上标准的条件性结果。

**Q2：公理与 `sorry` 有什么区别？**
`sorry` 是未完成的证明占位符，会污染任意定理；`axiom` 是**显式声明的**假设，附出处，且依赖可审计（`#print axioms`）。本仓库代码无 `sorry`，公理只有三条，集中在 `external.lean`。

**Q3：三条公理分别是什么？**
见 §4.1：平均 Colmez 公式（Yuan–Zhang）、奇素数的 DK 强 Brumer–Stark、素数 2 的 DKSW 单位定理。论文 §3 有它们的完整陈述与在本文中的使用方式。

**Q4：`#print axioms` 输出怎么读？**
输出列出结论所依赖的全部公理。对七条主定理，预期恰为六条（三条标准 + 三条具名）。若出现别的名字，说明有未审计的假设混入；若某条具名公理缺席，说明该定理没有用到对应文献输入（对七条定理不应发生）。

**Q5：为什么不能机器验证公理「忠实于论文」？**
证明助手只检查「从公理到定理」的推导。公理语句与印刷版定理的对应是自然语言到形式语言的翻译，只能人工逐行审计（`external.lean` 每条公理的 docstring 就是这种审计的载体：出处、页码、特化字典）。这也是论文 §A.4 的边界。

**Q6：Lean 里的对象和论文里的对象有哪些差异？**
本导读核对到的几处：
- `entireRayHeckeL` 是**去极点**的整 L-函数（主特征乘 `(s-1)`），**不含伽马因子**；论文 `eq:intro-entire-hecke` 同样如此定义，与「完备化 `ξ`-函数」不同。
- Faltings 高度采用 Yuan–Zhang 约定 `(2π)^{-g}∫|α∧ᾱ|`（`docs/averaged-colmez.md` 有源→Lean 字典），不是任意归一化。
- 平均 Colmez 公理只对 `New.Parameters` 构造的具体 CM 宿主族断言，而不是论文定理的完全一般情形（`AveragedColmez.lean` 模块文档明言）。
- DK 公理特化到 `F = E⁺`、`H = E(μ_{ℓ^b})`、`S = S∞ ∪ {v|ℓ}`、`T = {q}` 的层（`external.lean` docstring）。
- DKSW 公理走**单位定理**（而非其 Fitting 定理 1.2），因为形式化证明只需单位除子给出的关系（Appendix A §A.2）。

**Q7：七个定理与论文全部结论的关系？**
论文 §1 的主结果是 `thm:intro-main`、`cor:intro-dedekind`、`thm:intro-uniform`、`thm:intro-cm`；七个 Lean 定理覆盖它们（`thm:intro-cm` 还覆盖更一般的中心共轭情形）。但引言的其余推论（零点反射、素数理想定理误差项）不在证书内（§8）。

**Q8：为什么 `main.lean` 只有 5 个 import，却依赖 2,612 个模块？**
`main.lean` 只 import 五个入口模块（`ExternalAdapters`、`DyadicUnitAdapter`、`DasguptaKakde`、`EndpointInputs`、`OneSidedBound`），但这五个模块递归导入 `New` 与 `Lib` 的大部分证明工程；论文 §A.3 说七条定理与它们依赖的 2,612 个模块一起编译。

**Q9：能不能只读 `main.lean` 就确认结论？**
可以确认**陈述**，但不能确认证明完整。要确认「只依赖六条公理」，需要 `#print axioms`；要确认「代码与注释版一致」，用 `check_lean_comments.py`；要确认「公理忠实于论文」，只能人工审计。

**Q10：`centralConj` 的 `hconj` 假设是什么？**
嵌入无关的复共轭条件：每个 `x : K` 存在 `y : K`，使 `φ(y) = star (φ x)` 对所有嵌入 `φ` 成立；它等价于「存在一个在每个嵌入下都诱导复共轭的自同构」（`ERH.main_of_centralConj_of_totallyReal` 使用它把 `K` 归约到 CM 情形）。CM 域自动满足该条件。

**Q11：中文注释版能替代原仓库吗？**
不能。注释版只用于阅读，代码完全沿用原仓库（checker 验证），且未编译。所有核对应以原仓库 + 论文为准。

**Q12：如何定位某条论文陈述在 Lean 的对应？**
建议顺序：(1) 看论文 label 所在章节的主题；(2) 在本导读 §5.5/§6 找对应目录与候选声明；(3) 在 `lean/` 中 `grep` 关键词/标识符；(4) 读该模块的 `/-! ... -/` 模块文档（本项目的模块文档质量较高，常直接引用论文定理号）；(5) 若仍找不到，标「未核实」而不要猜测。

---

## 附录 A. 事实核对记录（本导读据以写作的检查）

| # | 检查 | 结果 |
|---|---|---|
| A1 | `find . -name '*.lean' -type f \| wc -l` | 2613（与论文 Appendix A 一致） |
| A2 | `find . -name '*.lean' ... \| xargs cat \| wc -l` | 1,332,471（约 133 万行） |
| A3 | `git rev-parse HEAD` | `c578e9b1b80b7d649bde82eb8f0ff02d176ae301`（短 hash `c578e9b`，与论文一致） |
| A4 | `cat lean-toolchain` | `leanprover/lean4:v4.36.0` |
| A5 | `cat lakefile.toml` | `name = "GRH"`、`defaultTargets = ["LiteratureInputs"]`、两个 require（Mathlib rev `fc4f59e...`、dedekind_zeta rev `15f9d0d...`） |
| A6 | `grep -rn '^axiom ' --include=*.lean .` | 仅 `external.lean` 第 40/60/84 行，共 3 条 |
| A7 | `grep -rn '\bsorry\b'` | 2 处，均在注释中（`RatLevelSurj.lean`、`Targets.lean`），代码无 `sorry` |
| A8 | `wc -l main.lean external.lean` | 94 / 90 |
| A9 | `New/LiteratureInputs` 统计 | 25 文件 / 2,461 行 |
| A10 | `zh/lean-annotated` 统计与自检 | 30 文件、合计 4,441 行；`check_lean_comments.py` 全部 PASS |
| A11 | `command -v lake/lean`；`ls ~/.elan`；`ls .lake` | 均不存在（未安装/未编译） |
| A12 | `wc -l` 论文各节 | certificate 59、introduction 104、literature 99、overview 165、inputs 2890、reduction 1558、scope 80 |

## 附录 B. 未核实清单（诚实边界）

1. 论文定理的**编号**（如「§3 的第几条定理」）依赖最终排版；本导读只用 label，不写编号。
2. `NOTICE` 所称「五条定理」与 `lean/Statements.lean` 中 4 个 `def` 的对应关系：未核实。
3. `ATTRIBUTION.md` 的旧路径 `src/...` 与当前 `lean/...` 布局的逐文件对应：未核实。
4. 论文 §4 的局部形式群引理（`lem:ramified-cm-character`、`lem:unramified-cyclic-log`、`lem:algebraic-germ`）在 Lean 中的对应声明：未定位（§6.2 标 ○）。
5. 论文 §5 的 `lem:aux-twist-count` 在 Lean 中的同形计数引理：未定位（§6.3 标 ○）。
6. 完整「论文逐条 ↔ Lean 声明」fidelity 审计：本导读只做阅读级对照，未做审计级核对。
7. `Lib` 与 `New` 中哪些部分直接沿用 Alpöge 形式化、哪些为本项目新写：README/NOTICE 说明「建立在其上」，但文件级划分未核实。
8. 构建时间、编译产物、`#print axioms` 的实际输出：本机无工具链，全部未运行（§2.3）。

## 附录 C. 术语速查（与 `zh/TRANSLATION-GUIDE.md` §3 一致）

- totally real field 全实域；CM field CM 域；ray class group 射线类群；narrow ray-class character 窄射线类特征；Frobenius 弗罗贝尼乌斯；Fitting ideal Fitting 理想；averaged Colmez formula 平均 Colmez 公式；Brumer–Stark conjecture Brumer–Stark 猜想；Stickelberger element Stickelberger 元素；Selmer group 塞尔默群（Selmer）；Faltings height 法尔廷斯高；archimedean place 阿基米德位点；p-adic p 进；idele 伊代尔；theta lift theta 提升；cusp form 尖形式；maximal totally real subfield 极大全实子域；ring of integers 整数环；discriminant 判别式；class number 类数。
- Lean 术语：axiom 公理；theorem 定理；lemma 引理；definition/def 定义；proof assistant 证明助手；formalization 形式化；build 构建；compile 编译；Mathlib；repository 仓库。

## 附录 D. 参考文件索引

| 文件 | 内容 |
|---|---|
| `README.md` | 七条主定理表、三条假设、构建与 `#print axioms` 说明 |
| `NOTICE` | 与 Alpöge GRH 形式化的关系 |
| `ATTRIBUTION.md` | Mathlib 借用清单（约 41 KB） |
| `docs/averaged-colmez.md` | 平均 Colmez 的源→Lean 字典（CM 宿主、Faltings 高度、L-函数约定） |
| `external.lean` | 三条公理（出处 + 特化） |
| `main.lean` | 七个主定理 + 两个辅助定理 |
| `lean/New/LiteratureInputs/` | 适配器层（25 文件） |
| `lean/New/Reduction/EndpointInputs.lean` | 唯一选定端点 |
| `lean/New/Reduction/BlockOddClasses.lean` | 单一归约定理 `ERH.main_of_brumerStark` |
| `zh/sections/`、`zh/paper-zh.pdf` | 论文中文译本（含 Appendix A 证书） |
| `zh/lean-annotated/` + 三个 manifest | 30 个中文注释版 Lean 文件 |

---

**版本**：v1.0（2026-11-30）。本导读基于 commit `c578e9b` 的仓库快照与论文英文源；若仓库更新，请以 `git` 历史与本导读附录 A 的命令重新核对。
