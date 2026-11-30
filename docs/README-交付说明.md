# ERH 论文中文译本 与 Lean 证书层中文注释

本目录是对 Axiom Math 预印本

> **The Extended Riemann Hypothesis for Dedekind zeta functions of totally real fields**（2026 年 11 月，73 页）

的**严谨简体中文全译本**，以及对论文所对应的 Lean 4 形式化仓库中**证书层（certificate layer）**代码的中文注释版。

## 一、来源

| 内容 | 来源 | 版本 |
|---|---|---|
| 论文 PDF（英文原版） | https://hexagonmath.org/pdf/2611.01389v1 | 2026-11-30 |
| 论文 LaTeX 源 | https://github.com/AxiomMath/erh-preprint | commit 529cccf（含 rank 32 应用文；本译本只译主论文） |
| Lean 形式化仓库 | https://github.com/AxiomMath/erh-totally-real | commit c578e9b（论文 Appendix A 所指版本） |

中文译本以 **GitHub 上的 LaTeX 源**为底本（不是从 PDF 反向识别），因此公式、编号、label、文献引用与原文严格一致。

## 二、交付内容

### 1. 论文中文全译本

- **ERH-中文译本.pdf** — 58 页，XeLaTeX + ctex + Fandol 字体编译。
- **译文源码/** — 完整可编译工程：
  - paper-zh.tex、preamble.tex、sections/（各节中文）、src/（英文源分块对照）、references.bib、build.sh
  - 编译：xelatex → bibtex → xelatex ×2（见 build.sh），需要 TeX Live（ctex、amsart、Fandol 字体、amsplain 文献样式）。

### 2. Lean 代码中文注释（30 个文件）

仓库共 2,613 个 Lean 文件、约 133 万行，无法逐行注释。本注释版覆盖**论文 Appendix A 所述的"证书层"**——从三条文献公理到七个公开主定理的完整链条：

- external.lean（3 条公理，全仓唯一允许 axiom 的文件）
- main.lean（7 个公开主定理）
- lean/New/LiteratureInputs/*.lean（25 个适配器文件）
- lean/New/Reduction/{EndpointInputs,MainInequality}.lean
- lean/New/Targets.lean

每个文件都加了中文文件级导读（作用、证明链位置、对应论文节号、主要声明）、关键定理/公理的中文 docstring 与必要的行内说明。**只改注释，不改任何代码字符**——用 check_lean_comments.py 逐文件验证"去注释后的代码与原文逐行一致"，30/30 PASS。

> 注意：注释版是**派生副本**，原仓库代码为 Apache-2.0；本目录保留其 LICENSE/NOTICE/ATTRIBUTION，注释版仅用于阅读。

### 3. 《Lean 形式化导读》（Lean形式化导读.md）

602 行的中文导读：仓库概况与实测规模、构建与公理审计命令、目录分层、三公理↔七主定理↔论文定理对照、证明链模块地图、论文命题与 Lean 声明的对照表（区分"已核实/按文档推定/未定位"）、30 个注释版文件清单与建议阅读顺序、证书边界（论文 Appendix A §A.4）、常见疑问。

### 4. 质量校验

- **结构/公式校验**：check_structure.py 对每一节比对英文源与中文译文的（a）环境/label/ref/cite/item 序列、（b）行内与行间数学片段序列。全部 PASS——数学内容零改动、结构零增删。
- **篇幅/段落校验**：check_prose.py 检查段落数与"中文字符/英文词"比值（各节 1.35–1.54，正常区间），防止整段漏译。
- **LaTeX 编译**：0 个 LaTeX 错误、0 个未定义引用/文献；仅 1 个 1.5pt 的 vbox 警告（可忽略）。
- **Lean 注释版**：30/30 去注释后代码逐行一致；原仓库 git status 干净。
- 另由 6 名译者交叉独立复核（每人复核未参与翻译的一节），逐条修正后重新通过上述校验（复核记录见 译文源码/qa/）。

## 三、翻译与注释原则

1. 数学零改动：公式、符号、编号、label/ref/cite 一律原样。
2. 结构零改动：定理/引理/证明/表格/脚注逐项对应，不增删、不合并。
3. 逐句对应、术语统一（术语表见 译文源码/TRANSLATION-GUIDE.md），首现括注英文。
4. Lean 注释只改注释（--、/-! -/、/-- -/），代码字符零改动；中文导读引用论文 label，不硬编号。

## 四、范围与已知问题

- **只译主论文**：同仓库 rank32/rank32_paper.tex 是另一篇独立的 rank 32 应用文，不在本次"论文"范围内。
- **Lean 只注释证书层**：其余约 1.33 百万行用《导读》说明结构；导读明确标注了"未定位/未核实"的对应关系。
- **原文疑似瑕疵（按原文保留，不擅自修正）**：
  - sections/certificate.tex 的 A.4 节开头有一段几乎重复的句子（原文如此）；
  - inputs.tex 中 "$a-a\bar a$ 是单位" 疑为 $a-\bar a$ 之误；
  - inputs-3 中 $H_b$ 先后表示两类不同对象（原文记号冲突）；
  - 原文 "already fails on at most h twists" 的方向存疑（逻辑上似应为 at least）；
  - 少量术语（reading/marginal/level 等）是原文自创用法，译文在首现处括注了英文。
- **公理边界**：Lean 证书不证明三条文献定理本身，只证明"由它们推出七个主定理"；公理转录与印刷版的一致性无法机器验证。译文 Appendix A 与《导读》第 8 节均照原文说明。

## 五、许可

- 论文版权归 Axiom Math；本译本仅供学习研究，未获授权不得商用。
- Lean 代码 Apache-2.0（见 lean-annotated/LICENSE），注释版保留原 NOTICE/ATTRIBUTION。
