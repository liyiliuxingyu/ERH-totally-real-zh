# 交付质量报告（QA）

日期：2026-11-30。对象：ERH 论文中文全译本 + Lean 证书层中文注释。

## 1. 论文中文译本

| 检查项 | 结果 |
|---|---|
| 编译链 xelatex→bibtex→xelatex×2 | 全部退出码 0 |
| LaTeX 错误 | 0 |
| 未定义引用/文献 | 0（无 ?? 输出） |
| Overfull hbox | 0（仅 1 个 1.5pt 的 vbox 警告，可忽略） |
| 页数 | 58 页（英文原版 73 页；中文更紧凑，段落/公式数一致） |
| PDF 元数据标题 | 全实域戴德金 zeta 函数的广义黎曼假设 |

### 1.1 结构与公式一致性（check_structure.py）

对每一节比对英文源与中文译文的（a）section/环境/label/ref/eqref/cite/item 序列，
（b）行内与行间数学片段序列。11 个文件全部 PASS，例如：

- introduction: 结构 token 102, 数学片段 175
- overview: 结构 token 80, 数学片段 353
- literature: 结构 token 73, 数学片段 191
- scope: 结构 token 42, 数学片段 208
- certificate: 结构 token 53, 数学片段 59
- inputs-1: 结构 token 65, 数学片段 482
- inputs-2: 结构 token 50, 数学片段 775
- inputs-3: 结构 token 44, 数学片段 902
- reduction-1: 结构 token 55, 数学片段 544
- reduction-2: 结构 token 103, 数学片段 559

### 1.2 篇幅与段落（check_prose.py）

各节段落数与英文源一致，中文字符/英文词比值 1.35–1.54（正常区间），无整段漏译。

### 1.3 独立交叉复核

6 名译者各自复核一个未参与翻译的章节，共修改 162 处中文表述/术语问题
（不涉数学、label/ref/cite、环境结构），修改后全部重新通过结构/篇幅校验。
复核记录：译文源码/qa/review-task-11 … 16.md。

## 2. Lean 代码中文注释版

| 检查项 | 结果 |
|---|---|
| 注释版文件数 | 30（main.lean、external.lean、25 个 New/LiteratureInputs、EndpointInputs、MainInequality、Targets） |
| 注释版总行数 | 4,441 行 |
| 代码一致性（check_lean_comments.py：去注释后逐行比对） | 30/30 PASS |
| 原仓库是否被改动 | 未改动（git status 干净） |
| 中文导读 | 每文件文件级导读 + 关键定理/公理中文 docstring + 行内说明 |
| 《Lean 形式化导读》 | 602 行，事实核对 12 项（见导读附录 A），未核实项 8 条（附录 B） |

## 3. 范围与局限

- 只翻译主论文（73 页）；同仓库 rank32/rank32_paper.tex 是独立的应用文，不在本次范围。
- Lean 仓库共 2,613 个文件、约 133 万行；本注释版只覆盖论文 Appendix A 所述的证书层
  （从 3 条文献公理到 7 个公开主定理），其余由《Lean 形式化导读》说明结构。
- 三条文献定理（平均 Colmez 公式、Brumer–Stark 的 ℓ≠2 与 2 进部分）未被形式化，
  是 Lean 证书的显式公理；公理转录与印刷版的一致性无法机器验证（见译文附录 A 与导读 §8）。
- 原文疑似瑕疵按原文保留，不擅自修正（清单见 README-交付说明.md 第四节）。
