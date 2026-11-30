# ERH 论文中文严谨译本 + Lean 证书层中文注释

**The Extended Riemann Hypothesis for Dedekind zeta functions of totally real fields — 中文译本（非官方）**

> 原文：[The Extended Riemann Hypothesis for Dedekind zeta functions of totally real fields](https://hexagonmath.org/pdf/2611.01389v1)（Axiom Math，2026 年 11 月，73 页）
> 英文 LaTeX 源：[AxiomMath/erh-preprint](https://github.com/AxiomMath/erh-preprint) @ 529cccf
> Lean 形式化：[AxiomMath/erh-totally-real](https://github.com/AxiomMath/erh-totally-real) @ c578e9b

本仓库是该论文的**完整简体中文译本**（58 页 PDF，含附录 A"Lean 证书"），以及论文所对应 Lean 4 形式化仓库中**证书层（从三条文献公理到七个公开主定理）**代码的**中文注释版**与《Lean 形式化导读》。

非官方译本，仅供学习与研究；版权归原作者所有，详见 [LICENSE-NOTICE.md](LICENSE-NOTICE.md)。

## 仓库内容

| 路径 | 内容 |
|---|---|
| [ERH-中文译本.pdf](ERH-中文译本.pdf) | 中文全译本 PDF（58 页，XeLaTeX + ctex + Fandol） |
| [translation/](translation/) | 中译本完整可编译 LaTeX 工程（主文件、导言区、11 节译文、英文源分块、参考文献、编译脚本、校验脚本、翻译规范与术语表、6 份独立复核记录） |
| [lean/Lean形式化导读.md](lean/Lean形式化导读.md) | 602 行《Lean 形式化导读》：仓库结构、构建/公理审计、论文↔Lean 对照、证明链模块地图、30 个注释版文件阅读顺序、证书边界 |
| [lean/annotated/](lean/annotated/) | 30 个 Lean 文件的中文注释版（main.lean、external.lean、25 个 LiteratureInputs 适配器、EndpointInputs、MainInequality、Targets）及其清单 |
| [original/](original/) | 英文原文 LaTeX 源快照（仅供对照，版权归 Axiom Math） |
| [docs/](docs/) | 交付说明与质量报告 |

## 质量校验

- **论文译本**：逐节比对英文源与译文的（a）section/环境/label/ref/cite/item 序列，（b）全部行内/行间数学片段；11 个文件全部通过。数学逐字节一致，结构零增删；各节段落数与原文相等；编译 0 错误、0 未定义引用。
- **独立复核**：6 名译者交叉复核未参与翻译的章节，共修正 162 处表述/术语问题，修改后全部重新通过校验。
- **Lean 注释版**：只改注释、不改代码；逐文件验证"去注释后的代码与原文逐行一致"，30/30 通过；原仓库文件未被改动。

## 编译与校验

需要 TeX Live（ctex、amsart、Fandol 字体、amsplain 文献样式）与 Python 3。

~~~bash
cd translation
bash build.sh          # xelatex -> bibtex -> xelatex x2，生成 paper-zh.pdf
python3 qa_all.py      # 逐节结构/公式一致性检查（全部 PASS）
~~~

Lean 注释版的一致性校验（需在同机放置上游 Lean 仓库）：

~~~bash
python3 translation/tools/check_lean_comments.py <上游原文件> lean/annotated/<同路径文件>
~~~

## Lean 注释范围说明

上游 Lean 仓库共 2,613 个文件、约 133 万行，无法逐行注释。本仓库注释的是论文 Appendix A 所述的**证书层**：

1. external.lean —— 3 条文献公理（全仓唯一允许 axiom 的文件）；
2. main.lean —— 7 个公开主定理；
3. lean/New/LiteratureInputs/*.lean —— 25 个适配器；
4. lean/New/Reduction/EndpointInputs.lean、MainInequality.lean、lean/New/Targets.lean。

每个文件都加了中文文件级导读（作用、证明链位置、对应论文节号、主要声明）、关键定理/公理的中文 docstring 与必要的行内说明。其余约 130 万行的结构由《Lean 形式化导读》说明。

## 范围与已知问题

- 只译主论文（73 页）；同上游仓库的 rank32/rank32_paper.tex 是独立的应用文，未翻译。
- 原文疑似瑕疵按原文保留、不擅自修正：附录 A.4 开头几乎重复的句子、inputs.tex 中 $a-a\bar a$ 疑为 $a-\bar a$ 之误、$H_b$ 记号先后代表不同对象等；完整清单见 [docs/README-交付说明.md](docs/README-交付说明.md)。
- 三条文献定理（平均 Colmez 公式、Brumer–Stark 的 $\ell\ne2$ 与 2 进部分）未被形式化，是 Lean 证书的显式公理；公理转录与印刷版的一致性无法机器验证（译文附录 A 与导读 §8 均有说明）。

## 版权与许可

- 论文与英文 LaTeX 源：版权归 **Axiom Math** 所有；本仓库收录的英文源仅作对照，中文译文为非官方学习用途翻译。
- Lean 代码：**Apache-2.0**（上游 LICENSE / NOTICE / ATTRIBUTION 见 [lean/annotated/](lean/annotated/)）。
- 中文译文、导读与注释：在遵守上游权利的前提下可自由用于学习、研究与非商业用途；转载请注明本仓库。
- 如权利人认为本仓库内容不妥，请提 issue，将及时删除相关内容。

## 致谢

原文作者 Axiom Math；论文建立在 Levent Alpöge 与 Claude 对狄利克雷 L-函数的 GRH 形式化、Cureton–Thorner 的 Lean 形式化等公开工作之上。本译本与注释由 DeepSeek Harness Agent Team 于 2026-11-30 完成。
