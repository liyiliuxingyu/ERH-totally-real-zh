import New.LiteratureInputs.AveragedColmez
import New.LiteratureInputs.DyadicUnitStatement
import New.LiteratureInputs.DasguptaKakdeLiteral

/-!
# 外部文献假设：全仓库唯一允许声明数学公理的文件

本文件把三条已发表定理按 Lean 对象逐字特化后声明为公理，是整个证书的**条件性边界**。
除 Lean 自身的三条标准公理（`propext`、`Classical.choice`、`Quot.sound`）外，
本仓库不允许其他文件声明公理；公开结论（`main.lean` 的七个定理）通过已证的适配器
间接依赖这里的三条声明，而不把它们当作定理参数。

## 在证明链中的位置

- 本文件：`External.averagedColmez`、`External.dkswDyadicUnits`、`External.dasguptaKakde`
  三条公理。
- 上游：`New.LiteratureInputs.AveragedColmez`（平均 Colmez 的命题接口）、
  `New.LiteratureInputs.DyadicUnitStatement`（DKSW 单位命题）、
  `New.LiteratureInputs.DasguptaKakdeLiteral`（DK 的字面层陈述及其字典）。
- 下游：`New.LiteratureInputs.ExternalAdapters`、`New.LiteratureInputs.DasguptaKakde`、
  `New.LiteratureInputs.DyadicUnitAdapter` 把公理转成证明实际使用的输入；最终汇入 `main.lean`。

## 每条公理的纪律要求

每个声明都必须附有**确切的文献出处**（作者、期刊/arXiv、定理号、页码）以及到 Lean 对象的
受检字典；派生出的项目输入谓词不能替代字面文献陈述。特别地，本文件**不**公理化
`LayerUnitSpecialization` 或 `OddRayClassSpecializations`——这两个项目自造的派生谓词
只在 `New.LiteratureInputs.BrumerStark` 中以「待证桥接义务」的形式出现，不能冒充已发表
定理（见论文 Appendix A §A.2 与 §A.4）。

## 三条公理与论文的编号对照

| Lean 公理 | 论文 | 原始文献 |
|---|---|---|
| `averagedColmez` | Theorem 3.1（`thm:lit-colmez`）| Yuan–Zhang, *On the averaged Colmez conjecture*, Ann. of Math. 187 (2018), Theorem 1.1 |
| `dkswDyadicUnits` | Theorem 3.4（`thm:lit-dksw-unit`）| Dasgupta–Kakde–Silliman–Wang, arXiv:2310.16399, Theorem 1.1 与等式 (3) |
| `dasguptaKakde` | Theorem 3.3（`thm:lit-dk`）| Dasgupta–Kakde, *On the Brumer–Stark conjecture*, Ann. of Math. 197 (2023), Theorem 1.3 与等式 (6) |
-/

namespace External

/-- **精确出处：** Xinyi Yuan 与 Shou-Wu Zhang，*On the averaged Colmez conjecture*，
Annals of Mathematics (2) **187**，第 2 期 (2018)，533–638，**Theorem 1.1**。出版版：
https://annals.math.princeton.edu/2018/187-2/p04
DOI: https://doi.org/10.4007/annals.2018.187.2.4

**已核对的勘误：** 同上作者，*Erratum to “On the averaged Colmez conjecture”*，
Annals of Mathematics (2) **198**，第 2 期 (2023)，867–878，
https://doi.org/10.4007/annals.2023.198.2.8 。勘误修复的是证明中用到的 Theorem 2.7；
此处假设的平均公式仍是 Theorem 1.1。

**Lean 特化：** 对象是 `BottomCMModelFamily` 中实际的 CM 阿贝尔簇，按所构造 CM 域的所有
CM 型取平均。Faltings 度量与未完备有限 L-函数的约定见 `docs/averaged-colmez.md`；
接收端所需的 Galois 不变性在适配器中证明，不另外作为外部假设。本声明假设已发表定理，
并不形式化其证明。对应论文 §3.1 的 Theorem 3.1（`thm:lit-colmez`）与 Appendix A 的
第一条假设。 -/
axiom averagedColmez (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : ERHLiteratureInputs.AveragedColmez k

/-- **精确出处：** Samit Dasgupta、Mahesh Kakde、Jesse Silliman 与 Jiuya Wang，
*The Brumer–Stark Conjecture over Z*，**arXiv:2310.16399v1**，2023 年 10 月 25 日提交
（PDF 日期为 2023 年 10 月 26 日），**Theorem 1.1，印刷版第 4 页**，包含等式 **(3)**
以及定理之前（印刷版第 3–4 页）的假设：
https://arxiv.org/abs/2310.16399v1
https://arxiv.org/pdf/2310.16399v1

**Lean 特化：** `F = maximalRealSubfield E`、`H = E(μ_(2^b))`、
`S = S∞ ∪ {v : v ∣ 2}`、`T = {q}`。公式保留所选素理想的逆平移、每个有限阶特征、
复绝对值的条件以及 `T` 处的同余。`HasUnitSubStar E` 保证 2 之外无分歧这一要求；
`q` 的大剩余特征标条件提供论文的光滑化假设；完全分裂由素理想稳定子平凡表达。
这些条件在 `DKSWDyadicUnits` 中仍显式保留，必须由适配器（而非本公理）在每次 ERH
应用中逐一验证。对应论文 §3.3 的 Theorem 3.4（`thm:lit-dksw-unit`）与 Appendix A 的
第三条假设。 -/
axiom dkswDyadicUnits (E : Type) [Field E] [NumberField E]
    [NumberField.IsCMField E] [Algebra E New.Ω] (b : ℕ) :
    ERHLiteratureInputs.DKSWDyadicUnits E b

/-- **精确出处：** Samit Dasgupta 与 Mahesh Kakde，*On the Brumer–Stark conjecture*，
Annals of Mathematics (2) **197**，第 1 期 (2023)，289–388，
**Theorem 1.3（强 Brumer–Stark），等式 (6)**：
https://annals.math.princeton.edu/2023/197-1/p05
DOI: https://doi.org/10.4007/annals.2023.197.1.5

**核对文本：** 作者 PDF 日期为 **2022 年 2 月 15 日**，Theorem 1.3 与等式 (6) 位于
印刷版第 **6** 页，定义与假设见印刷版第 3–6 页：
https://sites.math.duke.edu/~dasgupta/papers/Brumer-Stark.pdf

**Lean 特化：** 实际对象是 `F = maximalRealSubfield E` 上的阿贝尔 CM 层
`H = E(μ_(ℓ^b))`，取 `S = S∞ ∪ {v : v ∣ ℓ}`、`T = {D.q}`。系数环是完整的
`ℤ[1/2][Gal(H/F)]` 模掉 `1+c`；模是除子射线类群的完整反线性（contragredient）
`ℚ/ℤ`-对偶再扩张到该负环；元素是实际光滑 Stickelberger 字的尖锐对合（sharp
involution）。可容许性与归一化字典见 `DasguptaKakdeLiteral` 与 `BrumerStarkTheta`；
过渡到有界主对偶与循环多项式表述是另外证明的，不属于这条外部假设。对应论文 §3.2 的
Theorem 3.3（`thm:lit-dk`）与 Appendix A 的第二条假设。 -/
axiom dasguptaKakde {ℓ b : ℕ} [New.ThePrime ℓ] [Fact (ℓ ≠ 2)]
    {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
    [Algebra E New.Ω] [New.HasUnitSubStar E]
    (D : New.OddPart.SelmerLayer.LayerRibetDatum (p := ℓ) (E := E) (b := b)) :
    ERH.LiteratureInputs.DK13LayerStatement D

end External
