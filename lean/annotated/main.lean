import New.LiteratureInputs.ExternalAdapters
import New.LiteratureInputs.DyadicUnitAdapter
import New.LiteratureInputs.DasguptaKakde
import New.Reduction.EndpointInputs
import New.Reduction.OneSidedBound

/-!
# 七个公开主定理：由三条文献公理推导（本项目的证书顶层）

本文件是整个 Lean 证书的对外入口。它引入文献输入（`external.lean` 的三条公理及其
适配器）与 §5 的归约（`New.Reduction.EndpointInputs`、`New.Reduction.OneSidedBound`），
然后在命名空间 `LiteratureERH` 中陈述七个**不带任何文献假设参数**的公开定理。
审计定理依赖时只会看到三条具名公理 `External.averagedColmez`、`External.dasguptaKakde`、
`External.dkswDyadicUnits`（外加 Lean 自身的 propext / Classical.choice / Quot.sound），
它们构成全部公开结论的条件性边界。

## 在证明链中的位置

- 上游：`external.lean`（三条文献公理，全仓库唯一的公理声明处）；
  `New.LiteratureInputs.ExternalAdapters`（平均 Colmez 公理 → ERH 的几何输入）；
  `New.LiteratureInputs.DasguptaKakde`（DK 定理 1.3 公理 → 奇素数算术输入）；
  `New.LiteratureInputs.DyadicUnitAdapter`（DKSW 单位公理 → 二进算术输入）；
  `New.Reduction.EndpointInputs` 与 `New.Reduction.OneSidedBound`（θ 行列式比较、
  单侧素数估计与 Landau 定理，即论文 §5）。
- 本文件：把上述归约端点缝合成七个主定理，并提供两个辅助定理
  `dyadicInput`、`arithmeticInputs`（不属于七个主定理，只负责聚合三条公理）。
- 下游：无，本文件即证书顶层。

## 与论文的对应

| Lean 定理 | 论文结论 |
|---|---|
| `totallyReal_normTwist` | 论文 Theorem 1.1（label `thm:intro-main`，§5 由技术端点定理 `thm:technical-endpoint` 证明）|
| `totallyReal_poleRemovedZeta` | 论文 Corollary 1.2（`cor:intro-dedekind`）|
| `totallyReal_uniformSign` | 论文 Theorem 1.3（`thm:intro-uniform`，§6.2 命题 `prop:uniform-ray`）|
| `cm_normTwist`、`cm_poleRemovedZeta` | 论文 Theorem 1.4（`thm:intro-cm`，§6.3 命题 `prop:central-ray`）|
| `centralConj_normTwist`、`centralConj_poleRemovedZeta` | 论文 Theorem 1.4 的更一般中心共轭情形 |

## 阅读约定

- `entireRayHeckeL` 是**去极点**的整 L-函数（主特征时为 `(s-1)·L(s)`），
  不是带伽马因子的完备化；本文件不涉及伽马因子与 `s = 1` 处的极点。
- 全实域假设、特征在实位点的一致符号（uniform sign）与半平面 `ρ.re > 1/2`
  都是结论的显式适用范围（论文 §1.1 与 §6.4）。
-/

noncomputable section
open New NumberField

namespace LiteratureERH

/-- 二进算术输入（辅助定理，不属于论文的七个主定理）：对每个全实域 `k`，从 DKSW
（arXiv:2310.16399，Theorem 1.1，等式 (3)）的单位定理出发，经
`brumerStarkStatement_of_dkswDyadicUnits` 得到每个参数、阶段与深度上的字面
Brumer–Stark 陈述 `BrumerStarkStatement 2`，再经 `localizedAnnihilation_of_brumerStark`
化为 §4 命题 `prop:odd-length` 在 `ℓ = 2` 处实际使用的局部化湮灭陈述。
本定理不含文献假设参数，只依赖公理 `External.dkswDyadicUnits`。 -/
theorem dyadicInput (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : ERH.DKSWAtTwoInput k := by
  -- 展开 `ERH.DKSWAtTwoInput`：对每个参数 P、阶段 s、深度 b 与素数 2 的实例。
  intro P s b _
  -- 三步合一：先由 DKSW（arXiv:2310.16399）Theorem 1.1 的单位得到字面 Brumer–Stark 陈述，
  -- 再经 `localizedAnnihilation_of_brumerStark` 化为 §4 命题 `prop:odd-length` 所需的局部化湮灭。
  exact New.OddPart.localizedAnnihilation_of_brumerStark
    (ERH.LiteratureInputs.brumerStarkStatement_of_dkswDyadicUnits b
      (External.dkswDyadicUnits (P.E s) b))

/-- 完整算术输入（辅助定理）：`ERH.IntegralBrumerStarkInput k` 定义为
`DKSWAtTwoInput k ∧ DasguptaKakdeOddInput k`，即二进（DKSW 定理 1.1）与
奇素数（Dasgupta–Kakde 定理 1.3）两条文献输入的自洽合取。本定理分别由
`dyadicInput` 与 `ERHLiteratureInputs.oddInput_of_external` 给出，二者都只经由
`external.lean` 的具名公理。 -/
theorem arithmeticInputs (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : ERH.IntegralBrumerStarkInput k :=
  -- 二元组：二进部分（本文件 `dyadicInput`）+ 奇素数部分（DK 定理 1.3 经
  -- `New.LiteratureInputs.DasguptaKakde` 的适配器）。
  ⟨dyadicInput k, ERHLiteratureInputs.oddInput_of_external (k := k)⟩

/-- 论文 Theorem 1.1（`thm:intro-main`）：全实域 `k` 上任意模 `q` 的狄利克雷特征
`χ`，其范数扭 L-函数 `entireRayHeckeL k (normRayClassChar k χ)` 在 `Re ρ > 1/2`
无零点。证明走 §5 的归约终点 `ERH.main_of_thetaModel_cubicalSections`：
平均 Colmez 公式（论文 Theorem 3.1）供给几何主项，`arithmeticInputs` 供给 §4 的
奇类（odd classes）界。 -/
theorem totallyReal_normTwist
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k (normRayClassChar k χ) ρ ≠ 0 :=
  -- 论文 §5 的归约终点：平均 Colmez 给几何输入，`arithmeticInputs` 给 §4 的奇类界。
  ERH.main_of_thetaModel_cubicalSections k
    ERHLiteratureInputs.averagedColmez_from_external (arithmeticInputs k) q χ hρ

/-- 论文 Corollary 1.2（`cor:intro-dedekind`）：全实域的**去极点**戴德金 zeta 函数
`(s-1)ζ_k(s)` 在 `Re ρ > 1/2` 无零点。它是 `totallyReal_normTwist` 在 `q = 1`、
`χ = 1` 时的特例（此时 `normRayClassChar` 为主特征）。函数方程
（论文 eq. `eq:intro-dedekind-fe`）再把开临界带内的零点反射到直线 `Re s = 1/2` 上，
见论文 §1.1。 -/
theorem totallyReal_poleRemovedZeta
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k (normRayClassChar k (1 : DirichletCharacter ℂ 1)) ρ ≠ 0 :=
  -- 主特征 χ = 1 时 `normRayClassChar` 即平凡特征，直接得到去极点的 ζ_k。
  totallyReal_normTwist k 1 1 hρ

/-- 论文 Theorem 1.3（`thm:intro-uniform`）：全实域 `k` 的窄射线类特征 `χ`，若在
所有实位点取统一符号（全偶或全奇，谓词 `ERH.IsUniformSign`），则其整 L-函数在
`Re ρ > 1/2` 无零点。证明见论文 §6.2（命题 `prop:uniform-ray`）：把 χ 扭成全偶特征、
取对应的全实循环扩张 `F/k`，再对 `F` 用 Theorem 1.1。 -/
theorem totallyReal_uniformSign
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {m : Ideal (RingOfIntegers k)} (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) (hχ : ERH.IsUniformSign χ)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k χ ρ ≠ 0 :=
  -- 一致符号情形：对每个全实域 F 直接供给平均 Colmez 适配结果（论文 §6.2 / `prop:uniform-ray`）。
  ERH.uniformSign_of_thetaModel_cubicalSections
    (fun _ _ _ _ ↦ ERHLiteratureInputs.averagedColmez_from_external)
    arithmeticInputs k hm χ hχ hρ

/-- 论文 Theorem 1.4（`thm:intro-cm`）：CM 域 `K` 上任意狄利克雷特征 `χ` 的范数扭
L-函数在 `Re ρ > 1/2` 无零点。证明见论文 §6.3（命题 `prop:central-ray`）：
利用 `K/k(√δ)` 的 Euler 乘积分解，把 `L_K(s, χ∘N)` 的因子化为全实域 `k` 与
`k(√δ)` 上的范数扭 L-函数；模取 `4q` 以纳入 2 处的分歧。 -/
theorem cm_normTwist
    (K : Type) [Field K] [NumberField K] [IsCMField K]
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL K (normRayClassChar K χ) ρ ≠ 0 := by
  -- CM 情形经论文 §6.3 命题 `prop:central-ray` 的 Euler 乘积分解归约到全实域，模取 4q。
  let : NeZero (4 * q) := ⟨mul_ne_zero (by norm_num) (NeZero.ne q)⟩
  -- 对辅助全实域调用本文件的 `totallyReal_normTwist`（在模 4q 处）。
  exact ERH.main_cm_of_totallyReal K q χ hρ
    (fun F _ _ _ ψ ↦ totallyReal_normTwist F (4 * q) ψ hρ)

/-- CM 域的去极点戴德金 zeta 函数在 `Re ρ > 1/2` 无零点（论文 Theorem 1.4 的
`ζ_K` 特例，对应 `cor:intro-dedekind` 的 CM 版本）。 -/
theorem cm_poleRemovedZeta
    (K : Type) [Field K] [NumberField K] [IsCMField K]
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL K (normRayClassChar K (1 : DirichletCharacter ℂ 1)) ρ ≠ 0 :=
  cm_normTwist K 1 1 hρ

/-- 论文 Theorem 1.4 的最一般形式：`K` 只需带有「在每个嵌入下都诱导复共轭」的
自同构，该条件以嵌入无关的方式由 `hconj` 陈述（每个 `x` 存在 `y`，使
`φ(y) = star (φ x)` 对所有嵌入 `φ` 成立）。结论同 CM 情形。论文 §6.3 的证明：
该自同构的不动域全实，`K` 是它的全虚二次扩张，故归约到 CM 情形。 -/
theorem centralConj_normTwist
    (K : Type) [Field K] [NumberField K]
    (hconj : ∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x))
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL K (normRayClassChar K χ) ρ ≠ 0 := by
  -- 同样的 4q 伸缩，用于中心共轭情形（论文 §6.3）。
  let : NeZero (4 * q) := ⟨mul_ne_zero (by norm_num) (NeZero.ne q)⟩
  exact ERH.main_of_centralConj_of_totallyReal K hconj q χ hρ
    (fun F _ _ _ ψ ↦ totallyReal_normTwist F (4 * q) ψ hρ)

/-- 中心共轭条件下的去极点 zeta 结论（`q = 1`、`χ = 1` 的特例）。 -/
theorem centralConj_poleRemovedZeta
    (K : Type) [Field K] [NumberField K]
    (hconj : ∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x))
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL K (normRayClassChar K (1 : DirichletCharacter ℂ 1)) ρ ≠ 0 :=
  centralConj_normTwist K hconj 1 1 hρ

end LiteratureERH
