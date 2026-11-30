import New.Congruences.FirstOrder.RibetLayerEuler
import New.Congruences.FirstOrder.RelSymbolUnramified

/-!
# 实际二进分圆层上的 DKSW 定理 1.1

**作用**：把 Dasgupta–Kakde–Silliman–Wang 的单位定理（arXiv:2310.16399v1,
Theorem 1.1, 打印页 3–4）沿 ERH 实际使用的情形特化为一个命题。

**来源与约定**：这是单位定理的特化，不是消灭/Fitting 公理。基域取 E 的极大全实子域
E⁺；H = E(μ_{2^b})。HasUnitSubStar 保证 E/E⁺ 在有限位点非分歧，故 S 由无穷位点与
2 上方素理想组成；T 是单一素理想 q，满足论文的大剩余特征条件；完全分裂用所选素理想
的平凡分解群表达；Q 经 layerQuotientRestriction 与 layerQuotientEquiv 与实际的
有限伽罗瓦群典范同构。

**保留的结论**：论文三条结论全部保留——远离 p 的绝对值（包括复嵌入处）、所有特征的
赋值、以及 T 处的同余。在平凡特征处二进耗尽因子为零，故 layerEulerReading 中本原
极点消去的约定在 0 处不影响该值。本声明中没有自由的 zeta 系数、theta 元素、模或
消灭结论；本文件不声明公理。

**在证明链中的位置**：本文件只给出命题 DKSWDyadicUnits；它由 external.lean 的
dkswDyadicUnits 公理作为字面文献输入，经 DyadicLValueDictionary →
DyadicUnitCoefficients → DyadicPrimeOrbit/DyadicSplitStabilizer →
DyadicUnitAdapter 逐步证成端点 BrumerStarkStatement 2 E b。

**主要声明**：
* DKSWDyadicUnits：单位存在性命题（域、素数、分裂条件均为源定理的假设；端点特化
  与分裂/特征字典需分别证明）。
-/

noncomputable section
open scoped Classical
open New New.BrumerStark NumberField New.OddPart New.OddPart.SelmerLayer
open New.OddPart.RitterWeiss.Tate

namespace ERHLiteratureInputs
private local instance : ThePrime 2 := @ThePrime.mk 2 ⟨Nat.prime_two⟩
variable (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
    (b : ℕ)
local notation "F" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "U" => layerPlusSubgroup 2 E b
local notation "Q" => RibetLayerQuotient 2 E b
local instance : Algebra F H := layerBaseAlgebra b
local instance : IsGalois F H := isGalois_layer_over_real (ℓ := 2) (E := E) b
local instance : Finite Q := (layerPlusSubgroup 2 E b).toSubgroup.quotient_finite_of_isOpen (layerPlusSubgroup 2 E b).isOpen'
local instance : Fintype Q := Fintype.ofFinite _

/-- DKSW 的实际单位定理限制在 ERH 所用的二进层上：存在单位 u，使得
（1）远离 p 的所有有限位点处 |u| = 1；（2）所有复嵌入下 |u| = 1；
（3）每个特征 χ 的加权赋值和等于层上的平滑 Euler 读数；
（4）u ≡ 1 mod q 上方的每个素理想。假设均为源定理的假设，
端点特化及其分裂/特征字典需另行证明。 -/
def DKSWDyadicUnits : Prop :=
  HasUnitSubStar E →
  ∀ (q : FinPlace F), (2 : 𝓞 F) ∉ q.asIdeal →
    (∀ r : ℕ, r.Prime → (r : 𝓞 F) ∈ q.asIdeal → Module.finrank ℚ F + 1 < r) →
  ∀ (p : FinPlace F), (2 : 𝓞 F) ∉ p.asIdeal → p ≠ q →
  ∀ (P : FinPlace H), P.below F = p →
    (∀ g : Q, layerQuotientRestriction 2 E b g • P = P → g = 1) →
  ∃ u : Hˣ,
    (∀ w : FinPlace H, w.below F ≠ p → w.valuation H (u : H) = 1) ∧
    (∀ φ : H →+* ℂ, ‖φ (u : H)‖ = 1) ∧
    (∀ χ : Q →* ℂˣ,
      (∑ g : Q, (χ g : ℂ) *
        (-(((layerQuotientRestriction 2 E b g⁻¹) • P).valuation H (u : H)).log : ℤ)) =
        layerEulerReading 2 E b q
          ((finite_natCast_mem (K := F) 2).toFinset) (rationalAngleCharacter χ)) ∧
    (∀ w : FinPlace H, w.below F = q → w.valuation H ((u : H) - 1) < 1)
end ERHLiteratureInputs
