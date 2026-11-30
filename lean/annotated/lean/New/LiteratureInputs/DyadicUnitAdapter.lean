import New.LiteratureInputs.DyadicPrimeOrbit
import New.LiteratureInputs.DyadicSplitStabilizer

/-! # 字面 DKSW 单位定理给出端点所需的二进输入

**作用**：把 Dasgupta–Kakde–Silliman–Wang 的实际单位定理（DKSWDyadicUnits，见
DyadicUnitStatement）在同一个 CM 层上转换为端点语句 BrumerStarkStatement 2 E b：
用单位定理给出的单位，结合已证的完全分裂稳定子引理与轨道/除子字典，得到原带符号
标签系数所要求的除子关系。系数、素数、带符号标签的字典都已证明，不把任何导出的
Brumer–Stark 谓词当作外部公理。

**在证明链中的位置**：上游是 DyadicUnitStatement（external.lean 的 dkswDyadicUnits
公理所陈述的语句）以及 DyadicPrimeOrbit、DyadicSplitStabilizer（素数轨道、完全
分裂与除子字典）；下游由 main.lean 的 dyadicInput 使用，继而经
localizedAnnihilation_of_brumerStark 进入 DKSWAtTwoInput。本文件不声明公理。

**对应论文**：论文 §2.3（定理 thm:lit-dksw-unit，DKSW arXiv:2310.16399v1, Theorem 1.1）
与附录 A.2。

**主要声明**：
* brumerStarkStatement_of_dkswDyadicUnits：字面单位定理 ⇒ 端点的二进 Brumer–Stark 语句。
-/
noncomputable section
open scoped Classical
open New New.BrumerStark NumberField New.OddPart New.OddPart.SelmerLayer
open New.OddPart.RitterWeiss.Tate

namespace ERH.LiteratureInputs
private local instance : ThePrime 2 := @ThePrime.mk 2 ⟨Nat.prime_two⟩
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
    [HasUnitSubStar E] (b : ℕ)
local notation "F" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "Q" => RibetLayerQuotient 2 E b
private local instance : Algebra F H := layerBaseAlgebra b
private local instance : IsGalois F H := isGalois_layer_over_real (ℓ := 2) (E := E) b
private local instance : @IsScalarTower F H Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq (R := F) (S := H) (A := Ω) fun _ ↦ rfl

/-- 字面单位定理在同一个 CM 层上蕴含端点语句。 -/
theorem brumerStarkStatement_of_dkswDyadicUnits
    (hUnit : ERHLiteratureInputs.DKSWDyadicUnits E b) : BrumerStarkStatement 2 E b := by
  intro η hη q q₀ hq₁ hq₂ hqchar z hz
  obtain ⟨θ, hθ⟩ := exists_stickelbergerInt hη hq₁ hq₂ hqchar hz
  refine ⟨θ, hθ, ?_⟩
  intro A p hA hηp hpq hFrob
  have hp : (2 : 𝓞 F) ∉ p.asIdeal := fun h ↦ hηp (hη.apply_of_dvd p h)
  obtain ⟨P, hAP, hP⟩ := hA.exists_above (L := H)
  have hsplit : ∀ g : Q, layerQuotientRestriction 2 E b g • P = P → g = 1 :=
    ERHLiteratureInputs.layerQuotient_eq_one_of_smul_eq_of_isFrob_layerKer
      b hp hA hFrob hAP
  obtain ⟨x, hoff, horbit⟩ := exists_unit_with_original_orbit_coefficients
    b hUnit hη hq₁ hq₂ hqchar hz hθ p hp hpq P hP hsplit
  refine ⟨x, fun u ↦ original_divisor_of_orbit_coefficients b hAP hsplit θ x ?_ horbit u⟩
  intro u hu
  exact hoff u (hP ▸ hu)

end ERH.LiteratureInputs
