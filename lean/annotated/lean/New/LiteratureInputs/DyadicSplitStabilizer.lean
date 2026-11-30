import New.Congruences.FirstOrder.DyadicWordNonvanishing
import New.Congruences.FirstOrder.DyadicSmoothness

/-! # 端点处的完全分裂给出二进层上的平凡稳定子

**作用**：端点语句 New.OddPart.BrumerStarkStatement 2 E b 用"闭包位点 A 与其剩余基数
为 p.q、位于 layerKer 2 E b = Gal(Ω/H_b) 中的 Frobenius σ"表达"F = E⁺ 的素数 p 在
H_b = E(μ_{2^b}) 中完全分裂"。DKSW（arXiv:2310.16399v1, Theorem 1.1）在实际层上的
忠实形式则用"所选 H_b 素理想 P 在有限商 Q = Gal(Ω/F) ⧸ layerPlusSubgroup 中的
稳定子平凡"表达。本文件证明由前者推出后者。

**主要论证**：A 的惯性群与该 Frobenius 都落在切出 H_b 的开子群中，故由群论引理
IsPlaceOver.decompGroup_le 分解群也落在其中；而 P 的稳定子是分解群的像
（stabilizer_le_layer_decomp），于是稳定子平凡。这不需要公理，也不需要文献语句。

**在证明链中的位置**：上游是 DyadicWordNonvanishing 与 DyadicSmoothness；下游被
DyadicUnitAdapter 使用（brumerStarkStatement_of_dkswDyadicUnits 中的 hsplit 假设
即由此引理由完全分裂条件得到）。本文件不声明公理。

**对应论文**：论文 §2.3（定理 thm:lit-dksw-unit 中"完全分裂"条件的忠实表述）与附录 A.2。

**主要声明**：
* mem_layerPlusSubgroup_of_fixes_layerField：逐点固定层域的 Gal(Ω/E⁺) 元素属于切出
  该层的开子群；
* layerQuotient_eq_one_of_smul_eq_of_isFrob_layerKer：端点完全分裂（Frobenius 条件）
  蕴含层商中每个固定 P 的元素平凡；
* layerPlace_below_eq_of_isPlaceOver：A 下方的层位点位于 p 上方。
-/

noncomputable section

open New New.BrumerStark NumberField New.OddPart New.OddPart.SelmerLayer New.Selmer
open New.OddPart.RitterWeiss.Tate

namespace ERHLiteratureInputs

private local instance : ThePrime 2 := @ThePrime.mk 2 ⟨Nat.prime_two⟩

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
  [HasUnitSubStar E] (b : ℕ)

local notation "F" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "U" => layerPlusSubgroup 2 E b
local notation "Q" => RibetLayerQuotient 2 E b
private local instance : Algebra F H := layerBaseAlgebra b
private local instance : IsGalois F H := isGalois_layer_over_real (ℓ := 2) (E := E) b
private local instance : @IsScalarTower F H Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq (R := F) (S := H) (A := Ω) fun _ ↦ rfl

omit [HasUnitSubStar E] in
/-- 逐点固定层域的 Gal(Ω/E⁺) 元素必属于切出该层域的开子群。 -/
theorem mem_layerPlusSubgroup_of_fixes_layerField {τ : Gal(Ω / F)}
    (h : ∀ x : H, τ (x : Ω) = (x : Ω)) : τ ∈ (U).toSubgroup := by
  have hres : layerQuotientRestriction 2 E b (QuotientGroup.mk τ) = 1 := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    exact (τ.restrictNormal_commutes H x).trans (h x)
  have hone : (QuotientGroup.mk τ : Q) = 1 :=
    (DyadicWordNonvanishing.layerQuotientRestriction_bijective (E := E) b).1
      (hres.trans (map_one _).symm)
  exact (QuotientGroup.eq_one_iff τ).1 hone

/-- **端点处的完全分裂给出平凡稳定子。** 设 p 是 E⁺ 的不在 2 上方的有限位点，
A 是 p 上方的闭包位点，其剩余基数为 p.q 的 Frobenius 位于 layerKer 2 E b 中，
P 是 A 下方的层域位点。则层商中每个固定 P 的元素都等于 1。 -/
theorem layerQuotient_eq_one_of_smul_eq_of_isFrob_layerKer
    {p : FinPlace F} (hp : (2 : 𝓞 F) ∉ p.asIdeal)
    {A : ClosurePlace} (hA : IsPlaceOver A p)
    (hσ : ∃ σ ∈ layerKer 2 E b, IsFrob A p.q σ)
    {P : FinPlace H} (hP : IsPlaceOver A P) :
    ∀ g : Q, layerQuotientRestriction 2 E b g • P = P → g = 1 := by
  obtain ⟨σ, hσker, hσfrob⟩ := hσ
  have hφU : toGalPlus E σ ∈ (U).toSubgroup := by
    change toGalPlus E σ ∈ (layerPlusHom 2 E b).ker
    rw [layerPlusHom_ker_eq]
    exact ⟨σ, hσker, rfl⟩
  have hI : inertiaGroup Gal(Ω / F) A ≤ (U).toSubgroup := fun τ hτ ↦
    mem_layerPlusSubgroup_of_fixes_layerField b
      (inertiaGroup_fixes_layerField_of_not_dvd_prime (ℓ := 2) b hp hA hτ)
  have hD : decompGroup Gal(Ω / F) A ≤ (U).toSubgroup :=
    hA.decompGroup_le (isFrob_toGalPlus_iff.2 hσfrob) (U).isOpen' hI hφU
  intro g hg
  have hstab : layerQuotientRestriction 2 E b g ∈ MulAction.stabilizer (RibetLayerGroup 2 E b) P :=
    MulAction.mem_stabilizer_iff.2 hg
  obtain ⟨s, hs, hsg⟩ := stabilizer_le_layer_decomp 2 E b hP hstab
  have hgs : g = QuotientGroup.mk s :=
    (DyadicWordNonvanishing.layerQuotientRestriction_bijective (E := E) b).1 hsg.symm
  rw [hgs]
  exact (QuotientGroup.eq_one_iff s).2 (hD hs)

omit [IsCMField E] [HasUnitSubStar E] in
/-- A 下方的层域位点位于 p 上方。 -/
theorem layerPlace_below_eq_of_isPlaceOver {p : FinPlace F} {A : ClosurePlace}
    (hA : IsPlaceOver A p) {P : FinPlace H} (hP : IsPlaceOver A P) : P.below F = p :=
  (hA.unique hP.isPlaceOver_below).symm

end ERHLiteratureInputs
