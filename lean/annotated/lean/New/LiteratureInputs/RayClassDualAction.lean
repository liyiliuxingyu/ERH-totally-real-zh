import New.Congruences.FirstOrder.StrongBrumerStarkOfRayClass
import New.Congruences.FirstOrder.LayerCharsFiniteness

/-! # 有限分圆层上实际的射线类对偶作用

**作用**：不假设文献定理；类域对偶把已有的共轭作用搬到实际射线类对偶上，其已证的
核不变性把作用下降到有限层商。生成元按逆射线类自同构预复合作用，固定 Brumer–Stark
接口所用的反变约定。

**在证明链中的位置**：上游是 StrongBrumerStarkOfRayClass（射线类自同构与对偶的
相互作用）与 LayerCharsFiniteness（层特征群与射线类对偶的等价）；下游被
LayerQuotient 使用（进而 FullDualAction、RayClassFitting）。本文件不声明公理。

**对应论文**：论文 §2.2（定理 thm:lit-dk 中对偶上的作用约定）与附录 A.2。

**主要声明**：
* rayClassDualNativeRepresentation：Gal(Ω/E) 在减射线类对偶 N 上的原生表示；
* rayClassDualNativeRepresentation_ker：layerKer 元素作用平凡；
* rayClassDualLayerRepresentation（及 simp 作用公式）：下降到有限层商的表示；
* RayClassDualLayerModule：有限层群环上的实际有界射线类对偶模。
-/
noncomputable section

open New NumberField
open New.OddPart

namespace ERHLiteratureInputs

variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E New.Ω] {O : Type} [CommRing O] {b B : ℕ}
  {𝔮 : FinPlace (maximalRealSubfield E)}
  (h𝔮 : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal)

local notation "N" => rayClassDualMinus ℓ E O b B ∅ (layerPlacesAbove ℓ E b 𝔮)
  (empty_stable_twist b 1 true) (layerPlacesAbove_stable_twist b 1 true 𝔮)

/-- 实际减射线类对偶上的原生伽罗瓦作用。 -/
def rayClassDualNativeRepresentation : Representation O (Gal(New.Ω / E)) N where
  toFun := rayClassDualMinusGal h𝔮
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (layerCharsMinus_inertiaAwayFrom_equiv
      (O := O) (B := B) h𝔮).surjective x
    rw [← layerCharsMinus_inertiaAwayFrom_equiv_layerMinusConj,
      layerMinusConj_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (layerCharsMinus_inertiaAwayFrom_equiv
      (O := O) (B := B) h𝔮).surjective x
    change rayClassDualMinusGal h𝔮 (g * h) _ =
      rayClassDualMinusGal h𝔮 g (rayClassDualMinusGal h𝔮 h _)
    rw [← layerCharsMinus_inertiaAwayFrom_equiv_layerMinusConj,
      ← layerCharsMinus_inertiaAwayFrom_equiv_layerMinusConj,
      ← layerCharsMinus_inertiaAwayFrom_equiv_layerMinusConj,
      layerMinusConj_mul]
    rfl

/-- 固定分圆层的元素在其射线类对偶上作用平凡。 -/
theorem rayClassDualNativeRepresentation_ker (g : Gal(New.Ω / E))
    (hg : g ∈ layerKer ℓ E b) :
    rayClassDualNativeRepresentation (O := O) (b := b) (B := B) h𝔮 g = 1 := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (layerCharsMinus_inertiaAwayFrom_equiv
    (O := O) (B := B) h𝔮).surjective x
  change rayClassDualMinusGal h𝔮 g _ = _
  rw [← layerCharsMinus_inertiaAwayFrom_equiv_layerMinusConj]
  have he := layerMinusConj_eq_of_inv_mul_mem_layerKer
    (O := O) (B := B) (inertiaAwayFrom_conj 𝔮) (inertiaAwayFrom_star 𝔮)
    (g₁ := 1) (g₂ := g) (by simpa using hg)
  rw [← he, layerMinusConj_one]
  rfl

/-- layerKer 的正规性：下降所需的局部实例。 -/
local instance : (layerKer ℓ E b).Normal := by
  unfold layerKer
  infer_instance

/-- 下降到实际有限层商，不选取任何截面。 -/
def rayClassDualLayerRepresentation :
    Representation O (Gal(New.Ω / E) ⧸ layerKer ℓ E b) N :=
  QuotientGroup.lift (layerKer ℓ E b) (rayClassDualNativeRepresentation h𝔮)
    (fun g hg ↦ rayClassDualNativeRepresentation_ker h𝔮 g hg)

/-- 有限商上生成元的精确作用公式。 -/
@[simp] theorem rayClassDualLayerRepresentation_mk (g : Gal(New.Ω / E)) :
    rayClassDualLayerRepresentation (O := O) (b := b) (B := B) h𝔮
      (QuotientGroup.mk g) = rayClassDualMinusGal h𝔮 g := rfl

/-- 有限层群环上的实际有界射线类对偶模。 -/
abbrev RayClassDualLayerModule :=
  (rayClassDualLayerRepresentation (O := O) (b := b) (B := B) h𝔮).asModule

end ERHLiteratureInputs
