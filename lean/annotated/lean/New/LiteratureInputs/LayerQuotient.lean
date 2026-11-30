import New.LiteratureInputs.RayClassDualAction

/-! # 类群 Fitting 比较所用的有限分圆商

**作用**：构造并记录 layerKer ℓ E b 的正规性、层商 Gal(Ω/E) ⧸ layerKer 与分圆特征群
Γ 的 range 之间的乘性同构 layerQuotientEquivRange、商群的交换性与有限性；并对有界
射线类对偶给出按分圆特征重索引的表示 rayClassDualCyclicRepresentation 及其模
RayClassDualCyclicModule。

**在证明链中的位置**：上游是 RayClassDualAction（rayClassDualLayerRepresentation）；
下游被 FullDualAction 与 RayClassFitting 使用（把实际作用搬到循环呈现上）。
本文件不声明公理。

**对应论文**：论文 §2.2（定理 thm:lit-dk 的 Fitting 比较到有限循环呈现）与附录 A.2。

**主要声明**：
* layerQuotientNormal / layerQuotientCommGroup / layerQuotientFinite：层商的基本群论性质；
* layerQuotientEquivRange：Gal(Ω/E) ⧸ layerKer ≃* Γ.range；
* rayClassDualCyclicRepresentation（及其 simp 作用公式）：按分圆特征重索引的有界
  射线类对偶表示；
* RayClassDualCyclicModule：论文比较中循环群环上的实际有界射线对偶模。
-/
noncomputable section
open New NumberField New.OddPart

namespace ERHLiteratureInputs

variable (ℓ : ℕ) [New.ThePrime ℓ] (E : Type) [Field E] [NumberField E]
  [Algebra E New.Ω] (b : ℕ)

/-- layerKer 的正规性：这是构造商群所需的实例。 -/
instance layerQuotientNormal : (layerKer ℓ E b).Normal := by
  unfold layerKer
  infer_instance

/-- 层商嵌入有限分圆单位群。 -/
def layerQuotientEquivRange :
    (Gal(New.Ω / E) ⧸ layerKer ℓ E b) ≃*
      (New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b)).range :=
  QuotientGroup.quotientKerEquivRange _

/-- 层商是交换群（经 layerQuotientEquivRange 继承 Γ 的交换性）。 -/
instance layerQuotientCommGroup : CommGroup (Gal(New.Ω / E) ⧸ layerKer ℓ E b) :=
  { (inferInstance : Group (Gal(New.Ω / E) ⧸ layerKer ℓ E b)) with
    mul_comm := fun x y ↦ (layerQuotientEquivRange ℓ E b).injective (by
      simp only [map_mul, mul_comm]) }

/-- 层商有限（可嵌入有限分圆单位群）。 -/
instance layerQuotientFinite : Finite (Gal(New.Ω / E) ⧸ layerKer ℓ E b) := by
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
  exact Finite.of_injective (layerQuotientEquivRange ℓ E b)
    (layerQuotientEquivRange ℓ E b).injective


variable {ℓ E b} [IsCMField E] {O : Type} [CommRing O] {B : ℕ}
  {𝔮 : FinPlace (maximalRealSubfield E)}
  (h𝔮 : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal)

local notation "N" => rayClassDualMinus ℓ E O b B ∅
  (layerPlacesAbove ℓ E b 𝔮)
  (empty_stable_twist b 1 true) (layerPlacesAbove_stable_twist b 1 true 𝔮)

/-- 同一个实际反变作用，改用分圆特征作指标。 -/
def rayClassDualCyclicRepresentation :
    Representation O
      (New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b)).range N :=
  (rayClassDualLayerRepresentation h𝔮).comp
    (layerQuotientEquivRange ℓ E b).symm.toMonoidHom

/-- 循环呈现上生成元的作用公式：与原生作用 rayClassDualMinusGal h𝔮 g 一致。 -/
@[simp] theorem rayClassDualCyclicRepresentation_apply (g : Gal(New.Ω / E)) :
    rayClassDualCyclicRepresentation (O := O) (b := b) (B := B) h𝔮
      ⟨New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) g, g, rfl⟩ =
      rayClassDualMinusGal h𝔮 g := by
  change rayClassDualLayerRepresentation h𝔮
    ((layerQuotientEquivRange ℓ E b).symm
      ((layerQuotientEquivRange ℓ E b) (QuotientGroup.mk g))) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

/-- 论文比较中循环群环上的实际有界射线对偶。 -/
abbrev RayClassDualCyclicModule :=
  (rayClassDualCyclicRepresentation (O := O) (b := b) (B := B) h𝔮).asModule

end ERHLiteratureInputs
