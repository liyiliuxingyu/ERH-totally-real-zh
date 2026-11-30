import New.LiteratureInputs.FullDualAction
import New.LiteratureInputs.RayClassFitting

/-! # 实际满射线类对偶的标量扩张

**作用**：把 FullDualAction 构造的满对偶循环表示标量扩张到任意交换环 O，得到
O ⊗[ℤ] D 上的循环表示以及模 FullDualTensorModule；并证明若干有限性实例，最后把
群环上的 Fitting 隶属沿多项式呈现（X ↦ layerCyclicClass g，模 X^m − 1）转移到
Module.AEval' 上。

**在证明链中的位置**：上游是 FullDualAction（满对偶的原生/层/循环表示）与
RayClassFitting（层循环类及其生成/阶引理）；下游被 BrumerStarkStage、BrumerStarkCofinal
与 DasguptaKakdeCyclic 使用。本文件不声明公理。

**对应论文**：论文 §2.2（定理 thm:lit-dk 的 Fitting 关系降维）与附录 A.2。

**主要声明**：
* fullRayDualTensorRepresentation：无作用参数的标量扩张源作用；
* FullDualTensorModule：循环群环上的满源模；
* fullRayDualTensorRepresentation_apply：生成元按张量 End O (layerRayPontryaginConj g) 作用；
* 三个 Module.Finite 实例：底层射线类群有限，故张量模在 O、O[Cyc]、O[X] 上有限；
* fullRayDualFitting_polynomial：由群环上的 Fitting 隶属推出多项式呈现上的 Fitting 隶属。
-/
noncomputable section
namespace ERH.LiteratureInputs
open New New.OddPart New.OddPart.SelmerLayer New.BrumerStark NumberField Polynomial
open scoped TensorProduct

variable {ℓ b : ℕ} [ThePrime ℓ] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E Ω] (𝔮 : FinPlace (maximalRealSubfield E))
  (O : Type) [CommRing O]

local notation "D" => layerRayPontryaginMinus (ℓ := ℓ) (b := b) 𝔮
local notation "Cyc" => MonoidHom.range (cyclotomicCharMod (Γ := Gal(Ω / E)) Ω (ℓ ^ b))

/-- 实际的标量扩张源作用：不携带任何作用参数。 -/
def fullRayDualTensorRepresentation : Representation O Cyc (O ⊗[ℤ] D) :=
  (Module.End.baseChangeHom ℤ O D).toMonoidHom.comp
    (fullRayDualCyclicRepresentation 𝔮)

/-- 循环群环上的满源模。 -/
abbrev FullDualTensorModule := (fullRayDualTensorRepresentation (b := b) 𝔮 O).asModule

/-- 生成元的作用：把 layerCyclicClass g 送到张量后的 layerRayPontryaginConj g。 -/
theorem fullRayDualTensorRepresentation_apply (g : Gal(Ω / E)) :
    fullRayDualTensorRepresentation (b := b) 𝔮 O
      (ERHLiteratureInputs.layerCyclicClass (b := b) g) =
        tensorEnd O (layerRayPontryaginConj (b := b) 𝔮 g) := by
  change ((fullRayDualLayerRepresentation 𝔮)
    ((ERHLiteratureInputs.layerQuotientEquivRange ℓ E b).symm
      ((ERHLiteratureInputs.layerQuotientEquivRange ℓ E b) (QuotientGroup.mk g)))).baseChange O = _
  rw [MulEquiv.symm_apply_apply]
  rfl

/-- 底层的射线类群有限，故满对偶 D 作为集合也有限。 -/
instance finite_layerRayPontryaginMinus : Finite D := by
  have : Finite (divisorsOff (layerField ℓ E b) (layerPlacesAbove ℓ E b 𝔮) ⧸
      principalDivisors (layerField ℓ E b) (layerPlacesAbove ℓ E b 𝔮)) :=
    finite_brumerStark_rayClassGroup (finite_layerPlacesAbove (ℓ := ℓ) (E := E) b 𝔮)
  have : Finite (Additive (IdeleRayClassGroup (layerField ℓ E b) ∅
      (layerPlacesAbove ℓ E b 𝔮))) :=
    Finite.of_equiv _ (ideleRayClassGroupEmptyEquivBrumerStark
      (finite_layerPlacesAbove (ℓ := ℓ) (E := E) b 𝔮)).symm.toEquiv
  exact inferInstance

/-- O ⊗[ℤ] D 在 O 上有限生成。 -/
instance moduleFinite_fullRayDualTensor : Module.Finite O (O ⊗[ℤ] D) := by
  have : Module.Finite ℤ D := Module.Finite.of_finite
  infer_instance

/-- 满源模在循环群环 O[Cyc] 上有限生成。 -/
instance moduleFinite_FullDualTensorModule :
    Module.Finite (MonoidAlgebra O Cyc) (FullDualTensorModule (b := b) 𝔮 O) := by
  have : Module.Finite O (FullDualTensorModule (b := b) 𝔮 O) :=
    Module.Finite.equiv (fullRayDualTensorRepresentation (b := b) 𝔮 O).asModuleEquiv.symm
  exact Module.Finite.of_restrictScalars_finite O _ _

/-- 相应多项式模在 O[X] 上有限生成。 -/
instance moduleFinite_fullRayDualTensor_polynomial (g : Gal(Ω / E)) :
    Module.Finite O[X] (Module.AEval' (tensorEnd O (layerRayPontryaginConj (b := b) 𝔮 g))) := by
  have : Module.Finite O (Module.AEval' (tensorEnd O (layerRayPontryaginConj (b := b) 𝔮 g))) :=
    Module.Finite.equiv (Module.AEval'.of (tensorEnd O (layerRayPontryaginConj (b := b) 𝔮 g)))
  exact Module.Finite.of_restrictScalars_finite O _ _

/-- 把满对偶上的 Fitting 隶属沿循环生成元的呈现转移到多项式环上（模 X^m − 1）。 -/
theorem fullRayDualFitting_polynomial
    (g : Gal(Ω / E)) (m : ℕ) (hm : 0 < m)
    (hgen : ∀ x : Gal(Ω / E), ∃ i : ℕ, (g ^ i)⁻¹ * x ∈ layerKer ℓ E b)
    (hord : ∀ i : ℕ, g ^ i ∈ layerKer ℓ E b ↔ m ∣ i)
    {p : O[X]}
    (hp : New.Selmer.evalGen O (ERHLiteratureInputs.layerCyclicClass (b := b) g) p ∈
      New.Selmer.fitt (MonoidAlgebra O Cyc) (FullDualTensorModule (b := b) 𝔮 O)) :
    p ∈ New.Selmer.fitt O[X]
      (Module.AEval' (tensorEnd O (layerRayPontryaginConj (b := b) 𝔮 g))) ⊔
      Ideal.span {(X ^ m - 1 : O[X])} := by
  let ρ := fullRayDualTensorRepresentation (b := b) 𝔮 O
  let G : ρ.asModule →ₗ[O] ρ.asModule :=
    Algebra.lsmul O O ρ.asModule
      (MonoidAlgebra.of O Cyc (ERHLiteratureInputs.layerCyclicClass (b := b) g))
  let G' := tensorEnd O (layerRayPontryaginConj (b := b) 𝔮 g)
  have he : ∀ x, ρ.asModuleEquiv (G x) = G' (ρ.asModuleEquiv x) := by
    intro x
    change ρ.asModuleEquiv
      (MonoidAlgebra.of O Cyc (ERHLiteratureInputs.layerCyclicClass (b := b) g) • x) = _
    have hs := (Representation.asModuleEquiv_symm_map_rho ρ
      (ERHLiteratureInputs.layerCyclicClass (b := b) g) (ρ.asModuleEquiv x)).symm
    rw [LinearEquiv.symm_apply_apply] at hs
    rw [hs, LinearEquiv.apply_symm_apply]
    exact congrArg (fun f ↦ f (ρ.asModuleEquiv x)) (fullRayDualTensorRepresentation_apply 𝔮 O g)
  have : Module.Finite O[X] (Module.AEval' G) :=
    module_finite_aeval_of_linearEquiv G' G ρ.asModuleEquiv.symm (by
      intro x
      apply ρ.asModuleEquiv.injective
      simp only [LinearEquiv.apply_symm_apply, he])
  have ht := mem_fitt_aeval_sup_of_groupRing (N := ρ.asModule) hm
    (ERHLiteratureInputs.layerCyclicClass_generates g hgen)
    (ERHLiteratureInputs.layerCyclicClass_order g m hord) hp
  rwa [fitt_aeval_eq_of_linearEquiv G G' ρ.asModuleEquiv he] at ht

end ERH.LiteratureInputs
