import New.LiteratureInputs.BrumerStarkFullDualFitting
import New.LiteratureInputs.LayerQuotient

/-! # 满 Pontryagin 对偶上的有限层作用

**作用**：在 DK 的满反变对偶上逐层构造作用：先给出 Gal(Ω/E) 的原生表示（按逆射线类
自同构预复合），证明 layerKer ℓ E b 的元素作用平凡，从而下降到有限商
Gal(Ω/E) ⧸ layerKer，再经 layerQuotientEquivRange 重索引为以分圆特征群 Γ 为指标的
循环表示。本文件另有若干自同构的乘性与单位性引理。

**在证明链中的位置**：上游是 BrumerStarkFullDualFitting（layerRayPontryaginConj 等
满对偶工具）与 LayerQuotient（有限商与 Γ 的等同）；下游被 FullDualTensor（标量扩张）
与 DasguptaKakdeLiteral 使用，DasguptaKakdeCyclic 中的 dkRayDualIdelicEquiv_cyclic 也
引用这里的 fullRayDualCyclicRepresentation。本文件不声明公理。

**对应论文**：论文 §2.2（定理 thm:lit-dk 中反变对偶上的作用约定 (σf)(x) = f(σ⁻¹x)）
与附录 A.2。

**主要声明**：
* layerTwistAut_mul_false / layerTwistAut_eq_one_of_mem：扭自同构的乘性与层核上平凡性；
* layerRayClass_gal_mul / layerRayClass_gal_eq_id：射线类自同构的乘性与层核上恒等；
* fullRayDualNativeRepresentation：Gal(Ω/E) 在满对偶 D 上的原生表示；
* fullRayDualNativeRepresentation_ker：层核元素作用平凡；
* fullRayDualLayerRepresentation：下降到有限层商的表示；
* fullRayDualCyclicRepresentation：按分圆特征重索引的循环表示。
-/
noncomputable section
namespace ERH.LiteratureInputs
open New New.OddPart New.BrumerStark NumberField

/-- 除子作用的乘性（在远离 T 的除子群上）。 -/
private theorem divOffAct_mul' {H G : Type*} [Field H] [NumberField H]
    [Group G] [MulSemiringAction G H]
    (T : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 H))) [StablePrimes G T]
    (g h : G) (d : divisorsOff H T) :
    divOffAct T (g * h) d = divOffAct T g (divOffAct T h d) := by
  apply Subtype.ext
  apply Finsupp.ext
  intro w
  let v := primeAct (g * h)⁻¹ w
  have hw : w = primeAct (g * h) v := (primeAct_apply_inv (g * h) w).symm
  change divAct (g * h) d.val w = divAct g (divAct h d.val) w
  rw [hw, divAct_apply, primeAct_mul, divAct_apply, divAct_apply]

/-- 除子作用的单位性。 -/
private theorem divOffAct_one' {H G : Type*} [Field H] [NumberField H]
    [Group G] [MulSemiringAction G H]
    (T : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 H))) [StablePrimes G T]
    (d : divisorsOff H T) : divOffAct T (1 : G) d = d := by
  apply Subtype.ext
  apply Finsupp.ext
  intro w
  change divAct (1 : G) d.val w = d.val w
  have he := divAct_apply (1 : G) d.val w
  simpa only [primeAct_one] using he

variable {ℓ b : ℕ} [ThePrime ℓ] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E Ω] (𝔮 : FinPlace (maximalRealSubfield E))

local notation "R" => Additive (IdeleRayClassGroup (layerField ℓ E b) ∅
  (layerPlacesAbove ℓ E b 𝔮))
local notation "D" => layerRayPontryaginMinus (ℓ := ℓ) (b := b) 𝔮

/-- 扭自同构在 ε = false 时的乘性。 -/
theorem layerTwistAut_mul_false (g h : Gal(Ω / E)) :
    layerTwistAut (ℓ := ℓ) b 𝔮 (g * h) false =
      layerTwistAut b 𝔮 g false * layerTwistAut b 𝔮 h false := by
  refine Subtype.ext (RingEquiv.ext fun z ↦ Subtype.ext ?_)
  change (g * h) • (z : Ω) = g • (h • (z : Ω))
  exact mul_smul g h (z : Ω)

/-- layerKer 中的元素给出平凡的扭自同构。 -/
theorem layerTwistAut_eq_one_of_mem (g : Gal(Ω / E)) (hg : g ∈ layerKer ℓ E b) :
    layerTwistAut (ℓ := ℓ) b 𝔮 g false = 1 := by
  refine Subtype.ext (RingEquiv.ext fun z ↦ Subtype.ext ?_)
  change g • (z : Ω) = (z : Ω)
  exact z.property ⟨g, hg⟩

/-- 射线类自同构的乘性（在所需的稳定扭转条件下）。 -/
theorem layerRayClass_gal_mul (g h : Gal(Ω / E)) (a : R) :
    (galRayClassAut b (g * h) (empty_stable_twist b (g * h) false)
      (layerPlacesAbove_stable_twist b (g * h) false 𝔮)).toAdditive a =
    (galRayClassAut b g (empty_stable_twist b g false)
      (layerPlacesAbove_stable_twist b g false 𝔮)).toAdditive
        ((galRayClassAut b h (empty_stable_twist b h false)
          (layerPlacesAbove_stable_twist b h false 𝔮)).toAdditive a) := by
  obtain ⟨d, rfl⟩ := SelmerLayer.divisorToRay_surjective a
  change (twistRayClassAut b (g * h) false _ _).toAdditive (SelmerLayer.divisorToRay d) =
    (twistRayClassAut b g false _ _).toAdditive
      ((twistRayClassAut b h false _ _).toAdditive (SelmerLayer.divisorToRay d))
  rw [← divisorToRay_twist, ← divisorToRay_twist, ← divisorToRay_twist,
    layerTwistAut_mul_false, divOffAct_mul']

/-- layerKer 中的元素在射线类群上作用为恒等。 -/
theorem layerRayClass_gal_eq_id (g : Gal(Ω / E)) (hg : g ∈ layerKer ℓ E b) (a : R) :
    (galRayClassAut b g (empty_stable_twist b g false)
      (layerPlacesAbove_stable_twist b g false 𝔮)).toAdditive a = a := by
  obtain ⟨d, rfl⟩ := SelmerLayer.divisorToRay_surjective a
  change (twistRayClassAut b g false _ _).toAdditive (SelmerLayer.divisorToRay d) = _
  rw [← divisorToRay_twist, layerTwistAut_eq_one_of_mem 𝔮 g hg, divOffAct_one']

/-- 把射线类自同构打包为加法群 R 上的加法自同态。 -/
def layerRayClassAction (g : Gal(Ω / E)) : R →+ R :=
  (galRayClassAut b g (empty_stable_twist b g false)
    (layerPlacesAbove_stable_twist b g false 𝔮)).toAdditive.toAddMonoidHom

/-- 实际的满对偶作用：在通过有限商之前，直接由 Gal(Ω/E) 作用。 -/
def fullRayDualNativeRepresentation : Representation ℤ (Gal(Ω / E)) D where
  toFun g := (layerRayPontryaginConj 𝔮 g).toIntLinearMap
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro a
    change f.val ((galRayClassAut b (1 : Gal(Ω / E))⁻¹ _ _).toAdditive a) = f.val a
    exact congrArg f.val (layerRayClass_gal_eq_id 𝔮 (1 : Gal(Ω / E))⁻¹
      ((layerKer ℓ E b).inv_mem (Subgroup.one_mem _)) a)
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro a
    change f.val ((galRayClassAut b (g * h)⁻¹ _ _).toAdditive a) =
      f.val ((galRayClassAut b h⁻¹ _ _).toAdditive
        ((galRayClassAut b g⁻¹ _ _).toAdditive a))
    change f.val (layerRayClassAction 𝔮 (g * h)⁻¹ a) =
      f.val (layerRayClassAction 𝔮 h⁻¹ (layerRayClassAction 𝔮 g⁻¹ a))
    rw [mul_inv_rev]
    exact congrArg f.val (layerRayClass_gal_mul 𝔮 h⁻¹ g⁻¹ a)

/-- 层核元素在满对偶上的原生作用平凡，故表示可下降到有限层商。 -/
theorem fullRayDualNativeRepresentation_ker (g : Gal(Ω / E))
    (hg : g ∈ layerKer ℓ E b) :
    fullRayDualNativeRepresentation (b := b) 𝔮 g = 1 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro a
  change f.val ((galRayClassAut b g⁻¹ _ _).toAdditive a) = f.val a
  rw [layerRayClass_gal_eq_id 𝔮 g⁻¹ ((layerKer ℓ E b).inv_mem hg)]

/-- 满源对偶确实是有限分圆层上的模（下降到有限层商）。 -/
def fullRayDualLayerRepresentation :
    Representation ℤ (Gal(Ω / E) ⧸ layerKer ℓ E b) D :=
  QuotientGroup.lift (layerKer ℓ E b) (fullRayDualNativeRepresentation 𝔮)
    (fun g hg ↦ fullRayDualNativeRepresentation_ker 𝔮 g hg)

/-- 用减群环识别中使用的分圆特征群范围重新索引。 -/
def fullRayDualCyclicRepresentation :
    Representation ℤ
      (New.cyclotomicCharMod (Γ := Gal(Ω / E)) Ω (ℓ ^ b)).range D :=
  (fullRayDualLayerRepresentation 𝔮).comp
    (ERHLiteratureInputs.layerQuotientEquivRange ℓ E b).symm.toMonoidHom

end ERH.LiteratureInputs
