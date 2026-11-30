import New.Congruences.FirstOrder.LayerConductorPlaces
import New.Congruences.FirstOrder.RibetLayerMinusIndex

/-! # 实际有限层上的 DK Stickelberger 元素

**作用**：在实际分圆层 H = E(μ_{ℓ^b}) 上构造 Dasgupta–Kakde 的平滑 Stickelberger 元素
（整系数"类词" dkClassWord），证明它在每个奇复特征上满足论文的 special-value 方程
（DKThetaValues），并在群环反演 # 与循环呈现下等于原数据给出的多项式 θ^#。

**在证明链中的位置**：上游使用层数据 LayerRibetDatum（平滑素数 q、整系数、生成元）、
layerEulerReading（平滑/耗尽的 Artin 读数）与 layerMinusSpecialization（减商特化）；
下游被 DasguptaKakdeLiteral（DK13LayerStatement 的语句来源，即 external.lean 的
dasguptaKakde 公理）与 DasguptaKakdeCyclic（用 dkClassWord_full_depletion 把 sharp
元素识别为 evalGen D.generator D.polynomial）使用。本文件不声明公理。

**对应论文**：论文 §2.2（定理 thm:lit-dk，即 Dasgupta–Kakde, Annals 197 (2023),
Theorem 1.3, equation (6)；作者 2022-02-15 版本 Introduction 与 §1, pp. 3–6）与附录 A
（"assumed statements" 段）。本文件只做词典式适配，不重复证明论文定理。

**主要声明**：
* DKThetaValues：论文 special-value 方程在实际有限层上的形式化陈述；
* dkClassWord：平滑系数放在原类标签上、基元素按逆 Frobenius 索引的整系数代表元；
* dkClassWord_values：类词在每个奇特征上满足 DK 方程（由平滑部分 zeta 恒等式得到）；
* dkTheta_eq_inverseClassWord：非 sharp 值等于减商中的逆标签类词；
* dkThetaSharp_eq_eval_polynomial：sharp 元素等于原调用方的多项式；
* dkClassWord_full_depletion：完全耗尽层上两条结论同时成立；
* dkThetaSharp_eq_classWord_awayTwo：同一相等在去掉 2 的源环中已经成立；
* dkTheta_eq_conductorTheta、dkConductorTheta_full_depletion：只耗尽导子时的相等，
  以及放大到 p 上全部素理想时乘上被省略 Euler 因子的公式。
-/

noncomputable section
open New NumberField New.OddPart New.OddPart.SelmerLayer
open New.OddPart.RitterWeiss New.OddPart.RitterWeiss.Tate New.BrumerStark ERH.DKRibet
open scoped MonoidAlgebra Classical

namespace ERH.LiteratureInputs

variable {p b : ℕ} [ThePrime p] {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]

attribute [local instance] layerBaseAlgebra ribetLayerCommGroup isGalois_layer_over_real
local notation "G" => RibetLayerGroup p E b
local notation "Γ" => MonoidHom.range (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (p ^ b))
local notation "Q" => RibetLayerQuotient p E b
local notation "c" => layerConjugation p E b
local notation "A⁻" => minusGroupRing ℤ_[p] G c
local notation "e" => minusGroupRingLayerEquivCyc (ℓ := p) (E := E) ℤ_[p] b
local notation "σ" => layerMinusSpecialization p E b

private local instance : NeZero (p ^ b) := ⟨pow_ne_zero b (Fact.out : p.Prime).ne_zero⟩
private local instance : Finite Q :=
  (layerPlusSubgroup p E b).toSubgroup.quotient_finite_of_isOpen (layerPlusSubgroup p E b).isOpen'
private local instance (R : Type) [CommRing R] : Algebra ℤ[G] (minusGroupRing R G c) :=
  minusScalarAlgebra R c

variable (D : LayerRibetDatum (p := p) (E := E) (b := b))

/-- 论文 special-value 方程在实际有限层上的形式：对实际伽罗瓦群 G 的每个奇复特征
（χ c ≠ 1），元素 W 的读数等于层上带平滑的 Euler 读数，且特征取逆元。
有限耗尽集为 S，平滑素数为 D.q。 -/
def DKThetaValues (S : Finset (FinPlace (maximalRealSubfield E))) (W : ℤ[G]) : Prop :=
  ∀ χ : G →* ℂˣ, χ c ≠ 1 →
    placeCharacterMap χ W = layerEulerReading p E b D.q S
      ((rationalAngleCharacter (χ.comp (layerQuotientRestriction p E b)))⁻¹)

/-- 整系数代表元：平滑后的系数放在原类标签上，基元素按逆 Frobenius 索引，
对应 DK 论文中平滑 Stickelberger 元素的整值写出。 -/
def dkClassWord : ℤ[G] :=
  letI : Fintype Q := Fintype.ofFinite _
  ∑ t : Q, D.coeff (layerPlusEmb p E b t) •
    MonoidAlgebra.of ℤ G ((layerQuotientRestriction p E b t)⁻¹)

/-- 由原数据的平滑部分 zeta 恒等式，上述类词在每一个奇特征上都满足 DK 定义方程。 -/
theorem dkClassWord_values (S : Finset (FinPlace (maximalRealSubfield E)))
    (hS : ∀ v : FinPlace (maximalRealSubfield E), v ∈ S ↔ D.symbol v.asIdeal = 0) :
    DKThetaValues D S (dkClassWord D) := by
  intro χ odd
  let : Fintype Q := Fintype.ofFinite _
  let θ := rationalAngleCharacter (χ.comp (layerQuotientRestriction p E b))
  have reading (t : Q) : qzToComplex (θ⁻¹ t) = χ ((layerQuotientRestriction p E b t)⁻¹) := by
    rw [MonoidHom.inv_apply, map_inv, map_inv, rationalAngleCharacter_spec]
    rfl
  have nontrivial : θ⁻¹ ≠ 1 := by
    intro bad
    have atConj := reading (layerPlusConj p E b)
    rw [bad, MonoidHom.one_apply, map_one, layerQuotientRestriction_conj, map_inv] at atConj
    exact odd (inv_eq_one.mp atConj.symm)
  have special := sum_qzToComplex_mul_theta_eq D.relative b S hS D.norm_frob D.sign_frob
    D.value_at_zero D.smoothing θ⁻¹ nontrivial
  change placeCharacterMap χ (∑ t : Q, D.coeff (layerPlusEmb p E b t) •
    MonoidAlgebra.of ℤ G ((layerQuotientRestriction p E b t)⁻¹)) = _
  rw [_root_.map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun t _ ↦ ?_) special
  rw [map_zsmul, reading]
  simp [placeCharacterMap, mul_comm]

/-- 基单元自同构在循环呈现下取整数值符号与单个循环坐标；这是下面系数比较的基石。 -/
private theorem cyclicImage_of (R : Type) [CommRing R] (g : G) :
    minusGroupRingLayerEquivCyc (ℓ := p) (E := E) R b
      (algebraMap ℤ[G] (minusGroupRing R G c) (MonoidAlgebra.of ℤ G g)) =
      MonoidAlgebra.single (layerAutEquivCycProd (ℓ := p) (E := E) b g).1
        (((layerAutEquivCycProd (ℓ := p) (E := E) b g).2 : ℤ) : R) := by
  have hmap : algebraMap ℤ[G] (minusGroupRing R G c) (MonoidAlgebra.of ℤ G g) =
      Ideal.Quotient.mk _ (MonoidAlgebra.single g (1 : R)) := by
    change Ideal.Quotient.mk _ (MonoidAlgebra.mapAlgHom G (Algebra.ofId ℤ R)
      (MonoidAlgebra.single g (1 : ℤ))) = _
    rw [MonoidAlgebra.mapAlgHom_single, map_one]
  rw [hmap]
  unfold minusGroupRingLayerEquivCyc
  simp only [AlgEquiv.trans_apply, minusGroupRingCongr_mk_single]
  change minusGroupRingProdUnitsIntEquiv R Γ
    (Ideal.Quotient.mk _ (MonoidAlgebra.single (layerAutEquivCycProd (ℓ := p) (E := E) b g)
      (1 : R))) = _
  rw [minusGroupRingProdUnitsIntEquiv_mk_single, mul_one]

/-- 循环呈现与系数环扩张交换：先取 ℤ 上的整坐标再强制转换到 R，
等于直接在 R 上取循环坐标。 -/
private theorem cyclicImage_coeff_cast (R : Type) [CommRing R] (W : ℤ[G]) (a : Γ) :
    (minusGroupRingLayerEquivCyc (ℓ := p) (E := E) R b
      (algebraMap ℤ[G] (minusGroupRing R G c) W)).coeff a =
      (((minusGroupRingLayerEquivCyc (ℓ := p) (E := E) ℤ b
        (algebraMap ℤ[G] (minusGroupRing ℤ G c) W)).coeff a : ℤ) : R) := by
  induction W using MonoidAlgebra.induction_on with
  | of g =>
    rw [cyclicImage_of, cyclicImage_of]
    by_cases h : a = (layerAutEquivCycProd (ℓ := p) (E := E) b g).1
    · subst a
      simp only [MonoidAlgebra.coeff_single, Finsupp.single_eq_same, Int.cast_id]
    · simp only [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h, Int.cast_zero]
  | add x y hx hy => simp [map_add, MonoidAlgebra.coeff_add, hx, hy]
  | smul n x hx =>
    simp only [map_zsmul, MonoidAlgebra.coeff_smul_apply]
    simp only [zsmul_eq_mul, Int.cast_id, Int.cast_mul, hx]

/-- 减商特化与群环反演 # 交换：投影后的反演等于反演后的投影。 -/
private theorem project_sharp (W : ℤ[G]) :
    σ (groupRingInvolution ℤ G W) = groupRingInvolution ℤ_[p] Γ (σ W) := by
  induction W using MonoidAlgebra.induction_on with
  | of g =>
    simpa only [MonoidAlgebra.of_apply, groupRingInvolution_single, inv_inv] using
      (groupRingInvolution_minus_inv (p := p) (E := E) (b := b) g⁻¹).symm
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_zsmul, hx]

/-- 在任一 p 进复嵌入下，DK 元素在生成元轨道 j 上的分量读数等于对应的 Euler 读数；
这是把逐特征方程提升为群环元素相等的关键一步。 -/
private theorem dkOrbitReading (S : Finset (FinPlace (maximalRealSubfield E))) (W : ℤ[G])
    (values : DKThetaValues D S W) (ι : PadicAlgCl p →+* ℂ)
    (j : CyclicRoster.Orbit ℤ_[p] (PadicAlgCl p) D.generator) :
    ι (D.fieldReading j (σ W)) = layerEulerReading p E b D.q S (D.orbitArtinCharacter ι j) := by
  let φ := ι.comp ((D.fieldReading j).comp σ)
  let χ := groupReading φ
  have odd : χ c ≠ 1 := by
    intro h
    have bad : ι (D.fieldReading j (σ (MonoidAlgebra.of ℤ G c))) = 1 := congrArg Units.val h
    rw [layerMinusSpecialization_conj, map_neg, map_one, map_neg, map_one] at bad
    norm_num at bad
  have read := values χ odd
  change placeCharacterMap (groupReading φ) W = _ at read
  rw [placeCharacterMap_groupReading] at read
  exact read

/-- 非 sharp 值等于减商中真实的逆标签类词；结论对某些 Euler 读数消失的层同样成立。 -/
theorem dkTheta_eq_inverseClassWord [HasUnitSubStar E] (W : ℤ[G])
    (values : DKThetaValues D (LayerRibetDatum.layerPrimesOver p E) W) :
    algebraMap ℤ[G] A⁻ W = algebraMap ℤ[G] A⁻
      (∑ g : G, D.coeff ((layerLabelEquiv (ℓ := p) b g).val)⁻¹ • MonoidAlgebra.of ℤ G g) := by
  apply (minusGroupRingLayerEquivCyc (ℓ := p) (E := E) ℤ_[p] b).injective
  rw [LayerRibetDatum.minusEquiv_specialization, minusGroupRingLayerEquivCyc_sum_inv]
  change σ W = groupRingInvolution ℤ_[p] Γ D.thetaSharp
  obtain ⟨ι⟩ := LayerRibetDatum.exists_padicAlgCl_embedding (p := p)
  exact D.eq_of_forall_fieldReading ι fun j ↦
    (dkOrbitReading D _ W values ι j).trans (D.reading_involution_thetaSharp_primesOver ι j).symm

/-- DK 定理 1.3 中的 sharp 元素在原射线类调用方的多项式处取值：
两个带符号系数、正幂次，正是 LayerRibetDatum.polynomial 的定义。 -/
theorem dkThetaSharp_eq_eval_polynomial [HasUnitSubStar E] (W : ℤ[G])
    (values : DKThetaValues D (LayerRibetDatum.layerPrimesOver p E) W) :
    e (algebraMap ℤ[G] A⁻ (groupRingInvolution ℤ G W)) =
      New.Selmer.evalGen ℤ_[p] D.generator D.polynomial := by
  have h := congrArg e (dkTheta_eq_inverseClassWord D W values)
  rw [LayerRibetDatum.minusEquiv_specialization, minusGroupRingLayerEquivCyc_sum_inv] at h
  change σ W = groupRingInvolution ℤ_[p] Γ D.thetaSharp at h
  rw [LayerRibetDatum.minusEquiv_specialization, project_sharp, h, groupRingInvolution_involutive, D.eval_polynomial]

/-- 在实际整类词上，定义特征方程与循环序中的相等同时在全耗尽层上成立，
两者由同一条平滑部分 zeta 恒等式供给。 -/
theorem dkClassWord_full_depletion [HasUnitSubStar E] :
    DKThetaValues D (LayerRibetDatum.layerPrimesOver p E) (dkClassWord D) ∧
      e (algebraMap ℤ[G] A⁻ (groupRingInvolution ℤ G (dkClassWord D))) =
        New.Selmer.evalGen ℤ_[p] D.generator D.polynomial := by
  have values := dkClassWord_values D (LayerRibetDatum.layerPrimesOver p E) fun v ↦
    (LayerRibetDatum.mem_layerPrimesOver_iff v).trans (D.relative.apply_eq_zero_iff_mem v).symm
  exact ⟨values, dkThetaSharp_eq_eval_polynomial D _ values⟩

/-- 在去 2 后的源环 ℤ[1/2][G]⁻ 中，同一 sharp 相等已经成立。
理由：循环呈现的每个坐标都是整数，故在 ℤ_p 中的相等已足以检测整循环序中的相等。 -/
theorem dkThetaSharp_eq_classWord_awayTwo [HasUnitSubStar E] (W : ℤ[G])
    (values : DKThetaValues D (LayerRibetDatum.layerPrimesOver p E) W) :
    let R := minusGroupRing (Localization.Away (2 : ℤ)) G c
    algebraMap ℤ[G] R (groupRingInvolution ℤ G W) =
      algebraMap ℤ[G] R (groupRingInvolution ℤ G (dkClassWord D)) := by
  let O := Localization.Away (2 : ℤ)
  intro R
  let X := groupRingInvolution ℤ G W
  let Y := groupRingInvolution ℤ G (dkClassWord D)
  have hp : e (algebraMap ℤ[G] A⁻ X) = e (algebraMap ℤ[G] A⁻ Y) :=
    (dkThetaSharp_eq_eval_polynomial D W values).trans (dkClassWord_full_depletion D).2.symm
  apply (minusGroupRingLayerEquivCyc (ℓ := p) (E := E) O b).injective
  ext a
  have same := congrArg (fun z : ℤ_[p][Γ] ↦ z.coeff a) hp
  change (e (algebraMap ℤ[G] A⁻ X)).coeff a = (e (algebraMap ℤ[G] A⁻ Y)).coeff a at same
  rw [cyclicImage_coeff_cast ℤ_[p] X, cyclicImage_coeff_cast ℤ_[p] Y] at same
  have integral := Int.cast_injective (α := ℤ_[p]) same
  exact (cyclicImage_coeff_cast O X a).trans
    ((congrArg (Int.cast : ℤ → O) integral).trans (cyclicImage_coeff_cast O Y a).symm)

/-- 若只在导子处耗尽，字面 DK 元素给出原导子元素 D.conductorTheta，
在整值消失的特征轨道上同样成立。 -/
theorem dkTheta_eq_conductorTheta [HasUnitSubStar E] (W : ℤ[G])
    (values : DKThetaValues D (conductorPlaces p E b) W) :
    e (algebraMap ℤ[G] A⁻ W) = D.conductorTheta := by
  rw [LayerRibetDatum.minusEquiv_specialization]
  obtain ⟨ι⟩ := LayerRibetDatum.exists_padicAlgCl_embedding (p := p)
  exact D.eq_of_forall_fieldReading ι fun j ↦
    (dkOrbitReading D _ W values ι j).trans (D.fieldReading_conductorTheta ι j).symm

/-- 对只耗尽导子处元素的 W，放大到 p 上全部素理想时乘上被省略的 Euler 因子乘积：
这是二进情形（p = 2）所需的关键形式，等式在该情形同样成立。 -/
theorem dkConductorTheta_full_depletion [HasUnitSubStar E] (W : ℤ[G])
    (values : DKThetaValues D (conductorPlaces p E b) W) :
    groupRingInvolution ℤ_[p] Γ (New.Selmer.evalGen ℤ_[p] D.generator D.polynomial) =
      (∏ v ∈ LayerRibetDatum.layerPrimesOver p E \ conductorPlaces p E b,
        LayerRibetDatum.preEuler p b E v) * e (algebraMap ℤ[G] A⁻ W) := by
  obtain ⟨ι⟩ := LayerRibetDatum.exists_padicAlgCl_embedding (p := p)
  rw [D.eval_polynomial, D.involution_thetaSharp_eq_prod_mul ι, dkTheta_eq_conductorTheta D W values]

end ERH.LiteratureInputs
