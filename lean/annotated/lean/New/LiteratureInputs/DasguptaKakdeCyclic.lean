import New.LiteratureInputs.DasguptaKakdeLiteral
import New.LiteratureInputs.FullDualTensor
import New.Congruences.FirstOrder.RibetLayerMinusIndex
import New.Congruences.BrumerStark.PadicNormIndexH5

/-! # 循环呈现下的 DK 射线类 Fitting 关系

**作用**：把 DK 定理 1.3（减群环 ℤ[1/2][G]⁻ 上的满反变对偶）的 Fitting 关系，
转换为证明所需的、ℤ_[ℓ][Γ] 上由 FullDualTensorModule 给出的实际循环呈现上的
Fitting 关系。核心构造是反称化映射：它把满对偶映到标量扩张的反不变对偶上，
而该复合在反不变整特征上等于"乘 2"；因为 ℓ ≠ 2，2 在 ℤ_[ℓ] 中可逆，于是复合
为满射，而 Fitting 隶属沿满射传递（Fitting 理想在商模下变大）。

**在证明链中的位置**：上游是 external.lean 的 dasguptaKakde 公理给出的
DK13LayerStatement（在 DasguptaKakdeLiteral 中定义，其 θ 元素由 BrumerStarkTheta
识别），以及 FullDualAction、FullDualTensor、LayerQuotient、RayClassFitting
构造的实际作用与循环呈现；下游由 DasguptaKakde.oddRayClassSpecializations_of_dasguptaKakde
调用。本文件不声明公理。

**对应论文**：论文 §2.2（定理 thm:lit-dk）与附录 A.2（dasguptaKakde 公理的适配说明：
"the passage ... to the cyclic presentation ... is proved in the formal development"）。
反称化与乘 2 的论证是形式化内部构造，论文正文未逐条写出。

**主要声明**：
* antisym：从满对偶到反不变对偶的反称化加法同态；
* antisym_include、antisym_conj、antisym_cyclic：反称化在反不变元素上是乘 2、
  与共轭作用反交换、与循环作用相容；
* sendChar、send_basis、sendLinear：把反称化后的元素送入张量模并验证 ℤ[G]-线性；
* send_onto：ℓ ≠ 2 时标量扩张后的复合为满射（关键算术步骤）；
* dk13_fullRayDualCyclicFitting：由满对偶上的 DK 关系推出循环呈现上的 Fitting 关系。
-/

noncomputable section
namespace ERH.LiteratureInputs
open New New.OddPart New.OddPart.SelmerLayer New.BrumerStark NumberField
open New.OddPart.RitterWeiss.Tate
open scoped MonoidAlgebra TensorProduct

variable {ℓ b : ℕ} [ThePrime ℓ] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E Ω]
attribute [local instance] layerBaseAlgebra ribetLayerCommGroup
local notation "GalH" => RibetLayerGroup ℓ E b
local notation "conjH" => layerConjugation ℓ E b
local notation "Cyc" => MonoidHom.range (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (ℓ ^ b))
local notation "A" => ℤ[GalH]
local notation "B" => ℤ_[ℓ][Cyc]
local notation "σ" => layerMinusSpecialization ℓ E b

variable (q : FinPlace (maximalRealSubfield E))
local notation "V" => DKRayDual (ℓ := ℓ) (b := b) q
local notation "ρ" => dkRayDualRepresentation (ℓ := ℓ) (b := b) q
local notation "ι" => dkRayDualIdelicEquiv (ℓ := ℓ) (b := b) q
local notation "M" => layerRayPontryaginMinus (ℓ := ℓ) (b := b) q
local notation "τ" => fullRayDualCyclicRepresentation (ℓ := ℓ) (b := b) q
local notation "T" => fullRayDualTensorRepresentation (ℓ := ℓ) (b := b) q ℤ_[ℓ]
local notation "cR" => MulEquiv.toAdditive (starRayClassAut b (empty_stable_twist b 1 true)
  (layerPlacesAbove_stable_twist b 1 true q))

/-- 共轭作用在读数值上的公式：ι(ρ(c) f)(x) = ι f(cR x)，
由 c 为对合以及 cR 的定义得到。 -/
private theorem conj_read (f : V) (x) : ι (ρ conjH f) x = ι f (cR x) :=
  dkRayDualIdelicEquiv_apply_inverse q conjH 1 true
    (mul_eq_one_iff_eq_inv.mp (layerConj_sq b)) f x

/-- 层共轭作用是对合：连续作用两次等于恒等。 -/
private theorem twice_conj (f : V) : ρ conjH (ρ conjH f) = f := by
  change (ρ conjH * ρ conjH) f = f
  rw [← map_mul, layerConj_sq, map_one]
  rfl

/-- 传输特征与其共轭之差的整值结构：把 f − f∘c 送入反不变对偶 M。 -/
private def antisym : V →+ M where
  toFun f := ⟨ι (f - ρ conjH f), by
    apply AddMonoidHom.ext
    intro x
    change ι (f - ρ conjH f) (cR x) = -(ι (f - ρ conjH f) x)
    rw [← conj_read, map_sub, twice_conj, ← neg_sub, map_neg]
    rfl⟩
  map_zero' := Subtype.ext (by simp)
  map_add' f g := Subtype.ext (by simp [add_sub_add_comm])

/-- 反称化在"包含"进来的反不变元素上等于乘 2：这是 ℓ ≠ 2 时可逆性的来源。 -/
private theorem antisym_include (f : M) : antisym q ((ι).symm f.val) = f + f := by
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  change ι ((ι).symm f.val - ρ conjH ((ι).symm f.val)) x = f.val x + f.val x
  rw [map_sub, AddMonoidHom.sub_apply, conj_read, AddEquiv.apply_symm_apply]
  have hf : f.val (cR x) = -f.val x := DFunLike.congr_fun f.property x
  rw [hf, sub_neg_eq_add]

/-- 反称化与共轭作用反交换（差一个符号）。 -/
private theorem antisym_conj (f : V) : antisym q (ρ conjH f) = -antisym q f := by
  apply Subtype.ext
  change ι (ρ conjH f - ρ conjH (ρ conjH f)) = -ι (f - ρ conjH f)
  rw [twice_conj, ← neg_sub, map_neg]

/-- 反称化与层作用相容：a 在满对偶上的作用对应循环表示 τ 的作用。 -/
private theorem antisym_cyclic (g : Gal(Ω/E)) (f : V) :
    antisym q (ρ (layerAction b g false) f) =
      τ (ERHLiteratureInputs.layerCyclicClass (b := b) g) (antisym q f) := by
  let a : GalH := layerAction b g false
  have comm : ρ conjH (ρ a f) = ρ a (ρ conjH f) := by
    change (ρ conjH * ρ a) f = (ρ a * ρ conjH) f
    rw [← map_mul, mul_comm conjH a, map_mul]
  apply Subtype.ext
  change ι (ρ a f - ρ conjH (ρ a f)) = _
  rw [comm, ← map_sub]
  have act := dkRayDualIdelicEquiv_cyclic q g (antisym q f)
  change ι (ρ a ((ι).symm (ι (f - ρ conjH f)))) = _ at act
  rwa [AddEquiv.symm_apply_apply] at act

private local instance : Algebra A B := (σ).toAlgebra
private local instance : Module A (T).asModule := Module.compHom (T).asModule σ
private local instance : IsScalarTower A B (T).asModule :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- 把 M 中元素送成单个张量 1 ⊗ x 的加法同态。 -/
private def oneTensor : M →+ (T).asModule :=
  (T).asModuleEquiv.symm.toAddMonoidHom.comp ((TensorProduct.mk ℤ ℤ_[ℓ] M 1).toAddMonoidHom)

/-- 反称化后再取单张量，得到 V → 张量模的加法同态。 -/
private def sendChar : V →+ (T).asModule := (oneTensor q).comp (antisym q)

/-- ε = false 的层作用与 σ 的群环作用相容。 -/
private theorem send_false (g : Gal(Ω/E)) (f : V) :
    sendChar q (ρ (layerAction b g false) f) =
      σ (MonoidAlgebra.of ℤ GalH (layerAction b g false)) • sendChar q f := by
  have hb : σ (MonoidAlgebra.of ℤ GalH (layerAction b g false)) =
      MonoidAlgebra.of ℤ_[ℓ] Cyc (ERHLiteratureInputs.layerCyclicClass (b := b) g) := by
    rw [LayerRibetDatum.layerMinusSpecialization_of, layerOverCM_action, layerLabelEquiv_apply]
    rfl
  rw [hb]
  change (T).asModuleEquiv.symm (1 ⊗ₜ[ℤ] antisym q (ρ (layerAction b g false) f)) =
    _ • (T).asModuleEquiv.symm (1 ⊗ₜ[ℤ] antisym q f)
  rw [← Representation.asModuleEquiv_symm_map_rho, antisym_cyclic]
  rfl

/-- 任意 g ∈ G 的兼容性：用 exists_layerAction 分成 ε = false 与 ε = true 两种情形。 -/
private theorem send_basis (g : GalH) (f : V) :
    sendChar q (ρ g f) = σ (MonoidAlgebra.of ℤ GalH g) • sendChar q f := by
  obtain ⟨a, ε, rfl⟩ := exists_layerAction b g
  cases ε with
  | false => exact send_false q a f
  | true =>
    let t : GalH := layerAction b a false
    let basis := MonoidAlgebra.of ℤ GalH
    have hr : σ (basis (conjH * t)) = -σ (basis t) := by
      rw [map_mul basis conjH t, map_mul σ (basis conjH) (basis t)]
      change σ (MonoidAlgebra.of ℤ GalH conjH) * σ (basis t) = _
      rw [layerMinusSpecialization_conj, neg_one_mul]
    have hm : sendChar q (ρ conjH (ρ t f)) = -sendChar q (ρ t f) :=
      (congrArg (oneTensor q) (antisym_conj q (ρ t f))).trans
        ((oneTensor q).map_neg (antisym q (ρ t f)))
    calc
      sendChar q (ρ (layerAction b a true) f) = sendChar q (ρ conjH (ρ t f)) :=
        congrArg (sendChar q) (DFunLike.congr_fun (map_mul ρ conjH t) f)
      _ = -sendChar q (ρ t f) := hm
      _ = -(σ (basis t) • sendChar q f) := congrArg Neg.neg (send_false q a f)
      _ = σ (basis (layerAction b a true)) • sendChar q f :=
        (neg_smul (σ (basis t)) (sendChar q f)).symm.trans
          (congrArg (fun r : B ↦ r • sendChar q f) hr.symm)

/-- 把 sendChar 线性化为 ℤ[G]-线性映射（源取表示对应的 asModule）。 -/
private def sendLinear : (ρ).asModule →ₗ[A] (T).asModule where
  toAddHom := ((sendChar q).comp (ρ).asModuleEquiv.toAddMonoidHom).toAddHom
  map_smul' r x := by
    change sendChar q ((ρ).asModuleEquiv (r • x)) = σ r • sendChar q ((ρ).asModuleEquiv x)
    induction r using MonoidAlgebra.induction_on with
    | of g =>
      have h := (ρ).asModuleEquiv_symm_map_rho g ((ρ).asModuleEquiv x)
      rw [LinearEquiv.symm_apply_apply] at h
      rw [← h, LinearEquiv.apply_symm_apply]
      exact send_basis q g _
    | add r s hr hs => simp only [add_smul, map_add, hr, hs]
    | smul n r hr => simp only [smul_assoc, map_zsmul, hr]

/-- 奇素数 ℓ 下 2 是 ℤ_[ℓ] 中的单位：这是从"乘 2"反推满射的关键。 -/
private theorem twoUnit [Fact (ℓ ≠ 2)] : IsUnit (2 : ℤ_[ℓ]) := by
  exact PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
    ((Nat.coprime_primes (Fact.out : ℓ.Prime) Nat.prime_two).2 (Fact.out : ℓ ≠ 2)))

/-- ℓ ≠ 2 时标量扩张后的复合为满射：乘 2 的像中 2 可逆，故单张量生成整个张量模。 -/
private theorem send_onto [Fact (ℓ ≠ 2)] :
    Function.Surjective ((sendLinear (ℓ := ℓ) (b := b) q).liftBaseChange B) := by
  let L := sendLinear (ℓ := ℓ) (b := b) q
  let H := L.liftBaseChange B
  let N := (LinearMap.range H).restrictScalars ℤ_[ℓ]
  have pure (x : M) : oneTensor q x ∈ N := by
    let f := (ρ).asModuleEquiv.symm ((ι).symm x.val)
    have hx : antisym q ((ρ).asModuleEquiv f) = x + x := antisym_include q x
    have twice : H (1 ⊗ₜ[A] f) = (2 : ℤ_[ℓ]) • oneTensor q x :=
      (LinearMap.liftBaseChange_one_tmul B L f).trans <|
        ((congrArg (oneTensor q) hx).trans ((oneTensor q).map_add x x)).trans
          (two_smul ℤ_[ℓ] (oneTensor q x)).symm
    exact (N.smul_mem_iff_of_isUnit (twoUnit (ℓ := ℓ))).mp ⟨_, twice⟩
  intro z
  change z ∈ N
  obtain ⟨t,rfl⟩ := (T).asModuleEquiv.symm.surjective z
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => exact ((T).asModuleEquiv.symm.map_add x y).symm ▸ N.add_mem hx hy
  | tmul a x =>
    have eqn : (T).asModuleEquiv.symm (a ⊗ₜ[ℤ] x) = a • oneTensor q x :=
      (congrArg (T).asModuleEquiv.symm (TensorProduct.tmul_eq_smul_one_tmul a x)).trans
        ((T).asModuleEquiv.symm.map_smul a (1 ⊗ₜ[ℤ] x))
    exact eqn.symm ▸ N.smul_mem a (pure x)

local notation "K" => Localization.Away (2 : ℤ)
local notation "R" => minusGroupRing K GalH conjH
local notation "Rℓ" => minusGroupRing ℤ_[ℓ] GalH conjH
private local instance : Algebra A R := minusScalarAlgebra K conjH
private local instance : Algebra A Rℓ := minusScalarAlgebra ℤ_[ℓ] conjH

/-- 把 ℤ[1/2] 的系数环同态延拓到 ℤ_[ℓ]（因为 ℓ ≠ 2 时 2 可逆）；
用于把 K 上的减商元素沿系数变换送到 ℤ_[ℓ] 上。 -/
private def coefficientMap [Fact (ℓ ≠ 2)] : K →+* ℤ_[ℓ] :=
  IsLocalization.Away.lift (2 : ℤ) (g := Int.castRingHom ℤ_[ℓ]) (by simpa using (twoUnit (ℓ := ℓ)))

/-- 任意系数环同态与减商代数映射交换（群环映射的函子性）。 -/
private theorem change_minus_coefficients {J O P : Type} [CommGroup J] [CommRing O] [CommRing P]
    (φ : O →+* P) (c : J) (x : ℤ[J]) :
    letI : Algebra ℤ[J] (minusGroupRing O J c) := minusScalarAlgebra O c
    letI : Algebra ℤ[J] (minusGroupRing P J c) := minusScalarAlgebra P c
    minusGroupRingMap φ c (algebraMap ℤ[J] (minusGroupRing O J c) x) =
      algebraMap ℤ[J] (minusGroupRing P J c) x := by
  let : Algebra ℤ[J] (minusGroupRing O J c) := minusScalarAlgebra O c
  let : Algebra ℤ[J] (minusGroupRing P J c) := minusScalarAlgebra P c
  change Ideal.Quotient.mk _ (MonoidAlgebra.mapRingHom J φ
    ((MonoidAlgebra.mapAlgHom J (Algebra.ofId ℤ O)).toRingHom x)) =
    Ideal.Quotient.mk _ ((MonoidAlgebra.mapAlgHom J (Algebra.ofId ℤ P)).toRingHom x)
  congr 1
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r s hr hs => simp only [map_add, hr, hs]
  | single g n => simp

/-- 上一条一般引理在 coefficientMap : ℤ[1/2] → ℤ_[ℓ] 上的特例。 -/
private theorem change_coeff [Fact (ℓ ≠ 2)] (x : A) :
    minusGroupRingMap (coefficientMap (ℓ := ℓ)) conjH (algebraMap A R x) =
      algebraMap A Rℓ x :=
  change_minus_coefficients coefficientMap conjH x

/-- 满算术对偶上的 DK 奇关系推出标记阶段实际循环作用上所需的 Fitting 关系。 -/
theorem dk13_fullRayDualCyclicFitting [Fact (ℓ ≠ 2)] [HasUnitSubStar E]
    (D : LayerRibetDatum (p := ℓ) (E := E) (b := b)) (h : DK13LayerStatement D) :
    New.Selmer.evalGen ℤ_[ℓ] D.generator D.polynomial ∈
      New.Selmer.fitt B (FullDualTensorModule (b := b) D.q ℤ_[ℓ]) := by
  let V₀ := (dkRayDualRepresentation (ℓ := ℓ) (b := b) D.q).asModule
  let : Finite (DKRayClass (ℓ := ℓ) (b := b) D.q) :=
    finite_brumerStark_rayClassGroup (finite_layerPlacesAbove b D.q)
  let : Finite V₀ := Finite.of_equiv _ (dkRayDualRepresentation D.q).asModuleEquiv.toEquiv.symm
  let : Module.Finite A V₀ := Module.Finite.of_finite
  let w := groupRingInvolution ℤ GalH (dkClassWord D)
  let e := minusGroupRingLayerEquivCyc (ℓ := ℓ) (E := E) ℤ_[ℓ] b
  let u := e.toRingHom.comp (minusGroupRingMap coefficientMap conjH)
  have compat (a : A) : u (algebraMap A R a) = σ a :=
    (congrArg e (change_coeff a)).trans (LayerRibetDatum.minusEquiv_specialization a)
  change algebraMap A R w ∈ New.Selmer.fitt R (R ⊗[A] V₀) at h
  rw [New.Selmer.fitt_baseChange] at h
  have mem := Ideal.mem_map_of_mem u h
  rw [Ideal.map_map, show u.comp (algebraMap A R) = algebraMap A B from RingHom.ext compat,
    ← New.Selmer.fitt_baseChange, compat] at mem
  have eqword : σ w = New.Selmer.evalGen ℤ_[ℓ] D.generator D.polynomial :=
    (LayerRibetDatum.minusEquiv_specialization w).symm.trans (dkClassWord_full_depletion D).2
  rw [← eqword]
  exact New.Selmer.fitt_le_of_surjective _ (send_onto (ℓ := ℓ) (b := b) D.q) mem

end ERH.LiteratureInputs
