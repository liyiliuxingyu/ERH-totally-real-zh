import New.LiteratureInputs.BrumerStarkTheta
import New.LiteratureInputs.FullDualAction
import New.Congruences.FirstOrder.LayerFieldCM
import New.Congruences.FirstOrder.DyadicSmoothness

/-!
# Dasgupta–Kakde, Theorem 1.3，在原始光滑化层上的字面陈述

文献来源是除子射线类群的**完整反线性 `ℚ/ℤ`-对偶**（`DKRayDual`，保留全部特征，
含 2 进部分）。减号部分通过把系数扩张到 `ℤ[1/2][G]/(1+c)` 得到；解析耗损
（analytic depletion）包含全部实位点与系数素数 ℓ 的全部上方素理想；光滑化把 `D.q`
上方的全部素理想放入射线模。文件末尾的文献输入声明是一个 `Prop`。

## 在证明链中的位置

- 上游：`New.LiteratureInputs.BrumerStarkTheta`（光滑化 Stickelberger 字
  `dkClassWord` 及其对合）、`New.LiteratureInputs.FullDualAction`（完整对偶上的
  Galois 预作用与 Fitting 传递）、`New.Congruences.FirstOrder.LayerFieldCM`
  （层域的 CM 结构）、`New.Congruences.FirstOrder.DyadicSmoothness`
  （光滑单位的无扭性）。
- 本文件：`DKRayClass`、`DKRayDual`、实际 Galois 表示 `dkRayDualRepresentation`、
  idèle 商等价 `dkRayDualIdelicEquiv`、可容许性 `dkLayerAdmissible`，以及
  `external.lean` 公理 `dasguptaKakde` 的结论类型 `DK13LayerStatement`。
- 下游：`external.lean` 直接以 `DK13LayerStatement D` 为公理结论；
  `New.LiteratureInputs.DasguptaKakde` 再把它转成端点输入。
- 论文对应：§3.2 Theorem 3.3（`thm:lit-dk`）的 Lean 字面转录，以及 Appendix A §A.2
  所述「与印刷版逐行对照」的字典。
-/


noncomputable section
open NumberField New New.OddPart New.OddPart.SelmerLayer New.BrumerStark
open New.OddPart.RitterWeiss.Tate
open scoped MonoidAlgebra TensorProduct

namespace ERH.LiteratureInputs

-- 固定奇素数 ℓ、深度 b、CM 域 E 与嵌入 E → Ω；以下都在 F = E⁺ 与层 H = E(μ_{ℓ^b}) 上工作。
variable {ℓ b : ℕ} [ThePrime ℓ] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E Ω]
attribute [local instance] layerBaseAlgebra ribetLayerCommGroup

-- 记号约定：F 是极大全实子域，H 是分圆层 E(μ_{ℓ^b})，G = Gal(H/F)。
local notation "F" => maximalRealSubfield E
local notation "H" => layerField ℓ E b
local notation "G" => RibetLayerGroup ℓ E b

/-- DK §1 中的 Clᵀ(H)：射线模只含 `D.q` 上方的有限素理想（光滑化），
故是「离开 T」的除子群模主除子。有限分裂集为空。 -/
abbrev DKRayClass (q : FinPlace F) :=
  divisorsOff H (layerPlacesAbove ℓ E b q) ⧸ principalDivisors H (layerPlacesAbove ℓ E b q)

/-- 完整的反线性（contragredient）Pontryagin 对偶，含其 2 进部分：
值域为 `QZ = ℚ/ℤ`。 -/
abbrev DKRayDual (q : FinPlace F) := DKRayClass (ℓ := ℓ) (b := b) q →+ QZ

/-- 光滑化集合（`layerPlacesAbove` 中的素理想集）在 G 的作用下稳定。这是
`rayAut` 良定义的前提：用 `exists_layerAction` 把 `g` 写成层作用 `a` 与符号 `ε`
的组合，再用导入的 `layerPlacesAbove_stable_twist`。 -/
private theorem smoothingStable (q : FinPlace F) (g : G) :
    ∀ w, w ∈ layerPlacesAbove ℓ E b q ↔ w.comap g.toRingEquiv.toRingHom ∈ layerPlacesAbove ℓ E b q := by
  obtain ⟨a, ε, rfl⟩ := exists_layerAction b g
  exact layerPlacesAbove_stable_twist b a ε q

/-- 由 G 在射线类群 Clᵀ(H) 上的实际 Galois 作用诱导的自同构（含复共轭分量）。 -/
private abbrev rayAut (q : FinPlace F) (g : G) :=
  brumerStarkRayClassAut g.toRingEquiv (smoothingStable q g)

/-- `rayAut` 保持单位元：把预作用下降为群作用的第一步。 -/
private theorem rayAut_one (q : FinPlace F) (x : DKRayClass (ℓ := ℓ) (b := b) q) :
    rayAut q (1 : G) x = x := by
  obtain ⟨d, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  change rayAut q (1 : G) (QuotientAddGroup.mk d) = QuotientAddGroup.mk d
  rw [rayAut, brumerStarkRayClassAut_mk]
  apply congrArg QuotientAddGroup.mk
  apply Subtype.ext
  apply Finsupp.ext
  intro w
  have he : (1 : G).toRingEquiv = (1 : H ≃+* H) := RingEquiv.ext fun _ ↦ rfl
  change divAct (1 : G).toRingEquiv d.val w = d.val w
  rw [he]
  simpa only [primeAct_one] using divAct_apply (1 : H ≃+* H) d.val w

/-- `rayAut` 是乘性作用：`rayAut q (g*h) = rayAut q g ∘ rayAut q h`。
证明把除法作用 `divAct` 拆成素理想置换 `primeAct` 的乘法与 Finsupp 的对角作用。 -/
private theorem rayAut_mul (q : FinPlace F) (g h : G) (x : DKRayClass (ℓ := ℓ) (b := b) q) :
    rayAut q (g * h) x = rayAut q g (rayAut q h x) := by
  obtain ⟨d, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  change rayAut q (g * h) (QuotientAddGroup.mk d) = rayAut q g (rayAut q h (QuotientAddGroup.mk d))
  simp only [rayAut, brumerStarkRayClassAut_mk]
  apply congrArg QuotientAddGroup.mk
  apply Subtype.ext
  apply Finsupp.ext
  intro w
  obtain ⟨v,rfl⟩ := (primeAct (g.toRingEquiv * h.toRingEquiv)).surjective w
  change divAct (g.toRingEquiv * h.toRingEquiv) d.val _ = divAct g.toRingEquiv (divAct h.toRingEquiv d.val) _
  rw [divAct_apply, primeAct_mul, divAct_apply, divAct_apply]

/-- DK §1.1 的整 Galois 作用（尚未施加减号关系）：`g` 以
`rayAut q g⁻¹` 的预作用作用在对偶上，即反线性（contragredient）约定。 -/
def dkRayDualRepresentation (q : FinPlace F) : Representation ℤ G (DKRayDual (ℓ := ℓ) (b := b) q) where
  toFun g := (AddMonoidHom.mk' (fun f : DKRayDual (ℓ := ℓ) (b := b) q ↦
    f.comp (rayAut q g⁻¹).toAddMonoidHom) (fun _ _ ↦ rfl)).toIntLinearMap
  map_one' := by
    ext f x
    change f (rayAut q (1 : G)⁻¹ x) = f x
    rw [inv_one, rayAut_one]
  map_mul' g h := by
    ext f x
    change f (rayAut q (g * h)⁻¹ x) = f (rayAut q h⁻¹ (rayAut q g⁻¹ x))
    rw [mul_inv_rev, rayAut_mul]

/-- 与 idèle → 除子商的典范等同复合：`DKRayDual` 与
`IdeleRayClassGroup H ∅ (layerPlacesAbove ...)` 的 Pontryagin 对偶之间的加法同构。 -/
def dkRayDualIdelicEquiv (q : FinPlace F) : DKRayDual (ℓ := ℓ) (b := b) q ≃+
    (Additive (IdeleRayClassGroup H ∅ (layerPlacesAbove ℓ E b q)) →+ QZ) where
  toFun f := f.comp (ideleRayClassGroupEmptyEquivBrumerStark (finite_layerPlacesAbove b q)).toAddMonoidHom
  invFun f := f.comp (ideleRayClassGroupEmptyEquivBrumerStark (finite_layerPlacesAbove b q)).symm.toAddMonoidHom
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp
  map_add' _ _ := rfl

/-- 对每个实际有限层自同构（含复共轭分量）的作用都是反线性的，需要指定逆元的
提升：`inverse` 说明 `layerAction b a ε = g⁻¹`。结论是：对偶表示与 idèle 侧的
twist 自同构预作用一致。 -/
theorem dkRayDualIdelicEquiv_apply_inverse (q : FinPlace F) (g : G) (a : Gal(Ω/E)) (ε : Bool)
    (inverse : layerAction (ℓ := ℓ) b a ε = g⁻¹) (f : DKRayDual (ℓ := ℓ) (b := b) q)
    (x : Additive (IdeleRayClassGroup H ∅ (layerPlacesAbove ℓ E b q))) :
    dkRayDualIdelicEquiv q (dkRayDualRepresentation q g f) x =
      dkRayDualIdelicEquiv q f ((twistRayClassAut b a ε (empty_stable_twist b a ε)
        (layerPlacesAbove_stable_twist b a ε q)).toAdditive x) := by
  -- 把两侧都归约到同一个 idèle 商等价 e，再用导入的 twist 兼容性定理。
  let e := ideleRayClassGroupEmptyEquivBrumerStark (finite_layerPlacesAbove (ℓ := ℓ) (E := E) b q)
  change f (rayAut q g⁻¹ (e x)) = f (e _)
  rw [← inverse]
  exact congrArg f (ideleRayClassGroupEmptyEquivBrumerStark_twistRayClassAut
    a ε _ (layerPlacesAbove_stable_twist b a ε q) x).symm

/-- 把论文的作用限制到反不变特征上的分圆提升，得到的正是已构造的 idèle
Pontryagin 对偶上的作用 `fullRayDualCyclicRepresentation`。 -/
theorem dkRayDualIdelicEquiv_cyclic (q : FinPlace F) (a : Gal(Ω/E))
    (x : layerRayPontryaginMinus (ℓ := ℓ) (b := b) q) :
    dkRayDualIdelicEquiv q (dkRayDualRepresentation q (layerAction b a false)
      ((dkRayDualIdelicEquiv q).symm x.val)) =
      (fullRayDualCyclicRepresentation (b := b) q
        ((cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (ℓ^b)).rangeRestrict a) x).val := by
  -- e 是层商与循环特征像之间的等价；下面说明反不变对偶上的两种作用一致。
  let e := ERHLiteratureInputs.layerQuotientEquivRange ℓ E b
  -- 先验证逆元兼容性：这是预作用（contragredient）约定的核心。
  have inverse : layerAction (ℓ := ℓ) b a⁻¹ false = (layerAction b a false)⁻¹ := by
    apply mul_eq_one_iff_eq_inv.mp
    rw [← layerAction_mul b a⁻¹ a false false, inv_mul_cancel]
    exact layerAction_one_false
  have label : (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (ℓ^b)).rangeRestrict a =
      e (QuotientGroup.mk a) := rfl
  apply AddMonoidHom.ext
  intro y
  rw [dkRayDualIdelicEquiv_apply_inverse q _ a⁻¹ false inverse, AddEquiv.apply_symm_apply]
  change _ = (fullRayDualLayerRepresentation (b := b) q
    (e.symm ((cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (ℓ^b)).rangeRestrict a)) x).val y
  rw [label, e.symm_apply_apply]
  rfl

open New.OddPart.SelmerLayer.LayerRibetDatum in
/-- DK §1 在指定集合上的域与同余条件：`F` 全实、`H` 是 CM 域、`H/F`
阿贝尔、`H` 上的复共轭在每个嵌入下等于复共轭（星号）、`D.q` 不在 ℓ 上方的素理想中、
ℓ 之外无分歧（惯性群固定层域），并且 `D.q` 上方的光滑单位无扭（由大剩余特征标保证）。
这些就是 DK 定理 1.3 的显式假设。有限部分 `S` 含全部分歧位点，而有限素数 `q`
落在 `S` 之外。 -/
theorem dkLayerAdmissible [HasUnitSubStar E]
    (D : LayerRibetDatum (p := ℓ) (E := E) (b := b)) :
    IsTotallyReal F ∧ IsCMField H ∧ IsAbelianGalois F H ∧
    (∀ (φ : H →+* ℂ) (x : H), φ (layerConjugation ℓ E b x) = star (φ x)) ∧
    D.q ∉ layerPrimesOver ℓ E ∧
    (∀ v ∉ layerPrimesOver ℓ E, ∀ A : ClosurePlace, IsPlaceOver A v →
      ∀ τ ∈ inertiaGroup Gal(Ω/F) A, ∀ x : H, τ (x : Ω) = (x : Ω)) ∧
    (∀ u : BrumerStark.smoothUnits H (layerPlacesAbove ℓ E b D.q), ∀ n : ℕ, 0 < n → u ^ n = 1 → u = 1) := by
  -- 依次验证 DK §1 的六项假设（见上）；最后两项用大剩余特征标与惯性群论证。
  refine ⟨inferInstance, isCMField_layerField b, isAbelianGalois_layer_over_real b,
    layerField_embedding_conj b, fun h ↦ D.away ((mem_layerPrimesOver_iff _).mp h), ?_, ?_⟩
  · intro v hv A hA τ hτ
    exact inertiaGroup_fixes_layerField_of_not_dvd_prime b
      (fun h ↦ hv ((mem_layerPrimesOver_iff _).mpr h)) hA hτ
  -- 光滑单位无扭：由 `D.q` 的大剩余特征标与相对域条件给出。
  · exact smoothUnits_torsionFree_above_prime D.relative
      (fun h ↦ Units.ne_zero D.frob.2 (D.sign_frob.trans h)) D.large

/-- DK Theorem 1.3, equation (6)，特化到一个可容许奇层：先逆掉 2 得 `K = ℤ[1/2]`，
再在完整整对偶上杀掉 `1+c`（`minusGroupRing`）；`dkClassWord D` 的群环对合落在
`R ⊗[ℤ[G]] V` 的第零 Fitting 理想中。系数环先逆 2 再取减号部分，次序与论文一致。 -/
def DK13LayerStatement [Fact (ℓ ≠ 2)] [HasUnitSubStar E]
    (D : LayerRibetDatum (p := ℓ) (E := E) (b := b)) : Prop := by
  -- 系数环 K = ℤ[1/2]（逆掉 2）。
  let K := Localization.Away (2 : ℤ)
  -- 减号群环 R = K[G]/(1+c)，其中 c 是层域的复共轭（`layerConjugation`）。
  let R := minusGroupRing K G (layerConjugation ℓ E b)
  -- 把 R 视作 ℤ[G]-代数，供后面的张量积使用。
  letI : Algebra ℤ[G] R := minusScalarAlgebra K _
  -- V 是完整反线性对偶所带的 Galois 表示模。
  let V := (dkRayDualRepresentation (ℓ := ℓ) (b := b) D.q).asModule
  -- 射线类群有限，故 V 作为 ℤ[G]-模有限生成。
  letI : Finite (DKRayClass (ℓ := ℓ) (b := b) D.q) :=
    finite_brumerStark_rayClassGroup (finite_layerPlacesAbove b D.q)
  letI : Finite V := Finite.of_equiv _ (dkRayDualRepresentation D.q).asModuleEquiv.toEquiv.symm
  letI : Module.Finite ℤ[G] V := Module.Finite.of_finite
  -- 结论：`dkClassWord D` 的群环对合落入 `R ⊗[ℤ[G]] V` 的第零 Fitting 理想。
  exact algebraMap ℤ[G] R (groupRingInvolution ℤ G (dkClassWord D)) ∈ New.Selmer.fitt R (R ⊗[ℤ[G]] V)

end ERH.LiteratureInputs
