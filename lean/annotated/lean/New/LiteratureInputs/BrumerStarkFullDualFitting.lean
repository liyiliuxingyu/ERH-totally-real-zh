import New.LiteratureInputs.BrumerStarkPrimaryDual

/-!
# 完整射线对偶上的实际反线性作用与 Fitting 传递

本文件给出三件事：Galois 作用与复共轭作用在层的**实际**射线类群上交换；
完整反不变 Pontryagin 对偶上的逆预作用（`layerRayPontryaginConj`）；
把 Fitting 成员关系从完整源对偶传递到有限深度有界模的满射（`fitt_fullRayDual_le_bounded`）。
本文件不含公理，所有映射都显式构造。

## 在证明链中的位置

- 上游：`New.LiteratureInputs.BrumerStarkPrimaryDual`
  （`layerQZToBounded`、`layerQZToBounded_surjective`、`layerQZToBounded_conj`）。
- 本文件：`layerRayClass_gal_star_commute`、`layerRayPontryaginConj`、
  `layerQZToBounded_conj_actual`、`fitt_fullRayDual_le_bounded`。
- 下游：`New.LiteratureInputs.FullDualAction` 与 `New.LiteratureInputs.BrumerStarkCofinal`
  使用 Fitting 传递；`DasguptaKakdeLiteral` 的完整对偶表示建立在其上。
- 论文对应：Appendix A §A.3 的「Fitting 理想传输与循环商」；§4 命题 `prop:odd-length`
  第 2 步的有限深度过渡。
-/


namespace ERH.LiteratureInputs

open New New.OddPart New.BrumerStark NumberField Polynomial

/-- 除法作用在交换的群作用下可交换：若 `g*c = c*g`，则 `divOffAct g` 与
`divOffAct c` 交换。证明逐素理想验证 Finsupp 作用。 -/
private theorem divOffAct_commute {H G : Type*} [Field H] [NumberField H]
    [Group G] [MulSemiringAction G H]
    (T : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 H))) [StablePrimes G T]
    (g c : G) (hgc : g * c = c * g) (d : divisorsOff H T) :
  -- 逐点验证：Finsupp 上的除法作用在交换的共轭 `g`、`c` 下交换。
    divOffAct T g (divOffAct T c d) = divOffAct T c (divOffAct T g d) := by
  apply Subtype.ext
  apply Finsupp.ext
  intro w
  -- 取 `w` 的逆像 `v`，使 `w = g·(c·v)`，再展开除法作用的定义。
  let v := primeAct c⁻¹ (primeAct g⁻¹ w)
  have hw : w = primeAct g (primeAct c v) := by
    dsimp [v]
    rw [primeAct_apply_inv, primeAct_apply_inv]
  have hc : primeAct g (primeAct c v) = primeAct c (primeAct g v) := by
    exact (primeAct_mul g c v).symm.trans
      ((congrArg (fun z ↦ primeAct z v) hgc).trans (primeAct_mul c g v))
  change divAct g (divAct c d.val) w = divAct c (divAct g d.val) w
  calc
    divAct g (divAct c d.val) w = d.val v := by
      rw [hw, divAct_apply, divAct_apply]
    _ = divAct c (divAct g d.val) w := by
      rw [hw, hc, divAct_apply, divAct_apply]

section Layer
-- 以下固定层域 H = layerField ℓ E b、射线模与 ℓ 进系数；R、cR、M 分别指代
-- 射线类群、其复共轭作用与减号有界对偶模。

variable {ℓ b B : ℕ} [ThePrime ℓ] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E Ω] (𝔮 : FinPlace (maximalRealSubfield E))

local notation "R" => Additive (IdeleRayClassGroup (layerField ℓ E b) ∅
-- R：层域 H 去掉 𝔮 上方素理想后的除子射线类群（加法形式）。
  (layerPlacesAbove ℓ E b 𝔮))
local notation "cR" => AddEquiv.toAddMonoidHom (MulEquiv.toAdditive
-- cR：复共轭（star）在射线类群上的作用（加法形式）。
  (starRayClassAut b (empty_stable_twist b 1 true)
    (layerPlacesAbove_stable_twist b 1 true 𝔮)))
-- M：ℓ 进系数、深度 B 的减号（minus）有界对偶模。
local notation "M" => rayClassDualMinus ℓ E ℤ_[ℓ] b B ∅ (layerPlacesAbove ℓ E b 𝔮)
  (empty_stable_twist b 1 true) (layerPlacesAbove_stable_twist b 1 true 𝔮)

/-- 实际 Galois 作用与复共轭（star）作用在原始射线类群上交换：
`galRayClassAut` 作用与 `starRayClassAut` 可交换。 -/
theorem layerRayClass_gal_star_commute (g : Gal(Ω / E)) (a : R) :
    (galRayClassAut b g (empty_stable_twist b g false)
      (layerPlacesAbove_stable_twist b g false 𝔮)).toAdditive (cR a) =
    cR ((galRayClassAut b g (empty_stable_twist b g false)
      (layerPlacesAbove_stable_twist b g false 𝔮)).toAdditive a) := by
  -- 取除子代表元 `d`；只需在除子层面验证交换性。
  obtain ⟨d, rfl⟩ := SelmerLayer.divisorToRay_surjective a
  change (twistRayClassAut b g false _ _).toAdditive
    ((twistRayClassAut b 1 true _ _).toAdditive (SelmerLayer.divisorToRay d)) =
    (twistRayClassAut b 1 true _ _).toAdditive
      ((twistRayClassAut b g false _ _).toAdditive (SelmerLayer.divisorToRay d))
  rw [← divisorToRay_twist, ← divisorToRay_twist,
    ← divisorToRay_twist, ← divisorToRay_twist]
  -- 用已证的 `layerTwistAut_mul_conj`（Galois 作用与复共轭交换）
  -- 与上面的 `divOffAct_commute`。
  exact congrArg SelmerLayer.divisorToRay
    (divOffAct_commute _ _ _ (layerTwistAut_mul_conj b 𝔮 g) d)

/-- 完整反不变 Pontryagin 对偶上的实际逆预作用（contragredient 约定）：
以 `galRayClassAut b g⁻¹` 预作用，并验证结果仍落在反不变子群中。 -/
noncomputable def layerRayPontryaginConj (g : Gal(Ω / E)) :
    layerRayPontryaginMinus (ℓ := ℓ) (b := b) 𝔮 →+
      layerRayPontryaginMinus (ℓ := ℓ) (b := b) 𝔮 where
  -- 以 `g⁻¹` 的预作用定义实际作用（contragredient 约定）。
  toFun f := ⟨f.val.comp ((galRayClassAut b g⁻¹ (empty_stable_twist b g⁻¹ false)
      (layerPlacesAbove_stable_twist b g⁻¹ false 𝔮)).toAdditive.toAddMonoidHom), by
    apply AddMonoidHom.ext
    intro a
    change f.val ((galRayClassAut b g⁻¹ _ _).toAdditive (cR a)) =
      -f.val ((galRayClassAut b g⁻¹ _ _).toAdditive a)
    -- 需要作用与星号（复共轭）交换，这正是上面的 `layerRayClass_gal_star_commute`。
    rw [layerRayClass_gal_star_commute]
    exact DFunLike.congr_fun f.property _⟩
  map_zero' := Subtype.ext (AddMonoidHom.zero_comp _)
  map_add' f h := Subtype.ext (AddMonoidHom.add_comp _ _ _)

/-- 源作用与端点作用在构造出的满射下真正吻合：`layerQZToBounded` 把
`layerRayPontryaginConj g` 送到 `rayClassDualMinusGal hq g`。 -/
theorem layerQZToBounded_conj_actual {t : ℕ} [NeZero (ℓ ^ B * t)]
    (ht : (ℓ ^ B).Coprime t) (hexp : ∀ a : R, (ℓ ^ B * t) • a = 0)
    (hq : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal) (g : Gal(Ω / E))
    (f : layerRayPontryaginMinus (ℓ := ℓ) (b := b) 𝔮) :
    layerQZToBounded 𝔮 ht hexp (layerRayPontryaginConj 𝔮 g f) =
      rayClassDualMinusGal hq g (layerQZToBounded 𝔮 ht hexp f) :=
  layerQZToBounded_conj 𝔮 ht hexp hq g f _ rfl

/-- Fitting 成员关系经构造出的满射从完整源对偶传到有界目标模。这里**没有**使用
「子模 → Fitting 理想」的推理（源注释明确强调此点）：`fitt_tensor_le_of_span` 要求的是
满射与作用兼容性，二者本文件都已构造。 -/
theorem fitt_fullRayDual_le_bounded {t : ℕ} [NeZero (ℓ ^ B * t)]
    (ht : (ℓ ^ B).Coprime t) (hexp : ∀ a : R, (ℓ ^ B * t) • a = 0)
    (hq : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal) (g : Gal(Ω / E))
    [Module.Finite ℤ_[ℓ][X]
      (Module.AEval' (tensorEnd ℤ_[ℓ] (layerRayPontryaginConj (ℓ := ℓ) (b := b) 𝔮 g)))]
    [Module.Finite ℤ_[ℓ][X] (Module.AEval'
      (rayClassDualMinusGal (O := ℤ_[ℓ]) (b := b) (B := B) hq g))] :
    New.Selmer.fitt ℤ_[ℓ][X]
        (Module.AEval' (tensorEnd ℤ_[ℓ] (layerRayPontryaginConj (ℓ := ℓ) (b := b) 𝔮 g))) ≤
      New.Selmer.fitt ℤ_[ℓ][X] (Module.AEval'
        (rayClassDualMinusGal (O := ℤ_[ℓ]) (b := b) (B := B) hq g)) := by
  -- 用构造出的满射 `layerQZToBounded` 及其作用兼容性直接传递 Fitting 理想。
  apply fitt_tensor_le_of_span _ _ (layerQZToBounded 𝔮 ht hexp)
    (layerQZToBounded_conj_actual 𝔮 ht hexp hq g)
  -- 满射性使张量模的生成集张满整个目标，故 span 为全集。
  rw [Set.range_eq_univ.mpr (layerQZToBounded_surjective 𝔮 ht hexp)]
  exact Submodule.span_univ

end Layer

end ERH.LiteratureInputs
