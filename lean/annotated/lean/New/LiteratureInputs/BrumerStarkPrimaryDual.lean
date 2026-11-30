import New.LiteratureInputs.BrumerStarkDual

/-!
# 完整 Pontryagin 对偶满射到实际有界主对偶

源侧保留全部特征（完整模数含其主因子）；本文件构造从完整 `Q/Z` 系数对偶到深度 `B` 的
有界 `ℤ_ℓ` 系数（减号、Galois 等变）对偶的**满射**，并证明它与逆预作用兼容。
投影与全部兼容性陈述都在此构造，**没有**假设任何等变映射或 Fitting 成员关系。

## 在证明链中的位置

- 上游：`New.LiteratureInputs.BrumerStarkDual`
  （`antiInvariantDual`、`finiteDualEquivQZ`、`finiteDualEquivQZ_precomp`）。
- 本文件：`antiInvariantPostcomp`、`qzDualToPrimary`（含满射性与预作用兼容性）、
  `layerRayPontryaginMinus`、`layerQZToBounded`（含满射性与作用兼容性）、
  `exists_layerRayClass_primaryExponent`。
- 下游：`New.LiteratureInputs.BrumerStarkFullDualFitting`
  （`layerQZToBounded_conj_actual`、`fitt_fullRayDual_le_bounded`）。
- 论文对应：Appendix A §A.3 的「完整对偶 → ℓ 进主部」构造；§4 命题
  `prop:odd-length` 第 2 步所需的有限深度投影。
-/


namespace ERH.LiteratureInputs

open New New.OddPart NumberField

variable {A C D : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup D]

/-- 后复合保持反不变特征：若 `f : C →+ D` 线性，则 `x ↦ f ∘ x` 把
`antiInvariantDual C c` 送到 `antiInvariantDual D c`。 -/
def antiInvariantPostcomp (c : A →+ A) (f : C →+ D) :
    antiInvariantDual C c →+ antiInvariantDual D c where
  -- 后复合 `f`：仍保持反不变性（f 线性，故把 -x 送到 -f x）。
  toFun x := ⟨f.comp x.val, by
    ext a
    change f (x.val (c a)) = -f (x.val a)
    have hx := DFunLike.congr_fun x.property a
    change x.val (c a) = -x.val a at hx
    rw [hx, map_neg]⟩
  map_zero' := by ext a; exact map_zero f
  map_add' x y := by ext a; exact map_add f (x.val a) (y.val a)

/-- 实际的完整对偶 → 主部系数投影：先经 `finiteDualEquivQZ` 把 Q/Z 系数换成
`ZMod (k*t)`，再用 `SelmerLayer.projectPrimary` 投到 `ZMod k`。 -/
noncomputable def qzDualToPrimary {k t : ℕ} [NeZero (k * t)] (ht : k.Coprime t)
    (c : A →+ A) (hexp : ∀ a : A, (k * t) • a = 0) :
    antiInvariantDual QZ c →+ antiInvariantDual (ZMod k) c :=
  -- 先经加法等价把 Q/Z 系数换成 `ZMod (k*t)`，再投影到主部 `ZMod k`。
  (antiInvariantPostcomp c (SelmerLayer.projectPrimary ht)).comp
    (finiteDualEquivQZ (k * t) c hexp).symm.toAddMonoidHom

/-- 投到有界主部特征不丢失目标特征：`qzDualToPrimary` 是满射。 -/
theorem qzDualToPrimary_surjective {k t : ℕ} [NeZero (k * t)] (ht : k.Coprime t)
    (c : A →+ A) (hexp : ∀ a : A, (k * t) • a = 0) :
    Function.Surjective (qzDualToPrimary ht c hexp) := by
  intro x
  -- 把目标特征 `x` 沿主部包含嵌入到完整模数 `k*t` 上。
  let xfull := antiInvariantPostcomp c (SelmerLayer.includePrimary ht) x
  -- 原像取对应的完整系数特征；下面验证投影回到 x。
  refine ⟨finiteDualEquivQZ (k * t) c hexp xfull, ?_⟩
  change antiInvariantPostcomp c (SelmerLayer.projectPrimary ht)
    ((finiteDualEquivQZ (k * t) c hexp).symm
      (finiteDualEquivQZ (k * t) c hexp xfull)) = x
  rw [AddEquiv.symm_apply_apply]
  ext a
  -- `projectPrimary ∘ includePrimary = id`。
  exact SelmerLayer.project_include ht (x.val a)

/-- 与预作用精确兼容，因此也与逆 Galois 作用兼容。 -/
theorem qzDualToPrimary_precomp {k t : ℕ} [NeZero (k * t)] (ht : k.Coprime t)
    (c : A →+ A) (hexp : ∀ a : A, (k * t) • a = 0) (g : A →+ A)
    (f f' : antiInvariantDual QZ c) (h : f'.val = f.val.comp g) :
    (qzDualToPrimary ht c hexp f').val =
      (qzDualToPrimary ht c hexp f).val.comp g := by
  -- 先在有限系数层验证与预作用的兼容性，再下到主部。
  have hf : ((finiteDualEquivQZ (k * t) c hexp).symm f').val =
      ((finiteDualEquivQZ (k * t) c hexp).symm f).val.comp g := by
    ext a
    apply QZ.ofZMod_injective
    change (finiteDualEquivQZ (k * t) c hexp
        ((finiteDualEquivQZ (k * t) c hexp).symm f')).val a =
      (finiteDualEquivQZ (k * t) c hexp
        ((finiteDualEquivQZ (k * t) c hexp).symm f)).val (g a)
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact DFunLike.congr_fun h a
  -- 外层投影 `projectPrimary` 线性，故保持该兼容性。
  ext a
  change SelmerLayer.projectPrimary ht
      (((finiteDualEquivQZ (k * t) c hexp).symm f').val a) =
    SelmerLayer.projectPrimary ht
      (((finiteDualEquivQZ (k * t) c hexp).symm f).val (g a))
  exact congrArg (SelmerLayer.projectPrimary ht) (DFunLike.congr_fun hf a)


-- 以下固定实际层数据：H = layerField ℓ E b，𝔮 为光滑化素理想，B 为深度。
section Layer

variable {ℓ b B : ℕ} [ThePrime ℓ] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E Ω] (𝔮 : FinPlace (maximalRealSubfield E))

-- R：层域 H 去掉 𝔮 上方素理想后的除子射线类群（加法形式）。
local notation "R" => Additive (IdeleRayClassGroup (layerField ℓ E b) ∅
  (layerPlacesAbove ℓ E b 𝔮))
-- cR：复共轭（star）在射线类群上的作用（加法形式）。
local notation "cR" => AddEquiv.toAddMonoidHom (MulEquiv.toAdditive
  (starRayClassAut b (empty_stable_twist b 1 true)
-- M：ℓ 进系数、深度 B 的减号（minus）有界对偶模。
    (layerPlacesAbove_stable_twist b 1 true 𝔮)))
local notation "M" => rayClassDualMinus ℓ E ℤ_[ℓ] b B ∅ (layerPlacesAbove ℓ E b 𝔮)
  (empty_stable_twist b 1 true) (layerPlacesAbove_stable_twist b 1 true 𝔮)

/-- 实际层射线类群的反不变 Pontryagin 对偶（Q/Z 系数、减号作用）。 -/
noncomputable abbrev layerRayPontryaginMinus := antiInvariantDual QZ cR

/-- 构造从完整源对偶到精确有界目标的映射：先投影到主部 `ZMod (ℓ^B)`，
再经 `SelmerLayer.boundedCoeff` 转到 `ℤ_ℓ` 系数。 -/
noncomputable def layerQZToBounded {t : ℕ} [NeZero (ℓ ^ B * t)]
    (ht : (ℓ ^ B).Coprime t) (hexp : ∀ a : R, (ℓ ^ B * t) • a = 0) :
    layerRayPontryaginMinus (ℓ := ℓ) (b := b) 𝔮 →+ M where
  -- 先投影到主部，再用 `boundedCoeff`（`ZMod (ℓ^B) ≃ ℤ_ℓ/ℓ^B`）转到 ℤ_ℓ 系数。
  toFun f := ⟨(SelmerLayer.boundedCoeff ℓ B).symm.toAddMonoidHom.comp
      (qzDualToPrimary ht cR hexp f).val, fun a ↦ by
    have h := DFunLike.congr_fun (qzDualToPrimary ht cR hexp f).property a
    change (qzDualToPrimary ht cR hexp f).val (cR a) =
      -(qzDualToPrimary ht cR hexp f).val a at h
    change (SelmerLayer.boundedCoeff ℓ B).symm
      ((qzDualToPrimary ht cR hexp f).val (cR a)) = _
    rw [h, map_neg]
    rfl⟩
  map_zero' := by
    apply Subtype.ext
    change (SelmerLayer.boundedCoeff ℓ B).symm.toAddMonoidHom.comp
      (qzDualToPrimary ht cR hexp 0).val = 0
    rw [map_zero]
    exact AddMonoidHom.comp_zero _
  map_add' f g := by
    apply Subtype.ext
    change (SelmerLayer.boundedCoeff ℓ B).symm.toAddMonoidHom.comp
      (qzDualToPrimary ht cR hexp (f + g)).val =
      (SelmerLayer.boundedCoeff ℓ B).symm.toAddMonoidHom.comp
        (qzDualToPrimary ht cR hexp f).val +
      (SelmerLayer.boundedCoeff ℓ B).symm.toAddMonoidHom.comp
        (qzDualToPrimary ht cR hexp g).val
    rw [map_add]
    exact AddMonoidHom.comp_add _ _ _

/-- 构造出的映射在端点实际模上满射。 -/
theorem layerQZToBounded_surjective {t : ℕ} [NeZero (ℓ ^ B * t)]
    (ht : (ℓ ^ B).Coprime t) (hexp : ∀ a : R, (ℓ ^ B * t) • a = 0) :
    Function.Surjective (layerQZToBounded 𝔮 ht hexp) := by
  intro x
  -- 先把目标模元素 `x` 经 `boundedCoeff` 转到有限的 `ZMod (ℓ^B)` 系数。
  let xp : antiInvariantDual (ZMod (ℓ ^ B)) cR :=
    ⟨(SelmerLayer.boundedCoeff ℓ B).toAddMonoidHom.comp x.val, by
      apply AddMonoidHom.ext
      intro a
      change (SelmerLayer.boundedCoeff ℓ B) (x.val (cR a)) =
        -(SelmerLayer.boundedCoeff ℓ B) (x.val a)
      have hx : x.val (cR a) = -x.val a := x.property a
      rw [hx, map_neg]⟩
  -- 由主部投影的满射性找到原像 `f`。
  obtain ⟨f, hf⟩ := qzDualToPrimary_surjective ht cR hexp xp
  -- 再验证回到 `x`：`boundedCoeff.symm ∘ boundedCoeff = id`。
  refine ⟨f, ?_⟩
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro a
  change (SelmerLayer.boundedCoeff ℓ B).symm
    ((qzDualToPrimary ht cR hexp f).val a) = x.val a
  rw [hf]
  exact (SelmerLayer.boundedCoeff ℓ B).symm_apply_apply _

/-- 原始逆 Galois 作用被保持；满射与作用兼容性全部显式构造，没有假设任何映射。 -/
theorem layerQZToBounded_conj {t : ℕ} [NeZero (ℓ ^ B * t)]
    (ht : (ℓ ^ B).Coprime t) (hexp : ∀ a : R, (ℓ ^ B * t) • a = 0)
    (hq : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal) (g : Gal(Ω / E))
    (f f' : layerRayPontryaginMinus (ℓ := ℓ) (b := b) 𝔮)
    (hf : f'.val = f.val.comp ((galRayClassAut b g⁻¹ (empty_stable_twist b g⁻¹ false)
      (layerPlacesAbove_stable_twist b g⁻¹ false 𝔮)).toAdditive.toAddMonoidHom)) :
    layerQZToBounded 𝔮 ht hexp f' =
      rayClassDualMinusGal hq g (layerQZToBounded 𝔮 ht hexp f) := by
  -- 逐点验证：由 `qzDualToPrimary_precomp`（主部投影保持预作用）与
  -- `boundedCoeff` 的兼容性。
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro a
  exact congrArg (SelmerLayer.boundedCoeff ℓ B).symm
    (DFunLike.congr_fun (qzDualToPrimary_precomp ht cR hexp _ f f' hf) a)

/-- 对余极限多个深度，在同一个类群上给出指数：存在 `B ≥ B₀` 与互素 `t > 0`，
使 `ℓ^B·t` 湮灭该层射线类群。 -/
theorem exists_layerRayClass_primaryExponent (B₀ : ℕ) :
    ∃ B ≥ B₀, ∃ t : ℕ, 0 < t ∧ (ℓ ^ B).Coprime t ∧
      ∀ a : R, (ℓ ^ B * t) • a = 0 := by
  -- `SelmerLayer.fullModulus` 提供余极限深度与互素主因子。
  obtain ⟨B, hB, t, ht, hcop, hn⟩ :=
    SelmerLayer.fullModulus (finite_layerPlacesAbove (ℓ := ℓ) (E := E) b 𝔮)
      (Fact.out : Nat.Prime ℓ) B₀
  refine ⟨B, hB, t, ht, hcop, ?_⟩
  intro a
  -- 取除子代表元 `d`，用 `hn` 得 `ℓ^B·t·d` 是主除子。
  obtain ⟨d, rfl⟩ := SelmerLayer.divisorToRay_surjective a
  rw [← map_nsmul]
  exact SelmerLayer.divisorToRay_zero (hn d)

end Layer

end ERH.LiteratureInputs

