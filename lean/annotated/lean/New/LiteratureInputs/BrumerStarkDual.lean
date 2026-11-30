import Lib.General.Groups.ProfiniteCharacters
import New.Congruences.FirstOrder.SelmerLayerFitting

/-!
# 实际 Pontryagin 对偶中的有限系数

与 `ZMod n → Q/Z`（x ↦ x/n mod 1）复合，保持反不变性与预作用。这是一条**已证的字典**，
不是文献假设。对射线类群，指数由 `SelmerLayer.fullModulus` 提供。

## 在证明链中的位置

- 上游：`Lib.General.Groups.ProfiniteCharacters`（`QZ`、`QZ.ofZMod`、
  `QZ.bijective_ofZMod_comp`）、`New.Congruences.FirstOrder.SelmerLayerFitting`
  （`SelmerLayer.fullModulus`、`projectPrimary` 等）。
- 本文件：`antiInvariantDual`（反不变特征子群）、`finiteDualToQZ` 与
  `finiteDualEquivQZ`（有限系数 ↔ Q/Z 系数的加法等价）、
  `finiteDualEquivQZ_precomp`（与预作用兼容），以及实际射线类群上的余极限版本
  `exists_layerRayClass_finiteDualEquivQZ`。
- 下游：`New.LiteratureInputs.BrumerStarkPrimaryDual` 用这些等价把完整对偶投影到有界主对偶。
- 论文对应：Appendix A §A.3 所述「从完整对偶过渡到 ℓ 进有限深度、以及 Fitting 理想传输」
  的系数层准备；对应 §4 命题 `prop:odd-length` 第 2 步的有限性论证。
-/


namespace ERH.LiteratureInputs

open New

variable {A : Type*} [AddCommGroup A]

/-- 系数局部化之前的反不变特征：对 `c : A →+ A`，满足 `f.comp c = -f` 的加法同态
`f : A →+ C` 构成 `A →+ C` 的加法子群（即对合 `c` 的 -1 特征空间）。 -/
def antiInvariantDual (C : Type*) [AddCommGroup C] (c : A →+ A) :
    AddSubgroup (A →+ C) where
  -- 载集：满足 f ∘ c = -f 的加法同态 f（即 c 的反对称特征）。
  carrier := {f | f.comp c = -f}
  zero_mem' := by ext; simp
  add_mem' {f} {g} hf hg := by
    change f.comp c = -f at hf
    change g.comp c = -g at hg
    change (f + g).comp c = -(f + g)
    rw [AddMonoidHom.add_comp, hf, hg, neg_add]
  neg_mem' {f} hf := by
    change f.comp c = -f at hf
    change (-f).comp c = -(-f)
    rw [AddMonoidHom.neg_comp, hf]

/-- 实际的有限系数嵌入：把 `ZMod n → Q/Z`（x ↦ x/n）与特征复合，保持反不变性，
得到 `antiInvariantDual (ZMod n) c → antiInvariantDual QZ c`。 -/
noncomputable def finiteDualToQZ (n : ℕ) (c : A →+ A) :
    antiInvariantDual (ZMod n) c →+ antiInvariantDual QZ c where
  -- f ↦ (x ↦ x/n mod 1) ∘ f：把 `ZMod n` 值特征嵌入 `Q/Z`。
  toFun f := ⟨(QZ.ofZMod n).comp f.val, by
    ext a
    change QZ.ofZMod n (f.val (c a)) = -QZ.ofZMod n (f.val a)
    have hf := DFunLike.congr_fun f.property a
    change f.val (c a) = -f.val a at hf
    rw [hf, map_neg]⟩
  map_zero' := by
    ext a
    change QZ.ofZMod n 0 = 0
    exact map_zero _
  map_add' f g := by
    ext a
    change QZ.ofZMod n (f.val a + g.val a) = _
    exact map_add _ _ _

/-- 只要模数 `n` 湮灭 `A`，每个 Q/Z 值反不变特征都唯一来自 ZMod n 值反不变特征：
两个反不变对偶之间的加法等价。 -/
noncomputable def finiteDualEquivQZ (n : ℕ) [NeZero n] (c : A →+ A)
    (hexp : ∀ a : A, n • a = 0) :
    antiInvariantDual (ZMod n) c ≃+ antiInvariantDual QZ c :=
  -- 模数 n 湮灭 A 时，嵌入是双射：每个 Q/Z 值映照都能唯一地除回 ZMod n。
  AddEquiv.ofBijective (finiteDualToQZ n c) (by
    constructor
    -- 单射：复合 `QZ.ofZMod n` 后可逐点区分（`QZ.ofZMod_injective`）。
    · intro f g h
      apply Subtype.ext
      ext a
      exact QZ.ofZMod_injective (congrArg (fun z ↦ z.val a) h)
    -- 满射：由 `QZ.bijective_ofZMod_comp hexp`，每个 Q/Z 值映照都穿过 ZMod n。
    · intro f
      obtain ⟨g, hg⟩ := (QZ.bijective_ofZMod_comp hexp).surjective f.val
      have hminus : g.comp c = -g := by
        ext a
        apply QZ.ofZMod_injective
        have hga := DFunLike.congr_fun hg a
        have hgc := DFunLike.congr_fun hg (c a)
        have hf := DFunLike.congr_fun f.property a
        change f.val (c a) = -f.val a at hf
        change QZ.ofZMod n (g (c a)) = QZ.ofZMod n (-g a)
        rw [map_neg]
        exact hgc.trans (hf.trans (congrArg Neg.neg hga.symm))
      exact ⟨⟨g, hminus⟩, Subtype.ext hg⟩)

/-- 该等价特别地保持反线性（contragredient）Galois 预作用：若 `f' = f ∘ g`，
则等价像也满足同样的预作用关系。 -/
theorem finiteDualEquivQZ_precomp (n : ℕ) [NeZero n] (c : A →+ A)
    (hexp : ∀ a : A, n • a = 0) (g : A →+ A)
    (f f' : antiInvariantDual (ZMod n) c) (h : f'.val = f.val.comp g) :
    (finiteDualEquivQZ n c hexp f').val =
      (finiteDualEquivQZ n c hexp f).val.comp g := by
  ext a
  change QZ.ofZMod n (f'.val a) = QZ.ofZMod n (f.val (g a))
  exact congrArg (QZ.ofZMod n) (DFunLike.congr_fun h a)

open NumberField New.OddPart New.BrumerStark

/-- 在余极限大的主深度处，层的**实际**射线类对偶具有完整模数的有限系数。
与主因子互素的因子 `t` 被保留；这不是「只比较基数」的论证，也不是把普通类群与其对偶
等同起来。 -/
theorem exists_layerRayClass_finiteDualEquivQZ
    {ℓ b : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω]
    (𝔮 : New.FinPlace (maximalRealSubfield E)) (B₀ : ℕ) :
    ∃ B ≥ B₀, ∃ t : ℕ, 0 < t ∧ (ℓ ^ B).Coprime t ∧
      let R := divisorsOff (layerField ℓ E b) (layerPlacesAbove ℓ E b 𝔮) ⧸
        principalDivisors (layerField ℓ E b) (layerPlacesAbove ℓ E b 𝔮)
      let c : R →+ R := (brumerStarkRayClassAut (twistAutLayerField b 1 true)
        (layerPlacesAbove_stable_twist b 1 true 𝔮)).toAddMonoidHom
      Nonempty (antiInvariantDual (ZMod (ℓ ^ B * t)) c ≃+
        antiInvariantDual QZ c) := by
  -- `SelmerLayer.fullModulus`：给出余极限深度 B、互素主因子 t，使 ℓ^B·t 湮灭射线类群。
  obtain ⟨B, hB, t, ht, hcop, hn⟩ :=
    SelmerLayer.fullModulus (finite_layerPlacesAbove (ℓ := ℓ) (E := E) b 𝔮)
      (Fact.out : Nat.Prime ℓ) B₀
  refine ⟨B, hB, t, ht, hcop, ?_⟩
  let : NeZero (ℓ ^ B * t) :=
    ⟨(Nat.mul_pos (pow_pos (Fact.out : Nat.Prime ℓ).pos B) ht).ne'⟩
  -- 目标是存在加法等价，直接由 `finiteDualEquivQZ` 给出。
  apply Nonempty.intro
  apply finiteDualEquivQZ
  intro a
  -- 在商群上验证湮灭：取除子代表元 d，用 hn 得 ℓ^B·t·d ∈ 主除子。
  induction a using QuotientAddGroup.induction_on with
  | H d =>
    change (ℓ ^ B * t) • ((QuotientAddGroup.mk' (principalDivisors (layerField ℓ E b) (layerPlacesAbove ℓ E b 𝔮))) d) = 0
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).2 (hn d)

end ERH.LiteratureInputs
