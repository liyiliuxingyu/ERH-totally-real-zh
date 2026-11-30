import New.LiteratureInputs.FullDualTensor
import New.LiteratureInputs.BrumerStark
import New.Congruences.FirstOrder.RibetLayerGenerator

/-!
# 完整射线类对偶的余极限特化

本文件不含公理。它证明：从完整 Pontryagin 对偶上的 Fitting 成员关系可以推出有限深度的
端点陈述。完整对偶上的陈述是字面群环定理的**接收接口**，而不是另一条文献假设。

## 在证明链中的位置

- 上游：`New.LiteratureInputs.FullDualTensor`（`FullDualTensorModule`、
  `fitt_fullRayDual_le_bounded`、`layerRayPontryaginConj`）、
  `New.LiteratureInputs.BrumerStark`（`RayClassFittingSpecialization`）、
  `New.Congruences.FirstOrder.RibetLayerGenerator`
  （`exists_layerRayClass_primaryExponent`、`fullRayDualFitting_polynomial`）。
- 本文件：三个逐级特化定理——完整对偶 Fitting → 有限深度射线类 Fitting 特化
  （`rayClassFittingSpecialization_of_fullRayDual`）→ 强 Brumer–Stark 陈述 →
  完整群环 θ^# 版本。
- 下游：`New.LiteratureInputs.BrumerStarkStage` 使用群环版本，`DasguptaKakde` 最终使用。
- 论文对应：§4 命题 `prop:odd-length` 的第 2 步，以及 Appendix A §A.3 所述
  「从完整对偶到 ℓ 进有限深度的过渡是已证的」。
-/

noncomputable section
namespace ERH.LiteratureInputs
open New New.OddPart New.OddPart.SelmerLayer New.BrumerStark NumberField Polynomial

variable {ℓ b : ℕ} [ThePrime ℓ] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E Ω]

/-- 完整源对偶在余极限多个深度上等变满射到精确的有界模。特别地，本证明**不使用**
「子模 → Fitting 理想」的推理（该推理一般无效），而是用构造出的满射直接传递
Fitting 成员关系：完整对偶的 Fitting 理想包含于有限深度有界模的 Fitting 理想。 -/
theorem rayClassFittingSpecialization_of_fullRayDual
    (h : ∀ D : LayerRibetDatum (p := ℓ) (E := E) (b := b),
      D.polynomial ∈ New.Selmer.fitt ℤ_[ℓ][X]
        (Module.AEval' (tensorEnd ℤ_[ℓ]
          (layerRayPontryaginConj (ℓ := ℓ) (b := b) D.q D.gal))) ⊔
          Ideal.span {(X ^ D.order - 1 : ℤ_[ℓ][X])}) :
    RayClassFittingSpecialization ℓ E b := by
  -- 逐项展开 `RayClassFittingSpecialization` 的全部自由变量。
  intro _ η hη q q₀ hq₁ hq₂ hlarge hq z hz θ hθ B₀
  -- 取余极限深度 B 与互素因子 t，使 ℓ^B·t 湮灭该层射线类群。
  obtain ⟨B, hB, t, ht, hcop, hexp⟩ :=
    exists_layerRayClass_primaryExponent (ℓ := ℓ) (b := b) q B₀
  have : NeZero (ℓ ^ B * t) :=
    ⟨Nat.ne_of_gt (Nat.mul_pos (pow_pos (Fact.out : ℓ.Prime).pos B) ht)⟩
  -- 目标深度就是 B；下面把参数组装成一个 `LayerRibetDatum`。
  refine ⟨B, hB, ?_⟩
  intro g m hm hgen hord _
  let D : LayerRibetDatum (p := ℓ) (E := E) (b := b) :=
    ⟨η, hη, q, q₀, hq₁, hq₂, hlarge, hq, z, hz, θ, hθ, g, m, hm, hgen, hord⟩
  -- 关键一步：完整对偶的 Fitting 理想经构造出的满射（`fitt_fullRayDual_le_bounded`）
  -- 包含于有限深度有界模的 Fitting 理想，于是 h D 直接给出目标。
  exact (sup_le_sup_right
    (fitt_fullRayDual_le_bounded (ℓ := ℓ) (b := b) (B := B) q hcop hexp hq g) _)
      (h D)

/-- 类域接收端保留原来的域、层与多项式：完整对偶 Fitting 版本直接得到
`StrongBrumerStarkStatement ℓ E b`。 -/
theorem strongBrumerStark_of_fullRayDual
    (h : ∀ D : LayerRibetDatum (p := ℓ) (E := E) (b := b),
      D.polynomial ∈ New.Selmer.fitt ℤ_[ℓ][X]
        (Module.AEval' (tensorEnd ℤ_[ℓ]
          (layerRayPontryaginConj (ℓ := ℓ) (b := b) D.q D.gal))) ⊔
          Ideal.span {(X ^ D.order - 1 : ℤ_[ℓ][X])}) :
    StrongBrumerStarkStatement ℓ E b :=
  strongBrumerStark_of_rayClassFittingSpecialization
    (rayClassFittingSpecialization_of_fullRayDual h)

/-- 实际的完整群环陈述给出所需的奇端点。这里唯一的前提是完整对偶的 Fitting 成员关系；
所有余极限界、有限主投影与循环多项式等同都已证明，不属于假设。 -/
theorem strongBrumerStark_of_fullRayGroupRing
    (h : ∀ D : LayerRibetDatum (p := ℓ) (E := E) (b := b),
      D.thetaSharp ∈ New.Selmer.fitt
        (MonoidAlgebra ℤ_[ℓ]
          (cyclotomicCharMod (Γ := Gal(Ω / E)) Ω (ℓ ^ b)).range)
        (FullDualTensorModule (ℓ := ℓ) (b := b) D.q ℤ_[ℓ])) :
  -- 先用 `strongBrumerStark_of_fullRayDual` 化归到完整对偶的 Fitting 成员关系。
    StrongBrumerStarkStatement ℓ E b := by
  apply strongBrumerStark_of_fullRayDual
  -- 对每层：用 `fullRayDualFitting_polynomial` 把 θ^# 的完整 Fitting 陈述化为多项式形式。
  intro D
  apply fullRayDualFitting_polynomial D.q ℤ_[ℓ] D.gal D.order
    D.positive D.generates D.order_iff
  -- 求值生成元与多项式的对应（`D.eval_polynomial`）。
  change New.Selmer.evalGen ℤ_[ℓ] D.generator D.polynomial ∈ _
  rw [D.eval_polynomial]
  -- 源假设 h 正是完整群环上的 Fitting 成员关系。
  exact h D

end ERH.LiteratureInputs
