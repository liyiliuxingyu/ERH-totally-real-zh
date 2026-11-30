import New.LiteratureInputs.BrumerStarkCofinal

/-!
# ERH 端点实际使用的奇素数阶段

本文件证明通用的阶段适配器：域实例（CM 域 `E = P.E s`、分圆层、群环）全部取自原始
`Parameters` 塔，不引入任何文献公理。

## 在证明链中的位置

- 上游：`New.LiteratureInputs.BrumerStarkCofinal`
  （`rayClassFittingSpecialization_of_fullRayDual`、`fullRayDualFitting_polynomial`）。
- 本文件：`oddRayClassSpecializations_of_fullRayGroupRing` 把「原始阶段上的完整群环
  Fitting 陈述」升级为 `OddRayClassSpecializations`（即 §4 命题 `prop:odd-length` 的
  奇素数输入）；`stage_hasUnitSubStar` 供给字面 DK 陈述所需的无分歧 CM 假设。
- 下游：`New.LiteratureInputs.DasguptaKakde` 经本文件把 DK 公理转成端点输入。
- 论文对应：§4 命题 `prop:odd-length` 的第 2 步（奇素数情形）、Appendix A §A.3。
-/

noncomputable section
namespace ERH.LiteratureInputs
open New New.OddPart New.OddPart.SelmerLayer NumberField Polynomial

/-- 通用阶段适配器：若对每个 Parameters 阶段 `P.E s`、奇素数 `ℓ` 与深度 `b`，
每层 `LayerRibetDatum` 的 `θ^#` 都落在完整对偶（`FullDualTensorModule`）的
Fitting 理想中，则得到 `OddRayClassSpecializations k`。证明把完整对偶的成员关系经
已证的余极限界与循环多项式恒等，化为有限深度多项式 Fitting 陈述。 -/
theorem oddRayClassSpecializations_of_fullRayGroupRing
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (h : ∀ (P : Parameters k) (s ℓ : ℕ) [ThePrime ℓ], ℓ ≠ 2 → ∀ b : ℕ,
      ∀ D : LayerRibetDatum (p := ℓ) (E := P.E s) (b := b),
      D.thetaSharp ∈ New.Selmer.fitt
        (MonoidAlgebra ℤ_[ℓ]
          (cyclotomicCharMod (Γ := Gal(Ω / P.E s)) Ω (ℓ ^ b)).range)
        (FullDualTensorModule (ℓ := ℓ) (b := b) D.q ℤ_[ℓ])) :
    OddRayClassSpecializations k := by
  -- 展开 OddRayClassSpecializations：对每个参数、阶段、奇素数 ℓ 与深度 b。
  intro P s ℓ _ hℓ b
  -- 先用已证的余极限（cofinal）特化，把目标化为完整对偶上的 Fitting 陈述。
  apply rayClassFittingSpecialization_of_fullRayDual
  -- 对每层数据 D，用 `fullRayDualFitting_polynomial` 从完整对偶的 Fitting 成员关系
  -- 过渡到有限深度的循环多项式表述；这些恒等与界都已证，不需要额外假设。
  intro D
  apply fullRayDualFitting_polynomial D.q ℤ_[ℓ] D.gal D.order
    D.positive D.generates D.order_iff
  -- 源假设中的 θ^# 换成本项目使用的多项式求值形式（`D.eval_polynomial`）。
  change New.Selmer.evalGen ℤ_[ℓ] D.generator D.polynomial ∈ _
  rw [D.eval_polynomial]
  -- 剩下的正是假设 h 在原始 Parameters 塔上提供的完整群环 Fitting 陈述。
  exact h P s ℓ hℓ b D

/-- 原始阶段满足字面层特化所需的无分歧 CM 假设 `HasUnitSubStar`：由既有
`Parameters` 塔的实例自动提供，不需要额外假设。 -/
theorem stage_hasUnitSubStar
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (s : ℕ) : HasUnitSubStar (P.E s) :=
  -- 该性质是 Parameters 塔构造的一部分，故可直接由类型类合成器给出。
  inferInstance

end ERH.LiteratureInputs
