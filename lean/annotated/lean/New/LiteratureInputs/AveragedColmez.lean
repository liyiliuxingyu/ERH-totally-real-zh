import New.Derivatives.Vacuum.YuanZhangHodgeBridge

/-!
# 平均 Colmez 公式：一条显式的文献假设接口

出处：X. Yuan 与 S.-W. Zhang，Annals of Mathematics 187 (2018)，Theorem 1.1，
第 534–535 页，DOI 10.4007/annals.2018.187.2.4；以及 2023 年勘误
（DOI 10.4007/annals.2023.198.2.8）。

本文件把该定理**特化到 `New.Parameters` 所构造的 CM 域**，并不声称形式化其证明或
声称定理的完全一般情形。被量化的族由实际的整阿贝尔概形组成：它们带极大序的 CM 作用、
指定的 CM 李型，以及几何 Faltings 高度；它不是「CM 型上的任意函数」。度量采用
Yuan–Zhang 约定 `(2*pi)^(-g) * ∫ |α ∧ conj α|`，见 `Lib.CM.Colmez.FaltingsHeight`。

下面唯一的假设就是显示的均值公式。ERH 接收端所需的 Galois 不变性在导入的形式化中
另有证明，并未被悄悄塞进这条文献假设。源→Lean 字典见 `docs/averaged-colmez.md`。

## 在证明链中的位置

- 上游：`New.Derivatives.Vacuum.YuanZhangHodgeBridge`（Faltings 高度与 Hodge 桥）、
  `New.Parameters`（CM 域、`quadChar` 与底 CM 型）、`New.entireRayHeckeL`。
- 下游：`External.averagedColmez` 以本文件定义的 `AveragedColmez` 为类型声明公理；
  `New.LiteratureInputs.ExternalAdapters` 再经 `averagedColmez_to_hAvg` 供给 ERH。
- 论文对应：§3.1 的 Theorem 3.1（`thm:lit-colmez`），在 §4 的
  `lem:individual-height` 中第一次、也是唯一一次使用；Appendix A §A.2 的第一条假设。
-/

noncomputable section
open scoped Classical
open NumberField

namespace ERHLiteratureInputs

/-- Yuan–Zhang Theorem 1.1 在每个构造宿主上的几何 CM 族版本。
这是一个**假设接口**（`Prop`），不是已证定理：由 `external.lean` 的公理
`External.averagedColmez` 提供实例。 -/
def AveragedColmez (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : Prop :=
  -- 对每个参数 P 与每个底 CM 模型族 M（由实际整阿贝尔概形组成）：
  ∀ (P : New.Parameters k) (M : ERH.BottomCMModelFamily P),
  -- 所有底 CM 型上 Faltings 高度的平均（底 CM 型个数为 2^[k:ℚ]，故除以该数）：
    (∑ Φ : P.BottomCMType, M.height Φ) / (2 ^ Module.finrank ℚ k : ℝ) =
  -- 等于 -½·Re(L'/L)(0, quadChar) - ¼·log(|disc F| / |disc k|)，即论文 §3.1 的公式。
      -(1 / 2 : ℝ) *
        ((deriv (New.entireRayHeckeL k P.quadChar) 0) /
          New.entireRayHeckeL k P.quadChar 0).re -
      (1 / 4 : ℝ) * Real.log
        (((NumberField.discr P.F).natAbs : ℝ) / ((NumberField.discr k).natAbs : ℝ))

/-- 文献公式恰好供给 ERH 已有的高度输入：典范族（`bottomCMModelFamily`）的
Galois 不变性由已证的几何引理提供，平均公式则由假设 `AveragedColmez` 提供。 -/
theorem averagedColmez_to_hAvg
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (h : AveragedColmez k) (P : New.Parameters k) :
    ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height := by
  -- 两个分量：Galois 不变性由已证的几何引理给出，平均公式由假设 h 给出。
  refine ⟨ERH.bottomCMModelFamily_gal_invariant P, ?_⟩
  -- 把 `avg_eq` 中的 logDeriv 写法与 `AveragedColmez` 的商写法对齐。
  simpa only [P.card_bottomCMType, Nat.cast_pow, Nat.cast_ofNat, logDeriv, Pi.div_apply] using
    h P (ERH.bottomCMModelFamily P)

end ERHLiteratureInputs
