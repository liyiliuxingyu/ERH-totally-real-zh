import external
import New.LiteratureInputs.DasguptaKakdeCyclic
import New.LiteratureInputs.BrumerStarkStage

/-!
# Dasgupta–Kakde Theorem 1.3 与 ERH 的实际阶段

本文件把论文 §3.2 的 Theorem 3.3（`thm:lit-dk`，DK, Ann. of Math. 197 (2023),
Theorem 1.3, equation (6)）从 `external.lean` 的公理形式转成 §4 命题
`prop:odd-length` 的奇素数输入。唯一的文献谓词是**字面层陈述的普遍形式**：
系数取 `ℤ[1/2][G]` 上的减号（minus）群环，模取除子射线类群的完整反线性
（contragredient）`ℚ/ℤ` 对偶。域、分歧、光滑化与 θ 字典都在导入的源模块中证明；
本文件不假设任何有限深度的 Fitting 陈述。

## 在证明链中的位置

- 上游：`external`（公理 `External.dasguptaKakde`）、
  `New.LiteratureInputs.DasguptaKakdeCyclic`（`dk13_fullRayDualCyclicFitting`：
  全对偶 Fitting 陈述 → 有限深度循环多项式陈述）、
  `New.LiteratureInputs.BrumerStarkStage`（`oddRayClassSpecializations_of_fullRayGroupRing`）。
- 本文件：`DasguptaKakdeTheorem13`（文献谓词）→ `OddRayClassSpecializations` →
  `ERH.DasguptaKakdeOddInput`；末尾再封装一层直接消费公理、**无假设参数**的版本。
- 下游：`main.lean` 的 `arithmeticInputs` 经 `oddInput_of_external` 使用本文件；
  `New.LiteratureInputs.Endpoints` 使用带特化前提的版本。
- 论文对应：§3.2 Theorem 3.3、§4 命题 `prop:odd-length` 的第 2 步（奇素数情形）、
  Appendix A §A.3。
-/

noncomputable section
namespace ERH.LiteratureInputs
open New New.OddPart New.OddPart.SelmerLayer NumberField

/-- Dasgupta–Kakde, Annals 197 (2023), Theorem 1.3, equation (6)，限定在本项目实际
使用的可容许分圆层上：完整源假设由实际 CM 域、`HasUnitSubStar` 与 `LayerRibetDatum`
编码；`dkLayerAdmissible`（在 `DasguptaKakdeLiteral` 中）证明它们的几何与光滑化
解释。该谓词是 `external.lean` 中公理 `dasguptaKakde` 的结论类型。 -/
def DasguptaKakdeTheorem13 : Prop :=
  ∀ (ℓ : ℕ) [ThePrime ℓ] [Fact (ℓ ≠ 2)]
    (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
    [HasUnitSubStar E] (b : ℕ)
    (D : LayerRibetDatum (p := ℓ) (E := E) (b := b)), DK13LayerStatement D

/-- 字面 DK 定理蕴含原始阶段上的完整余极限（cofinal）射线类输入：
`OddRayClassSpecializations k`。对每层把全对偶 Fitting 陈述经
`dk13_fullRayDualCyclicFitting` 化为有限深度循环多项式陈述，再交给
`oddRayClassSpecializations_of_fullRayGroupRing`。本文件不假设有限深度的 Fitting 陈述。 -/
theorem oddRayClassSpecializations_of_dasguptaKakde
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (h : DasguptaKakdeTheorem13) : OddRayClassSpecializations k := by
  apply oddRayClassSpecializations_of_fullRayGroupRing
  intro P s ℓ _ hℓ b D
  -- DK 只覆盖奇素数：把 hℓ : ℓ ≠ 2 打包成 Fact 实例，以满足定理的实例参数。
  have : Fact (ℓ ≠ 2) := ⟨hℓ⟩
  -- 把字面全对偶 Fitting 陈述（DK 等式 (6)）用于该层数据 D。
  have hsource := dk13_fullRayDualCyclicFitting D (h ℓ (P.E s) b D)
  -- 字面陈述中的 θ^# 与端点使用的多项式求值一致（字典见 `BrumerStarkTheta`）。
  rw [D.eval_polynomial] at hsource
  exact hsource

/-- 算术奇端点此时只剩已发表的文献输入：`OddRayClassSpecializations` 转成
`ERH.DasguptaKakdeOddInput`，即 §4 命题 `prop:odd-length` 使用的
`StrongBrumerStarkStatement` 族。 -/
theorem oddInput_of_dasguptaKakde
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (h : DasguptaKakdeTheorem13) : ERH.DasguptaKakdeOddInput k :=
  -- 仅更换输入谓词的包装名：射线类特化 → 端点使用的 `DasguptaKakdeOddInput`。
  oddInput_of_rayClassSpecializations
    (oddRayClassSpecializations_of_dasguptaKakde h)

end ERH.LiteratureInputs

namespace ERHLiteratureInputs

/-- 无假设参数版本：唯一的非标准假设是 `external.lean` 声明的字面 DK 定理公理。 -/
theorem oddRayClassSpecializations_of_external
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] :
    ERH.LiteratureInputs.OddRayClassSpecializations k := by
  apply ERH.LiteratureInputs.oddRayClassSpecializations_of_dasguptaKakde
  -- 每个奇素数 ℓ、CM 层 E 与深度 b 的层数据 D，字面假设都由外部公理提供。
  intro ℓ _ _ E _ _ _ _ _ b D
  exact External.dasguptaKakde D

/-- 外部公理版本的奇素数输入 `ERH.DasguptaKakdeOddInput k`：由公理
`External.dasguptaKakde` 与 `oddInput_of_rayClassSpecializations` 直接得到。 -/
theorem oddInput_of_external
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] :
    ERH.DasguptaKakdeOddInput k :=
  ERH.LiteratureInputs.oddInput_of_rayClassSpecializations
    oddRayClassSpecializations_of_external

end ERHLiteratureInputs
