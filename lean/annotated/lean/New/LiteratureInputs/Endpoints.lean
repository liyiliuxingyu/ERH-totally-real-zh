import New.LiteratureInputs.AveragedColmez
import New.LiteratureInputs.BrumerStark
import New.Reduction.EndpointInputs
import New.Reduction.OneSidedBound

/-! # 已检查的归约边界（不是文献定理）

**作用**：这些蕴含通过已证的 averaged-Colmez 适配器消耗显式的 averaged-Colmez 文献
公式。两个算术前提是显式推导出的单位/射线类特化（LayerUnitSpecialization、
OddRayClassSpecializations），不是字面发表的 Brumer–Stark 定理；在它们成为全文献
条件结果之前，其余源字典必须先证明。下面调用的是已存的类域与呈现适配器。本文件
不引入全局公理。

**约定**：entireRayHeckeL 是去极点后的（主特征处为 (s−1)L(s)），不是阿基米德 gamma
完备。一致符号（uniform sign）范围被显式保留。

**在证明链中的位置**：上游是 AveragedColmez、BrumerStark（两个显式特化谓词与
integralBrumerStarkInput_of_layer_specializations）以及 Reduction.EndpointInputs、
Reduction.OneSidedBound（七个主端点的归约）；本文件把三条文献输入作为显式假设给出
条件版端点。main.lean 走的是 external.lean 三公理的版本；本文件不被其他文件 import，
作为归约边界的可读记录保留。

**对应论文**：附录 A（证书中"The theorems checked"的七个主定理表）与 §2.1–§2.3。

**主要声明**（每条都是条件结论）：
* totallyReal_normTwist / totallyReal_poleRemovedZeta：全实域上的范数扭与去极点 zeta；
* totallyReal_uniformSign：一致符号窄射线类特征的非零；
* cm_normTwist / cm_poleRemovedZeta：CM 域版本（模 4q 归约到全实域）；
* centralConj_normTwist / centralConj_poleRemovedZeta：中心共轭假设下的版本。
-/

noncomputable section

open New NumberField

namespace ERHLiteratureInputs.Endpoint

-- hColmez：文献输入一，平均 Colmez 公式（对每个全实域）；
-- h₂：推导出的二进单位特化（LayerUnitSpecialization）；
-- hodd：推导出的奇素射线类特化（OddRayClassSpecializations）。
variable
    (hColmez : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
      ERHLiteratureInputs.AveragedColmez F)
    (h₂ : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
      ERH.LiteratureInputs.LayerUnitSpecialization F)
    (hodd : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
      ERH.LiteratureInputs.OddRayClassSpecializations F)

include hColmez h₂ hodd

/-- 全实域上范数复合的有限阶狄利克雷扭的非零（去极点 L 函数）。 -/
theorem totallyReal_normTwist
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k (normRayClassChar k χ) ρ ≠ 0 :=
  ERH.main_of_thetaModel_cubicalSections k (ERHLiteratureInputs.averagedColmez_to_hAvg (hColmez k)) (ERH.LiteratureInputs.integralBrumerStarkInput_of_layer_specializations (h₂ k) (hodd k)) q χ hρ

/-- 全实域上去极点的戴德金 zeta 函数的非零。 -/
theorem totallyReal_poleRemovedZeta
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k (normRayClassChar k (1 : DirichletCharacter ℂ 1)) ρ ≠ 0 :=
  totallyReal_normTwist hColmez h₂ hodd k 1 1 hρ

/-- 所有全偶或全奇的窄射线类特征；混合阿基米德符号不在本结论范围内。 -/
theorem totallyReal_uniformSign
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {m : Ideal (RingOfIntegers k)} (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) (hχ : ERH.IsUniformSign χ)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k χ ρ ≠ 0 :=
  ERH.uniformSign_of_thetaModel_cubicalSections
    (fun F _ _ _ ↦ ERHLiteratureInputs.averagedColmez_to_hAvg (hColmez F))
    (fun F _ _ _ ↦ ERH.LiteratureInputs.integralBrumerStarkInput_of_layer_specializations (h₂ F) (hodd F)) k hm χ hχ hρ

/-- CM 域上范数复合的狄利克雷扭，使用已发表的、已检查的到全实域（模 4q）的归约。 -/
theorem cm_normTwist
    (K : Type) [Field K] [NumberField K] [IsCMField K]
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL K (normRayClassChar K χ) ρ ≠ 0 := by
  let : NeZero (4 * q) := ⟨mul_ne_zero (by norm_num) (NeZero.ne q)⟩
  exact ERH.main_cm_of_totallyReal K q χ hρ
    (fun F _ _ _ ψ ↦ totallyReal_normTwist hColmez h₂ hodd F (4 * q) ψ hρ)

/-- CM 域上去极点的戴德金 zeta 函数的非零。 -/
theorem cm_poleRemovedZeta
    (K : Type) [Field K] [NumberField K] [IsCMField K]
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL K (normRayClassChar K (1 : DirichletCharacter ℂ 1)) ρ ≠ 0 :=
  cm_normTwist hColmez h₂ hodd K 1 1 hρ

/-- 由已有归约得到的精确、与嵌入无关的中心共轭范围；对任意全复域或任意 CM 赫克
特征不作断言。 -/
theorem centralConj_normTwist
    (K : Type) [Field K] [NumberField K]
    (hconj : ∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x))
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL K (normRayClassChar K χ) ρ ≠ 0 := by
  let : NeZero (4 * q) := ⟨mul_ne_zero (by norm_num) (NeZero.ne q)⟩
  exact ERH.main_of_centralConj_of_totallyReal K hconj q χ hρ
    (fun F _ _ _ ψ ↦ totallyReal_normTwist hColmez h₂ hodd F (4 * q) ψ hρ)

/-- 中心共轭假设下去极点的戴德金 zeta 函数的非零。 -/
theorem centralConj_poleRemovedZeta
    (K : Type) [Field K] [NumberField K]
    (hconj : ∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x))
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL K (normRayClassChar K (1 : DirichletCharacter ℂ 1)) ρ ≠ 0 :=
  centralConj_normTwist hColmez h₂ hodd K hconj 1 1 hρ

end ERHLiteratureInputs.Endpoint
