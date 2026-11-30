import New.Congruences.FirstOrder.RayClassIndicator
import New.Congruences.FirstOrder.RitterWeissLayerGroup

/-! # DKSW 定理 1.1 中"特征到除子"的一步

**作用**：对 DKSW 定理 1.1（arXiv:2310.16399v1，Theorem 1.1，打印页 4，方程 (3)）
在实际分圆层上的逐特征赋值结论做 Fourier 反演：由全部特征读数反推出每个系数，
并由此得到原带符号标签系数所要求的除子关系。

**在证明链中的位置**：上游是 RayClassIndicator 与 RitterWeissLayerGroup（层的类域
构造）；下游被 DyadicUnitCoefficients 使用（把单位定理的特征读数化为轨道上的
原系数）。本文件不引入任何文献公理。

**边界说明**：共同的特征读数仍须与论文的平滑/耗尽 Artin L 值对应，域、分裂与平滑
假设也仍须另行提供；单靠本文件的引理并不能证明 LayerUnitSpecialization。

**对应论文**：论文 §2.3（定理 thm:lit-dksw-unit），重点是打印页 4 的方程 (3)。

**主要声明**：
* eq_of_character_sums：全部有限特征读数决定每个系数（在 2 处没有信息损失）；
* layer_divisor_coeff_of_character_readings：论文逐特征赋值恒等式的精确系数结论；
  特征参数经已证的 layerLabelEquiv 传输，方程 (3) 中素理想上的逆变成系数除子中
  标签上的逆；原单位与原素数都保留。
-/

noncomputable section
open scoped Classical
open New NumberField New.OddPart New.OddPart.RitterWeiss.Tate

namespace ERH.LiteratureInputs

/-- 全部有限特征读数决定每个系数，在 2 处也没有信息损失。 -/
theorem eq_of_character_sums {Q : Type*} [CommGroup Q] [Fintype Q]
    (f g : Q → ℂ)
    (h : ∀ χ : Q →* ℂˣ, ∑ t, (χ t : ℂ) * f t = ∑ t, (χ t : ℂ) * g t) :
    f = g := by
  let : Finite (Q →* ℂˣ) := finite_monoidHom_units_complex Q
  let : Fintype (Q →* ℂˣ) := Fintype.ofFinite _
  have inversion (a : Q → ℂ) (x : Q) :
      ∑ χ : Q →* ℂˣ, (χ x⁻¹ : ℂ) * ∑ t, (χ t : ℂ) * a t =
        (Nat.card Q : ℂ) * a x := by
    have ht (χ : Q →* ℂˣ) (t : Q) :
        (χ x⁻¹ : ℂ) * ((χ t : ℂ) * a t) = (χ (x⁻¹ * t) : ℂ) * a t := by
      rw [map_mul, Units.val_mul, mul_assoc]
    simp_rw [Finset.mul_sum, ht]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_monoidHom_apply]
    have he (t : Q) : x⁻¹ * t = 1 ↔ t = x := by
      constructor
      · intro hxt
        have hh := congrArg (fun a : Q ↦ x * a) hxt
        simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_one] using hh
      · rintro rfl
        exact inv_mul_cancel _
    simp_rw [he]
    simp
  funext x
  have hsum := congrArg (fun a : (Q →* ℂˣ) → ℂ ↦
    ∑ χ, (χ x⁻¹ : ℂ) * a χ) (funext h)
  rw [inversion, inversion] at hsum
  have hcard : (Nat.card Q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Q)).ne'
  exact mul_left_cancel₀ hcard hsum

-- 以下结论在实际分圆层 H = E(μ_{ℓ^b}) 上陈述。
section Layer
variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω] (b : ℕ)
local instance : Algebra (maximalRealSubfield E) (layerField ℓ E b) := layerBaseAlgebra b
local notation "H" => layerField ℓ E b
local notation "Q" => layerLabelSubgroup (ℓ := ℓ) (E := E) b

/-- 论文逐特征赋值恒等式的精确系数结论：特征参数经已证的 layerLabelEquiv 传输；
方程 (3) 中素理想上的逆变成系数除子中标签上的逆；原单位与原素数均保留。 -/
theorem layer_divisor_coeff_of_character_readings
    (P : FinPlace H) (u : Hˣ)
    (θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ)
    (h : ∀ χ : Q →* ℂˣ,
      ∑ t : Q, (χ t : ℂ) *
        (-(((layerLabelEquiv (ℓ := ℓ) (E := E) b).symm t⁻¹ • P).valuation H (u : H)).log : ℤ) =
      ∑ t : Q, (χ t : ℂ) * (θ t.val : ℂ))
    (t : Q) :
    -(((layerLabelEquiv (ℓ := ℓ) (E := E) b).symm t • P).valuation H (u : H)).log =
      θ t.val⁻¹ := by
  have heq := eq_of_character_sums
    (fun t : Q ↦ ((-(((layerLabelEquiv (ℓ := ℓ) (E := E) b).symm t⁻¹ • P).valuation H
      (u : H)).log : ℤ) : ℂ))
    (fun t : Q ↦ (θ t.val : ℂ)) h
  have ht := congrFun heq t⁻¹
  simpa using (Int.cast_inj.mp ht)
end Layer
end ERH.LiteratureInputs
