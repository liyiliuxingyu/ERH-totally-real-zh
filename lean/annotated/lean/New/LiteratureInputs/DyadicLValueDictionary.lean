import New.Congruences.FirstOrder.DyadicEvenVanishing
import New.Congruences.FirstOrder.RibetLayerEuler

/-! # 实际二进 Stickelberger 系数的全特征读数

**作用**：给出二进层上 Stickelberger 系数的全特征字典。非平凡特征的公式已在上游
证明；本文件补上平凡特征（用实际的二进耗尽 Euler 因子），并把每个有限复特征经
已有的有理角特征传输。不添加任何 L 值匹配假设。字面 DKSW 单位存在定理所需的域/
素理想条件与这一解析字典彼此独立。

**在证明链中的位置**：上游是 DyadicEvenVanishing（平凡特征处 theta 和为零）与
RibetLayerEuler（层 Euler 读数）；下游被 DyadicUnitCoefficients 使用。
本文件不声明公理。

**对应论文**：论文 §2.3（DKSW Theorem 1.1 的 L 值部分）与附录 A.2。

**主要声明**：
* layer_trivial_artin_prime：平凡层特征的每个有限素理想 Euler 值均为 1；
* dyadic_theta_all_qz_readings：对全部 Q/Z 值特征（含平凡特征）的平滑/耗尽读数恒等式；
* dyadic_theta_all_complex_readings：同一恒等式的复特征版本（经有理角特征传输）。
-/

noncomputable section
open scoped Classical
open New New.BrumerStark NumberField New.OddPart New.OddPart.SelmerLayer

namespace ERH.LiteratureInputs
private local instance : ThePrime 2 := @ThePrime.mk 2 ⟨Nat.prime_two⟩
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
    (b : ℕ)
local notation "F" => maximalRealSubfield E
local notation "U" => layerPlusSubgroup 2 E b
local notation "Q" => RibetLayerQuotient 2 E b
local instance : Finite Q := (layerPlusSubgroup 2 E b).toSubgroup.quotient_finite_of_isOpen (layerPlusSubgroup 2 E b).isOpen'
local instance : Fintype Q := Fintype.ofFinite _

/-- 平凡层特征在每个有限素理想处的 Euler 值都是 1。 -/
theorem layer_trivial_artin_prime (v : FinPlace F) :
    QZChar.artinHeckeChar (pullbackQZChar U (1 : Q →* Multiplicative QZ)) v.asIdeal = 1 := by
  have hunr : inertiaGroup Gal(Ω/F) (placeOver v) ≤
      QZChar.ker (pullbackQZChar U (1 : Q →* Multiplicative QZ)) := by
    intro σ _
    rw [QZChar.mem_ker_iff, ← ofAdd_eq_one, ← QZChar.toHom_apply,
      pullbackQZChar_apply, MonoidHom.one_apply]
  obtain ⟨σ, hσ⟩ := v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)
  rw [QZChar.artinHeckeChar_prime_of_unramified _ hunr hσ, pullbackQZChar_apply,
    MonoidHom.one_apply]
  simp

variable {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol 2 E η)
    (S : Finset (FinPlace (maximalRealSubfield E))) (hS : ∀ v : FinPlace (maximalRealSubfield E), v ∈ S ↔ η v.asIdeal = 0)
    {q : FinPlace (maximalRealSubfield E)} {q₀ : (ZMod (2 ^ b))ˣ × ℤˣ}
    (hq₁ : (q₀.1 : ZMod (2 ^ b)) = (q.q : ZMod (2 ^ b)))
    (hq₂ : (q₀.2 : ℤ) = η q.asIdeal)
    {z : (ZMod (2 ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ t, IsDirichletValue (classCoeff 2 η b t) 0 (z t))
    {θ : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ t, (θ t : ℂ) = z t - (q.q : ℂ) * z (t * q₀⁻¹))

-- 下面各定理都使用这里用 include 显式纳入的假设。
include hη hS hq₁ hq₂ hz hθ

/-- 对全部特征（包括平凡特征）成立的原 depleted/smoothed 读数恒等式。 -/
theorem dyadic_theta_all_qz_readings (ψ : Q →* Multiplicative QZ) :
    (∑ g : Q, (qzToComplex (ψ g) : ℂ) * (θ (layerPlusEmb 2 E b g) : ℂ)) =
      layerEulerReading 2 E b q S ψ := by
  by_cases hψ : ψ = 1
  · subst ψ
    have hzero : layerEulerReading 2 E b q S (1 : Q →* Multiplicative QZ) = 0 := by
      have hp : (∏ v ∈ S,
          (1 - QZChar.artinHeckeChar (pullbackQZChar U (1 : Q →* Multiplicative QZ))
            v.asIdeal)) = 0 := by
        obtain ⟨v, hv⟩ := FinPlace.exists_natCast_mem F 2
        apply Finset.prod_eq_zero ((hS v).2 (hη.apply_of_dvd v hv))
        rw [layer_trivial_artin_prime]
        exact sub_self _
      simp only [layerEulerReading, hp, mul_zero, zero_mul]
    rw [hzero]
    simpa using DyadicEvenVanishing.sum_theta_eq_zero hη b S hS hq₁ hq₂ hz hθ
  · exact New.BrumerStark.sum_qzToComplex_mul_theta_eq
      hη b S hS hq₁ hq₂ hz hθ ψ hψ

/-- 复特征版本的精确恒等式：用已证的"每个有限复特征可提升为有理角特征"这一事实。 -/
theorem dyadic_theta_all_complex_readings (χ : Q →* ℂˣ) :
    (∑ g : Q, (χ g : ℂ) * (θ (layerPlusEmb 2 E b g) : ℂ)) =
      layerEulerReading 2 E b q S (rationalAngleCharacter χ) := by
  simpa only [rationalAngleCharacter_spec] using
    dyadic_theta_all_qz_readings b hη S hS hq₁ hq₂ hz hθ (rationalAngleCharacter χ)
end ERH.LiteratureInputs
