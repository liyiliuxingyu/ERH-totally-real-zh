import New.LiteratureInputs.DyadicUnitCoefficients
import New.Congruences.FirstOrder.DyadicWordNonvanishing

/-! # 原带符号位点过滤就是分裂伽罗瓦轨道

**作用**：证明端点 Brumer–Stark 语句中"闭包位点 A 的带符号扭转型上的位点过滤"与
实际分裂素数轨道上的单个点完全一致，从而把单位 u 的轨道赋值与原 theta 系数匹配成
每个有限位点的除子等式。

**在证明链中的位置**：上游是 DyadicUnitCoefficients（单位在完全分裂轨道上的原系数
除子）与 DyadicWordNonvanishing（层商单射性、layerKer 的相关引理）；下游被
DyadicUnitAdapter 使用，是二进端点（main.lean 的 dyadicInput）所需的除子字典。
本文件不声明公理。

**对应论文**：论文 §2.3（定理 thm:lit-dksw-unit，DKSW arXiv:2310.16399v1,
Theorem 1.1；其中方程 (3) 以单位与素理想表达除子关系）与附录 A.2。

**主要声明**：
* isPlaceOver_twistPlace_layerAction：带符号作用把闭包位点与下方的层位点一起搬运；
* isPlaceOver_twistPlace_iff：带符号位点条件等价于等于轨道上的对应点；
* signed_place_filter_iff：分裂轨道的自由性把原标签过滤化为单点；
* sum_signed_place_filter_eq：分裂轨道上原有限带符号标签和等于单个系数；
* layer_smul_below：实基上的伽罗瓦作用保持下方位点；
* exists_layerQuotient_smul：同一实基素理想上方的全部有限素理想都出现在层商轨道中；
* original_divisor_of_orbit_coefficients：原端点带符号标签除子与轨道除子在每个
  有限位点一致。
-/
noncomputable section
open scoped Classical Pointwise
open New New.BrumerStark NumberField New.OddPart New.OddPart.SelmerLayer
open New.OddPart.RitterWeiss.Tate New.OddPart.DyadicWordNonvanishing

namespace ERH.LiteratureInputs
private local instance : ThePrime 2 := @ThePrime.mk 2 ⟨Nat.prime_two⟩
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E Ω] (b : ℕ)
local notation "F" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "Q" => RibetLayerQuotient 2 E b
local instance : Algebra F H := layerBaseAlgebra b
local instance : IsGalois F H := isGalois_layer_over_real (ℓ := 2) (E := E) b

/-- 带符号的层作用把闭包位点 A 下方的实际素理想送到 twistPlace g ε A 的下方。 -/
theorem isPlaceOver_twistPlace_layerAction {A : ClosurePlace} {P : FinPlace H}
    (hAP : IsPlaceOver A P) (g : Gal(Ω / E)) (ε : Bool) :
    IsPlaceOver (twistPlace g ε A) (layerAction (ℓ := 2) b g ε • P) := by
  intro x
  obtain ⟨y, rfl⟩ := (MulSemiringAction.toRingEquiv (H ≃ₐ[F] H) (𝓞 H)
    (layerAction (ℓ := 2) b g ε)).surjective x
  rw [GroundTheory.Global.SemiLocal.smul_asIdeal]
  change (twistPlace g ε A).valuation
      (algebraMap H Ω ((layerAction (ℓ := 2) b g ε • y : 𝓞 H) : H)) < 1 ↔
    layerAction (ℓ := 2) b g ε • y ∈ layerAction (ℓ := 2) b g ε • P.asIdeal
  rw [Ideal.smul_mem_pointwise_smul_iff]
  cases ε
  · change (g • A).valuation (g (algebraMap H Ω (y : H))) < 1 ↔ y ∈ P.asIdeal
    exact (smul_apply_smul_lt_one_iff (A := A) g).trans (hAP y)
  · change (conjPlace (g • A)).valuation (cmConj (g (algebraMap H Ω (y : H)))) < 1 ↔
      y ∈ P.asIdeal
    rw [conjPlace, comap_apply_lt_one_iff]
    change (g • A).valuation (cmConj (cmConj (g (algebraMap H Ω (y : H))))) < 1 ↔ _
    rw [cmConj_cmConj]
    exact (smul_apply_smul_lt_one_iff (A := A) g).trans (hAP y)

/-- 带符号位点条件恰好等于与轨道上的对应点相等。 -/
theorem isPlaceOver_twistPlace_iff {A : ClosurePlace} {P u : FinPlace H}
    (hAP : IsPlaceOver A P) (g : Gal(Ω / E)) (ε : Bool) :
    IsPlaceOver (twistPlace g ε A) u ↔ layerAction (ℓ := 2) b g ε • P = u := by
  constructor
  · exact fun h ↦ (isPlaceOver_twistPlace_layerAction b hAP g ε).unique h
  · intro h
    rw [← h]
    exact isPlaceOver_twistPlace_layerAction b hAP g ε

/-- 实际分裂素数轨道的自由性把原标签过滤化为单点。 -/
theorem signed_place_filter_iff {A : ClosurePlace} {P : FinPlace H}
    (hAP : IsPlaceOver A P)
    (hsplit : ∀ g : Q, layerQuotientRestriction 2 E b g • P = P → g = 1)
    (q : Q) (t : (ZMod (2 ^ b))ˣ × ℤˣ) :
    (∃ (g : Gal(Ω / E)) (ε : Bool), layerClass 2 E b g ε = t⁻¹ ∧
      IsPlaceOver (twistPlace g ε A) (layerQuotientRestriction 2 E b q • P)) ↔
    t = (layerPlusEmb 2 E b q)⁻¹ := by
  have hi : Function.Injective (fun a : Q ↦ layerQuotientRestriction 2 E b a • P) := by
    intro a c h
    change layerQuotientRestriction 2 E b a • P = layerQuotientRestriction 2 E b c • P at h
    have hfix : layerQuotientRestriction 2 E b (a⁻¹ * c) • P = P := by
      rw [map_mul, map_inv, mul_smul, ← h, inv_smul_smul]
    exact inv_mul_eq_one.mp (hsplit _ hfix)
  constructor
  · rintro ⟨g, ε, hg, hp⟩
    obtain ⟨a, ha⟩ := (layerQuotientRestriction_bijective (E := E) b).surjective
      (layerAction (ℓ := 2) b g ε)
    have haq : a = q := hi (by
      change layerQuotientRestriction 2 E b a • P = layerQuotientRestriction 2 E b q • P
      rw [ha]
      exact (isPlaceOver_twistPlace_iff b hAP g ε).mp hp)
    have hl := layerLabelEquiv_layerQuotientRestriction (E := E) b a
    rw [ha, layerLabelEquiv_apply, hg, haq] at hl
    exact (inv_eq_iff_eq_inv).mp hl
  · intro ht
    obtain ⟨g, ε, hact⟩ := exists_layerAction (ℓ := 2) b (layerQuotientRestriction 2 E b q)
    refine ⟨g, ε, ?_, ?_⟩
    · have hl := congrArg (fun a ↦ (layerLabelEquiv (ℓ := 2) (E := E) b a).val) hact
      rw [layerLabelEquiv_apply, layerLabelEquiv_layerQuotientRestriction] at hl
      simpa only [ht, inv_inv] using hl
    · exact (isPlaceOver_twistPlace_iff b hAP g ε).mpr (congrArg (fun a ↦ a • P) hact)

/-- 在分裂轨道上，原有限带符号标签和就是单个指定系数。 -/
theorem sum_signed_place_filter_eq {A : ClosurePlace} {P : FinPlace H}
    (hAP : IsPlaceOver A P)
    (hsplit : ∀ g : Q, layerQuotientRestriction 2 E b g • P = P → g = 1)
    (q : Q) (θ : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ) :
    (∑ t with (∃ (g : Gal(Ω / E)) (ε : Bool),
      layerClass 2 E b g ε = t⁻¹ ∧
      IsPlaceOver (twistPlace g ε A) (layerQuotientRestriction 2 E b q • P)), θ t) =
      θ (layerPlusEmb 2 E b q)⁻¹ := by
  simp only [signed_place_filter_iff b hAP hsplit q]
  apply Finset.sum_eq_single
  · intro t ht hne
    exact (hne (Finset.mem_filter.mp ht).2).elim
  · intro hnot
    exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim

omit [IsCMField E] in
/-- 实基上的伽罗瓦作用保持下方位点。 -/
theorem layer_smul_below (P : FinPlace H) (s : H ≃ₐ[F] H) :
    (s • P).below F = P.below F := by
  have : P.asIdeal.LiesOver (P.below F).asIdeal := ⟨rfl⟩
  have h : (s • P.asIdeal).LiesOver (P.below F).asIdeal := inferInstance
  exact IsDedekindDomain.HeightOneSpectrum.ext h.over.symm

/-- 同一实基素理想上方的全部有限素理想都出现在实际层商轨道中。 -/
theorem exists_layerQuotient_smul {P u : FinPlace H} (hu : u.below F = P.below F) :
    ∃ q : Q, layerQuotientRestriction 2 E b q • P = u := by
  have : P.asIdeal.LiesOver (P.below F).asIdeal := ⟨rfl⟩
  have : u.asIdeal.LiesOver (P.below F).asIdeal :=
    ⟨congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hu.symm⟩
  obtain ⟨s, hs⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
    (P.below F).asIdeal P.asIdeal u.asIdeal (H ≃ₐ[F] H)
  obtain ⟨q, rfl⟩ := (layerQuotientRestriction_bijective (E := E) b).surjective s
  exact ⟨q, IsDedekindDomain.HeightOneSpectrum.ext hs⟩

/-- 实际素数轨道除子与原端点带符号标签除子在每个有限位点一致，
包括远离所选素数的位点。 -/
theorem original_divisor_of_orbit_coefficients {A : ClosurePlace} {P : FinPlace H}
    (hAP : IsPlaceOver A P)
    (hsplit : ∀ g : Q, layerQuotientRestriction 2 E b g • P = P → g = 1)
    (θ : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ) (x : Hˣ)
    (hoff : ∀ u : FinPlace H, u.below F ≠ P.below F → u.valuation H (x : H) = 1)
    (horbit : ∀ g : Q, -(((layerQuotientRestriction 2 E b g) • P).valuation H (x : H)).log =
      θ (layerPlusEmb 2 E b g)⁻¹) (u : FinPlace H) :
    -(u.valuation H (x : H)).log =
      ∑ t with (∃ (g : Gal(Ω / E)) (ε : Bool),
        layerClass 2 E b g ε = t⁻¹ ∧ IsPlaceOver (twistPlace g ε A) u), θ t := by
  by_cases hu : u.below F = P.below F
  · obtain ⟨q, rfl⟩ := exists_layerQuotient_smul b hu
    exact (horbit q).trans (sum_signed_place_filter_eq b hAP hsplit q θ).symm
  · have hnone (t : (ZMod (2 ^ b))ˣ × ℤˣ) :
        ¬∃ (g : Gal(Ω / E)) (ε : Bool), layerClass 2 E b g ε = t⁻¹ ∧
          IsPlaceOver (twistPlace g ε A) u := by
      rintro ⟨g, ε, -, hp⟩
      have he := (isPlaceOver_twistPlace_iff b hAP g ε).mp hp
      exact hu (he ▸ layer_smul_below b P (layerAction (ℓ := 2) b g ε))
    rw [hoff u hu]
    simp only [WithZero.log_one, neg_zero]
    symm
    apply Finset.sum_eq_zero
    intro t ht
    exact (hnone t (Finset.mem_filter.mp ht).2).elim

end ERH.LiteratureInputs
