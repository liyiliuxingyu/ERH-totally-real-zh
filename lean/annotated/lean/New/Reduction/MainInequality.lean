import New.Determinant.Twist.LongForms
import New.Reduction.ShortAndEnough

/-!
# 主不等式

**作用**：对一个（经指数修正的）协体积给出上、下两侧的界。记 dim 为目标维数
（targetDim），mainAmount 为主量，rem 为总余项（totalRemainder，即素数和减去其期望值）。
定理 A 与定理 B 给出 n ≤ dim 个目标形式组成的族、其提升的平方协体积对数的界 V
（TwistedLattice.CovolumeLe）与指数界 δ（TwistedLattice.IndexLe）。在忽略误差项的意义下

    mainAmount ≤ (V + 2 δ) / dim ≤ mainAmount − (n / dim) m rem，

其中下界即定理 C，主量在中相消。

**在证明链中的位置**：本文件是归约链（Reduction）的核心比较步。上游是 ShortAndEnough
（定理 A/B 的跨度与形式数量）与 Twist.LongForms（定理 C 的长行列式下界）；下游被
Reduction.OneSidedBound 使用，最终经 BlockOddClasses 进入 main_of_brumerStark 与
EndpointInputs。论文 §5.6 的 prop:det-comparison（式 eq:star-estimate）就是本文件
star_inequality* 的对应；prop:one-sided 由 OneSidedBound 从本不等式推出。

**对应论文**：论文 §5.6（比较选定列：Proposition prop:det-comparison 与 eq:star-estimate，
即 m Δ_D ≤ f a L^5）以及 §5 中定理 A/B/C 的汇总；误差表见下。

**主要声明**：star_inequality_of_map（给定列映射的核心比较）、
star_inequality_of_columnFamily（单一算术列族消费者）、star_inequality_of_regularFamily
（正则扭族版本）、star_inequality_of_exp（显式奇类指数版本）、star_inequality
（主不等式，假设 Target2_oddClasses 与下界见证）、star_inequality_rat（k = ℚ 的无阈值版本）；
辅助引理 Data.le_logX_of_le_ten_pow_fifteen、Data.logX_le_towerExp。

（以下记号与约定译自原模块说明。）

**其他文件中的记号**：
* Data P：参数 P（模数 q₀ 与素数 d）的数据；打包规定范围内的尺度 x、x₁、b（D.logB = log b）、
  提升个数 D.m、CM 域 D.E 的位点集（承载权 b 的 b-位点）与各水平的素数。D.a = x b，
  D.f 是 D.E 的无穷位点个数。
* D.normalizedPoincare g：固定线性映射 𝔭（从源 D.ramifiedSourceForms 到目标 D.targetForms）
  经 g : D.chosenGL 的平移 g 𝔭。
* D.integralRamified：在每个 ι : PrimePadicIso 处为整的源形式。
* D.errorUnit：损失单位 f a log³ b。

**输入**：
* 定理 A：(a) span_short_integralRamified_eq_top（大小）与 (b) indexLe_normalizedPoincare
  （指数）；
* 定理 B：enough_forms；
* 定理 C：integral_forms_long，来自每个素数的扭（TwistedLattice.covolume_add_index_nonneg）
  与 Z(1)/Z(ξ_ι) 的高度（heightLe_chainDeterminant_one_div）；
* 协体积的阿达马界：TwistedLattice.covolumeLe_of_normSqAt_le；
* 主量的符号：mainAmount_nonneg。

**相消项及其位置**：
* 主量，在上界与下界之间：star_inequality 的比较步；
* 链大小的增益 ∑ gain_l log l 与 log c_B 相消：span_short_integralRamified_eq_top；
* 常数 c₀ = (logDerivMixed kBase P.quadChar 1).re = −1 − P.colmezConst，在周期与素数和的
  期望值 a (log(a/κ̄) + c₀) 之间相消：jetSize_sub_mainPrimeSum_le；
* m 个提升的超额 a log(κ̄ M rd_E / 2π) 与 a log N 相消（直到 O(a log b)）；其中 κ̄ 是权 κ
  在 f 个位点上的几何平均，rd_E 是 E 的根判别式：mul_jetSize_sub_mainPrimeSum_sub_le；
* 素数和的各项 log x、log x₁ 与 c₁ 与其期望值相消：totalRemainder_eq；
* 依赖 q₀ 的常数在两个截断之间相消：sum_aPlaces_primeSum。

**逐维误差**：

| 来源     | 位置            | 大小                              |
|----------|-----------------|-----------------------------------|
| 大小     | 定理 A (a)      | f a log⁴ b                        |
| 指数     | 定理 A (b)、B   | f a log³ b（来自 7560 f a log² b） |
| 协体积   | 定理 C          | 3 f a log⁴ b                      |

指数进入两次，表中所列为加倍后的量。形式族有 n ≥ dim / 2 个成员，故 m rem 至多是素数和的
两倍，而两倍至多 f a log⁵ b。各尺度估计见 New.Reduction.Data.Sizes。

**与文献的关系**：素数和的按大小对可除性的早期界：Pritsker, The Gelfond–Schnirelman method
in prime number theory, 2005；Granville–Stark, ABC implies no Siegel zeros for L-functions of
characters with negative discriminant, 2000；Bombieri, Counting points on curves over finite
fields, Sém. Bourbaki 430, 1973；van Frankenhuijsen, The Riemann hypothesis for function fields
over a finite field, 2008。
-/

namespace New

open Real Finset Data Module Submodule

/-- 任意全实域 k 上的每个容许数据 D : Data P 都满足 10^15 ≤ D.logX（因为
10¹² · 64 ≤ 10¹² · P.constantBound ≤ log D.logB 且 100 · log D.logB ≤ D.logX）。于是任何
显式奇类指数 C ≤ 10^15（例如 k = ℚ 时的 C = 28）对每个数据 D 自动满足 C ≤ D.logX，
无需额外阈值。 -/
lemma Data.le_logX_of_le_ten_pow_fifteen {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} (D : Data P) {C : ℝ} (hC : C ≤ 1e15) :
    C ≤ D.logX := by
  have := D.scale_inequalities
  have := Data.le_constantBound (P := P)
  linarith

/-- 核心比较推导（给定列映射 N 与跨度集 t）：把列映射的协体积与指数界、主量的均值界以及
跨度条件合并，推出 m rem ≤ f a log⁵ b + E_size + 4 E_idx。 -/
private theorem star_inequality_of_map {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} (D : Data P)
    (h_div : P.HasStandardDataIntegrality D.src)
    (h_vac : P.HasIntegralVacuum)
    (h_conj : ERH.HasConjugateDatum P D.towerExp D.sourceProfile)
    {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.IsRegularFamily θ)
    {S : ∀ P : Parameters k, P.SourceProfile} (h_lw : ERH.LowerWitness S) (hsrc : D.src = S P)
    (N : D.chosenGL → D.ramifiedSourceForms →ₗ[ℂ] D.targetForms)
    (t : Finset D.chosenGL)
    (ht_card : #t * finrank ℂ D.ramifiedSourceForms ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2))
    (h_fill : (1 - 4 / D.b ^ 2) * D.targetDim ≤ finrank ℂ ↥(⨆ g ∈ t, (N g).range))
    (F : IntermediateField ℚ ℂ) [NumberField F] {a : (F →ₐ[ℚ] ℂ) → ℝ}
    {E_size E_idx : ℝ} (hE_idx : 0 ≤ E_idx)
    (ha_mean : avgOverComplexEmbs F a ≤
      D.mainAmount - D.m * D.totalRemainder + D.f * D.a * D.logB ^ 4 + E_size)
    (h_span : span ℂ {φ ∈ D.integralRamified | ∀ (g : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (N g φ)).normSqAt σ ≤
        exp (a (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom)} = ⊤)
    (h_idx : ∀ {n : ℕ} {y : Fin n → D.targetForms},
      (∀ i : Fin n, ∃ g ∈ t, y i ∈ N g '' D.integralRamified) →
      D.targetLattice.IndexLe y
        (#t * finrank ℂ D.ramifiedSourceForms * (2 * D.sourceColengthBudget) +
          D.targetDim * E_idx)) :
    D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 + E_size + 4 * E_idx := by
  let loss : ℝ := D.f * D.a * D.logB ^ 4
  let logNormSq : ℝ := D.mainAmount - D.m * D.totalRemainder + loss + E_size
  obtain ⟨n, y, h_indep, h_many, h_cov, h_index⟩ :=
    D.exists_sameColumn_covolumeLe_and_indexLe_of_map N t h_fill F ha_mean h_span h_idx
  have hn_le : (n : ℝ) ≤ D.targetDim := by simpa using h_indep.fintype_card_le_finrank
  have h_long :
      D.targetDim * (D.mainAmount - 3 * loss - D.errorUnit) ≤
        n * logNormSq + 2 * (D.targetDim * E_idx) :=
    integral_forms_long_of_sourceColength h_div h_vac h_conj h_lw hsrc hθ
      h_indep h_many ht_card
      h_index h_cov
  have h_half : (D.targetDim : ℝ) ≤ n * 2 := by
    have h_share : 4 / D.b ^ 2 ≤ 2⁻¹ := D.le_of_hasLogBound
    calc (D.targetDim : ℝ) = (1 - 2⁻¹) * D.targetDim * 2 := by ring
      _ ≤ (1 - 4 / D.b ^ 2) * D.targetDim * 2 := by grw [h_share]
      _ ≤ n * 2 := by grw [h_many]
  have hn_pos : (0 : ℝ) < n :=
    pos_of_mul_pos_left ((Nat.cast_pos.2 D.targetDim_pos).trans_le h_half) zero_le_two
  have hn_pos_nat : 0 < n := Nat.cast_pos.1 hn_pos
  have hn_le_nat : n ≤ D.targetDim := by exact_mod_cast hn_le
  -- Apply PR `#1401` §3 eq. (2) (`TwistedLattice.minimal_consumer_bound_of_charge`) to `h_long`.
  have h_charge :
      0 ≤ n * (D.mainAmount - D.m * D.totalRemainder + (loss + E_size)) +
        2 * (D.targetDim * E_idx) + 2 * n * 0 + (D.targetDim - n : ℕ) * (0 + 0) +
        D.targetDim * ((3 * loss + D.errorUnit) - D.mainAmount) := by
    dsimp only [logNormSq] at h_long
    linarith
  have h_min := TwistedLattice.minimal_consumer_bound_of_charge hn_pos_nat
    (Nat.add_sub_of_le hn_le_nat).symm D.mainAmount_nonneg h_charge
  dsimp only at h_min
  have hd_pos : (0 : ℝ) < D.targetDim := Nat.cast_pos.2 D.targetDim_pos
  have h_inv_theta_le : ((n : ℝ) / D.targetDim)⁻¹ ≤ 2 := by
    rw [inv_div, div_le_iff₀ hn_pos]
    linarith [h_half]
  have h_loss_pos : 0 < loss := HasLogBound.pos D
  have h_err_nn : 0 ≤ 3 * loss + D.errorUnit := add_nonneg (by positivity) (HasLogBound.pos D).le
  let err : ℝ := 4 * loss + D.errorUnit
  have h_err : |2 * err| ≤ D.f * D.a * D.logB ^ 5 := D.le_of_hasLogBound
  have h_err_pos : 0 ≤ 2 * err := by
    have : 0 < D.errorUnit := HasLogBound.pos D
    dsimp only [err]
    linarith
  have h_2err : 2 * err ≤ D.f * D.a * D.logB ^ 5 := by
    rwa [abs_of_nonneg h_err_pos] at h_err
  have h_term1 : (3 * loss + D.errorUnit) / ((n : ℝ) / D.targetDim) ≤ 2 * (3 * loss + D.errorUnit) := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left h_inv_theta_le h_err_nn).trans_eq (mul_comm _ 2)
  have h_term2 : 2 * (D.targetDim * E_idx / D.targetDim) / ((n : ℝ) / D.targetDim) ≤ 4 * E_idx := by
    rw [mul_div_cancel_left₀ E_idx hd_pos.ne', div_eq_mul_inv]
    have h2 : 2 * E_idx * ((n : ℝ) / D.targetDim)⁻¹ ≤ 2 * E_idx * 2 :=
      mul_le_mul_of_nonneg_left h_inv_theta_le (by positivity)
    linarith
  have h_min' :
      D.m * D.totalRemainder ≤ (loss + E_size) +
        (3 * loss + D.errorUnit) / ((n : ℝ) / D.targetDim) +
        2 * (D.targetDim * E_idx / D.targetDim) / ((n : ℝ) / D.targetDim) := by
    simpa only [mul_zero, add_zero, zero_div] using h_min
  dsimp only [err] at h_2err
  linarith

/-- **单一算术列族消费者：** 对单个数据 D、正则扭族 θ、一对阿基米德数据 (g₀, f₀)、非零
公共跷跷板标量 H、以扭为指标的支持链族 Ψ（携带固定清偿因子 D.residueMatrixCount^(2D.m)
与支持平移）以及非零局部/算术乘子 c_loc，取单一列族 N s := D.columnFamily g₀ f₀ H c_loc s
（保留 #D.chosenGL、Ψ 内的 D_S/C^♯ 与 c_loc，并在任何读数之前按
New.column_identity_of_common_scalar 逐项消去 H）。若同一个 (c_loc, Ψ, N) 同时满足：
1. 公共跷跷板恒等式 D.lowerChain ϑ (D.poincareAt g₀ f₀ φ) = H • compositeLift ϑ (Ψ ϑ) φ；
2. 跨度条件（#t * dim(src) ≤ 5 d log(1+2b²) 且
   finrank(⨆ s ∈ t, range(N s)) ≥ (1 − 4/b²) d）；
3. c_loc 与平凡扭张量 Ψ 1 的共轭高度/阿基米德界；
4. c_loc、全扭张量 Ψ ϑ 与清分母子模 S_ι 在模型域 K₀ 上的有限指数清偿界，
则把同一批提取出的列 y : Fin n → D.targetForms 喂入下体积不等式
（integral_forms_long_of_sourceColength，消费 D.targetLattice 与
D.chainDeterminant 1 / D.chainDeterminant (θ ι)）即得
D.m * D.totalRemainder ≤ D.f * D.a * D.logB^5 + E_size + 4 E_idx。
可选的列族 N 在指定坐标中给出这些列，其与算术列族的同一性传递秩、高度与指数界。 -/
theorem star_inequality_of_columnFamily {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} (D : Data P)
    (h_div : P.HasStandardDataIntegrality D.src)
    (h_vac : P.HasIntegralVacuum)
    (h_conj : ERH.HasOneSidedConjugateDatum P D.towerExp D.sourceProfile)
    {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.IsRegularFamily θ)
    {S : ∀ P : Parameters k, P.SourceProfile} (h_lw : ERH.LowerWitness S) (hsrc : D.src = S P)
    (g₀ : GInf D.E (D.signsY 0)) (f₀ : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    {H c_loc : ℂ} (hH : H ≠ 0) (hc_loc : c_loc ≠ 0)
    (Ψ : D.Twist → (D.Translations →₀ ℂ))
    (h_seesaw : ∀ (ϑ : D.Twist) (φ : D.ramifiedSourceForms),
      D.lowerChain ϑ.toTameChar (D.poincareAt g₀ f₀ φ) = H • compositeLift ϑ.toTameChar (Ψ ϑ) φ)
    (t : Finset D.chosenGL)
    (ht_card : #t * finrank ℂ D.ramifiedSourceForms ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2))
    (h_fill : (1 - 4 / D.b ^ 2) * D.targetDim ≤
      finrank ℂ ↥(⨆ s ∈ t, D.ramifiedSourceForms.map (D.goodProjTranslate s ∘ₗ D.poincareAt g₀ f₀)))
    (F : IntermediateField ℚ ℂ) [NumberField F] {a : (F →ₐ[ℚ] ℂ) → ℝ}
    {E_size E_idx : ℝ} (hE_idx : 0 ≤ E_idx)
    (ha_mean : avgOverComplexEmbs F a ≤
      D.mainAmount - D.m * D.totalRemainder + D.f * D.a * D.logB ^ 4 + E_size)
    (h_arch : span ℂ {φ ∈ D.integralRamified | ∀ σ : ℂ ≃+* ℂ, ∃ B : ℝ,
      (∀ x : Gf D.E (D.Y D.m), weylNormSq (σ ∘ (compositeLift .one (Ψ 1) φ).val x) ≤ exp B) ∧
      ‖σ c_loc‖ ^ 2 * exp (D.x ^ 99 + B) ≤
        exp (a (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom)} = ⊤)
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀] {e_idx : FinPlace K₀ → ℝ} {δ₀ : ℝ}
    (he_nonneg : ∀ v : FinPlace K₀, 0 ≤ e_idx v)
    (he_sum : ∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) →
      ∑ l ∈ U, avgOverPrimesAbove K₀ l e_idx * log l ≤ δ₀)
    (hδ₀ : #t * δ₀ ≤ #t * finrank ℂ D.ramifiedSourceForms * (2 * D.sourceColengthBudget) +
      D.targetDim * E_idx)
    (h_clear : ∀ ι : PrimePadicIso,
      ∃ (M S : Submodule ι.integers D.ramifiedSourceForms) (z : ι.integers),
        D.integralRamified ⊆ M ∧
        ((ι.prime : ℕ) : ℝ) ^ (-e_idx (ι.placeBelow K₀)) ≤ ‖ι.iso (z : ℂ)‖ ∧
        ColengthDvd M S z ∧
        ∀ φ ∈ S, ∀ ϑ : D.MFoldTwist, Nat.Coprime ι.prime ϑ.normQ →
          letI := ι.place
          GaugeLe 1 1 (c_loc • compositeLift ϑ.toTameChar (Ψ ϑ.toTwist) φ))
    (N : D.chosenGL → D.ramifiedSourceForms →ₗ[ℂ] D.targetForms := D.columnFamily g₀ f₀ H c_loc)
    (hN : N = D.columnFamily g₀ f₀ H c_loc := by rfl) :
    D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 + E_size + 4 * E_idx := by
  have h_rng := (D.columnFamily_terminal_identity_and_range g₀ f₀ hH c_loc h_seesaw).2 hc_loc
  have h_fill_col : (1 - 4 / D.b ^ 2) * D.targetDim ≤
      finrank ℂ ↥(⨆ s ∈ t, (D.columnFamily g₀ f₀ H c_loc s).range) := by
    have h_eq : (⨆ s ∈ t, (D.columnFamily g₀ f₀ H c_loc s).range) =
        ⨆ s ∈ t, D.ramifiedSourceForms.map (D.goodProjTranslate s ∘ₗ D.poincareAt g₀ f₀) :=
      iSup_congr fun s ↦ iSup_congr fun _ ↦ h_rng s
    rwa [h_eq]
  rw [← hN] at h_fill_col
  refine star_inequality_of_map D h_div h_vac h_conj.toHasConjugateDatum hθ h_lw hsrc
    N t ht_card h_fill_col F hE_idx ha_mean ?_ ?_
  · rw [hN]
    refine eq_top_mono (span_mono ?_) h_arch
    rintro φ ⟨h_int, h_bound⟩
    refine ⟨h_int, fun s σ ↦ ?_⟩
    obtain ⟨B, hB, h_le⟩ := h_bound σ
    exact (D.columnFamily_normSqAt_le_of_compositeLift g₀ f₀ hH c_loc h_seesaw s hB).trans h_le
  · intro n y hy
    rw [hN] at hy
    have h_idx_t : D.targetLattice.IndexLe y (#t * δ₀) :=
      ModelField.indexLe_of_sufficientSource_translates D.targetLattice K₀ he_nonneg he_sum t
        (D.columnFamily g₀ f₀ H c_loc)
        (fun s _ ι ↦ by
          obtain ⟨M, S, z, hM, hz, hcol, hφ⟩ := h_clear ι
          exact ⟨M, S, z, hM, hz, hcol, fun φ hφS ↦
            D.columnFamily_mem_integralVectors_of_compositeLift g₀ f₀ hH c_loc h_seesaw s
              (hφ φ hφS)⟩)
        hy
    exact h_idx_t.mono hδ₀

/-- **主不等式（无阈值，给定正则族 θ，直接经 star_inequality_of_columnFamily 与尖锐跨度集
New.Data.exists_few_translates_ramifiedPeriod 接出）。** 对任意全实 k 上携带正则族 θ 的
每个数据 D : Data P，有 m rem ≤ f a log⁵ b；全程消费单一算术列族 (D.besselPoint,
D.besselForm, D.rawSeesawScalar, D.seesawTensor, D.localMultiplier)，覆盖跨度、共轭高度/
协体积、有限指数余长度与下体积不等式。 -/
theorem star_inequality_of_regularFamily {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} (D : Data P)
    (h_div : P.HasStandardDataDivisibility D.src)
    (h_vac : P.HasIntegralVacuum)
    (h_conj : ERH.HasOneSidedConjugateDatum P D.towerExp D.sourceProfile)
    {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.IsRegularFamily θ)
    {S : ∀ P : Parameters k, P.SourceProfile} (h_lw : ERH.LowerWitness S) (hsrc : D.src = S P) :
    D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by
  obtain ⟨t, ht_sharp, h_fill⟩ := D.exists_few_translates_ramifiedPeriod
  have hlog_nn : 0 ≤ log (1 + 2 * D.b ^ 2) := Real.log_nonneg (by linarith [sq_nonneg D.b])
  have ht_card : #t * finrank ℂ D.ramifiedSourceForms ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) := by
    have hnn : 0 ≤ (D.targetDim : ℝ) * log (1 + 2 * D.b ^ 2) := by positivity
    linarith
  have hH_ne : D.rawSeesawScalar D.besselPoint D.besselForm ≠ 0 :=
    D.rawSeesawScalar_ne_zero_of_fill D.besselPoint D.besselForm t h_fill
  have hH_eq : (D.seesawConst D.besselPoint D.besselForm : ℂ) =
      D.rawSeesawScalar D.besselPoint D.besselForm :=
    D.seesawConst_eq_rawSeesawScalar D.besselPoint D.besselForm hH_ne
  have h_seesaw (ϑ : D.Twist) (φ : D.ramifiedSourceForms) :
      D.lowerChain ϑ.toTameChar (D.poincareAt D.besselPoint D.besselForm φ) =
        D.rawSeesawScalar D.besselPoint D.besselForm •
          compositeLift ϑ.toTameChar (D.seesawTensor D.besselPoint D.besselForm ϑ) φ := by
    rw [← hH_eq]
    exact D.lowerChain_poincareAt_eq_seesawConst_smul D.besselPoint D.besselForm ϑ φ
  let : NumberField (⊥ : IntermediateField ℚ ℂ) := numberField_bot
  obtain ⟨F, _, a, ha_mean, h_arch⟩ :=
    D.span_archimedean_seesawTensor_eq_top h_vac h_conj.toHasConjugateDatum
      D.besselPoint D.besselForm
  have h_columns : D.residueFrameColumn 1 =
      D.columnFamily D.besselPoint D.besselForm
        (D.rawSeesawScalar D.besselPoint D.besselForm) D.localMultiplier := by
    funext s
    rw [D.residueFrameColumn_eq_normalizedPoincare, one_smul, D.normalizedPoincare_eq_columnFamily, hH_eq]
  have h := star_inequality_of_columnFamily D h_div.toHasStandardDataIntegrality h_vac h_conj hθ
    h_lw hsrc D.besselPoint D.besselForm hH_ne D.localMultiplier_ne_zero
    (D.seesawTensor D.besselPoint D.besselForm) h_seesaw t ht_card h_fill
    F (a := a) (E_size := 0) (E_idx := 0) le_rfl (by simpa using ha_mean) h_arch
    (⊥ : IntermediateField ℚ ℂ)
    (fun _ ↦ mul_nonneg (by positivity) (D.sourceColengthCost_nonneg _))
    D.avgOverPrimesAbove_sourceColengthCost_le
    (by linarith)
    (D.exists_clearing_localMultiplier_seesawTensor h_div D.besselPoint D.besselForm)
    (D.residueFrameColumn 1) h_columns
  linarith

/-- **主不等式（对任意显式奇类指数 C ≤ 10^15 无阈值）。** 特别地 k = ℚ 时
ERH.target2_oddClasses_rat_explicit 给出 C = 28，故对每个数据 D : Data P 成立，
无需 C ≤ D.logX 的阈值。 -/
theorem star_inequality_of_exp {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} (D : Data P)
    (h_div : P.HasStandardDataDivisibility D.src)
    (h_vac : P.HasIntegralVacuum)
    (h_conj : ERH.HasOneSidedConjugateDatum P D.towerExp D.sourceProfile)
    {C : ℕ} (hC : (C : ℝ) ≤ 1e15)
    (h_odd_C : ∃ X : ℕ, X ≠ 0 ∧
      Real.log X ≤ ((P.q₁ D.towerExp * P.d + D.t + 3 : ℕ) : ℝ) ^ C ∧
      ∀ (ℓ : ℕ) [ThePrime ℓ], ∀ᶠ O : CoeffRing ℓ in Filter.atTop, ∀ e < D.t, ∀ ν : ℕ,
        Module.length O (Selmer.shaOdd ℓ D.E O e ν) ≤ IsDiscreteValuationRing.addVal O X)
    {S : ∀ P : Parameters k, P.SourceProfile} (h_lw : ERH.LowerWitness S) (hsrc : D.src = S P) :
    D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by
  obtain ⟨θ, hθ⟩ := exists_isRegularFamily_of_exp D h_div.toHasStandardDataIntegrality
    (D.le_logX_of_le_ten_pow_fifteen hC) h_odd_C
  exact star_inequality_of_regularFamily D h_div h_vac h_conj hθ h_lw hsrc

/-- 每个数据满足 log x ≤ s，其中 s = D.towerExp 是其塔中的阶段：m ≥ √x（D.m_mem）、
m = 2^(e+1) 且 s = 22(e+1)（D.exists_m_eq_two_pow），又 2 ≤ exp 1。于是只在 log x 足够大
的数据阶段需要的假设，也只在足够大的阶段需要。 -/
lemma Data.logX_le_towerExp {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} (D : Data P) : D.logX ≤ D.towerExp := by
  obtain ⟨e, hm, hs⟩ := D.exists_m_eq_two_pow
  have h_two : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h_m : exp (D.logX / 2) ≤ (2 : ℝ) ^ (e + 1) := by
    have h := (Set.mem_Icc.1 D.m_mem).1
    rw [hm] at h
    exact_mod_cast h
  have h_pow : (2 : ℝ) ^ (e + 1) ≤ exp ((e + 1 : ℕ) * 1) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h_two _
  have h_le : D.logX / 2 ≤ (e + 1 : ℕ) * 1 := exp_le_exp.1 (h_m.trans h_pow)
  have h_e : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  rw [hs]
  push_cast at h_le ⊢
  linarith

/-- **主不等式。** 假设 ERH.Target2_oddClasses k 与 ERH.LowerWitness S，连同源剖面族 S 上的
内在 CM 真空/整除性假设，则对每个 P : Parameters k 存在阈值 C : ℕ，使得对每个满足
D.src = S P 且 C ≤ D.logX 的数据 D : Data P 有 m rem ≤ f a log⁵ b。
共轭数据 h_conj 只要求从某阶段 s₀(P) 起成立（由 D.logX ≤ D.towerExp 保证，见
Data.logX_le_towerExp），与 ERH.hasOneSidedConjugateDatum_of_maps_and_bostMoretBailly
的阶段阈值 h_stage 一致。 -/
theorem star_inequality {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (S : ∀ P : Parameters k, P.SourceProfile)
    (h_div : ∀ P : Parameters k, P.HasStandardDataDivisibility (S P))
    (h_vac : ∀ P : Parameters k, P.HasIntegralVacuum)
    (h_conj : ∀ P : Parameters k, ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      ERH.HasOneSidedConjugateDatum P s ((S P).val s))
    (h_odd : ERH.Target2_oddClasses k)
    (h_lw : ERH.LowerWitness S) (P : Parameters k) :
    ∃ C : ℕ, ∀ D : Data P,
      D.src = S P → (C : ℝ) ≤ D.logX →
      D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by
  obtain ⟨C, hC⟩ := exists_isRegularFamily (fun P ↦ (h_div P).toHasStandardDataIntegrality) h_odd
  obtain ⟨s₀, hs₀⟩ := h_conj P
  refine ⟨max C s₀, fun D hsrc hC_le ↦ ?_⟩
  have hC_le' : (C : ℝ) ≤ D.logX := le_trans (mod_cast le_max_left C s₀) hC_le
  have hs_le : s₀ ≤ D.towerExp := by
    have h : (s₀ : ℝ) ≤ D.towerExp :=
      (le_trans (mod_cast le_max_right C s₀) hC_le).trans D.logX_le_towerExp
    exact_mod_cast h
  obtain ⟨θ, hθ⟩ := hC D hsrc hC_le'
  have h_divD : P.HasStandardDataDivisibility D.src := hsrc ▸ h_div P
  have h_conjD : ERH.HasOneSidedConjugateDatum P D.towerExp D.sourceProfile := by
    simpa only [Data.sourceProfile, hsrc] using hs₀ D.towerExp hs_le
  exact star_inequality_of_regularFamily D h_divD (h_vac P) h_conjD hθ h_lw hsrc

/-- **k = ℚ 的主不等式（无阈值，展开无条件）。** 因 ERH.target2_oddClasses_rat_explicit
给出显式指数 C = 28 ≤ 10^15 ≤ D.logX，且展开（D.isSpread_goodPoincare）对每个全实域 k
无条件，故对每个满足 D.src = P.ratSourceProfile 的有理数据 D : Data P，仅由
ERH.LowerWitness (fun P ↦ P.ratSourceProfile) 即得 m rem ≤ f a log⁵ b。 -/
theorem star_inequality_rat {P : Parameters ℚ} (D : Data P)
    (hsrc : D.src = P.ratSourceProfile)
    (h_lw : ERH.LowerWitness (fun P : Parameters ℚ ↦ P.ratSourceProfile)) :
    D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by
  have h_divD : P.HasStandardDataDivisibility D.src := hsrc ▸ P.hasStandardDataDivisibility_rat
  have h_conjD : ERH.HasOneSidedConjugateDatum P D.towerExp D.sourceProfile := by
    simpa only [Data.sourceProfile, hsrc, Parameters.ratSourceProfile] using
      ERH.ConjugateDatum.hasOneSidedConjugateDatum_rat P D.towerExp
  exact star_inequality_of_exp D h_divD P.hasIntegralVacuum_rat h_conjD
    (by norm_num : ((28 : ℕ) : ℝ) ≤ 1e15)
    (ERH.target2_oddClasses_rat_explicit P D.towerExp D.t) h_lw hsrc

end New
