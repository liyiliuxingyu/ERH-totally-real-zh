import New.Reduction.PhysicalRaynaudAttainment
import New.Derivatives.Divisibility.AuxPrimeUnramifiedNativeInputs
import New.Reduction.StageCubicTangentSeparation
import New.Derivatives.Divisibility.All
import New.Derivatives.Divisibility.RatCMCartierBounds
import New.Derivatives.Sharpness.All
import New.Derivatives.Vacuum.BottomCMModelConstruction
import New.Derivatives.Vacuum.ConjugateAll
import New.Derivatives.Vacuum.ConjugateAssembly
import New.Derivatives.Vacuum.GlobalCMModelToTheta
import New.Derivatives.Vacuum.JointStageRealization
import New.Derivatives.Vacuum.MarkedThetaPowersCube
import New.Derivatives.Vacuum.RatLevelSurj
import New.Derivatives.Vacuum.SingleSigmaFrameObstruction
import New.Derivatives.Vacuum.VacuumAggregator
import New.Derivatives.Vacuum.VacuumFromNumberFieldModel
import New.Derivatives.Vacuum.YuanZhangAll
import New.Reduction.BlockOddClasses
import New.Reduction.SelectedBrumerStarkFamilies

/-!
# 由 ERH.ThetaModel 与已引用奇类输入的条件端点装配

**作用**：把归约链的最后一层显式化。唯一选定的端点是
ERH.main_of_thetaModel_cubicalSections（连同仅依赖 ThetaModel 的基础归约
ERH.main_of_thetaModel、ERH.uniformSign_of_thetaModel，以及 k = ℚ 回归
ERH.main_of_thetaModel_rat）：它们通过 ERH.main_of_brumerStark 把 ERH.main k（任意全实域 k）
归结为五个输入。本文件不引入公理：每条定理的假设就是它的条件边界；main.lean 用文献输入
适配器（averaged Colmez、DK/DKSW）实例化它们。

**五个输入**（其中三个已无假设给出，两个是文献输入）：
1. 整真空 h_vac 与原始性 h_prim、h_prim_sec：h_vac 由 New.Parameters.hasIntegralVacuum 对
   每个全实 k 零假设给出；h_prim 与 IsPrimitiveSection 由选定物理模型
   （JointStageRealization.exists_physical）及其 canonical 阶段给出；
2. 标准数据整除性 h_div：经
   ERH.DivisibilityAssembly.hasStandardDataDivisibility_of_canonicalStage_ext 在实际
   canonical CM 阶段上给出；
3. 单侧共轭数据：由 ConjugateAssembly.eventually_hasOneSidedConjugateDatum_physical 给出，
   剩余的算术输入是 averaged height hAvg；
4. 奇类 h_odd：由 ERH.main_of_brumerStark 经 ERH.target2_oddClasses_of_brumerStark 消耗
   无条件已证的 Deligne–Ribet，只剩 ERH.IntegralBrumerStarkInput k（两条文献 Brumer–Stark
   的打包）；
5. 下界见证 h_lw：由所选物理族的有限射流非水平像与全数据 H1 局部形式模界给出。

**在证明链中的位置**：上游是 Reduction.OneSidedBound（经本目录 MainInequality 的单侧界）、
Reduction.BlockOddClasses（ERH.main_of_brumerStark）以及各几何供货模块；下游是仓库根目录
main.lean：它的七个公有定理直接调用本文件的 ..._cubicalSections 端点并传入 LiteratureInputs
的公理适配器。文件下半部分还给出共尾选择模数（Good）版本与 k = ℚ 的无条件实例。

**对应论文**：论文 §5（定理 thm:technical-endpoint：任意全实 k 上范数特征 L-函数在
Re s > 1/2 非零）与 §6（其他特征与域：一致符号、CM 域），以及附录 A（证书：七个主定理与
三个假设公理）。

**主要声明**：main_of_thetaModel_cubicalSections（唯一选定端点）、
dedekindZeta_ne_zero_of_thetaModel_cubicalSections、uniformSign_of_thetaModel_cubicalSections、
共尾版本 ..._cofinal，以及 main_of_thetaModel、uniformSign_of_thetaModel、k = ℚ 的
main_of_thetaModel_rat；辅助结构 ThetaModelEndpointDivisibilityInputs。
-/

noncomputable section

open New NumberField InfinitePlace Fintype Space

namespace ERH

/-- **真空标量与原始 ThetaModel 标量之比的自动单位性：** 用无条件的新参数整真空（零 h_vac
假设），若 M.F_vac 在每个 (p, ιₚ) 处有 p 进单位有理挠读数，则
‖ιₚ (P.vacuumScale s / M.a)‖ = 1 在每个 (p, ιₚ) 处成立，从而自动兑现
weightedSchurDivisibility_of_thetaModel_cmFieldInputs 的 h_vac_int。 -/
theorem norm_iota_vacuumScale_div_thetaModel_a_eq_one
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s)
    (h_prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ‖ιₚ (P.vacuumScale s / M.a)‖ = 1 :=
  ERH.norm_vacuumScale_div_thetaModel_a_eq_one P M P.hasIntegralVacuum (h_prim p)

/-- **基础端点 ERH.main_of_thetaModel 的命名剩余整除性输入（不重述已证字段）：** 把配合
ThetaModel 族 M 与原始性 h_prim、用来经 New.Parameters.hasStandardDataDivisibility_of_thetaModel
得到 P.HasStandardDataDivisibility 的四个严格上游假设打包。（唯一选定端点改走
ERH.DivisibilityAssembly.hasStandardDataDivisibility_of_canonicalStage_ext。） -/
structure ThetaModelEndpointDivisibilityInputs
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (M : ∀ s : ℕ, ERH.ThetaModel P s) : Prop where
/-- 每个 (s, p, ιₚ) 与非零 δ : 𝓞 P.F 处的几何秩一标记端点截面（好素数到水平读数的普通
框架图，或与光滑标记平移相差半局部单位的框架比较），经
ERH.ThetaModel.norm_jet_rescale_markedDiscrClearer 在 P.markedDiscrClearer 处提供
HasStandardDataIntegrality。 -/
  markedSections :
    ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p] (δ : NumberField.RingOfIntegers P.F), δ ≠ 0 →
      (M s).HasMarkedEndpointSections (p := p)
        (algebraMap (NumberField.RingOfIntegers P.F) (NumberField.RingOfIntegers (P.E s)) δ)
/-- 每个好非分裂读数处，规范化物理框架在某组 Cartier 坐标中满足乘法界；框架的离特征部分
与模型坐标都在原生 Lie 多圆盘上检验。 -/
  cmField_bounds :
    ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      (hns : ¬SplitsCompletely P.F p) → (hp_q1 : ¬p ∣ P.q₁ s) → (hp_d : p ≠ P.d) →
      ‖ιₚ ((M s).K.val (MvPowerSeries.constantCoeff (M s).U))‖ ≤ 1 ∧
      let hu := ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d
      let u := (thetaModelNormU P (M s)).map (ιₚ.comp (M s).K.val.toRingHom)
      (∃ C : CMCartierParameters (P.E s) p hu, C.HasMultiplicationBounds u) ∧
      CMRadiusIntegral (P.E s) p (cmOffCharacterFrame (P.E s) p hu u) ∧
      ∀ τ : P.Φ s, CMRadiusIntegral (P.E s) p (((M s).X τ).map (ιₚ.comp (M s).K.val.toRingHom))
/-- 在非对称固定支撑的 Cartier 半径处，平移后的标记直线与规范化野单位满足要求：重块
P.basePlace 用与读数相关的完整 Cartier 半径，轻块 P.placeRow s τ ≠ P.basePlace 用固定底常数
P.splitWildLightRowDebit p 缩小。零权（F-普通）读数由 markedSections 在 D = 1 处给出。 -/
  splitWild_rows :
    ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p], ¬SplitsCompletely P.F p → p ∣ P.q₁ s →
      (∃ τ : P.Φ s, P.splitWildPartnerGain s p τ ≠ 0) → (M s).HasSplitWildAsymmetricLine p
/-- 物理直线在 (M s).s_upper 处具有源标记的正规形；每个与 P.d 互素的挠平移在按其分母拉回
后具有整前因子。 -/
  rankOneForm_at_d :
    ∀ (s : ℕ) [PadicPlace P.d], AuxPrimeRankOneForm (M s) (M s).s_upper

/-- 在相同的尺度上给出好素数模式与相应的坐标界。 -/
theorem ThetaModelEndpointDivisibilityInputs.cmField_inputs
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {M : ∀ s : ℕ, ERH.ThetaModel P s}
    (I : ThetaModelEndpointDivisibilityInputs P M) :
    ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      (hns : ¬SplitsCompletely P.F p) → (hp_q1 : ¬p ∣ P.q₁ s) → (hp_d : p ≠ P.d) →
      ‖ιₚ ((M s).K.val (MvPowerSeries.constantCoeff (M s).U))‖ ≤ 1 ∧
      ∃ G : ERH.CMFieldPatternInputs (P.E s) p
          (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d)
          (ERH.three_le_of_not_dvd_q₁ P hp_q1)
          (MvPowerSeries.rename (Equiv.prodPUnit (P.Φ s)).symm
            ((ERH.thetaModelNormU P (M s)).map (ιₚ.comp (M s).K.val.toRingHom))),
        ∀ τ : P.Φ s,
          (((M s).X τ).map (ιₚ.comp (M s).K.val.toRingHom)).rescale
            (fun τ' : P.Φ s ↦ (G.t τ' : ℂ_[p])) ∈ New.seriesToCp.range := by
  intro s p _ _ hns hp_q1 hp_d
  obtain ⟨hU, hb⟩ := I.cmField_bounds s p hns hp_q1 hp_d
  refine ⟨hU, (exists_cmFieldPatternInputs_iff_offCharacter _ _ _ _ _ ?_ _).mpr hb⟩
  rw [MvPowerSeries.constantCoeff_map, constantCoeff_thetaModelNormU, map_one]

private theorem ThetaModelEndpointDivisibilityInputs.toDivisibility
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k}
    (M : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_prim : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (M s).F_vac 0)‖ = 1)
    (h_in : ThetaModelEndpointDivisibilityInputs P M) :
    P.HasStandardDataDivisibility (ERH.ThetaModel.sourceProfile M) :=
  let h_vac : P.HasIntegralVacuum := P.hasIntegralVacuum
  let h_int : P.HasStandardDataIntegrality (ERH.ThetaModel.sourceProfile M) :=
    ⟨ERH.ThetaModel.norm_jet_rescale_markedDiscrClearer M h_vac h_prim h_in.markedSections⟩
  New.Parameters.hasStandardDataDivisibility_of_thetaModel M h_vac h_prim h_int
    (fun s p _ _ hns hp_q1 hp_d ↦ h_in.cmField_inputs s p hns hp_q1 hp_d)
    (fun {s} _ _ _ _ _ _ _ _ _ hu ↦
      (h_in.rankOneForm_at_d s).weightedSchur_at_d h_vac (h_prim s P.d) hu)
    (fun {s} {_ _} _ _ _ _ {p} _ _ {_ _ _} hns hp_q1 ↦
      (M s).norm_schurJet_le_of_dvd_q₁_asymmetric h_vac (h_prim s p)
        (h_in.markedSections s p 1 one_ne_zero) hp_q1
        (h_in.splitWild_rows s p hns hp_q1))

/-- **由两个非水平几何供货（固定边缘有限射流非水平像 + 全数据 H1 局部形式模界）在同一
ThetaModel 上兑现 ERH.LowerWitness（h_vac 由无条件的 hasIntegralVacuum 提供，零额外假设）：**
直接调用 ERH.lowerWitness_of_fiveRegime_thetaModel（BoundAttained.lean）于 D.periodProfile
（零 P.jetScale、零 h_scale_ge），并用 norm_iota_vacuumScale_div_thetaModel_a_eq_one 自动
兑现 h_vac_unit。 -/
theorem lowerWitness_of_thetaModel_geometricSuppliers
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (TM : ∀ (P : Parameters k) (s : ℕ), ERH.ThetaModel P s)
    (h_prim_rat : ∀ (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (TM P s).F_vac 0)‖ = 1)
    (h_prim_sec : ∀ (P : Parameters k) (s : ℕ),
      ERH.GeometricSuppliers.IsPrimitiveSection (TM P s))
    (hFJ : ∀ P : Parameters k, ERH.GeometricSuppliers.FixedMarginalFiniteJetImageOffLevel (TM P))
    (hH1 : ∀ P : Parameters k, ERH.GeometricSuppliers.AllDataH1LocalFormalModuleBound (TM P)) :
    ERH.LowerWitness (fun P : Parameters k ↦ ERH.ThetaModel.sourceProfile (TM P)) :=
  ERH.lowerWitness_of_fiveRegime_thetaModel k TM
    (fun P s p _ _ ↦ norm_iota_vacuumScale_div_thetaModel_a_eq_one (TM P s) (h_prim_rat P s) p)
    h_prim_sec
    (fun P ↦ ERH.GeometricSuppliers.fixedMarginalFiniteJetImage_of_offLevel (hFJ P))
    hH1

/-- **条件版基础端点装配 ERH.main_of_thetaModel（h_vac 无条件、零 hDR、不重述字段）：**
在单一原生源剖面 S P := ERH.ThetaModel.sourceProfile (TM P)（阶段 (TM P s).s_upper）上，
经 ERH.main_of_brumerStark 应用 ERH.main（无第二条路径）。 -/
theorem main_of_thetaModel
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (TM : ∀ (P : Parameters k) (s : ℕ), ERH.ThetaModel P s)
    (h_prim : ∀ (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (TM P s).F_vac 0)‖ = 1)
    (h_div_in : ∀ (P : Parameters k), ThetaModelEndpointDivisibilityInputs P (TM P))
    (h_conj : ∀ P : Parameters k, ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      ERH.HasOneSidedConjugateDatum P s (TM P s).s_upper)
    (hBS : ERH.IntegralBrumerStarkInput k)
    (h_prim_sec : ∀ (P : Parameters k) (s : ℕ),
      ERH.GeometricSuppliers.IsPrimitiveSection (TM P s))
    (hFJ : ∀ P : Parameters k, ERH.GeometricSuppliers.FixedMarginalFiniteJetImageOffLevel (TM P))
    (hH1 : ∀ P : Parameters k, ERH.GeometricSuppliers.AllDataH1LocalFormalModuleBound (TM P))
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k (normRayClassChar k χ) ρ ≠ 0 :=
  ERH.main_of_brumerStark k (fun P ↦ ERH.ThetaModel.sourceProfile (TM P))
    (fun P ↦ (h_div_in P).toDivisibility (TM P) (h_prim P))
    (fun P ↦ P.hasIntegralVacuum)
    h_conj
    hBS
    (lowerWitness_of_thetaModel_geometricSuppliers k TM h_prim h_prim_sec hFJ hH1)
    q χ hρ

/-! ## 唯一选定的条件端点 -/

/-- 若 M.v = 1，则用自身 K 延拓字段后仍等于 M。 -/
private lemma extendField_of_v_eq_one_self {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (hv : M.v = 1) :
    M.extendField_of_v_eq_one hv M.K le_rfl = M := by
  cases M
  dsimp only [ERH.ThetaModel.extendField_of_v_eq_one]
  congr 1
  exact hv.symm

/-- canonical 阶段整除性输入沿相同的 ThetaModel 族与异质相等的阶段数据传输。 -/
private lemma canonicalStageDivisibilityInputs_congr {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k}
    {M₁ M₂ : ∀ s : ℕ, ERH.ThetaModel P s} (hM : M₁ = M₂)
    {G₁ : ∀ s : ℕ, VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage P s (M₁ s).K}
    {G₂ : ∀ s : ℕ, VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage P s (M₂ s).K}
    (hG : HEq G₁ G₂)
    (h : ERH.DivisibilityAssembly.CanonicalStageDivisibilityInputs P M₁ G₁) :
    ERH.DivisibilityAssembly.CanonicalStageDivisibilityInputs P M₂ G₂ := by
  subst hM
  cases eq_of_heq hG
  exact h

/-- 由选定物理实现给出的源剖面族。 -/
private def physicalSourceProfile
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) : P.SourceProfile :=
  ERH.ThetaModel.sourceProfile (fun s ↦ (JointStageRealization.exists_physical P s).choose.model)

open CategoryTheory AlgebraicGeometry VacuumDescent VacuumDescent.CubicalFibreModel in
open scoped Classical nonZeroDivisors in
/-- 选定物理阶段的源剖面满足标准数据整除性。 -/
private theorem physical_hasStandardDataDivisibility
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) :
    P.HasStandardDataDivisibility (physicalSourceProfile k P) := by
  let R (s : ℕ) := (JointStageRealization.exists_physical P s).choose
  let TM (s : ℕ) : ERH.ThetaModel P s := (R s).model
  have h_eq :
      TM = fun s ↦ (TM s).extendField_of_v_eq_one (R s).v_eq_one (TM s).K le_rfl :=
    funext fun s ↦ (extendField_of_v_eq_one_self (TM s) (R s).v_eq_one).symm
  exact ERH.DivisibilityAssembly.hasStandardDataDivisibility_of_canonicalStage_ext
    TM (fun s ↦ (R s).v_eq_one) (fun s ↦ (TM s).K) (fun _ ↦ le_rfl)
    (fun s ↦ (R s).modelStage) (fun s ↦ (R s).hvac_modelStage)
    (canonicalStageDivisibilityInputs_congr h_eq HEq.rfl
      ⟨JointStageRealization.physicalDivisibilityStageData P,
        fun s _ ↦ ERH.DivisibilityAssembly.hasCanonicalAuxBasis_canonicalCMStageOver
          (R s).model.K (R s).le_modelK
          (ERH.AuxPrimeUnramifiedTorus.physical_hasCanonicalAuxBasis P s)⟩)

/-- 选定物理阶段的源剖面满足下界见证。 -/
private theorem physical_lowerWitness
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k] :
    ERH.LowerWitness (physicalSourceProfile k) :=
  lowerWitness_of_thetaModel_geometricSuppliers k
    (fun P s ↦ (JointStageRealization.exists_physical P s).choose.model)
    (fun P s p _ _ ↦ (JointStageRealization.exists_physical P s).choose.exists_unit_ratShift p)
    (fun P s ↦ (JointStageRealization.exists_physical P s).choose.isPrimitiveSection)
    (fun P ↦ ERH.GeometricSuppliers.fixedMarginalFiniteJetImageOffLevel_of_jointStageRealization_placewise
      (fun s ↦ (JointStageRealization.exists_physical P s).choose))
    ERH.GeometricSuppliers.physical_allDataH1LocalFormalModuleBound

open CategoryTheory AlgebraicGeometry VacuumDescent VacuumDescent.CubicalFibreModel in
open scoped Classical nonZeroDivisors in
/-- **唯一选定的条件端点（ERH.main_of_thetaModel_cubicalSections）：** 在整个仓库唯一的、
与 TM 无关的 canonical 物理阶段 ERH.canonicalCMStageOver 与 ERH.bottomCMModelFamily 上
应用 ERH.main_of_brumerStark：不需要万有的 TheoremOfTheCube，不需要阿基米德真空/阶段界
假设（s₀、U₀、h_vmean、hdeg 均不再需要），且 RawOneSidedCMThetaConjugation 非空。
全部模型取 R P s := (JointStageRealization.exists_physical P s).choose；工厂把其标记轴等同于
原始物理尺度、标量取 P.vacuumScale s。剩余假设只有 averaged height hAvg 与整 Brumer–Stark
输入 hBS（外加原字符模数 q、χ、ρ），即本证书的全部文献边界。五个输入的来源：
1. 整真空：New.Parameters.hasIntegralVacuum 对每个全实 k 零假设给出；canonical 阶段
   （ERH.canonicalCMStage / canonicalCMStageOver）无条件提供唯一的 PrincipalThetaModel、
   复 Uniformisation、realLattice 恒等式与 HasMarkedThetaPowers；exists_unit_ratShift 与
   isPrimitiveSection 给出 h_prim 与 IsPrimitiveSection；
2. 整除性：物理阶段的有限射影嵌入、整标记切向与好素数图读数由 physicalDivisibilityStageData
   提供，辅助基由 AuxPrimeUnramifiedTorus.physical_hasCanonicalAuxBasis 提供；
3. 共轭数据：ConjugateAssembly.eventually_hasOneSidedConjugateDatum_physical 用每个自同构
   的带符号框架与该族原点图的原始列给出，averaged height 是显式前提；
4. 奇类：ERH.IntegralBrumerStarkInput k 经 ERH.main_of_brumerStark（零 hDR，Deligne–Ribet
   已无条件证明）；
5. 下界见证：fixedMarginalFiniteJetImageOffLevel_of_jointStageRealization_placewise 对 R P s
   在每个素数处应用可提升切向分离，physical_allDataH1LocalFormalModuleBound 给出全素数 H1 界。 -/
theorem main_of_thetaModel_cubicalSections
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (hAvg : ∀ P : Parameters k, YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (hBS : ERH.IntegralBrumerStarkInput k)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k (normRayClassChar k χ) ρ ≠ 0 :=
  ERH.main_of_brumerStark k (physicalSourceProfile k)
    (physical_hasStandardDataDivisibility k) (fun P ↦ P.hasIntegralVacuum)
    (fun P ↦ ConjugateAssembly.eventually_hasOneSidedConjugateDatum_physical P (hAvg P))
    hBS (physical_lowerWitness k) q χ hρ

/-- 同一物理模型上的去极点平凡特征 zeta 端点，只剩 averaged height 与整 Brumer–Stark 输入。 -/
theorem dedekindZeta_ne_zero_of_thetaModel_cubicalSections
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (hAvg : ∀ P : Parameters k, YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (hBS : ERH.IntegralBrumerStarkInput k)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k (normRayClassChar k (1 : DirichletCharacter ℂ 1)) ρ ≠ 0 :=
  main_of_thetaModel_cubicalSections k hAvg hBS 1 1 hρ

/-- 由物理/cubical 端点供给一致符号归约所需的两条逐域非零输入；两条文献输入都需要对所有
全实域（包括归约选出的辅助域）成立。 -/
theorem uniformSign_of_thetaModel_cubicalSections
    (hAvg : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F), YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (hBS : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
      ERH.IntegralBrumerStarkInput F)
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {m : Ideal (RingOfIntegers k)} (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) (hχ : ERH.IsUniformSign χ)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k χ ρ ≠ 0 := by
  apply ERH.uniformSign
      (fun F _ _ _ _ hz ↦ dedekindZeta_ne_zero_of_thetaModel_cubicalSections F (hAvg F) (hBS F) hz)
      (fun F _ _ _ _ hz ↦ main_of_thetaModel_cubicalSections F (hAvg F) (hBS F) 4 ERH.chiFour hz)
      k hm χ hχ hρ

/-- **共尾选择模数的物理端点（ERH.main_of_thetaModel_cubicalSections_cofinal）：** 把
ERH.main_of_cofinal_brumerStark（SelectedBrumerStarkFamilies.lean）接到与唯一选定端点完全
相同的物理实现（R P s := (JointStageRealization.exists_physical P s).choose、
physicalSourceProfile、physical_hasStandardDataDivisibility、P.hasIntegralVacuum、共轭数据、
physical_lowerWitness）上。与全参数 IntegralBrumerStarkInput 不同，二进局部消灭与奇素强
Brumer–Stark 只要求在辅助模数 P.q₀ 属于某个在 δ 之前选定的可除共尾族 Good 的参数处成立。
原字符模数 q、χ、ρ 与目标结论 entireRayHeckeL k (normRayClassChar k χ) ρ ≠ 0 原样保留；
hAvg 与有限层算术输入（Good、hBS₂、hSBS）仍为条件。 -/
theorem main_of_thetaModel_cubicalSections_cofinal
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (hAvg : ∀ P : Parameters k, YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (Good : ℕ → Prop)
    (hcofinal : ∀ q : ℕ, q ≠ 0 → ∃ q₀ : ℕ, 0 < q₀ ∧ q ∣ q₀ ∧ Good q₀)
    (hmod : ∀ q₀ : ℕ, Good q₀ → 18480 * discrRad k * abelianConductor k ∣ q₀)
    (hBS₂ : ∀ P : Parameters k, Good P.q₀ → ∀ s b : ℕ, ∀ [ThePrime 2],
      OddPart.LocalizedAnnihilationStatement 2 (P.E s) b)
    (hSBS : ∀ P : Parameters k, Good P.q₀ → ∀ (s ℓ : ℕ) [ThePrime ℓ], ℓ ≠ 2 → ∀ b : ℕ,
      OddPart.StrongBrumerStarkStatement ℓ (P.E s) b)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k (normRayClassChar k χ) ρ ≠ 0 :=
  ERH.main_of_cofinal_brumerStark k (physicalSourceProfile k)
    (physical_hasStandardDataDivisibility k) (fun P ↦ P.hasIntegralVacuum)
    (fun P ↦ ConjugateAssembly.eventually_hasOneSidedConjugateDatum_physical P (hAvg P))
    (physical_lowerWitness k) Good hcofinal hmod hBS₂ hSBS q χ hρ

/-- 共尾选择模数物理端点的去极点平凡特征 zeta 推论（同一物理模型，无需另行识别
Dedekind zeta）。 -/
theorem dedekindZeta_ne_zero_of_thetaModel_cubicalSections_cofinal
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (hAvg : ∀ P : Parameters k, YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (Good : ℕ → Prop)
    (hcofinal : ∀ q : ℕ, q ≠ 0 → ∃ q₀ : ℕ, 0 < q₀ ∧ q ∣ q₀ ∧ Good q₀)
    (hmod : ∀ q₀ : ℕ, Good q₀ → 18480 * discrRad k * abelianConductor k ∣ q₀)
    (hBS₂ : ∀ P : Parameters k, Good P.q₀ → ∀ s b : ℕ, ∀ [ThePrime 2],
      OddPart.LocalizedAnnihilationStatement 2 (P.E s) b)
    (hSBS : ∀ P : Parameters k, Good P.q₀ → ∀ (s ℓ : ℕ) [ThePrime ℓ], ℓ ≠ 2 → ∀ b : ℕ,
      OddPart.StrongBrumerStarkStatement ℓ (P.E s) b)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k (normRayClassChar k (1 : DirichletCharacter ℂ 1)) ρ ≠ 0 :=
  main_of_thetaModel_cubicalSections_cofinal k hAvg Good hcofinal hmod hBS₂ hSBS 1 1 hρ

/-- 共尾选择模数物理端点的一致符号射线类 L-函数推论：需要对 ERH.uniformSign 选出的每个
全实域 F 给出 averaged height 与共尾模数 Brumer–Stark 输入。 -/
theorem uniformSign_of_thetaModel_cubicalSections_cofinal
    (hAvg : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F), YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (Good : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F], ℕ → Prop)
    (hcofinal : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (q : ℕ), q ≠ 0 → ∃ q₀ : ℕ, 0 < q₀ ∧ q ∣ q₀ ∧ Good F q₀)
    (hmod : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (q₀ : ℕ), Good F q₀ → 18480 * discrRad F * abelianConductor F ∣ q₀)
    (hBS₂ : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F), Good F P.q₀ → ∀ s b : ℕ, ∀ [ThePrime 2],
      OddPart.LocalizedAnnihilationStatement 2 (P.E s) b)
    (hSBS : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F), Good F P.q₀ → ∀ (s ℓ : ℕ) [ThePrime ℓ], ℓ ≠ 2 → ∀ b : ℕ,
      OddPart.StrongBrumerStarkStatement ℓ (P.E s) b)
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {m : Ideal (RingOfIntegers k)} (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) (hχ : ERH.IsUniformSign χ)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k χ ρ ≠ 0 := by
  apply ERH.uniformSign
      (fun F _ _ _ _ hz ↦ dedekindZeta_ne_zero_of_thetaModel_cubicalSections_cofinal F (hAvg F)
        (Good F) (hcofinal F) (hmod F) (hBS₂ F) (hSBS F) hz)
      (fun F _ _ _ _ hz ↦ main_of_thetaModel_cubicalSections_cofinal F (hAvg F)
        (Good F) (hcofinal F) (hmod F) (hBS₂ F) (hSBS F) 4 ERH.chiFour hz)
      k hm χ hχ hρ

/-- **由 ERH.ThetaModel 的条件一致符号 Hecke L-函数 ERH（h_vac 无条件）：** 把
ERH.uniformSign_of_brumerStark（BlockOddClasses.lean）接到与 ERH.main_of_thetaModel 相同的
theta-model 消费者上，覆盖所有全实域 F。 -/
theorem uniformSign_of_thetaModel
    (TM : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F) (s : ℕ), ERH.ThetaModel P s)
    (h_prim : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F) (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (TM F P s).F_vac 0)‖ = 1)
    (h_div_in : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F), ThetaModelEndpointDivisibilityInputs P (TM F P))
    (h_conj : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F), ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
        ERH.HasOneSidedConjugateDatum P s (TM F P s).s_upper)
    (hBS : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
      ERH.IntegralBrumerStarkInput F)
    (h_prim_sec : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F) (s : ℕ), ERH.GeometricSuppliers.IsPrimitiveSection (TM F P s))
    (hFJ : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F), ERH.GeometricSuppliers.FixedMarginalFiniteJetImageOffLevel (TM F P))
    (hH1 : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F), ERH.GeometricSuppliers.AllDataH1LocalFormalModuleBound (TM F P))
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {m : Ideal (RingOfIntegers k)} (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) (hχ : ERH.IsUniformSign χ)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k χ ρ ≠ 0 :=
  ERH.uniformSign_of_brumerStark
    (fun F _ _ _ P ↦ ERH.ThetaModel.sourceProfile (TM F P))
    (fun F _ _ _ P ↦ (h_div_in F P).toDivisibility (TM F P) (h_prim F P))
    (fun _ _ _ _ P ↦ P.hasIntegralVacuum)
    h_conj
    hBS
    (fun F _ _ _ ↦ lowerWitness_of_thetaModel_geometricSuppliers F (TM F)
      (h_prim F) (h_prim_sec F) (hFJ F) (hH1 F))
    k hm χ hχ hρ

/-! ## 经无条件 New.Parameters.thetaModel_rat 的 k = ℚ 实例 -/

/-- **k = ℚ 上 P.HasIntegralVacuum 的无条件兑现**（现已是所有全实 k 无条件定理
New.Parameters.hasIntegralVacuum 的直接特例）： -/
theorem hasIntegralVacuum_rat_of_thetaModel (P : Parameters ℚ) : P.HasIntegralVacuum :=
  P.hasIntegralVacuum

/-- **在无条件 New.Parameters.thetaModel_rat 上的直接 k = ℚ 实例，经所有一般 k 消费者
（零 TM、h_prim、hs、hv、hU、hX、h_cm_bounds、ha、hDR）：** -/
theorem main_of_thetaModel_rat
    (hBS : ERH.IntegralBrumerStarkInput ℚ)
    (hFJ : ∀ P : Parameters ℚ,
      ERH.GeometricSuppliers.FixedMarginalFiniteJetImageOffLevel P.thetaModel_rat)
    (hH1 : ∀ P : Parameters ℚ,
      ERH.GeometricSuppliers.AllDataH1LocalFormalModuleBound P.thetaModel_rat)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL ℚ (normRayClassChar ℚ χ) ρ ≠ 0 := by
  refine ERH.main_of_brumerStark ℚ
    (fun P ↦ ERH.ThetaModel.sourceProfile P.thetaModel_rat)
    (fun P ↦ ?_) (fun P ↦ P.hasIntegralVacuum)
    (fun P ↦ ⟨0, fun s _ ↦ ERH.ConjugateDatum.hasOneSidedConjugateDatum_rat P s⟩)
    hBS
    (lowerWitness_of_thetaModel_geometricSuppliers ℚ (fun P ↦ P.thetaModel_rat)
      (fun P ↦ P.thetaModel_rat_primitive)
      (fun P s ↦ ERH.GeometricSuppliers.isPrimitiveSection_of_v_eq_one (P.thetaModel_rat_v s))
      hFJ hH1)
    q χ hρ
  exact New.Parameters.hasStandardDataDivisibility_of_thetaModel P.thetaModel_rat P.hasIntegralVacuum
    P.thetaModel_rat_primitive P.hasStandardDataIntegrality_rat
    (fun s p _ _ hns hp_q1 hp_d ↦ by
      obtain ⟨hU_le, hb⟩ := ERH.hasCMCartierBounds_rat P s (P.thetaModel_rat s)
        (P.thetaModel_rat_U s) (P.thetaModel_rat_X s) p hns hp_q1 hp_d
      refine ⟨hU_le, (exists_cmFieldPatternInputs_iff_offCharacter _ _ _ _ _ ?_ _).mpr hb⟩
      rw [MvPowerSeries.constantCoeff_map, constantCoeff_thetaModelNormU, map_one])
    (fun {s} _ _ _ _ _ _ _ _ _ hu ↦
      (ERH.auxPrimeRankOneForm_rat P s (P.thetaModel_rat s) (P.thetaModel_rat_a s)).weightedSchur_at_d
        P.hasIntegralVacuum (P.thetaModel_rat_primitive s P.d) hu)
    (fun {s} {_ _} _ _ _ _ {p} hp _ {_ _ _} hns hdvd ↦
      (hns ((P.splitsCompletely_F_iff hp.out).2
        ⟨New.splitsCompletely_rat hp.out, fun _ hq ↦ P.quadChar_eq_one_of_dvd hp.out hdvd hq⟩)).elim)

end ERH

end
