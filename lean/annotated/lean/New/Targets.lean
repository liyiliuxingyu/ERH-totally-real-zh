import Lib.Analytic.QuadRayChar
import Lib.GaloisRep.Main.AttachedRepresentations
import Lib.GaloisRep.Main.SelmerModules
import Lib.General.NumberTheory.CoefficientRings
import Lib.General.NumberTheory.TotallyRealBase
import New.Derivatives.Field.PrimeDecomposition
import New.Reduction.Data.FieldsAndPlaces

/-!
# ERH 推广的内部开放目标（Roadmap §10）

**作用**：本文件在 namespace ERH 中集中定义证明链上各类"开放目标"的命名 Prop
（Target1/2/3/5 及其辅助定义）。它们不是论文陈述的定理，而是把主链中尚未无条件证明的
算术输入显式命名，以便上游模块把它们作为假设消费（从不使用 sorry 或 axiom），并使
k = ℚ 时的全部目标可以被无条件兑现。

**在证明链中的位置**：这些 Prop 被 New/Congruences/FirstOrder/TrianglePrimes.lean、
New/Congruences/FitTwistsExist.lean、New/Reduction/Zeros/PrimeError.lean 等模块消费，并经
OddClasses → BlockOddClasses → OneSidedBound → EndpointInputs 进入仓库根目录 main.lean 的
依赖闭包；另有 New/Reduction/Zeros/HeckeThetaFold.lean 等把 Target 1 无条件化。当前状态：
Target 1、Target 3、Target 5（三条款）已对每个全实域 k 无条件证明；Target 2 在 k = ℚ 无条件、
一般 k 上已归约到唯一引用的整 Brumer–Stark 输入（ERH.IntegralBrumerStarkInput k，即
Dasgupta–Kakde–Silliman–Wang Thm 1.1 与 Dasgupta–Kakde Thm 1.3 的打包）加无条件已证的
Deligne–Ribet；Target 4、Target 6 已无条件消解且无消费者，其死 Prop 定义已删除。

**对应论文**：这些目标对应论文主链中的中间输入，而非论文定理本身：Target 1 对应论文 §5 中
"选择二次特征/参数 δ"（引理 lem:aux-twist-count 及 §5.7 定理 thm:technical-endpoint 的证明）；
Target 2 对应论文 §2.2 的 Brumer–Stark 文献输入（现归约为 ERH.IntegralBrumerStarkInput）；
Target 3 对应论文 §5 中用于零点检测/计数集的输入；Target 5 对应论文 §4（局部分形式群、
分歧素数）与 §5 的局部输入。论文附录 A 说明证书只用三条文献公理；本文件中未被无条件证明的
目标在形式上恰好归约到这三条（Target 2）或已消解。

**主要声明**：Target1_choice_of_d、Target2_oddClasses、Target2_oddClasses_block、
FixedFieldTorsionInput、fixedFieldTorsionExplicitBound、Target3_detectingSet、
Target5_ramifiedPrimes（_sign/_unit/_crystalline）以及辅助指数 cyclotomicTermExp、
cyclotomicDenomExp、stabilizerExp。
-/

noncomputable section

namespace ERH

/-! ## Target 1：d 的选择（prob:d，Roadmap §10.1） -/

/-- Target 1（prob:d，Roadmap §10.1，内在 CM 宿主 F = k(√−δ)）：对全实数域 k，设 q ≥ 1 被
8 * rad(d_k) * f(k^ab) 整除，δ₀ : 𝓞 k 全正且 (8 : 𝓞 k) ∣ δ₀ + 1、IsCoprime δ₀ (q : 𝓞 k)
（例如 16 ∣ q 时取 δ₀ = q/2 − 1，与 New.Parameters k 一致），再设 ρ₀ ∈ ℂ 满足
1/2 < Re ρ₀ < 1。则存在全正 δ : 𝓞 k 使得：
1. (δ) 是 𝓞 k 的一阶素理想且在 ℚ 上非分歧：
   (Ideal.span {δ}).absNorm.Prime 且 (absNorm : ℤ) 不整除 NumberField.discr k
   （对应 New.Parameters.norm_δ_prime，并提供 F = k(√−δ) 上的完整花环积符号群
   C₂ⁿ ⋊ Gal(k̃/ℚ)）；
2. (q : 𝓞 k) ∣ δ − δ₀（保持 New.Parameters.q₀_dvd_and_not_dvd，并使 F/k 在 q 的每个素因子
   处分裂，包括所有二进素因子与 k 中所有分歧素数）；
3. (A) 对每个实数 x ∈ [Re ρ₀, 1)，内在二次赫克扭
   New.entireRayHeckeL k (RayOperations.mul (normRayClassChar k ξ) η_δ) 的总零点阶不超过
   未扭的总零点阶；
4. (B) 对每个 ξ : DirichletCharacter ℂ q，上述扭 L-函数在 ρ₀ 处非零。
k = ℚ 的情形已在树内由 Lib/Analytic/QuadraticTwist.lean 的二次扭非零引理直接证明
（取 δ = d : 𝓞 ℚ，此时 quadRayClassChar 退化为二次特征、entireRayHeckeL 化为普通 L-函数）。
内部设计文档/线程编号从略。 -/
def Target1_choice_of_d (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k] :
    Prop :=
  ∀ (q : ℕ) [NeZero q] (hq : 8 * New.discrRad k * New.abelianConductor k ∣ q),
  ∀ {δ₀ : NumberField.RingOfIntegers k},
    (∀ ψ : k →+* ℂ, 0 < (ψ (δ₀ : k)).re) →
    ∀ (hδ₀_8 : (8 : NumberField.RingOfIntegers k) ∣ δ₀ + 1),
    IsCoprime δ₀ (q : NumberField.RingOfIntegers k) →
  ∀ {ρ₀ : ℂ}, 1 / 2 < ρ₀.re → ρ₀.re < 1 →
    ∃ (δ : NumberField.RingOfIntegers k)
      (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re)
      (hδ_cong : (q : NumberField.RingOfIntegers k) ∣ δ - δ₀),
      (Ideal.span {δ}).absNorm.Prime ∧
      ¬((Ideal.span {δ}).absNorm : ℤ) ∣ NumberField.discr k ∧
      let h8q : 8 ∣ q :=
        ((dvd_mul_right 8 (New.discrRad k)).trans (dvd_mul_right _ (New.abelianConductor k))).trans
          hq
      let η := New.quadRayClassChar k hδ_pos (New.four_dvd_one_add_of_cong h8q hδ₀_8 hδ_cong)
      (∀ x : ℝ, ρ₀.re ≤ x → x < 1 →
        ∑ ξ : DirichletCharacter ℂ q,
            analyticOrderNatAt
              (New.entireRayHeckeL k (DedekindZetaZeroFree.LargeSieve.RayOperations.mul
                (New.normRayClassChar k ξ) η)) (x : ℂ) ≤
          ∑ ξ : DirichletCharacter ℂ q,
            analyticOrderNatAt (New.entireRayHeckeL k (New.normRayClassChar k ξ)) (x : ℂ)) ∧
      ∀ ξ : DirichletCharacter ℂ q,
        New.entireRayHeckeL k (DedekindZetaZeroFree.LargeSieve.RayOperations.mul
          (New.normRayClassChar k ξ) η) ρ₀ ≠ 0

/-! ## Target 2：奇类（prob:odd，Roadmap §10.2） -/

/-- Target 2（prob:odd，Roadmap §10.2）：对全实数域 k，存在仅依赖 k 的指数 C，使得对每个
P : New.Parameters k、水平 s 与权截断 t'，存在非零整数 X，满足
Real.log X ≤ ((P.q₁ s * P.d + t' + 3 : ℕ) : ℝ) ^ C，且对每个素数 ℓ 与充分大的 ℓ 进系数环
O : New.CoeffRing ℓ，所有 e < t' 与 ν : ℕ 有
Module.length O (New.Selmer.shaOdd ℓ (P.E s) O e ν) ≤ IsDiscreteValuationRing.addVal O X。
相对 Roadmap 文字的两处有意偏差：(1) 大小界用 P.q₁ s * P.d + t' + 3 的多项式形式而非 D.x，
以保持 New.Targets 严格位于 New.Reduction.Data.AdmissibleData 之下（避免 import 循环）；
(2) 系数环在 ∀ᶠ O in Filter.atTop 的意义下量化而非全部 PadicIntegerRing，这是
New/Congruences/ 所消费的接口，且 k = ℚ 时（C = 28）由既有的 shaOdd 长度界直接成立。 -/
def Target2_oddClasses (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k] : Prop :=
  ∃ C : ℕ, ∀ (P : New.Parameters k) (s t' : ℕ),
    ∃ X : ℕ, X ≠ 0 ∧
      Real.log X ≤ ((P.q₁ s * P.d + t' + 3 : ℕ) : ℝ) ^ C ∧
      ∀ (ℓ : ℕ) [New.ThePrime ℓ], ∀ᶠ O : New.CoeffRing ℓ in Filter.atTop,
        ∀ e < t', ∀ ν : ℕ,
          Module.length O (New.Selmer.shaOdd ℓ (P.E s) O e ν) ≤
            IsDiscreteValuationRing.addVal O X

/-- 固定域 2-初等 K-理论挠的显式上界（内部 PR #1401，Roadmap §10.10）：对次数 d = [F : ℚ]、
判别式绝对值 discAbs = |disc F|、整数 n ≥ 2，令 N = 2n+1、D = d N (N+1) / 2、
P = N^(3N²d²) · d^(5N³d⁴) · discAbs^(9N³d³)（Bayer-Fluckiger–Emery–Houriet 推论 5.2），
B = 3^(dN²) · (P+1)^(2D+2)（无挠 3 级子群 Γ(3) ≤ GL_N(𝓞 F)），则本函数返回
B log₂ B + d N² log₂ 3 + ⌈(n−1)/2⌉ + 3。 -/
def fixedFieldTorsionExplicitBound (d discAbs n : ℕ) : ℝ :=
  let N : ℕ := 2 * n + 1
  let D : ℕ := d * N * (N + 1) / 2
  let P : ℕ :=
    N ^ (3 * N ^ 2 * d ^ 2) * d ^ (5 * N ^ 3 * d ^ 4) * discAbs ^ (9 * N ^ 3 * d ^ 3)
  let B : ℕ := 3 ^ (d * N ^ 2) * (P + 1) ^ (2 * D + 2)
  (B : ℝ) * (Real.log (B : ℝ) / Real.log 2) +
    ((d * N ^ 2 : ℕ) : ℝ) * (Real.log 3 / Real.log 2) +
    ((n / 2 : ℕ) : ℝ) + 3

/-- **固定域 K-理论 2-初等挠的书面输入（内部 PR #1401，Roadmap §10.10）：** 对固定数域
F ≠ ℚ（1 < [F : ℚ]），给定 v₂(exp K_n(𝓞 F){2}) 的二元指数赋值 v₂ExpKTors n，存在仅依赖 F
的常数 C_F > 0，使 v₂ExpKTors n ≤ exp(C_F · n^5) 对所有 n ≥ 2 成立。
论文证明思路：Bayer-Fluckiger–Emery–Houriet（推论 5.2、定理 2.2）、van der Kallen 的整同调
稳定性（N = 2n+1 时的定理 4.11）与 Mathew 的定量 Hurewicz 核界（定理 6.3），经本文件的
fixedFieldTorsionExplicitBound 在 New/Reduction/BlockOddClasses.lean 中形式化。 -/
def FixedFieldTorsionInput (F : Type) [Field F] [NumberField F] (v₂ExpKTors : ℕ → ℕ) : Prop :=
  1 < Module.finrank ℚ F →
    ∃ C_F : ℝ, 0 < C_F ∧ ∀ n : ℕ, 2 ≤ n →
      (v₂ExpKTors n : ℝ) ≤ Real.exp (C_F * (n : ℝ) ^ 5)

/-- **奇类输入的分块形式（内部 PR #1401，Roadmap §10.10）：** 对全实数域 k 与每个
P : New.Parameters k，存在 c > 0，使得对任意大的 M 存在对数块 [U, V]（M ≤ U、M·U ≤ V，
故 U → ∞、V/U → ∞），在块上每个满足 log x ∈ [U,V] 且落在数据窗口
P.q₁ s * P.d + t' + 3 ≤ x^13 的尺度 x 与每对 (s, t')，都存在非零整数 X，其
log X ≤ exp(exp(c · √(log x · log(log x))))，并对每个素数 ℓ、充分大的 O : New.CoeffRing ℓ、
所有 e < t'、ν 有 Module.length O (New.Selmer.shaOdd ℓ (P.E s) O e ν) ≤ addVal O X。
本陈述严格弱于全尺度 Target2_oddClasses，由 FixedFieldTorsionInput 经超度量分块鸽笼引理
（target2_oddClasses_block_of_fixedFieldTorsion）得到，并被 BlockOddClasses 中的块素余
消费者与 Gaussian 块-Landau 端点直接消费（不经过 Target2_oddClasses）。 -/
def Target2_oddClasses_block (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : Prop :=
  ∀ (P : New.Parameters k),
    ∃ c : ℝ, 0 < c ∧
      ∀ M : ℝ, ∃ U V : ℝ, M ≤ U ∧ M * U ≤ V ∧
        ∀ (x s t' : ℕ), U ≤ Real.log x → Real.log x ≤ V →
          ((P.q₁ s * P.d + t' + 3 : ℕ) : ℝ) ≤ (x : ℝ) ^ 13 →
          ∃ X : ℕ, X ≠ 0 ∧
            Real.log X ≤
              Real.exp (Real.exp (c * Real.sqrt (Real.log x * Real.log (Real.log x)))) ∧
            ∀ (ℓ : ℕ) [New.ThePrime ℓ], ∀ᶠ O : New.CoeffRing ℓ in Filter.atTop,
              ∀ e < t', ∀ ν : ℕ,
                Module.length O (New.Selmer.shaOdd ℓ (P.E s) O e ν) ≤
                  IsDiscreteValuationRing.addVal O X

/-! ## Target 3：检测集（prob:detect，Roadmap §10.3） -/

/-- Target 3（prob:detect，Roadmap §10.3）：对全实数域 k，存在仅依赖 k 的指数 C，使得对每个
P : New.Parameters k、水平 s、素数 ℓ 与模 ker (New.cyclotomicChar New.Ω ℓ) 的拓扑生成元
g₀ : Gal(New.Ω / P.E s)，存在有限检测集 D : Finset Gal(New.Ω / P.E s)，满足：
1. D 中每个元素的 ℓ 进分圆特征平凡；
2. 当 [P.E s : ℚ] ≤ y、rootDiscr (P.E s) ≤ y 且 ℓ ≤ y² 时，D.card ≤ y^C；
3. 对每个 ℓ 进系数环 O、模 ℓ^ν 与扭 e，Selmer 模
   New.selmerModule (New.Selmer.tateTwist ℓ (P.E s) O e) (New.placesDividing (P.E s) ℓ)
   ∅ (New.QuotSpan (ℓ ^ ν : O)) 中在 g₀ 与 D 上同时消失的局部常值上链 z 必为零。
相对 Roadmap 文字的两处有意偏差：(1) 对拓扑生成元 g₀ 量化并加入消失假设 z g₀ = 0（与 Team E
报告的形式一致，是 TrianglePrimes 中 exists_isPrimeTriangle 所消费的精确形式；数学上仅靠
ker (cyclotomicChar Ω ℓ) 的子集无法检测透过该特征分解的上链）；(2) 大小界改用
finrank/rootDiscr/ℓ ≤ y² 陈述，保持 New.Targets 严格位于 AdmissibleData 之下（避免 import
循环）；对容许数据 D 取 y = D.x^13 即得 D.card ≤ D.x^(13C)。
树内已无条件证明（k = ℚ 及所有全实 k，C = 20）：New.OddPart.exists_detecting_points_mem_ker。 -/
def Target3_detectingSet (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : Prop :=
  ∃ C : ℕ, ∀ (P : New.Parameters k) (s : ℕ) (ℓ : ℕ) [New.ThePrime ℓ]
    (g₀ : Gal(New.Ω / P.E s)),
    (New.cyclotomicChar New.Ω ℓ).IsGeneratorModKer g₀ →
    ∃ D : Finset Gal(New.Ω / P.E s),
      (∀ g ∈ D, New.cyclotomicChar New.Ω ℓ g = 1) ∧
      (∀ y : ℕ, Module.finrank ℚ (P.E s) ≤ y → NumberField.rootDiscr (P.E s) ≤ y →
        ℓ ≤ y ^ 2 → D.card ≤ y ^ C) ∧
      ∀ {O : Type} [CommRing O] [New.PadicIntegerRing O ℓ] {ν e : ℕ},
        ∀ z ∈ New.selmerModule (New.Selmer.tateTwist ℓ (P.E s) O e)
          (New.placesDividing (P.E s) ℓ) ∅ (New.QuotSpan (ℓ ^ ν : O)),
          z g₀ = 0 → (∀ g ∈ D, z g = 0) → z = 0

/-! ## Target 5：k 中分歧的素数（prob:ram，Roadmap §10.5） -/

/-- Target 5(a)（prob:ram(a)，Roadmap §10.5）：设 ℓ 是 d_k 的素因子。
1.（b-字母上的常量 CM 符号）对每个 P : New.Parameters k、水平 s、位于 P.basePlace 行且类为
   −1 mod P.q₀ 的 b-位点集 bPlaces，以及 ℓ 进嵌入 e : P.E s →+* PadicAlgCl ℓ，
   σ(g) = ιℓ⁻¹ ∘ g⁻¹ ∘ e 的 CM 符号在所有复嵌入位于 bPlaces 上方的 g : Gp ℓ 上为常量；
2.（P.basePlace 行内沿 c ↦ ℓc 的稀疏性）对每个 P 与 Behrend 尺度参数 (s, n, L, W)（如
   New.Parameters.exists_isSparse），存在 bPlaces : Finset (P.Φ s)，位于 row(P.basePlace)、
   类 −1 mod P.q₀、基数至少 New.towerDeg s / W^6，且对每个满足 ℓ ≤ L 的 ℓ ∣ d_k 沿 c ↦ ℓc
   稀疏（从而 [grh, §9.4] 的稀疏厚字母界适用）。
k = ℚ 时第 1 条空成立；两条均已由树内定理无条件化（见模块导读中的状态说明）。 -/
def Target5_ramifiedPrimes_sign (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : Prop :=
  (∀ (P : New.Parameters k) (s : ℕ) (bPlaces : Finset (P.Φ s)),
    (∀ τ ∈ bPlaces, P.placeRow s τ = P.basePlace) →
    (∀ τ ∈ bPlaces, P.placeClass (P.q₀.dvd_mul_right (New.towerDeg s)) τ = -1) →
    ∀ (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ],
      (ℓ : ℤ) ∣ NumberField.discr k →
      ∀ (e : P.E s →+* PadicAlgCl ℓ) (g g' : New.Gp ℓ),
        let emb (γ : New.Gp ℓ) : P.E s →+* ℂ :=
          New.ιℓ.symm.toRingHom.comp (γ⁻¹.toRingHom.comp (α := P.E s) e)
        NumberField.InfinitePlace.mk (emb g) ∈ bPlaces →
        NumberField.InfinitePlace.mk (emb g') ∈ bPlaces →
        (emb g = New.PlaceEmbedding.Φ (NumberField.InfinitePlace.mk (emb g)) ↔
          emb g' = New.PlaceEmbedding.Φ (NumberField.InfinitePlace.mk (emb g')))) ∧
  (∀ (P : New.Parameters k) (s n L : ℕ) (W : ℝ),
    0 < n → 1 ≤ W → W ≤ (2 : ℝ) ^ s → (2 : ℝ) ^ s ≤ W ^ n →
    ((2 * New.l₀ s : ℕ) : ℝ) ^ n ≤ W →
    (3 * New.l₀ s * n * 2 ^ n : ℝ) ≤ W ^ 3 →
    2 * New.l₀ s * (L + 1) < 2 ^ s →
    ∃ bPlaces : Finset (P.Φ s),
      (∀ τ ∈ bPlaces, P.placeRow s τ = P.basePlace) ∧
      (∀ τ ∈ bPlaces, P.placeClass (P.q₀.dvd_mul_right (New.towerDeg s)) τ = -1) ∧
      (New.towerDeg s : ℝ) ≤ bPlaces.card * W ^ 6 ∧
      ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ NumberField.discr k → ℓ ≤ L →
        ∀ i j : ℕ, 0 < i → i < j → j < New.l₀ s →
          let hm : ordCompl[ℓ] (P.q₁ s) ∣ P.q₁ s := Nat.ordCompl_dvd (P.q₁ s) ℓ
          ¬∃ σ ∈ bPlaces, ∃ τ ∈ bPlaces, ∃ ρ ∈ bPlaces, ∃ ε ε' : ℤˣ,
            (ZMod.unitsMap hm (P.placeCoord s τ / P.placeCoord s σ)).val = (ε : ℤ) * ℓ ^ i ∧
            (ZMod.unitsMap hm (P.placeCoord s ρ / P.placeCoord s σ)).val = (ε' : ℤ) * ℓ ^ j)

/-- χ_ℓ(γ)^a − 1（a ≥ 1）的精确 ℓ 进赋值指数，其中 γ 为同时分圆生成元：
* 若 ℓ ∣ q：padicValNat ℓ q + padicValNat ℓ a；
* 若 ℓ ∤ q：当 ℓ − 1 ∣ a 时为 1 + padicValNat ℓ a，否则为 0。 -/
def cyclotomicTermExp (q a ℓ : ℕ) : ℕ :=
  if ℓ ∣ q then padicValNat ℓ q + padicValNat ℓ a
  else if ℓ - 1 ∣ a then 1 + padicValNat ℓ a else 0

/-- 分圆导子 q（4 ∣ q）与权截断 t（L = t − 1）在素数 ℓ 处的精确分圆分母赋值指数 h_ℓ：
* 若 ℓ ∣ q：h_ℓ = padicValNat ℓ q + Nat.log ℓ (t−1)
  （ℓ ∣ q 处不可避免的正损失，包括所有 ℓ ∣ d_k，因为 discrRad k ∣ P.q₀ ∣ P.q₁ s）；
* 若 ℓ ∤ q：h_ℓ = max({0} ∪ {j ≥ 1 | (ℓ−1)·ℓ^(j−1) ≤ t−1})，等价于 ℓ ≤ t 时为
  1 + Nat.log ℓ ((t−1)/(ℓ−1))，否则为 0（故 t < ℓ 时恒为 0）。 -/
def cyclotomicDenomExp (q t ℓ : ℕ) : ℕ :=
  if ℓ ∣ q then padicValNat ℓ q + Nat.log ℓ (t - 1)
  else if ℓ ≤ t then 1 + Nat.log ℓ ((t - 1) / (ℓ - 1)) else 0

/-- 有限线性群稳定子 LCM S_R 的 ℓ 进赋值指数
v_ℓ(S_R) = ∑_{1 ≤ a ≤ R} cyclotomicTermExp q a ℓ：
* 若 ℓ ∣ q：R · padicValNat ℓ q + padicValNat ℓ (R.factorial)；
* 若 ℓ ∤ q：w + padicValNat ℓ w.factorial，其中 w = R / (ℓ − 1)。 -/
def stabilizerExp (q R ℓ : ℕ) : ℕ :=
  if ℓ ∣ q then R * padicValNat ℓ q + padicValNat ℓ R.factorial
  else R / (ℓ - 1) + padicValNat ℓ (R / (ℓ - 1)).factorial

/-- Target 5(b)（prob:ram(b)，内部设计文档 R8 条目 1）：对每个 P : New.Parameters k、水平 s
与权截断 t，存在单个伽罗瓦元素 γ : Gal(New.Ω / P.E s)，使得对每个素数 ℓ：
1. γ 在 Gal(New.Ω / P.E s) 上拓扑生成 New.cyclotomicChar New.Ω ℓ 的像（IsGeneratorModKer）；
2. 对每个 0 < a < t，(New.cyclotomicChar New.Ω ℓ γ ^ a).val − 1 在 ℤ_[ℓ] 中整除
   (ℓ : ℤ_[ℓ]) ^ cyclotomicDenomExp (P.q₁ s * P.d) t ℓ。
现状：本陈述已对每个全实域 k 在现有 New.Parameters k 上无条件证明
（ERH.target5_ramifiedPrimes_unit，New/Congruences/LocalLoss/Basic.lean）；main.lean 的
证明路径上 DenominatorBound.lean 已直接消费该无条件定理，为每个素数 ℓ 提供单个同时生成元
（ℓ > D.halfGap² 时 h = 0，一般 ℓ 时 h ≤ v_ℓ(D.chosenGroupOrder)），故当前 Parameters k 上
不需要任何开放的 Target 5 假设。更精细的 h_ℓ 与配套 R8 页只在加深的固定支撑导子范畴
（h_supp ≥ 4 / h_supp ≥ 15）才需要。内部设计文档编号从略。 -/
def Target5_ramifiedPrimes_unit (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : Prop :=
  ∀ (P : New.Parameters k) (s t : ℕ),
    ∃ γ : Gal(New.Ω / P.E s),
      ∀ (ℓ : ℕ) [New.ThePrime ℓ],
        (New.cyclotomicChar New.Ω ℓ).IsGeneratorModKer γ ∧
        ∀ a ∈ Set.Ioo 0 t,
          (New.cyclotomicChar New.Ω ℓ γ ^ a).val - 1 ∣
            (ℓ : ℤ_[ℓ]) ^ cyclotomicDenomExp (P.q₁ s * P.d) t ℓ

/-- Target 5(c)（prob:ram(c)，Roadmap §10.5）：对每个 ℓ ∣ d_k、每个 P : New.Parameters k、
水平 s、非空有限秩 n 以及 E_k = P.E s 上位于 ℓ 上方的位点 w，标准正定酉群上极（球面）水平
特征形式所附的伽罗瓦表示在 w 处满足 [grh, 附录 A] 意义下的弱局部-整体相容与晶体性
（New.GaloisRep.SphericalCompat）。
k = ℚ 时空成立；对任意全实 k，一旦 [New.WeilData (P.E s)] 可用（现已在
New/Derivatives/Field/WeilData.lean 无条件证明），New.GaloisRep.sphericalCompat_std 一行
即可给出（ERH.target5_ramifiedPrimes_crystalline，LocalLoss/Basic.lean）。 -/
def Target5_ramifiedPrimes_crystalline (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : Prop :=
  ∀ (P : New.Parameters k) (s : ℕ) (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ],
    (ℓ : ℤ) ∣ NumberField.discr k →
    ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (w : New.FinPlace (P.E s)),
      (ℓ : NumberField.RingOfIntegers (P.E s)) ∈ w.asIdeal →
      New.GaloisRep.SphericalCompat (ℓ := ℓ) (P.E s) n (Fintype.card n) w

/-- Target 5（prob:ram，Roadmap §10.5）：k 中分歧素数处的三条性质
（_sign、_unit（按内部 R8 修订）与 _crystalline）。 -/
def Target5_ramifiedPrimes (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : Prop :=
  Target5_ramifiedPrimes_sign k ∧
  Target5_ramifiedPrimes_unit k ∧
  Target5_ramifiedPrimes_crystalline k

end ERH
