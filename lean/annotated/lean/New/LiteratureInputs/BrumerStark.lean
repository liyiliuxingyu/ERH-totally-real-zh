import New.Congruences.FirstOrder.StrongBrumerStarkOfRayClass

/-!
# 文献输入的显式算术桥：派生特化（本文件不引入公理）

本文件引入**零条公理**。下面两个谓词是派生的层特化，**不是**印刷版定理的逐字陈述。
尤其注意：`RayClassFittingSpecialization` 在没有附带审计中记录的算术与群环字典时，
不能当作 DK Theorem 1.3 引用；已发表定理谈的是减号群环上实际射线类模的反线性对偶，
而本谓词用的是它的有限深度多项式呈现。`LayerUnitSpecialization` 省略了 DKSW
Theorem 1.1 的条件，并使用项目自造的解析类标号。

本文件的证明只隔离出「已经形式化好的那部分桥」。条件性项目必须让
「文献 → 特化」的义务保持可见（见论文 Appendix A §A.4）。

## 在证明链中的位置

- 上游：`New.Congruences.FirstOrder.StrongBrumerStarkOfRayClass`
  （`StrongBrumerStarkStatement.of_fitt_rayClass`）、`New.OddPart`
  （`localizedAnnihilation_of_brumerStark`）。
- 下游：`New.LiteratureInputs.BrumerStarkCofinal`、`New.LiteratureInputs.BrumerStarkStage`
  与 `New.LiteratureInputs.DasguptaKakde` 在这些派生谓词之上建立实际阶段的适配器。
- 论文对应：§4 命题 `prop:odd-length` 的输入组织（奇类与二进局部化湮灭），
  Appendix A §A.2 的「公理与派生谓词必须区分」一节。
-/


open New NumberField Polynomial New.OddPart

namespace ERH.LiteratureInputs

/-- 派生的奇素数射线类 Fitting 特化（显式的桥接义务，不是文献公理）。对奇素数
`ℓ`、CM 域 `E` 与深度 `b`：给定相对符号 `η`（`IsRelSymbol`）、光滑化素理想
`𝔮`、所选单位根/符号 `q₀`、解析系数 `z`（由 `classCoeff` 在 0 处的值给定）与
光滑化 Stickelberger 系数 `θ`（`θ p = z p - (𝔮.q)·z (p * q₀⁻¹)`），结论是：
对每个下界 `B₀` 存在深度 `B`，使 `θ` 的循环多项式（按 `g` 的阶 `m` 展开）落在
`(ℤ_ℓ)[X]` 上有限呈现模的多项式 Fitting 理想中，并模去 `X^m - 1`。
这正是「θ 湮灭该模」的算子形式。 -/
def RayClassFittingSpecialization (ℓ : ℕ) [New.ThePrime ℓ]
    (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (b : ℕ) : Prop :=
  -- 只考虑奇素数；η 是 ℓ 处的相对符号（IsRelSymbol）。
  ℓ ≠ 2 → ∀ η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ, IsRelSymbol ℓ E η →
  -- 光滑化素理想 𝔮 与「选定的素数」q₀（单位根部分 + 符号部分）。
      ∀ (𝔮 : FinPlace (maximalRealSubfield E)) (q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ),
        (((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b))) →
        (((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal) →
  -- 大剩余特征标条件：模 𝔮 的剩余特征标大于 [F:ℚ] + 1。
        (∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
          Module.finrank ℚ (maximalRealSubfield E) + 1 < r) →
  -- 𝔮 不在 ℓ 上方：ℓ 与光滑化素数互素。
      ∀ (h𝔮 : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal)
  -- z 是解析系数（部分 zeta 值）：由 classCoeff 在 s = 0 处的取值给定。
        (z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ), (∀ p, IsDirichletValue (classCoeff ℓ η b p) 0 (z p)) →
  -- θ 是光滑化 Stickelberger 系数：θ p = z p - (𝔮.q)·z (p * q₀⁻¹)。
      ∀ (θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ),
        (∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹)) →
  -- 剩余条件与有限深度：对每个下界 B₀ 存在深度 B，使循环多项式落在 Fitting 理想中。
      ∀ B₀ : ℕ, ∃ B, B₀ ≤ B ∧
        ∀ (g : Gal(New.Ω / E)) (m : ℕ), 0 < m →
          (∀ x : Gal(New.Ω / E), ∃ i : ℕ, (g ^ i)⁻¹ * x ∈ New.OddPart.layerKer ℓ E b) →
          (∀ i : ℕ, g ^ i ∈ New.OddPart.layerKer ℓ E b ↔ m ∣ i) →
          ∀ [Module.Finite (ℤ_[ℓ])[X]
            (Module.AEval' (rayClassDualMinusGal (O := ℤ_[ℓ]) (b := b) (B := B) h𝔮 g))],
          (∑ i : Fin m, C (((θ (layerClass ℓ E b (g ^ (i : ℕ)) false) -
              θ (layerClass ℓ E b (g ^ (i : ℕ)) true) : ℤ)) : ℤ_[ℓ]) * X ^ (i : ℕ) : (ℤ_[ℓ])[X]) ∈
            New.Selmer.fitt (ℤ_[ℓ])[X]
              (Module.AEval' (rayClassDualMinusGal (O := ℤ_[ℓ]) (b := b) (B := B) h𝔮 g)) ⊔
              Ideal.span {(X ^ m - 1 : (ℤ_[ℓ])[X])}

/-- 类域与有限呈现的桥已被证明：射线类 Fitting 特化直接推出
`New.OddPart.StrongBrumerStarkStatement ℓ E b`。 -/
theorem strongBrumerStark_of_rayClassFittingSpecialization
    {ℓ b : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω]
    (h : RayClassFittingSpecialization ℓ E b) :
    New.OddPart.StrongBrumerStarkStatement ℓ E b :=
  -- 类域与有限呈现的桥已在 `StrongBrumerStarkOfRayClass` 中证明，这里只是调用。
  New.OddPart.StrongBrumerStarkStatement.of_fitt_rayClass h

/-- 派生的二进单位/除子特化。仍需源字典，且比已发表的单位定理弱：
对每个参数 `P`、阶段 `s` 与深度 `b`，要求字面 `New.OddPart.BrumerStarkStatement 2`。 -/
def LayerUnitSpecialization (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : Prop :=
  ∀ (P : New.Parameters k) (s b : ℕ) [New.ThePrime 2],
    New.OddPart.BrumerStarkStatement 2 (P.E s) b

/-- 在实际 ERH 使用的域上取奇素数特化：对每个参数、阶段与奇素数 `ℓ`，
要求 `RayClassFittingSpecialization ℓ (P.E s) b`。 -/
def OddRayClassSpecializations (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : Prop :=
  ∀ (P : New.Parameters k) (s ℓ : ℕ) [New.ThePrime ℓ], ℓ ≠ 2 → ∀ b : ℕ,
    RayClassFittingSpecialization ℓ (P.E s) b

/-- 二进主除子 → 局部化湮灭的桥：由 `LayerUnitSpecialization` 得到
`ERH.DKSWAtTwoInput k`（§4 命题 `prop:odd-length` 在 ℓ = 2 处的输入）。 -/
theorem dkswAtTwoInput_of_layerUnitSpecialization
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (h : LayerUnitSpecialization k) : ERH.DKSWAtTwoInput k :=
  -- 对每个参数与阶段，把单位/除子陈述化成局部化湮灭陈述。
  fun P s b _ ↦ New.OddPart.localizedAnnihilation_of_brumerStark (h P s b)

/-- 奇素数射线类 → 端点的桥：由 `OddRayClassSpecializations` 得到
`ERH.DasguptaKakdeOddInput k`。 -/
theorem oddInput_of_rayClassSpecializations
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (h : OddRayClassSpecializations k) : ERH.DasguptaKakdeOddInput k :=
  -- 由射线类 Fitting 特化得到强 Brumer–Stark 陈述，即奇端点输入。
  fun P s ℓ _ hℓ b ↦ strongBrumerStark_of_rayClassFittingSpecialization (h P s ℓ hℓ b)

/-- 本定理**以显式命名的派生特化为条件**；它并不声称缺失的文献字典已被证明。
给定二进与奇素数的派生特化，得到 §4 所需的一体化算术输入
`ERH.IntegralBrumerStarkInput k`。 -/
theorem integralBrumerStarkInput_of_layer_specializations
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (h₂ : LayerUnitSpecialization k) (hodd : OddRayClassSpecializations k) :
    ERH.IntegralBrumerStarkInput k :=
  -- 合取：二进部分 h₂ 与奇素数部分 hodd。
  ⟨dkswAtTwoInput_of_layerUnitSpecialization h₂,
    oddInput_of_rayClassSpecializations hodd⟩

end ERH.LiteratureInputs
