import New.LiteratureInputs.LayerQuotient

/-! # 实际有界射线类对偶上的多项式 Fitting 传输

**作用**：本文件只假设群环 O[Cyc] 上的 Fitting 隶属；模、作用、生成元以及到多项式
呈现的转换都由本文件构造，不使用任何算术公理。具体地：定义循环生成元在 Γ 中的类
layerCyclicClass，证明其生成性与阶数，然后由群环上的 Fitting 隶属推出
Module.AEval' 上的 Fitting 隶属（模 X^m − 1）。

**在证明链中的位置**：上游是 LayerQuotient（有限分圆商与有界对偶的循环呈现）；
下游（import 闭包内）是 FullDualTensor。本定理是"有界射线类路径"的接口：把
Fitting 关系从群环搬到多项式呈现，正是 StrongBrumerStarkStatement 所需的形状。
本文件不声明公理。

**对应论文**：论文 §2.2（定理 thm:lit-dk 的 Fitting 比较）与附录 A.2。

**主要声明**：
* layerCyclicClass：分圆特征群 Γ 中由 g 给出的元素；
* layerCyclicClass_generates / layerCyclicClass_order：该元素的生成性与阶数；
* rayClassFitting_polynomial：群环 Fitting 隶属 ⇒ 多项式呈现 Fitting 隶属（模 X^m − 1）。
-/
noncomputable section
open New NumberField New.OddPart Polynomial
namespace ERHLiteratureInputs

variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E New.Ω] {O : Type} [CommRing O] {b B : ℕ}
  {𝔮 : FinPlace (maximalRealSubfield E)}
  (h𝔮 : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal)

local notation "Cyc" => MonoidHom.range (New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b))
local notation "N" => rayClassDualMinus ℓ E O b B ∅
  (layerPlacesAbove ℓ E b 𝔮)
  (empty_stable_twist b 1 true) (layerPlacesAbove_stable_twist b 1 true 𝔮)
local notation "M" => RayClassDualCyclicModule (O := O) (b := b) (B := B) h𝔮

/-- 分圆特征群 Γ 中由 g 诱导的元素（层循环类）。 -/
def layerCyclicClass (g : Gal(New.Ω / E)) : Cyc :=
  ⟨New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) g, g, rfl⟩

omit [NumberField E] [IsCMField E] in
/-- 若 g 在模 layerKer 的意义下生成 Gal(Ω/E)，则它在 Γ 中的像生成整个 Γ。 -/
theorem layerCyclicClass_generates (g : Gal(New.Ω / E))
    (hgen : ∀ x : Gal(New.Ω / E), ∃ i : ℕ, (g ^ i)⁻¹ * x ∈ layerKer ℓ E b) :
    ∀ x : Cyc, ∃ i : ℕ, x = layerCyclicClass (b := b) g ^ i := by
  rintro ⟨x, y, rfl⟩
  obtain ⟨i, hi⟩ := hgen y
  refine ⟨i, Subtype.ext ?_⟩
  change _ = _ ^ i
  change New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) ((g ^ i)⁻¹ * y) = 1 at hi
  rw [map_mul, map_inv, map_pow, inv_mul_eq_one] at hi
  exact hi.symm

omit [NumberField E] [IsCMField E] in
/-- g 在层核中的阶为 m，则 layerCyclicClass g 在 Γ 中的阶也是 m。 -/
theorem layerCyclicClass_order (g : Gal(New.Ω / E)) (m : ℕ)
    (hord : ∀ i : ℕ, g ^ i ∈ layerKer ℓ E b ↔ m ∣ i) :
    ∀ i : ℕ, layerCyclicClass (b := b) g ^ i = 1 ↔ m ∣ i := by
  intro i
  rw [← hord i]
  change _ ↔ New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) (g ^ i) = 1
  rw [map_pow]
  exact Subtype.ext_iff

/-- 群环上的 Fitting 隶属沿 X ↦ layerCyclicClass g 转移到多项式呈现上（模 X^m − 1）。 -/
theorem rayClassFitting_polynomial
    (g : Gal(New.Ω / E)) (m : ℕ) (hm : 0 < m)
    (hgen : ∀ x : Gal(New.Ω / E), ∃ i : ℕ, (g ^ i)⁻¹ * x ∈ layerKer ℓ E b)
    (hord : ∀ i : ℕ, g ^ i ∈ layerKer ℓ E b ↔ m ∣ i)
    [Module.Finite (MonoidAlgebra O Cyc) M]
    [Module.Finite O[X] (Module.AEval' (rayClassDualMinusGal (O := O) (b := b) (B := B) h𝔮 g))]
    {p : O[X]}
    (hp : New.Selmer.evalGen O (layerCyclicClass (b := b) g) p ∈
      New.Selmer.fitt (MonoidAlgebra O Cyc) M) :
    p ∈ New.Selmer.fitt O[X] (Module.AEval' (rayClassDualMinusGal (O := O) (b := b) (B := B) h𝔮 g)) ⊔
      Ideal.span {(X ^ m - 1 : O[X])} := by
  let ρ := rayClassDualCyclicRepresentation (O := O) (b := b) (B := B) h𝔮
  let G : M →ₗ[O] M := Algebra.lsmul O O M (MonoidAlgebra.of O Cyc (layerCyclicClass (b := b) g))
  let G' : N →ₗ[O] N := rayClassDualMinusGal h𝔮 g
  have he : ∀ x, ρ.asModuleEquiv (G x) = G' (ρ.asModuleEquiv x) := by
    intro x
    change ρ.asModuleEquiv ((MonoidAlgebra.of O Cyc (layerCyclicClass (b := b) g)) • x) = _
    have hs : MonoidAlgebra.of O Cyc (layerCyclicClass (b := b) g) • x =
        ρ.asModuleEquiv.symm (ρ (layerCyclicClass (b := b) g) (ρ.asModuleEquiv x)) := by
      simpa only [LinearEquiv.symm_apply_apply] using (Representation.asModuleEquiv_symm_map_rho ρ
        (layerCyclicClass (b := b) g) (ρ.asModuleEquiv x)).symm
    rw [hs, LinearEquiv.apply_symm_apply]
    exact congrArg (fun f ↦ f (ρ.asModuleEquiv x)) (rayClassDualCyclicRepresentation_apply h𝔮 g)
  have : Module.Finite O[X] (Module.AEval' G) :=
    module_finite_aeval_of_linearEquiv G' G ρ.asModuleEquiv.symm (by
      intro x
      apply ρ.asModuleEquiv.injective
      simp only [LinearEquiv.apply_symm_apply, he])
  have ht := mem_fitt_aeval_sup_of_groupRing («N» := M) hm
    (layerCyclicClass_generates g hgen) (layerCyclicClass_order g m hord) hp
  rwa [fitt_aeval_eq_of_linearEquiv G G' ρ.asModuleEquiv he] at ht

end ERHLiteratureInputs
