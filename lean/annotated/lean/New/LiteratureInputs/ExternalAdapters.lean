import external

/-!
# 已证适配器：从平均 Colmez 公理到 ERH 几何输入

本文件把 `external.lean` 声明的平均 Colmez 公理实例化，并经
`New.LiteratureInputs.AveragedColmez` 中已证的 `averagedColmez_to_hAvg`，
转换为 §4/§5 计算主项所需的 `ERH.YuanZhangAveraged`。本定理**没有文献前提参数**：
文献假设已固定在公理 `External.averagedColmez` 中。

## 在证明链中的位置

- 上游：`external`（`External.averagedColmez`）；`New.LiteratureInputs.AveragedColmez`
  （`AveragedColmez` 接口与 `averagedColmez_to_hAvg`）。
- 下游：`main.lean` 的 `totallyReal_normTwist` 及其派生的去极点 zeta、一致符号、
  CM 与中心共轭各定理，均通过 `ERHLiteratureInputs.averagedColmez_from_external`
  使用本定理。
- 论文对应：§3.1 的 Theorem 3.1（`thm:lit-colmez`），以及 Appendix A §A.3 所述的
  「几何高度适配器」。
-/

namespace ERHLiteratureInputs

/-- ERH 实际消费的几何输入：由唯一的平均 Colmez 公理经已证适配器得到，因此本定理
不含任何文献前提。它把论文 §3.1 的公式（Yuan–Zhang Theorem 1.1）变成
`ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height` 这一具体几何陈述。 -/
theorem averagedColmez_from_external
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) :
    ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height :=
  -- 两步：先把公理实例化为 `ERHLiteratureInputs.AveragedColmez k`，
  -- 再由已证适配器 `averagedColmez_to_hAvg` 转成 ERH 的几何输入（含 Galois 不变性）。
  averagedColmez_to_hAvg (External.averagedColmez k) P

end ERHLiteratureInputs
