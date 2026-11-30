# task-12 独立复核报告：§4 inputs 第 2 部分（inputs-2）

- 复核人：trans-inputs-1（未参与该文件翻译，独立对照英文原文复核）
- 日期：2026-11-30
- 复核对象：`zh/sections/inputs-2.tex`（595 行）↔ 源 `zh/src/inputs-2.tex`（948 行）
- 复核范围：全部 72 个段落（含 subsection 2 个、lemma 3 个、corollary 1 个、proof 7 个、其余正文段），逐段对照英文原文，重点核对定理陈述的条件/量词/否定/方向、编号引用、术语表与本轮统一术语、漏译/增译、中文表达。
- 方法：按空行将 EN/ZH 段落一一对齐后逐段比对；用 `check_structure.py` 核对结构与数学；用 `check_prose.py` 核对段落与篇幅；用 grep 全篇筛查 primitive/scalar/Hecke/different/level/reading 等术语；修改后复跑两项脚本。

## 结论

共发现 15 类问题、**26 个修改项（27 处词句，涉及译文 26 行）**，已直接修改译文；无整段漏译/增译，未改动数学、\label/\ref/\cite、环境与段落结构。

两个脚本（修改后）：

    PASS  inputs-2.tex  ==  inputs-2.tex  (结构 token 50, 数学片段 775)          [EXIT=0]
    原文词数=6050 译文汉字=9307 比值=1.54 段落=96/96 OK                        [EXIT=0]

## 修改清单（行号为修改后的 inputs-2.tex）

| # | 行号 | 问题 | 修改前 | 修改后 |
|---|------|------|--------|--------|
| 1 | 5 | 术语（术语表 primitive=本原；原译「原始」） | 原始带标记切向 | 本原带标记切向 |
| 2 | 68 | 同上（primitive vector） | 原始向量由 $Q_s(T)$… | 本原向量由 $Q_s(T)$… |
| 3 | 127 | 同上（prescribed primitive tangents） | 指定的原始切向对偶 | 指定的本原切向对偶 |
| 4 | 184 | 同上（primitive tangents） | 原始切向的单位变更 | 本原切向的单位变更 |
| 5 | 426 | 同上（primitive tangent $D_i$） | 对给定的原始切向 $D_i$ | 对给定的本原切向 $D_i$ |
| 6 | 520 | 同上（primitive mixed multi-indices） | 定义在原始混合多重指标 | 定义在本原混合多重指标 |
| 7 | 560 | 同上（primitive differential） | 中固定的原始微分 | 中固定的本原微分 |
| 8 | 560–561 | 同上（primitive global vacuum） | 原始整体真空 | 本原整体真空 |
| 9 | 356 | 术语（scalar=标量；原译「纯量」） | 该纯量覆盖整条链 | 该标量覆盖整条链 |
| 10 | 522 | 同上（scalar substitutions） | 块上的纯量替换 | 块上的标量替换 |
| 11 | 557 | 同上（scalar multiple / the scalar，同句两处） | 纯量倍…把该纯量放入 | 标量倍…把该标量放入 |
| 12 | 349 | 本轮统一术语排版（Hecke→赫克后两侧留了多余空格） | 分裂 赫克 和 | 分裂赫克和 |
| 13 | 359 | 同上 | 输出 赫克 和 | 输出赫克和 |
| 14 | 360 | 同上 | 球面 赫克 多项式 | 球面赫克多项式 |
| 15 | 378 | 同上 | 分裂 赫克 和 | 分裂赫克和 |
| 16 | 390 | 同上 | 这样的 赫克 被加项 | 这样的赫克被加项 |
| 17 | 414 | 术语一致（different 应与 inputs-1「微分/余微分」统一；原译「差积」） | $F/k$ 的差积 | $F/k$ 的微分 |
| 18 | 68 | 中文表达（full uniformizer polynomial，完全→完整） | 完全素元多项式 | 完整素元多项式 |
| 19 | 90–91 | 中文表达/语义（"the largest radius on which all smooth parameters have this bound"） | 为使所有光滑参数满足该界成立的最大半径 | 为使所有光滑参数都满足该界的最大半径 |
| 20 | 158 | 误译（by applying $L$；原译「对 $L$ 作用」） | 群恒等式通过对 $L$ 作用得到 | 群恒等式由应用 $L$ 得到 |
| 21 | 175 | 中文表达（scales … by a unit） | 坐标轴缩放任一单位倍 | 坐标轴按一个单位缩放 |
| 22 | 241 | 中文表达/语义（raising to the order of the point） | 因为提升到该点的阶使两个提升都成为单位 | 因为取该点的阶次幂后，两个提升都给出单位 |
| 23 | 270 | 中文表达（identifies simultaneous reversal） | 会等同同时反转 | 会把同时反转视为等同 |
| 24 | 273 | 逻辑强度（precisely when→当且仅当；且须保持原文两个数学片段的先后顺序） | …恰能成为 $v$ 上方…增益，当 $e_v f_v=1$ 时 | …要成为 $v$ 上方…增益，当且仅当 $e_v f_v=1$ 时 |
| 25 | 403 | 语义/可读性（exceeds … by $o$） | 超过其截断贡献 $o$ | 比其截断贡献多出 $o$ |
| 26 | 571 | 中文表达（light-degree debit） | 轻次数借记 | 轻次数扣减 |

说明：#24 的第一版改法曾把同一句内 $v$ 与 $e_v f_v=1$ 的顺序对调，`check_structure.py` 报「数学片段不一致 2/775」；已改为在保持原文数学片段顺序的前提下重写该句，复检 PASS。

## 复核过且未发现问题的方面

- 结构：结构 token 50、数学片段 775 与原文逐项一致（本次复核未改动任何公式、\label/\ref/\cite/环境）。
- 定理/引理陈述：ramified-cm-character、cm-character-disk、unramified-cyclic-log、marked-clearer 及 corollary 的条件（标记集非空、非分歧、秩一 Tate 格、$p\nmid h$ 等）、量词与方向（at most/at least/exactly/precisely、充分/必要、正/负号）逐条核对，除 #24 外均准确。
- 编号引用：各 Section/subsection/Lemma/Corollary/Proposition/equation 的 \ref/\eqref/\cite 键值与原文一一对应（脚本核对）。
- 本轮统一术语：读法、首个回归、全实数域、层素数、半层、主层均 0 处残留；Hecke 已统一为「赫克」（仅剩同名两侧空格排版问题，已修）；全实域/赫克等术语表内用法正确。
- 数学内 \text{}：原文唯一 \text{integral} 已译 \text{整的}（规范允许）。
- 漏译：72 段逐段核对，未发现整句或整段漏译、也无增译；段落数 96/96，篇幅比 1.54 正常，无未译英文正文（扫描剩余英文均为专名/记号或有意保留的 tilt）。
- 中文表达：修正后无 CJK 字符间多余空格。

## 残留疑问（未改，供 Lead 决策）

1. **division point / division torsor**：本卷译「除法点 / 除法挠子」（L95、L107、L112，卷内自洽）；inputs-1 中 "division point" 译作「除点」。建议 Lead 统一为「除点/除挠子」或「除法点/除法挠子」。
2. **uniformizer**：本卷统一译「素元」（L32、L36、L373、L416 等），另有用「一致化元」的常见译法，建议按全篇统一。
3. **tilt**：L64、L78 保留英文（p 进 Hodge 理论常见），如需译出（如「倾斜」）请全篇统一。
4. **split / spherical（Hecke）**：本卷译「分裂赫克和 / 球面赫克多项式」（L349、L360、L378），若与 inputs-3 的用语不同请统一。
5. L273 中相邻两句连用「当且仅当」，语义无碍但略重复；因需保持原文数学片段顺序，未再改动。
