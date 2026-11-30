# task-11 复核报告：zh/sections/reduction-2.tex（§5 reduction 第 2 部分）

- 复核人：trans-front（未参与本文件翻译）
- 源文件：zh/src/reduction-2.tex（901 行）
- 译文：zh/sections/reduction-2.tex（355 行）
- 复核方式：对照英文原文逐段通读（全部 94 个正文段落/块），重点核对定理与命题陈述的条件、量词、否定、方向、编号引用，以及本轮统一术语（读数、首次回归、全实域、水平素数/半水平/主水平、赫克）。数学、\label/\ref/\cite、环境结构一律未动。
- 结论：**未发现定理/命题条件、量词、否定、方向或编号引用层面的误译或漏译**；未发现整句/整段遗漏。共修正 11 处中文表达问题（均不涉及数学内容与结构）。修正后两脚本均通过。

## 一、修改清单（行号为修正后 sections/reduction-2.tex 行号）

| # | 行号 | 问题 | 修改 |
|---|------|------|------|
| 1 | 3 | "固定一列……的族的高所用的约定"结构叠床架屋；且"（reading）"属不必要的增译 | 改为"固定关于一族以有限读数为指标的数的高度的约定"，删去英文括注 |
| 2 | 14 | "关于投影到提升上的分母"易读成"投影到 提升上的分母"，搭配不清 | 改为"关于到提升的投影的分母的塞尔默估计" |
| 3 | 27 | "都是关于 x 与 L 的多项式，且这对固定的 P 成立"语序别扭 | 改为"都是关于 x 与 L 的多项式，其中 P 固定"（保持符号出现顺序 x, L, P） |
| 4 | 29 | "清除算子的 ℓ 进行列式对数"中"进行列式"易误读 | 改为"清除算子的 ℓ 进对数行列式至少为……" |
| 5 | 89 | 表格项"来自线投影与两个比，二者出现在 2"冗赘，且割裂"在 2 处的两个比" | 改为"来自线投影与两个比，均在 2"（2 为原有数学片段，未动） |
| 6 | 93 | "零次类和因子"会读成"零次 类 和因子" | 改为"零次的类和因子"（对应 zero-degree class-sum factors） |
| 7 | 129 | "界定所选列在无穷位点处"动宾搭配不当 | 改为"在无穷位点处界定所选列" |
| 8 | 157 | "在 ε↓0 时保持的点"（survives）语义不明 | 改为"在 ε↓0 时仍存留的点" |
| 9 | 204 | "这适用于嵌入 τ"指代生硬 | 改为"在嵌入 τ 处" |
| 10 | 204 | "终端类和"易误读 | 改为"终端类之和"（terminal class sum） |
| 11 | 207 | "对数平方带标记尺度"语序混乱 | 改为"带标记尺度对数的平方"（log squared marked scales） |

以上 11 处均为中文表达/搭配层面的修正，未增删任何命题内容，未改任何数学公式、\label、\ref、\eqref、\cite 或环境。

## 二、脚本输出（修正后）

    $ python3 check_structure.py src/reduction-2.tex sections/reduction-2.tex
    PASS  reduction-2.tex  ==  reduction-2.tex  (结构 token 103, 数学片段 559)
    EXIT=0

    $ python3 check_prose.py src/reduction-2.tex sections/reduction-2.tex
    原文词数=4949 译文汉字=7514 比值=1.52 段落=94/93 OK
    EXIT=0

另：术语统一自查（grep 计数）：读法 0、读数 18；首个回归 0、首次回归 1；全实数域 0、全实域 1；层素数/半层/主层 0、水平素数 1；英文 "Hecke" 0、赫克 3。与 Lead 本轮统一口径一致。

## 三、复核过的重点（未发现问题，供备查）

- 三个引理/两个命题/一个定理（lem:chain-height、prop:det-comparison、prop:one-sided、lem:aux-twist-count、thm:technical-endpoint）的假设、量词、否定与结论逐字核对，与原文一致。
- 关键逻辑连接：unless/only/at most/at least/either/both/nonzero/nonnegative/nonpositive 等对应的中文均准确（如"for either sign of each of its first m powers"→"其前 m 次幂的每一个的两种符号都成立"）。
- 编号引用（第~ef 节、eqref、定理/引理/命题引用）出现顺序与原文一致（check_structure 已逐 token 校验）。
- 长证明 7 个步骤（Step 1–7）逐段核对，无漏译段落。

## 四、残留疑问（未自行改动，请 Lead 定夺）

1. 源文第 37 行 "the ramification index of $O$"：疑为 $OO$（整数环）的笔误/OCR 问题；译文按原文保留 "O"，未改数学。
2. 源文第 504 行 "any budget strictly below γ already fails on at most h twists"：按通常逻辑预算不足以 γ 时应在"至少 h 个"扭处失效，"at most" 方向可疑；译文逐字直译，未擅自改为"至少"。若系原文笔误，需作者勘误（不属翻译层面）。
3. 源文第 224 行 "the two ratios at 2" 中 "at 2" 的指代（疑指 z=2）按字面译"均在 2"。
4. 术语表外译法（本文件内一致）：rank-four companion→秩四伴生对象；main eigensummand→主特征直和项；lower determinant / lower chain→下行列式/下链；principal norm characters→主范数特征。若全篇另有统一译名，请告知。
