# Lean 代码中文注释工作规范（必读）

## 0. 背景与目标

- 仓库：/root/workspace/erh/erh-totally-real（Lean 4.36 + Mathlib，2,613 个 Lean 文件、约 133 万行）。
- 论文 Appendix A（Lean 证书）说明了形式化范围：三条文献定理作为公理（external.lean），由此推出七个主定理（main.lean），中间的适配器（lean/New/LiteratureInputs/）与端点装配（lean/New/Reduction/EndpointInputs.lean）等是证书层。
- 由于 133 万行无法逐行注释，本项目只对**证书层与本项目主链**的指定文件做高质量中文注释（任务里列出文件清单）。其余代码由《Lean 形式化导读》负责说明结构。
- 你的产出是**注释版副本**，不修改原仓库文件。

## 1. 产物位置

对原仓库中的相对路径 P（例如 main.lean、external.lean、lean/New/LiteratureInputs/BrumerStark.lean），
注释版写到：/root/workspace/erh/zh/lean-annotated/P
（需要时用 mkdir -p 创建目录；用 cp 复制原文件后再编辑副本。）

另写清单文件：/root/workspace/erh/zh/lean-annotated/manifest-<任务名>.json
格式（数组，UTF-8）：
[
  {"path": "lean/New/LiteratureInputs/BrumerStark.lean", "original_lines": 92,
   "annotated_lines": 138, "summary": "一句话中文说明该文件作用"}
]

## 2. 硬性规则

1. **只改注释，不改代码**：允许增加/翻译/修改的内容仅限
   - Lean 行注释：以 -- 开头的整行注释，或在代码行末尾追加 -- 注释；
   - 块注释：/-! ... -/（模块文档）、/-- ... -/（声明文档）、/- ... -/（普通块注释）。
   不得改动任何代码字符（import、namespace、open、变量名、定理名、类型、证明项、缩进、换行位置）；不得删除或改写代码行。
2. **中文**：把已有的英文模块说明 / 声明 docstring 译为中文（技术术语、Lean 标识符、人名保留原文，可在中文后括注）；可补充必要的行内解释。已有英文注释若信息量大，可保留原文并在其后加中文，或直接译为中文——但同一文件内风格一致。
3. **必须有文件级中文导读**：在每个文件顶部（import 行之后、正文之前，按 Lean 习惯是 import 段后的 /-! ... -/ 块）加：
   - 该文件的作用（1—3 句）；
   - 它在证明链中的位置（依赖哪些文献输入、被谁使用，能查到就写）；
   - 对应论文的章节/命题（查 /root/workspace/erh/erh-preprint/paper.tex 的 label 或中文译文 zh/sections/，能对上就写；对不上不强行写）；
   - 主要声明（定理/定义/公理）的列表与一句话解释。
4. **关键声明中文 docstring**：文件中的 theorem/lemma/def/axiom 等，尽量在其 /-- ... -/ 中给出中文说明（结论、假设、用途）。不要给每个引理都写废话，优先覆盖公开结论、公理、适配器。
5. **语法安全**：
   - /-! 与 -/ 必须配对；/-- 与 -/ 必须配对；
   - 行注释 -- 必须出现在行首（前面只允许空格）或代码行末尾（前面有空格且不在字符串内）；
   - 不要把注释插进字符串字面量、标识符中间，或插入到 := by 与 tactic 块之间破坏语法；不要在两个 token 之间插入块注释；
   - 不要改文件第一行的 import 或 module 声明顺序（在 import 段之后加 /-! 块）。
6. **不要动原仓库文件**；不要修改他人文件；不要尝试 lake build（依赖 Mathlib，本机不编译，且不需要）。
7. **必须自检**：对每个文件运行
       python3 /root/workspace/erh/zh/check_lean_comments.py <原文件> <注释版>
   必须输出 PASS（表示去掉注释后代码与原文逐行一致）。若 FAIL，按提示修复，直到 PASS。
8. **Lean 代码引用论文时**：论文英文源在 /root/workspace/erh/erh-preprint/；中文译本在 /root/workspace/erh/zh/sections/（由其他队友并行翻译，可能尚不完整，可不读）。引用论文时用节号（如"论文 §5"）即可。

## 3. 注释质量要求

- 注释要解释"为什么/是什么"，不要逐字复述代码（禁止"这一行定义了 x"这类废话）。
- 每个文件开头要能让读者明白：这个文件在"从三条公理到七个主定理"的链条里干什么。
- 适配器文件（LiteratureInputs）重点说明：它把哪条文献公理转换成证明需要的什么形式、用到哪些假设、结论的数学含义。
- main.lean / external.lean 重点：Lean 定理名 ↔ 论文定理编号对照、公理来源（作者、期刊、定理号）。
- 中文表述准确、简洁；数学术语按 zh/TRANSLATION-GUIDE.md 第 3 节术语表。
- 不写"译者注"式的自我说明，不写与代码无关的八卦（PR 号、内部代号可保留但不必逐条翻译；如保留请保持简洁）。

## 4. 交付与报告

完成后给 Lead 发简报（send_message，target 填 lead），包含：
- 任务 ID、文件清单及每个文件的原行数/注释版行数；
- 每个文件自检 PASS 的输出；
- 你补充/发现的与论文对应关系（便于写导读）；
- 任何无法对上的地方或疑问。
