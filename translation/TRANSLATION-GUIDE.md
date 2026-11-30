# ERH 论文中文翻译工作规范（必读）

## 0. 项目与你的任务

- 英文原文（LaTeX 源）：/root/workspace/erh/erh-preprint/（paper.tex 与 sections/*.tex）。
- 你的**源文件**与**输出文件**在任务描述里给出，均位于 /root/workspace/erh/zh/。
- 你的输出会被 Lead 用 zh/paper-zh.tex 统一组装，并用 XeLaTeX + ctex 编译成 PDF。
- 目标：**严谨、完整、可编译**的简体中文数学译本。不得增删内容、不得概述、不得改写公式。

## 1. 硬性规则（违反任何一条都算不合格）

1. **数学零改动**：所有行内/行间公式、符号、常量、上下标、编号保持原样；\label、\ref、\eqref、\cite、\bibitem、\begin/\end 的环境名与参数一律不改。数学模式中的 \text{英文散文} 允许译成 \text{中文}。
2. **结构零改动**：不增删/合并/调换段落、公式、定理环境、item、表格行列、脚注。环境名与出现顺序必须与原文逐项一致。
3. **逐句对应**：每一个英文句子都要有对应中文；不省略、不添加解释、不"补背景"；逻辑连接词（however / therefore / indeed / but / unless）必须译出。定理陈述的量词、条件、方向必须精确。
4. **术语统一**：严格使用第 3 节术语表。首次出现用「中文（English）」形式，其后只用中文；人名、文献名、软件名、Lean 标识符不译。若术语表没有且你没把握，取一个直译并在括号里保留英文，最后在简报中列出，由 Lead 统一。
5. **标题也要译**：\section{}、\subsection{}、\begin{theorem}[...] 的方括号标题、表标题 \caption{} 都译成中文；\label{} 不动。
6. **交叉引用写法**：不要硬编码编号。用 第~\ref{sec:xxx}~节、定理~\ref{thm:xxx}、命题~\ref{prop:xxx}、引理~\ref{lem:xxx}、式~\eqref{eq:xxx}、附录~\ref{sec:xxx}。原文的 "Section~\ref" 等一律照此处理。
7. **文件内容**：输出文件只含正文内容（从 \section 或 \subsection 开始），**不得**包含 \documentclass、\begin{document}、\input{preamble}、\end{document}。
8. **不要改原文件**；不要动其他人的文件；不要运行整篇 xelatex（Lead 统一编译）。若想检查语法，只能在 /tmp/ 下建最小文档测试。
9. **UTF-8 编码**，中文标点用全角（，。；：、""''），数学内标点保持原样。正文中的 % & # _ $ 必须转义（\%、\& 等）；数学环境内的下标 _ 正常。
10. **保留强调与格式命令**：\emph{}、\textbf{}、\texttt{}、\url{}、\footnote{} 等结构保留，只译内容（\texttt{}、\url{} 的内容不译）。
11. **不要翻译**：\cite 的 key、\label/\ref 的参数、环境名、Lean 代码名/文件名/定理标识符（如 entireRayHeckeL）、数学符号。
12. **不写译者注、不写"注："**。译文就是论文正文。

## 2. 语言风格

- 规范的现代数学书面中文，周正、克制，避免口语（"搞""弄""说白了"）。
- "we"→"我们"；"one can"→"可以"；"it follows that"→"由此得到"；"if and only if"→"当且仅当"。
- 保持原文的时态/语气差别（"will be proved"→"将在…中证明"；"must"→"必须"）。
- 公式前的引导语、公式后的说明都要译，不能把整句英文删掉只留公式。
- 长句可断为两句，但不得丢失信息；中文语序按数学逻辑调整。
- 专名译法：Riemann hypothesis→黎曼假设；zeta→zeta（不音译）；L-function→L-函数；theta→theta；CM 保留 CM。

## 3. 术语表（强制统一）

### 域与理想
totally real field 全实域；number field 数域；CM field CM 域；maximal totally real subfield 极大全实子域；totally imaginary quadratic extension 全虚二次扩张；ring of integers 整数环；ideal 理想；prime ideal 素理想；nonzero ideal 非零理想；fractional ideal 分式理想；norm 范数；absolute discriminant 绝对判别式；discriminant 判别式；root discriminant 根判别式；place 位点；real place 实位点；complex place 复位点；infinite place 无穷位点；finite place 有限位点；embedding 嵌入；real embedding 实嵌入；extension 扩张；Galois extension 伽罗瓦扩张；abelian extension 阿贝尔扩张；cyclic extension 循环扩张；normal closure 正规闭包；compositum 复合域；quadratic extension 二次扩张；ray class group 射线类群；ray class field 射线类域；narrow ray-class character 窄射线类特征；narrow class group 窄类群；modulus 模；conductor 导子；class group 类群；ideal class 理想类；unit 单位；regulator 调节子；class number 类数；class number formula 类数公式；ramified 分歧的；unramified 非分歧的；tame ramification 驯顺分歧；wild 野的；split 分裂；inert 惰性；splitting type 分裂类型；residue degree 剩余次数；ramification index 分歧指数；prime above 上方的素理想；Frobenius 弗罗贝尼乌斯（Frobenius）；Frobenius orbit 弗罗贝尼乌斯轨道；residue field 剩余域；local field 局部域；formal group 形式群；p-adic p 进；adele 阿代尔；idele 伊代尔；adelic 阿代尔的。

### 函数与解析
Dedekind zeta function 戴德金 zeta 函数；Riemann hypothesis 黎曼假设；extended/generalized Riemann hypothesis 广义黎曼假设；critical line 临界线；critical strip 临界带；zero-free region 无零点区域；zero-free half-plane 无零点半平面；half-plane 半平面；L-function L-函数；Dirichlet character 狄利克雷特征；Hecke character 赫克特征；finite-order 有限阶；principal character 主特征；primitive character 本原特征；trivial character 平凡特征；Euler factor 欧拉因子；Euler product 欧拉乘积；gamma factor 伽马因子；functional equation 函数方程；entire function 整函数；meromorphic 亚纯的；pole 极点；residue 留数；zero 零点；order of vanishing 零点阶数；analytic continuation 解析延拓；explicit formula 显式公式；prime number theorem 素数定理；prime ideal theorem 素理想定理；zero-density estimate 零点密度估计；Landau's theorem 兰道定理；Laplace transform 拉普拉斯变换；one-sided bound 单侧界；error term 误差项；main term 主项；remainder 余项；tail 尾部；smoothing 光滑化；smoothed sum 光滑化和；prime power 素数幂；twist 扭；quadratic twist 二次扭；norm twist 范数扭；quadratic character 二次特征；sign 符号；uniform sign 一致符号；totally even 全偶；totally odd 全奇；complex conjugation 复共轭；central conjugation 中心共轭；weight 权；Hecke operator 赫克算子。

### 代数几何与自守表示
abelian variety 阿贝尔簇；abelian scheme 阿贝尔概形；elliptic curve 椭圆曲线；Jacobian 雅可比簇；complex multiplication 复乘；CM type CM 型；line bundle 线丛；symmetric line bundle 对称线丛；cubical structure 立方结构；theorem of the cube 立方定理；theta function theta 函数；theta section theta 截面；theta lift theta 提升；theta kernel theta 核；theta group theta 群；unitary group 酉群；definite unitary group 正定酉群；indefinite unitary group 不定酉群；hermitian space 埃尔米特空间；algebraic modular form 代数模形式；automorphic form 自守形式；cusp form 尖形式；Hecke eigenform 赫克特征形式；Poincaré series 庞加莱级数；seesaw identity 跷跷板恒等式；Rallis inner product formula Rallis 内积公式；supersingular 超奇异的；Faltings height 法尔廷斯高；averaged Colmez formula 平均 Colmez 公式；Chowla–Selberg formula Chowla–Selberg 公式；period 周期；archimedean 阿基米德的；archimedean place 阿基米德位点；covolume 余体积；lattice 格；index 指数；determinant 行列式；Gram determinant Gram 行列式；Cauchy–Schwarz inequality 柯西–施瓦茨不等式；Hadamard's inequality 阿达马不等式；jet 射流；Taylor coefficient 泰勒系数；marked derivative 带标记导数；odd class 奇类；odd part 奇部分；Selmer group 塞尔默群（Selmer）；Stickelberger element Stickelberger 元素；partial zeta value 部分 zeta 值；Brumer–Stark conjecture/theorem Brumer–Stark 猜想/定理；Fitting ideal Fitting 理想；congruence module 同余模；Galois representation 伽罗瓦表示；level structure 水平结构；principal level 主水平；integral structure 整结构；integrality 整性；denominator 分母；valuation 赋值；divisibility 整除性；canonical model 典范模型；Mordell–Weil rank Mordell–Weil 秩；Tate–Shafarevich group Tate–Shafarevich 群；BSD conjecture BSD 猜想；class-group certificate 类群证书；isogeny 同源；polarization 极化；principal polarization 主极化；Néron model Néron 模型；semiabelian 半阿贝尔；torsion point 挠点；primitive 本原的；integral 整的；quadratic form 二次型；positive definite 正定。

### Lean 与形式化
Lean 4 Lean 4；formalization 形式化；formalized 已形式化；axiom 公理；theorem 定理；proof assistant 证明助手；repository 仓库；build 构建；compile 编译；Mathlib；Lean file Lean 文件；check 检查；verify 验证。

## 4. 自检（必须做）

翻译完成后运行（把 <chunk> 换成你的文件名）：

    python3 /root/workspace/erh/zh/check_structure.py \
        /root/workspace/erh/zh/src/<chunk>.tex \
        /root/workspace/erh/zh/sections/<chunk>.tex

必须输出 PASS。若 FAIL，按提示修正（通常是漏了公式、改了 label/ref、或 \text{} 之外改了数学内容），直到 PASS。注意：数学内 \text{英文} 可以改成 \text{中文}，脚本已允许。

另外自查：
- 输出文件中没有未转义的 %、&、#、_（数学环境外）。
- 每个 \begin{...} 都有对应 \end{...}（脚本检查环境序列，但请确认）。
- 没有 \documentclass、\begin{document}。

## 5. 交付与报告

1. 只写你的输出文件（以及可选的 /tmp 测试文件）。
2. 完成后给 Lead 发一条简报（用 send_message，target 填 lead），包含：
   - 任务 ID、输出文件路径、行数（wc -l）；
   - 自检输出（PASS 那一行原文）；
   - 术语表外的术语/译法选择（若有）；
   - 你注意到的原文可能的歧义（不要自行"修正"原文）。
3. 不要在完成前声称完成；若无法完成，说明具体卡点。
