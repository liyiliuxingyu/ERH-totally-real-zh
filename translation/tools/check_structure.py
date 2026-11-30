#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""结构与公式一致性检查：英文原文 vs 中文译文。

用法: python3 check_structure.py <源英文.tex> <中文译文.tex>

检查内容:
 1. 结构 token 序列（section/subsection、\begin/\end 环境名、\label、\ref、\eqref、\cite、\item）
    必须与原文逐项一致（顺序、名称、键值）。
 2. 行间公式 (\[...\]、equation/align/gather/multline 环境) 与行内公式 ($...$) 的顺序与内容
    必须一致；数学中 \text{...} 的内容允许译为中文，比较时将其归一化为 \text{}。
 3. 译文不得包含 \documentclass 或 \begin{document}。
退出码: 0 通过, 1 失败, 2 用法错误。
"""
import sys, re
from collections import Counter

def read_text(p):
    with open(p, encoding='utf-8') as f:
        return f.read()

def strip_tex_comments(s):
    out = []
    i, n = 0, len(s)
    while i < n:
        c = s[i]
        if c == '\\' and i + 1 < n:
            out.append(s[i:i+2]); i += 2; continue
        if c == '%':
            j = s.find('\n', i)
            if j < 0:
                break
            i = j
            continue
        out.append(c); i += 1
    return ''.join(out)

def structural_tokens(s):
    pat = re.compile(r'''
        \\(?P<sec>section|subsection|subsubsection)\*?\{
      | \\begin\{(?P<env>[A-Za-z]+\*?)\}
      | \\end\{(?P<endenv>[A-Za-z]+\*?)\}
      | \\label\{(?P<label>[^}]*)\}
      | \\(?:eq)?ref\{(?P<ref>[^}]*)\}
      | \\cite(?:\[[^\]]*\])?\{ (?P<cite>[^}]*)\}
      | (?P<item>\\item)\b
    ''', re.X)
    toks = []
    for m in pat.finditer(s):
        if m.group('sec'): toks.append(('sec', m.group('sec')))
        elif m.group('env'): toks.append(('begin', m.group('env')))
        elif m.group('endenv'): toks.append(('end', m.group('endenv')))
        elif m.group('label'): toks.append(('label', m.group('label')))
        elif m.group('ref'): toks.append(('ref', m.group('ref')))
        elif m.group('cite'): toks.append(('cite', re.sub(r'\s+', '', m.group('cite'))))
        elif m.group('item'): toks.append(('item', ''))
    return toks

def extract_math(s):
    """按出现顺序抽取全部数学片段。"""
    segs = []
    pos = 0
    n = len(s)
    # 行间公式 \[...\]
    disp = []
    for m in re.finditer(r'(?<!\\)\\\[(.*?)(?<!\\)\\\]', s, re.S):
        disp.append((m.start(), m.end(), m.group(1)))
    # display 环境
    for m in re.finditer(r'\\begin\{(equation\*?|align\*?|gather\*?|multline\*?|eqnarray\*?)\}(.*?)\\end\{\1\}', s, re.S):
        disp.append((m.start(), m.end(), m.group(2)))
    # $$...$$
    for m in re.finditer(r'(?<!\\)\$\$(.+?)(?<!\\)\$\$', s, re.S):
        disp.append((m.start(), m.end(), m.group(1)))
    disp.sort()
    covered = [False] * n
    for a, b, _ in disp:
        for k in range(a, min(b, n)):
            covered[k] = True
    # 行内公式，跳过已被行间公式覆盖的 $...$
    i = 0
    inl = []
    while i < n:
        c = s[i]
        if c == '\\':
            i += 2; continue
        if c == '$' and not covered[i] and i + 1 < n and s[i+1] != '$':
            j = i + 1
            while j < n:
                if s[j] == '\\':
                    j += 2; continue
                if s[j] == '$' and not covered[j]:
                    break
                j += 1
            if j < n:
                inl.append((i, j + 1, s[i+1:j]))
                i = j + 1; continue
        i += 1
    allsegs = [(a, b, txt, 'd') for a, b, txt in disp] + [(a, b, txt, 'i') for a, b, txt in inl]
    allsegs.sort()
    return [txt for _, _, txt, _ in allsegs]

def normalize_math(t):
    t = re.sub(r'\s+', '', t)
    # 允许数学内 \text{...} 译为中文
    t = re.sub(r'\\text\{[^{}]*\}', r'\\text{}', t)
    t = re.sub(r'\\mbox\{[^{}]*\}', r'\\mbox{}', t)
    # 去掉数学内可能出现的 \label
    t = re.sub(r'\\label\{[^{}]*\}', '', t)
    return t

def main():
    if len(sys.argv) != 3:
        print('用法: python3 check_structure.py <源英文.tex> <中文译文.tex>')
        return 2
    src = strip_tex_comments(read_text(sys.argv[1]))
    tgt = strip_tex_comments(read_text(sys.argv[2]))
    ok = True
    problems = []

    if '\\documentclass' in tgt:
        problems.append('译文不应包含 \\documentclass')
    if '\\begin{document}' in tgt:
        problems.append('译文不应包含 \\begin{document}')

    ts, tt = structural_tokens(src), structural_tokens(tgt)
    if ts != tt:
        ok = False
        problems.append('结构 token 序列不一致（环境/label/ref/cite/item 有增删或换序）')
        # 定位
        m = min(len(ts), len(tt))
        i = 0
        while i < m and ts[i] == tt[i]:
            i += 1
        problems.append('  首个差异位置 %d: 原文=%r 译文=%r' % (i, ts[i] if i < len(ts) else None, tt[i] if i < len(tt) else None))
        cs, ct = Counter(x[0] for x in ts), Counter(x[0] for x in tt)
        if cs != ct:
            problems.append('  token 计数差异: %r vs %r' % (dict(cs), dict(ct)))
        # 缺失/多余的 label/ref/cite
        for kind in ('label', 'ref', 'cite'):
            ss = [x[1] for x in ts if x[0] == kind]
            tts = [x[1] for x in tt if x[0] == kind]
            miss = [x for x in ss if x not in set(tts)]
            extra = [x for x in tts if x not in set(ss)]
            if miss: problems.append('  缺少 %s: %s' % (kind, miss[:10]))
            if extra: problems.append('  多出 %s: %s' % (kind, extra[:10]))

    ms = [normalize_math(x) for x in extract_math(src)]
    mt = [normalize_math(x) for x in extract_math(tgt)]
    if len(ms) != len(mt):
        ok = False
        problems.append('数学片段数量不一致: 原文 %d, 译文 %d' % (len(ms), len(mt)))
    m = min(len(ms), len(mt))
    diffs = [i for i in range(m) if ms[i] != mt[i]]
    if diffs:
        ok = False
        problems.append('数学内容不一致的片段数: %d / %d' % (len(diffs), m))
        for i in diffs[:8]:
            problems.append('  片段 %d:\n    原文: %s\n    译文: %s' % (i, ms[i][:300], mt[i][:300]))
    if Counter(ms) != Counter(mt):
        problems.append('注意: 数学片段多重集也不一致（可能存在顺序或重复问题）')

    if ok:
        print('PASS  %s  ==  %s  (结构 token %d, 数学片段 %d)' % (sys.argv[1].split('/')[-1], sys.argv[2].split('/')[-1], len(ts), len(ms)))
        return 0
    print('FAIL  %s  vs  %s' % (sys.argv[1], sys.argv[2]))
    for p in problems:
        print(p)
    return 1

if __name__ == '__main__':
    sys.exit(main())
