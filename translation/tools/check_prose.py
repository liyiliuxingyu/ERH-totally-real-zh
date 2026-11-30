#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""段落数/篇幅比检查：英文原文 vs 中文译文，用于发现漏译整段。

用法: python3 check_prose.py <源英文.tex> <中文译文.tex>
输出: 英文词数、中文字符数、比值(cjk/词)、段落数(空行分隔的正文块)；
      段落数相差超过 2，或比值不在 1.15–2.2，给出 WARN。
退出码: 0 正常, 1 有 WARN。
"""
import sys, re

def stats(path):
    s = open(path, encoding='utf-8').read()
    s = re.sub(r'(?<!\\)%.*', '', s)
    s = re.sub(r'\\\[.*?\\\]', '', s, flags=re.S)
    s = re.sub(r'\\begin\{(equation\*?|align\*?|gather\*?|multline\*?)\}(.*?)\\end\{\1\}', '', s, flags=re.S)
    s = re.sub(r'(?<!\\)\$[^$]*\$', '', s)
    s = re.sub(r'\\cite(\[[^\]]*\])?\{[^}]*\}', '', s)
    s = re.sub(r'\\(ref|eqref|label)\{[^}]*\}', '', s)
    s = re.sub(r'\\begin\{[^}]*\}|\\end\{[^}]*\}', '', s)
    s = re.sub(r'\\[A-Za-z]+\*?(\[[^\]]*\])?(\{[^{}]*\})?', '', s)
    eng = len(re.findall(r'[A-Za-z]+', s))
    cjk = len(re.findall(r'[\u4e00-\u9fff]', s))
    paras = len([b for b in re.split(r'\n\s*\n', s) if b.strip()])
    return eng, cjk, paras

def main():
    if len(sys.argv) != 3:
        print('用法: python3 check_prose.py <源英文.tex> <中文译文.tex>')
        return 2
    e1, c1, p1 = stats(sys.argv[1])
    e2, c2, p2 = stats(sys.argv[2])
    ratio = c2 / e1 if e1 else 0.0
    warn = []
    if abs(p2 - p1) > 2:
        warn.append('段落数差异较大: 原文 %d, 译文 %d' % (p1, p2))
    if ratio and not (1.15 <= ratio <= 2.2):
        warn.append('篇幅比异常: %.2f (中文字符/英文词)' % ratio)
    print('原文词数=%d 译文汉字=%d 比值=%.2f 段落=%d/%d %s' % (
        e1, c2, ratio, p1, p2, 'WARN: ' + '; '.join(warn) if warn else 'OK'))
    return 1 if warn else 0

if __name__ == '__main__':
    sys.exit(main())
