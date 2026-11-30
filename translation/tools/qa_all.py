#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""批量结构检查：zh/src/*.tex vs zh/sections/*.tex（同名文件）。"""
import os, subprocess, sys

base = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(base, 'src')
dst = os.path.join(base, 'sections')
pairs = []
for f in sorted(os.listdir(src)):
    if f.endswith('.tex') and f != 'paper-front-zhabstract.tex':
        # 分块文件在 sections 中同名；front 源为 paper-front.tex 对应 title-abstract.tex
        if f == 'paper-front.tex':
            t = 'title-abstract.tex'
        else:
            t = f
        pairs.append((os.path.join(src, 'paper-front-zhabstract.tex') if f=='paper-front.tex' else os.path.join(src, f), os.path.join(dst, t)))
ok = True
for s, t in pairs:
    if not os.path.exists(t):
        print('MISSING', t)
        ok = False
        continue
    r = subprocess.run([sys.executable, os.path.join(base, 'check_structure.py'), s, t], capture_output=True, text=True)
    line = (r.stdout.strip().split('\n') or [''])[0]
    print(('OK  ' if r.returncode == 0 else 'FAIL') + ' ' + os.path.basename(s) + ' -> ' + os.path.basename(t))
    if r.returncode != 0:
        ok = False
        print(r.stdout[:2000])
print('ALL PASS' if ok else 'SOME FAILED')
