#!/bin/bash
# 编译中文译本：xelatex -> bibtex -> xelatex -> xelatex
cd "$(dirname "$0")" || exit 1
rm -f paper-zh.aux paper-zh.bbl paper-zh.blg paper-zh.out paper-zh.toc
xelatex -interaction=nonstopmode -halt-on-error paper-zh.tex > pass1.log 2>&1; e1=$?
bibtex paper-zh > bibtex.log 2>&1; e2=$?
xelatex -interaction=nonstopmode -halt-on-error paper-zh.tex > pass2.log 2>&1; e3=$?
xelatex -interaction=nonstopmode -halt-on-error paper-zh.tex > pass3.log 2>&1; e4=$?
echo "exit: pass1=$e1 bibtex=$e2 pass2=$e3 pass3=$e4"
if [ -f paper-zh.pdf ]; then
  pdfinfo paper-zh.pdf | grep -E 'Pages|File size'
else
  echo "NO PDF"
fi
echo '--- LaTeX errors (paper-zh.log) ---'
grep -n '^!' paper-zh.log | head -40
echo '--- undefined refs/cites ---'
grep -c 'undefined' paper-zh.log
grep -E 'Reference .* undefined|Citation .* undefined' paper-zh.log | head -20
echo '--- bibtex errors ---'
grep -i 'error\|warning' bibtex.log | head -20
