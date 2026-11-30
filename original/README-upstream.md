# The extended Riemann hypothesis for Dedekind zeta functions of totally real fields

LaTeX source and PDF of the preprint by Axiom Math.

Let k be a totally real number field. The paper proves that the Dedekind zeta function of k has no zeros with real
part greater than 1/2. The same holds for the L-function of χ ∘ N_{k/ℚ} for every Dirichlet character χ, for every
finite-order Hecke character of k with the same sign at all real places, and for the Dedekind zeta function of every
CM field. The proof is complete relative to three published theorems: the averaged Colmez formula of Yuan–Zhang and
the Brumer–Stark theorems of Dasgupta–Kakde and Dasgupta–Kakde–Silliman–Wang.

The deduction of the main theorems from these three theorems is formalized in Lean 4 at
[AxiomMath/erh-totally-real](https://github.com/AxiomMath/erh-totally-real); Appendix A of the paper describes it.

## Application: a curve of rank 32

[rank32/rank32_paper.pdf](rank32/rank32_paper.pdf) (source in the same folder) uses the theorem for totally real fields,
together with a published class-group certificate, to show that the Elkies–Klagsbrun–Li curve (ICARM curve 4239)
has Mordell–Weil rank exactly 32, without assuming BSD or the finiteness of the Tate–Shafarevich group.

## Building

```sh
make
```

This runs `pdflatex`, `bibtex`, and `pdflatex` twice on `paper.tex`. It needs a standard TeX Live with `amsart`,
`booktabs`, `xcolor`, `hyperref` and `aliascnt`.
