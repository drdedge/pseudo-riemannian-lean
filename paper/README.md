# Preprint: PseudoRiemannian in Lean 4

This directory contains the LaTeX source and BibTeX bibliography for the arXiv paper describing `PseudoRiemannian`:

- [`pseudo-riemannian-lean.tex`](pseudo-riemannian-lean.tex) — arXiv-ready LaTeX manuscript (standard `article` class, `pdflatex` + `bibtex`, no external figure files needed).
- [`references.bib`](references.bib) — BibTeX bibliography.

## Building locally

```bash
pdflatex pseudo-riemannian-lean.tex
bibtex pseudo-riemannian-lean
pdflatex pseudo-riemannian-lean.tex
pdflatex pseudo-riemannian-lean.tex
```

## Suggested arXiv categories

- Primary: `cs.LO` (Logic in Computer Science)
- Cross-lists: `gr-qc` (General Relativity and Quantum Cosmology), `math.DG` (Differential Geometry)
