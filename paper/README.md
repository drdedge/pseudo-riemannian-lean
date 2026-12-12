# Preprint: PseudoRiemannian in Lean 4

**Manuscript snapshot.** The counts and scope in the manuscript correspond to [the revision merged in PR #51](https://github.com/drdedge/pseudo-riemannian-lean/tree/14d7882e22e386615bca45d15fdcd801678b5435). Use that commit to reproduce its audit. The later [Kerr–Schild, ADM and Penrose developments](../docs/HORIZONS_ADM_PENROSE.md) are documented separately.

This directory contains the LaTeX source and BibTeX bibliography for the arXiv paper describing `PseudoRiemannian`:

- [`pseudo-riemannian-lean.tex`](pseudo-riemannian-lean.tex) — arXiv-ready LaTeX manuscript (standard `article` class, `pdflatex` + `bibtex`, no external figure files needed).
- [`references.bib`](references.bib) — BibTeX bibliography.

## Building locally

The [repository build instructions](../README.md#build--verify-locally) reproduce the Lean checks and SymPy results for the `v0.5.0` baseline. To build the manuscript from a checkout, run the following from the repository root with pdfLaTeX and BibTeX installed.

```bash
cd paper
pdflatex pseudo-riemannian-lean.tex
bibtex pseudo-riemannian-lean
pdflatex pseudo-riemannian-lean.tex
pdflatex pseudo-riemannian-lean.tex
```

## Suggested arXiv categories

- Primary: `cs.LO` (Logic in Computer Science)
- Cross-lists: `gr-qc` (General Relativity and Quantum Cosmology), `math.DG` (Differential Geometry)

## Penrose formalization

The linked manuscript predates the classical theorem. For the later
development use the [statement, assumption ledger and proof map](../docs/PENROSE_EQUIVALENCE.md)
and the [verification commands](../HANDOVER.md). The two local comparison
estimates share causal and global arguments. The [Milne example](../docs/PENROSE_GEOMETRY.md)
uses the split comparisons. The intrinsic entry points have signature
tests under abstract mathematical hypotheses. These are different forms
of evidence and should be reported separately.
