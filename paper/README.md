# Preprint: PseudoRiemannian in Lean 4

The [manuscript](pseudo-riemannian-lean.tex) and [bibliography](references.bib) describe the chart library and the later Penrose theorem. Use the checkout corresponding to each result when reproducing measurements.

| Revision | Scope | Full audit |
| --- | --- | --- |
| [v0.5.0](https://github.com/drdedge/pseudo-riemannian-lean/tree/v0.5.0) | Library organization, timing and baseline evaluation tables | 5,252 constants in 104 modules |
| [PR #51, 14d7882](https://github.com/drdedge/pseudo-riemannian-lean/tree/14d7882e22e386615bca45d15fdcd801678b5435) | Kerr contractions, Mathlib connection comparison and 97 symbolic checks | 5,466 constants in 110 modules |
| [PR #61, 95eed20](https://github.com/drdedge/pseudo-riemannian-lean/tree/95eed202f91427ba5df25307a175887a4288e34f) | Penrose theorem and proof dependency counts, 12 December 2026 | 10,255 constants in 390 modules |

## Building locally

The manuscript's code availability section gives the historical Lean and SymPy commands. See [HANDOVER.md](../HANDOVER.md) for the current checks. To build the manuscript, run the following from the repository root with pdfLaTeX and BibTeX installed.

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

The [statement and assumption ledger](../docs/PENROSE_EQUIVALENCE.md) explain the four-dimensional theorem with a C⁴ Lorentzian metric and a compact embedded C³ spacelike surface. The direct and optical focusing estimates share the causal and global proof. The [Milne quotient](../docs/PENROSE_GEOMETRY.md#contracting-milne-quotient) exercises the earlier theorems with a supplied splitting and a trapped torus.

The checks from PR #62 and the later Kruskal and FLRW examples are outside the historical counts above.

- [PenroseMinkowski.lean](../PseudoRiemannian/Examples/PenroseMinkowski.lean) verifies the intrinsic spacetime and Cauchy hypotheses, null convergence and future null completeness. Both comparisons rule out compact trapped surfaces in this model.
- [PenroseSphere.lean](../PseudoRiemannian/Examples/PenroseSphere.lean) realizes the remaining embedding and spacelike hypotheses on the unit sphere at time zero. The two radial null normals satisfy the observer normalization.
- [PenroseSphereExpansion.lean](../PseudoRiemannian/Examples/PenroseSphereExpansion.lean) computes the two signed expansions locally using the same embedded mean curvature as the theorem. The values are +2 outward and −2 inward.
- [PenroseRoutes.lean](../PseudoRiemannian/Test/PenroseRoutes.lean) counts the declarations shared by the two proofs and checks for distinct focusing estimates. Counts can change as the proofs evolve.
- [KruskalWitness.lean](../PseudoRiemannian/Examples/KruskalWitness.lean) constructs the mass-1/2 Kruskal spacetime, proves Ricci-flatness across the horizons, verifies the noncompact Cauchy slice and exhibits the two observer-normalized future null normals on a round sphere in the future interior. Every such normal has expansion −1/(2r₀), where 0 < r₀ < 1 is the areal radius. The direct and optical comparisons each give a future null geodesic from the sphere with an inextendible affine endpoint in (0, 4r₀] at this initial normalization.
- [FLRWWitness.lean](../PseudoRiemannian/Examples/FLRWWitness.lean) constructs spatially flat contracting FLRW with scale factor a(t) = (−t)^(2/3) for t < 0. The slice t = −1 is Cauchy and noncompact. On its coordinate-radius-2 sphere the observer-normalized expansions are −1/3 outward and −7/3 inward. In units 8πG = 1 and Λ = 0, the quadratic trace-reversed dust equation holds on all tangent vectors with density 4/(3t²) and unit comoving velocity W = ∂ₜ. On a null vector k the Ricci contraction is 4(kᵗ)²/(3t²), positive for k ≠ 0. Each Penrose comparison selects one observer-normalized null ray with an inextendible affine endpoint at most 6. The bound is 6/7 if the selected ray is inward. A separate geodesic calculation gives the exact affine lifetime 3/5 in the t < 0 manifold for both normalized directions and for either comparison's selected ray. Along both explicit rays, cosmic time tends to zero and the comoving Ricci contraction 2/(3t²) diverges.

Run these checks on a checkout containing these files.

```bash
lake build PseudoRiemannian.Examples.PenroseSphereExpansion
lake build PseudoRiemannian.Examples.KruskalWitness PseudoRiemannian.Examples.FLRWWitness
lake build PseudoRiemannian.Test.PenroseRoutes
```

The [Kerr–Schild and ADM notes](../docs/HORIZONS_ADM_PENROSE.md) describe the other extensions beyond the chart snapshot.
