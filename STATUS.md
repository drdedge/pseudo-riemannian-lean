# Penrose status · 12 December 2026

PR [#59](https://github.com/drdedge/pseudo-riemannian-lean/pull/59) extends
`c737a8a` (merged PRs 56–58). The two primary results are now
[`C4Metric.penrose_direct` and `C4Metric.penrose_optical`](PseudoRiemannian/Matter/EnergyConditions/PenroseClassical.lean)
in `PseudoRiemannian.Penrose`.

Both take conventional manifold and metric data, a noncompact timelike
Cauchy set, null Ricci convergence and a nonempty compact embedded
spacelike two-surface with past timelike mean curvature vector. They
produce a future null geodesic with the specified initial normal and no
extension through a finite T bounded by −2/θ. The regularity here is
a smooth four-manifold, C⁴ metric and C³ embedding.

| Checkpoint | Evidence |
| --- | --- |
| Input equivalence | `C4Metric.penrose_hypotheses_iff` for the canonical atlas and surface |
| Output equivalence | `C4Metric.penrose_conclusion_iff` including velocity, bound and extension test |
| Causal convention | `SpacetimeAtlas.lipschitzReaches_iff_curveReaches_of_c3` and `lipschitz_global_hyperbolicity_of_timelikeCauchy` |
| Source review | Independent mathematical reviews of the local, global and final proofs found no circular premise. The scope is detailed in the [ledger](docs/PENROSE_EQUIVALENCE.md). |
| Recovered baseline | Full audit reproduced 9,134 constants in 329 modules. |
| Intermediate checkpoint | Full audit passed for 9,726 constants in 354 modules, only the three standard Lean axioms. |
| PR 59, c671dc1 | The local build passed, including 1,510 named declarations, 9,955 constants in 373 modules, and 70,338 visited dependencies with none unresolved. Both symbolic suites passed. |
| PR [#60](https://github.com/drdedge/pseudo-riemannian-lean/pull/60) | Added observer-normalized input and output, equal-image invariance of H, strong causality, uniform subdivision, a local proper-time comparison and a uniform bound on future timelike C¹ lengths between compact sets. The named audit now covers 1,551 declarations. Use GitHub checks for the exact head and kernel replay. |

See [HANDOVER](HANDOVER.md) for reproduction. Smooth orthogonal splitting
from abstract global hyperbolicity, general dimension and sharper
regularity remain distinct research questions.
