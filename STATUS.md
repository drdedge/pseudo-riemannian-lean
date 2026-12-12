# Penrose status · 12 December 2026

The quantitative results are
[`C4Metric.penrose_direct` and `C4Metric.penrose_optical`](PseudoRiemannian/Matter/EnergyConditions/PenroseClassical.lean)
in `PseudoRiemannian.Penrose`.

Both take conventional manifold and metric data, a noncompact timelike
Cauchy set, null Ricci convergence and a nonempty compact embedded
spacelike two-surface with past timelike mean curvature vector. They
produce a future null geodesic with the specified initial normal and no
extension through a finite T bounded by −2/θ. The regularity here is
a connected, Hausdorff, second-countable smooth four-manifold without
boundary, C⁴ metric and C³ embedding.

| Checkpoint | Evidence |
| --- | --- |
| Input equivalence | `C4Metric.penrose_hypotheses_iff` for the canonical atlas and surface |
| Output equivalence | `C4Metric.penrose_conclusion_iff` including velocity, bound and extension test |
| Causal convention | `SpacetimeAtlas.lipschitzReaches_iff_curveReaches_of_c3` and `lipschitz_global_hyperbolicity_of_timelikeCauchy` |
| Source review | Independent mathematical reviews of the local, global and final proofs found no circular premise. The scope is detailed in the [ledger](docs/PENROSE_EQUIVALENCE.md). |
| Recovered baseline | Full audit reproduced 9,134 constants in 329 modules. |
| Intermediate checkpoint | Full audit passed for 9,726 constants in 354 modules, only the three standard Lean axioms. |
| PR 59, c671dc1 | The local build passed, including 1,510 named declarations, 9,955 constants in 373 modules, and 70,338 visited dependencies with none unresolved. Both symbolic suites passed. |
| PR [#60](https://github.com/drdedge/pseudo-riemannian-lean/pull/60) | Added observer-normalized input and output, equal-image invariance of H, strong causality, uniform subdivision, a local proper-time comparison and a uniform bound on future timelike C¹ lengths between compact sets. Merged at [e903cd5](https://github.com/drdedge/pseudo-riemannian-lean/commit/e903cd57523a33e130053b013822977a598b9eca). The [post-merge build](https://github.com/drdedge/pseudo-riemannian-lean/actions/runs/48977960685) passed. The audit checked 10,097 constants in 385 modules, including 1,551 named reports. |
| PR [#61](https://github.com/drdedge/pseudo-riemannian-lean/pull/61) | Merged at [95eed20](https://github.com/drdedge/pseudo-riemannian-lean/commit/95eed202f91427ba5df25307a175887a4288e34f). The [post-merge build](https://github.com/drdedge/pseudo-riemannian-lean/actions/runs/48994287960) passed with 1,598 named reports, 10,255 constants in 390 modules and 70,956 dependencies visited. The separate kernel replay covered 382 modules and skipped 9 import-only files. |
| PR [#62](https://github.com/drdedge/pseudo-riemannian-lean/pull/62) | Merged at [6ac6cf3](https://github.com/drdedge/pseudo-riemannian-lean/commit/6ac6cf3371030697a6e199f5dc55b72f10d843bc). The [post-merge build](https://github.com/drdedge/pseudo-riemannian-lean/actions/runs/49012096077) passed. The local audit checked 1,640 named declarations and 10,426 constants in 396 modules. |
| PR [#63](https://github.com/drdedge/pseudo-riemannian-lean/pull/63) | Merged at [c53ae11](https://github.com/drdedge/pseudo-riemannian-lean/commit/c53ae11f46a3a1f2d2f9a8458baef4c6bf5ad684). The [PR checks](https://github.com/drdedge/pseudo-riemannian-lean/actions/runs/49014921933) passed with 395 modules replayed. The local audit checked 1,696 named declarations and 10,963 constants in 403 modules. |

## Referee revisions

[Minkowski spacetime](PseudoRiemannian/Examples/PenroseMinkowski.lean)
realizes null convergence, a noncompact timelike Cauchy set and future
null completeness. Both focusing estimates exclude a compact trapped
surface in that example. The [unit sphere](PseudoRiemannian/Examples/PenroseSphere.lean)
at time zero is a compact spacelike embedding with normalized radial future
null normals. The [pointwise expansions](PseudoRiemannian/Examples/PenroseSphereExpansion.lean)
are +2 outward and −2 inward, independently of completeness and both
global proofs.

[The Kruskal example](PseudoRiemannian/Examples/KruskalWitness.lean) now
realizes every hypothesis of the manifold theorem. `kruskal_hypotheses`
bundles the inputs. `exists_two_normalized_normals` exhibits two distinct
null normals satisfying strict trapping at every point of the sphere.
With $g(u,\partial_T)=-1$, `kruskal_affine_bound_direct` and
`kruskal_affine_bound_optical` give a finite upper bound of four times
the areal radius. The [model audit](docs/PENROSE_EQUIVALENCE.md#kruskal-spacetime)
distinguishes the local expansion calculation from the global application.

The [route measurement](PseudoRiemannian/Test/PenroseRoutes.lean)
reports 1,716 shared declarations out of 1,850 direct and 1,954 optical.
The [compatibility guide](docs/PENROSE_LEGACY.md) lists earlier assumptions
excluded by the dependency audit.

[Contracting dust FLRW](PseudoRiemannian/Examples/FLRWWitness.lean)
realizes the same assumptions with positive Ricci contraction on every
nonzero null vector. The [dust calculation](PseudoRiemannian/Examples/FLRWDust.lean)
gives the trace-reversed quadratic identity for all tangents. The normalized
outward and inward expansions are $-1/3$ and $-7/3$ respectively. The
[comparison applications](PseudoRiemannian/Examples/FLRWBound.lean) give
one incomplete ray with affine endpoint at most 6. The bound improves to
$6/7$ if the selected ray points inward. Independently,
[`sphere_solution_iff`](PseudoRiemannian/Examples/FLRWLifetime.lean)
proves existence through $L\geq 0$ exactly when $L<3/5$ for either
normalized initial direction at every sphere point. The [explicit rays](PseudoRiemannian/Examples/FLRWExact.lean)
have [divergent comoving Ricci contraction](PseudoRiemannian/Examples/FLRWLimit.lean)
as cosmic time approaches zero. The proof excludes continuation within this spacetime.

## Initial values and extensions

Both [initial value corollaries](PseudoRiemannian/Matter/EnergyConditions/ClassicalCompleteness.lean)
prove `¬ g.FutureNullComplete W`. The same initial null normal cannot
start a different solution that reaches the finite endpoint. The named
audit includes 1,780 declarations.

| Direction | Proved | Still required |
| --- | --- | --- |
| [Orthogonal splitting](PseudoRiemannian/Matter/EnergyConditions/TemporalGradient.lean) | For a supplied smooth temporal function the normalized future field and squared lapse are C⁴. The time differential has spacelike kernel for Lorentz signature. Local integral curves exist. | Construct a Cauchy temporal function from global hyperbolicity, prove completeness for the resulting normalized flow and construct global differentiable product coordinates. |
| [Hawking length comparison](PseudoRiemannian/Matter/EnergyConditions/HawkingPiecewise.lean) | One proper-time bound works for all finite piecewise C¹ future timelike curves between two compact sets under timelike Cauchy crossing. | Attainment, smooth joining and global maximizing geodesics. |
| [Timelike focusing](PseudoRiemannian/Matter/EnergyConditions/HawkingFocusing.lean) | A normal Jacobi matrix with negative initial trace θ₀ and nonnegative tidal trace becomes singular by −3/θ₀ if defined through that bound. A flat example attains equality. A unit timelike frame calculation identifies the tidal trace with Ric(u,u). | Construct the system from a geometric normal variation and show that a segment beyond a focal point fails to maximize. |
| [Hawking–Penrose](PseudoRiemannian/Matter/EnergyConditions/TimelikeRicciConvergence.lean) | Timelike Ricci convergence implies nonnegativity on the full causal cone, including its null boundary. | Generic curvature, conjugate points and global arguments under chronology and the relevant initial conditions. |

See [HANDOVER](HANDOVER.md) for reproduction. Smooth orthogonal splitting
from abstract global hyperbolicity, general dimension and sharper
regularity remain distinct research questions.
