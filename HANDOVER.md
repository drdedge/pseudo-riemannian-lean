# Penrose research handover

Base revision c737a8acaa6784122ea5ec7d92d94a4463895c25 includes PRs 56–58.
Read [the assumption ledger](docs/PENROSE_EQUIVALENCE.md), [the proof guide](docs/PENROSE_INTRINSIC.md)
and [current status](STATUS.md) before extending either comparison.
PRs #59–63 merged through `c53ae11`. Start further work from the updated main branch. Preserve existing
uncommitted work and cached Lean objects. Keep unrelated research checkouts independent.

## Recovery and verification

Use Lean 4.36.0 and the pinned Mathlib. Run these commands from the repository root.

```sh
lake build PseudoRiemannian PseudoRiemannian.Test.Instantiation PseudoRiemannian.Test.Audit PseudoRiemannian.Test.FullAudit
python scripts/kernel_replay.py --jobs 3
python scripts/verify_sympy.py
python scripts/verify_adm.py
```

Compare the named axiom output against all declarations in Test/Audit.lean
using the CI parser. The full audit must include the new modules. Require
independent mathematical review, source hygiene, successful kernel replay
and green CI on the reviewed head before any merge.

The default build includes `AddYourOwnMetric`. Build the test targets
above before replay. `Test/PenroseRoutes` counts shared project dependencies
and distinguishes the two focusing estimates. `Test/FullAudit` checks
the unrestricted closures, including [legacy exclusions](docs/PENROSE_LEGACY.md)
and the independent construction of the flat example.

## Recovery after the classical theorem

Check the PR head and main before resuming. Prefer the GitHub tree if
local commits were synchronized via the Git data API. Commit IDs can
differ with identical trees. The original checkout and its caches have
been preserved. Use a single writer for the shared Lake build directory.

1. Start with `PenroseClassical.lean` for the two theorem applications and
   `penrose_hypotheses_iff`. Read `ClassicalConclusion.lean` for
   `penrose_conclusion_iff`. The signature examples are at the end of
   `Test/Instantiation.lean`. The underlying atlas API remains usable.
2. For causal generality, trace `ClassicalCauchyGeometry` through
   `ClassicalSmoothFlow`, `ClassicalEndpoint`, `ClassicalNormalVariation`
   and `PenroseClassicalGlobal`. The separate `ClassicalLipschitz` result
   needs neither a Cauchy set nor global hyperbolicity for replacement.
3. Add each new module to the umbrella and public theorem reports to
   `Test/Audit.lean`. Keep the named audit count in CI and README in
   sync. Maintain the route and assumption checks in `Test/FullAudit.lean`.
4. `Examples/KruskalWitness` instantiates every hypothesis on the full
   manifold interface. Read `KruskalCore` for the domain and metric,
   `KruskalCauchy` and `KruskalRicci` for the two global input checks,
   `KruskalTrapped` and `KruskalNormals` for the sphere and its null directions,
   and `KruskalBound` for the conversion from coordinate scale to observer
   scale. Preserve the non-strict upper bound and the dependence on scale.
   `Examples/PenroseMinkowski` supplies the ambient assumptions
   and rules out trapping by both routes. `Examples/PenroseSphere` realizes
   every other input on a concrete surface. `Examples/PenroseSphereExpansion`
   provides a local sign check with the same mean curvature definition.
   Milne uses the split layer only. `Examples/FLRWWitness` realizes a second
   complete set of inputs on negative cosmic time. `FLRWRicci` proves
   strict null convergence. `FLRWDust` derives the trace-reversed dust
   identity. `FLRWNormals` computes the signs and `FLRWBound` classifies
   the normalized directions. Keep the inward comparison bound conditional
   on the direction of the ray selected by Penrose.
   `FLRWTime` and `FLRWExact` solve the time law and construct both rays.
   `FLRWLifetime` identifies their common endpoint 3/5 in the normalization
   fixed at t = −1. `FLRWLimit` excludes endpoints in the given manifold
   and computes the comoving Ricci limit. Keep the geodesic calculation
   independent of the global comparisons. Only `flrw_exact_direct` and
   `flrw_exact_optical` combine the two proofs for the selected ray.
   Further generality requires
   investigating the Fermi jet regularity cost, dimension dependence and
   independent characterizations of the second fundamental form.
5. Treat smooth orthogonal splitting, a global Hawking theorem, and
   Hawking–Penrose as independent extensions. The current Penrose
   argument needs only a topological splitting constructed internally.

## Normalization and causal geometry follow-up

Read the last two sections of the [ledger](docs/PENROSE_EQUIVALENCE.md).
The normalization proof fixes the observer scale at the initial event.
`C4Metric.timelike_length_bounded_between_compacts` now supplies a
finite bound for future timelike C¹ curves, with a chart-independent
integral.

## Extension checkpoints

* Start with `ClassicalCompleteness` for the initial value formulation.
  `futureNull_unique` uses the spray and interval connectedness directly.
  `Test/Instantiation` checks both corollaries with abstract inputs.
  The closed Milne example still exercises the split comparison layer.
* `HawkingPiecewise` proves the proper-time bound with finitely many
  corners, using equality of the speed integrands on open pieces and a
  telescoping sum of radial-time increments. For attainment, seek a
  compact optimization over lists of endpoints of bounded length, then
  prove that a maximizing broken geodesic joins smoothly.
* `HawkingFocusing` proves a sharp 3 × 3 matrix comparison. The chart
  result takes x, u and three spatial frame vectors pointwise. There is
  no assertion that x is geodesic, u is its derivative or the frame is
  parallel. Prove those facts and construct the normal Jacobi equation
  before interpreting the kernel as a geometric focal point.
* `TemporalGradient` starts from a temporal function. Its time
  coordinate advances at unit rate along integral curves, which need
  not have unit proper speed. The global clock formula assumes a global
  integral curve. A time slab in Minkowski space illustrates why the
  local existence theorem alone cannot establish completeness.
* `TimelikeRicciConvergence` closes the timelike cone fibre by fibre.
  The resulting null convergence alone supplies no global Cauchy set.
  Keep the chronology-only argument separate from the Penrose proof.
