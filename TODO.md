# Roadmap and open problems

The [Penrose theorem and assumption ledger](docs/PENROSE_EQUIVALENCE.md)
give the current statement for a smooth four-manifold with a C⁴ Lorentzian
metric and a C³ trapped surface. The two focusing estimates share the global
proof. The [earlier formulations](docs/PENROSE_LEGACY.md) document which
hypotheses the classical proof discharges. Paths below are relative to
`PseudoRiemannian/` unless otherwise indicated.

## Trapped surfaces and the Penrose theorem

- [x] Define an embedded spacelike two-surface in a split spacetime with orthonormal tangent frames at the centres of its patches.
- [x] Define two transverse future null normals with local affine extensions. Identify the traces of the two null second fundamental forms with the optical expansions.
- [x] Construct a compact trapped sphere in the Schwarzschild interior, including both poles. In polar coordinates, prove the affine null ray equations and the obstruction to a continuous endpoint with finite curvature.
- [x] Prove the focusing bound, noncompactness of the frontier in a timelike splitting, and the compactness contradiction under explicit boundary and flow hypotheses.
- [x] Prove continuous dependence across chart changes, short-time extension and finite maximal lifetime. Derive frontier coverage under survival from compact diamonds and local null geodesic rigidity.
- [x] Prove [Penrose incompleteness in the split null Fermi presentation](docs/PENROSE.md), including the variational time estimate without a sign hypothesis.
- [x] Under the same adapted-chart hypothesis, derive the one-corner vector index inequality, solve the projected Jacobi equation and prove the optical bound.
- [x] Instantiate both split comparisons in the [contracting Milne quotient](docs/PENROSE_GEOMETRY.md), including compact diamonds and an independent exact lifetime.
- [x] Construct a topological Cauchy section from a complete timelike flow and explicit causal assumptions. Transport the metric atlas and prove nonextension on the original event space.
- [x] Construct adapted null coordinates for segments lying in one ordinary C⁴ metric chart in an atlas closed under C³ reparametrization.
- [x] Construct a complete timelike flow, multi-chart Fermi tubes and temporary comparison charts. Remove global normal labelling.
- [x] Prove [the classical four-dimensional theorem](docs/PENROSE_EQUIVALENCE.md) by both comparisons. Derive the old causal assumptions from timelike Cauchy crossing, construct the metric and surface charts, and compare both the hypotheses and bounded conclusions.
- [x] Identify locally Lipschitz causal reachability with its finite piecewise C¹ counterpart from a C³ metric cover.
- [x] Prove the observer-normalized bound and failure of future null completeness for initial data.
- [x] Prove future null completeness, existence of a noncompact Cauchy slice and null convergence in [Minkowski space](PseudoRiemannian/Examples/PenroseMinkowski.lean). Deduce the absence of closed trapped surfaces by both comparisons.
- [x] Verify [contracting dust FLRW](docs/PENROSE_EQUIVALENCE.md#contracting-dust-flrw) on negative cosmic time, including strict null convergence, both trapped directions and the Penrose comparisons.
- [x] Prove the normalized [exact lifetime](PseudoRiemannian/Examples/FLRWLifetime.lean) of both FLRW sphere normals and the [comoving Ricci limit](PseudoRiemannian/Examples/FLRWLimit.lean).
- [x] Instantiate both full `C4Metric` comparisons on [Kruskal spacetime](docs/PENROSE_GEOMETRY.md#kruskal-spacetime-in-the-classical-formulation), with a noncompact Cauchy slice, null convergence and a closed trapped sphere.
- [ ] Investigate lowering the C⁴ metric and C³ surface regularity to C². Generalizing beyond four spacetime dimensions is also open.

## Separate research in progress

- [ ] Construct a smooth Cauchy temporal function and smooth orthogonal splitting from abstract global hyperbolicity. The Penrose proof uses a topological splitting.
- [ ] Prove Hawking's global singularity theorem. The current [timelike focusing estimate](PseudoRiemannian/Matter/EnergyConditions/HawkingFocusing.lean) concerns a Jacobi system, and [proper time on piecewise timelike curves](PseudoRiemannian/Matter/EnergyConditions/HawkingPiecewise.lean) supplies local comparisons.
- [ ] Prove the Hawking–Penrose singularity theorem. Curvature convergence lemmas alone do not establish the global conclusion.

## Manifolds and integration

The Penrose proof constructs a spacetime atlas on a given manifold. In
the other direction, the bare `MetricAtlas` is a family indexed by an
arbitrary type with pairwise transitions.

- [ ] Covering and cocycle conditions on `MetricAtlas` (`Basic/Atlas.lean`): charts cover the space, transitions compose on triple overlaps.
- [ ] Construct a Mathlib `ChartedSpace` and `IsManifold` from compatible gluing data at the appropriate regularity.
- [ ] Relate a smooth partition of unity subordinate to a manifold cover to `AtlasPartitionOfUnity` in `Integral/AtlasIntegral.lean`.
- [ ] A C¹ divergence theorem on closed manifolds. The current `atlasIntegral_divVector_eq_zero` is a sum of per-chart box results.
- [ ] Chern–Gauss–Bonnet relating `∫ Pf` to `χ`, including corner terms on boxes (`Integral/ChernGaussBonnet/`). Currently only local transgression identities exist.

## Verification and documentation

- [x] Audit the imported library declarations with `Lean.collectAxioms` and a second dependency traversal (`Test/FullAudit.lean`).
- [x] Replay modules with the toolchain's `leanchecker`, one module per process (`scripts/kernel_replay.py`). This uses Lean's kernel.
- [x] Index selected coordinate and focusing statements with their trusted definitions in `MainResults.lean`. Use `PseudoRiemannian.Penrose` for the global theorem.
- [x] A script that regenerates the paper's numbers (`scripts/paper_numbers.py`: LOC, declaration and tactic counts, audit size). Timings are not regenerated.
- [x] An "add your own metric" tutorial, for example Schwarzschild in Eddington–Finkelstein coordinates (`docs/TUTORIAL.md`, `Examples/AddYourOwnMetric.lean`).

## Coordinate examples and benchmarks

- [x] Instantiate both focusing theorems on concrete spacetimes (`Matter/EnergyConditions/FocusingInstances.lean`), via domain-guarded `_onDomain` wrappers whose hypotheses are all discharged:
  - contracting FLRW with comoving `u = ∂_t` and an SEC perfect fluid; concretely the coasting solution `a(t) = -t` (dust `a ∝ (t_c - t)^{2/3}` is not `C^2` at the crunch, so the global scale-factor API `flrw` does not apply. The separate `Examples/FLRWWitness` works on the open contracting region);
  - Schwarzschild interior with `Λ = 0`, `T = 0` and an `OrthonormalCoframe` with `e⁰ ∝ dr` on the interior domain, with explicit radial null integral curves as a non-vacuity witness.
  - Still open: in both models the bound equals the parameter time to leave the chart, so an example where focusing gives information beyond chart exit is missing.
- [ ] Measure the Cartan-frame route against a direct coordinate route for Kerr (curvature components and timings). Partly done as an experiment (`docs/BENCHMARK.md`, `bench/`): the algebraic core of 3 of the 10 Ricci components; with the script used, `R_11` needs a raised heartbeat limit. No complete coordinate-route proof.
- [x] Compare the Levi-Civita connection with Mathlib locally on positive-definite charts, including differentiable vector fields. See [the proof guide](docs/MATHLIB_BRIDGE.md).
- [x] Ingoing Eddington–Finkelstein and Kerr–Schild coordinates, with chart transitions on the overlaps. Prove the Kerr vacuum and Kretschmann identities throughout the regular ingoing chart.

## Smaller gaps

- [ ] Maxwell's equations for Reissner–Nordström.
- [ ] Bianchi IX spatial Einstein equations (Mixmaster).
- [ ] Kerr `Ψ₂` / Petrov type D via Weyl frame components.
- [x] Full-shift ADM evolution and the pointwise 3+1 Einstein equivalence with matter and cosmological constant.
- [ ] Myers identity for general lapse and shift.
- [ ] Rename `atlasIntegral_divVector_eq_zero`, since it is a sum of per-chart box results (keep a deprecated alias).
- [x] Add `PseudoRiemannian/Diagonal/**` to the bridge CI path filter (`.github/workflows/bridge-physlib.yml`).
