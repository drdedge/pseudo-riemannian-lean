# Roadmap and open problems

Items marked `[x]` were done on the v0.5 branch (PR #49); notes mark partial progress. Everything else is open. Items are ordered by section, not by priority. Module paths are relative to `PseudoRiemannian/`.

Scope reminder: the current focusing results (`Matter/EnergyConditions/Singularity.lean`, `SingularityWitnesses.lean`) are chart-level congruence breakdown (focusing, then a caustic or exit from the chart). They are the local half of Hawking–Penrose-type arguments, not singularity theorems and not geodesic incompleteness of a spacetime.

## Next paper (research-grade)

### (a) A genuine trapped-surface predicate and the Penrose theorem

Today `IsTrappedNullPair` takes an arbitrary set `S`, two null fields with `g(k₊, k₋) < 0` and `θ± < 0`. It has no time orientation, no surface and no normality condition.

- [ ] Define an embedded codimension-2 spacelike surface `S` (for example as a level set of two functions, or as an embedding) with nondegenerate, positive-definite induced metric.
- [ ] Define future-directed null normal fields along `S`, using a time function or a time orientation of the `OrthonormalCoframe` (`Matter/EnergyConditions/CausalStructure.lean` already has `OrthonormalCoframe.IsFutureDirected`).
- [ ] Define the expansions `θ±` as traces of the null second fundamental forms of `S`.
- [ ] Prove the Schwarzschild interior has a genuine trapped 2-sphere (`t`, `r` constant, `r < 2M`), replacing the open-region witness.
- [ ] Construct the normal null geodesic congruence from `S`. This is the hard step: it needs smooth dependence of ODE flows on initial data. Mathlib has `IsIntegralCurve` and Picard–Lindelöf, but smooth (C¹ and C²) dependence of the flow on initial conditions is the gap. First step: prove the C¹ version for a C² vector field on an open set of `Fin n → ℝ`, then feed it to `Matter/EnergyConditions/Caustic.lean`.
- [ ] Global part of the Penrose theorem: global hyperbolicity, Cauchy surfaces, compactness of `∂I⁺(S)`, maximal causal curves. None of this exists; it needs the manifold layer in (b).

### (b) A manifold layer

Currently "atlas" results are finite families of charts with declared transitions.

- [ ] Covering and cocycle conditions on `MetricAtlas` (`Basic/Atlas.lean`): charts cover the space, transitions compose on triple overlaps.
- [ ] Glue a `MetricAtlas` to Mathlib's `ChartedSpace` / `SmoothManifoldWithCorners` structures (check current Mathlib names before starting).
- [ ] Partition of unity subordinate to a cover; compare with `AtlasPartitionOfUnity` in `Integral/AtlasIntegral.lean`.
- [ ] A C¹ divergence theorem on closed manifolds. The current `atlasIntegral_divVector_eq_zero` is a sum of per-chart box results.
- [ ] Chern–Gauss–Bonnet relating `∫ Pf` to `χ`, including corner terms on boxes (`Integral/ChernGaussBonnet/`). Currently only local transgression identities exist.

## Strengthen the current release (quick wins)

- [x] CI: full-environment `#print axioms` over every declaration in `PseudoRiemannian.*`, not just the selected audit list (`Test/FullAudit.lean`).
- [x] CI: kernel replay with `leanchecker` (the upstreamed `lean4checker` shipped with the toolchain), one module per process (`scripts/kernel_replay.py`). Not an independent external checker such as `lean4lean`.
- [x] `PseudoRiemannian/MainResults.lean`: about 25 headline statements plus the trusted definitions in about 300 readable lines.
- [x] A script that regenerates the paper's numbers (`scripts/paper_numbers.py`: LOC, declaration and tactic counts, audit size). Timings are not regenerated.
- [x] An "add your own metric" tutorial, for example Schwarzschild in Eddington–Finkelstein coordinates (`docs/TUTORIAL.md`, `Examples/AddYourOwnMetric.lean`).

## Would change a referee's verdict

- [x] Instantiate both focusing theorems on concrete spacetimes (`Matter/EnergyConditions/FocusingInstances.lean`), via domain-guarded `_onDomain` wrappers whose hypotheses are all discharged:
  - contracting FLRW with comoving `u = ∂_t` and an SEC perfect fluid; concretely the coasting solution `a(t) = -t` (dust `a ∝ (t_c - t)^{2/3}` is not `C^2` at the crunch, so it cannot be fed to `flrw`);
  - Schwarzschild interior with `Λ = 0`, `T = 0` and an `OrthonormalCoframe` with `e⁰ ∝ dr` on the interior domain, with explicit radial null integral curves as a non-vacuity witness.
  - Still open: in both models the bound equals the parameter time to leave the chart, so an example where focusing gives information beyond chart exit is missing.
- [ ] Measure the Cartan-frame route against a direct coordinate route for Kerr (curvature components and timings). Partly done as an experiment (`docs/BENCHMARK.md`, `bench/`): the algebraic core of 3 of the 10 Ricci components; with the script used, `R_11` needs a raised heartbeat limit. No complete coordinate-route proof.
- [ ] Bridge to Mathlib's Levi-Civita connection in positive signature: show `christoffel` agrees with it in the trivial chart. Design note only (`docs/MATHLIB_BRIDGE.md`); no Lean code yet.
- [ ] Eddington–Finkelstein chart covering the Schwarzschild horizon, and Kerr–Schild coordinates for Kerr, linked by `ChartTransition`. Ingoing Eddington–Finkelstein done (`Examples/AddYourOwnMetric.lean`, with a `ChartTransition` to Schwarzschild coordinates); Kerr–Schild not done.

## Smaller gaps

- [ ] Maxwell's equations for Reissner–Nordström.
- [ ] Bianchi IX spatial Einstein equations (Mixmaster).
- [ ] Kerr `Ψ₂` / Petrov type D via Weyl frame components.
- [ ] ADM evolution equations.
- [ ] Myers identity for general lapse and shift.
- [ ] Rename `atlasIntegral_divVector_eq_zero`, since it is a sum of per-chart box results (keep a deprecated alias).
- [ ] Add `PseudoRiemannian/Diagonal/**` to the bridge CI path filter (`.github/workflows/bridge-physlib.yml`).
