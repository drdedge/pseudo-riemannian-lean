# Roadmap and open problems

Nothing below is done. Items are ordered by section, not by priority. Module paths are relative to `PseudoRiemannian/`.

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

- [ ] CI: full-environment `#print axioms` over every declaration in `PseudoRiemannian.*`, not just the selected audit list.
- [ ] CI: external kernel replay with `lean4checker`.
- [ ] `PseudoRiemannian/MainResults.lean`: about 25 headline statements plus the trusted definitions in about 300 readable lines.
- [ ] A script that regenerates the paper's numbers (LOC, declaration and tactic counts, audit size, timings).
- [ ] An "add your own metric" tutorial, for example Schwarzschild in Eddington–Finkelstein coordinates.

## Would change a referee's verdict

- [ ] Instantiate both focusing theorems on concrete spacetimes:
  - contracting dust FLRW with comoving `u = ∂_t`;
  - Schwarzschild interior with `Λ = 0`, `T = 0` and an `OrthonormalCoframe` with `e⁰ ∝ dr` on the interior domain.
- [ ] Measure the Cartan-frame route against a direct coordinate route for Kerr (curvature components and timings).
- [ ] Bridge to Mathlib's Levi-Civita connection in positive signature: show `christoffel` agrees with it in the trivial chart.
- [ ] Eddington–Finkelstein chart covering the Schwarzschild horizon, and Kerr–Schild coordinates for Kerr, linked by `ChartTransition`.

## Smaller gaps

- [ ] Maxwell's equations for Reissner–Nordström.
- [ ] Bianchi IX spatial Einstein equations (Mixmaster).
- [ ] Kerr `Ψ₂` / Petrov type D via Weyl frame components.
- [ ] ADM evolution equations.
- [ ] Myers identity for general lapse and shift.
- [ ] Rename `atlasIntegral_divVector_eq_zero`, since it is a sum of per-chart box results (keep a deprecated alias).
- [ ] Add `PseudoRiemannian/Diagonal/**` to the bridge CI path filter (`.github/workflows/bridge-physlib.yml`).
