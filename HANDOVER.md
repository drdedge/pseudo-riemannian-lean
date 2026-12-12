# Penrose research handover

Base revision c737a8acaa6784122ea5ec7d92d94a4463895c25 includes PRs 56–58.
Read [the assumption ledger](docs/PENROSE_EQUIVALENCE.md), [the proof guide](docs/PENROSE_INTRINSIC.md)
and [current status](STATUS.md) before extending either comparison.
Use the latest reviewed revision. PR #60 builds on #59. After both merge,
start further work from the updated main branch. Preserve existing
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

## Recovery for PRs 59 and 60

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
4. For further generality, investigate the Fermi jet regularity cost,
   independent characterizations of the second fundamental form and
   a nonvacuity example using the full tangent-bundle interface. The
   existing Milne example instantiates the split comparisons only.
5. Treat smooth orthogonal splitting, a global Hawking theorem, and
   Hawking–Penrose as independent extensions. The current Penrose
   argument needs only a topological splitting constructed internally.

## Normalization and causal geometry follow-up

Read the last two sections of the [ledger](docs/PENROSE_EQUIVALENCE.md).
The normalization proof fixes the observer scale at the initial event.
`C4Metric.timelike_length_bounded_between_compacts` now supplies a
finite bound for future timelike C¹ curves, with a chart-independent
integral. To advance towards Hawking, extend the length comparison to
piecewise curves, maximize over compact lists of endpoints using
`uniform_causal_subdivision`, and prove that maximizing segments join
smoothly. Finiteness alone gives neither attainment nor the sharp
focusing estimate.
