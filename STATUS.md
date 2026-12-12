# Penrose status · 12 December 2026

Base c737a8a includes merged PRs 56–58. All three main-branch Lean Build
& Audit runs passed. The recovered tree reproduced the 9,134-constant audit.

The first integrated checkpoint builds 347 imported modules and audits
9,561 constants. All 1,424 named reports are present. The closure walk
visited 69,080 names without unresolved references, using only Quot.sound,
Classical.choice and propext. Both symbolic suites passed. CI and kernel
replay must be checked on the final head before merging.

The Cauchy crossing equivalence and causal antisymmetry need no global
causal premise. Closedness for the piecewise C¹ relation is now equivalent
under timelike crossing to a local endpoint property. The results
`SpacetimeAtlas.penrose_closed_direct` and `penrose_closed_optical`
take closedness. The normal neighbourhood proof and the final metric
entry points are being integrated separately.

See [HANDOVER](HANDOVER.md) and the [assumption ledger](docs/PENROSE_EQUIVALENCE.md).
