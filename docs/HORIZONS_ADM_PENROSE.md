# Kerr horizons, ADM evolution and null incompleteness

This page covers the Kerr and ADM calculations and the first conditional
Penrose results. For the global theorem on a smooth four-manifold with a
C⁴ Lorentzian metric and a C³ trapped surface, see the
[classical theorem and equivalence proof](PENROSE_EQUIVALENCE.md).
The [guide to earlier formulations](PENROSE_LEGACY.md) distinguishes
their extra assumptions from the classical hypotheses.

## Kerr in ingoing coordinates

Write Σ = r² + a² cos²θ and Δ = r² − 2Mr + a². The [ingoing metric](../PseudoRiemannian/Solutions/KerrSchild.lean) uses t = v − r. Its domain is Σ > 0 and sin θ ≠ 0, independent of M. Its determinant is −Σ² sin²θ.

1. [Background](../PseudoRiemannian/Solutions/KerrSchildBackground.lean) identifies the zero-mass metric as a pullback of Minkowski space. [Frame](../PseudoRiemannian/Solutions/KerrSchildFrame.lean) gives the null rank-one decomposition and a smooth orthonormal coframe. The inverse radial component is Δ/Σ. For M > 0, a ≠ 0 and a² ≤ M², `kerrSchild_both_horizons` covers both positive roots, including the coincident extremal root, off the axis.
2. [Transition](../PseudoRiemannian/Solutions/KerrSchildTransition.lean) constructs a C³ change of coordinates on the overlap with the Carter calculation. The radial integrals are taken within the relevant component of Δ > 0. No integral through a pole is used.
3. [Vacuum](../PseudoRiemannian/Solutions/KerrSchildVacuum.lean) fixes the spin and the chart point. At M = 0, Δ = r² + a² > 0 on this domain. Hence the transported identities hold for an open interval of masses. [Analytic dependence of curvature](../PseudoRiemannian/Basic/AnalyticFamily.lean) and the real analytic identity theorem extend them to every real mass. This proves `kerrSchild_ricci_zero` and `kerrSchild_kretschmann` even at Δ = 0 and between the roots.

These results establish regularity and nullness at the indicated radii. An identification of a global event horizon would also need the causal structure of a specified extension.

## ADM with arbitrary shift

The convention is 2NK = ∂₀h − ℒβh. The [geometric evolution identity](../PseudoRiemannian/Hypersurface/ADMEvolution.lean) is proved before imposing Einstein's equations and allows either normal sign. For sign −1 it gives

$$
(\partial_0-\mathcal L_\beta)K_{ij} =
 D_iD_j N + N\left(R^{(4)}_{ij} - R^{(3)}_{ij}
 + 2 K_{ik}K^k{}_j - (\mathrm{tr}_h K)K_{ij}\right).
$$

The lapse Hessian has a plus sign with this convention. [Projection and reconstruction](../PseudoRiemannian/Hypersurface/ADMEvolutionProjection.lean) recover a symmetric residual tensor from its normal and trace-reversed spatial equations. [`ADMMetric.einstein_iff_adm`](../PseudoRiemannian/Hypersurface/ADMEvolutionEinstein.lean) therefore proves a pointwise equivalence for a C² metric in 3+1 dimensions with a symmetric source, cosmological constant and coupling κ². The equations on the ADM side are the Hamiltonian and momentum constraints and the evolution of both h and K. Existence, well-posedness and constraint propagation of an initial-value problem remain separate questions.

## What the initial Penrose argument proves

The following describes the hypotheses of the initial conditional results. The [subsequent Penrose proof](PENROSE.md) derives the frontier cover, multi-chart flow and index estimate in a split presentation with adapted null Fermi charts.

The conclusion of [`Penrose.Surface.Normals.incomplete_of_trapped`](../PseudoRiemannian/Matter/EnergyConditions/PenroseSurface.lean) is that **some normal initial datum has a short null geodesic but no affinely parametrized geodesic segment through time −2/θ₀**. Segments obey the geodesic equation in every covering chart. The conclusion concerns continuation in the given spacetime.

- The surface is compact, nonempty and embedded, with two-dimensional local parametrizations and orthonormal tangents at their centres. In the optical proof the two transverse future null normals have affine extensions with closed metric duals throughout their selected charts. [The screen trace identity](../PseudoRiemannian/Matter/EnergyConditions/ScreenExpansion.lean) identifies their surface traces with the initial optical divergences. The traces must be continuous and negative.
- A product splitting ℝ × X with connected noncompact X is supplied. Verticals are future timelike and time increases with positive derivative on future timelike curves. [Finite chains of such curves](../PseudoRiemannian/Matter/EnergyConditions/PenroseFuture.lean) give a nonempty proper future. Its frontier cannot be compact. Otherwise sufficiently high and low time slices would lie wholly inside and outside the future, respectively. The frontier would project onto all of X.
- **Input to this early theorem.** `GeneratesBoundary` assumes each frontier point lies at the end of a normal null geodesic with regular optical expansion on each strict prefix, initially agreeing with the chosen normal field. Each local optical witness must be defined on its selected chart. No bound on the generator length is assumed.
- Under null convergence, [Raychaudhuri comparison](../PseudoRiemannian/Matter/EnergyConditions/PenroseGlobal.lean) bounds each such length by −2/θ₀. The region of labels and times up to these continuous bounds is compact. If every geodesic survived to its bound, the continuous endpoint image of this compact set would contain the whole closed frontier, a contradiction.
- [Continuous dependence and uniqueness of endpoints](../PseudoRiemannian/Matter/EnergyConditions/PenroseGlobalFlow.lean) follow from a supplied common C¹ lift of the geodesics to a normed phase space. [The coordinate spray](../PseudoRiemannian/Matter/EnergyConditions/PenroseGlobalSpray.lean) supplies the flow in the single-chart case. Short-time existence holds across a covering atlas by [Picard–Lindelöf](../PseudoRiemannian/Matter/EnergyConditions/PenroseGlobalExistence.lean) and [transport of the affine geodesic equation and null tangent](../PseudoRiemannian/Matter/EnergyConditions/PenroseTransport.lean).

### A conditional comparison using a scalar index form

[`Surface.InitialNormals.incomplete_of_trapped_index`](../PseudoRiemannian/Matter/EnergyConditions/PenroseIndex.lean) uses [normal fields defined only on the surface patches](../PseudoRiemannian/Matter/EnergyConditions/PenroseInitial.lean). Tangential derivatives at the centres determine the trace. Restricting the optical data to these patches preserves the initial velocities and the expansion by the chain rule. No off-surface extension is needed for this proof.

The hypothesis `GeneratesBoundaryByIndex` covers the frontier by **endpoints** of null segments with future initial directions. It imposes no maximality condition or frontier membership on their interiors. For each selected segment and every globally C¹ scalar profile vanishing at T, the assumed inequality is

$$
0 \leq \theta_0 f(0)^2 + \int_0^T \big(2(f')^2 - \mathrm{Ric}(\dot\gamma,\dot\gamma) f^2\big)\,du.
$$

The proof identifies the Ricci contraction in overlapping charts. For f(u) = T − u, null convergence gives 0 ≤ 2T + θ₀T², hence the same bound on T.

The later [direct comparison](PENROSE.md) constructs the two geometric
variations needed for this linear profile and derives the sign by ruling out
a timelike competitor. The optical comparison proves a one-corner vector
index inequality and excludes strict interior focal points. Both use the
same global argument. The [event-space construction](PENROSE_INTRINSIC.md)
provides the flow, topological splitting and temporary charts. The
[classical theorem](PENROSE_EQUIVALENCE.md) requires neither a supplied
frontier cover nor an index sign.

### A separate Schwarzschild test

[`RoundSphere.schwarzschild_trapped_sphere`](../PseudoRiemannian/Matter/EnergyConditions/TrappedSurface.lean) treats a whole two-sphere, including the poles, at fixed t and 0 < r₀ < 2M. Both future null normals normalized by dr/dλ = −1 have expansion −2/r₀. [Polar comparison](../PseudoRiemannian/Matter/EnergyConditions/TrappedSurfaceChart.lean) connects the product metric to the coordinate model. [Explicit rays](../PseudoRiemannian/Matter/EnergyConditions/TrappedSurfaceRays.lean) in the polar chart satisfy the affine geodesic equation on r₀ − 2M < λ < r₀. Their curvature scalar diverges as λ approaches r₀. Thus the rays have no continuous endpoint in any target carrying a continuous real scalar agreeing with that invariant. [A sharp comparison](../PseudoRiemannian/Matter/EnergyConditions/TrappedSurfaceIndex.lean) uses the zero extension of the scalar Ricci coefficient. Completing the square shows that the form is nonnegative for every admissible profile exactly for positive durations T ≤ r₀. The linear profile gives equality at r₀. This scalar extension makes no claim of a spacetime point at r = 0.

The [Kruskal witness](PENROSE_GEOMETRY.md#kruskal-spacetime-in-the-classical-formulation)
establishes the classical hypotheses on the Kruskal domain and deduces future
null incompleteness by both global comparisons.

## Verification

From the repository root, with the pinned Lean toolchain and SymPy installed, run

```sh
lake build PseudoRiemannian PseudoRiemannian.Test.Instantiation PseudoRiemannian.Test.Audit PseudoRiemannian.Test.FullAudit
python scripts/verify_sympy.py
python scripts/verify_adm.py
python scripts/kernel_replay.py
```

The symbolic checks exercise specific metrics, parameter choices and tensor components. The Lean proofs carry the universally quantified claims.
