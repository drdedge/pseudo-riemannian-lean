# Constructing the Penrose hypotheses

The [classical theorem](PENROSE_EQUIVALENCE.md) treats dimension four, a C⁴
Lorentzian metric and a C³ trapped surface. The examples below exercise
different parts of the formalization.

## Minkowski space in the classical formulation

In [`PseudoRiemannian.Penrose.Minkowski`](../PseudoRiemannian/Examples/PenroseMinkowski.lean),
the constant-time slices are Cauchy, the zero slice is noncompact, and null
convergence holds. `minkowski_futureNullComplete` proves future null completeness.
Consequently `minkowski_no_trapped_surface_direct` and
`minkowski_no_trapped_surface_optical` exclude a nonempty compact boundaryless
C³ spacelike embedded two-surface with both future null expansions negative.
This tests the background hypotheses and the completeness definition.

## Kruskal spacetime in the classical formulation

The [Kruskal witness](../PseudoRiemannian/Examples/KruskalWitness.lean) treats
the Schwarzschild model with $2m=1$ on the domain $T^2-X^2<1$. In the namespace
`PseudoRiemannian.Penrose.KruskalWitness`, `kruskal_hypotheses` records that
the slice $T=0$ is noncompact and Cauchy, null convergence holds throughout
the domain, and the round sphere at $T=1/2$, $X=0$ has two negative normalized
future null expansions. The Ricci tensor vanishes also on the horizons.
`kruskal_not_futureNullComplete` and `kruskal_not_futureNullComplete_optical`
apply the direct and optical proofs of the classical theorem to deduce future
null incompleteness.

## Contracting dust in the classical formulation

[FLRWWitness](../PseudoRiemannian/Examples/FLRWWitness.lean) gives a second
instance of the manifold theorem. The slice $t=-1$ is noncompact and
Cauchy. Its radius-two sphere is trapped. Whereas the Kruskal metric has
zero Ricci tensor, the [FLRW metric](../PseudoRiemannian/Examples/FLRWRicci.lean)
has positive Ricci contraction on every nonzero null tangent. See the
[comparison of normalized directions](PENROSE_EQUIVALENCE.md#contracting-dust-flrw)
and the separate [exact lifetime proof](../PseudoRiemannian/Examples/FLRWLifetime.lean)
for the two rays from every sphere point.

## Contracting Milne quotient

The [Milne example](../PseudoRiemannian/Matter/EnergyConditions/PenroseMilnePenrose.lean) has event space
$M=\mathbb R\times(\mathbb R\times(\mathbb R/\mathbb Z)^2)$.
Write $\tau=e^{-t}$ for remaining proper time along each comoving line. The metric in lifted coordinates is

$$
-d\tau^2+dx^2+\tau^2dy^2+dz^2.
$$

The periodic coordinates are rapidity $y$ and displacement $z$. In [inertial coordinates](../PseudoRiemannian/Matter/EnergyConditions/PenroseMilneWedge.lean) an event lifts to $(-\tau\cosh y,x,\tau\sinh y,z)$. On overlaps the lifts differ locally by a Lorentz boost and a translation. The [atlas](../PseudoRiemannian/Matter/EnergyConditions/PenroseMilneAtlas.lean) uses the Minkowski metric restricted to open chart images, and its null Ricci contraction is zero.

### Causal diamonds

For the two shortest circle distances $d_y,d_z$, future causal reachability is equivalent to $\tau_q\leq\tau_p$ and

$$
(x_q-x_p)^2+d_z^2+2\tau_p\tau_q(\cosh d_y-1)\leq (\tau_p-\tau_q)^2.
$$

The [lift criterion](../PseudoRiemannian/Matter/EnergyConditions/PenroseMilneCausalLift.lean) includes ties at antipodes. A causal curve in an inertial chart has a causal chord, and the [forward comparison](../PseudoRiemannian/Matter/EnergyConditions/PenroseMilneCausalComparison.lean) handles changes of chart. Conversely, [project the straight chord](../PseudoRiemannian/Matter/EnergyConditions/PenroseCausalCurveMilne.lean) between suitable lifts in the convex wedge. This proves equality of the finite-chain relation, the lifted inequality and reachability by finite concatenations of regular future-directed C¹ causal curves, including the reflexive case.

The inequality bounds axial displacement by the proper-time difference. The remaining spatial directions are compact and the condition is closed. Hence every diamond is compact. For general models the [local compact graph criterion](../PseudoRiemannian/Matter/EnergyConditions/PenroseCausalCurve.lean) transfers diamond compactness under an additional local hypothesis.

### Two focusing estimates and an explicit lifetime

At $\tau=1,x=0$ the [compact torus](../PseudoRiemannian/Matter/EnergyConditions/PenroseMilneTrapSurface.lean) has initial null normals $(\cosh y,\pm1,-\sinh y,0)$ and expansion $-1$ in both directions. Zero connection in inertial coordinates and [angular rigidity](../PseudoRiemannian/Matter/EnergyConditions/PenroseMilneTrapStraight.lean) keep each normal segment in its initial chart. General null arcs need not remain in that chart.

| Declaration in `PseudoRiemannian.Penrose.Milne` | Conclusion |
| --- | --- |
| `milne_penrose` | The direct comparison gives a normal of finite lifetime $0<T\leq 2$. |
| `milne_penrose_optical` | The optical comparison gives the same bound. |
| `exact_lifetime` | Every label has existence interval $[0,1)$ for nonnegative affine times. |

The comparisons share the global incompleteness proof. The [explicit solutions](../PseudoRiemannian/Matter/EnergyConditions/PenroseMilneTrapLifetime.lean) have $\tau=1-\lambda$ and $x=\pm\lambda$. Continuity at $\lambda=1$ would force a vanishing exponential. The [dependency check](../PseudoRiemannian/Test/FullAudit.lean) requires each application to use the corresponding general theorem and rejects dependencies on the exact lifetime theorems. The example separates finite affine lifetime from curvature blow-up. It says nothing about an extension into a larger spacetime.

## Moving beyond a supplied product

[FlowGeometry](../PseudoRiemannian/Matter/EnergyConditions/PenroseSpacetime.lean) starts with a metric atlas on a Hausdorff event space, a complete continuous flow with future timelike orbits, open chronological pasts and futures, compact causal diamonds, causal antisymmetry, and both push-up laws. Its spatial condition says that for every compact set some orbit misses it. This is equivalent to noncompactness of a section once a splitting exists.

1. [Compact diamonds](../PseudoRiemannian/Matter/EnergyConditions/PenroseClockDiamonds.lean) give a closed causal graph, and antisymmetry excludes timelike loops.
2. On a nonempty separable space, the [clock construction](../PseudoRiemannian/Matter/EnergyConditions/PenroseSplitFlowClock.lean) uses weighted sums of bounded causal thresholds on a countable dense family of flow lines. The forward and reversed scores agree on a section. The [Cauchy property](../PseudoRiemannian/Matter/EnergyConditions/PenroseSplitFlowCauchy.lean) means every continuous, strictly chronological real-parametrized curve with no endpoint in either direction meets the section exactly once.
3. The [hitting time](../PseudoRiemannian/Matter/EnergyConditions/PenroseSplitFlow.lean) is continuous. The flow gives a homeomorphism from the product to the event space. Pulling back the original charts preserves the curve equations, orientation and causal relation. The [chronology theorem](../PseudoRiemannian/Matter/EnergyConditions/PenroseChronology.lean) no longer requires the time coordinate to increase differentiably along every timelike curve.
4. For a connected space, use `FlowGeometry.cauchy` to select the section and `FlowGeometry.incomplete` for a compact C³ trapped surface in the transported atlas with continuous initial data and continuous negative expansions. This also requires continuous time-coframe rows, null convergence and the ordinary chart coverage below. [IncompleteAt](../PseudoRiemannian/Matter/EnergyConditions/PenroseSpacetimeLifetime.lean) expresses nonextension of the resulting affine null ray directly on the original event space.

The splitting is topological. The [event-space proof](PENROSE_INTRINSIC.md)
constructs a complete timelike flow. The [Cauchy argument](../PseudoRiemannian/Matter/EnergyConditions/ClassicalCauchyGeometry.lean)
derives the causal hypotheses from timelike Cauchy crossing with the regularity
specified in the classical theorem. Smooth orthogonal splitting from abstract
global hyperbolicity remains open.

## Constructing adapted coordinates

[RegularArcCharts](../PseudoRiemannian/Matter/EnergyConditions/PenroseRegularCharts.lean) asks that each compact achronal null segment of positive length be contained in an ordinary chart with C⁴ metric and that the atlas contain its C³ reparametrizations. Equality of metric values is needed only on the domain of each reparametrization. Causal antisymmetry implies injectivity of the segment.

The [construction](../PseudoRiemannian/Matter/EnergyConditions/PenroseFermiJetExistence.lean) extends the geodesic a little at each endpoint and solves a linear matrix ODE for a parallel frame with the velocity as first column. Its transverse quadratic correction cancels the connection on the axis. Compactness and injectivity produce a single [C³ tube with C³ inverse](../PseudoRiemannian/Matter/EnergyConditions/PenroseTubeSmooth.lean). The metric components are constant on the axis, with all Christoffel symbols zero there. No specific null tetrad normalization is claimed. The later [multi-chart construction](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicTubeCover.lean)
needs a C⁴ metric chart at each point of the compact injective affine null arc.
It glues local tubes across chart changes. The [temporary atlas extension](PENROSE_INTRINSIC.md)
removes the requirement that the original atlas already contain the resulting chart.

## Verification

```sh
lake build PseudoRiemannian.Matter.EnergyConditions.PenroseMilnePenrose PseudoRiemannian.Matter.EnergyConditions.PenroseSpacetime
lake build PseudoRiemannian PseudoRiemannian.Test.Instantiation PseudoRiemannian.Test.Audit PseudoRiemannian.Test.FullAudit
python scripts/kernel_replay.py --jobs 3
```
