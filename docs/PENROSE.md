# Penrose incompleteness in a split spacetime

For the [classical theorem](PENROSE_EQUIVALENCE.md), import `PseudoRiemannian.Penrose`.
It treats a smooth four-manifold with a C⁴ Lorentzian metric and a compact C³
trapped surface. The proof constructs a topological splitting from timelike
Cauchy crossing. It requires no smooth orthogonal splitting.

This page covers earlier theorems in `PseudoRiemannian.Penrose.Surface.InitialNormals`.
The [direct index estimate](../PseudoRiemannian/Matter/EnergyConditions/PenroseTheorem.lean)
and [optical comparison](../PseudoRiemannian/Matter/EnergyConditions/PenroseOptical.lean)
give two proofs of the focusing bound. They share the causal, geodesic and compactness
arguments. See [Constructing the Penrose hypotheses](PENROSE_GEOMETRY.md)
for the contracting Milne example.

| Theorem | Geometric input for the length estimate | What Lean derives |
| --- | --- | --- |
| `penrose_of_null_fermi_charts` | A C³ surface and an atlas containing a null Fermi chart for each compact achronal null segment | Explicit variations, the required sign of the second variation, the affine bound and a future-incomplete null geodesic |
| `penrose_optical_of_null_fermi_charts` | The same surface and atlas | The full one-corner transverse index inequality, solvability of the screen Jacobi equation, absence of strict interior focal zeros and the same incompleteness conclusion |
| `penrose_of_screen_index` | Compatible local geodesic variations and parallel screens, with nonnegative transverse index on one-corner vector tests for the relevant normal segments | No strict focal point, the optical inequality, the affine bound and the same incompleteness conclusion |

The two null Fermi chart theorems make no assumption about focal points, the sign of an index form, the existence of a continuous exponential map, the existence of normal generators or the compactness of the frontier.

## Conclusion

Some future null normal labelled by a point on the surface and one of its two directions starts a geodesic with maximal future affine lifetime

$$
0<T\leq -2/\theta_0.
$$

The expansion and the affine parameter use the same initial velocity. The predicate `FiniteLifetime` supplies a single curve satisfying the affinely parametrized null geodesic equation on every closed prefix with end time less than T. It is future-directed in every chart. Every other solution with the same initial data agrees for as long as both exist. No solution with these initial data reaches T or any later time.

This is incompleteness in the given spacetime. It does not assert curvature divergence, inextendibility of the spacetime into a larger one, or achronality of the entire resulting geodesic.

## Exact scope

All three theorems use the following data.

- A four-dimensional Lorentzian [split atlas](../PseudoRiemannian/Matter/EnergyConditions/PenroseGlobal.lean) on ℝ × X with X Hausdorff, connected and noncompact. The vertical lines are future timelike, the coframes' time rows are continuous in each chart, and the time coordinate has strictly positive derivative along future timelike curves.
- Compact diamonds for [`Reaches`](../PseudoRiemannian/Matter/EnergyConditions/PenroseOrder.lean), the reflexive transitive closure of timelike pieces and directed affine null geodesic arcs. The chronological future uses finite chains of future timelike pieces.
- Null convergence. This is expressed by the Einstein tensor evaluated on null vectors. Its metric trace term vanishes in this contraction.
- A nonempty compact embedded spacelike two-surface. [InitialNormals](../PseudoRiemannian/Matter/EnergyConditions/PenroseInitial.lean) specifies null normal fields on patches. Both future directions are continuously labelled on the surface, with continuous, strictly negative expansions computed as surface traces. The labelling assumption is relevant for a nontrivial normal bundle.

The [adapted-chart property](../PseudoRiemannian/Matter/EnergyConditions/PenroseAdapted.lean) in the first two theorems is a spacetime hypothesis independent of the trapped surface. For each compact achronal future null segment, one member of the supplied atlas must contain the segment, make its affine coordinates linear, and have constant metric components and vanishing Christoffel symbols along that line, including short two-sided germs at the ends. Different segments may use different charts. Curvature away from and on the line is unrestricted by this coordinate normalization. [The surface construction](../PseudoRiemannian/Matter/EnergyConditions/PenroseAdaptedSurface.lean) transports the initial frame and constructs the two surface edges in this chart.

**Scope of these assumptions.** The first two theorems use a supplied split atlas
with adapted charts. The third takes a vector index inequality as input.
The [event-space construction](PENROSE_INTRINSIC.md) instead assembles tubes
across ordinary charts and temporarily extends the atlas. The
[classical proof](PENROSE_EQUIVALENCE.md) derives compact diamonds from the
Cauchy hypothesis and constructs the surface data without a global labelling.
The [Kruskal witness](PENROSE_GEOMETRY.md#kruskal-spacetime-in-the-classical-formulation)
applies both classical comparisons to a trapped sphere in Schwarzschild spacetime.

## Proof outline

### From compact diamonds to normal generators

1. [Openness](../PseudoRiemannian/Matter/EnergyConditions/PenroseOpen.lean) follows from stability of local timelike chords. [Push-up](../PseudoRiemannian/Matter/EnergyConditions/PenrosePushUp.lean) deforms short null arcs and propagates the result to finite chains. [Compact diamonds](../PseudoRiemannian/Matter/EnergyConditions/PenroseDiamonds.lean) give a closed causal graph. Compactness of the initial surface lets us project the graph to obtain a starting point for each frontier event.
2. If the event lies off the surface, a first timelike leg would contradict its frontier status. A [nonorthogonal first null leg or a bent null joint](../PseudoRiemannian/Matter/EnergyConditions/PenroseCorners.lean) would give a timelike shortcut. The [normal-plane calculation](../PseudoRiemannian/Matter/EnergyConditions/PenroseDirections.lean) selects a positive multiple of one of the two prescribed initial velocities.
3. Suppose all labelled solutions reach their proposed bounds. [Local continuation](../PseudoRiemannian/Matter/EnergyConditions/PenroseAtlasFlowExtend.lean) extends each slightly farther. On the resulting closed segment take the latest time causally preceding the chosen frontier event. [Rigidity and local uniqueness](../PseudoRiemannian/Matter/EnergyConditions/PenroseGenerator.lean) rule out stopping before hitting the event. Reaching the far endpoint would contradict the length estimate. This proves the required frontier cover under the survival assumption.
4. [Continuous dependence across chart changes](../PseudoRiemannian/Matter/EnergyConditions/PenroseAtlasFlow.lean) makes the image of the compact set of labels and bounded times compact. Its closed subset, the frontier, would be compact. Vertical monotonicity and the connected noncompact spatial slice imply the opposite. [Maximal continuation](../PseudoRiemannian/Matter/EnergyConditions/PenroseAtlasFlowMaximal.lean) turns the missing solution into a single future-incomplete geodesic.

### Variational length estimate

For a normal segment of length L ending outside the chronological future, push-up excludes any timelike chord between points on the segment. Work in its own adapted chart. For each of the two screen directions take a surface edge p, initial position x, tangent k to the segment, and dual normal n normalized by g(n,k) = 1. The [explicit strip](../PseudoRiemannian/Matter/EnergyConditions/PenroseFermiFormula.lean) is

$$
F(t,u,z)=x+tk+(1-t/L)\big(p(Lu)-x\big)+zn.
$$

Set z = u²b(t)/2 with smooth b vanishing at both ends. This keeps the initial point on the surface and the final point fixed. The [second variation](../PseudoRiemannian/Matter/EnergyConditions/PenroseVariation.lean) is computed using the pullback connection. If its integral were negative, a [longitudinal correction](../PseudoRiemannian/Matter/EnergyConditions/PenroseDeformSmooth.lean) would distribute the negativity along the entire segment. Uniform control then gives a timelike competitor.

Adding the two nonnegative integrals uses the [boundary trace](../PseudoRiemannian/Matter/EnergyConditions/PenroseScreenEdge.lean) and [tidal curvature trace](../PseudoRiemannian/Matter/EnergyConditions/PenroseScreenIndex.lean). Null convergence gives

$$
0\leq 2L + \theta_0 L^2 - \int_0^L (L-t)^2\,\mathrm{Ric}(k,k)\,dt
\leq 2L + \theta_0 L^2.
$$

Hence L ≤ −2/θ₀. The proof uses only the two required screen profiles and their longitudinal corrections.

### Optical comparison in the same atlas

For a segment whose endpoint lies outside the chronological future of the entire surface, the optical argument needs the index sign for every transverse field with one possible corner. The two scalar estimates in the direct proof do not suffice. Write \(M\) for the symmetric initial shape matrix and \(R\) for the symmetric tidal matrix in the parallel screen. The [surface Hessian](../PseudoRiemannian/Matter/EnergyConditions/PenroseVectorBoundaryAdapted.lean) supplies the full quadratic boundary term, including mixed directions. Its trace is the initial expansion. The [tidal trace](../PseudoRiemannian/Matter/EnergyConditions/PenroseVectorTidal.lean) is the null Ricci contraction.

For \(0<s<L\), let \(W\) be a continuous screen field with two C¹ pieces meeting at \(s\), and \(W(L)=0\). The [index inequality](../PseudoRiemannian/Matter/EnergyConditions/PenroseVectorSign.lean) is

$$
0\leq \langle MW(0),W(0)\rangle+
\int_0^s\left(|W'|^2-\langle RW,W\rangle\right)\,dt+
\int_s^L\left(|W'|^2-\langle RW,W\rangle\right)\,dt.
$$

1. For smooth pieces, [construct two actual variations](../PseudoRiemannian/Matter/EnergyConditions/PenroseVectorJet.lean) agreeing at the corner for every variation parameter. The velocities at the corner may differ. If the sum were negative, [longitudinal corrections](../PseudoRiemannian/Matter/EnergyConditions/PenroseCornerDeformIntegral.lean) with a common corner value would make both pieces timelike, contradicting the endpoint condition.
2. [Smooth approximation](../PseudoRiemannian/Matter/EnergyConditions/PenroseApprox.lean) preserves the three prescribed values and passes the index inequality to the original C¹ pieces.
3. [Solve the matrix equation](../PseudoRiemannian/Matter/EnergyConditions/PenroseJacobiIVP.lean) \(J''=-RJ\) with \(J(0)=I\), \(J'(0)=M\). If the screen matrix is singular at an interior time, [reverse uniqueness](../PseudoRiemannian/Matter/EnergyConditions/PenroseFocalMatrix.lean) gives a nonzero field vanishing there with nonzero speed. Cutting that field off and perturbing it yields a [strictly negative one-corner test](../PseudoRiemannian/Matter/EnergyConditions/PenroseFocal.lean), contradicting step 2.
4. [Wronskian conservation and Riccati comparison](../PseudoRiemannian/Matter/EnergyConditions/PenroseJacobi.lean) yield the time bound on strict prefixes. The terminal point itself may be focal. This argument concerns the projected Jacobi equation. It does not identify the matrix with a derivative of the normal exponential map.

## Reproduction

Use the pinned Lean toolchain and Mathlib revision, then run

```sh
lake build PseudoRiemannian.Matter.EnergyConditions.PenroseOptical
lake build PseudoRiemannian PseudoRiemannian.Test.Instantiation PseudoRiemannian.Test.Audit PseudoRiemannian.Test.FullAudit
python scripts/kernel_replay.py --jobs 3
```
