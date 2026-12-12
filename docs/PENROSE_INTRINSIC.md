# Penrose incompleteness from event-space data

The two entry points in [PenroseNextTheorem](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextTheorem.lean)
are `SpacetimeAtlas.CauchyData.penrose_direct` and `penrose_optical` in
`PseudoRiemannian.Penrose`. Each constructs a future null geodesic from a
normal to the supplied surface. If its initial expansion is $\theta(a)<0$,
the geodesic has finite positive affine lifetime $T\leq -2/\theta(a)$.
[IncompleteFrom](../PseudoRiemannian/Matter/EnergyConditions/PenroseSpacetimeLifetime.lean)
records the event, chart and initial velocity. It gives an affine null arc on
every closed interval $[0,t]$ with $t<T$ and rules out any null arc through
$T$ agreeing with it on $[0,T)$. The older `IncompleteAt` conclusion follows
by forgetting the initial velocity.

## Inputs to the two proofs

* The event space is Hausdorff, second countable and preconnected. Its
  four-dimensional spacetime atlas contains a
  [smooth covering family](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextSmoothCover.lean)
  in the maximal atlas of the given Mathlib manifold. Additional charts
  used in the Fermi argument can have C³ transition maps. Time orientation agrees on overlaps and the
  temporal coframe components are continuous.
* [CauchyData](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextCauchy.lean)
  requires null convergence, antisymmetry and compact diamonds for `Reaches`,
  the finite-chain relation built from timelike curves and affine null arcs.
  A noncompact achronal set meets every continuous strictly chronologically
  ordered real-parameter curve without an endpoint limit at either end
  in exactly one parameter.
* [EventSurface and NormalGerms](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextSurface.lean)
  specify a compact nonempty embedded surface, with C² parametrizations that
  are C³ at the centres, an orthonormal tangent pair there, and two transverse
  future null normal germs. Each expansion is the trace of the covariant
  derivative in that basis. Both must be strictly negative.
* `LocalPairs` requires the two initial velocities and the matching traces
  to be continuous in some local ordering on compact neighbourhoods.
  Different neighbourhoods can order the same pair differently. The fields
  used to differentiate at a centre retain their own ordering as germs.
* `RegularArcCharts` requires each compact achronal null segment to fit in
  one chart with a C⁴ metric and closure under the indicated regular
  reparametrizations. This is the main remaining restriction on the atlas.

## What the proofs construct

1. [Local future timelike vectors](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextField.lean)
   are transported into common tangent spaces. A [smooth partition of unity](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextFieldGlobal.lean)
   gives a C² field. The sum stays strictly timelike even when some weights
   vanish. The [tangent-bundle section](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextFieldTangent.lean)
   has these components in every selected smooth chart. The flow is built
   on this subatlas and its timelikeness is then transferred to every chart
   in the original atlas.
2. [Positive rescaling](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextCompleteScaled.lean)
   bounds the absolute derivative of a proper exhaustion by one. On any finite
   time interval the trajectory therefore stays in a compact sublevel set.
   [Continuation](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextComplete.lean),
   uniqueness and local joint continuity produce a [complete timelike flow](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextCompleteAtlas.lean).
   This flow concerns the auxiliary timelike vector field. It makes no
   completeness assumption about affine null geodesics. The
   [locally Lipschitz version](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextCompleteLipschitz.lean)
   also supplies the local existence and uniqueness needed by the
   compact-tail continuation criterion.
3. [Chronological openness and push-up](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextCausal.lean)
   are proved on the event space. A limit of an orbit at either end would be
   fixed by the unit time shift, contradicting chronology.
   [The section](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextCausalFlow.lean)
   thus meets each orbit. The resulting map $(t,x)\mapsto\phi_t(x)$ is a
   homeomorphism from $\mathbb R\times C$ to the original event space.
   The separate `splitting_of_section` result needs neither curvature nor
   compact diamonds. Smooth orthogonal splitting remains open.
4. The [local ordering argument](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextLocalLabels.lean)
   takes a finite subcover of the surface. Within each patch the flow of
   the initial data over the time intervals $[0,-2/\theta(a)]$ has compact
   image if every normal survives to its bound. These compact images would
   cover the closed frontier of the chronological future, contradicting
   noncompactness of that frontier. The direct index estimate and the
   optical Jacobi comparison supply the bound independently.

## Scope of the additional constructions

**Causality.** Under the stated finite-chain assumptions, `curve_iff`
identifies reachability with finite concatenations of future causal C¹
pieces with strictly positive temporal component. The converse route from
compact diamonds for those pieces alone still requires a proof of local
replacement or closedness of the finite-chain graph. See
[PenroseNextCausalCurve](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextCausalCurve.lean).

**Transport and coordinates.** [Parallel frames](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextTransportArc.lean)
exist along a compact null arc from an invertible initial frame with the
velocity as first column. Their Gram matrices are preserved and arbitrary
finite subdivisions agree after a chart change.
[The Fermi splice](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextTube.lean)
preserves the central value and first two derivatives across a chart
transition. [One-seam assembly](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextTubeAssembly.lean)
requires compatible endpoint maps. The remaining step is to construct
regular extensions on open overlaps for all pieces, assemble an entire
tube and supply its coordinates to the comparison argument. Off-axis
representatives can depend on the cutoff.

**Normal geometry.** [The fibre calculation](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextBundle.lean)
constructs two and only two future null normals normalized by a future
timelike observer. [Patchwise Gram–Schmidt](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextBundleLocal.lean)
constructs both C¹ representatives for a C¹ observer, and the [local trace](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextBundleExpansion.lean)
is continuous. [Trace transport](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextBundleCovariance.lean)
compares ambient charts for a fixed surface parametrization. Identifying
tangent planes and traces for independently chosen surface patches remains
necessary to deduce `LocalPairs` from the surface alone. Given those local
orderings, the [space of initial labels](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextLabelSpace.lean)
admits a compact Hausdorff topology for which the initial data and expansion
are continuous. It is the quotient topology from the disjoint union of the
local pairs. No global continuous choice of a sheet is required.

## Regression checks

* [Reflected inertial charts](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextFieldExample.lean)
  test a nonidentity Jacobian and a future timelike sum.
* [Transport across a reflection](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextTransportTest.lean)
  produces the same vector at time two whether the switch occurs at time
  zero or time one.
* [Translated Minkowski charts](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextTubeExample.lean)
  check open-end agreement on a uniform neighbourhood of one seam.
* [The Milne torus](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextMilne.lean)
  instantiates both local-ordering proofs for every pointwise permutation
  of the two normal fields. The bound is two. Its exact lifetime of one
  comes from the separate [explicit solution](PENROSE_GEOMETRY.md).
  These tests use the split Milne atlas. They do not instantiate the
  entire event-space theorem.

Run `lake build PseudoRiemannian PseudoRiemannian.Test.Instantiation PseudoRiemannian.Test.Audit PseudoRiemannian.Test.FullAudit`.
The dependency checks require each comparison to use its designated proof
and reject dependencies on the other comparison or on the explicit lifetime.
