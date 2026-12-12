# Penrose incompleteness from event-space data

The entry points in [PenroseIntrinsicTheorem](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicTheorem.lean)
are `SpacetimeAtlas.CauchyData.penrose_intrinsic_direct` and
`penrose_intrinsic_optical` in `PseudoRiemannian.Penrose`. Each gives a
point $s$ on the supplied surface and a nonzero future null normal $v$.
The affine null geodesic starting there with that velocity has a finite
positive lifetime $T\leq -2/\theta_s(v)$, where $\theta_s(v)<0$ is the
expansion in that direction. The bound refers to the same initial vector
as the geodesic. Rescaling the initial velocity changes the affine scale.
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
  Equivalently, [`of_curve_section`](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicCurveSection.lean)
  accepts both causal hypotheses for finite piecewise C¹ causal curves.
  A supplied noncompact set meets each continuous strictly chronologically
  ordered real-parameter curve without an endpoint limit at either end
  in exactly one parameter. [Achronality](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicSection.lean)
  follows by attaching endless flow orbits at the ends of a hypothetical
  timelike path between two points on the set.
* [EventSurface](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextSurface.lean)
  specifies a compact nonempty embedded surface, with C² parametrizations
  that are C³ at the centres and an orthonormal tangent pair there.
  [Trapped](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicPairTrapped.lean)
  asks that $-\sum_{i=1}^2 g(\nabla_{e_i}e_i,v)<0$ at every centre for
  every future null normal $v$. The vectors $e_i$ are the tangent vectors
  of the patch. The user supplies no normal fields, labelling or trace
  continuity proof.
* `TubeCondition` tests injective achronal affine null segments starting
  normally and ending outside the surface's chronological future. The
  construction may use multiple background charts along a segment.
  [The comparison](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicFermi.lean)
  still requires the final tube coordinates to occur in one atlas chart.
  The chart and tube may depend on the segment.
  The older `RegularArcCharts` condition, requiring a C⁴ chart and closure
  under regular reparametrizations for every achronal null segment,
  implies this input by `tubeCondition_of_regular`.

The [earlier entry points](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextTheorem.lean)
`penrose_direct` and `penrose_optical` remain available for explicit
normal fields with local pair data.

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
4. An [observer on the full atlas](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicObserver.lean)
   fixes the scale of both future null normals by pairing to −1. The
   [normal construction](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicPairExistence.lean)
   and [matching proof](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicMatch.lean)
   allow the order to change between patches. The boundary trace identity
   transfers the trapping sign to the differentiated normal fields.
5. The [local ordering argument](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextLocalLabels.lean)
   takes a finite subcover of the surface. Within each patch the flow of
   the initial data over the time intervals $[0,-2/\theta(a)]$ has compact
   image if every normal survives to its bound. These compact images would
   cover the closed frontier of the chronological future, contradicting
   noncompactness of that frontier. The direct index estimate and the
   optical Jacobi comparison supply the bound independently.

## Scope of the additional constructions

**Causality.** [The replacement proof](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicReplacement.lean)
establishes `curveReaches_iff_of_orientation` using consistent time
orientation and continuous time coframes. It uses neither graph closedness
nor compactness of diamonds. Here `CurveReaches` uses finite concatenations
of C¹ causal pieces whose temporal component is strictly positive.
Each piece has C¹ chart germs at both endpoints. Distinct pieces need
not have matching velocities. The result does not cover arbitrary locally
Lipschitz causal curves.

* [Push-up](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicCausal.lean)
  reduces the problem to achronal subarcs with null velocity through both endpoints.
* [First variation](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicCausalVariation.lean)
  and a [positive integrating factor](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicCausalWeight.lean)
  give a weighted momentum equation. [Raising the index](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicCausalVelocity.lean)
  gives a C¹ rescaled velocity.
* [Affine reparametrization](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicAffine.lean)
  produces a C² curve up to the endpoints. [The coordinate equation](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicEuler.lean)
  and [chart transport](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicLift.lean)
  replace each sufficiently short achronal subarc by an affine null arc with
  the same endpoints. Chronologically related endpoints already have a
  timelike chain.

**Transport and coordinates.** [Parallel frames](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextTransportArc.lean)
exist along a compact null arc from an invertible initial frame with the
velocity as first column. Their Gram matrices are preserved and arbitrary
finite subdivisions agree after a chart change.
[The Fermi splice](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextTube.lean)
preserves the central value and first two derivatives across a chart
transition. [Finite assembly](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicSplice.lean)
glues the local tubes by matching their germs near each switch. The result
is an open partial homeomorphism on a neighbourhood of the entire axis
with one positive radius. Agreement with the end charts near the endpoints
handles the two-sided flatness required for comparison. The [one-chart construction](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicSpliceSingle.lean)
also fits this interface.

[`NullArc.exists_regular_tube`](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicTubeCover.lean)
constructs a tube along a compact injective affine null arc given a C⁴
metric chart at each point of the arc. This regularity condition on the
metric is separate from `SmoothCover`. The proof constructs an
[overlapping subdivision](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicSubdivision.lean),
[local jets](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicSpliceShift.lean)
and [frame changes](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicSpliceAlign.lean).
[Parallel uniqueness](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicSpliceFrames.lean)
propagates agreement from a single switch to its entire overlap. The
assembled tube is C³ with nonsingular derivative along its axis.

The outstanding step is realizing the inverse tube coordinates in an
atlas. As a sufficient condition, `tubeCondition_of_cover` takes a C⁴
metric cover of the event space and `RealizesRegularTubes`. That closure
property requires a chart, possibly different for each tube, realizing the inverse near the whole axis
of **every** regular spliced tube along each injective achronal null arc.
The surface-specific `TubeCondition` only needs one tube per competing
normal segment, but tests all positive scalings of its initial velocity.
This is a genuine restriction on the chart family. The same chart cannot
send two different positive multiples of one velocity at the same event
to the unit coordinate velocity. A [separate transfer argument](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicFermiExtension.lean)
allows a temporary atlas extension for each competing segment in the direct
and optical bounds. It transports null convergence using covariance and
requires compatible time data on the extension. Its one-extra-chart route
still assumes a C⁴ background chart on the full segment. It does not construct the
extension or automatically insert the assembled chart into the original atlas.

**Normal geometry.** [The fibre calculation](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextBundle.lean)
constructs two and only two future null normals normalized by a future
timelike observer. [Patchwise Gram–Schmidt](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextBundleLocal.lean)
constructs both C¹ representatives for a C¹ observer, and the [local trace](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextBundleExpansion.lean)
is continuous. [Trace transport](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextBundleCovariance.lean)
compares ambient charts for a fixed surface parametrization.
[Parameter recovery](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicReparam.lean)
uses a local inverse to relate the independent surface coordinates.
[Trace invariance](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicTrace.lean)
and [covariance across the two changes](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicExpansion.lean)
identify the trace of each matched germ. This proves
[`LocalPairs`](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicLocalPairs.lean)
on compact neighbourhoods. Given those local orderings, the [space of initial labels](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextLabelSpace.lean)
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
They also check the causal replacement proof for circular use of the earlier
closed-graph and compact-diamond results, and the multi-chart proof for the
subdivision, frame alignment and local jet construction.
