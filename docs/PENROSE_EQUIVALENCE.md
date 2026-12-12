# Penrose’s theorem on a four-dimensional Lorentzian manifold

The entry points are [`C4Metric.penrose_direct` and `C4Metric.penrose_optical`](../PseudoRiemannian/Matter/EnergyConditions/PenroseClassical.lean)
in `PseudoRiemannian.Penrose`. Let M be a connected, Hausdorff, second countable
smooth four-manifold without boundary. Fix a C⁴ Lorentzian metric g and a
continuous timelike field W selecting its future. Assume

1. a noncompact set C meets every inextendible future piecewise C¹ timelike
   curve exactly once,
2. Ric(u,u) ≥ 0 whenever g(u,u) = 0, and
3. a nonempty compact boundaryless C³ two-manifold embeds as a C³ spacelike
   surface whose unaveraged mean curvature vector H is past timelike.

Then some future null normal u starts an affine geodesic with initial
velocity u and expansion θ = −g(H,u) < 0. Its lifetime T satisfies
0 < T ≤ −2/θ and it has no affine future null continuation through T.

The [focused import](../PseudoRiemannian/Penrose.lean) is `import PseudoRiemannian.Penrose`.
The Cauchy test uses curves on ℝ that are piecewise C¹ on each compact interval.
Inextendibility here excludes a limit in M at either end. A subsequence
converging to an event would not by itself give an endpoint.

## Failure of completeness for initial data

[ClassicalCompleteness](../PseudoRiemannian/Matter/EnergyConditions/ClassicalCompleteness.lean)
defines `C4Metric.FutureNullComplete` without mentioning a surface, a
particular maximal curve or a chosen affine lifetime. At every event p
and for every tangent u with g(u,u) = 0 and g(u,W) < 0, it asks for an
affinely parametrized future null geodesic with those initial data,
defined for every nonnegative parameter.

Both `penrose_not_complete_direct` and `penrose_not_complete_optical`
prove its negation from the hypotheses above, using the equivalent sign
test on observer-normalized null normals. The proof rules out the
possibility that a second geodesic with the same initial data could
continue where the first one stopped. On a shared chart, equality of
position and tangent is equivalent to equality of the two spray states.
ODE uniqueness propagates this equality in either direction on short
closed intervals. At unequal states continuity preserves inequality
locally. Connectedness then gives agreement on the common interval
[0,T). Consequently even existence through T with the original initial
data contradicts nonextension. This uniqueness argument needs neither a
Cauchy set nor a trapped surface.

## Exactly what is equivalent

Fix the metric, time orientation and spacelike embedding. Noncompactness
of C and nonemptiness and compactness of S are common background conditions.
`penrose_hypotheses_iff` identifies the three conditions with the conjunction
of compact diamonds, antisymmetry, chronological Cauchy crossing, the chart
Einstein null test and trapping on the **constructed** atlas and surface.
[The reverse conclusion bridge](../PseudoRiemannian/Matter/EnergyConditions/ClassicalConclusion.lean)
`penrose_conclusion_iff` identifies the earlier bounded event-surface conclusion
with the [manifold curve predicate](../PseudoRiemannian/Matter/EnergyConditions/ClassicalTangentConclusion.lean).
It tests the affine equation in every smooth chart and uses the manifold
derivative at zero. Both sides refer to the same bound and initial tangent.

The hypotheses do not characterize all incomplete spacetimes. The comparison
does not classify every separately supplied atlas or claim equivalence of
all definitions of a Cauchy hypersurface. The result is for timelike crossing,
with no smoothness condition on C. It does not demand uniqueness of intersection
with null curves. Neither smooth orthogonal splitting nor a smooth time function
is used.

## Starting point

This audit starts with the actual types of `SpacetimeAtlas.penrose_curves_direct`
and `penrose_curves_optical` at `c737a8a`. They are sufficient-condition
theorems in dimension four. The reference formulation here uses a connected
smooth spacetime of signature (−+++), a noncompact Cauchy hypersurface, null
Ricci convergence and a nonempty compact embedded spacelike two-surface
without boundary with both future expansions strictly negative. The target
is future affine null incompleteness. An explicit globally hyperbolic
formulation can instead include causality and compact causal diamonds.
The implication from timelike Cauchy crossing is now proved below.

## Input ledger

| Binder or field | Mathematical content after expansion | Classification and obligation |
| --- | --- | --- |
| `M`, topology, `T2Space`, `SecondCountableTopology`, `PreconnectedSpace` | Hausdorff, countable base, no separation by two open sets. The nonempty surface embeds into M, so M is nonempty. | Standard spacetime conventions. Connectedness rules out hiding noncompactness in a different component. |
| `ChartedSpace (Fin 4 → ℝ) M`, `IsManifold 𝓘(ℝ, _) ∞ M` | A chart through each event with open coordinate domains, continuous local inverses and smooth compatible changes, modelled on all of ℝ⁴. | Standard smooth boundaryless 4-manifold. Higher dimensions and low differentiability are out of scope. |
| `ι`, `A.coord`, cover, target, overlap, change | Arbitrary index type. Open partial homeomorphisms with targets exactly the metric domains. Every actual overlap is in the declared transition domain and on it the two coordinates agree by transition. | Implementation data. Taking the exact intersection avoids extra requirements off overlaps. On triple overlaps composition follows by evaluating at the same event. |
| `A.atlas.chart`, `MetricField`, `smooth_chart`, `transition` | Open domain, matrix-valued coefficients symmetric and of nonzero determinant there, entrywise C². Each transition has open source inside the first chart, maps into the second, is C³ with nonsingular derivative and pulls back the second matrix to the first. | Coordinate representation of a metric. `C4Metric.ofLorentzSignature`, `chart_smooth`, `transition` and `metricAtlas` derive these from one C⁴ bundle section. No independent choice of inverse metric. |
| `coframe`, `ConsistentTimeOrientation`, `ContinuousTimeCoframe` | Invertible matrices E with g = Eᵀ diag(−1,1,1,1) E pointwise. Transition derivatives carry the temporal dual vector into positive time. Only the four entries of row zero must be continuous. | Signature and time orientation plus representation choices. A continuous timelike reference gives time row −g(·,W)/√(−g(W,W)). No global continuous spatial frame. `consistentTimeOrientation_iff_reference` assumes the smooth cover and row continuity in its reverse construction. |
| `SmoothCover`, `MetricCover` | At each event some listed chart belongs to the smooth maximal atlas and some listed chart has C⁴ coefficients on its domain. The witnesses may differ. | Cover bookkeeping and regularity. Smooth metrics satisfy the regularity. C⁴ supplies C³ Christoffel coefficients in the quadratic jet of the Fermi map. Its C³ inverse permits C² pullback metrics. This is no proof that C⁴ is optimal. |
| `C : Set M`, `NoncompactSpace C` | The subspace topology on C is noncompact. The section need not be given as a smooth embedding. | Standard spatial condition. The proof uses the section as a topological space. |
| `CauchySection A.Before C` | Every continuous real-parametrized curve ordered by strict chronology at each pair of increasing times and having no endpoint limit at either infinity has a unique parameter in C. Chronology means a nonempty finite chain of timelike pieces. Each piece is a curve with positive-duration interval, continuous at its points, with C¹ coordinate germs and strictly future timelike derivative in every chart there. | Equivalent to the piecewise timelike test by `timelikeCauchy_iff_section`. Crossing by timelike curves alone does not assert acausality of C. |
| `CurveReaches`, antisymmetry | Reflexive finite closure of closed-interval pieces as above with g(v,v) ≤ 0 and E⁰(v) > 0. Junction velocities can differ. Mutual reachability implies equal events. | Conventional piecewise regular causality. The existing replacement theorem proves equality with finite chains of timelike and affine null legs without any global causal premise. |
| Compact diamonds | For each p,q the intersection of the future of p and past of q for that same relation is compact. | Standard in the explicit global hyperbolicity formulation. Derived from crossing by `curve_diamonds_of_timelikeCauchy`. Inclusion in a larger compact diamond by itself would only give confinement. |
| `SatisfiesNEC einstein` | For every chart point and vector k with g(k,k) = 0, G(k,k) ≥ 0. The zero vector adds a tautology. G = Ric − Rg/2, with Ric from the coordinate Levi-Civita curvature. | Equivalent to null Ricci convergence. No stress tensor or field equation hypothesis. A separate identification with another library's intrinsic curvature is a different bridge. |
| `S`, topology, compactness, nonemptiness, `EventSurface` | Topological embedding into M. At each s an ambient index and a surface chart into ℝ² containing s, with image under the embedding inside that ambient chart. Its coordinate representative is C² on the open patch and C³ at its centre. The two partial derivatives at the centre have identity Gram matrix. | Compactness, embedding and spacelikeness are standard. Open two-dimensional charts exclude boundary. The orthonormal coordinate basis is an auxiliary choice. No two-sidedness or globally labelled normals. |
| `Trapped` | There is a function θ equal to `expansionIn`. At every centre and every null v orthogonal to both tangent columns with positive temporal component, θ(v) = −Σᵢ g(∇ᵢ∂ᵢ,v) < 0. The acceleration uses second derivatives and Christoffel coefficients of the patch. | Both future expansions with the stated sign. The equality fixes θ, leaving no independent choice or uniform negative bound. |

## Conclusion and dependency checks

`BoundedIncompleteness` chooses s and a vector v in the selected chart,
requires it to be future null, normal and nonzero, fixes θ to the actual
expansion, and chooses 0 < T ≤ −2/θ. `IncompleteFrom` supplies a single
curve starting at the embedded s with coordinate derivative v. On every
closed prefix ending before T it is continuous with C² coordinate germs,
satisfies the affine geodesic equation, has null velocity and strictly
positive time component in every chart. No such arc through T can agree
on [0,T). Values of the total function away from those intervals have no
geometric meaning. This rules out extension of that ray in M. It does not
assert a curvature singularity or inextendibility of the spacetime.

The closure walk in [FullAudit](../PseudoRiemannian/Test/FullAudit.lean)
visits both types and values. It checks causal replacement against use of
the closed-graph shortcut, tracks subdivision and splicing, and requires
the complete auxiliary flow, observer, normal construction, local matching,
temporary chart, curvature transfer and finite-lifetime argument. Direct
and optical estimates must each be present on their own route and absent
from the other. The auxiliary flow rescales a timelike vector field. Its
completeness says nothing about affine completeness of a null geodesic.
No supplied focal point, ray bound, normal generator, frontier compactness,
adapted chart or incomplete ray appears among the inputs. Logical axiom
audits alone would not detect such a mathematical premise.

## Proved reductions from conventional data

| Conventional input | How the implementation obtains the earlier hypotheses | Scope |
| --- | --- | --- |
| Tangent metric | `C4Metric.form` assigns a continuous bilinear map on each tangent fibre. Its total-space section is four times continuously differentiable in the bundle of bilinear maps. `LorentzSignature` asserts a linear isomorphism in each fibre carrying it to diag(−1,1,1,1). `ofLorentzSignature` derives symmetry and injectivity. | No regular choice of these isomorphisms. Smooth section regularity implies the required finite regularity. |
| Time orientation | A section W of the tangent bundle is continuous as a map into the total space and satisfies g(W,W) < 0. `TimeOrientation.toReference` computes its components, then `canonical_inputs` derives the two covers, overlap orientation and continuity of the time row. | A timelike vector field is a conventional way to prescribe time orientation. No completeness, unit normalization, differentiability or hypersurface orthogonality is requested of W. |
| Cauchy crossing | `timelikeCauchy_iff_section` proves equivalence of the two crossing tests. One uses finitely many regular future timelike C¹ pieces per integer interval, the other continuous strictly chronological curves. A piece has extendible germs at its endpoints and allows positive affine reparametrization. Both tests exclude endpoint limits and count parameter times. | The reverse reconstruction samples both ends without convergence, interpolates by timelike pieces and applies continuity of the flow hitting time. No compact diamonds or causality enter. |
| Causality | `reaches_antisymm_of_timelikeCauchy` excludes distinct mutually reachable points by constructing incompatible timelike samples. `curveReaches_iff_of_orientation` transfers this to the piecewise relation. | `lipschitzReaches_iff_curveReaches_of_c3` proves equality of the endpoint relations. A pause has zero velocity. |
| Global closedness and diamonds | Under crossing, `closed_curve_graph_iff_local` reduces closedness to endpoint limits of confined timelike chains. `curve_diamonds_iff_closed_cauchy` proves equivalence to compact diamonds for the same relation. | First exits and escaping sequences reduce a purported failure to a violation of achronality. The constructed causal connector need not stay in the confining compact set. |
| Null convergence | `ricciAt_coordinateLift` identifies contraction in any smooth chart. `nullRicciConvergence_iff_nec` identifies nonnegativity at all null tangent vectors with the coordinate Einstein test. | The scalar multiple of g drops out on null vectors. |
| Spacelike embedding | S has boundaryless C³ charts modelled on ℝ². The C³ map is a homeomorphism onto its image and g(df(w),df(w)) > 0 for every nonzero tangent w. This gives immersion. A positive definite Gram form supplies the orthonormalizing basis change. | The induced topology is the original topology on S. Compactness and nonemptiness remain. No chosen parametrizations or normal labels enter. |
| Trapping | `embeddedSurface_trapped_iff` identifies negativity for every future null normal with g(H,H) < 0 and g(H,W) > 0. H is the normal projection of the unaveraged trace of covariant acceleration. `embeddedSurface_expansion_eq` computes −g(H,u). | These signs use the (−+++) convention. The proof also handles the inverse Gram trace in general surface coordinates. |
| Finite affine time | `lift_incomplete` lifts the actual initial velocity to a tangent u via the inverse chart differential and verifies normality against every tangent of S, future orientation, nonzero nullness and the bound at that same scale. | No independently rescaled affine parameter or assumed normalization. |

The metric entry points in `PenroseClassicalTheorem` isolate three intermediate
sufficient conditions, supplied respectively as a closed graph, compact
diamonds or a local limit property. The normal-patch argument constructs
the local property from a family of affine geodesics. The Gauss identity
is derived by differentiating energy and integrating the variation, and
the terminal velocity linearizes to the identity on the diagonal because
acceleration is quadratic in velocity.


## Removing the local endpoint assumption

[The local ODE proof](../PseudoRiemannian/Matter/EnergyConditions/ClassicalSmoothFlow.lean)
uses the Banach space of continuous paths on [0,1]. At an equilibrium
of a C² field f, the map (s,y) ↦ (s,y − s∫f(y)) has identity derivative
at zero elapsed time and the constant path. The inverse gives a C² solution
family for nearby initial states. Rescaling, uniqueness and differentiation
of the primitive recover the time derivative, including at zero.

For the geodesic spray the equilibria are (x,0). The derivative of the
position endpoint in initial velocity, divided by elapsed time, tends to
the identity. Fix a sufficiently small positive time and invert the
two-point map. This gives joint C² dependence on the two endpoints and
the affine parameter on [0,1]. A C³ metric chart suffices for this step.

[The global step](../PseudoRiemannian/Matter/EnergyConditions/ClassicalCauchyGeometry.lean)
uses the resulting Gauss identity and radial cone argument to discharge
the local condition. The main proofs go directly through closedness.
Compact diamonds are a separate consequence needed for the equivalence.
The auxiliary complete timelike flow never asserts completeness of any
affinely parametrized geodesic.

## Locally Lipschitz causal curves

[The replacement theorem](../PseudoRiemannian/Matter/EnergyConditions/ClassicalLipschitz.lean)
assumes consistent time orientation, a continuous temporal coframe row
and a cover by charts with C³ metric coefficients. A continuous arc on
a compact interval is locally Lipschitz in charts relative to that
interval. Almost everywhere in its interior the coordinate velocity
exists and is zero or future causal in every chart containing the point.

To replace such an arc, subdivide it into normal patches. Move the initial
point of each piece slightly to the timelike past. Whilst the radial
vector is future timelike, the signed squared geodesic interval has
nonpositive derivative almost everywhere by Gauss' lemma. Local Lipschitz
regularity implies absolute continuity on compact subintervals, so the
interval cannot increase to zero. Continuity of the time component keeps
the vector future directed. Pass to the limit as the initial point
returns, then join the endpoints by a causal radial geodesic or a reflexive
step. For the converse, concatenate the piecewise curves and ignore
finitely many junction times. This proves equality of reachable pairs,
without requiring the two parametrized curves to have the same image.
`lipschitz_global_hyperbolicity_of_timelikeCauchy` transfers antisymmetry
and compact diamonds. Neither Penrose estimate depends on this detour.

## Scope and checks

The metric regularity in the comparison remains C⁴. C³ suffices for the
two-point construction. Surface regularity is C³, used to build and move
the normal data. The mean curvature vector is unchanged under replacing W
and transforms by the ambient chart derivative at a common parameter germ.
The trace and expansion results cover the patch changes used in the proof.
No comparison with an independent abstract connection library is asserted.

The applications in [Instantiation](../PseudoRiemannian/Test/Instantiation.lean)
test the exact input list. The dependency audit checks the named constructions
in each proof and rejects reliance on the other estimate, an independently
computed lifetime, or the old diamond hypothesis. It also checks the local
geodesic argument separately for dependence on crossing or incompleteness.

### What the comparisons share

[PenroseRoutes](../PseudoRiemannian/Test/PenroseRoutes.lean) follows constants in
types and proof bodies, retaining project names (including private names)
without recursing through external libraries. At [95eed20](https://github.com/drdedge/pseudo-riemannian-lean/commit/95eed202f91427ba5df25307a175887a4288e34f)
the measured overlap was as follows.

| Root | Project declarations | Shared | Unique to this route |
| --- | ---: | ---: | ---: |
| `C4Metric.penrose_direct` | 1,850 | 1,716 (92.8%) | 134 |
| `C4Metric.penrose_optical` | 1,954 | 1,716 (87.8%) | 238 |

The direct estimate uses `tracedIndexForm_linear_le` and the optical
estimate uses `time_le_of_screenIndex`. Both proofs rely on the same
trapping convention, causal geometry, frontier argument and passage to
the tangent conclusion. The alternatives test the focusing argument.
They provide no independent validation of those shared steps.
Run `lake build PseudoRiemannian.Test.PenroseRoutes` to reproduce the counts.
The [unrestricted audit](../PseudoRiemannian/Test/FullAudit.lean) also
excludes [ten legacy declarations](PENROSE_LEGACY.md) from all six roots.

### Concrete test of the manifold interface

[PenroseMinkowski](../PseudoRiemannian/Examples/PenroseMinkowski.lean)
constructs the metric of signature (−,+,+,+) with the constant future
observer. Each constant-time slice is noncompact and Cauchy. Along a
timelike test curve, bounded time at one end forces all spatial coordinates
to have limits there, contradicting inextendibility. Ricci vanishes and
every event has a normalized future null tangent. Affine lines realize
all future null initial data in every smooth chart by
`geodesicAt_change_chart`. These proofs precede the application of Penrose.

The test classes are inhabited. `minkowski_timeAxis` gives an inextendible
timelike curve through each event. [PenroseSphere](../PseudoRiemannian/Examples/PenroseSphere.lean)
transports the stereographic charts on Mathlib’s unit sphere to the
required model space. Its time-zero embedding has injective differential
and positive induced metric. `round_normal` checks nullness, normalization
and orthogonality for $e_0 \pm p$ at each point $p$ of its image.

The two `minkowski_no_trapped_surface` corollaries then rule out strict
future trapping of any surface of the indicated class. Specializing them
to the round sphere uses no numerical calculation of its expansions.

A separate [local calculation](../PseudoRiemannian/Examples/PenroseSphereExpansion.lean)
differentiates the time and radius constraints to obtain a normal field
$e_0 + a p$. Its derivative along each unit tangent is $a$ times that
tangent. Taking the trace in the two tangent directions and applying
`patchExpansion_eq_neg_inner_meanCurvatureVector` yields
$-g(H,e_0 + a p) = 2a$. In particular `round_expansions` proves +2
outward and −2 inward. The audit checks that this calculation and
`round_not_trapped_local` use neither completeness nor the Penrose conclusions.

This checks the ambient inputs and shows that the incompleteness conclusion can fail when
trapping is omitted.

### Kruskal spacetime

The [Kruskal application](../PseudoRiemannian/Examples/KruskalWitness.lean)
realizes all the hypotheses on that same interface. The following commands
check the closed statements in Lean.

```lean
import PseudoRiemannian.Examples.KruskalWitness
open PseudoRiemannian.Penrose.KruskalWitness

#check kruskal_hypotheses
#check exists_two_normalized_normals
#check kruskal_normalized_expansion
#check kruskal_not_futureNullComplete
#check kruskal_not_futureNullComplete_optical
#print KruskalBoundedRay
#check kruskal_affine_bound_direct
#check kruskal_affine_bound_optical
```

With $2m=1$, write an event as $(T,y)$ with $y\ne 0$ in three spatial
coordinates. Put $X=\log |y|$ and $w=X^2-T^2$. The open domain $w>-1$
includes the horizons. The areal radius $r>0$ is the unique solution of
$(r-1)e^r=w$. In radial and spherical variables the metric is
$F(-dT^2+dX^2)+r^2d\Omega^2$, where $F=4e^{-r}/r$.
The continuous future field is $W=\partial_T$.

| Input | Construction |
| --- | --- |
| [Manifold, metric and sphere](../PseudoRiemannian/Examples/KruskalCore.lean) | Prove preconnectedness and regularity of the inverse radius. Define the metric in Cartesian coordinates, verify its Lorentz signature by a frame and embed the unit sphere in the spatial coordinates at $T=1/2$. Its differential has positive induced metric. |
| [Cauchy set](../PseudoRiemannian/Examples/KruskalCauchy.lean) | Time and both $T\pm X$ strictly increase on future timelike pieces. A curve staying on one side of zero would approach a point strictly inside the domain at one end. Bounds on all three spatial coordinates control angular motion. The time-zero slice contains unbounded spatial points. |
| [Null convergence](../PseudoRiemannian/Examples/KruskalRicci.lean) | Pull the metric back in each of the four Schwarzschild regions. Ricci covariance and the vacuum calculation give zero away from the horizons and the angular coordinate exceptions. Continuity extends the identity to every event. `kruskal_ricciAt_zero` applies to every tangent. |
| [Trapping](../PseudoRiemannian/Examples/KruskalTrapped.lean) | At $T=1/2$, $X=0$, put $r_0=rK(-1/4)$. The derivative of the inverse radius with respect to $w$ is $e^{-r}/r$. The trace along each $K_\pm=\partial_T\pm\partial_X$ equals $-2e^{-r_0}/r_0^2$. |

**The scale matters.** The coordinate normals pair with $W$ to give
$-F$, and $W$ need not be unit timelike. [KruskalNormals](../PseudoRiemannian/Examples/KruskalNormals.lean)
verifies $0<r_0<1$ and exhibits the distinct normalized representatives
$K_\pm/F$. [KruskalBound](../PseudoRiemannian/Examples/KruskalBound.lean)
shows that every future null normal with $g(u,W)=-1$ has expansion
$\theta=-1/(2r_0)$. Both comparisons therefore give a ray from this sphere
with the selected initial velocity and no continuation through an affine
endpoint $0<\lambda\le 4r_0$. This is an upper bound. The result does
not identify an endpoint in a larger spacetime or prove maximality of
the analytic extension.

[FullAudit](../PseudoRiemannian/Test/FullAudit.lean) checks that the
input proof reaches the vacuum, crossing and expansion calculations
without using the incompleteness conclusions. It checks the normalized
trace separately from the global hypotheses and requires the designated
comparison for each of the four closed applications.

### Contracting dust FLRW

The [second full example](../PseudoRiemannian/Examples/FLRWWitness.lean)
uses the open half-space $t<0$ with time orientation $W=\partial_t$ and
metric $-dt^2+a(t)^2|dx|^2$, where $a(t)=(-t)^{2/3}$. The [metric and
embedding](../PseudoRiemannian/Examples/FLRWCore.lean) use Cartesian spatial
coordinates. All smoothness claims concern negative time. The older
[FLRW chart API](../PseudoRiemannian/Solutions/FLRW.lean) asks for a scale
factor that is C² on the entire real line.

The [Cauchy proof](../PseudoRiemannian/Examples/FLRWCauchy.lean) uses
strictly increasing cosmic time. If a timelike curve missed $t=-1$,
one tail would have bounded time with a positive lower bound on the
scale factor. Monotone combinations of time and spatial coordinates then
force an endpoint in the domain. The whole slice is noncompact.

The [coordinate curvature calculation](../PseudoRiemannian/Examples/FLRWRicci.lean)
gives $R_{00}=-3\ddot a/a$, $R_{ii}=a\ddot a+2\dot a^2$ for spatial
indices and zero mixed components. In units $8\pi G=1$ with $\Lambda=0$,
[FLRWDust](../PseudoRiemannian/Examples/FLRWDust.lean) verifies
the trace-reversed dust equation as a quadratic identity for every tangent $v$.

$$
\operatorname{Ric}(v,v)=\frac{4}{3t^2}
  \left(g(v,W)^2+\tfrac12g(v,v)\right).
$$

Thus a nonzero null vector has strictly positive contraction
$4(v^0)^2/(3t^2)$. The two Penrose applications use the weak inequality.
The audit checks the strict result and the dust identity separately.

At $t=-1$, $a=1$ and $\dot a=-2/3$. The [trapped surface](../PseudoRiemannian/Examples/FLRWTrapped.lean)
is the coordinate sphere $|x|=2$. [FLRWNormals](../PseudoRiemannian/Examples/FLRWNormals.lean)
exhibits both directions at every point. [FLRWBound](../PseudoRiemannian/Examples/FLRWBound.lean)
proves these exhaust the future null normals normalized by $g(u,W)=-1$.

| Direction | Initial vector | Expansion | Penrose upper bound |
| --- | --- | ---: | ---: |
| Outward | $(1,x/2)$ | $-1/3$ | $6$ |
| Inward | $(1,-x/2)$ | $-7/3$ | $6/7$ |

Each comparison selects one ray. It gives the upper bound $6$ without
a direction assumption and $6/7$ if that ray points inward. Neither
estimate alone specifies the direction or gives an exact lifetime.

There is also a direct check on this prediction. For any future null
geodesic starting at $t=-1$ with $t'(0)=1$, the [time equation](../PseudoRiemannian/Examples/FLRWTime.lean)
gives $a(t)t'=1$, hence $(-t(\lambda))^{5/3}=1-5\lambda/3$.
Positivity of the left side forces $\lambda<3/5$. Conversely, fix
$|x_0|=2$ and $n=\pm x_0/2$. The [explicit solution](../PseudoRiemannian/Examples/FLRWExact.lean)
for $\lambda<3/5$ is

$$
q=(1-5\lambda/3)^{1/5}, \qquad t=-q^3,\qquad x=x_0+3(1-q)n.
$$

Lean verifies the initial conditions and the affine null geodesic equation
in every chart. Thus [`sphere_solution_iff`](../PseudoRiemannian/Examples/FLRWLifetime.lean)
establishes solvability on $[0,L]$ for $L\geq0$ exactly when $L<3/5$.
Geodesic uniqueness rules out earlier noncontinuation for any solution
with those data. In particular the ray selected by either Penrose proof
has lifetime $3/5$. The dependency audit checks the comparison and the
geodesic calculation separately before checking their combination.

Along each explicit ray, [the endpoint calculation](../PseudoRiemannian/Examples/FLRWLimit.lean)
gives $t\to0^-$ and $\mathrm{Ric}(W,W)=2/(3t^2)\to+\infty$ as
$\lambda\uparrow3/5$. Continuity of cosmic time already excludes any
endpoint in this manifold. The argument leaves the question of isometric
extensions to larger manifolds open.

```lean
import PseudoRiemannian.Examples.FLRWWitness
open PseudoRiemannian.Penrose.FLRWWitness

#check flrw_hypotheses
#check flrw_nullRicci_pos
#check flrw_ricci_dust
#check exists_two_normalized_normals
#check flrw_not_futureNullComplete
#check flrw_not_futureNullComplete_optical
#print FLRWBoundedRay
#check flrw_affine_bound_direct
#check flrw_affine_bound_optical
#check cosmicTime_law
#check sphere_solution_iff
#check sphere_lifetime_eq
#check sphereRay_comoving_ricci_tendsto
#check sphereRay_no_continuation
#check flrw_exact_direct
#check flrw_exact_optical
```

For mathematical context see [Penrose (1965)](https://doi.org/10.1103/PhysRevLett.14.57)
and [Senovilla and Garfinkle (2015)](https://doi.org/10.1088/0264-9381/32/12/124008).

## Normalization and independence of the embedding

The [normalized comparisons](../PseudoRiemannian/Matter/EnergyConditions/ClassicalNormalizedTheorem.lean)
`penrose_normalized_direct` and `penrose_normalized_optical` accept
`NegativeNormalizedExpansions`. This tests −g(H,u) < 0 only on the null
normals satisfying g(u,W) = −1. Both results impose that same equality
on the actual initial tangent of the incomplete geodesic. W need not
be unit. The normalization is at the initial event.

* `normalizedExpansions_iff_past` identifies this sign test with past
  timelike H. Every future null ray has exactly one such representative.
* `normalizedNullIncompleteness_iff` proves equivalence of the conclusions.
  Replacing u by ru for r > 0 gives expansion rθ and lifetime T/r. A
  putative continuation rescales back to the original affine parameter.
* [`embeddedMeanCurvature_eq_of_range_eq`](../PseudoRiemannian/Matter/EnergyConditions/ClassicalMeanReparam.lean)
  identifies the mean curvature vectors at corresponding events of any
  two admissible embeddings with equal image. An inverse on the image
  supplies the continuous change of parameters. Local left inverses
  recover the derivative and its invertibility. Extending a normal
  vector locally and using the scalar trace identity determines H itself.

## Further causal geometry

[Strong causality](../PseudoRiemannian/Matter/EnergyConditions/ClassicalCausalConvex.lean)
follows from timelike crossing under the same regularity conditions.
Every neighbourhood contains a chronological diamond about the event
whose closure is compact and still contained in the neighbourhood.
The diamonds are causally convex and form a basis. No smoothness of
the Cauchy set was added.

[Uniform subdivision](../PseudoRiemannian/Matter/EnergyConditions/ClassicalUniformSubdivision.lean)
bounds the number of pieces needed to subordinate any continuous causally
ordered path in a fixed compact set to prescribed neighbourhoods.
Use a finite cover by smaller chronological diamonds. Label subdivision
vertices by a covering diamond and jump to the final occurrence of each
label. Causal convexity keeps every skipped portion in that diamond.
At most twice the number of cover elements suffice. This bounds the
number of intervals, without a bound on their parameter widths.

[The local proper-time comparison](../PseudoRiemannian/Matter/EnergyConditions/ClassicalRadialLength.lean)
bounds every future timelike C¹ competitor confined to a normal patch
by the radial proper time. A nondegenerate competitor gives a future
timelike affine segment attaining that value. The segment stays in the
ambient metric chart and may leave the smaller patch. This is a local
ingredient towards a maximizing-geodesic argument. It does not establish
a global maximizer or a Hawking singularity theorem.

[Compact endpoint sets](../PseudoRiemannian/Matter/EnergyConditions/ClassicalSetDiamonds.lean)
P and Q confine all intermediate events to a compact set. A finite
subcover of P × Q first bounds this set by a finite union of compact
diamonds. Closedness of the causal graph then makes the incidence
relation closed in the resulting compact product. Its projection is compact.

[Proper speed](../PseudoRiemannian/Matter/EnergyConditions/ClassicalTangentLength.lean)
is √(−g(γ′,γ′)) using the manifold derivative. Its integral agrees
with the chart integral on each piece. Shrinking normal patches makes
the radial time less than one for all endpoint pairs in the smaller
neighbourhood. Uniform subdivision and additivity of the integral give
[`C4Metric.timelike_length_bounded_between_compacts`](../PseudoRiemannian/Matter/EnergyConditions/ClassicalCompactLength.lean).
One finite bound works for all future timelike curves from P to Q with
C¹ germs throughout their closed parameter intervals, including the
endpoints. No unit speed, prescribed compact image, noncompactness,
energy or trapping assumption enters this estimate. The bound is
qualitative. [HawkingPiecewise](../PseudoRiemannian/Matter/EnergyConditions/HawkingPiecewise.lean)
extends the estimate to finitely many timelike C¹ pieces. The bound is
independent of the number of corners. It does not cover general Lipschitz
causal competitors or give a sharp focusing bound.
