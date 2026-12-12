# Which Penrose hypotheses remain?

This audit starts with the actual types of `SpacetimeAtlas.penrose_curves_direct`
and `penrose_curves_optical` at `c737a8a`. They are sufficient-condition
theorems in dimension four. The reference formulation here uses a connected
smooth spacetime of signature (−+++), a noncompact Cauchy hypersurface, null
Ricci convergence and a nonempty compact embedded spacelike two-surface
without boundary with both future expansions strictly negative. The target
is future affine null incompleteness. An explicit globally hyperbolic
formulation can instead include causality and compact causal diamonds.
Equivalence to the Cauchy-only formulation requires a proof of that implication.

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
| `CauchySection A.Before C` | Every continuous real-parametrized curve ordered by strict chronology at each pair of increasing times and having no endpoint limit at either infinity has a unique parameter in C. Chronology means a nonempty finite chain of timelike pieces. Each piece is a curve with positive-duration interval, continuous at its points, with C¹ coordinate germs and strictly future timelike derivative in every chart there. | Needs comparison with tests by inextendible timelike curves. Crossing by timelike curves alone does not assert acausality of C. |
| `CurveReaches`, antisymmetry | Reflexive finite closure of closed-interval pieces as above with g(v,v) ≤ 0 and E⁰(v) > 0. Junction velocities can differ. Mutual reachability implies equal events. | Conventional piecewise regular causality. The existing replacement theorem proves equality with finite chains of timelike and affine null legs without any global causal premise. |
| Compact diamonds | For each p,q the intersection of the future of p and past of q for that same relation is compact. | Standard in the explicit global hyperbolicity formulation. Extra input relative to Cauchy alone. Inclusion in a locally Lipschitz diamond gives confinement only. Closedness of the smaller diamond still needs proof. |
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
| Causality | `reaches_antisymm_of_timelikeCauchy` excludes distinct mutually reachable points by constructing incompatible timelike samples. `curveReaches_iff_of_orientation` transfers this to the piecewise relation. | The forward conversion to a locally Lipschitz curve permits zero velocity almost everywhere as an alternative to future causal velocity. Equality with the full Lipschitz relation is a separate question. |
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
