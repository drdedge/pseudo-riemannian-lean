# Conditional Penrose results and the classical theorem

Use the [Penrose entry point](../PseudoRiemannian/Penrose.lean) for the
four-dimensional theorem. This example prints both the quantitative
statement and the initial value formulation with their implicit parameters.

```lean
import PseudoRiemannian.Penrose

open PseudoRiemannian.Penrose

#check @C4Metric.penrose_direct
#check @C4Metric.penrose_optical
#check @C4Metric.penrose_normalized_direct
#check @C4Metric.penrose_normalized_optical
#check @C4Metric.penrose_not_complete_direct
#check @C4Metric.penrose_not_complete_optical
```

The [assumption ledger](PENROSE_EQUIVALENCE.md) explains the smooth
spacetime, C⁴ metric, C³ surface and timelike Cauchy condition. The
direct and optical proofs differ in the focusing estimate. They share
the rest of the global argument.

## Compatibility boundary

Earlier conditional theorems remain available to existing clients. Some
of their modules also contain essential lemmas. For instance, the classical
proof uses the noncompact frontier argument from
[`PenroseGlobal`](../PseudoRiemannian/Matter/EnergyConditions/PenroseGlobal.lean)
but bypasses that file's conditional theorem. Likewise, the
[Milne example](../PseudoRiemannian/Matter/EnergyConditions/PenroseMilnePenrose.lean)
proves `NormalCharts` for its specific atlas and applies a split theorem.

The distinction is enforced at the level of **proof dependencies**.
Importing the entry point still makes the earlier names visible.
The following declarations are excluded from all six classical proofs
above. Names are relative to `PseudoRiemannian.Penrose`.

| Earlier declaration | What the earlier interface provides or requires | How the classical proof proceeds |
| --- | --- | --- |
| [`null_geodesic_incompleteness`](../PseudoRiemannian/Matter/EnergyConditions/PenroseGlobal.lean) | An implication given a product model, a vertical future, continuous endpoints and boundary generators with regular optics. | Derive a topological product from the Cauchy set and a complete auxiliary timelike flow. Apply the compactness contradiction with the proved comparison bound. |
| [`SplitAtlas.RegularOpticsAt`](../PseudoRiemannian/Matter/EnergyConditions/PenroseGlobal.lean) | A regular twist-free affine null congruence giving the expansion locally on the generator. | Use a traced index comparison or a projected Jacobi equation. The latter does not assume regularity of such a congruence. |
| [`SprayLift`](../PseudoRiemannian/Matter/EnergyConditions/PenroseGlobalFlow.lean) | A common phase space with a C¹ spray, initial states and a lift of each segment. | Establish endpoint dependence along segments in overlapping metric charts. |
| [`Surface.InitialNormals.GeneratesBoundaryByIndex`](../PseudoRiemannian/Matter/EnergyConditions/PenroseIndex.lean) | A normal generator with a nonnegative index condition for every frontier point. | Under the temporary survival assumption, cover the frontier and derive the required estimate by varying segments that stay outside the chronological future at their endpoint. |
| [`Surface.InitialNormals.NormalCharts`](../PseudoRiemannian/Matter/EnergyConditions/PenroseChronology.lean) | Adapted charts in the supplied split atlas for the relevant normal segments. | Extend the atlas temporarily for each segment and transfer the estimate. |
| [`SplitAtlas.RegularArcCharts`](../PseudoRiemannian/Matter/EnergyConditions/PenroseRegularCharts.lean) and [`SpacetimeAtlas.RegularArcCharts`](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextSurface.lean) | A single C⁴ chart covering each relevant achronal null arc, with suitable reparametrizations in the atlas. | Subdivide the arc and splice local constructions from a cover by C⁴ metric charts. |
| [`SpacetimeAtlas.RealizedTube`](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicFermi.lean) and [`SpacetimeAtlas.RealizesRegularTubes`](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicTubeCover.lean) | An original chart realizing the tube coordinates, or a closure property supplying the inverse germs along regular axes. | Construct a regular tube and adjoin its own chart, metric and time orientation. |
| [`SpacetimeAtlas.EventSurface.TubeCondition`](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicTheorem.lean) | Realized tubes for injective achronal normal arcs ending outside the surface's chronological future. | Construct the auxiliary charts locally, with no closure condition on the original atlas. |

## Reproducing the exclusion check

Run `lake build PseudoRiemannian.Test.FullAudit` from the repository root.
[`FullAudit.lean`](../PseudoRiemannian/Test/FullAudit.lean) walks the
declaration types and bodies reachable from each theorem. It rejects
unresolved dependencies and use of the excluded declarations. The
positive checks also require the temporary chart construction and the
appropriate focusing estimate. The direct proof must use
[`generator_bound_of_fermi`](../PseudoRiemannian/Matter/EnergyConditions/PenroseVariationFermi.lean)
and the optical proof must use
[`time_le_of_screenIndex`](../PseudoRiemannian/Matter/EnergyConditions/PenroseJacobiIVP.lean).
Each proof must exclude the other estimate.

To trace the common argument, start at
[`compare_closed`](../PseudoRiemannian/Matter/EnergyConditions/PenroseClassicalComparison.lean),
follow [the temporary atlas construction](../PseudoRiemannian/Matter/EnergyConditions/PenroseLocalTheorem.lean)
and [the two estimates](../PseudoRiemannian/Matter/EnergyConditions/PenroseIntrinsicFermiExtension.lean),
then inspect [the finite lifetime argument](../PseudoRiemannian/Matter/EnergyConditions/PenroseNextLocalLabels.lean).
The checks protect against reusing the named conditional results. A new
premise expressed through a different definition would still need
mathematical review.
