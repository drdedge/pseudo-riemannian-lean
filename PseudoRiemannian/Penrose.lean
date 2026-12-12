import PseudoRiemannian.Matter.EnergyConditions.ClassicalCompleteness
import PseudoRiemannian.Matter.EnergyConditions.ClassicalConclusion
import PseudoRiemannian.Matter.EnergyConditions.ClassicalLipschitz
import PseudoRiemannian.Matter.EnergyConditions.ClassicalMeanReparam

/-!
# Penrose's theorem in four spacetime dimensions

The main declarations are in `PseudoRiemannian.Penrose.C4Metric`. They use a
smooth four-manifold, a time-oriented C⁴ Lorentz metric, a noncompact
Cauchy set tested on inextendible piecewise C¹ timelike curves, null Ricci
convergence and a nonempty compact C³ embedded spacelike trapped surface.

* `penrose_not_complete_direct` and `penrose_not_complete_optical` refute
  future null completeness formulated as existence for all initial data.
* `penrose_direct` and `penrose_optical` supply an incomplete normal ray
  with the original initial tangent and affine lifetime 0 < T ≤ −2/θ.
* `penrose_normalized_direct` and `penrose_normalized_optical` additionally
  fix the initial normalization g(u,W) = −1.

The two focusing estimates share a global argument. For the comparison
with the constructed atlas see `penrose_hypotheses_iff` and
`penrose_conclusion_iff`. For invariance under replacing an embedding
by another with the same image see `embeddedMeanCurvature_eq_of_range_eq`.

Earlier conditional statements remain visible through transitive imports.
The test in `PseudoRiemannian.Test.FullAudit` checks the declarations used
by the proofs. See `docs/PENROSE_LEGACY.md` for the excluded hypotheses.
-/
