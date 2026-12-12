import PseudoRiemannian.Examples.KruskalNormals
import PseudoRiemannian.Examples.KruskalBound

/-!
# The Penrose theorem applied to Kruskal spacetime

The construction in `KruskalCore`, `KruskalCauchy`, `KruskalTrapped` and
`KruskalRicci` adapts the witness supplied by the AI-assisted referee.
It realizes the hypotheses before using either comparison. Maximality of
the analytic extension is a separate question and plays no role here.

`KruskalNormals` exhibits two distinct normalized future null normals at
every point. `KruskalBound` evaluates the expansion in that normalization
and gives the finite affine bound `4 * TrappedAux.r0` by both comparisons.
-/

namespace PseudoRiemannian.Penrose.KruskalWitness
open PseudoRiemannian.Penrose PseudoRiemannian.Penrose.C4Metric

/-- **Kruskal witness.** The Kruskal model of Schwarzschild spacetime (2m = 1),
with time orientation ∂_T, Cauchy surface {T = 0} and the round sphere at
T = 1/2, X = 0 inside the black-hole region, satisfies every hypothesis of
`penrose_not_complete_direct` and is therefore future null incomplete. -/
theorem kruskal_not_futureNullComplete : ¬ kruskal.FutureNullComplete W0 :=
  kruskal.penrose_not_complete_direct W0 kruskal_lorentz embed embed_isEmbedding
    embed_contMDiff embed_spacelike kruskal_timelikeCauchy kruskal_nullRicci
    kruskal_trapped

/-- Same conclusion through the optical route. -/
theorem kruskal_not_futureNullComplete_optical : ¬ kruskal.FutureNullComplete W0 :=
  kruskal.penrose_not_complete_optical W0 kruskal_lorentz embed embed_isEmbedding
    embed_contMDiff embed_spacelike kruskal_timelikeCauchy kruskal_nullRicci
    kruskal_trapped

/-- The Cauchy, noncompactness, null convergence and trapping facts for this model. -/
theorem kruskal_hypotheses :
    kruskal.TimelikeCauchy W0 C0 ∧ NoncompactSpace C0 ∧ kruskal.NullRicciConvergence ∧
    kruskal.NegativeNormalizedExpansions kruskal_lorentz W0 embed embed_isEmbedding
      embed_contMDiff embed_spacelike :=
  ⟨kruskal_timelikeCauchy, C0_noncompact, kruskal_nullRicci, kruskal_trapped⟩

end PseudoRiemannian.Penrose.KruskalWitness
