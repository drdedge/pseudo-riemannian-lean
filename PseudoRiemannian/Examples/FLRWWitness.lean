import PseudoRiemannian.Examples.FLRWBound
import PseudoRiemannian.Examples.FLRWDust

/-!
# The Penrose theorem in contracting dust FLRW

The open negative-time domain, noncompact Cauchy slice and strictly
positive null convergence realize a non-vacuum example. The sphere at
`t = −1` has coordinate radius two and two strictly negative expansions.
The construction adapts the witness supplied by the AI-assisted referee.

`FLRWNormals` and `FLRWBound` identify both normalized directions, their
expansions and the resulting affine bounds. `FLRWDust` verifies the
trace-reversed dust identity on every tangent vector.
-/

namespace PseudoRiemannian.Penrose.FLRWWitness

/-- Direct comparison on the contracting region `t < 0`. -/
theorem flrw_not_futureNullComplete : ¬ flrw.FutureNullComplete W0 :=
  flrw.penrose_not_complete_direct W0 flrw_lorentz embed embed_isEmbedding
    embed_contMDiff embed_spacelike flrw_timelikeCauchy flrw_nullRicci flrw_trapped

/-- Same conclusion through the optical route. -/
theorem flrw_not_futureNullComplete_optical : ¬ flrw.FutureNullComplete W0 :=
  flrw.penrose_not_complete_optical W0 flrw_lorentz embed embed_isEmbedding
    embed_contMDiff embed_spacelike flrw_timelikeCauchy flrw_nullRicci flrw_trapped

/-- All hypotheses, bundled. -/
theorem flrw_hypotheses :
    flrw.TimelikeCauchy W0 C0 ∧ NoncompactSpace C0 ∧ flrw.NullRicciConvergence ∧
    flrw.NegativeNormalizedExpansions flrw_lorentz W0 embed embed_isEmbedding
      embed_contMDiff embed_spacelike :=
  ⟨flrw_timelikeCauchy, C0_noncompact, flrw_nullRicci, flrw_trapped⟩

end PseudoRiemannian.Penrose.FLRWWitness
