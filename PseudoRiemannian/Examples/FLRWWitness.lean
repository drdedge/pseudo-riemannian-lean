import PseudoRiemannian.Examples.FLRWBound
import PseudoRiemannian.Examples.FLRWDust
import PseudoRiemannian.Examples.FLRWLifetime
import PseudoRiemannian.Examples.FLRWLimit

/-!
# The Penrose theorem in contracting dust FLRW

The open negative-time domain, noncompact Cauchy slice and strictly
positive null convergence realize a non-vacuum example. The sphere at
`t = −1` has coordinate radius two and two strictly negative expansions.
The construction adapts the witness supplied by the AI-assisted referee.

`FLRWNormals` and `FLRWBound` identify both normalized directions, their
expansions and the resulting affine bounds. `FLRWDust` verifies the
trace-reversed dust identity on every tangent vector. The separate
geodesic calculation in `FLRWLifetime` determines the exact lifetime
of whichever ray the comparison selects. `FLRWLimit` computes the
comoving Ricci limit along both explicit rays.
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

open Set
open scoped Manifold
local notation "I" => 𝓘(ℝ, Fin 4 → ℝ)

/-- Noncontinuation at precisely 3/5 for a normalized sphere normal. -/
def FLRWExactRay : Prop :=
  ∃ (s : S2) (b : Bool) (γ : ℝ → FM),
    γ 0 = embed s ∧ mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = sphereNormal s b ∧
    (∀ r ∈ Ico 0 (3 / 5), flrw.FutureNullGeodesicAt W0 γ r) ∧
    ¬ ∃ η : ℝ → FM, (∀ r ∈ Icc 0 (3 / 5), flrw.FutureNullGeodesicAt W0 η r) ∧
      EqOn η γ (Ico 0 (3 / 5))

/-- Retain the comparison witness and identify its endpoint by the time law
and existence of solutions up to every smaller affine parameter. -/
theorem flrw_exact_of_bounded (h : FLRWBoundedRay) : FLRWExactRay := by
  obtain ⟨s, u, b, _, hu, _, _, _, T, _, _, γ, hp, hv, hγ, hx⟩ := h
  have hv' := hv.trans hu
  have hT := sphere_lifetime_eq s b hp hv' hγ hx
  subst T
  exact ⟨s, b, γ, hp, hv', hγ, hx⟩

theorem flrw_exact_direct : FLRWExactRay :=
  flrw_exact_of_bounded flrw_affine_bound_direct

theorem flrw_exact_optical : FLRWExactRay :=
  flrw_exact_of_bounded flrw_affine_bound_optical

end PseudoRiemannian.Penrose.FLRWWitness
