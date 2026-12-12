import PseudoRiemannian.Matter.EnergyConditions.PenroseVariationProfiles
import PseudoRiemannian.Matter.EnergyConditions.PenroseScreenIndex

/-!
# The Penrose bound from realizable screen variations

The two test fields with linear profile produce a trace inequality
after taking the two geometric endpoint contributions into account.
-/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology ContDiff

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {γ : ℝ → ℝ × X} {T : ℝ}

namespace Surface.InitialNormals

variable {S : Type*} [TopologicalSpace S] {L : Surface A S} (D : L.InitialNormals)
  {a : S × Bool}

/-- Two transverse test profiles with arbitrary smooth longitudinal
correction. The curvature and boundary data come from the same given
segment and surface. Constructing these families is a geometric input. -/
def Variations (a : S × Bool) (γ : ℝ → ℝ × X) (T : ℝ) : Prop :=
  ∃ (tidal B : Fin 2 → ℝ → ℝ), D.ScreenWitness a γ T tidal B ∧
    ∀ i (b : ℝ → ℝ), ContDiff ℝ ∞ b → b 0 = 0 → b T = 0 →
      A.ProfileFamily (range L.embed) γ T (tidal i) (fun t => B i t + b t)

/-- Generator length bound from causal exclusion and realizable
variations. No sign for a quadratic form is supplied as a premise. -/
theorem generator_bound_of_variations {θ : ℝ} (hn : A.NullConvergence)
    (h : D.data.Segment a γ T) (hT : 0 < T) (hθ : θ = D.expansion a) (hneg : θ < 0)
    (hq : γ T ∉ A.future (range L.embed)) (hv : D.Variations a γ T) :
    T ≤ -2 / θ := by
  obtain ⟨tidal,B,hw,hvar⟩ := hv
  exact D.bound_of_screen hn h hT hθ hneg hw fun i =>
    SplitAtlas.integral_nonneg_of_profiles hT hq (hw.tidal_cont i) (hw.primitive_reg i) (hvar i)

end Surface.InitialNormals

end PseudoRiemannian.Penrose
