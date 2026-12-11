import PseudoRiemannian.Matter.EnergyConditions.PenroseVariationFermiStrip
import PseudoRiemannian.Matter.EnergyConditions.PenroseScreenFermi
import PseudoRiemannian.Matter.EnergyConditions.PenroseVariationBound
import PseudoRiemannian.Matter.EnergyConditions.PenroseDeformStrip

/-!
# Penrose length bound under null Fermi data

In the straightened coordinates the two initial surface edges determine
explicit strips, including their endpoint terms. All smooth longitudinal
corrections are then realized by quadratic substitutions. Achronality
of the endpoint supplies both integrated signs by the timelike competitor
argument. No sign of a second variation or existence of a family of
variations is taken as an input to the length bound.
-/

namespace PseudoRiemannian.Penrose.Surface.InitialNormals

open Set

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S} {D : L.InitialNormals}
  {a : S × Bool} {γ : ℝ → ℝ × X} {T θ : ℝ}

theorem Fermi.hasStrip (F : D.Fermi a γ T) (hT : 0 < T) (j : Fin 2) :
    A.HasStrip (range L.embed) γ T (F.tidal j) (F.primitive j) := by
  refine A.hasStrip_of_chart F.i (F.strip j) rfl (F.strip_edge hT j) ?_ ?_
  · intro r hr
    exact ⟨F.inside r hr, (F.strip_central j r).trans (F.straight r hr).symm⟩
  · intro r hr
    exact ⟨F.E j, F.strip_profile hT j r hr⟩

theorem Fermi.variations (F : D.Fermi a γ T)
    (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (h : D.data.Segment a γ T) (hT : 0 < T) :
    D.Variations a γ T := by
  refine ⟨F.tidal, F.primitive, F.screenWitness h hT, ?_⟩
  intro j b hb h0 hend
  exact A.profileFamily_of_strip ht hc hT h (F.hasStrip hT j) hb h0 hend

/-- A segment ending outside the chronological future of the surface has
bounded affine length when supplied with adapted null Fermi coordinates. -/
theorem generator_bound_of_fermi (D : L.InitialNormals)
    (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (hn : A.NullConvergence) (h : D.data.Segment a γ T) (hT : 0 < T)
    (hθ : θ = D.expansion a) (hneg : θ < 0)
    (hq : γ T ∉ A.future (range L.embed)) (F : D.Fermi a γ T) :
    T ≤ -2 / θ :=
  D.generator_bound_of_variations hn h hT hθ hneg hq (F.variations ht hc h hT)

end PseudoRiemannian.Penrose.Surface.InitialNormals
