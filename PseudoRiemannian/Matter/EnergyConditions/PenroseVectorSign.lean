import PseudoRiemannian.Matter.EnergyConditions.PenroseVectorTidal
import PseudoRiemannian.Matter.EnergyConditions.PenroseVectorIntegral
import PseudoRiemannian.Matter.EnergyConditions.PenroseVectorBoundary
import PseudoRiemannian.Matter.EnergyConditions.PenroseVectorJet
import PseudoRiemannian.Matter.EnergyConditions.PenroseCornerDeformIntegral

/-! # Nonnegative transverse index outside the chronological future of the surface -/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S}


namespace Surface.InitialNormals.Fermi

variable {I : L.InitialNormals} {a : S × Bool} {γ : ℝ → ℝ × X} {T : ℝ}
  (F : I.Fermi a γ T) {M : Matrix (Fin 2) (Fin 2) ℝ}

/-- Approximate each piece with its endpoints fixed. A negative index would
give a timelike competitor from the surface to the prescribed terminal point. -/
theorem nonnegative_screen_index (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (hT : 0 < T) (h : I.data.Segment a γ T) (hq : γ T ∉ A.future (range L.embed))
    (hw : F.VectorBoundary M) : NonnegativeScreenIndex M F.tidalMatrix T := by
  apply nonnegativeScreenIndex_of_smooth F.tidal_on
  intro s hs W hl hr
  obtain ⟨p,hp,hx,hedge,he,hh⟩ := hw (W.left 0)
  have ha : HasDerivAt (deriv p) (deriv (deriv p) 0) 0 := by
    have hd : ContDiff ℝ 1 (deriv p) :=
      (hp.of_le (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 3)).deriv'
    exact (hd.differentiable one_ne_zero _).hasDerivAt
  rw [W.index_eq_integrals M hs F.tidal_on hl hr hh]
  refine A.integral_nonneg_of_corner_competitors hs.1 hs.2 hq
    (((F.tidal_on.density_continuous hl).mono (Icc_subset_Icc le_rfl hs.2.le)).add
      continuousOn_const)
    (((F.tidal_on.density_continuous hr).mono (Icc_subset_Icc hs.1.le le_rfl)).add
      continuousOn_const) ?_
  intro b₁ b₂ hb₁ hb₂ hb0 hbs hbt
  exact F.cornerCompetitor_of_screen ht hc hT h ⟨hs.1.le, hs.2.le⟩ hp hx he ha hedge
    hl hr W.joint W.terminal hb₁ hb₂ hb0 hbs hbt

end Surface.InitialNormals.Fermi
end PseudoRiemannian.Penrose
