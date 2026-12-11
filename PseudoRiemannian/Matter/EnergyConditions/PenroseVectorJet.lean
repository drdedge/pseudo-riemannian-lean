import PseudoRiemannian.Matter.EnergyConditions.PenroseVectorJetEnergy
import PseudoRiemannian.Matter.EnergyConditions.PenroseVectorShift

/-!
# Two-piece competitors in a null Fermi chart

Each smooth piece determines a genuine family of spacetime curves.
Matching the values of the screen fields and the longitudinal corrections
at the break makes the resulting families agree there for every variation
parameter. Their first derivatives need not match. The right-hand auxiliary
edge is shifted so that the right profile's arbitrary extension back to
time zero has no effect on this matching or on the boundary acceleration.
-/

namespace PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi

open Set Filter Topology
open scoped ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)
local notation "U" => (Fin 2 → ℝ)

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S} {D : L.InitialNormals}
  {a : S × Bool} {γ : ℝ → ℝ × X} {T : ℝ} (F : D.Fermi a γ T)
  {p : ℝ → V} {acc : V}

variable {s : ℝ} {W₁ W₂ : ℝ → U} {b₁ b₂ : ℝ → ℝ}

/-- Realize the vector index test, including its one-sided jets at the
break, by a pair of matching variations with fixed target. -/
theorem cornerCompetitor_of_screen (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (hT : 0 < T) (h : D.data.Segment a γ T) (hs : s ∈ Icc 0 T)
    (hp : ContDiff ℝ 3 p) (hx : p 0 = F.x)
    (he : HasDerivAt p (screenLift F.E (W₁ 0)) 0) (ha : HasDerivAt (deriv p) acc 0)
    (hedge : ∀ᶠ u in 𝓝 (0 : ℝ), (A.coord F.i).symm (p u) ∈ range L.embed)
    (hW₁ : ContDiff ℝ ∞ W₁) (hW₂ : ContDiff ℝ ∞ W₂)
    (hws : W₁ s = W₂ s) (hwt : W₂ T = 0)
    (hb₁ : ContDiff ℝ ∞ b₁) (hb₂ : ContDiff ℝ ∞ b₂)
    (hb0 : b₁ 0 = 0) (hbs : b₁ s = b₂ s) (hbt : b₂ T = 0) :
    A.CornerCompetitor (range L.embed) (γ T) s T
      (fun t => screenDensity (F.tidalMatrix t) (W₁ t) (deriv W₁ t) +
        -(A.atlas.chart F.i).inner F.x acc F.k / T + deriv b₁ t)
      (fun t => screenDensity (F.tidalMatrix t) (W₂ t) (deriv W₂ t) +
        -(A.atlas.chart F.i).inner F.x acc F.k / T + deriv b₂ t) := by
  let v (t : ℝ) := screenLift F.E (W₁ t)
  let w (t : ℝ) := screenLift F.E (W₂ t)
  let p' := edgeShift p (v 0) (w 0)
  have hp' : ContDiff ℝ 3 p' := edgeShift_smooth (v 0) (w 0) hp
  have hx' : p' 0 = F.x := (edgeShift_zero p (v 0) (w 0)).trans hx
  have he' : HasDerivAt p' (screenLift F.E (W₂ 0)) 0 := edgeShift_first (w 0) he
  have ha' : HasDerivAt (deriv p') acc 0 := edgeShift_second (v 0) (w 0) hp ha
  have h1 : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc le_rfl hs.2
  have h2 : Icc s T ⊆ Icc 0 T := Icc_subset_Icc hs.1 le_rfl
  let G₁ := F.screenStrip p W₁ b₁ hp hW₁ hb₁
  let G₂ := F.screenStrip p' W₂ b₂ hp' hW₂ hb₂
  refine ⟨F.worldCurve G₁, F.worldCurve G₂, G₁.halfSpeed, G₂.halfSpeed, ?_,
    F.screenStrip_piece ht hc hT h hp hx he hW₁ hb₁ h1,
    F.screenStrip_piece ht hc hT h hp' hx' he' hW₂ hb₂ h2,
    F.screenStrip_energy hp hx he ha hW₁ hb₁ h1,
    F.screenStrip_energy hp' hx' he' ha' hW₂ hb₂ h2⟩
  have hsw : v s = w s := congrArg (screenLift F.E) hws
  have htw : w T = 0 := by simp [w, hwt, screenLift]
  filter_upwards [hedge] with u hu
  have hstart : G₁.point ![0,u] = p u := vectorMap_start F.x F.k F.n T p v hb0 u
  have hjoint : G₁.point ![s,u] = G₂.point ![s,u] :=
    vectorMap_joint F.x F.k F.n T p hsw hbs u
  have hfinish : G₂.point ![T,u] = F.x + T • F.k :=
    vectorMap_end F.x F.k F.n p' hT htw hbt u
  unfold worldCurve
  rw [hstart, hjoint, hfinish, ← F.straight T (right_mem_Icc.mpr hT.le)]
  exact ⟨hu, rfl, (A.coord F.i).left_inv (F.inside T (right_mem_Icc.mpr hT.le))⟩

end PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi
