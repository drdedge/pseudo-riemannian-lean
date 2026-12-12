import PseudoRiemannian.Matter.EnergyConditions.PenroseVectorJetLocal
import PseudoRiemannian.Matter.EnergyConditions.PenroseVectorDensity
import PseudoRiemannian.Matter.EnergyConditions.PenroseVectorFormulaStrip
import PseudoRiemannian.Matter.EnergyConditions.PenroseCornerDeform

/-!
# The energy jet for a vector-valued test profile

For a moving surface edge with acceleration acc we obtain the density
|W'|² − ⟨R W,W⟩ − g(acc,k)/T + b'. The longitudinal term has zero
integral for a fixed-endpoint variation. On a broken variation, the two
one-sided boundary terms at the joint cancel when the corrections agree.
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

variable {W : ℝ → U} {b : ℝ → ℝ} {l r : ℝ}

/-- The geometric variation with the two-dimensional trial field lifted
into the chosen parallel screen. -/
noncomputable def screenStrip (p : ℝ → V) (W : ℝ → U) (b : ℝ → ℝ) (hp : ContDiff ℝ 3 p)
    (hW : ContDiff ℝ ∞ W) (hb : ContDiff ℝ ∞ b) : Variation 2 4 :=
  F.vectorStrip p (fun t => screenLift F.E (W t)) b hp
    (screenLift_smooth F.E (hW.of_le (by simp))) (hb.of_le (by simp))

private theorem primitive_deriv (d : ℝ) (hb : ContDiff ℝ ∞ b) (t T : ℝ) :
    deriv (fun u => (1-u/T) * d + b u) t = -d/T + deriv b t := by
  have hd := ((((hasDerivAt_id' t).div_const T).const_sub 1).mul_const d).add
    ((hb.differentiable (by simp) t).hasDerivAt)
  rw [show (fun u => (1-u/T) * d + b u) = (fun u => (1-u/T) * d) + b from rfl, hd.deriv]
  ring

/-- The corrected surface variation has vanishing first variation and
the stated vector index density as its second derivative. -/
theorem screenStrip_energy (hp : ContDiff ℝ 3 p) (hx : p 0 = F.x)
    (he : HasDerivAt p (screenLift F.E (W 0)) 0) (ha : HasDerivAt (deriv p) acc 0)
    (hW : ContDiff ℝ ∞ W) (hb : ContDiff ℝ ∞ b)
    (hsub : Icc l r ⊆ Icc 0 T) :
    EnergyJetOn l r (fun t => screenDensity (F.tidalMatrix t) (W t) (deriv W t) +
      -(A.atlas.chart F.i).inner F.x acc F.k / T + deriv b t)
      (F.screenStrip p W b hp hW hb).halfSpeed := by
  let v := fun t => screenLift F.E (W t)
  have hv : ContDiff ℝ 3 v := screenLift_smooth F.E (hW.of_le (by simp))
  have hb3 : ContDiff ℝ 3 b := hb.of_le (by simp)
  let G := F.vectorStrip p v b hp hv hb3
  have hreg : G.Regular 3 := F.vectorStrip_regular hp hv hb3
  have hg : G.ambient.IsSmooth 2 := A.atlas.smooth_chart F.i
  have hm := F.vectorStrip_mem hp hv hb3 hx
  have hc := F.vectorStrip_central hp hv hb3 hx
  have hvel := F.vectorStrip_vel hp hv hb3 hx he
  have hd (t : ℝ) : deriv v t = screenLift F.E (deriv W t) :=
    (screenLift_deriv F.E (hW.differentiable (by simp) t)).deriv
  constructor
  · intro t ht
    change (1 / 2 : ℝ) * (A.atlas.chart F.i).inner
      (G.point ![t,0]) (G.vel 0 ![t,0]) (G.vel 0 ![t,0]) = 0
    unfold G
    rw [hc, (hvel t).1]
    have hinner : (A.atlas.chart F.i).inner (F.x+t • F.k) F.k F.k = 0 := by
      unfold MetricField.inner
      rw [(F.flat t (hsub ht)).self_of_nhds.1]
      exact F.null
    rw [hinner, mul_zero]
  · intro t ht
    have h1 := G.energy_slice (hm t (hsub ht)) hg hreg
    have hacc := (F.vectorStrip_acceleration hp hv hb3 hx he ha t
      (F.flat t (hsub ht)).self_of_nhds.2).2.1
    unfold Variation.pair G at h1
    rw [hc, (hvel t).1, hacc, hd] at h1
    exact (F.lift_perp t (hsub ht) (deriv W t)) ▸ h1
  · intro t ht
    obtain ⟨hgeo,hacc,_⟩ := F.vectorStrip_acceleration hp hv hb3 hx he ha t
      (F.flat t (hsub ht)).self_of_nhds.2
    have h2 := G.energy_second (hm t (hsub ht)) hg hreg hgeo
    have hz := (F.vectorStrip_longitudinal hp hv hb3 hx he ha t (hsub ht)).deriv_eq
    unfold Variation.pair G at h2
    rw [hc, (hvel t).1, (hvel t).2, hacc, hd, hz, primitive_deriv _ hb] at h2
    have hdens :
        G.ambient.inner (F.x+t • F.k) (screenLift F.E (deriv W t)) (screenLift F.E (deriv W t)) -
        G.ambient.screenTidal (F.x+t • F.k) F.k (v t) (v t) =
          screenDensity (F.tidalMatrix t) (W t) (deriv W t) :=
      congrArg₂ (· - ·) (F.lift_inner t (hsub ht) (deriv W t) (deriv W t))
        (F.lift_tidal t (hsub ht) (W t))
    unfold G at hdens
    rw [hdens, ← add_assoc] at h2
    exact h2
  · intro t ht
    exact G.halfSpeed_cont (hm t (hsub ht)) hg hreg

/-- Timelikeness, whenever achieved by a small perturbation, has the
correct orientation uniformly on any closed subinterval. -/
theorem screenStrip_piece (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (hT : 0 < T) (h : D.data.Segment a γ T) (hp : ContDiff ℝ 3 p)
    (hx : p 0 = F.x) (he : HasDerivAt p (screenLift F.E (W 0)) 0)
    (hW : ContDiff ℝ ∞ W) (hb : ContDiff ℝ ∞ b)
    (hsub : Icc l r ⊆ Icc 0 T) :
    let G := F.screenStrip p W b hp hW hb
    A.VariationPiece l r (F.worldCurve G) G.halfSpeed := by
  intro G
  have hv : ContDiff ℝ 3 (fun t => screenLift F.E (W t)) :=
    screenLift_smooth F.E (hW.of_le (by simp))
  have hb3 : ContDiff ℝ 3 b := hb.of_le (by simp)
  have hw := F.worldCurve_piece ht hc hT h G rfl (F.vectorStrip_regular hp hv hb3)
    (F.vectorStrip_mem hp hv hb3 hx) (F.vectorStrip_central hp hv hb3 hx)
    (fun t => (F.vectorStrip_vel hp hv hb3 hx he t).1)
  filter_upwards [hw] with u hu t ht
  exact hu t (hsub ht)

end PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi
