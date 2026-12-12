import PseudoRiemannian.Matter.EnergyConditions.ClassicalIntervalEnergy
import PseudoRiemannian.Matter.EnergyConditions.ClassicalFirstExit

/-!
# Propagation inside the radial future cone for Lipschitz causal paths

On the open future cone the first variation is nonpositive at each
differentiability point with future causal velocity. At a pause it is
zero. Local Lipschitz regularity of the signed squared interval permits
the first-exit argument with only this almost-everywhere inequality.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set MeasureTheory

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)
  {i : ι} {D : Set V}

private theorem propagate_radial (P : NormalPatch (A.atlas.chart i) D)
    (hc : A.ContinuousTimeCoframe) {x : V} (hx : x ∈ D) {c : ℝ → V} {a b : ℝ}
    (hab : a ≤ b) (hm : MapsTo c (Icc a b) D) (hl : LocallyLipschitzOn (Icc a b) c)
    (hd : ∀ᵐ t : ℝ ∂volume, t ∈ Ioo a b → DifferentiableAt ℝ c t ∧
      (deriv c t = 0 ∨ (A.atlas.chart i).IsCausal (c t) (deriv c t) ∧
      (A.coframe i).IsFutureDirected (c t) (deriv c t)))
    (he : LocallyLipschitzOn (Icc a b)
      (fun s => (A.atlas.chart i).inner (c s) (P.R x (c s)) (P.R x (c s))))
    (hs : A.RadialFuture P x (c a)) :
    A.RadialFuture P x (c b) := by
  have hR : ContinuousOn (fun t => P.R x (c t)) (Icc a b) :=
    P.continuous.comp (f := fun t => (x,c t)) (continuousOn_const.prodMk hl.continuousOn) (fun _ h => ⟨hx,hm h⟩)
  have hdom : MapsTo c (Icc a b) (A.atlas.chart i).domain := fun _ h => P.domain (hm h)
  refine no_first_exit_ae hab he
    (A.timeRow_cont hc hl.continuousOn hR hdom) hs ?_ ?_
  · intro t ht hn
    have h : (A.atlas.chart i).IsTimelike (c t) (P.R x (c t)) := hn
    exact A.timeRow_ne (hdom ht) h.isCausal h.ne_zero
  filter_upwards [hd] with t hdt
  intro ht hn hf
  have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have h : (A.atlas.chart i).IsTimelike (c t) (P.R x (c t)) := hn
  obtain ⟨hd',hv⟩ := hdt ht
  refine (P.gauss x hx c t (hm ht') hd').deriv.trans_le
    (mul_nonpos_of_nonneg_of_nonpos zero_le_two ?_)
  rcases hv with hz | ⟨hca,hf'⟩
  · simp [hz, MetricField.inner]
  exact (A.coframe i).futureCausal_inner_nonpos (hdom ht') h.isCausal hca hf hf'

/-- A locally Lipschitz path with future causal or zero velocity almost
everywhere stays in the open radial future cone if it starts there. -/
theorem radial_lipschitz (F : NormalVariation (A.atlas.chart i) D)
    (hc : A.ContinuousTimeCoframe) {x : V} (hx : x ∈ D) {c : ℝ → V} {a b : ℝ}
    (hab : a ≤ b) (hm : MapsTo c (Icc a b) D) (hl : LocallyLipschitzOn (Icc a b) c)
    (hd : ∀ᵐ t : ℝ ∂volume, t ∈ Ioo a b → DifferentiableAt ℝ c t ∧
      (deriv c t = 0 ∨ (A.atlas.chart i).IsCausal (c t) (deriv c t) ∧
      (A.coframe i).IsFutureDirected (c t) (deriv c t)))
    (hs : A.RadialFuture (F.toNormalPatch (A.atlas.smooth_chart i)) x (c a)) :
    A.RadialFuture (F.toNormalPatch (A.atlas.smooth_chart i)) x (c b) :=
  A.propagate_radial (F.toNormalPatch (A.atlas.smooth_chart i)) hc hx hab hm hl hd
    (F.energy_locallyLipschitz (A.atlas.smooth_chart i) hx hm hl) hs

end PseudoRiemannian.Penrose.SpacetimeAtlas
