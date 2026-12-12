import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicCausalVelocity
import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicEuler
import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicAffine
import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicLift

/-!
# Causal reachability by timelike paths and affine null segments

Achronal C¹ subarcs have a positive integrating factor. The weighted
momentum equation makes the rescaled velocity C¹. Reparametrization then
gives an affine geodesic with the same endpoints in the same chart.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology
open scoped ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

/-- Equality for the finite piecewise-C¹ causal relation, without a
closed-graph, compact-diamond or antisymmetry assumption. -/
theorem curveReaches_iff_of_orientation (ho : A.ConsistentTimeOrientation)
    (hc : A.ContinuousTimeCoframe) {p q : M} : A.CurveReaches p q ↔ A.Reaches p q := by
  apply A.curveReaches_iff_of_momentum_replacement ho hc
  intro i γ a b hab hi hf hn D ρ hρ hp hm
  let c := A.coord i ∘ γ
  let g := A.atlas.chart i
  have hd : MapsTo c (Icc a b) g.domain := by
    intro t ht
    rw [show g.domain = (A.coord i).target from (A.target i).symm]
    exact (A.coord i).map_source (hi ht)
  have hr (t) (ht : t ∈ Icc a b) : ContDiffAt ℝ 1 c t := ((hf t ht).2 i (hi ht)).1
  have hg : g.IsSmooth 2 := A.atlas.smooth_chart i
  obtain ⟨w,hw,he,hw'⟩ := arc_momentum_velocity hg hab hd hr hm
  obtain ⟨s,δ,hs,hs',hδ,hjets⟩ := exists_affine_parameter hab hr hρ hp hw he
  have hsur : SurjOn s (Icc a b) (Icc (s a) (s b)) :=
    intermediate_value_Icc hab.le (fun t ht => (hs' t ht).continuousAt.continuousWithinAt)
  have hgeo (u) (hu : u ∈ Icc (s a) (s b)) : g.IsGeodesicAt δ u := by
    obtain ⟨t,ht,rfl⟩ := hsur hu
    obtain ⟨h₁,h₂,h₃⟩ := hjets t ht
    exact geodesic_of_weighted_velocity hg (hd ht)
      ((hr t ht).differentiableAt one_ne_zero) ((hw t ht).differentiableAt one_ne_zero)
      (he t ht) (hw' t ht) (hδ _ hu) h₁ h₂ h₃
  have hnull (u) (hu : u ∈ Icc (s a) (s b)) : g.IsNull (δ u) (deriv δ u) := by
    obtain ⟨t,ht,rfl⟩ := hsur hu
    rw [(hjets t ht).1, (hjets t ht).2.1, he t ht]
    exact (hn t ht).smul _
  have hfuture (u) (hu : u ∈ Icc (s a) (s b)) :
      (A.coframe i).IsFutureDirected (δ u) (deriv δ u) := by
    obtain ⟨t,ht,rfl⟩ := hsur hu
    rw [(hjets t ht).1, (hjets t ht).2.1, he t ht]
    exact (((hf t ht).2 i (hi ht)).2.2).smul (hp t ht)
  have hdom : MapsTo δ (Icc (s a) (s b)) g.domain := by
    intro u hu
    obtain ⟨t,ht,rfl⟩ := hsur hu
    rw [(hjets t ht).1]
    exact hd ht
  have hend (t) (ht : t ∈ Icc a b) : (A.coord i).symm (δ (s t)) = γ t := by
    rw [(hjets t ht).1]
    exact (A.coord i).left_inv (hi ht)
  have h := A.reaches_of_chart_null ho (i := i) (hs hab) hdom hδ hgeo hnull hfuture
  rwa [hend a (left_mem_Icc.mpr hab.le), hend b (right_mem_Icc.mpr hab.le)] at h

theorem chain_diamonds_of_curve_diamonds (ho : A.ConsistentTimeOrientation)
    (hc : A.ContinuousTimeCoframe)
    (hd : ∀ p q, IsCompact {z | A.CurveReaches p z ∧ A.CurveReaches z q})
    (p q : M) : IsCompact {z | A.Reaches p z ∧ A.Reaches z q} := by
  simpa only [A.curveReaches_iff_of_orientation ho hc] using hd p q

end PseudoRiemannian.Penrose.SpacetimeAtlas
