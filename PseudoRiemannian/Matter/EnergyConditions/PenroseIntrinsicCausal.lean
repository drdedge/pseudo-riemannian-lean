import PseudoRiemannian.Matter.EnergyConditions.PenroseNextCausalCurve

/-! # Achronal causal arcs in spacetime charts -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology
open scoped ContDiff
noncomputable section

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)
  (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)

include ht hc

/-- The whole order interval between nonchronological endpoints is achronal,
even across distinct causal chains and with the intermediate points unordered. -/
theorem curve_interval_achronal {p q x y : M}
    (hn : ¬Relation.TransGen A.TimelikeStep p q)
    (hx : A.CurveReaches p x) (hy : A.CurveReaches y q) :
    ¬Relation.TransGen A.TimelikeStep x y :=
  fun h => hn (A.push_left_curveReaches ht hc hx (A.push_right_curveReaches ht hc h hy))

theorem causal_arc_achronal {γ : ℝ → M} {a b : ℝ}
    (ha : ∀ t ∈ Icc a b, A.FutureCausalAt γ t)
    (hn : ¬Relation.TransGen A.TimelikeStep (γ a) (γ b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht' : t ∈ Icc a b) :
    ¬Relation.TransGen A.TimelikeStep (γ s) (γ t) :=
  fun h => hn (A.push_left_causal_arc ht hc
    (fun u hu => ha u ⟨hu.1,hu.2.trans hs.2⟩) hs.1
    (A.push_right_causal_arc ht hc (fun u hu => ha u ⟨ht'.1.trans hu.1,hu.2⟩) ht'.2 h))

omit ht hc in
private theorem arc_deriv_cont {c : ℝ → V} {r : ℝ} (h : ContDiffAt ℝ 1 c r) :
    ContinuousAt (deriv c) r :=
  ((h.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply
    (contDiffAt_const (c := (1 : ℝ)))).continuousAt

/-- Even at either endpoint, a timelike velocity would give a nontrivial
timelike subarc and hence chronological endpoints by push-up. -/
theorem causal_arc_null {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (ha : ∀ t ∈ Icc a b, A.FutureCausalAt γ t)
    (hn : ¬Relation.TransGen A.TimelikeStep (γ a) (γ b))
    {r : ℝ} (hr : r ∈ Icc a b) {i : ι} (hi : γ r ∈ (A.coord i).source) :
    let c := A.coord i ∘ γ
    (A.atlas.chart i).IsNull (c r) (deriv c r) := by
  intro c
  obtain ⟨h1,h2,h3⟩ := (ha r hr).2 i hi
  apply le_antisymm h2
  by_contra! hneg
  obtain ⟨ε,hε,U,ho,hw,hcone⟩ :=
    A.future_cone_nhds hc (i := i) ((A.coord i).map_source hi) hneg h3
  have he : ∀ᶠ t in 𝓝 r, t ∈ Icc a b → A.FutureTimelikeAt γ t := by
    filter_upwards [(ha r hr).1 ((A.coord i).open_source.mem_nhds hi),
      h1.continuousAt (Metric.ball_mem_nhds (c r) hε),
      arc_deriv_cont h1 (ho.mem_nhds hw)] with t hit hct hvt ht'
    obtain ⟨_,htm,hf⟩ := hcone _ hct _ hvt
    exact A.futureTimelikeAt_of_chart ht (ha t ht').1 hit ((ha t ht').2 i hit).1 htm hf
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp he
  let u := max a (r - δ / 2)
  let v := min b (r + δ / 2)
  have huv : u < v := by
    unfold u v
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    constructor <;> constructor <;> linarith [hr.1,hr.2]
  have hu : a ≤ u := le_max_left _ _
  have hv : v ≤ b := min_le_left _ _
  apply A.causal_arc_achronal ht hc ha hn (s := u) (t := v)
    ⟨hu,huv.le.trans hv⟩ ⟨hu.trans huv.le,hv⟩
  refine .single ⟨γ,u,v,huv,rfl,rfl,fun t ht' => hsub ?_ ⟨hu.trans ht'.1,ht'.2.trans hv⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  have hl : r - δ / 2 ≤ t := (le_max_right _ _).trans ht'.1
  have hh : t ≤ r + δ / 2 := ht'.2.trans (min_le_right _ _)
  constructor <;> linarith

/-- It suffices to replace achronal, pointwise null arcs on an open cover. -/
theorem curveReaches_iff_of_achronal_null_replacement {κ : Type*} {U : κ → Set M}
    (ho : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (hl : ∀ i (γ : ℝ → M) (a b : ℝ), a < b →
      MapsTo γ (Icc a b) (U i) →
      (∀ t ∈ Icc a b, A.FutureCausalAt γ t) →
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ¬Relation.TransGen A.TimelikeStep (γ s) (γ t)) →
      (∀ t ∈ Icc a b, ∀ j, γ t ∈ (A.coord j).source →
        let c := A.coord j ∘ γ
        (A.atlas.chart j).IsNull (c t) (deriv c t)) →
      A.Reaches (γ a) (γ b))
    {p q : M} : A.CurveReaches p q ↔ A.Reaches p q := by
  apply A.curveReaches_iff_of_replacement ho hcov
  intro i γ a b hab hm ha
  by_cases h : Relation.TransGen A.TimelikeStep (γ a) (γ b)
  · exact (Relation.TransGen.mono (p := A.CausalLeg) (fun _ _ step => Or.inl step) _ _ h).to_reflTransGen
  exact hl i γ a b hab hm ha (fun _ hs _ ht' => A.causal_arc_achronal ht hc ha h hs ht')
    (fun _ hr _ hi => A.causal_arc_null ht hc hab ha h hr hi)

end
end PseudoRiemannian.Penrose.SpacetimeAtlas
