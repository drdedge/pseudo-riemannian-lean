import PseudoRiemannian.Matter.EnergyConditions.PenroseLocalTheorem
import PseudoRiemannian.Matter.EnergyConditions.PenroseClassicalCausality

/-!
# Penrose with a closed causal relation and timelike Cauchy crossing

Timelike crossing supplies both the flow section and causality. The
generator argument only requires closedness of the causal relation.
The compactness argument for the trapped surface is unchanged.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set
open scoped ContDiff Manifold

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] [SecondCountableTopology M]
  {ι : Type*} (A : SpacetimeAtlas M ι)
  (hs : A.SmoothCover) (hm : A.MetricCover)
  (ho : A.ConsistentTimeOrientation) (ht : A.ContinuousTimeCoframe)

include hs ho ht in
/-- Closedness of the graph follows from compact diamonds for regular
piecewise C¹ curves. Neither a section nor causality is used here. -/
theorem closed_curve_graph_of_diamonds
    (hd : ∀ p q, IsCompact {z | A.CurveReaches p z ∧ A.CurveReaches z q}) :
    IsClosed {z : M × M | A.CurveReaches z.1 z.2} := by
  obtain ⟨φ,hφ⟩ := A.exists_complete_timelike_flow_of_cover hs ho ht
  simp only [A.curveReaches_iff_of_orientation ho ht]
  exact A.closed_of_diamonds φ hφ (A.future_open ho ht) (A.isOpen_past ho ht)
    (A.chain_diamonds_of_curve_diamonds ho ht hd)

include hs ho ht in
/-- Under compact diamonds the two formulations of the Cauchy condition
agree, with no separate assumption of causality in either direction. -/
theorem timelikeCauchy_iff_section_of_diamonds {C : Set M}
    (hd : ∀ p q, IsCompact {z | A.CurveReaches p z ∧ A.CurveReaches z q}) :
    A.TimelikeCauchy C ↔ CauchySection A.Before C := by
  refine ⟨fun hC => ?_, A.timelikeCauchy_of_cauchySection⟩
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace V M
  obtain ⟨φ,hφ⟩ := A.exists_complete_timelike_flow_of_cover hs ho ht
  exact (A.timelikeCauchy_iff_cauchySection φ hφ ho ht
    (A.chain_diamonds_of_curve_diamonds ho ht hd)
    (A.reaches_antisymm_of_timelikeCauchy φ hφ hC ho ht)).mp hC

omit [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] [SecondCountableTopology M]
    [T2Space M] in
include ho ht in
theorem closed_pullback_of_closed_curves {X : Type*} [TopologicalSpace X]
    (d : (ℝ × X) ≃ₜ M) (hj : IsClosed {z : M × M | A.CurveReaches z.1 z.2}) :
    IsClosed {z : (ℝ × X) × (ℝ × X) | (A.pullback d).Reaches z.1 z.2} := by
  have he : {z : (ℝ × X) × (ℝ × X) | (A.pullback d).Reaches z.1 z.2} =
      (fun z => (d z.1, d z.2)) ⁻¹' {z : M × M | A.CurveReaches z.1 z.2} :=
    Set.ext fun z => (A.reaches_iff d _ _).trans (A.curveReaches_iff_of_orientation ho ht).symm
  rw [he]
  exact hj.preimage ((d.continuous.comp continuous_fst).prodMk (d.continuous.comp continuous_snd))

variable [PreconnectedSpace M] {C : Set M} [NoncompactSpace C]
  {S : Type*} [TopologicalSpace S] [Nonempty S] [CompactSpace S]
  {L : A.EventSurface S}
  (hj : IsClosed {z : M × M | A.CurveReaches z.1 z.2}) (hC : A.TimelikeCauchy C)
  (hn : ∀ i, ∀ y ∈ (A.atlas.chart i).domain,
    (A.atlas.chart i).SatisfiesNEC (A.atlas.chart i).einstein y)
  (h : L.Trapped)

include hs hm ho ht hj hC hn h

private theorem compare_closed
    (estimate : ∀ (d : (ℝ × C) ≃ₜ M) (N : L.NormalGerms),
      TemporaryCharts (N.pull d) → (L.pull d).RegularThree → (A.pullback d).NullConvergence →
      ∀ θ : S × Bool → ℝ, θ = (N.pull d).expansion → (∀ a, θ a < 0) →
      (N.pull d).OutsideBound (fun a => -2 / θ a)) :
    L.BoundedIncompleteness := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace V M
  obtain ⟨φ,hφ⟩ := A.exists_complete_timelike_flow_of_cover hs ho ht
  have ha := A.reaches_antisymm_of_timelikeCauchy φ hφ hC ho ht
  let D := A.flowSection_of_timelikeCauchy φ hφ (A.orbit_endless_unconditional φ hφ) ho ht hC
  have hanti (p q) (hp : (A.pullback D.split).Reaches p q)
      (hq : (A.pullback D.split).Reaches q p) : p = q :=
    D.split.injective (ha _ _ ((A.reaches_iff D.split _ _).mp hp) ((A.reaches_iff D.split _ _).mp hq))
  obtain ⟨W⟩ := A.exists_observer hs ho ht
  obtain ⟨N,hN⟩ := L.exists_ordered W
  have hlines := A.timelike_lines D hφ
  have htemp := (hm.arcExtensions ht W hlines).temporary hlines ht hanti (N.pull D.split)
  obtain ⟨θ,hθ⟩ : ∃ θ, θ = N.expansion := ⟨_,rfl⟩
  have hneg := h.expansion_neg D.split N θ hθ
  exact CauchyData.finish_estimate_of_closed hφ D ht
    (A.closed_pullback_of_closed_curves ho ht D.split hj) hanti N θ hθ hN.localPairs hneg
    (estimate D.split N htemp (L.pull_regular D.split) hn θ
      (hθ.trans (N.pull_expansion D.split).symm) hneg)

theorem penrose_closed_direct : L.BoundedIncompleteness :=
  A.compare_closed hs hm ho ht hj hC hn h (fun d N => outsideBound_direct (N.pull d))

theorem penrose_closed_optical : L.BoundedIncompleteness :=
  A.compare_closed hs hm ho ht hj hC hn h (fun d N => outsideBound_optical (N.pull d))

end PseudoRiemannian.Penrose.SpacetimeAtlas
