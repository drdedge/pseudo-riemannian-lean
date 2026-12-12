import PseudoRiemannian.Matter.EnergyConditions.ClassicalCauchyGeometry
import PseudoRiemannian.Matter.EnergyConditions.ClassicalTangentCauchy
import PseudoRiemannian.Matter.EnergyConditions.ClassicalCrossing
import PseudoRiemannian.Matter.EnergyConditions.ClassicalTangentConclusion

/-!
# The four-dimensional Penrose theorem from timelike Cauchy crossing

Neither comparison requires a supplied causal relation, global hyperbolicity,
a local endpoint assumption or a splitting. The separate equivalence below
also recovers the exact three causal hypotheses of the older curve API.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set
open scoped Manifold ContDiff

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V M]
    [IsManifold 𝓘(ℝ, V) ∞ M] [SecondCountableTopology M]
    {ι : Type*} (A : SpacetimeAtlas M ι)
    (hs : A.SmoothCover) (hm : A.MetricCover)
    (ho : A.ConsistentTimeOrientation) (ht : A.ContinuousTimeCoframe)

include hs hm ho ht in
theorem timelikeCauchy_iff_curve_hypotheses (C : Set M) :
    A.TimelikeCauchy C ↔
      (∀ p q, IsCompact {z | A.CurveReaches p z ∧ A.CurveReaches z q}) ∧
      (∀ p q, A.CurveReaches p q → A.CurveReaches q p → p = q) ∧
      CauchySection A.Before C := by
  have h := A.timelikeCauchy_iff_section hs ho ht (C := C)
  refine ⟨fun hc => ⟨A.curve_diamonds_of_timelikeCauchy hs hm ho ht hc,?_,h.mp hc⟩,
    fun hc => h.mpr hc.2.2⟩
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace V M
  obtain ⟨φ,hφ⟩ := A.exists_complete_timelike_flow_of_cover hs ho ht
  simp only [A.curveReaches_iff_of_orientation ho ht]
  exact A.reaches_antisymm_of_timelikeCauchy φ hφ hc ho ht

end PseudoRiemannian.Penrose.SpacetimeAtlas

namespace PseudoRiemannian.Penrose.C4Metric

open Set
open scoped Manifold ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "Iₘ" => 𝓘(ℝ, V)
local notation "Iₛ" => 𝓘(ℝ, B)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold Iₘ ∞ M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace B S] [IsManifold Iₛ 3 S]
  (g : C4Metric M) (hg : LorentzSignature g.form) (W : g.TimeOrientation)
  (embed : S → M) (he : Topology.IsEmbedding embed) (hr : ContMDiff Iₛ Iₘ 3 embed)
  (hpos : g.Spacelike embed)

variable [T2Space M] [SecondCountableTopology M]

/-- On the canonical atlas, timelike crossing is equivalent to all the
causal hypotheses of both original curve comparisons together. -/
theorem timelikeCauchy_iff_curve_hypotheses (C : Set M) :
    g.TimelikeCauchy W C ↔
      let A := g.canonicalSpacetimeAtlas hg W
      (∀ p q, IsCompact {z | A.CurveReaches p z ∧ A.CurveReaches z q}) ∧
      (∀ p q, A.CurveReaches p q → A.CurveReaches q p → p = q) ∧
      CauchySection A.Before C := by
  obtain ⟨hs,hm,ho,ht⟩ := g.canonical_inputs hg W
  exact (g.timelikeCauchy_iff hg W C).trans
    ((g.canonicalSpacetimeAtlas hg W).timelikeCauchy_iff_curve_hypotheses hs hm ho ht C)

/-- With a fixed metric, time orientation and spacelike embedding, the
remaining hypotheses are equivalent on the two sides. The earlier side
uses the constructed atlas and the constructed surface. -/
theorem penrose_hypotheses_iff (C : Set M) :
    (g.TimelikeCauchy W C ∧ g.NullRicciConvergence ∧
      ∀ s, let H := g.embeddedMeanCurvature hg W embed he hr hpos s
           g.form (embed s) H H < 0 ∧ 0 < g.form (embed s) H (W.field (embed s))) ↔
    let A := g.canonicalSpacetimeAtlas hg W
    (∀ p q, IsCompact {z | A.CurveReaches p z ∧ A.CurveReaches z q}) ∧
    (∀ p q, A.CurveReaches p q → A.CurveReaches q p → p = q) ∧
    CauchySection A.Before C ∧
    (∀ i, ∀ y ∈ (A.atlas.chart i).domain,
      (A.atlas.chart i).SatisfiesNEC (A.atlas.chart i).einstein y) ∧
    (g.embeddedSurface hg W embed he hr hpos).toEventSurface.Trapped := by
  rw [g.timelikeCauchy_iff_curve_hypotheses hg W C, g.nullRicciConvergence_iff_nec hg W,
    ← g.embeddedSurface_trapped_iff hg W embed he hr hpos]
  simp only [and_assoc]

variable [PreconnectedSpace M]
  [Nonempty S] [CompactSpace S] {C : Set M} [NoncompactSpace C]
  (hC : g.TimelikeCauchy W C)
  (hn : g.NullRicciConvergence)
  (htrap : ∀ s, let H := g.embeddedMeanCurvature hg W embed he hr hpos s
                g.form (embed s) H H < 0 ∧ 0 < g.form (embed s) H (W.field (embed s)))

include hC hn htrap

/-- Penrose incompleteness by the direct comparison. -/
theorem penrose_direct : g.TangentNullIncompleteness hg W embed he hr hpos := by
  apply (g.boundedNullIncompleteness_iff_tangent hg W embed he hr hpos).mp
  obtain ⟨hs,hm,ho,ht⟩ := g.canonical_inputs hg W
  have hc := (g.timelikeCauchy_iff hg W C).mp hC
  exact g.penrose_closed_direct hg W embed he hr hpos hc hn htrap
    ((g.canonicalSpacetimeAtlas hg W).closed_curve_graph_of_timelikeCauchy hs hm ho ht hc)

/-- Penrose incompleteness by the optical comparison. -/
theorem penrose_optical : g.TangentNullIncompleteness hg W embed he hr hpos := by
  apply (g.boundedNullIncompleteness_iff_tangent hg W embed he hr hpos).mp
  obtain ⟨hs,hm,ho,ht⟩ := g.canonical_inputs hg W
  have hc := (g.timelikeCauchy_iff hg W C).mp hC
  exact g.penrose_closed_optical hg W embed he hr hpos hc hn htrap
    ((g.canonicalSpacetimeAtlas hg W).closed_curve_graph_of_timelikeCauchy hs hm ho ht hc)

end PseudoRiemannian.Penrose.C4Metric
