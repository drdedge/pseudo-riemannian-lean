import PseudoRiemannian.Matter.EnergyConditions.ClassicalMeanCurvature
import PseudoRiemannian.Matter.EnergyConditions.ClassicalRicci
import PseudoRiemannian.Matter.EnergyConditions.PenroseClassicalGlobal

/-!
# Penrose comparisons for a time-oriented tangent-bundle metric

The distinguished charts and their coframes are constructed, as are the
orthonormal surface coordinates. The trace H of the second fundamental
form uses no dimension factor. With signature (−+++), a trapped surface
has H past timelike and its expansion in normal direction u is −g(H,u).
-/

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

/-- The tangent vector u used in the focusing bound is exactly the lift
of the coordinate velocity v of the inextendible affine ray. -/
def BoundedNullIncompleteness : Prop :=
  ∃ (s : S) (u : TangentSpace Iₘ (embed s)), u ≠ 0 ∧
    g.form (embed s) u u = 0 ∧ g.form (embed s) u (W.field (embed s)) < 0 ∧
    (∀ w : TangentSpace Iₛ s, g.form (embed s) u (mfderiv Iₛ Iₘ embed s w) = 0) ∧
    ∃ θ : ℝ, θ = -g.form (embed s) (g.embeddedMeanCurvature hg W embed he hr hpos s) u ∧
      θ < 0 ∧ ∃ T ∈ Ioc 0 (-2 / θ), ∃ v : V,
        g.embeddedVector hg W embed he hr hpos s v = u ∧
        (g.canonicalSpacetimeAtlas hg W).IncompleteFrom (embed s) ((g.embeddedSurface hg W embed he hr hpos).index s) v T

theorem lift_incomplete (h : (g.embeddedSurface hg W embed he hr hpos).toEventSurface.BoundedIncompleteness) :
    g.BoundedNullIncompleteness hg W embed he hr hpos := by
  obtain ⟨s,v,hv,hv0,θ,hθ,hneg,T,hT,hinc⟩ := h
  have hu := (g.embeddedSurface_futureNormal_iff hg W embed he hr hpos s v).mp hv
  let F := g.embeddedVector hg W embed he hr hpos s
  have hne : F v ≠ 0 := fun h0 => hv0 (F.injective (h0.trans (map_zero F).symm))
  exact ⟨s,F v,hne,hu.1,hu.2.1,hu.2.2,θ,
    hθ.trans (g.embeddedSurface_expansion_eq hg W embed he hr hpos s v hu.2.2),
    hneg,T,hT,v,rfl,hinc⟩

theorem canonical_inputs :
    (g.canonicalSpacetimeAtlas hg W).SmoothCover ∧ (g.canonicalSpacetimeAtlas hg W).MetricCover ∧ (g.canonicalSpacetimeAtlas hg W).ConsistentTimeOrientation ∧ (g.canonicalSpacetimeAtlas hg W).ContinuousTimeCoframe := by
  let h : ∀ p : M, chartAt V p ∈ IsManifold.maximalAtlas Iₘ ∞ M :=
    fun p => IsManifold.chart_mem_maximalAtlas p
  let c : ∀ p : M, ∃ i, p ∈ (chartAt V i).source := fun p => ⟨p,mem_chart_source V p⟩
  exact ⟨g.toSpacetimeAtlas_smoothCover (chartAt V) h c hg W,
    g.toSpacetimeAtlas_metricCover (chartAt V) h c hg W,
    g.toSpacetimeAtlas_consistentTimeOrientation (chartAt V) h c hg W,
    g.toSpacetimeAtlas_continuousTimeCoframe (chartAt V) h c hg W⟩

variable [T2Space M] [SecondCountableTopology M] [PreconnectedSpace M]
  [Nonempty S] [CompactSpace S] {C : Set M} [NoncompactSpace C]
  (hC : (g.canonicalSpacetimeAtlas hg W).TimelikeCauchy C)
  (hn : g.NullRicciConvergence)
  (htrap : ∀ s, let H := g.embeddedMeanCurvature hg W embed he hr hpos s
                g.form (embed s) H H < 0 ∧ 0 < g.form (embed s) H (W.field (embed s)))

include hC hn htrap

theorem penrose_closed_direct
    (hj : IsClosed {z : M × M | (g.canonicalSpacetimeAtlas hg W).CurveReaches z.1 z.2}) :
    g.BoundedNullIncompleteness hg W embed he hr hpos := by
  obtain ⟨hs,hm,ho,ht⟩ := g.canonical_inputs hg W
  exact g.lift_incomplete hg W embed he hr hpos
    ((g.canonicalSpacetimeAtlas hg W).penrose_closed_direct (C := C) hs hm ho ht hj hC ((g.nullRicciConvergence_iff_nec hg W).mp hn)
      ((g.embeddedSurface_trapped_iff hg W embed he hr hpos).mpr htrap))

theorem penrose_diamonds_direct
    (hd : ∀ p q, IsCompact {z | (g.canonicalSpacetimeAtlas hg W).CurveReaches p z ∧ (g.canonicalSpacetimeAtlas hg W).CurveReaches z q}) :
    g.BoundedNullIncompleteness hg W embed he hr hpos := by
  obtain ⟨hs,_,ho,ht⟩ := g.canonical_inputs hg W
  exact g.penrose_closed_direct hg W embed he hr hpos hC hn htrap
    ((g.canonicalSpacetimeAtlas hg W).closed_curve_graph_of_diamonds hs ho ht hd)

theorem penrose_local_direct (hl : (g.canonicalSpacetimeAtlas hg W).LocalTimelikeClosure) :
    g.BoundedNullIncompleteness hg W embed he hr hpos := by
  obtain ⟨hs,_,ho,ht⟩ := g.canonical_inputs hg W
  exact g.penrose_closed_direct hg W embed he hr hpos hC hn htrap
    (((g.canonicalSpacetimeAtlas hg W).closed_curve_graph_iff_local hs ho ht hC).mpr hl)

theorem penrose_closed_optical
    (hj : IsClosed {z : M × M | (g.canonicalSpacetimeAtlas hg W).CurveReaches z.1 z.2}) :
    g.BoundedNullIncompleteness hg W embed he hr hpos := by
  obtain ⟨hs,hm,ho,ht⟩ := g.canonical_inputs hg W
  exact g.lift_incomplete hg W embed he hr hpos
    ((g.canonicalSpacetimeAtlas hg W).penrose_closed_optical (C := C) hs hm ho ht hj hC ((g.nullRicciConvergence_iff_nec hg W).mp hn)
      ((g.embeddedSurface_trapped_iff hg W embed he hr hpos).mpr htrap))

theorem penrose_diamonds_optical
    (hd : ∀ p q, IsCompact {z | (g.canonicalSpacetimeAtlas hg W).CurveReaches p z ∧ (g.canonicalSpacetimeAtlas hg W).CurveReaches z q}) :
    g.BoundedNullIncompleteness hg W embed he hr hpos := by
  obtain ⟨hs,_,ho,ht⟩ := g.canonical_inputs hg W
  exact g.penrose_closed_optical hg W embed he hr hpos hC hn htrap
    ((g.canonicalSpacetimeAtlas hg W).closed_curve_graph_of_diamonds hs ho ht hd)

theorem penrose_local_optical (hl : (g.canonicalSpacetimeAtlas hg W).LocalTimelikeClosure) :
    g.BoundedNullIncompleteness hg W embed he hr hpos := by
  obtain ⟨hs,_,ho,ht⟩ := g.canonical_inputs hg W
  exact g.penrose_closed_optical hg W embed he hr hpos hC hn htrap
    (((g.canonicalSpacetimeAtlas hg W).closed_curve_graph_iff_local hs ho ht hC).mpr hl)

end PseudoRiemannian.Penrose.C4Metric
