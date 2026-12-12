import PseudoRiemannian.Matter.EnergyConditions.PenroseClassicalGlobal
import PseudoRiemannian.Matter.EnergyConditions.ClassicalSmoothFlow
import PseudoRiemannian.Matter.EnergyConditions.ClassicalEndpoint
import PseudoRiemannian.Matter.EnergyConditions.ClassicalDiamonds

/-!
# From ordinary metric regularity to causal diamonds

A C³ chart metric suffices for the local endpoint argument. The
Cauchy crossing hypothesis is first used in the global step.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology
open scoped ContDiff Manifold

local notation "V" => (Fin 4 → ℝ)

/-- Construct the two-point variation by solving the geodesic ODE at rest. -/
theorem exists_normalVariation {g : MetricField 4} (hg : g.IsSmooth 3)
    {x : V} (hx : x ∈ g.domain) :
    ∃ D : Set V, x ∈ D ∧ Nonempty (NormalVariation g D) := by
  have hz (y : V) : chartSpray g (y,0) = 0 := by
    simp [chartSpray]
    rfl
  obtain ⟨F,hF,h0,hs,hd⟩ := exists_flow_at_equilibrium (chartSpray_c2 (p := (x,0)) hg hx) (hz x)
  refine exists_normalVariation_of_flow hx hF h0 ?_ hd
  have ht : ContinuousAt (fun z : ℝ × V => (z.1,z.2,(0 : V))) (0,x) := by fun_prop
  filter_upwards [ht.eventually hs] with z h using h (hz z.2)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

theorem hasNormalVariations_of_c3
    (hc : ∀ p : M, ∃ i, (A.atlas.chart i).IsSmooth 3 ∧ p ∈ (A.coord i).source) :
    A.HasNormalVariations := by
  intro p
  obtain ⟨i,hg,hi⟩ := hc p
  exact ⟨i,hi,exists_normalVariation hg (A.coord_mem_domain hi)⟩

variable [T2Space M]

theorem localTimelikeClosure_of_metricCover (hm : A.MetricCover)
    (ho : A.ConsistentTimeOrientation) (ht : A.ContinuousTimeCoframe) :
    A.LocalTimelikeClosure := by
  apply A.localTimelikeClosure_of_normal ho ht
  apply HasNormalVariations.hasNormalNeighbourhoods A
  apply A.hasNormalVariations_of_c3
  intro p
  obtain ⟨i,hg,hi⟩ := hm p
  exact ⟨i,MetricField.IsSmooth.of_le _ hg (by decide),hi⟩

variable [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] [SecondCountableTopology M]
  (hs : A.SmoothCover) (hm : A.MetricCover) (ho : A.ConsistentTimeOrientation)
  (ht : A.ContinuousTimeCoframe) {C : Set M} (hC : A.TimelikeCauchy C)

include hs hm ho ht hC

theorem closed_curve_graph_of_timelikeCauchy :
    IsClosed {z : M × M | A.CurveReaches z.1 z.2} :=
  (A.closed_curve_graph_iff_local hs ho ht hC).mpr (A.localTimelikeClosure_of_metricCover hm ho ht)

theorem curve_diamonds_of_timelikeCauchy (p q : M) :
    IsCompact {z | A.CurveReaches p z ∧ A.CurveReaches z q} :=
  A.curve_diamonds_of_closed_cauchy hs ho ht hC (A.closed_curve_graph_of_timelikeCauchy hs hm ho ht hC) p q

end PseudoRiemannian.Penrose.SpacetimeAtlas
