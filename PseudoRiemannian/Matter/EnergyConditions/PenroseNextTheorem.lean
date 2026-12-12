import PseudoRiemannian.Matter.EnergyConditions.PenroseNextSurface
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextCauchy
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextCompleteAtlas

/-!
# Incompleteness from a Cauchy set and event-space surface data

A complete timelike flow and a topological splitting are constructed here.
The regular chart along each achronal null segment and the locally paired
normal and expansion data remain hypotheses.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas.CauchyData

open Set
open scoped Manifold ContDiff

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] [T2Space M] {ι : Type*}
  {A : SpacetimeAtlas M ι} {C : Set M} (G : A.CauchyData C)
  {S : Type*} [TopologicalSpace S]

private theorem normalCharts {φ : Flow ℝ M}
    (hφ : ∀ p r, A.FutureTimelikeAt (fun t => φ t p) r)
    (hr : A.RegularArcCharts) {L : A.EventSurface S} (N : L.NormalGerms) :
    (N.pull (G.sectionOfFlow hφ).split).NormalCharts := by
  let D := G.sectionOfFlow hφ
  have ht := A.timelike_lines D hφ
  obtain ⟨hc,_,hd,ha⟩ := G.comparisonInputs D.split
  exact (N.pull D.split).normalCharts_of_fermi ht hc
    ((A.pullback D.split).causalLaws_of_diamonds ht hc hd)
    (SplitAtlas.fermi_of_regular_arc_charts (A.regularArcCharts_pullback hr D.split) ha)

omit [T2Space M] in
private theorem from_pullback (e : (ℝ × C) ≃ₜ M) {L : A.EventSurface S} (N : L.NormalGerms)
    (θ : S × Bool → ℝ)
    (h : ∃ a, ∃ T ∈ Ioc 0 (-2 / θ a), A.IncompleteFrom (e ((L.pull e).embed a.1))
      ((N.pull e).data.index a) ((N.pull e).data.vel a) T) :
    ∃ a, ∃ T ∈ Ioc 0 (-2 / θ a), A.IncompleteFrom (L.embed a.1)
      (L.index a.1) (N.field a.1 a.2 a.1) T := by
  obtain ⟨a,T,hT,hit⟩ := h
  refine ⟨a,T,hT,?_⟩
  rw [← e.apply_symm_apply (L.embed a.1)]
  exact hit

section
variable [NoncompactSpace C] [PreconnectedSpace M] [Nonempty S] [CompactSpace S]

include G in
private theorem using_direct {φ : Flow ℝ M} (hφ : ∀ p r, A.FutureTimelikeAt (fun t => φ t p) r)
    (hr : A.RegularArcCharts)
    {L : A.EventSurface S} (N : L.NormalGerms)
    (hpairs : N.LocalPairs) (θ : S × Bool → ℝ) (hθ : θ = N.expansion)
    (hneg : ∀ a, θ a < 0) :
    ∃ a, ∃ T ∈ Ioc 0 (-2 / θ a), A.IncompleteFrom (L.embed a.1)
      (L.index a.1) (N.field a.1 a.2 a.1) T := by
  let e := (G.sectionOfFlow hφ).split
  have hp := N.pull_pairs e hpairs
  rw [N.pull_expansion, ← hθ] at hp
  refine from_pullback e N θ ?_
  exact G.incomplete_direct hφ (G.sectionOfFlow hφ) (N.pull e) (L.pull_regular e)
    (G.normalCharts hφ hr N) θ (hθ.trans (N.pull_expansion e).symm) hp hneg

include G in
private theorem using_optical {φ : Flow ℝ M} (hφ : ∀ p r, A.FutureTimelikeAt (fun t => φ t p) r)
    (hr : A.RegularArcCharts)
    {L : A.EventSurface S} (N : L.NormalGerms)
    (hpairs : N.LocalPairs) (θ : S × Bool → ℝ) (hθ : θ = N.expansion)
    (hneg : ∀ a, θ a < 0) :
    ∃ a, ∃ T ∈ Ioc 0 (-2 / θ a), A.IncompleteFrom (L.embed a.1)
      (L.index a.1) (N.field a.1 a.2 a.1) T := by
  let e := (G.sectionOfFlow hφ).split
  have hp := N.pull_pairs e hpairs
  rw [N.pull_expansion, ← hθ] at hp
  refine from_pullback e N θ ?_
  exact G.incomplete_optical hφ (G.sectionOfFlow hφ) (N.pull e) (L.pull_regular e)
    (G.normalCharts hφ hr N) θ (hθ.trans (N.pull_expansion e).symm) hp hneg

end

variable [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] [SecondCountableTopology M]
  (hchart : ∀ i, A.coord i ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ M)

/-- A section gives a topological splitting without a curvature condition,
compact diamonds, or a noncompactness requirement on the section. -/
theorem splitting_of_section
    (hcharts : ∀ i, A.coord i ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ M)
    (ho : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    (ha : ∀ p q, A.Reaches p q → A.Reaches q p → p = q)
    (hac : ∀ p ∈ C, ∀ q ∈ C, ¬ A.Before p q) (hs : CauchySection A.Before C) :
    ∃ φ : Flow ℝ M, (∀ p r, A.FutureTimelikeAt (fun t => φ t p) r) ∧
      ∃ D : FlowSection φ A.Before C, ∀ (t : ℝ) (x : C), D.split (t,x) = φ t x.val := by
  obtain ⟨φ,hφ⟩ := A.exists_complete_timelike_flow hcharts ho hc
  exact ⟨φ,hφ,A.flowSection_of_cauchy φ hφ ho hc ha hac hs, fun _ _ => rfl⟩

include G hchart in
theorem curve_iff {p q : M} : A.CurveReaches p q ↔ A.Reaches p q := by
  obtain ⟨φ,hφ⟩ := A.exists_complete_timelike_flow hchart G.oriented G.continuousTime
  exact A.curveReaches_iff_of_compact_chain_diamonds φ hφ G.oriented G.continuousTime G.diamonds

include G hchart in
theorem exists_splitting :
    ∃ φ : Flow ℝ M, (∀ p r, A.FutureTimelikeAt (fun t => φ t p) r) ∧
      FlowSection φ A.Before C ∧ Nonempty ((ℝ × C) ≃ₜ M) := by
  obtain ⟨φ,hφ⟩ := A.exists_complete_timelike_flow hchart G.oriented G.continuousTime
  exact ⟨φ,hφ,G.sectionOfFlow hφ,⟨(G.sectionOfFlow hφ).split⟩⟩

variable [NoncompactSpace C] [PreconnectedSpace M] [Nonempty S] [CompactSpace S]

include G hchart in
theorem penrose_direct (hr : A.RegularArcCharts)
    {L : A.EventSurface S} (N : L.NormalGerms)
    (hpairs : N.LocalPairs) (θ : S × Bool → ℝ) (hθ : θ = N.expansion)
    (hneg : ∀ a, θ a < 0) :
    ∃ a, ∃ T ∈ Ioc 0 (-2 / θ a), A.IncompleteFrom (L.embed a.1)
      (L.index a.1) (N.field a.1 a.2 a.1) T := by
  obtain ⟨φ,hφ⟩ := A.exists_complete_timelike_flow hchart G.oriented G.continuousTime
  exact G.using_direct hφ hr N hpairs θ hθ hneg

include G hchart in
theorem penrose_optical (hr : A.RegularArcCharts)
    {L : A.EventSurface S} (N : L.NormalGerms)
    (hpairs : N.LocalPairs) (θ : S × Bool → ℝ) (hθ : θ = N.expansion)
    (hneg : ∀ a, θ a < 0) :
    ∃ a, ∃ T ∈ Ioc 0 (-2 / θ a), A.IncompleteFrom (L.embed a.1)
      (L.index a.1) (N.field a.1 a.2 a.1) T := by
  obtain ⟨φ,hφ⟩ := A.exists_complete_timelike_flow hchart G.oriented G.continuousTime
  exact G.using_optical hφ hr N hpairs θ hθ hneg

end PseudoRiemannian.Penrose.SpacetimeAtlas.CauchyData
