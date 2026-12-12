import PseudoRiemannian.Matter.EnergyConditions.PenroseNextCausalCurve
import PseudoRiemannian.Matter.EnergyConditions.PenroseSpacetime

/-! # Flow geometry from an event-space Cauchy section -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology

variable {M : Type*} [TopologicalSpace M] {ι : Type*}
  (A : SpacetimeAtlas M ι) (φ : Flow ℝ M)

theorem future_open (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe) (p : M) :
    IsOpen {q | A.Before p q} := by
  have h : A.future {p} = {q | A.Before p q} := by
    ext q
    simp [future]
  rw [← h]
  exact A.isOpen_future ht hc _

variable [T2Space M]

private theorem orbit_no_limit
    (hfixed : ∀ x : M, φ 1 x ≠ x)
    {l : Filter ℝ} [NeBot l] (hs : Tendsto (fun t : ℝ => t + 1) l l)
    (p x : M) : ¬ Tendsto (fun t => φ t p) l (𝓝 x) := by
  intro h
  have h' : Tendsto (fun t => φ t p) l (𝓝 x) := h
  have hshift : Tendsto (fun t => φ (t + 1) p) l (𝓝 x) := h'.comp hs
  have hflow : Tendsto (fun t => φ 1 (φ t p)) l (𝓝 (φ 1 x)) :=
    (φ.continuous continuous_const continuous_id).continuousAt.tendsto.comp h
  apply hfixed x
  exact tendsto_nhds_unique (hflow.congr' (Eventually.of_forall fun t => by rw [← φ.map_add, add_comm])) hshift

/-- A complete timelike orbit cannot converge at either infinite end. A
one-unit shift preserves the limit, so a limit would be a fixed point for
that shift, contrary to strict chronology. -/
theorem orbit_endless
    (hflow : ∀ p r, A.FutureTimelikeAt (fun t => φ t p) r)
    (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    (ha : ∀ p q, A.Reaches p q → A.Reaches q p → p = q) (p : M) :
    (∀ x, ¬ Tendsto (fun t => φ t p) atBot (𝓝 x)) ∧
    (∀ x, ¬ Tendsto (fun t => φ t p) atTop (𝓝 x)) := by
  have hfixed (x : M) : φ 1 x ≠ x := by
    intro he
    have h := A.before_flow φ hflow x 0 1 zero_lt_one
    rw [φ.map_zero_apply, he] at h
    exact A.before_irrefl φ hflow (A.future_open ht hc) (A.isOpen_past ht hc) ha x h
  exact ⟨fun x => orbit_no_limit φ hfixed (tendsto_atBot_add_const_right _ 1 tendsto_id) p x,
    fun x => orbit_no_limit φ hfixed (tendsto_atTop_add_const_right _ 1 tendsto_id) p x⟩

/-- An achronal Cauchy section crosses each orbit of a complete timelike flow. -/
theorem flowSection_of_cauchy {C : Set M}
    (hflow : ∀ p r, A.FutureTimelikeAt (fun t => φ t p) r)
    (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    (ha : ∀ p q, A.Reaches p q → A.Reaches q p → p = q)
    (hach : ∀ p ∈ C, ∀ q ∈ C, ¬ A.Before p q)
    (hC : CauchySection A.Before C) : FlowSection φ A.Before C where
  transitive h k := h.trans k
  future_open := A.future_open ht hc
  past_open := A.isOpen_past ht hc
  timelike := A.before_flow φ hflow
  achronal := hach
  meets p := by
    obtain ⟨hpast,hfuture⟩ := A.orbit_endless φ hflow ht hc ha p
    exact (hC (fun t => φ t p) (φ.continuous continuous_id continuous_const)
      (A.before_flow φ hflow p) hpast hfuture).exists

/-- Assemble the flow geometry from event-space causal diamonds and a supplied
noncompact achronal Cauchy section. -/
theorem flowGeometry_of_cauchy {C : Set M} [NoncompactSpace C]
    (hflow : ∀ p r, A.FutureTimelikeAt (fun t => φ t p) r)
    (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    (hd : ∀ p q, IsCompact {z | A.Reaches p z ∧ A.Reaches z q})
    (ha : ∀ p q, A.Reaches p q → A.Reaches q p → p = q)
    (hach : ∀ p ∈ C, ∀ q ∈ C, ¬ A.Before p q)
    (hC : CauchySection A.Before C) :
    A.FlowGeometry φ where
  timelike := hflow
  future_open := A.future_open ht hc
  past_open := A.isOpen_past ht hc
  diamonds := hd
  antisymm := ha
  push_left := A.push_left ht hc
  push_right := A.push_right ht hc
  spatial := (A.flowSection_of_cauchy φ hflow ht hc ha hach hC).noncompact_iff.mp inferInstance

/-- The same construction using compact diamonds of piecewise C¹ curves, with
the local replacement prerequisite explicit. -/
theorem flowGeometry_of_curveReaches {C : Set M} [NoncompactSpace C] {κ : Type*}
    {U : κ → Set M} (ho : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (hl : ∀ i (γ : ℝ → M) (a b : ℝ), a < b → MapsTo γ (Icc a b) (U i) →
      (∀ t ∈ Icc a b, A.FutureCausalAt γ t) → A.Reaches (γ a) (γ b))
    (hflow : ∀ p r, A.FutureTimelikeAt (fun t => φ t p) r)
    (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    (hd : ∀ p q, IsCompact {z | A.CurveReaches p z ∧ A.CurveReaches z q})
    (ha : ∀ p q, A.CurveReaches p q → A.CurveReaches q p → p = q)
    (hach : ∀ p ∈ C, ∀ q ∈ C, ¬ A.Before p q)
    (hC : CauchySection A.Before C) :
    A.FlowGeometry φ :=
  A.flowGeometry_of_cauchy φ hflow ht hc (A.compact_diamonds_of_replacement ho hcov hl hd)
    (A.reaches_antisymm_of_curveReaches ha) hach hC

/-- Closedness of the finite-chain graph suffices in place of the local
replacement hypothesis when the piecewise C¹ diamonds are compact. -/
theorem flowGeometry_of_closed_curveReaches {C : Set M} [NoncompactSpace C]
    (hclosed : IsClosed {z : M × M | A.Reaches z.1 z.2})
    (hflow : ∀ p r, A.FutureTimelikeAt (fun t => φ t p) r)
    (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    (hd : ∀ p q, IsCompact {z | A.CurveReaches p z ∧ A.CurveReaches z q})
    (ha : ∀ p q, A.CurveReaches p q → A.CurveReaches q p → p = q)
    (hach : ∀ p ∈ C, ∀ q ∈ C, ¬ A.Before p q)
    (hC : CauchySection A.Before C) :
    A.FlowGeometry φ := by
  apply A.flowGeometry_of_cauchy φ hflow ht hc _ (A.reaches_antisymm_of_curveReaches ha) hach hC
  intro p q
  have hiff {x y : M} : A.Reaches x y ↔ A.CurveReaches x y :=
    ⟨A.curveReaches_of_reaches, A.reaches_of_curveReaches_of_closed ht hc hclosed⟩
  convert hd p q using 1
  ext z
  exact and_congr hiff hiff

/-- Compact finite-chain diamonds give causal replacement in the presence of
a complete timelike flow. The closed-graph theorem supplies the limit step. -/
theorem curveReaches_iff_of_compact_chain_diamonds
    (hflow : ∀ p r, A.FutureTimelikeAt (fun t => φ t p) r)
    (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    (hd : ∀ p q, IsCompact {z | A.Reaches p z ∧ A.Reaches z q})
    {p q : M} : A.CurveReaches p q ↔ A.Reaches p q := by
  have hclosed := A.closed_of_diamonds φ hflow (A.future_open ht hc)
    (A.isOpen_past ht hc) hd
  exact ⟨A.reaches_of_curveReaches_of_closed ht hc hclosed, A.curveReaches_of_reaches⟩

end PseudoRiemannian.Penrose.SpacetimeAtlas
