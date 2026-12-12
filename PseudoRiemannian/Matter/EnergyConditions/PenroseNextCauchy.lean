import PseudoRiemannian.Matter.EnergyConditions.PenroseNextLocalLabels
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextCausalFlow

/-!
# Cauchy data and local normal orderings on the original event space

The Cauchy set is specified before a flow or splitting is chosen. The two
conditional comparisons below still take a timelike flow and adapted charts
on the competing normal segments. No regularity of the Cauchy set as a
submanifold is needed for the homeomorphism.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set

variable {M : Type*} [TopologicalSpace M] {ι : Type*}
  (A : SpacetimeAtlas M ι) (C : Set M)

/-- Causal and curvature assumptions in event coordinates. Here the causal
diamonds are defined by finite chains of timelike and null geodesic legs. -/
structure CauchyData : Prop where
  oriented : A.ConsistentTimeOrientation
  continuousTime : A.ContinuousTimeCoframe
  diamonds : ∀ p q, IsCompact {z | A.Reaches p z ∧ A.Reaches z q}
  antisymm : ∀ p q, A.Reaches p q → A.Reaches q p → p = q
  achronal : ∀ p ∈ C, ∀ q ∈ C, ¬ A.Before p q
  cauchy : CauchySection A.Before C
  convergence : ∀ i, ∀ y ∈ (A.atlas.chart i).domain,
    (A.atlas.chart i).SatisfiesNEC (A.atlas.chart i).einstein y

variable {A C} [T2Space M] {φ : Flow ℝ M}
  (G : A.CauchyData C) (hφ : ∀ p r, A.FutureTimelikeAt (fun t => φ t p) r)

include G hφ in
theorem CauchyData.sectionOfFlow : FlowSection φ A.Before C :=
  A.flowSection_of_cauchy φ hφ G.oriented G.continuousTime G.antisymm G.achronal G.cauchy

omit [T2Space M] in
include G in
/-- Transfer the inputs that only concern the chart data and order. -/
theorem CauchyData.comparisonInputs {Y : Type*} [TopologicalSpace Y] (e : (ℝ × Y) ≃ₜ M) :
    (A.pullback e).ContinuousTimeCoframe ∧ (A.pullback e).NullConvergence ∧
      (∀ p q, IsCompact {z | (A.pullback e).Reaches p z ∧ (A.pullback e).Reaches z q}) ∧
      (∀ p q, (A.pullback e).Reaches p q → (A.pullback e).Reaches q p → p = q) := by
  refine ⟨G.continuousTime,G.convergence,A.compact_diamonds e G.diamonds,?_⟩
  intro p q hp hq
  exact e.injective (G.antisymm _ _ ((A.reaches_iff e p q).mp hp) ((A.reaches_iff e q p).mp hq))

variable [NoncompactSpace C] [PreconnectedSpace M]
  {S : Type*} [TopologicalSpace S] [Nonempty S] [CompactSpace S]

include G hφ in
theorem CauchyData.incomplete_direct (D : FlowSection φ A.Before C)
    {L : Surface (A.pullback D.split) S} (I : L.InitialNormals)
    (hL : L.RegularThree) (hf : I.NormalCharts)
    (θ : S × Bool → ℝ) (hθ : θ = I.expansion)
    (hpairs : I.data.LocalPairs θ) (hneg : ∀ a, θ a < 0) :
    ∃ a, ∃ T ∈ Ioc 0 (-2 / θ a),
      A.IncompleteFrom (D.split (L.embed a.1))
        (I.data.index a) (I.data.vel a) T := by
  let _ : PreconnectedSpace C := D.preconnected
  have ht := A.timelike_lines D hφ
  have H := G.comparisonInputs D.split
  have hch := SplitAtlas.chronology_of_antisymm ht H.1 H.2.2.2
  have hfin : I.FiniteLifetime θ :=
    I.penrose_of_localPairs ht H.1 hch H.2.2.1 hf H.2.1 hL θ hθ hpairs hneg
  exact A.incomplete_from_lifetime D.split I hfin

include G hφ in
theorem CauchyData.incomplete_optical (D : FlowSection φ A.Before C)
    {L : Surface (A.pullback D.split) S} (I : L.InitialNormals)
    (hL : L.RegularThree) (hf : I.NormalCharts)
    (θ : S × Bool → ℝ) (hθ : θ = I.expansion)
    (hpairs : I.data.LocalPairs θ) (hneg : ∀ a, θ a < 0) :
    ∃ a, ∃ T ∈ Ioc 0 (-2 / θ a),
      A.IncompleteFrom (D.split (L.embed a.1))
        (I.data.index a) (I.data.vel a) T := by
  let _ : PreconnectedSpace C := D.preconnected
  have ht := A.timelike_lines D hφ
  have H := G.comparisonInputs D.split
  have hch := SplitAtlas.chronology_of_antisymm ht H.1 H.2.2.2
  have hfin : I.FiniteLifetime θ :=
    I.penrose_optical_of_localPairs ht H.1 hch H.2.2.1 hf H.2.1 hL θ hθ hpairs hneg
  exact A.incomplete_from_lifetime D.split I hfin

end PseudoRiemannian.Penrose.SpacetimeAtlas
