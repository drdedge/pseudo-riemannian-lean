import PseudoRiemannian.Matter.EnergyConditions.PenroseClockDiamonds
import PseudoRiemannian.Matter.EnergyConditions.PenroseSplitFlowCauchy
import PseudoRiemannian.Matter.EnergyConditions.PenroseSpacetimeLifetime
import PseudoRiemannian.Matter.EnergyConditions.PenroseRegularCharts

/-!
# Penrose incompleteness on the original event space

The section and splitting are constructed before the surface is selected.
We use ordinary chart coverage on the transported atlas. No smoothness
of the section or of the splitting as a map between manifolds is asserted.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set

variable {M : Type*} [TopologicalSpace M] [T2Space M] {ι : Type*}
  (A : SpacetimeAtlas M ι) (φ : Flow ℝ M)

/-- Global inputs on the unsplit event space. The last condition means
that no compact set meets every orbit of the supplied timelike flow. -/
structure FlowGeometry : Prop where
  timelike : ∀ p r, A.FutureTimelikeAt (fun t => φ t p) r
  future_open : ∀ p, IsOpen {q | A.Before p q}
  past_open : ∀ q, IsOpen {p | A.Before p q}
  diamonds : ∀ p q, IsCompact {z | A.Reaches p z ∧ A.Reaches z q}
  antisymm : ∀ p q, A.Reaches p q → A.Reaches q p → p = q
  push_left : ∀ {p q r}, A.Reaches p q → A.Before q r → A.Before p r
  push_right : ∀ {p q r}, A.Before p q → A.Reaches q r → A.Before p r
  spatial : ∀ K : Set M, IsCompact K → ∃ p, ∀ t, φ t p ∉ K

variable {A φ}

theorem FlowGeometry.cauchy [Nonempty M] [TopologicalSpace.SeparableSpace M] (G : A.FlowGeometry φ) :
    ∃ C : Set M, FlowSection φ A.Before C ∧ CauchySection A.Before C :=
  (A.clockData φ G.timelike G.future_open G.past_open G.diamonds G.antisymm
    G.push_left G.push_right).exists_cauchy G.antisymm

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]

private theorem penrose_regular {X : Type*} [TopologicalSpace X] [T2Space X]
    [PreconnectedSpace X] [NoncompactSpace X] {B : SplitAtlas X ι}
    (ht : B.TimelikeLines) (hc : B.ContinuousTimeCoframe)
    (hd : ∀ p q, IsCompact {z | B.Reaches p z ∧ B.Reaches z q})
    (ha : ∀ p q, B.Reaches p q → B.Reaches q p → p = q)
    (hr : B.RegularArcCharts) (hn : B.NullConvergence)
    {L : Surface B S} (I : L.InitialNormals) (hL : L.RegularThree)
    (hi : I.data.ContinuousInitial) (θ : S × Bool → ℝ) (hθ : θ = I.expansion)
    (hcont : Continuous θ)
    (hneg : ∀ a, θ a < 0) : I.FiniteLifetime θ := by
  have hch := SplitAtlas.chronology_of_antisymm ht hc ha
  have hf := SplitAtlas.fermi_of_regular_arc_charts hr ha
  have hnc := I.normalCharts_of_fermi ht hc (B.causalLaws_of_diamonds ht hc hd) hf
  exact I.penrose_of_chronology ht hc hch hd hnc hn hL hi θ hθ hcont hneg

/-- On the orbit space of any such section, apply the comparison theorem
after constructing Fermi charts from the ordinary charts. The exhibited
incomplete ray takes values in M itself. -/
theorem FlowGeometry.incomplete [PreconnectedSpace M] (G : A.FlowGeometry φ)
    {C : Set M} (D : FlowSection φ A.Before C)
    (hc : (A.pullback D.split).ContinuousTimeCoframe)
    (hr : (A.pullback D.split).RegularArcCharts)
    (hn : (A.pullback D.split).NullConvergence)
    {L : Surface (A.pullback D.split) S} (I : L.InitialNormals) (hL : L.RegularThree)
    (hi : I.data.ContinuousInitial) (θ : S × Bool → ℝ) (hθ : θ = I.expansion)
    (hcont : Continuous θ)
    (hneg : ∀ a, θ a < 0) :
    ∃ a, ∃ T ∈ Ioc 0 (-2 / θ a), A.IncompleteAt (D.split (L.embed a.1)) T := by
  let _ : PreconnectedSpace C := D.preconnected
  let _ : NoncompactSpace C := D.noncompact_iff.mpr G.spatial
  have ht := A.timelike_lines D G.timelike
  have hd := A.compact_diamonds D.split G.diamonds
  have ha : ∀ p q, (A.pullback D.split).Reaches p q →
      (A.pullback D.split).Reaches q p → p = q := by
    intro p q hp hq
    exact D.split.injective (G.antisymm _ _ ((A.reaches_iff D.split p q).mp hp)
      ((A.reaches_iff D.split q p).mp hq))
  have hfin := penrose_regular ht hc hd ha hr hn I hL hi θ hθ hcont hneg
  exact A.incomplete_of_lifetime D.split I hfin

end PseudoRiemannian.Penrose.SpacetimeAtlas
