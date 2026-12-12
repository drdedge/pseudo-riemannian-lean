import PseudoRiemannian.Matter.EnergyConditions.PenroseInjective
import PseudoRiemannian.Matter.EnergyConditions.PenroseFermiJetExistence

/-! # From ordinary chart coverage to the geometric comparison hypothesis -/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology ContDiff

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S}


namespace SplitAtlas

/-- A covering condition on the atlas. The chart containing the arc can
have arbitrary metric components and connection along it. -/
def RegularArcCharts (A : SplitAtlas X ι) : Prop :=
  ∀ γ T, 0 < T → A.NullArc γ 0 T → A.AchronalArc γ T →
    ∃ i, A.Reparametrizes i ∧ (A.atlas.chart i).IsSmooth 4 ∧
      ∀ t ∈ Icc 0 T, γ t ∈ (A.coord i).source

theorem fermi_of_regular_arc_charts (hr : A.RegularArcCharts)
    (ha : ∀ p q, A.Reaches p q → A.Reaches q p → p = q) : A.HasNullFermiCharts := by
  intro γ T hT h hach
  obtain ⟨i,hi,hg,hin⟩ := hr γ T hT h hach
  exact adapted_of_regular_chart hi hg hT h hin (h.injOn_of_antisymm ha)

end SplitAtlas
end PseudoRiemannian.Penrose
