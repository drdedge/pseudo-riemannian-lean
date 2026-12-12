import PseudoRiemannian.Matter.EnergyConditions.PenroseLocalAtlas
import PseudoRiemannian.Matter.EnergyConditions.PenroseLocalLinesChart

/-! # Preservation of the time coframe and vertical timelike lines -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A : SpacetimeAtlas M ι}
  (D : A.RegularChart) (H : D.ChartMetric) (K : D.ChartTime H)

/-- Adjoining the chart preserves the future timelike test for every curve. -/
theorem futureTimelikeAt_iff {γ : ℝ → M} {t : ℝ} :
    (D.adjoin H K).FutureTimelikeAt γ t ↔ A.FutureTimelikeAt γ t := by
  constructor
  · exact fun h => ⟨h.1,fun i hi => h.2 (some i) hi⟩
  · intro h
    refine ⟨h.1,?_⟩
    intro j hi
    cases j with
    | none => exact D.future_in_chart H K h hi
    | some i => exact h.2 i hi

/-- The new time row is continuous by construction, and the other rows
are precisely those of the given atlas. -/
theorem continuousTime (hc : A.ContinuousTimeCoframe) :
    (D.adjoin H K).ContinuousTimeCoframe := by
  intro j μ
  cases j with
  | none => exact K.continuous μ
  | some i => exact hc i μ

/-- No regularity of the splitting beyond the original timelike line
hypothesis is needed to carry those lines to the enlarged atlas. -/
theorem timelikeLines {X : Type*} [TopologicalSpace X] {d : (ℝ × X) ≃ₜ M}
    (ht : (A.pullback d).TimelikeLines) :
    ((D.adjoin H K).pullback d).TimelikeLines := by
  intro x r
  rw [SpacetimeAtlas.timelike_iff,D.futureTimelikeAt_iff H K]
  exact (A.timelike_iff d _ _).mp (ht x r)

end PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart
