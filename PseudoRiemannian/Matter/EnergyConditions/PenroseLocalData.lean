import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicTubeCover
import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicFermiExtension

/-! # Data for adjoining a single chart to the spacetime atlas -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology FermiJet
open scoped ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A : SpacetimeAtlas M ι}

/-- A regular change of coordinates in both directions on every actual overlap. -/
structure RegularChart (A : SpacetimeAtlas M ι) where
  e : OpenPartialHomeomorph V M
  forward : ∀ i y, y ∈ e.source → e y ∈ (A.coord i).source →
    ContDiffAt ℝ 3 (A.coord i ∘ e) y ∧ (jacobian (A.coord i ∘ e) y).det ≠ 0
  backward : ∀ i x, x ∈ (A.coord i).target → (A.coord i).symm x ∈ e.target →
    ContDiffAt ℝ 3 (e.symm ∘ (A.coord i).symm) x ∧
      (jacobian (e.symm ∘ (A.coord i).symm) x).det ≠ 0

namespace RegularChart

variable (D : A.RegularChart)

structure ChartMetric where
  g : MetricField 4
  domain : g.domain = D.e.source
  smooth : g.IsSmooth 2
  iso : ∀ i y, y ∈ D.e.source → D.e y ∈ (A.coord i).source →
    let J := jacobian (A.coord i ∘ D.e) y
    g.val y = Jᵀ * (A.atlas.chart i).val (A.coord i (D.e y)) * J

structure ChartTime (H : D.ChartMetric) where
  frame : OrthonormalCoframe 3 H.g (-1)
  continuous : ∀ μ, ContinuousOn (fun y => frame.coframe y 0 μ) H.g.domain
  future : ∀ i y, y ∈ D.e.source → D.e y ∈ (A.coord i).source →
    ∀ v, let J := jacobian (A.coord i ∘ D.e) y
    (A.atlas.chart i).IsTimelike (A.coord i (D.e y)) (J *ᵥ v) →
    (A.coframe i).IsFutureDirected (A.coord i (D.e y)) (J *ᵥ v) →
    frame.IsFutureDirected y v

end RegularChart
end PseudoRiemannian.Penrose.SpacetimeAtlas
