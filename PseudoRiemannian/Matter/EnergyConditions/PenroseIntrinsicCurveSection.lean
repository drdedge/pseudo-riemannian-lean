import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicTheorem
import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicReplacement

/-! # Inputs to both Penrose comparisons from piecewise C¹ causal curves -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas.CauchyData

open Set
open scoped Manifold ContDiff

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] [T2Space M] {ι : Type*}
  {A : SpacetimeAtlas M ι} {C : Set M}
  [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] [SecondCountableTopology M]

/-- Use the finite piecewise C¹ causal relation for both causal assumptions.
Achronality follows from the Cauchy condition. -/
theorem of_curve_section (hc : A.SmoothCover) (ho : A.ConsistentTimeOrientation)
    (ht : A.ContinuousTimeCoframe)
    (hd : ∀ p q, IsCompact {z | A.CurveReaches p z ∧ A.CurveReaches z q})
    (ha : ∀ p q, A.CurveReaches p q → A.CurveReaches q p → p = q)
    (hs : CauchySection A.Before C)
    (hn : ∀ i, ∀ y ∈ (A.atlas.chart i).domain,
      (A.atlas.chart i).SatisfiesNEC (A.atlas.chart i).einstein y) : A.CauchyData C :=
  of_section hc ho ht (A.chain_diamonds_of_curve_diamonds ho ht hd)
    (A.reaches_antisymm_of_curveReaches ha) hs hn

end PseudoRiemannian.Penrose.SpacetimeAtlas.CauchyData
