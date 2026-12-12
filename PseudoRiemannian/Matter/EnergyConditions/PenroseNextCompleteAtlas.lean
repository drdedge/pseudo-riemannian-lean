import PseudoRiemannian.Matter.EnergyConditions.PenroseNextCompleteTimelike
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextFieldGlobal
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextFieldTangent

/-! # Complete timelike flows on a spacetime atlas -/

open scoped Manifold ContDiff

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

local notation "V" => (Fin 4 → ℝ)
local notation "I" => 𝓘(ℝ, V)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I ∞ M]
  [T2Space M] [SecondCountableTopology M] {ι : Type*} (A : SpacetimeAtlas M ι)

/-- A time-oriented smooth spacetime atlas admits a complete continuous
real flow with future timelike orbits. -/
theorem exists_complete_timelike_flow
    (hchart : ∀ i, A.coord i ∈ IsManifold.maximalAtlas I ∞ M)
    (horient : A.ConsistentTimeOrientation)
    (htime : ∀ i (μ : Fin 4), ContinuousOn (fun x => (A.coframe i).coframe x 0 μ)
      (A.atlas.chart i).domain) :
    ∃ Φ : Flow ℝ M, ∀ x t, A.FutureTimelikeAt (fun u => Φ u x) t := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace V M
  obtain ⟨W⟩ := A.exists_timelikeField hchart horient htime
  exact W.exists_flow_of_tangentSection hchart ((W.contMDiff_toTangentSection hchart).of_le (by norm_num))
    (fun _ _ hx => W.mfderiv_toTangentSection hchart hx)

end PseudoRiemannian.Penrose.SpacetimeAtlas
