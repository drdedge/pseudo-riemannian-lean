import PseudoRiemannian.Matter.EnergyConditions.PenroseNextCausalFlow

open Set

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

example (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    {p q r : M} (hpq : A.Reaches p q) (hqr : A.Before q r) :
    A.Before p r ∧ IsOpen {x | A.Before p x} := by
  exact ⟨A.push_left ht hc hpq hqr, A.future_open ht hc p⟩

end PseudoRiemannian.Penrose.SpacetimeAtlas
