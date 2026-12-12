import PseudoRiemannian.Matter.EnergyConditions.PenroseNextBundleLocal
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextBundleCovariance

namespace PseudoRiemannian.Penrose.Surface

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S]

/-- Checking the two local labels at an arbitrary surface point. -/
example (L : Surface A S) (s : S) (T : Fin 4 → ℝ)
    (ht : (A.atlas.chart (L.index s)).IsTimelike (L.point s) T)
    (hf : (A.coframe (L.index s)).IsFutureDirected (L.point s) T) :
    Nonempty (L.NormalFibre s T ≃ Bool) := by
  classical
  obtain ⟨a, b, hab, hpair⟩ := L.normalFibre_exists_pair s T ht hf
  refine ⟨{
    toFun := fun z => if z = a then false else true
    invFun := fun label => if label then b else a
    left_inv := ?_
    right_inv := ?_ }⟩
  · intro z
    rcases hpair z with rfl | rfl <;> simp [hab.symm]
  · intro label
    cases label <;> simp [hab.symm]

end PseudoRiemannian.Penrose.Surface
