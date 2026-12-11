import PseudoRiemannian.Matter.EnergyConditions.PenroseVectorScreen

/-!
# Surface-edge data for transverse vector profiles

The curve need only lie on the surface near its centre. Its first
derivative is the actual screen displacement, while its longitudinal
acceleration determines the boundary term of the vector index form.
-/

namespace PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi

open Set Filter
open scoped Topology Matrix

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S} {I : L.InitialNormals}
  {a : S × Bool} {γ : ℝ → ℝ × X} {T : ℝ}

def VectorBoundary (F : I.Fermi a γ T) (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ y : Fin 2 → ℝ, ∃ p : ℝ → Fin 4 → ℝ, ContDiff ℝ 3 p ∧ p 0 = F.x ∧
    (∀ᶠ u in 𝓝 (0 : ℝ), (A.coord F.i).symm (p u) ∈ range L.embed) ∧
    HasDerivAt p (screenLift F.E y) 0 ∧
    (A.atlas.chart F.i).inner F.x (deriv (deriv p) 0) F.k = -((M *ᵥ y) ⬝ᵥ y)

end PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi
