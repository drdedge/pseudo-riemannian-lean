import PseudoRiemannian.Matter.EnergyConditions.PenroseScreenFermi
import PseudoRiemannian.Matter.EnergyConditions.PenroseFocal

/-! # Lifting two-component test functions into a parallel screen -/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S}

open scoped Matrix

local notation "V₂" => (Fin 2 → ℝ)
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

noncomputable def screenLift (E : Fin 2 → V) (y : V₂) : V := ∑ j, y j • E j

namespace Surface.InitialNormals.Fermi

variable {I : L.InitialNormals} {a : S × Bool} {γ : ℝ → ℝ × X} {T : ℝ}
  (F : I.Fermi a γ T)

noncomputable def tidalMatrix (t : ℝ) : M₂ :=
  Matrix.of fun i j => (A.atlas.chart F.i).screenTidal (F.x + t • F.k) F.k (F.E i) (F.E j)

end Surface.InitialNormals.Fermi
end PseudoRiemannian.Penrose
