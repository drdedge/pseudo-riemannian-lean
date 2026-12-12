import PseudoRiemannian.Matter.EnergyConditions.PenroseInitial
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Trapped torus in the contracting Milne quotient

In local inertial coordinates the embedding of the torus at remaining time
one and axial position zero is `(-cosh y, 0, sinh y, z)`. Both rapidity
and the last spatial coordinate have period one on the quotient.
-/

namespace PseudoRiemannian.Penrose.Milne

open Set Filter
open scoped Topology ContDiff
noncomputable section

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "S" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
local notation "X" => (ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

variable {ι : Type*}

def ηprod (v w : V) : ℝ := -(v 0 * w 0) + v 1 * w 1 + v 2 * w 2 + v 3 * w 3

def torusLift (u : B) : V := ![-Real.cosh (u 0), 0, Real.sinh (u 0), u 1]

def axialSign (b : Bool) : ℝ := if b then 1 else -1

def normal (b : Bool) (y : ℝ) : V := ![Real.cosh y, axialSign b, -Real.sinh y, 0]

def embed (s : S) : ℝ × X := (0, 0, s)

/-- Chart compatibility only. No tangent, normal, regularity or expansion
properties of the embedded surface are part of the input. -/
structure TrapChart (A : SplitAtlas X ι) where
  index : S → ι
  patch : S → OpenPartialHomeomorph S B
  centre : ∀ s, s ∈ (patch s).source
  inside : ∀ s, MapsTo embed (patch s).source (A.coord (index s)).source
  lift : ∀ s y, y ∈ (patch s).source → A.coord (index s) (embed y) = torusLift (patch s y)
  metric : ∀ s x, x ∈ (A.atlas.chart (index s)).domain → ∀ v w,
    (A.atlas.chart (index s)).inner x v w = ηprod v w
  gamma : ∀ s x, x ∈ (A.atlas.chart (index s)).domain → ∀ i j k,
    (A.atlas.chart (index s)).christoffel i j k x = 0
  clock : ∀ s x, x ∈ (A.atlas.chart (index s)).domain → ∀ v : V,
    (∑ i : Fin 4, (A.coframe (index s)).coframe x 0 i * v i) = v 0

end
end PseudoRiemannian.Penrose.Milne
