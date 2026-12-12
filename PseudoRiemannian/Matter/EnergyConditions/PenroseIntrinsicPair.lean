import PseudoRiemannian.Matter.EnergyConditions.PenroseNextSurface
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextField

namespace PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface

open Set Filter
open scoped Topology ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A : SpacetimeAtlas M ι}
  {S : Type*} [TopologicalSpace S] (L : A.EventSurface S) (T : A.TimelikeField)

/-- The normalization uses the same observer in every patch. -/
def IsRay (s y : S) (v : V) : Prop :=
  let g := A.atlas.chart (L.index s)
  let x := A.coord (L.index s) (L.embed y)
  g.IsNull x v ∧ (A.coframe (L.index s)).IsFutureDirected x v ∧
    (∀ i, g.inner x v (L.tangent s y i) = 0) ∧ g.inner x v (T.val (L.index s) x) = -1

/-- A local ordering of the two normalized rays, allowed to depend on the centre. -/
structure NormalGerms.Ordered {L : A.EventSurface S} (N : L.NormalGerms)
    (T : A.TimelikeField) : Prop where
  smooth : ∀ s b, ContDiffAt ℝ 1 (N.field s b ∘ (L.patch s).symm) (L.patch s s)
  local_pair : ∀ s, ∀ᶠ y in 𝓝 s, (∀ b, ContinuousAt (N.field s b) y) ∧
    Function.Injective (fun b => N.field s b y) ∧ ∀ v, L.IsRay T s y v ↔ ∃ b, N.field s b y = v

end PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface
