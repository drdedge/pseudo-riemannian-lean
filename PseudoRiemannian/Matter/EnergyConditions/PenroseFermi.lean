import PseudoRiemannian.Matter.EnergyConditions.PenroseInitial
import PseudoRiemannian.Matter.EnergyConditions.PenroseScreen

/-!
# Null Fermi data on a compact segment

One chart contains the selected ray. The metric matrix is constant and its
Christoffel symbols vanish on a slightly extended straight parameter interval.
The initial surface enters by two curves in that chart. Only the trace of
their normal accelerations is prescribed. No variations of the ray are data.
-/

namespace PseudoRiemannian.Penrose.Surface.InitialNormals

open Set Filter
open scoped Topology ContDiff

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S} (D : L.InitialNormals)

local notation "V" => (Fin 4 → ℝ)

/-- Local null Fermi chart data and initial surface edges. -/
structure Fermi (a : S × Bool) (γ : ℝ → ℝ × X) (T : ℝ) where
  i : ι
  x : V
  k : V
  n : V
  E : Fin 2 → V
  p : Fin 2 → ℝ → V
  acc : Fin 2 → V
  inside : ∀ t ∈ Icc 0 T, γ t ∈ (A.coord i).source
  straight : ∀ t ∈ Icc 0 T, A.coord i (γ t) = x + t • k
  flat : ∀ t ∈ Icc 0 T, ∀ᶠ u in 𝓝 t,
    (A.atlas.chart i).val (x + u • k) = (A.atlas.chart i).val x ∧
    ∀ α μ ν, (A.atlas.chart i).christoffel α μ ν (x + u • k) = 0
  null : (A.atlas.chart i).IsNull x k
  dual : (A.atlas.chart i).IsNull x n
  pairing : (A.atlas.chart i).inner x n k = 1
  perp : ∀ j, (A.atlas.chart i).inner x (E j) k = 0
  perp_dual : ∀ j, (A.atlas.chart i).inner x (E j) n = 0
  ortho : ∀ j l, (A.atlas.chart i).inner x (E j) (E l) = if j = l then 1 else 0
  regular : ∀ j, ContDiff ℝ 3 (p j)
  start : ∀ j, p j 0 = x
  edge : ∀ j, ∀ᶠ u in 𝓝 (0 : ℝ), (A.coord i).symm (p j u) ∈ range L.embed
  tangent : ∀ j, HasDerivAt (p j) (E j) 0
  second : ∀ j, HasDerivAt (deriv (p j)) (acc j) 0
  trace_eq : (∑ j, (A.atlas.chart i).inner x (acc j) k) = -D.expansion a

namespace Fermi
variable {D} {a : S × Bool} {γ : ℝ → ℝ × X} {T : ℝ} (F : D.Fermi a γ T)

noncomputable def tidal (j : Fin 2) (t : ℝ) : ℝ :=
  (A.atlas.chart F.i).screenTidal (F.x + t • F.k) F.k (F.E j) (F.E j)

noncomputable def primitive (j : Fin 2) (t : ℝ) : ℝ :=
  ((1 - t / T) * T ^ 2) * (A.atlas.chart F.i).inner F.x (F.acc j) F.k

end Fermi
end PseudoRiemannian.Penrose.Surface.InitialNormals
