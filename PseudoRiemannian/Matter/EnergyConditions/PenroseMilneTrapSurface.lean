import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneTrapFrame
import PseudoRiemannian.Matter.EnergyConditions.PenroseAdapted

/-! # A compact trapped surface from the local Milne chart formulas -/

namespace PseudoRiemannian.Penrose.Milne

open Set Filter
open scoped Topology ContDiff
noncomputable section

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "S" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
local notation "X" => (ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

variable {ι : Type*}

namespace TrapChart

variable {A : SplitAtlas X ι} (C : TrapChart A)

private theorem lift_on (s : S) : EqOn
    (A.coord (C.index s) ∘ embed ∘ (C.patch s).symm) torusLift (C.patch s).target := by
  intro u hu
  simp only [Function.comp_apply, C.lift s _ ((C.patch s).map_target hu),
    (C.patch s).right_inv hu]

private theorem tangent_eq (s y : S) (hy : y ∈ (C.patch s).source) (i : Fin 2) :
    fderiv ℝ (A.coord (C.index s) ∘ embed ∘ (C.patch s).symm) (C.patch s y) (Pi.single i 1) =
      tangent (C.patch s y 0) i := by
  have he := (C.lift_on s).eventuallyEq_of_mem
    ((C.patch s).open_target.mem_nhds ((C.patch s).map_source hy))
  rw [he.fderiv_eq, torusLift_tangent]

private theorem mem (s y : S) (hy : y ∈ (C.patch s).source) :
    A.coord (C.index s) (embed y) ∈ (A.atlas.chart (C.index s)).domain := by
  rw [← A.target]
  exact (A.coord _).map_source (C.inside s hy)

def surface : Surface A S where
  embed := embed
  embedding := embed_isEmbedding
  index := C.index
  patch := C.patch
  centre := C.centre
  inside := C.inside
  regular s := (torusLift_regular.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffOn.congr
    (C.lift_on s)
  orthonormal s i j := by
    simp only [C.metric s _ (C.mem s s (C.centre s)), C.tangent_eq s s (C.centre s),
      tangent_orthonormal]

theorem regularThree : C.surface.RegularThree := by
  intro s
  exact (torusLift_regular.contDiffOn.congr (C.lift_on s)).contDiffAt
    ((C.patch s).open_target.mem_nhds ((C.patch s).map_source (C.centre s)))

private theorem normals_germ (s : S) (b : Bool) (ρ : Fin 4) :
    (fun u => normal b (C.patch s ((C.patch s).symm u) 0) ρ) =ᶠ[𝓝 (C.patch s s)]
      (fun u : B => normal b (u 0) ρ) := by
  filter_upwards [(C.patch s).open_target.mem_nhds ((C.patch s).map_source (C.centre s))]
    with u hu
  rw [(C.patch s).right_inv hu]

theorem normal_ne (b : Bool) (y : ℝ) : normal b y ≠ 0 := by
  intro he
  have ht : Real.cosh y = 0 := congrFun he 0
  exact (Real.cosh_pos y).ne' ht

def normals : C.surface.InitialNormals where
  field s b y := normal b (C.patch s y 0)
  diff s b ρ := (normal_diff b (C.patch s s) ρ).congr_of_eventuallyEq (C.normals_germ s b ρ)
  null s b y hy := (C.metric s _ (C.mem s y hy) _ _).trans (normal_null _ _)
  future s b := by
    change 0 < ∑ i : Fin 4, (A.coframe (C.index s)).coframe (A.coord (C.index s) (embed s))
      0 i * normal b (C.patch s s 0) i
    rw [C.clock s _ (C.mem s s (C.centre s))]
    exact Real.cosh_pos _
  nonzero s b := normal_ne b _
  transverse s b := by
    dsimp only [Surface.point, surface]
    rw [C.metric s _ (C.mem s s (C.centre s)), normal_transverse]
    norm_num
  normal s b y hy i := by
    change (A.atlas.chart (C.index s)).inner (A.coord (C.index s) (embed y))
      (normal b (C.patch s y 0))
      (fderiv ℝ (A.coord (C.index s) ∘ embed ∘ (C.patch s).symm) (C.patch s y)
        (Pi.single i 1)) = 0
    rw [C.metric s _ (C.mem s y hy), C.tangent_eq s y hy i, normal_orthogonal]

theorem along_eq (s : S) (b : Bool) (i : Fin 2) :
    C.normals.along (s,b) i = if i = 0 then -tangent (C.patch s s 0) i else 0 := by
  funext j
  have he : partialDeriv i (fun u => normal b (C.patch s ((C.patch s).symm u) 0) j)
      (C.patch s s) = partialDeriv i (fun w : B => normal b (w 0) j) (C.patch s s) := by
    unfold partialDeriv
    rw [(C.normals_germ s b j).fderiv_eq]
  simp only [Surface.InitialNormals.along, normals, surface, Surface.point,
    C.gamma s _ (C.mem s s (C.centre s)), zero_mul, Finset.sum_const_zero, mul_zero,
    add_zero, he, normal_deriv]
  split <;> rfl

theorem expansion_eq (a : S × Bool) : C.normals.expansion a = -1 := by
  obtain ⟨s,b⟩ := a
  have ht (i : Fin 2) : C.surface.tangent s s i = tangent (C.patch s s 0) i :=
    C.tangent_eq s s (C.centre s) i
  have hi (v w : V) : (A.atlas.chart (C.surface.index s)).inner (C.surface.point s) v w =
      ηprod v w := C.metric s _ (C.mem s s (C.centre s)) _ _
  simp only [Surface.InitialNormals.expansion, Fin.sum_univ_two, hi, ht, C.along_eq]
  simp [ηprod, tangent]
  nlinarith [Real.cosh_sq_sub_sinh_sq (C.patch s s 0)]

end TrapChart
end
end PseudoRiemannian.Penrose.Milne
