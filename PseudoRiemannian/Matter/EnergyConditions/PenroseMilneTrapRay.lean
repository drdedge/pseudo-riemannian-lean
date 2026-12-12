import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneTrapSurface
import PseudoRiemannian.Matter.EnergyConditions.PenroseAtlasFlowMaximal
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Exact normal geodesics on the Milne quotient -/

namespace PseudoRiemannian.Penrose.Milne

open Set Filter
open scoped Topology ContDiff
noncomputable section

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "S" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
local notation "X" => (ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

variable {A : SplitAtlas X S} {C : TrapChart A}

/-- Defined as a total function, used only for affine parameters less than one. -/
def ray (a : S × Bool) (r : ℝ) : ℝ × X := (-Real.log (1-r), r * axialSign a.2, a.1)

theorem ray_zero (a : S × Bool) : ray a 0 = embed a.1 := by simp [ray, embed]

theorem ray_continuousAt (a : S × Bool) {r : ℝ} (hr : r < 1) : ContinuousAt (ray a) r := by
  have hn : 1-r ≠ 0 := (sub_pos.mpr hr).ne'
  unfold ray
  fun_prop (disch := assumption)

/-- The same local lift is used for the torus at each time and axial position. -/
structure TrapChart.RayCharts (C : TrapChart A) : Prop where
  idx : C.index = id
  source : ∀ i p, p ∈ (A.coord i).source ↔ p.2.2 ∈ (C.patch i).source
  formula : ∀ i p, A.coord i p = ![-Real.exp (-p.1) * Real.cosh (C.patch i p.2.2 0),
    p.2.1, Real.exp (-p.1) * Real.sinh (C.patch i p.2.2 0), C.patch i p.2.2 1]

namespace TrapChart.RayCharts

variable (D : C.RayCharts)
include D

theorem ray_coord (i : S) (a : S × Bool) {r : ℝ} (hr : r < 1) :
    A.coord i (ray a r) =
      torusLift (C.patch i a.1) + r • normal a.2 (C.patch i a.1 0) := by
  rw [D.formula]
  funext j
  fin_cases j <;> simp [ray, Real.exp_log (sub_pos.mpr hr), torusLift, normal] <;> ring

theorem ray_deriv (i : S) (a : S × Bool) {r : ℝ} (hr : r < 1) :
    HasDerivAt (A.coord i ∘ ray a) (normal a.2 (C.patch i a.1 0)) r := by
  have hd := ((hasDerivAt_id' r).smul_const (normal a.2 (C.patch i a.1 0))).const_add
    (torusLift (C.patch i a.1))
  rw [one_smul] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hr] with t ht
  exact D.ray_coord i a ht

theorem ray_regular (i : S) (a : S × Bool) {r : ℝ} (hr : r < 1) :
    ContDiffAt ℝ 2 (A.coord i ∘ ray a) r := by
  have h : ContDiff ℝ 2 (fun t : ℝ =>
      torusLift (C.patch i a.1) + t • normal a.2 (C.patch i a.1 0)) := by fun_prop
  apply h.contDiffAt.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hr] with t ht
  exact D.ray_coord i a ht

private theorem ray_acc (i : S) (a : S × Bool) {r : ℝ} (hr : r < 1) (j : Fin 4) :
    curveAcc (A.coord i ∘ ray a) j r = 0 := by
  have he : deriv (fun t => (A.coord i ∘ ray a) t j) =ᶠ[𝓝 r]
      (fun _ => normal a.2 (C.patch i a.1 0) j) := by
    filter_upwards [gt_mem_nhds hr] with t ht
    exact (hasDerivAt_pi.mp (D.ray_deriv i a ht) j).deriv
  simp only [curveAcc, iteratedDeriv_succ, iteratedDeriv_zero, he.deriv_eq, deriv_const]

theorem segment (a : S × Bool) {T : ℝ} (hT : T < 1) :
    C.normals.data.Segment a (ray a) T := by
  refine ⟨ray_zero _, ?_, ?_⟩
  · change HasDerivAt (A.coord (C.index a.1) ∘ ray a) (normal a.2 (C.patch a.1 a.1 0)) 0
    rw [D.idx]
    exact D.ray_deriv a.1 a zero_lt_one
  intro r hr
  have hr' := hr.2.trans_lt hT
  refine ⟨ray_continuousAt a hr', ?_⟩
  intro i hi
  have hx : (A.coord i ∘ ray a) r ∈ (A.atlas.chart i).domain := by
    rw [← A.target]
    exact (A.coord i).map_source hi
  have hg := C.gamma i
  have hm := C.metric i
  rw [D.idx, id_eq] at hg hm
  refine ⟨D.ray_regular i a hr', ?_, ?_, ?_⟩
  · intro j
    simp only [D.ray_acc i a hr', hg _ hx, zero_mul, Finset.sum_const_zero, add_zero]
  · unfold MetricField.IsNull
    rw [(D.ray_deriv i a hr').deriv, hm _ hx, normal_null]
  · rw [(D.ray_deriv i a hr').deriv]
    exact TrapChart.normal_ne _ _

end TrapChart.RayCharts
end
end PseudoRiemannian.Penrose.Milne
