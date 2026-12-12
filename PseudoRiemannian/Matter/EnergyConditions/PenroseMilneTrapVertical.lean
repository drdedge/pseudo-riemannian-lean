import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneTrapAdapted

/-! # Timelike vertical lines of the contracting Milne quotient -/

namespace PseudoRiemannian.Penrose.Milne

open Set Filter
open scoped Topology ContDiff
noncomputable section

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "S" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
local notation "X" => (ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

variable {A : SplitAtlas X S} {C : TrapChart A}

namespace TrapChart.RayCharts

variable (D : C.RayCharts)

private def vertical (x : ℝ) (u : B) (r : ℝ) : V :=
  ![-Real.exp (-r) * Real.cosh (u 0), x, Real.exp (-r) * Real.sinh (u 0), u 1]

private def velocity (u : B) (r : ℝ) : V :=
  ![Real.exp (-r) * Real.cosh (u 0), 0, -Real.exp (-r) * Real.sinh (u 0), 0]

private theorem vertical_smooth (x : ℝ) (u : B) : ContDiff ℝ 1 (vertical x u) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [vertical] <;> fun_prop

private theorem vertical_vel (x : ℝ) (u : B) (r : ℝ) :
    HasDerivAt (vertical x u) (velocity u r) r := by
  have hd := (hasDerivAt_id' r).neg.exp
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [vertical, velocity] using hd.neg.mul_const (Real.cosh (u 0))
  · exact hasDerivAt_const r x
  · simpa [vertical, velocity] using hd.mul_const (Real.sinh (u 0))
  · exact hasDerivAt_const r (u 1)

private theorem velocity_timelike (u : B) (r : ℝ) :
    ηprod (velocity u r) (velocity u r) < 0 := by
  have hn : 0 < Real.exp (-r) ^ 2 := by positivity
  have he : ηprod (velocity u r) (velocity u r) =
      -(Real.exp (-r) ^ 2) * (Real.cosh (u 0) ^ 2 - Real.sinh (u 0) ^ 2) := by
    change -((Real.exp (-r) * Real.cosh (u 0)) * (Real.exp (-r) * Real.cosh (u 0))) +
      0 * 0 + (-Real.exp (-r) * Real.sinh (u 0)) * (-Real.exp (-r) * Real.sinh (u 0)) +
      0 * 0 = _
    ring
  rw [he, Real.cosh_sq_sub_sinh_sq, mul_one]
  exact neg_neg_of_pos hn

include D in
theorem timelikeLines : A.TimelikeLines := by
  intro p r
  refine ⟨continuousAt_id.prodMk continuousAt_const, ?_⟩
  intro i hi
  have hx : A.coord i (r,p) ∈ (A.atlas.chart i).domain := by
    rw [← A.target]
    exact (A.coord i).map_source hi
  have hm := C.metric i
  have hk := C.clock i
  rw [D.idx, id_eq] at hm hk
  have hc : A.coord i ∘ (fun t => (t,p)) = vertical p.1 (C.patch i p.2) :=
    funext fun t => D.formula i (t,p)
  have hd : deriv (A.coord i ∘ (fun t => (t,p))) r = velocity (C.patch i p.2) r := by
    rw [hc, (vertical_vel _ _ _).deriv]
  refine ⟨?_, ?_, ?_⟩
  · rw [hc]
    exact (vertical_smooth _ _).contDiffAt
  · unfold MetricField.IsTimelike
    rw [hd]
    exact (hm _ hx _ _).trans_lt (velocity_timelike _ _)
  · unfold OrthonormalCoframe.IsFutureDirected
    rw [hd]
    refine lt_of_lt_of_eq ?_ (hk _ hx (velocity (C.patch i p.2) r)).symm
    exact mul_pos (Real.exp_pos (-r)) (Real.cosh_pos (C.patch i p.2 0))

end TrapChart.RayCharts
end
end PseudoRiemannian.Penrose.Milne
