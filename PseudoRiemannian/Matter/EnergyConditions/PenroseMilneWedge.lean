import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneCausal
import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneTrap
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Inertial coordinates on the contracting wedge -/

namespace PseudoRiemannian.Penrose.Milne

open Set Filter
open scoped Topology ContDiff
noncomputable section

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "C" => AddCircle (1 : ℝ)
local notation "S" => (C × C)

open Real

abbrev Cover := ℝ × ℝ × B

def develop (t x : ℝ) (u : B) : V :=
  ![-exp (-t) * cosh (u 0), x, exp (-t) * sinh (u 0), u 1]

def plus (v : V) := -v 0 + v 2
def minus (v : V) := -v 0 - v 2

def wedge : Set V := {v | 0 < plus v ∧ 0 < minus v}

def recover (v : V) : Cover :=
  (-(log (plus v) + log (minus v))/2, v 1, ![(log (plus v) - log (minus v))/2, v 3])

theorem plus_develop (t x : ℝ) (u : B) :
    plus (develop t x u) = exp (-t + u 0) := by
  change -(-exp (-t) * cosh (u 0)) + exp (-t) * sinh (u 0) = _
  rw [exp_add, cosh_eq, sinh_eq]
  ring

theorem minus_develop (t x : ℝ) (u : B) :
    minus (develop t x u) = exp (-t - u 0) := by
  change -(-exp (-t) * cosh (u 0)) - exp (-t) * sinh (u 0) = _
  rw [sub_eq_add_neg (-t), exp_add, cosh_eq, sinh_eq]
  ring

theorem develop_mem (t x : ℝ) (u : B) : develop t x u ∈ wedge := by
  unfold wedge
  simp only [mem_ofPred_eq, plus_develop, minus_develop, exp_pos, and_self]

theorem recover_develop (t x : ℝ) (u : B) : recover (develop t x u) = (t,x,u) := by
  unfold recover
  rw [plus_develop, minus_develop, log_exp, log_exp]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · dsimp; ring
  · ext i
    fin_cases i
    · change (-t + u 0 - (-t - u 0)) / 2 = u 0
      ring
    · rfl

theorem develop_recover {v : V} (hv : v ∈ wedge) :
    develop (recover v).1 (recover v).2.1 (recover v).2.2 = v := by
  have hp : -(recover v).1 + (recover v).2.2 0 = log (plus v) := by
    simp [recover]; ring
  have hm : -(recover v).1 - (recover v).2.2 0 = log (minus v) := by
    simp [recover]; ring
  have h₁ := plus_develop (recover v).1 (recover v).2.1 (recover v).2.2
  have h₂ := minus_develop (recover v).1 (recover v).2.1 (recover v).2.2
  rw [hp, exp_log hv.1] at h₁
  rw [hm, exp_log hv.2] at h₂
  unfold plus at h₁
  unfold minus at h₂
  ext i
  fin_cases i
  · change develop _ _ _ 0 = v 0
    linarith
  · rfl
  · change develop _ _ _ 2 = v 2
    linarith
  · rfl

theorem continuous_develop : Continuous (fun p : Cover => develop p.1 p.2.1 p.2.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [develop] <;> fun_prop

theorem continuous_recover : ContinuousOn recover wedge := by
  intro v hv
  apply ContinuousAt.continuousWithinAt
  have hp : ContinuousAt (fun z => log (plus z)) v :=
    (show Continuous plus by unfold plus; fun_prop).continuousAt.log (ne_of_gt hv.1)
  have hm : ContinuousAt (fun z => log (minus z)) v :=
    (show Continuous minus by unfold minus; fun_prop).continuousAt.log (ne_of_gt hv.2)
  refine ((hp.add hm).neg.div_const 2).prodMk ((continuous_apply 1).continuousAt.prodMk ?_)
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact (hp.sub hm).div_const 2
  · exact (continuous_apply 3).continuousAt

def inertial : OpenPartialHomeomorph Cover V where
  toFun p := develop p.1 p.2.1 p.2.2
  invFun := recover
  source := univ
  target := wedge
  map_source' p _ := develop_mem _ _ _
  map_target' _ _ := trivial
  left_inv' p _ := recover_develop _ _ _
  right_inv' _ hv := develop_recover hv
  open_source := isOpen_univ
  open_target := (isOpen_lt (continuous_const (y := (0 : ℝ))) (show Continuous plus by unfold plus; fun_prop)).inter
    (isOpen_lt (continuous_const (y := (0 : ℝ))) (show Continuous minus by unfold minus; fun_prop))
  continuousOn_toFun := continuous_develop.continuousOn
  continuousOn_invFun := continuous_recover

end
end PseudoRiemannian.Penrose.Milne
