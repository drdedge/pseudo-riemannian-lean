import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneTrap

/-! # The surface frame and both contracting future null normals -/

namespace PseudoRiemannian.Penrose.Milne

open Set Filter
open scoped Topology ContDiff
noncomputable section

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "S" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
local notation "X" => (ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

variable {ι : Type*}

def tangent (y : ℝ) (i : Fin 2) : V :=
  if i = 0 then ![-Real.sinh y, 0, Real.cosh y, 0] else ![0, 0, 0, 1]

theorem torusLift_regular : ContDiff ℝ 3 torusLift := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).cosh.neg
  · exact contDiff_const
  · exact (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).sinh
  · exact contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1

private theorem torus_component (u : B) (v : B) (j : Fin 4) :
    fderiv ℝ torusLift u v j = fderiv ℝ (fun w => torusLift w j) u v := by
  have h := (hasFDerivAt_apply (𝕜 := ℝ) j (torusLift u)).comp u
    (torusLift_regular.differentiable (by norm_num) u).hasFDerivAt
  exact (congrArg (fun D : B →L[ℝ] ℝ => D v) h.fderiv).symm

theorem torusLift_tangent (u : B) (i : Fin 2) :
    fderiv ℝ torusLift u (Pi.single i 1) = tangent (u 0) i := by
  have h := hasFDerivAt_apply (𝕜 := ℝ) 0 u
  have hz := hasFDerivAt_apply (𝕜 := ℝ) 1 u
  funext j
  rw [torus_component]
  fin_cases j
  · change fderiv ℝ (- fun x : B => Real.cosh (x 0)) u _ = _
    rw [h.cosh.neg.fderiv]
    fin_cases i <;> simp [tangent]
  · change fderiv ℝ (fun _ : B => (0:ℝ)) u _ = _
    fin_cases i <;> simp [tangent]
  · change fderiv ℝ (fun x : B => Real.sinh (x 0)) u _ = _
    rw [h.sinh.fderiv]
    fin_cases i <;> simp [tangent]
  · change fderiv ℝ (fun x : B => x 1) u _ = _
    rw [hz.fderiv]
    fin_cases i <;> simp [tangent]

theorem normal_diff (b : Bool) (u : B) (ρ : Fin 4) :
    DifferentiableAt ℝ (fun w : B => normal b (w 0) ρ) u := by
  have h := hasFDerivAt_apply (𝕜 := ℝ) 0 u
  fin_cases ρ
  · exact h.cosh.differentiableAt
  · exact differentiableAt_const _
  · exact h.sinh.neg.differentiableAt
  · exact differentiableAt_const _

theorem normal_deriv (b : Bool) (u : B) (i : Fin 2) (j : Fin 4) :
    partialDeriv i (fun w : B => normal b (w 0) j) u =
      if i = 0 then -tangent (u 0) i j else 0 := by
  have h := hasFDerivAt_apply (𝕜 := ℝ) 0 u
  unfold partialDeriv
  fin_cases j
  · change fderiv ℝ (fun x : B => Real.cosh (x 0)) u _ = _
    rw [h.cosh.fderiv]
    fin_cases i <;> simp [tangent]
  · change fderiv ℝ (fun _ : B => axialSign b) u _ = _
    fin_cases i <;> simp [tangent]
  · change fderiv ℝ (- fun x : B => Real.sinh (x 0)) u _ = _
    rw [h.sinh.neg.fderiv]
    fin_cases i <;> simp [tangent]
  · change fderiv ℝ (fun _ : B => (0:ℝ)) u _ = _
    fin_cases i <;> simp [tangent]

theorem tangent_orthonormal (y : ℝ) (i j : Fin 2) :
    ηprod (tangent y i) (tangent y j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [ηprod, tangent]
  nlinarith [Real.cosh_sq_sub_sinh_sq y]

theorem normal_null (y : ℝ) (b : Bool) : ηprod (normal b y) (normal b y) = 0 := by
  cases b <;> simp [ηprod, normal, axialSign] <;> nlinarith [Real.cosh_sq_sub_sinh_sq y]

theorem normal_transverse (y : ℝ) (b : Bool) :
    ηprod (normal b y) (normal (!b) y) = -2 := by
  cases b <;> simp [ηprod, normal, axialSign] <;> nlinarith [Real.cosh_sq_sub_sinh_sq y]

theorem normal_orthogonal (y : ℝ) (b : Bool) (i : Fin 2) :
    ηprod (normal b y) (tangent y i) = 0 := by
  fin_cases i <;> simp [ηprod, normal, tangent, mul_comm]

theorem embed_isEmbedding : Topology.IsEmbedding embed :=
  (isEmbedding_prodMkRight (0:ℝ)).comp (isEmbedding_prodMkRight (0:ℝ))

end
end PseudoRiemannian.Penrose.Milne
