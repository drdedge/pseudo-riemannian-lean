import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneTrap
import PseudoRiemannian.Matter.EnergyConditions.PenroseTubeSmooth
import PseudoRiemannian.Solutions.Minkowski

/-! # Local inertial metrics and Lorentz changes of chart on the Milne quotient -/

namespace PseudoRiemannian.Penrose.Milne

open Set
open scoped Matrix

noncomputable section

local notation "V" => (Fin 4 → ℝ)

variable (U : Set V) (hU : IsOpen U)

/-- Restrict the inertial metric to an open chart image. -/
def flat : MetricField 4 where
  domain := U
  isOpen_domain := hU
  val := (minkowski 3).val
  symm x _ := (minkowski 3).symm x (mem_univ _)
  det_ne_zero x _ := (minkowski 3).det_ne_zero x (mem_univ _)

theorem flat_smooth : (flat U hU).IsSmooth 2 := by
  intro i j
  exact (minkowski_isSmooth 3 2 i j).mono (subset_univ U)

/-- Use the inertial coframe, with future pointing in the positive
zeroth-coordinate direction. -/
def flat_coframe : OrthonormalCoframe 3 (flat U hU) (-1) where
  hs := by norm_num
  coframe := fun _ => 1
  det_ne_zero _ _ := by simp
  metric_eq x _ i j := by
    change (Matrix.diagonal (sigDiag 3 (-1))) i j = _
    by_cases hij : i = j
    · subst j; simp [Matrix.one_apply, mul_ite]
    · simp [Matrix.one_apply, mul_ite, hij, Ne.symm hij]

theorem flat_metric (x v w : V) : (flat U hU).inner x v w = ηprod v w := by
  change (∑ i : Fin 4, ∑ j : Fin 4,
    (Matrix.diagonal (sigDiag 3 (-1))) i j * v i * w j) = _
  simp [Matrix.diagonal_apply, ite_mul, Fin.sum_univ_succ, ηprod, add_assoc]

theorem flat_clock (x v : V) :
    (∑ i : Fin 4, (flat_coframe U hU).coframe x 0 i * v i) = v 0 := by
  simp [flat_coframe, Matrix.one_apply, ite_mul]

theorem flat_gamma (x : V) (i j k : Fin 4) :
    (flat U hU).christoffel i j k x = 0 :=
  minkowski_christoffel_zero 3 i j k x

theorem flat_null_convergence (x : V) :
    (flat U hU).SatisfiesNEC (flat U hU).einstein x := by
  intro v _
  change 0 ≤ MetricField.contract02 (minkowski 3).einstein x v v
  simp [MetricField.contract02, minkowski_einstein_zero]

private theorem flat_component (x : V) (i j : Fin 4) :
    (flat U hU).val x i j = ηprod (Pi.single i 1) (Pi.single j 1) := by
  rw [← flat_metric U hU x]
  simp [MetricField.inner, Pi.single_apply, mul_ite]

variable {U W : Set V}

theorem flat_isometry (hU : IsOpen U) (hW : IsOpen W) {f : V → V} {x : V}
    (hf : DifferentiableAt ℝ f x)
    (hi : ∀ v w, ηprod (fderiv ℝ f x v) (fderiv ℝ f x w) = ηprod v w) :
    (flat U hU).val x = (jacobian f x)ᵀ * (flat W hW).val (f x) * jacobian f x := by
  ext i j
  rw [flat_component U hU x i j, ← hi, ← flat_metric W hW (f x), tube_jacobian hf]
  simp only [MetricField.inner, Matrix.mul_apply, Matrix.transpose_apply,
    LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Metric preservation on tangent vectors forces invertibility of the
coordinate Jacobian, including on disconnected overlaps. -/
def flat_transition (hU : IsOpen U) (hW : IsOpen W) (f : V → V) (D : Set V)
    (ho : IsOpen D) (hs : D ⊆ U) (hm : MapsTo f D W) (hf : ContDiffOn ℝ 3 f D)
    (hi : ∀ x ∈ D, ∀ v w, ηprod (fderiv ℝ f x v) (fderiv ℝ f x w) = ηprod v w) :
    ChartTransition (flat U hU) (flat W hW) where
  toFun := f
  overlap := D
  isOpen_overlap := ho
  subset_domain := hs
  mapsTo := hm
  smooth := hf
  isometry x hx := flat_isometry hU hW
    ((hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by norm_num)) (hi x hx)
  det_ne_zero x hx := by
    have he := flat_isometry hU hW
      ((hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by norm_num)) (hi x hx)
    have hn := (flat U hU).det_ne_zero x (hs hx)
    intro hz
    apply hn
    rw [he, Matrix.det_mul, hz, mul_zero]

end
end PseudoRiemannian.Penrose.Milne
