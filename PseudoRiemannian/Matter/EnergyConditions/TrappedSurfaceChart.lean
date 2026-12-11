import PseudoRiemannian.Matter.EnergyConditions.TrappedSurface
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Polar pullback of the Schwarzschild product metric

Compare the full angular metric, not only the radius or area of a fibre.
The differential of the sphere-valued polar map sends coordinate velocities to
angular tangent vectors. Its Gram matrix is diag(1, sin² θ). Thus the product
metric on the compact sphere pulls back to the Schwarzschild chart, and its
radial normals agree with the explicit affine null fields in that chart.
The validity of the tensor identity at a degenerate angular parameter does not
make that parameter a regular coordinate system.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Metric Module
noncomputable section
namespace PseudoRiemannian.RoundSphere

local notation "𝓑" => 𝓘(ℝ, ℝ × ℝ)

/-- Spherical angle parametrization into Euclidean three-space. -/
def polarVec (z : ℝ × ℝ) : E :=
  !₂[Real.sin z.1 * Real.cos z.2, Real.sin z.1 * Real.sin z.2, Real.cos z.1]

theorem polarVec_mem (z : ℝ × ℝ) : polarVec z ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [polarVec, Real.norm_eq_abs, mul_pow, sq_abs]
  linear_combination Real.sin z.1 ^ 2 * Real.sin_sq_add_cos_sq z.2 + Real.sin_sq_add_cos_sq z.1

theorem polarVec_contDiff : ContDiff ℝ 1 polarVec := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [polarVec] <;> fun_prop

/-- The same map with values in the unit sphere. -/
def polar : ℝ × ℝ → Ω := Set.codRestrict polarVec _ polarVec_mem

theorem polar_smooth : ContMDiff 𝓑 (𝓡 2) 1 polar := by
  have : Fact (finrank ℝ E = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact polarVec_contDiff.contMDiff.codRestrict_sphere (n := 2) polarVec_mem

/-- Angular velocity as a tangent vector of the actual sphere. -/
def angular (z v : ℝ × ℝ) : T (polar z) :=
  mfderiv 𝓑 (𝓡 2) polar z v

theorem angular_coe (z v : ℝ × ℝ) :
    mvfderiv (𝓡 2) ((↑) : Ω → E) (polar z) (angular z v) =
      fderiv ℝ polarVec z v := by
  have : Fact (finrank ℝ E = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hc : ContMDiff (𝓡 2) 𝓘(ℝ, E) 1 ((↑) : Ω → E) := contMDiff_coe_sphere
  have h := mvfderiv_comp_apply z ((hc (polar z)).mdifferentiableAt one_ne_zero)
    ((polar_smooth z).mdifferentiableAt one_ne_zero) v
  rw [mvfderiv_eq_fderiv] at h
  exact h.symm

theorem polar_deriv (z u : ℝ × ℝ) :
    fderiv ℝ polarVec z u =
      !₂[Real.cos z.1 * u.1 * Real.cos z.2 - Real.sin z.1 * Real.sin z.2 * u.2,
         Real.cos z.1 * u.1 * Real.sin z.2 + Real.sin z.1 * Real.cos z.2 * u.2,
         -Real.sin z.1 * u.1] := by
  have hp (i : Fin 3) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (polarVec z) i).comp z
    ((polarVec_contDiff.differentiable one_ne_zero) z).hasFDerivAt
  have hθ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := z)
  have hφ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := z)
  ext i
  fin_cases i
  · have h := DFunLike.congr_fun ((hp 0).unique (hθ.sin.mul hφ.cos)) u
    change fderiv ℝ polarVec z u 0 =
      Real.sin z.1 * (-Real.sin z.2 * u.2) + Real.cos z.2 * (Real.cos z.1 * u.1) at h
    simp [h]
    ring
  · have h := DFunLike.congr_fun ((hp 1).unique (hθ.sin.mul hφ.sin)) u
    change fderiv ℝ polarVec z u 1 =
      Real.sin z.1 * (Real.cos z.2 * u.2) + Real.sin z.2 * (Real.cos z.1 * u.1) at h
    simp [h]
    ring
  · exact DFunLike.congr_fun ((hp 2).unique hθ.cos) u

theorem unitMetric_angular (z u v : ℝ × ℝ) :
    unitMetric (polar z) (angular z u) (angular z v) =
      u.1 * v.1 + Real.sin z.1 ^ 2 * u.2 * v.2 := by
  unfold unitMetric
  rw [angular_coe, angular_coe, polar_deriv, polar_deriv]
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  linear_combination
    (u.1 * v.1 * Real.cos z.1 ^ 2 + u.2 * v.2 * Real.sin z.1 ^ 2) *
      Real.sin_sq_add_cos_sq z.2 + u.1 * v.1 * Real.sin_sq_add_cos_sq z.1

/-- The angular differential, leaving the time and radius components unchanged. -/
def lift (x v : Fin 4 → ℝ) : T (polar (x 2, x 3)) × (ℝ × ℝ) :=
  (angular (x 2, x 3) (v 2, v 3), v 0, v 1)

/-- Pulling back the product form along the polar map recovers the chart metric. -/
theorem metric_eq_schwarzschild (M : ℝ) (x v w : Fin 4 → ℝ) :
    metric M (x 1) (polar (x 2, x 3)) (lift x v) (lift x w) =
      (schwarzschild M).inner x v w := by
  unfold metric lift MetricField.inner
  simp [unitMetric_angular, Fin.sum_univ_four, schwarzschild, DiagonalMetric.toMetricField_val,
    Matrix.diagonal_apply, schwarzschildDiag_diag_0, schwarzschildDiag_diag_1,
    schwarzschildDiag_diag_2, schwarzschildDiag_diag_3]
  ring

/-- The two radial lifts coincide with the signed chart congruences. -/
theorem normal_eq_schwarzschild (M s : ℝ) (x : Fin 4 → ℝ) :
    lift x (schwarzschildNull M s x) = normal M (x 1) s (polar (x 2, x 3)) := by
  have hz : angular (x 2, x 3) (0, 0) = 0 := by exact map_zero _
  simp [lift, schwarzschildNull, hz, normal]

end PseudoRiemannian.RoundSphere
