import PseudoRiemannian.Hypersurface.ADMNormalDifferential
import PseudoRiemannian.Hypersurface.ADMEvolutionConnection

/-!
# Normal-normal curvature for a metric with lapse and arbitrary shift

The spatial Gauss identity provides the purely tangential part of the Ricci tensor.
Here we calculate the remaining term `R⁰_{ivj} = s R_{ninj}`, where `v = N n`.
The two products of connection coefficients cancel the derivatives of the lapse
from the differential part and complete the spatial Hessian and Lie derivative.
-/

namespace PseudoRiemannian.ADMMetric

variable {m : ℕ} {s : ℝ} (adm : ADMMetric m s)

local notation "Γ" => adm.toMetricField.christoffel

/-- The first product of connection coefficients gives the spatial connection
correction in the Hessian of the lapse. -/
private theorem normal_connection_product {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 1) (i j : Fin m) :
    adm.N x * (∑ ρ, adm.alongNormal x (fun μ => Γ 0 μ ρ x) * Γ ρ j.succ i.succ x) =
      adm.alongNormal x (fun μ => partialDeriv μ adm.N x) * Γ 0 j.succ i.succ x +
      ∑ k : Fin m, (adm.sliceMetric (x 0)).christoffel k j i (Fin.tail x) *
        partialDeriv k.succ adm.N x := by
  calc
    _ = ∑ ρ, partialDeriv ρ adm.N x * Γ ρ j.succ i.succ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      unfold alongNormal
      rw [adm.christoffel_shift_zero_adm hx hg]
      have := adm.N_ne_zero hx
      field_simp
    _ = _ := by
      rw [Fin.sum_univ_succ]
      unfold alongNormal
      rw [sub_mul, Finset.sum_mul, sub_add_eq_add_sub, add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [adm.christoffel_spatial_adm hx hg]
      ring

/-- The second connection product supplies a quadratic term and a spatial
derivative of the shift. -/
private theorem spatial_connection_product {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 1) (i j : Fin m) :
    adm.N x * (∑ ρ, Γ 0 j.succ ρ x * adm.alongNormal x (fun μ => Γ ρ μ i.succ x)) =
      partialDeriv j.succ adm.N x * adm.alongNormal x (fun μ => Γ 0 μ i.succ x) -
      s * (∑ k : Fin m, adm.extCurv k j x * partialDeriv i.succ (fun y => adm.shift y k) x) -
      s * adm.N x * (∑ k : Fin m, adm.extCurv j k x * adm.extCurvMixed k i x) := by
  let A := adm.alongNormal x (fun μ => Γ 0 μ i.succ x)
  have hA : A = partialDeriv i.succ adm.N x / adm.N x :=
    adm.christoffel_shift_zero_adm hx hg _
  have htime : adm.N x * Γ 0 j.succ 0 x = partialDeriv j.succ adm.N x +
      adm.N x * (∑ k : Fin m, adm.shift x k * Γ 0 j.succ k.succ x) := by
    have h := adm.christoffel_shift_zero_adm hx hg j.succ
    rw [adm.toMetricField.christoffel_symm hx 0 0 j.succ] at h
    simp_rw [fun k : Fin m => adm.toMetricField.christoffel_symm hx 0 k.succ j.succ] at h
    rw [eq_div_iff (adm.N_ne_zero hx)] at h
    linarith
  have hsum :
      (∑ k : Fin m, adm.N x * (adm.shift x k * Γ 0 j.succ k.succ x) * A) +
      (∑ k : Fin m, adm.N x * (Γ 0 j.succ k.succ x *
        adm.alongNormal x (fun μ => Γ k.succ μ i.succ x))) =
      -(s * (∑ k : Fin m, adm.extCurv k j x * partialDeriv i.succ (fun y => adm.shift y k) x)) -
      s * adm.N x * (∑ k : Fin m, adm.extCurv j k x * adm.extCurvMixed k i x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hA, alongNormal, adm.christoffel_shift_adm hx hg, adm.adm_christoffel_0_ij hx hg,
      adm.extCurv_symm hx k j]
    have := adm.N_ne_zero hx
    field_simp
    ring
  rw [Fin.sum_univ_succ, mul_add, ← mul_assoc, htime]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  change (partialDeriv j.succ adm.N x + _) * A + _ = _
  unfold A at *
  linear_combination hsum

/-- **ADM normal curvature.** The normal projection of the ambient curvature is
expressed entirely in terms of the evolution of `K`, the Lie derivative along
the shift, the slice Hessian of `N` and the quadratic extrinsic curvature. -/
theorem riemann_normal {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 2) (i j : Fin m) :
    adm.toMetricField.riemann 0 i.succ 0 j.succ x -
      (∑ k : Fin m, adm.shift x k * adm.toMetricField.riemann 0 i.succ k.succ j.succ x) =
      -(s / adm.N x) * (partialDeriv 0 (adm.extCurv i j) x - adm.lieDerivShiftK i j x) +
      s * (∑ k : Fin m, adm.extCurv j k x * adm.extCurvMixed k i x) -
      adm.hessianN i j x / adm.N x := by
  have hg1 : adm.toMetricField.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have h₁ := adm.normal_deriv_christoffel_spatial hx hg i j
  have h₂ := adm.spatial_deriv_christoffel_normal hx hg i j
  have h₃ := adm.normal_connection_product hx hg1 i j
  have h₄ := adm.spatial_connection_product hx hg1 i j
  have hR := adm.riemann_normal_expand x i j
  unfold alongNormal at h₁ h₂ h₃ h₄ hR
  rw [hR]
  apply mul_left_cancel₀ (adm.N_ne_zero hx)
  conv_rhs =>
    rw [mul_sub, mul_add, ← mul_assoc (adm.N x) (-(s / adm.N x)), mul_neg,
      mul_div_cancel₀ _ (adm.N_ne_zero hx), mul_div_cancel₀ _ (adm.N_ne_zero hx)]
  unfold lieDerivShiftK hessianN
  linear_combination h₁ - h₂ + h₃ - h₄

end PseudoRiemannian.ADMMetric
