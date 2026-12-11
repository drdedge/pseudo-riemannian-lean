import PseudoRiemannian.Hypersurface.ADMCurvature

/-!
# Kinematic evolution and normal connection in ADM coordinates

Here `v = ∂₀ − βⁱ ∂ᵢ = N n`. Keeping this unnormalized direction in
intermediate identities avoids derivatives of the reciprocal lapse.
-/

namespace PseudoRiemannian.ADMMetric

variable {m : ℕ} {s : ℝ} (adm : ADMMetric m s)

/-- Kinematic evolution, with the convention `K = (∂₀h − ℒ_β h)/(2N)`. -/
theorem metric_evolution {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) (i j : Fin m) :
    partialDeriv 0 (fun y => adm.h y i j) x =
      adm.lieDerivShift i j x + 2 * adm.N x * adm.extCurv i j x := by
  unfold extCurv
  have hN := adm.N_ne_zero hx
  field_simp
  ring

/-- Slice Lie derivative of the covariant two-tensor `K` along the shift. -/
noncomputable def lieDerivShiftK (i j : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  ∑ k : Fin m, adm.shift x k * partialDeriv k.succ (adm.extCurv i j) x +
    ∑ k : Fin m, adm.extCurv k j x * partialDeriv i.succ (fun y => adm.shift y k) x +
    ∑ k : Fin m, adm.extCurv i k x * partialDeriv j.succ (fun y => adm.shift y k) x

/-- Slice Hessian `DⱼDᵢN` in spatial coordinates. -/
noncomputable def hessianN (i j : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  partialDeriv j.succ (partialDeriv i.succ adm.N) x -
    ∑ k : Fin m, (adm.sliceMetric (x 0)).christoffel k j i (Fin.tail x) *
      partialDeriv k.succ adm.N x

/-- The normal contraction `Γ⁰_{vμ} = ∂μN / N`, including the time component. -/
theorem christoffel_shift_zero_adm {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 1) (μ : Fin (m + 1)) :
    adm.toMetricField.christoffel 0 0 μ x -
      (∑ l : Fin m, adm.shift x l * adm.toMetricField.christoffel 0 l.succ μ x) =
      partialDeriv μ adm.N x / adm.N x := by
  have h := adm.sum_unitNormal_mul_christoffel_0 hx hg μ
  rw [Fin.sum_univ_succ, unitNormal_zero] at h
  have hsum : (∑ l : Fin m, adm.unitNormal x l.succ *
      adm.toMetricField.christoffel 0 l.succ μ x) =
      -(∑ l : Fin m, adm.shift x l * adm.toMetricField.christoffel 0 l.succ μ x) /
        adm.N x := by
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [unitNormal_succ]; ring
  rw [hsum] at h
  have hN := adm.N_ne_zero hx
  field_simp at h ⊢
  linarith

end PseudoRiemannian.ADMMetric
