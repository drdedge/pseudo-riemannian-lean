import PseudoRiemannian.Hypersurface.ADMEvolutionGauss
import PseudoRiemannian.Hypersurface.ADMNormal

/-!
# Full-shift ADM evolution of the second fundamental form

Here `K = (∂₀h − ℒ_β h)/(2N)`, so in Lorentzian signature the lapse Hessian
enters with a **plus** sign. The derivation uses the geometric normal-curvature
identity and the Gauss equation before imposing any field equation.
-/

namespace PseudoRiemannian.ADMMetric

variable {m : ℕ} {s : ℝ} (adm : ADMMetric m s)
  {x : Fin (m + 1) → ℝ}

/-- Spatial Ricci identity for arbitrary lapse and shift. -/
theorem ricci_spatial_evolution (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 2) (i j : Fin m) :
    adm.toMetricField.ricci i.succ j.succ x =
      (adm.sliceMetric (x 0)).ricci i j (Fin.tail x) +
      s * (2 * (∑ k : Fin m, adm.extCurv j k x * adm.extCurvMixed k i x) -
        adm.meanCurv x * adm.extCurv i j x) -
      (s * (partialDeriv 0 (adm.extCurv i j) x - adm.lieDerivShiftK i j x) +
        adm.hessianN i j x) / adm.N x := by
  rw [adm.ricci_spatial_normal hx hg, adm.riemann_normal hx hg]
  ring

/-- Exact evolution identity for `K` for both normal signs. The ambient Ricci term
can subsequently be replaced by any prescribed trace-reversed source. -/
theorem extCurv_evolution (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 2) (i j : Fin m) :
    partialDeriv 0 (adm.extCurv i j) x =
      adm.lieDerivShiftK i j x - s * adm.hessianN i j x +
      adm.N x * (s * ((adm.sliceMetric (x 0)).ricci i j (Fin.tail x) -
        adm.toMetricField.ricci i.succ j.succ x) +
        2 * (∑ k : Fin m, adm.extCurv j k x * adm.extCurvMixed k i x) -
        adm.meanCurv x * adm.extCurv i j x) := by
  rw [adm.ricci_spatial_evolution hx hg i j]
  have hN := adm.N_ne_zero hx
  field_simp
  ring_nf
  simp only [show s ^ 2 = 1 by rw [sq, adm.s_mul_s], one_mul, mul_one]
  ring

/-- For s = −1 (Lorentzian when h is positive definite), prescribing the ambient spatial Ricci components
is equivalent to prescribing the evolution of `K`. -/
theorem ricci_spatial_eq_iff_evolution (adm : ADMMetric m (-1)) (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 2) (i j : Fin m) (S : ℝ) :
    adm.toMetricField.ricci i.succ j.succ x = S ↔
    partialDeriv 0 (adm.extCurv i j) x =
      adm.lieDerivShiftK i j x + adm.hessianN i j x +
      adm.N x * (S - (adm.sliceMetric (x 0)).ricci i j (Fin.tail x) +
        2 * (∑ k : Fin m, adm.extCurv j k x * adm.extCurvMixed k i x) -
        adm.meanCurv x * adm.extCurv i j x) := by
  rw [adm.extCurv_evolution hx hg i j]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    apply mul_left_cancel₀ (adm.N_ne_zero hx)
    linear_combination h

/-- Vacuum evolution of `K` for an arbitrary shift in any spatial dimension. -/
theorem vacuum_extCurv_evolution (adm : ADMMetric m (-1)) (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 2)
    (hRic : ∀ μ ν, adm.toMetricField.ricci μ ν x = 0) (i j : Fin m) :
    partialDeriv 0 (adm.extCurv i j) x =
      adm.lieDerivShiftK i j x + adm.hessianN i j x +
      adm.N x * (-(adm.sliceMetric (x 0)).ricci i j (Fin.tail x) +
        2 * (∑ k : Fin m, adm.extCurv j k x * adm.extCurvMixed k i x) -
        adm.meanCurv x * adm.extCurv i j x) := by
  simpa only [zero_sub] using
    (adm.ricci_spatial_eq_iff_evolution hx hg i j 0).mp (hRic i.succ j.succ)

end PseudoRiemannian.ADMMetric
