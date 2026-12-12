import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

/-!
# Integration on the Banach space of continuous paths

The Picard equation uses a fixed integration operator on the unit interval.
Extending the integrand constantly at each end allows us to apply the fundamental
theorem of calculus even when the evaluation point is an endpoint.
-/

noncomputable section

namespace PseudoRiemannian.Penrose

open Set unitInterval

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def pathIntegralLinear : C(I, E) →ₗ[ℝ] C(I, E) where
  toFun f := ⟨fun t => ∫ u in (0 : ℝ)..(t : ℝ), IccExtend zero_le_one f u, by
    have h : Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..t, IccExtend zero_le_one f u) :=
      continuous_iff_continuousAt.mpr fun t =>
        ((f.continuous.Icc_extend' (h := zero_le_one)).integral_hasStrictDerivAt 0 t).hasDerivAt
          |>.continuousAt
    exact h.comp continuous_subtype_val⟩
  map_add' f g := by
    ext t
    exact intervalIntegral.integral_add
      ((f.continuous.Icc_extend' (h := zero_le_one)).intervalIntegrable _ _)
      ((g.continuous.Icc_extend' (h := zero_le_one)).intervalIntegrable _ _)
  map_smul' c f := by
    ext t
    exact intervalIntegral.integral_smul c (IccExtend zero_le_one f)

private theorem pathIntegralLinear_bound (f : C(I, E)) :
    ‖pathIntegralLinear E f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul]
  refine ((pathIntegralLinear E f).norm_le (norm_nonneg _)).mpr fun t => ?_
  calc
    ‖pathIntegralLinear E f t‖ ≤ ‖f‖ * |(t : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (f := IccExtend zero_le_one f) fun u _ => f.norm_coe_le_norm (projIcc 0 1 zero_le_one u)
    _ ≤ ‖f‖ := by
      rw [sub_zero, abs_of_nonneg t.2.1]
      exact mul_le_of_le_one_right (norm_nonneg _) t.2.2

/-- The primitive of a continuous path with initial value zero. -/
def pathIntegral : C(I, E) →L[ℝ] C(I, E) :=
  (pathIntegralLinear E).mkContinuous 1 (pathIntegralLinear_bound E)

theorem norm_pathIntegral_le : ‖pathIntegral E‖ ≤ 1 :=
  (pathIntegral E).opNorm_le_bound zero_le_one (pathIntegralLinear_bound E)

variable {E}

theorem pathIntegral_apply (f : C(I, E)) (t : I) :
    pathIntegral E f t = ∫ u in (0 : ℝ)..(t : ℝ), IccExtend zero_le_one f u := rfl

@[simp] theorem pathIntegral_zero (f : C(I, E)) : pathIntegral E f 0 = 0 := by
  rw [pathIntegral_apply]
  exact intervalIntegral.integral_same

theorem hasDerivWithinAt_pathIntegral (f : C(I, E)) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s => pathIntegral E f (projIcc 0 1 zero_le_one s))
      (f ⟨t, ht⟩) I t := by
  have h := (f.continuous.Icc_extend' (h := zero_le_one) |>.integral_hasStrictDerivAt 0 t).hasDerivAt
  rw [IccExtend_of_mem _ _ ht] at h
  refine h.hasDerivWithinAt.congr_of_mem (fun s hs => ?_) ht
  rw [projIcc_of_mem _ hs]
  rfl

end PseudoRiemannian.Penrose
