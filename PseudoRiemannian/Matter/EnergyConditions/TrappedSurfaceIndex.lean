import PseudoRiemannian.Matter.EnergyConditions.TrappedSurfaceRays
import PseudoRiemannian.Matter.EnergyConditions.PenroseIndex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharpness of the traced index comparison for a Schwarzschild sphere

Ricci vanishes along the actual rays on their open interval. We use the
zero extension of this scalar coefficient to compare test intervals of any
length. No extension of the metric or of a geodesic to the singularity is
implied. At the critical time the linear profile attains zero.
-/

namespace PseudoRiemannian.RoundSphere

open Set Penrose

/-- The scalar Ricci coefficient on either radial ray is identically zero. -/
theorem null_ray_ricci {M : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ schwarzschildInterior M)
    {s : ℝ} (hs : s ^ 2 = 1) {t : ℝ} (ht : t ∈ Ioo (x 1 - 2 * M) (x 1)) :
    let γ := schwarzschildRadialNullCurve M s x
    (∑ i, ∑ j, (schwarzschild M).ricci i j (γ t) * deriv γ t i * deriv γ t j) = 0 := by
  intro γ
  have h := ((null_ray_geodesic hx hs).1 t ht).1
  simp [γ, schwarzschild_ricci_zero h]

/-- For every positive test duration, nonnegativity for all scalar profiles
is equivalent to the exact radius bound. This uses both implications:
the linear profile is necessary, and a completed square proves sufficiency. -/
theorem index_nonnegative_iff (M s : ℝ) (n : Ω) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (∀ f : ℝ → ℝ, ContDiff ℝ 1 f → f t = 0 →
      0 ≤ tracedIndexForm (fun _ => 0) t (expansion r n (normal M r s n)) f) ↔ t ≤ r := by
  rw [expansion_normal]
  constructor
  · intro hi
    have h := hi (fun u => t - u) (contDiff_const.sub contDiff_id) (sub_self _)
    rw [tracedIndexForm_zero_linear] at h
    field_simp at h
    nlinarith
  intro htr f hf he
  let c := f 0 / r
  have hd : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have h1 := hd.intervalIntegrable (μ := MeasureTheory.volume) 0 t
  have h2 := (continuous_const.mul (hd.pow 2) : Continuous (fun u => 2 * (deriv f u)^2)).intervalIntegrable
    (μ := MeasureTheory.volume) 0 t
  have hle : (∫ u in (0 : ℝ)..t, (-4 * c) * deriv f u - 2 * c^2) ≤
      ∫ u in (0 : ℝ)..t, 2 * (deriv f u)^2 := by
    refine intervalIntegral.integral_mono_on ht.le
      ((h1.const_mul _).sub intervalIntegrable_const) h2 ?_
    intro u _
    nlinarith [sq_nonneg (deriv f u + c)]
  rw [intervalIntegral.integral_sub (h1.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub (fun u _ => hf.differentiable (by norm_num) u) h1,
    he, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  have hc : c * r = f 0 := div_mul_cancel₀ _ hr.ne'
  have hterm : -2 / r * f 0 ^ 2 = -2 * c * f 0 := by unfold c; ring
  simp only [tracedIndexForm, zero_mul, sub_zero, hterm]
  nlinarith [mul_le_mul_of_nonneg_right htr (sq_nonneg c), congrArg (fun y => c * y) hc]

/-- The limiting scalar form has an explicit zero mode. -/
theorem index_linear_at_radius (M s : ℝ) (n : Ω) {r : ℝ} (hr : 0 < r) :
    tracedIndexForm (fun _ => 0) r (expansion r n (normal M r s n)) (fun u => r - u) = 0 := by
  rw [expansion_normal, tracedIndexForm_zero_linear]
  rw [sq, ← mul_assoc, div_mul_cancel₀ _ hr.ne']
  ring

end PseudoRiemannian.RoundSphere
