import PseudoRiemannian.Basic.AnalyticFamily
import PseudoRiemannian.Solutions.KerrSchildTransition

/-!
# Vacuum and curvature through both Kerr horizons

At fixed spin and fixed regular Kerr–Schild coordinates, the metric and
curvature are analytic in the mass on the entire real line. At zero mass
Δ is strictly positive, hence the Boyer–Lindquist comparison applies for
all sufficiently small masses. Analytic uniqueness extends both curvature
identities to every mass. In particular the proof does not divide by Δ or
require the Boyer–Lindquist chart between the horizons.
-/

namespace PseudoRiemannian

open scoped Topology

/-- Every regular point of the Kerr–Schild chart belongs to the overlap for
a neighborhood of zero mass, even if it is on a horizon at the target mass. -/
theorem kerrSchild_eventually_overlap {a : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ kerrSchildDomain a) : ∀ᶠ m in 𝓝 (0 : ℝ), x ∈ kerrDomain m a := by
  have hd : 0 < kerrDelta 0 a (x 1) := by
    have hs := hx.1
    unfold kerrSigma at hs
    simp only [kerrDelta, mul_zero, zero_mul, sub_zero]
    rcases eq_or_ne a 0 with ha | ha
    · simpa [ha] using hs
    · positivity
  have hc : Continuous (fun m => kerrDelta m a (x 1)) := by unfold kerrDelta; fun_prop
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hd)] with m hm
  exact ⟨hx.1, hm, hx.2⟩

/-- Ricci flatness throughout the regular chart, with no condition on Δ. -/
theorem kerrSchild_ricci_zero (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrSchildDomain a)
    (μ ν : Fin 4) : (kerrSchildMetric M a).ricci μ ν x = 0 := by
  have h : AnalyticOnNhd ℝ (fun m => (kerrSchildMetric m a).ricci μ ν x) Set.univ := by
    intro m _
    have hj := MetricField.analyticAt_ricci_family (fun t => kerrSchildMetric t a)
      (p := (m, x)) (kerrSchildMetric_analyticAt m a hx) hx μ ν
    exact hj.comp (f := fun t : ℝ => (t, x)) (analyticAt_id.prod analyticAt_const)
  have hz : AnalyticOnNhd ℝ (fun _ : ℝ => (0 : ℝ)) Set.univ :=
    fun _ _ => analyticAt_const
  apply congrFun (h.eq_of_eventuallyEq hz (z₀ := 0) _) M
  filter_upwards [kerrSchild_eventually_overlap hx] with m hm
  exact kerrSchild_ricci_zero_of_delta_pos m a hm μ ν

theorem kerrSchild_scalarCurvature_zero (M a : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrSchildDomain a) : (kerrSchildMetric M a).scalarCurvature x = 0 := by
  simp [MetricField.scalarCurvature, kerrSchild_ricci_zero M a hx]

/-- The vacuum Einstein equations hold also at Δ = 0 and Δ < 0. -/
theorem kerrSchild_einstein_zero (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrSchildDomain a)
    (μ ν : Fin 4) : (kerrSchildMetric M a).einstein μ ν x = 0 := by
  simp [MetricField.einstein, kerrSchild_ricci_zero M a hx, kerrSchild_scalarCurvature_zero M a hx]

/-- Kretschmann scalar throughout the Kerr–Schild domain. -/
theorem kerrSchild_kretschmann (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrSchildDomain a) :
    (kerrSchildMetric M a).kretschmann x =
      48 * M ^ 2 *
        ((x 1) ^ 6 - 15 * (x 1) ^ 4 * a ^ 2 * Real.cos (x 2) ^ 2 +
          15 * (x 1) ^ 2 * a ^ 4 * Real.cos (x 2) ^ 4 - a ^ 6 * Real.cos (x 2) ^ 6) /
        (kerrSigma a (x 1) (x 2)) ^ 6 := by
  let q := ((x 1) ^ 6 - 15 * (x 1) ^ 4 * a ^ 2 * Real.cos (x 2) ^ 2 +
    15 * (x 1) ^ 2 * a ^ 4 * Real.cos (x 2) ^ 4 - a ^ 6 * Real.cos (x 2) ^ 6)
  have h : AnalyticOnNhd ℝ (fun m => (kerrSchildMetric m a).kretschmann x) Set.univ := by
    intro m _
    have hj := MetricField.analyticAt_kretschmann_family (fun t => kerrSchildMetric t a)
      (p := (m, x)) (kerrSchildMetric_analyticAt m a hx) hx
    exact hj.comp (f := fun t : ℝ => (t, x)) (analyticAt_id.prod analyticAt_const)
  have hr : AnalyticOnNhd ℝ
      (fun m : ℝ => 48 * m ^ 2 * q / (kerrSigma a (x 1) (x 2)) ^ 6) Set.univ := by
    intro m _
    rw [show (fun t : ℝ => 48 * t ^ 2 * q / kerrSigma a (x 1) (x 2) ^ 6) =
      (fun t : ℝ => 48 * (t * t) * q / kerrSigma a (x 1) (x 2) ^ 6) by simp [sq]]
    exact ((analyticAt_const.mul (analyticAt_id.mul analyticAt_id)).mul analyticAt_const).div_const
  apply congrFun (h.eq_of_eventuallyEq hr (z₀ := 0) _) M
  filter_upwards [kerrSchild_eventually_overlap hx] with m hm
  exact kerrSchild_kretschmann_of_delta_pos m a hm

end PseudoRiemannian
