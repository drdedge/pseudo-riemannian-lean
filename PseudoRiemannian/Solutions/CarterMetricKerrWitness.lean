import PseudoRiemannian.Solutions.CarterMetricKerr
import PseudoRiemannian.Solutions.KerrGeodesics

/-!
# Non-vacuity: Carter conservation along an explicit Kerr geodesic

`kerr_carterConstant_const` assumes a `C²` affinely parametrised geodesic of `kerrMetric M a`.
This file checks that the hypotheses are satisfiable by an explicit curve: the ingoing equatorial
principal null geodesic `kerrEquatorialPN M a E r₀` of `Solutions/KerrGeodesics.lean`
(Programme D), on the affine interval `(0, r₀/E)`.

* `kerrEquatorialPN_contDiffAt`: its coordinate components are `C²` there;
* `kerr_carterConstant_equatorialPN`: the Carter quantity `K(γ', γ')` is constant along it;
* `kerr_carterConstant_equatorialPN_of_lt`: the same with `Δ > 0` discharged for
  `0 < M`, `0 < r₀ < a²/(2M)` (inside the inner horizon when `|a| ≤ M`).

**Scope.** This checks that the hypotheses of the conservation theorem are satisfiable by an
explicit curve. It is not a test of a non-trivial value: along this curve `K(γ', γ') = 0` (by a
hand computation, not stated in Lean: `w(γ') = E r²/Δ`, `Σ = r²`, so
`Δ w² - (Σ²/Δ)(r')² = 0` and `g(γ', γ') = 0`).
-/

open Set Filter Topology

namespace PseudoRiemannian

variable {M a E r₀ : ℝ}

/-- An antiderivative `t ↦ ∫₀ᵗ f` of a function continuous on `[0, b)` and `C¹` on `(0, b)` is
`C²` on `(0, b)`. -/
private theorem contDiffOn_integral {f : ℝ → ℝ} {b : ℝ} (hc : ContinuousOn f (Ico 0 b))
    (hf : ContDiffOn ℝ 1 f (Ioo 0 b)) :
    ContDiffOn ℝ 2 (fun t => ∫ u in (0 : ℝ)..t, f u) (Ioo 0 b) := by
  have hder : ∀ s ∈ Ioo 0 b, HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, f u) (f s) s := by
    intro s hs
    have hsub : uIcc 0 s ⊆ Ico 0 b := by
      rw [uIcc_of_le hs.1.le]
      exact Icc_subset_Ico_right hs.2
    have hint : IntervalIntegrable f MeasureTheory.volume 0 s := (hc.mono hsub).intervalIntegrable
    have hopen : ContinuousOn f (Ioo 0 b) := hc.mono Ioo_subset_Ico_self
    have hmeas : StronglyMeasurableAtFilter f (𝓝 s) :=
      hopen.stronglyMeasurableAtFilter isOpen_Ioo s hs
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas
      (hopen.continuousAt (isOpen_Ioo.mem_nhds hs))
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun s hs => (hder s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact hf.congr fun s hs => (hder s hs).deriv

private theorem delta_pos_Ico (hE : 0 < E) (hΔ : ∀ r, 0 < r → r ≤ r₀ → 0 < kerrDelta M a r)
    {u : ℝ} (hu : u ∈ Ico 0 (r₀ / E)) : 0 < kerrDelta M a (r₀ + -E * u) := by
  have h := (lt_div_iff₀ hE).1 hu.2
  exact hΔ _ (by linarith) (by nlinarith [hu.1])

private theorem contDiff_delta_radius (M a E r₀ : ℝ) :
    ContDiff ℝ 1 (fun u : ℝ => kerrDelta M a (r₀ + -E * u)) := by
  unfold kerrDelta; fun_prop

/-- The coordinate components of the explicit equatorial principal null geodesic are `C²` on the
affine interval `(0, r₀/E)`. -/
theorem kerrEquatorialPN_contDiffAt (hE : 0 < E)
    (hΔ : ∀ r, 0 < r → r ≤ r₀ → 0 < kerrDelta M a r) {s : ℝ} (hs : s ∈ Ioo 0 (r₀ / E))
    (μ : Fin 4) : ContDiffAt ℝ 2 (fun t => kerrEquatorialPN M a E r₀ t μ) s := by
  have hne : ∀ u ∈ Ico 0 (r₀ / E), kerrDelta M a (r₀ + -E * u) ≠ 0 :=
    fun u hu => (delta_pos_Ico hE hΔ hu).ne'
  have hnum : ContDiff ℝ 1 (fun u : ℝ => E * ((r₀ + -E * u) ^ 2 + a ^ 2)) := by fun_prop
  have hT : ContDiffOn ℝ 1 (kerrPNTimeRate M a E r₀ (-E)) (Ico 0 (r₀ / E)) :=
    hnum.contDiffOn.div (contDiff_delta_radius M a E r₀).contDiffOn hne
  have hP : ContDiffOn ℝ 1 (kerrPNPhiRate M a E r₀ (-E)) (Ico 0 (r₀ / E)) :=
    contDiffOn_const.div (contDiff_delta_radius M a E r₀).contDiffOn hne
  have hnhds : Ioo 0 (r₀ / E) ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
  fin_cases μ
  · show ContDiffAt ℝ 2 (fun t => ∫ u in (0 : ℝ)..t, kerrPNTimeRate M a E r₀ (-E) u) s
    exact (contDiffOn_integral hT.continuousOn (hT.mono Ioo_subset_Ico_self)).contDiffAt hnhds
  · show ContDiffAt ℝ 2 (fun t : ℝ => r₀ + -E * t) s
    fun_prop
  · show ContDiffAt ℝ 2 (fun _ : ℝ => Real.pi / 2) s
    exact contDiffAt_const
  · show ContDiffAt ℝ 2 (fun t => ∫ u in (0 : ℝ)..t, kerrPNPhiRate M a E r₀ (-E) u) s
    exact (contDiffOn_integral hP.continuousOn (hP.mono Ioo_subset_Ico_self)).contDiffAt hnhds

/-- **Non-vacuity of the Carter conservation theorem.** Along the explicit ingoing equatorial
principal null geodesic of the verified Kerr metric (`Δ > 0` on `(0, r₀]`, `E > 0`), the Carter
quantity `K_{ab} γ'^a γ'^b` takes the same value at any two affine parameters in `(0, r₀/E)`:
all hypotheses of `kerr_carterConstant_const` are discharged for this curve. -/
theorem kerr_carterConstant_equatorialPN (hE : 0 < E)
    (hΔ : ∀ r, 0 < r → r ≤ r₀ → 0 < kerrDelta M a r) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Ioo 0 (r₀ / E)) (hs₂ : s₂ ∈ Ioo 0 (r₀ / E)) :
    MetricField.killingTensorInner (kerrCarterTensor M a) (kerrEquatorialPN M a E r₀) s₁ =
      MetricField.killingTensorInner (kerrCarterTensor M a) (kerrEquatorialPN M a E r₀) s₂ :=
  kerr_carterConstant_const (convex_Ioo 0 (r₀ / E))
    (fun _ hs μ => kerrEquatorialPN_contDiffAt hE hΔ hs μ)
    (fun _ hs => ⟨(kerr_equatorial_principal_null_geodesic hE hΔ hs).1,
      (kerr_equatorial_principal_null_geodesic hE hΔ hs).2.1⟩) hs₁ hs₂

/-- `kerr_carterConstant_equatorialPN` with the positivity of `Δ` discharged: for `0 < M`, `0 < E`
and `r₀ < a²/(2M)`, `Δ > 0` on `(0, r₀]`. -/
theorem kerr_carterConstant_equatorialPN_of_lt (hM : 0 < M) (hE : 0 < E)
    (hr₀ : r₀ < a ^ 2 / (2 * M)) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Ioo 0 (r₀ / E)) (hs₂ : s₂ ∈ Ioo 0 (r₀ / E)) :
    MetricField.killingTensorInner (kerrCarterTensor M a) (kerrEquatorialPN M a E r₀) s₁ =
      MetricField.killingTensorInner (kerrCarterTensor M a) (kerrEquatorialPN M a E r₀) s₂ :=
  kerr_carterConstant_equatorialPN hE
    (fun _ hr hle => kerrDelta_pos_of_lt hM hr.le (lt_of_le_of_lt hle hr₀)) hs₁ hs₂
end PseudoRiemannian
