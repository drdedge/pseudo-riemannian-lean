import PseudoRiemannian.Solutions.KerrSchild

/-!
# Null Kerr–Schild decomposition and the radial horizons

For `H = 2Mr / Σ` and `ℓ = dt + dr − a sin²θ dψ`, the metric differs from
the zero-mass background by `H ℓ ⊗ ℓ`. We give a real Lorentzian coframe
that remains invertible as `Δ` changes sign. We then identify the metric
dual of the radial conormal and check nullity at both horizon radii.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

private theorem ks_sigma_eq (a r θ : ℝ) :
    r ^ 2 + a ^ 2 - a ^ 2 * Real.sin θ ^ 2 = kerrSigma a r θ := by
  unfold kerrSigma
  rw [Real.sin_sq]
  ring

/-- Principal null covector in spheroidal Kerr–Schild coordinates. -/
noncomputable def kerrSchildEll (a : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![1, 1, 0, -a * Real.sin (x 2) ^ 2]

/-- The perturbation of the zero-mass background has the explicit rank-one form
`H ℓ ⊗ ℓ` (it can have rank zero where `H = 0`). -/
theorem kerrSchild_rank_one (M a : ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    (kerrSchildMetric M a).val x μ ν = (kerrSchildMetric 0 a).val x μ ν +
      2 * M * x 1 / kerrSigma a (x 1) (x 2) * kerrSchildEll a x μ * kerrSchildEll a x ν := by
  fin_cases μ <;> fin_cases ν <;>
    simp [kerrSchildMetric, kerrSchildMatrix, kerrSchildEll] <;> ring

/-- The vector `−∂t + ∂r` is null and lowers to `ℓ` for every mass, including zero. -/
theorem kerrSchild_ell_null (M a : ℝ) (x : Fin 4 → ℝ) :
    let L : Fin 4 → ℝ := ![-1, 1, 0, 0]
    L ≠ 0 ∧ (kerrSchildMetric M a).IsNull x L ∧
      ∀ μ : Fin 4, ∑ ν : Fin 4, (kerrSchildMetric M a).val x μ ν * L ν =
        kerrSchildEll a x μ := by
  intro L
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have h1 := congrFun h 1
    simp [L] at h1
  · simp [MetricField.IsNull, MetricField.inner, L, kerrSchildMetric, kerrSchildMatrix,
      Fin.sum_univ_four]
    ring
  · intro μ
    fin_cases μ <;> simp [kerrSchildMetric, kerrSchildMatrix, kerrSchildEll, L,
      Fin.sum_univ_four]
    ring

/-- A real coframe independent of roots of `Δ`. With `F = Mr/Σ`, the first two
one-forms are `dt − F ℓ` and `dr − a sin²θ dψ + F ℓ`. -/
noncomputable def kerrSchildCoframeMatrix (M a : ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let S := kerrSigma a (x 1) (x 2)
  let F := M * x 1 / S
  let b := a * Real.sin (x 2) ^ 2
  !![1 - F, -F, 0, F * b;
     F, 1 + F, 0, -(1 + F) * b;
     0, 0, Real.sqrt S, 0;
     0, 0, 0, Real.sqrt S * Real.sin (x 2)]

/-- The oriented coframe determinant is independent of mass. -/
theorem kerrSchildCoframeMatrix_det (M a : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrSchildDomain a) :
    (kerrSchildCoframeMatrix M a x).det = kerrSigma a (x 1) (x 2) * Real.sin (x 2) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove, kerrSchildCoframeMatrix]
  have h := Real.sq_sqrt hx.1.le
  linear_combination Real.sin (x 2) * h

/-- A Lorentzian orthonormal coframe over the entire ingoing chart. -/
noncomputable def kerrSchildCoframe (M a : ℝ) :
    OrthonormalCoframe 3 (kerrSchildMetric M a) (-1) where
  hs := by norm_num
  coframe := kerrSchildCoframeMatrix M a
  det_ne_zero := by
    intro x hx
    rw [kerrSchildCoframeMatrix_det M a hx]
    exact mul_ne_zero hx.1.ne' hx.2
  metric_eq := by
    intro x hx μ ν
    have hS : Real.sqrt (kerrSigma a (x 1) (x 2)) ^ 2 = kerrSigma a (x 1) (x 2) :=
      Real.sq_sqrt hx.1.le
    have hR := sub_eq_iff_eq_add.mp (ks_sigma_eq a (x 1) (x 2))
    have h0 : sigDiag 3 (-1) 0 = -1 := rfl
    have h1 : sigDiag 3 (-1) 1 = 1 := rfl
    have h2 : sigDiag 3 (-1) 2 = 1 := rfl
    have h3 : sigDiag 3 (-1) 3 = 1 := rfl
    fin_cases μ <;> fin_cases ν <;>
      simp [kerrSchildMetric, kerrSchildMatrix, kerrSchildCoframeMatrix, Fin.sum_univ_four,
        h0, h1, h2, h3, hR] <;>
      first | ring1 | linear_combination -hS | linear_combination -(Real.sin (x 2) ^ 2) * hS

/-- The regular Lorentzian coframe is smooth wherever the ingoing metric is defined. -/
theorem kerrSchildCoframe_isSmooth (M a : ℝ) (k : WithTop ℕ∞) :
    (kerrSchildCoframe M a).IsSmooth k := by
  have hr : ContDiffOn ℝ k (fun x : Fin 4 → ℝ => x 1) (kerrSchildDomain a) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (1 : Fin 4)).contDiff.contDiffOn
  have hθ : ContDiffOn ℝ k (fun x : Fin 4 → ℝ => x 2) (kerrSchildDomain a) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (2 : Fin 4)).contDiff.contDiffOn
  have hs := Real.contDiff_sin.comp_contDiffOn hθ
  have hS : ContDiffOn ℝ k (fun x : Fin 4 → ℝ => kerrSigma a (x 1) (x 2))
      (kerrSchildDomain a) := (hr.pow 2).add
        (contDiffOn_const.mul ((Real.contDiff_cos.comp_contDiffOn hθ).pow 2))
  have hsqrt := hS.sqrt (fun _ hx => hx.1.ne')
  have hF : ContDiffOn ℝ k (fun x : Fin 4 → ℝ => M * x 1 / kerrSigma a (x 1) (x 2))
      (kerrSchildDomain a) := (contDiffOn_const.mul hr).div hS (fun _ hx => hx.1.ne')
  have hb : ContDiffOn ℝ k (fun x : Fin 4 → ℝ => a * Real.sin (x 2) ^ 2)
      (kerrSchildDomain a) := contDiffOn_const.mul (hs.pow 2)
  intro μ ν
  fin_cases μ <;> fin_cases ν
  all_goals first
    | exact contDiffOn_const
    | exact contDiffOn_const.sub hF
    | exact hF.neg
    | exact hF.mul hb
    | exact hF
    | exact contDiffOn_const.add hF
    | exact (contDiffOn_const.add hF).neg.mul hb
    | exact hsqrt
    | exact hsqrt.mul hs

/-- The unnormalised radial normal, in the order `(t,r,θ,ψ)`. Its metric dual is
`Σ dr`. Keeping the positive factor avoids division on the horizon. -/
def kerrSchildRadialNormal (M a : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![2 * M * x 1, kerrDelta M a (x 1), 0, a]

/-- Lowering the radial normal gives `Σ dr` on the entire chart. -/
theorem kerrSchild_lower_radialNormal (M a : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrSchildDomain a) (μ : Fin 4) :
    ∑ ν : Fin 4, (kerrSchildMetric M a).val x μ ν * kerrSchildRadialNormal M a x ν =
      if μ = 1 then kerrSigma a (x 1) (x 2) else 0 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := hx.1.ne'
  have hR := ks_sigma_eq a (x 1) (x 2)
  have hΔ : kerrDelta M a (x 1) =
      kerrSigma a (x 1) (x 2) + a ^ 2 * Real.sin (x 2) ^ 2 - 2 * M * x 1 := by
    unfold kerrDelta
    linarith
  fin_cases μ <;>
    simp [kerrSchildMetric, kerrSchildMatrix, kerrSchildRadialNormal, Fin.sum_univ_four, hΔ,
      sub_eq_iff_eq_add.mp hR] <;> field_simp <;> ring

/-- The squared length of the conormal `dr` is `g^{rr}=Δ/Σ`, valid also at the horizons. -/
theorem kerrSchild_inv_rr (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrSchildDomain a) :
    (kerrSchildMetric M a).inv x 1 1 = kerrDelta M a (x 1) / kerrSigma a (x 1) (x 2) := by
  apply (eq_div_iff hx.1.ne').mpr
  let g := kerrSchildMetric M a
  let N := kerrSchildRadialNormal M a x
  have h : ∑ μ : Fin 4, g.inv x 1 μ * (∑ ν : Fin 4, g.val x μ ν * N ν) = N 1 := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, g.sum_inv_mul hx]
    simp
  simp_rw [show ∀ μ, ∑ ν : Fin 4, g.val x μ ν * N ν =
    if μ = 1 then kerrSigma a (x 1) (x 2) else 0 from kerrSchild_lower_radialNormal M a hx] at h
  simpa [g, N, kerrSchildRadialNormal] using h

/-- On a root of `Δ`, the radial normal is nonzero, tangent to `r = const`,
and null. These facts hold independently of a global event-horizon interpretation. -/
theorem kerrSchild_horizon_null (M a : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrSchildDomain a) (hΔ : kerrDelta M a (x 1) = 0) :
    kerrSchildRadialNormal M a x ≠ 0 ∧ kerrSchildRadialNormal M a x 1 = 0 ∧
    (kerrSchildMetric M a).IsNull x (kerrSchildRadialNormal M a x) := by
  refine ⟨fun h => ?_, hΔ, ?_⟩
  · have hm := kerrSchild_lower_radialNormal M a hx 1
    rw [h] at hm
    exact hx.1.ne (by simpa using hm)
  · unfold MetricField.IsNull MetricField.inner
    calc
      _ = ∑ μ : Fin 4,
          (∑ ν : Fin 4, (kerrSchildMetric M a).val x μ ν * kerrSchildRadialNormal M a x ν) *
          kerrSchildRadialNormal M a x μ := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun ν _ => mul_right_comm _ _ _
      _ = 0 := by
        simp_rw [kerrSchild_lower_radialNormal M a hx]
        simp [kerrSchildRadialNormal, hΔ]

/-- Each positive root of `Δ` lies in the ingoing domain off the axis while the
Carter coframe chart excludes it. -/
theorem kerrSchild_horizon_mem (M a : ℝ) {x : Fin 4 → ℝ} (hr : 0 < x 1)
    (hs : Real.sin (x 2) ≠ 0) (hΔ : kerrDelta M a (x 1) = 0) :
    x ∈ kerrSchildDomain a ∧ x ∉ kerrDomain M a := by
  exact ⟨⟨by unfold kerrSigma; positivity, hs⟩, fun h => (ne_of_gt h.2.1) hΔ⟩

/-- For rotating Kerr with positive mass and a real horizon pair, both
`r₊ = M + √(M²−a²)` and `r₋ = M − √(M²−a²)` are positive. The same statement
covers the coincident roots in the extremal case. -/
theorem kerrSchild_both_horizons {M a : ℝ} (hM : 0 < M) (ha : a ≠ 0)
    (hdisc : a ^ 2 ≤ M ^ 2) {x : Fin 4 → ℝ} (hs : Real.sin (x 2) ≠ 0)
    (hr : x 1 = M + Real.sqrt (M ^ 2 - a ^ 2) ∨ x 1 = M - Real.sqrt (M ^ 2 - a ^ 2)) :
    x ∈ kerrSchildDomain a ∧ x ∉ kerrDomain M a ∧
    (kerrSchildMetric M a).IsNull x (kerrSchildRadialNormal M a x) := by
  have hsq := Real.sq_sqrt (sub_nonneg.mpr hdisc)
  have hpos : 0 < x 1 := by
    rcases hr with h | h
    · rw [h]
      positivity
    · rw [h]
      nlinarith [sq_pos_of_ne_zero ha]
  have hΔ : kerrDelta M a (x 1) = 0 := by
    unfold kerrDelta
    rcases hr with h | h <;> rw [h] <;> nlinarith
  obtain ⟨hx, hnot⟩ := kerrSchild_horizon_mem M a hpos hs hΔ
  exact ⟨hx, hnot, (kerrSchild_horizon_null M a hx hΔ).2.2⟩

end PseudoRiemannian
