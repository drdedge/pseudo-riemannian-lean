import PseudoRiemannian.Hypersurface.LapseCosmology.Helpers

/-!
# Kantowski–Sachs Spacetime with a General Lapse Function `N(t)`

This file specializes `LapseMetric 3 (-1)` to 4-dimensional Kantowski–Sachs spacetime with a
general positive lapse function `N : ℝ → ℝ`:
`ds² = -N(t)² dt² + a(t)² dr² + b(t)² (dθ² + sin² θ dφ²)`.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

section KSLapse

/-- The open coordinate domain for 4D Kantowski–Sachs spacetime with lapse `N(t)`:
`0 < N(t)`, `a(t) ≠ 0`, `b(t) ≠ 0`, and `sin θ ≠ 0`. -/
def ksLapseDomain (a b N : ℝ → ℝ) : Set (Fin 4 → ℝ) :=
  {x | 0 < N (x 0) ∧ a (x 0) ≠ 0 ∧ b (x 0) ≠ 0 ∧ Real.sin (x 2) ≠ 0}

/-- `ksLapseDomain a b N` is open whenever `a`, `b`, and `N` are continuous. -/
theorem isOpen_ksLapseDomain {a b N : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hN : Continuous N) :
    IsOpen (ksLapseDomain a b N) := by
  have h1 : IsOpen {x : Fin 4 → ℝ | 0 < N (x 0)} :=
    isOpen_lt continuous_const (hN.comp (continuous_apply 0))
  have h2 : IsOpen {x : Fin 4 → ℝ | a (x 0) ≠ 0} :=
    isOpen_ne_fun (ha.comp (continuous_apply 0)) continuous_const
  have h3 : IsOpen {x : Fin 4 → ℝ | b (x 0) ≠ 0} :=
    isOpen_ne_fun (hb.comp (continuous_apply 0)) continuous_const
  have h4 : IsOpen {x : Fin 4 → ℝ | Real.sin (x 2) ≠ 0} :=
    isOpen_ne_fun (Real.continuous_sin.comp (continuous_apply 2)) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

/-- The 4D Kantowski–Sachs metric with lapse `N(t)`, packaged as a `DiagonalMetric 4`:
`diag(-N(t)², a(t)², b(t)², b(t)² sin² θ)`. -/
noncomputable def ksLapseDiag (a b N : ℝ → ℝ)
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (hN : ContDiff ℝ 2 N) : DiagonalMetric 4 where
  domain := ksLapseDomain a b N
  isOpen_domain := isOpen_ksLapseDomain ha.continuous hb.continuous hN.continuous
  diag i x :=
    match i with
    | ⟨0, _⟩ => -(N (x 0) ^ 2)
    | ⟨1, _⟩ => a (x 0) ^ 2
    | ⟨2, _⟩ => b (x 0) ^ 2
    | ⟨3, _⟩ => b (x 0) ^ 2 * Real.sin (x 2) ^ 2
  diag_ne_zero x hx i := by
    rcases hx with ⟨hNpos, ha0, hb0, hsin⟩
    fin_cases i
    · exact neg_ne_zero.mpr (pow_ne_zero 2 (ne_of_gt hNpos))
    · exact pow_ne_zero 2 ha0
    · exact pow_ne_zero 2 hb0
    · exact mul_ne_zero (pow_ne_zero 2 hb0) (pow_ne_zero 2 hsin)

/-- The 4D Kantowski–Sachs metric with lapse `N(t)`, packaged as a `LapseMetric 3 (-1)`. -/
noncomputable def ksLapseMetric (a b N : ℝ → ℝ)
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (hN : ContDiff ℝ 2 N) : LapseMetric 3 (-1) :=
  diagToLapseMetric (ksLapseDiag a b N ha hb hN) N (fun _ hx => hx.1)

/-- `ksLapseMetric` and `ksLapseDiag` define the same ambient `MetricField 4`. -/
theorem ksLapseMetric_toMetricField (a b N : ℝ → ℝ)
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (hN : ContDiff ℝ 2 N) :
    (ksLapseMetric a b N ha hb hN).toMetricField = (ksLapseDiag a b N ha hb hN).toMetricField :=
  diagToLapseMetric_toMetricField (ksLapseDiag a b N ha hb hN) N (fun _ hx => hx.1) (fun _ => rfl)

/-- The 4D Kantowski–Sachs metric with lapse `N(t)` is `C^2` on its domain. -/
theorem ksLapse_isSmooth {a b N : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (hN : ContDiff ℝ 2 N) :
    (ksLapseDiag a b N ha hb hN).toMetricField.IsSmooth 2 := by
  rw [DiagonalMetric.toMetricField_isSmooth]
  have hproj : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => x μ) (ksLapseDomain a b N) :=
    fun μ => (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) μ).contDiffOn
  have hN0 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => N (x 0)) (ksLapseDomain a b N) :=
    hN.contDiffOn.comp (hproj 0) (fun _ _ => Set.mem_univ _)
  have ha0 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => a (x 0)) (ksLapseDomain a b N) :=
    ha.contDiffOn.comp (hproj 0) (fun _ _ => Set.mem_univ _)
  have hb0 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => b (x 0)) (ksLapseDomain a b N) :=
    hb.contDiffOn.comp (hproj 0) (fun _ _ => Set.mem_univ _)
  have hsin2 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => Real.sin (x 2) ^ 2) (ksLapseDomain a b N) :=
    ((Real.contDiff_sin.of_le le_top).contDiffOn.comp (hproj 2) (fun _ _ => Set.mem_univ _)).pow 2
  intro i
  fin_cases i
  · exact (hN0.pow 2).neg
  · exact ha0.pow 2
  · exact hb0.pow 2
  · exact (hb0.pow 2).mul hsin2

section KSLapseCurvature

variable {a b N : ℝ → ℝ} {ha : ContDiff ℝ 2 a} {hb : ContDiff ℝ 2 b} {hN : ContDiff ℝ 2 N}

private lemma ksLapse_partialDeriv_diag_1 (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ ((ksLapseDiag a b N ha hb hN).diag 1) x =
      if (0 : Fin 4) = μ then 2 * a (x 0) * deriv a (x 0) else 0 :=
  partialDeriv_fn_sq ha μ x

private lemma ksLapse_partialDeriv_diag_2 (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ ((ksLapseDiag a b N ha hb hN).diag 2) x =
      if (0 : Fin 4) = μ then 2 * b (x 0) * deriv b (x 0) else 0 :=
  partialDeriv_fn_sq hb μ x

private lemma ksLapse_partialDeriv_diag_3 (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ ((ksLapseDiag a b N ha hb hN).diag 3) x =
      (if (0 : Fin 4) = μ then 2 * b (x 0) * deriv b (x 0) * Real.sin (x 2) ^ 2 else 0) +
      (if (2 : Fin 4) = μ then 2 * b (x 0) ^ 2 * Real.sin (x 2) * Real.cos (x 2) else 0) := by
  have heq : (ksLapseDiag a b N ha hb hN).diag 3 =
      fun y : Fin 4 → ℝ => b (y 0) ^ 2 * Real.sin (y 2) ^ 2 := rfl
  rw [heq, partialDeriv_mul μ (diffAt_fn_sq hb x) (diffAt_sin_sq x),
      partialDeriv_fn_sq hb μ x, partialDeriv_sin_sq μ x]
  split_ifs <;> ring

private lemma ksLapse_riemann_0101_scaled {x : Fin 4 → ℝ} (hx : x ∈ ksLapseDomain a b N) :
    ((ksLapseDiag a b N ha hb hN).diag 1 x)⁻¹ *
      (ksLapseDiag a b N ha hb hN).toMetricField.riemann 0 1 0 1 x =
      deriv (deriv a) (x 0) / (a (x 0) * N (x 0) ^ 2) -
        deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3) := by
  refine diag4_lapse_riemann_0j0j (ksLapseDiag a b N ha hb hN) hN ha
    (fun y hy => ne_of_gt hy.1) (fun _ => rfl) (by decide : (1 : Fin 4) ≠ 0)
    (c := fun _ => (1 : ℝ))
    (fun _ _ => by simp [ksLapseDiag])
    (fun _ _ => differentiableAt_const _)
    (fun y _ => partialDeriv_const 0 1 y)
    hx hx.2.1 one_ne_zero

private lemma ksLapse_riemann_0202_scaled {x : Fin 4 → ℝ} (hx : x ∈ ksLapseDomain a b N) :
    ((ksLapseDiag a b N ha hb hN).diag 2 x)⁻¹ *
      (ksLapseDiag a b N ha hb hN).toMetricField.riemann 0 2 0 2 x =
      deriv (deriv b) (x 0) / (b (x 0) * N (x 0) ^ 2) -
        deriv b (x 0) * deriv N (x 0) / (b (x 0) * N (x 0) ^ 3) := by
  refine diag4_lapse_riemann_0j0j (ksLapseDiag a b N ha hb hN) hN hb
    (fun y hy => ne_of_gt hy.1) (fun _ => rfl) (by decide : (2 : Fin 4) ≠ 0)
    (c := fun _ => (1 : ℝ))
    (fun _ _ => by simp [ksLapseDiag])
    (fun _ _ => differentiableAt_const _)
    (fun y _ => partialDeriv_const 0 1 y)
    hx hx.2.2.1 one_ne_zero

private lemma ksLapse_riemann_0303_scaled {x : Fin 4 → ℝ} (hx : x ∈ ksLapseDomain a b N) :
    ((ksLapseDiag a b N ha hb hN).diag 3 x)⁻¹ *
      (ksLapseDiag a b N ha hb hN).toMetricField.riemann 0 3 0 3 x =
      deriv (deriv b) (x 0) / (b (x 0) * N (x 0) ^ 2) -
        deriv b (x 0) * deriv N (x 0) / (b (x 0) * N (x 0) ^ 3) := by
  refine diag4_lapse_riemann_0j0j (ksLapseDiag a b N ha hb hN) hN hb
    (fun y hy => ne_of_gt hy.1) (fun _ => rfl) (by decide : (3 : Fin 4) ≠ 0)
    (c := fun y => Real.sin (y 2) ^ 2)
    (fun _ _ => rfl)
    (fun y _ => diffAt_sin_sq y)
    (fun y _ => by rw [partialDeriv_sin_sq]; simp)
    hx hx.2.2.1 (pow_ne_zero 2 hx.2.2.2)

private lemma ksLapse_chr_022 {x : Fin 4 → ℝ} (hx : x ∈ ksLapseDomain a b N) :
    (ksLapseDiag a b N ha hb hN).toMetricField.christoffel 0 2 2 x =
      b (x 0) * deriv b (x 0) / N (x 0) ^ 2 := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  rw [DiagonalMetric.christoffel_diag_lower_eq _ hx (by decide : (0 : Fin 4) ≠ 2),
      ksLapse_partialDeriv_diag_2]
  simp only [ksLapseDiag, ↓reduceIte]
  field_simp [hN0]

private lemma ksLapse_chr_033 {x : Fin 4 → ℝ} (hx : x ∈ ksLapseDomain a b N) :
    (ksLapseDiag a b N ha hb hN).toMetricField.christoffel 0 3 3 x =
      b (x 0) * deriv b (x 0) * Real.sin (x 2) ^ 2 / N (x 0) ^ 2 := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  rw [DiagonalMetric.christoffel_diag_lower_eq _ hx (by decide : (0 : Fin 4) ≠ 3),
      ksLapse_partialDeriv_diag_3]
  simp only [ksLapseDiag, ↓reduceIte, show (2 : Fin 4) ≠ 0 by decide]
  field_simp [hN0]
  ring

private lemma ksLapse_chr_110 {x : Fin 4 → ℝ} (hx : x ∈ ksLapseDomain a b N) :
    (ksLapseDiag a b N ha hb hN).toMetricField.christoffel 1 1 0 x = deriv a (x 0) / a (x 0) := by
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  rw [DiagonalMetric.christoffel_diag_first_eq _ hx (by decide : (1 : Fin 4) ≠ 0),
      ksLapse_partialDeriv_diag_1]
  simp only [ksLapseDiag, ↓reduceIte]
  field_simp [ha0]

private lemma ksLapse_chr_11_spatial {x : Fin 4 → ℝ} (hx : x ∈ ksLapseDomain a b N)
    {j : Fin 4} (hj : j ≠ 0) :
    (ksLapseDiag a b N ha hb hN).toMetricField.christoffel 1 1 j x = 0 := by
  by_cases hj1 : j = 1
  · subst hj1
    rw [DiagonalMetric.christoffel_diag_eq _ hx 1, ksLapse_partialDeriv_diag_1]
    simp
  · rw [DiagonalMetric.christoffel_diag_first_eq _ hx (Ne.symm hj1), ksLapse_partialDeriv_diag_1]
    simp [Ne.symm hj]

private lemma ksLapse_chr_122 {x : Fin 4 → ℝ} (hx : x ∈ ksLapseDomain a b N) :
    (ksLapseDiag a b N ha hb hN).toMetricField.christoffel 1 2 2 x = 0 := by
  rw [DiagonalMetric.christoffel_diag_lower_eq _ hx (by decide : (1 : Fin 4) ≠ 2),
      ksLapse_partialDeriv_diag_2]
  simp

private lemma ksLapse_chr_133 {x : Fin 4 → ℝ} (hx : x ∈ ksLapseDomain a b N) :
    (ksLapseDiag a b N ha hb hN).toMetricField.christoffel 1 3 3 x = 0 := by
  rw [DiagonalMetric.christoffel_diag_lower_eq _ hx (by decide : (1 : Fin 4) ≠ 3),
      ksLapse_partialDeriv_diag_3]
  simp

private lemma ksLapse_chr_220 {x : Fin 4 → ℝ} (hx : x ∈ ksLapseDomain a b N) :
    (ksLapseDiag a b N ha hb hN).toMetricField.christoffel 2 2 0 x = deriv b (x 0) / b (x 0) := by
  have hb0 : b (x 0) ≠ 0 := hx.2.2.1
  rw [DiagonalMetric.christoffel_diag_first_eq _ hx (by decide : (2 : Fin 4) ≠ 0),
      ksLapse_partialDeriv_diag_2]
  simp only [ksLapseDiag, ↓reduceIte]
  field_simp [hb0]

private lemma ksLapse_chr_22_spatial {x : Fin 4 → ℝ} (hx : x ∈ ksLapseDomain a b N)
    {j : Fin 4} (hj : j ≠ 0) :
    (ksLapseDiag a b N ha hb hN).toMetricField.christoffel 2 2 j x = 0 := by
  by_cases hj2 : j = 2
  · subst hj2
    rw [DiagonalMetric.christoffel_diag_eq _ hx 2, ksLapse_partialDeriv_diag_2]
    simp
  · rw [DiagonalMetric.christoffel_diag_first_eq _ hx (Ne.symm hj2), ksLapse_partialDeriv_diag_2]
    simp [Ne.symm hj]

private lemma ksLapse_chr_233 {x : Fin 4 → ℝ} (hx : x ∈ ksLapseDomain a b N) :
    (ksLapseDiag a b N ha hb hN).toMetricField.christoffel 2 3 3 x =
      -(Real.sin (x 2) * Real.cos (x 2)) := by
  have hb0 : b (x 0) ≠ 0 := hx.2.2.1
  rw [DiagonalMetric.christoffel_diag_lower_eq _ hx (by decide : (2 : Fin 4) ≠ 3),
      ksLapse_partialDeriv_diag_3]
  simp only [ksLapseDiag, show (0 : Fin 4) ≠ 2 by decide, ↓reduceIte, zero_add]
  field_simp [hb0]

private lemma ksLapse_chr_323 {x : Fin 4 → ℝ} (hx : x ∈ ksLapseDomain a b N) :
    (ksLapseDiag a b N ha hb hN).toMetricField.christoffel 3 2 3 x =
      Real.cos (x 2) / Real.sin (x 2) := by
  have hb0 : b (x 0) ≠ 0 := hx.2.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2.2
  rw [DiagonalMetric.christoffel_diag_second_eq _ hx (by decide : (3 : Fin 4) ≠ 2),
      ksLapse_partialDeriv_diag_3]
  simp only [ksLapseDiag, show (0 : Fin 4) ≠ 2 by decide, ↓reduceIte, zero_add]
  field_simp [hb0, hsin]

private lemma ksLapse_riemann_1212 {x : Fin 4 → ℝ} (hx : x ∈ ksLapseDomain a b N) :
    (ksLapseDiag a b N ha hb hN).toMetricField.riemann 1 2 1 2 x =
      deriv a (x 0) * b (x 0) * deriv b (x 0) / (a (x 0) * N (x 0) ^ 2) := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  rw [DiagonalMetric.riemann_diag_pair _ hx (by decide : (1 : Fin 4) ≠ 2)]
  have hd1 : partialDeriv 1 ((ksLapseDiag a b N ha hb hN).toMetricField.christoffel 1 2 2) x = 0 := by
    rw [partialDeriv_congr_on 1 (ksLapseDiag a b N ha hb hN).isOpen_domain hx
      (fun _ hy => ksLapse_chr_122 hy)]
    exact partialDeriv_const 1 0 x
  have hd2 : partialDeriv 2 ((ksLapseDiag a b N ha hb hN).toMetricField.christoffel 1 1 2) x = 0 := by
    rw [partialDeriv_congr_on 2 (ksLapseDiag a b N ha hb hN).isOpen_domain hx
      (fun _ hy => ksLapse_chr_11_spatial hy (by decide : (2 : Fin 4) ≠ 0))]
    exact partialDeriv_const 2 0 x
  rw [hd1, hd2, Fin.sum_univ_four,
      ksLapse_chr_110 hx, ksLapse_chr_022 hx,
      ksLapse_chr_11_spatial hx (by decide : (1 : Fin 4) ≠ 0),
      ksLapse_chr_11_spatial hx (by decide : (2 : Fin 4) ≠ 0),
      ksLapse_chr_11_spatial hx (by decide : (3 : Fin 4) ≠ 0),
      ksLapse_chr_122 hx]
  field_simp [hN0, ha0]
  ring

private lemma ksLapse_riemann_1313 {x : Fin 4 → ℝ} (hx : x ∈ ksLapseDomain a b N) :
    (ksLapseDiag a b N ha hb hN).toMetricField.riemann 1 3 1 3 x =
      deriv a (x 0) * b (x 0) * deriv b (x 0) * Real.sin (x 2) ^ 2 / (a (x 0) * N (x 0) ^ 2) := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  rw [DiagonalMetric.riemann_diag_pair _ hx (by decide : (1 : Fin 4) ≠ 3)]
  have hd1 : partialDeriv 1 ((ksLapseDiag a b N ha hb hN).toMetricField.christoffel 1 3 3) x = 0 := by
    rw [partialDeriv_congr_on 1 (ksLapseDiag a b N ha hb hN).isOpen_domain hx
      (fun _ hy => ksLapse_chr_133 hy)]
    exact partialDeriv_const 1 0 x
  have hd2 : partialDeriv 3 ((ksLapseDiag a b N ha hb hN).toMetricField.christoffel 1 1 3) x = 0 := by
    rw [partialDeriv_congr_on 3 (ksLapseDiag a b N ha hb hN).isOpen_domain hx
      (fun _ hy => ksLapse_chr_11_spatial hy (by decide : (3 : Fin 4) ≠ 0))]
    exact partialDeriv_const 3 0 x
  rw [hd1, hd2, Fin.sum_univ_four,
      ksLapse_chr_110 hx, ksLapse_chr_033 hx,
      ksLapse_chr_11_spatial hx (by decide : (1 : Fin 4) ≠ 0),
      ksLapse_chr_11_spatial hx (by decide : (2 : Fin 4) ≠ 0),
      ksLapse_chr_11_spatial hx (by decide : (3 : Fin 4) ≠ 0),
      ksLapse_chr_133 hx]
  field_simp [hN0, ha0]
  ring

private lemma ksLapse_riemann_2323 {x : Fin 4 → ℝ} (hx : x ∈ ksLapseDomain a b N) :
    (ksLapseDiag a b N ha hb hN).toMetricField.riemann 2 3 2 3 x =
      (1 + deriv b (x 0) ^ 2 / N (x 0) ^ 2) * Real.sin (x 2) ^ 2 := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have hb0 : b (x 0) ≠ 0 := hx.2.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2.2
  rw [DiagonalMetric.riemann_diag_pair _ hx (by decide : (2 : Fin 4) ≠ 3)]
  have hd1 : partialDeriv 2 ((ksLapseDiag a b N ha hb hN).toMetricField.christoffel 2 3 3) x =
      Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2 := by
    rw [partialDeriv_congr_on 2 (ksLapseDiag a b N ha hb hN).isOpen_domain hx
      (fun _ hy => ksLapse_chr_233 hy)]
    have h : HasDerivAt (fun θ => -(Real.sin θ * Real.cos θ))
        (Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2) (x 2) := by
      convert ((Real.hasDerivAt_sin (x 2)).mul (Real.hasDerivAt_cos (x 2))).neg using 1
      ring
    rw [partialDeriv_comp_coord (φ := fun θ => -(Real.sin θ * Real.cos θ)) 2 2 h.differentiableAt,
        h.deriv]
    simp
  have hd2 : partialDeriv 3 ((ksLapseDiag a b N ha hb hN).toMetricField.christoffel 2 2 3) x = 0 := by
    rw [partialDeriv_congr_on 3 (ksLapseDiag a b N ha hb hN).isOpen_domain hx
      (fun _ hy => ksLapse_chr_22_spatial hy (by decide : (3 : Fin 4) ≠ 0))]
    exact partialDeriv_const 3 0 x
  rw [hd1, hd2, Fin.sum_univ_four,
      ksLapse_chr_220 hx, ksLapse_chr_033 hx,
      ksLapse_chr_22_spatial hx (by decide : (1 : Fin 4) ≠ 0),
      ksLapse_chr_22_spatial hx (by decide : (2 : Fin 4) ≠ 0),
      ksLapse_chr_22_spatial hx (by decide : (3 : Fin 4) ≠ 0),
      ksLapse_chr_233 hx, ksLapse_chr_323 hx]
  field_simp [hN0, hb0, hsin]
  ring

/-- Exact scalar curvature of 4D Kantowski–Sachs spacetime with lapse `N(t)`. -/
theorem ksLapse_scalarCurvature {x : Fin 4 → ℝ}
    (hx : x ∈ (ksLapseMetric a b N ha hb hN).domain) :
    (ksLapseMetric a b N ha hb hN).toMetricField.scalarCurvature x =
      2 * (deriv (deriv a) (x 0) / (a (x 0) * N (x 0) ^ 2) -
           deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3) +
           2 * (deriv (deriv b) (x 0) / (b (x 0) * N (x 0) ^ 2) -
                deriv b (x 0) * deriv N (x 0) / (b (x 0) * N (x 0) ^ 3)) +
           2 * deriv a (x 0) * deriv b (x 0) / (a (x 0) * b (x 0) * N (x 0) ^ 2) +
           deriv b (x 0) ^ 2 / (b (x 0) ^ 2 * N (x 0) ^ 2) +
           1 / b (x 0) ^ 2) := by
  rw [ksLapseMetric_toMetricField,
      diag4_scalarCurvature (ksLapseDiag a b N ha hb hN) hx (ksLapse_isSmooth ha hb hN),
      ksLapse_riemann_0101_scaled hx, ksLapse_riemann_0202_scaled hx,
      ksLapse_riemann_0303_scaled hx, ksLapse_riemann_1212 hx,
      ksLapse_riemann_1313 hx, ksLapse_riemann_2323 hx]
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hb0 : b (x 0) ≠ 0 := hx.2.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2.2
  simp only [ksLapseDiag]
  field_simp [hN0, ha0, hb0, hsin]
  ring

/-- Minisuperspace Einstein–Hilbert density identity for 4D Kantowski–Sachs spacetime with
lapse `N(t)`. -/
theorem ksLapse_density_identity {x : Fin 4 → ℝ}
    (hx : x ∈ (ksLapseMetric a b N ha hb hN).domain) :
    N (x 0) * a (x 0) * b (x 0) ^ 2 *
        (ksLapseMetric a b N ha hb hN).toMetricField.scalarCurvature x =
      2 * deriv (fun t => (deriv a t * b t ^ 2 + 2 * a t * b t * deriv b t) / N t) (x 0) -
        2 * (2 * deriv a (x 0) * b (x 0) * deriv b (x 0) + a (x 0) * deriv b (x 0) ^ 2) /
          N (x 0) +
        2 * N (x 0) * a (x 0) := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hb0 : b (x 0) ≠ 0 := hx.2.2.1
  have hda := (diffAt_of_contDiff2 ha (x 0)).hasDerivAt
  have hda' := (diffAt_deriv_of_contDiff2 ha (x 0)).hasDerivAt
  have hdb := (diffAt_of_contDiff2 hb (x 0)).hasDerivAt
  have hdb' := (diffAt_deriv_of_contDiff2 hb (x 0)).hasDerivAt
  have hdN := (diffAt_of_contDiff2 hN (x 0)).hasDerivAt
  have hnum1 : HasDerivAt (fun t => deriv a t * b t ^ 2)
      (deriv (deriv a) (x 0) * b (x 0) ^ 2 + 2 * deriv a (x 0) * b (x 0) * deriv b (x 0)) (x 0) := by
    convert hda'.mul (hdb.pow 2) using 1
    simp only [Pi.pow_apply]
    ring
  have hnum2 : HasDerivAt (fun t => 2 * a t * b t * deriv b t)
      (2 * deriv a (x 0) * b (x 0) * deriv b (x 0) + 2 * a (x 0) * deriv b (x 0) ^ 2 +
        2 * a (x 0) * b (x 0) * deriv (deriv b) (x 0)) (x 0) := by
    have h1 := ((hda.const_mul 2).mul hdb).mul hdb'
    convert h1 using 1
    simp only [Pi.mul_apply]
    ring
  have hd : HasDerivAt (fun t => (deriv a t * b t ^ 2 + 2 * a t * b t * deriv b t) / N t)
      (((deriv (deriv a) (x 0) * b (x 0) ^ 2 + 4 * deriv a (x 0) * b (x 0) * deriv b (x 0) +
          2 * a (x 0) * deriv b (x 0) ^ 2 + 2 * a (x 0) * b (x 0) * deriv (deriv b) (x 0)) *
          N (x 0) -
        (deriv a (x 0) * b (x 0) ^ 2 + 2 * a (x 0) * b (x 0) * deriv b (x 0)) *
          deriv N (x 0)) / N (x 0) ^ 2) (x 0) := by
    have hsum := hnum1.add hnum2
    have hdiv := hsum.div hdN hN0
    convert hdiv using 1
    simp only [Pi.add_apply]
    ring
  rw [ksLapse_scalarCurvature hx, hd.deriv]
  field_simp [hN0, ha0, hb0]
  ring

/-- The `00` Einstein tensor component (Hamiltonian constraint) of 4D Kantowski–Sachs spacetime
with lapse `N(t)`. -/
theorem ksLapse_einstein_00 {x : Fin 4 → ℝ}
    (hx : x ∈ (ksLapseMetric a b N ha hb hN).domain) :
    (ksLapseMetric a b N ha hb hN).toMetricField.einstein 0 0 x =
      2 * deriv a (x 0) * deriv b (x 0) / (a (x 0) * b (x 0)) +
        deriv b (x 0) ^ 2 / b (x 0) ^ 2 +
        N (x 0) ^ 2 / b (x 0) ^ 2 := by
  rw [ksLapseMetric_toMetricField,
      diag4_einstein_00 (ksLapseDiag a b N ha hb hN) hx (ksLapse_isSmooth ha hb hN),
      ksLapse_riemann_1212 hx, ksLapse_riemann_1313 hx, ksLapse_riemann_2323 hx]
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hb0 : b (x 0) ≠ 0 := hx.2.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2.2
  simp only [ksLapseDiag]
  field_simp [hN0, ha0, hb0, hsin]
  ring

/-- Every time slice `t` with `0 < N t`, `a t ≠ 0`, and `b t ≠ 0` contains a point in the
Kantowski–Sachs lapse chart. -/
theorem ksLapse_exists_point {t : ℝ} (hNt : 0 < N t) (hat : a t ≠ 0) (hbt : b t ≠ 0) :
    ∃ x ∈ (ksLapseMetric a b N ha hb hN).domain, x 0 = t := by
  refine ⟨fun i => match i with | 0 => t | 2 => Real.pi / 2 | _ => 0, ?_, rfl⟩
  refine ⟨hNt, hat, hbt, ?_⟩
  simp [Real.sin_pi_div_two]

end KSLapseCurvature

end KSLapse

end PseudoRiemannian
