import PseudoRiemannian.Hypersurface.LapseCosmology.Helpers

/-!
# FLRW Spacetime with a General Lapse Function `N(t)`

This file specializes `LapseMetric 3 (-1)` to 4-dimensional FLRW spacetime with a general
positive lapse function `N : ℝ → ℝ`:
`ds² = -N(t)² dt² + a(t)² (dr² / (1 - k r²) + r² dθ² + r² sin² θ dφ²)`.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

section FLRWLapse

/-- The open coordinate domain for 4D FLRW spacetime with lapse `N(t)`:
`0 < N(t)`, `a(t) ≠ 0`, `0 < r`, `0 < 1 - k r²`, and `sin θ ≠ 0`. -/
def flrwLapseDomain (a N : ℝ → ℝ) (k : ℝ) : Set (Fin 4 → ℝ) :=
  {x | 0 < N (x 0) ∧ a (x 0) ≠ 0 ∧ 0 < x 1 ∧ 0 < 1 - k * (x 1) ^ 2 ∧ Real.sin (x 2) ≠ 0}

/-- `flrwLapseDomain a N k` is open whenever `a` and `N` are continuous. -/
theorem isOpen_flrwLapseDomain {a N : ℝ → ℝ} (ha : Continuous a) (hN : Continuous N) (k : ℝ) :
    IsOpen (flrwLapseDomain a N k) := by
  have h1 : IsOpen {x : Fin 4 → ℝ | 0 < N (x 0)} :=
    isOpen_lt continuous_const (hN.comp (continuous_apply 0))
  have h2 : IsOpen {x : Fin 4 → ℝ | a (x 0) ≠ 0} :=
    isOpen_ne_fun (ha.comp (continuous_apply 0)) continuous_const
  have h3 : IsOpen {x : Fin 4 → ℝ | 0 < x 1} :=
    isOpen_lt continuous_const (continuous_apply 1)
  have h4 : IsOpen {x : Fin 4 → ℝ | 0 < 1 - k * (x 1) ^ 2} :=
    isOpen_lt continuous_const
      (continuous_const.sub (continuous_const.mul ((continuous_apply 1).pow 2)))
  have h5 : IsOpen {x : Fin 4 → ℝ | Real.sin (x 2) ≠ 0} :=
    isOpen_ne_fun (Real.continuous_sin.comp (continuous_apply 2)) continuous_const
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- The 4D FLRW metric with lapse `N(t)`, packaged as a `DiagonalMetric 4`:
`diag(-N(t)², a(t)² / (1 - k r²), a(t)² r², a(t)² r² sin² θ)`. -/
noncomputable def flrwLapseDiag (a N : ℝ → ℝ) (k : ℝ)
    (ha : ContDiff ℝ 2 a) (hN : ContDiff ℝ 2 N) : DiagonalMetric 4 where
  domain := flrwLapseDomain a N k
  isOpen_domain := isOpen_flrwLapseDomain ha.continuous hN.continuous k
  diag i x :=
    match i with
    | ⟨0, _⟩ => -(N (x 0) ^ 2)
    | ⟨1, _⟩ => a (x 0) ^ 2 / (1 - k * (x 1) ^ 2)
    | ⟨2, _⟩ => a (x 0) ^ 2 * (x 1) ^ 2
    | ⟨3, _⟩ => a (x 0) ^ 2 * (x 1) ^ 2 * Real.sin (x 2) ^ 2
  diag_ne_zero x hx i := by
    rcases hx with ⟨hNpos, ha0, hr, hkr, hsin⟩
    have hN0 : N (x 0) ≠ 0 := ne_of_gt hNpos
    have hr0 : x 1 ≠ 0 := ne_of_gt hr
    have hkr0 : 1 - k * (x 1) ^ 2 ≠ 0 := ne_of_gt hkr
    fin_cases i
    · exact neg_ne_zero.mpr (pow_ne_zero 2 hN0)
    · exact div_ne_zero (pow_ne_zero 2 ha0) hkr0
    · exact mul_ne_zero (pow_ne_zero 2 ha0) (pow_ne_zero 2 hr0)
    · exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha0) (pow_ne_zero 2 hr0))
        (pow_ne_zero 2 hsin)

/-- The 4D FLRW metric with lapse `N(t)`, packaged as a `LapseMetric 3 (-1)`. -/
noncomputable def flrwLapseMetric (a N : ℝ → ℝ) (k : ℝ)
    (ha : ContDiff ℝ 2 a) (hN : ContDiff ℝ 2 N) : LapseMetric 3 (-1) :=
  diagToLapseMetric (flrwLapseDiag a N k ha hN) N (fun _ hx => hx.1)

/-- `flrwLapseMetric` and `flrwLapseDiag` define the same ambient `MetricField 4`. -/
theorem flrwLapseMetric_toMetricField (a N : ℝ → ℝ) (k : ℝ)
    (ha : ContDiff ℝ 2 a) (hN : ContDiff ℝ 2 N) :
    (flrwLapseMetric a N k ha hN).toMetricField = (flrwLapseDiag a N k ha hN).toMetricField :=
  diagToLapseMetric_toMetricField (flrwLapseDiag a N k ha hN) N (fun _ hx => hx.1) (fun _ => rfl)

/-- The 4D FLRW metric with lapse `N(t)` is `C^2` on its domain. -/
theorem flrwLapse_isSmooth {a N : ℝ → ℝ} {k : ℝ} (ha : ContDiff ℝ 2 a) (hN : ContDiff ℝ 2 N) :
    (flrwLapseDiag a N k ha hN).toMetricField.IsSmooth 2 := by
  rw [DiagonalMetric.toMetricField_isSmooth]
  have hproj : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => x μ) (flrwLapseDomain a N k) :=
    fun μ => (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) μ).contDiffOn
  have hN0 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => N (x 0)) (flrwLapseDomain a N k) :=
    hN.contDiffOn.comp (hproj 0) (fun _ _ => Set.mem_univ _)
  have ha0 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => a (x 0)) (flrwLapseDomain a N k) :=
    ha.contDiffOn.comp (hproj 0) (fun _ _ => Set.mem_univ _)
  have ha2 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => a (x 0) ^ 2) (flrwLapseDomain a N k) := ha0.pow 2
  have hr2 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => (x 1) ^ 2) (flrwLapseDomain a N k) :=
    (hproj 1).pow 2
  have hsin2 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => Real.sin (x 2) ^ 2) (flrwLapseDomain a N k) :=
    ((Real.contDiff_sin.of_le le_top).contDiffOn.comp (hproj 2) (fun _ _ => Set.mem_univ _)).pow 2
  intro i
  fin_cases i
  · exact (hN0.pow 2).neg
  · exact ha2.div (contDiffOn_const.sub (contDiffOn_const.mul hr2))
      (fun x hx => ne_of_gt hx.2.2.2.1)
  · exact ha2.mul hr2
  · exact (ha2.mul hr2).mul hsin2

section FLRWLapseCurvature

variable {a N : ℝ → ℝ} {k : ℝ} {ha : ContDiff ℝ 2 a} {hN : ContDiff ℝ 2 N}

private lemma flrwLapse_hasDerivAt_inv_sub (k r : ℝ) (hkr : 1 - k * r ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ => (1 - k * s ^ 2)⁻¹) (2 * k * r / (1 - k * r ^ 2) ^ 2) r := by
  have hinner : HasDerivAt (fun s : ℝ => 1 - k * s ^ 2) (-(2 * k * r)) r := by
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r ^ (2 - 1)) r := hasDerivAt_pow 2 r
    convert (hasDerivAt_const r (1 : ℝ)).sub (hsq.const_mul k) using 1
    ring
  convert hinner.inv hkr using 1
  field_simp [hkr]

private lemma flrwLapse_partialDeriv_diag_1 {x : Fin 4 → ℝ} (hx : x ∈ flrwLapseDomain a N k)
    (μ : Fin 4) :
    partialDeriv μ ((flrwLapseDiag a N k ha hN).diag 1) x =
      (if (0 : Fin 4) = μ then 2 * a (x 0) * deriv a (x 0) / (1 - k * (x 1) ^ 2) else 0) +
      (if (1 : Fin 4) = μ then 2 * k * x 1 * a (x 0) ^ 2 / (1 - k * (x 1) ^ 2) ^ 2 else 0) := by
  have hkr : 1 - k * (x 1) ^ 2 ≠ 0 := ne_of_gt hx.2.2.2.1
  have hinv_d := flrwLapse_hasDerivAt_inv_sub k (x 1) hkr
  have hinv_diff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (1 - k * (y 1) ^ 2)⁻¹) x :=
    ((differentiableAt_const (1 : ℝ)).fun_sub
      ((differentiableAt_const k).fun_mul (diffAt_r_sq x))).inv hkr
  have heq : (flrwLapseDiag a N k ha hN).diag 1 =
      fun y : Fin 4 → ℝ => a (y 0) ^ 2 * (1 - k * (y 1) ^ 2)⁻¹ := by
    ext y; simp [flrwLapseDiag, div_eq_mul_inv]
  rw [heq, partialDeriv_mul μ (diffAt_fn_sq ha x) hinv_diff, partialDeriv_fn_sq ha μ x,
      partialDeriv_comp_coord (φ := fun r => (1 - k * r ^ 2)⁻¹) μ 1 hinv_d.differentiableAt,
      hinv_d.deriv]
  split_ifs <;> ring

private lemma flrwLapse_partialDeriv_diag_2 (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ ((flrwLapseDiag a N k ha hN).diag 2) x =
      (if (0 : Fin 4) = μ then 2 * a (x 0) * deriv a (x 0) * (x 1) ^ 2 else 0) +
      (if (1 : Fin 4) = μ then 2 * a (x 0) ^ 2 * x 1 else 0) := by
  have heq : (flrwLapseDiag a N k ha hN).diag 2 =
      fun y : Fin 4 → ℝ => a (y 0) ^ 2 * (y 1) ^ 2 := rfl
  rw [heq, partialDeriv_mul μ (diffAt_fn_sq ha x) (diffAt_r_sq x),
      partialDeriv_fn_sq ha μ x, partialDeriv_r_sq μ x]
  split_ifs <;> ring

private lemma flrwLapse_partialDeriv_diag_3 (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ ((flrwLapseDiag a N k ha hN).diag 3) x =
      (if (0 : Fin 4) = μ then 2 * a (x 0) * deriv a (x 0) * (x 1) ^ 2 * Real.sin (x 2) ^ 2 else 0) +
      (if (1 : Fin 4) = μ then 2 * a (x 0) ^ 2 * x 1 * Real.sin (x 2) ^ 2 else 0) +
      (if (2 : Fin 4) = μ then 2 * a (x 0) ^ 2 * (x 1) ^ 2 * Real.sin (x 2) * Real.cos (x 2) else 0) := by
  have heq : (flrwLapseDiag a N k ha hN).diag 3 =
      fun y : Fin 4 → ℝ => (a (y 0) ^ 2 * (y 1) ^ 2) * Real.sin (y 2) ^ 2 := rfl
  rw [heq, partialDeriv_mul μ ((diffAt_fn_sq ha x).fun_mul (diffAt_r_sq x)) (diffAt_sin_sq x),
      partialDeriv_mul μ (diffAt_fn_sq ha x) (diffAt_r_sq x),
      partialDeriv_fn_sq ha μ x, partialDeriv_r_sq μ x, partialDeriv_sin_sq μ x]
  split_ifs <;> ring

private lemma flrwLapse_riemann_0101_scaled {x : Fin 4 → ℝ} (hx : x ∈ flrwLapseDomain a N k) :
    ((flrwLapseDiag a N k ha hN).diag 1 x)⁻¹ *
      (flrwLapseDiag a N k ha hN).toMetricField.riemann 0 1 0 1 x =
      deriv (deriv a) (x 0) / (a (x 0) * N (x 0) ^ 2) -
        deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3) := by
  refine diag4_lapse_riemann_0j0j (flrwLapseDiag a N k ha hN) hN ha
    (fun y hy => ne_of_gt hy.1) (fun _ => rfl) (by decide : (1 : Fin 4) ≠ 0)
    (c := fun y => (1 - k * (y 1) ^ 2)⁻¹)
    (fun y _ => by simp [flrwLapseDiag, div_eq_mul_inv])
    (fun y hy => ((differentiableAt_const (1 : ℝ)).fun_sub
      ((differentiableAt_const k).fun_mul (diffAt_r_sq y))).inv (ne_of_gt hy.2.2.2.1))
    (fun y hy => by
      have hkr : 1 - k * (y 1) ^ 2 ≠ 0 := ne_of_gt hy.2.2.2.1
      rw [partialDeriv_comp_coord (φ := fun r => (1 - k * r ^ 2)⁻¹) 0 1
        (flrwLapse_hasDerivAt_inv_sub k (y 1) hkr).differentiableAt]
      simp)
    hx hx.2.1 (inv_ne_zero (ne_of_gt hx.2.2.2.1))

private lemma flrwLapse_riemann_0202_scaled {x : Fin 4 → ℝ} (hx : x ∈ flrwLapseDomain a N k) :
    ((flrwLapseDiag a N k ha hN).diag 2 x)⁻¹ *
      (flrwLapseDiag a N k ha hN).toMetricField.riemann 0 2 0 2 x =
      deriv (deriv a) (x 0) / (a (x 0) * N (x 0) ^ 2) -
        deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3) := by
  refine diag4_lapse_riemann_0j0j (flrwLapseDiag a N k ha hN) hN ha
    (fun y hy => ne_of_gt hy.1) (fun _ => rfl) (by decide : (2 : Fin 4) ≠ 0)
    (c := fun y => (y 1) ^ 2)
    (fun _ _ => rfl)
    (fun y _ => diffAt_r_sq y)
    (fun y _ => by rw [partialDeriv_r_sq]; simp)
    hx hx.2.1 (pow_ne_zero 2 (ne_of_gt hx.2.2.1))

private lemma flrwLapse_riemann_0303_scaled {x : Fin 4 → ℝ} (hx : x ∈ flrwLapseDomain a N k) :
    ((flrwLapseDiag a N k ha hN).diag 3 x)⁻¹ *
      (flrwLapseDiag a N k ha hN).toMetricField.riemann 0 3 0 3 x =
      deriv (deriv a) (x 0) / (a (x 0) * N (x 0) ^ 2) -
        deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3) := by
  refine diag4_lapse_riemann_0j0j (flrwLapseDiag a N k ha hN) hN ha
    (fun y hy => ne_of_gt hy.1) (fun _ => rfl) (by decide : (3 : Fin 4) ≠ 0)
    (c := fun y => (y 1) ^ 2 * Real.sin (y 2) ^ 2)
    (fun y _ => by simp [flrwLapseDiag, mul_assoc])
    (fun y _ => (diffAt_r_sq y).fun_mul (diffAt_sin_sq y))
    (fun y _ => by
      rw [partialDeriv_mul 0 (diffAt_r_sq y) (diffAt_sin_sq y),
          partialDeriv_r_sq 0 y, partialDeriv_sin_sq 0 y]
      simp)
    hx hx.2.1 (mul_ne_zero (pow_ne_zero 2 (ne_of_gt hx.2.2.1)) (pow_ne_zero 2 hx.2.2.2.2))

private lemma flrwLapse_chr_022 {x : Fin 4 → ℝ} (hx : x ∈ flrwLapseDomain a N k) :
    (flrwLapseDiag a N k ha hN).toMetricField.christoffel 0 2 2 x =
      a (x 0) * deriv a (x 0) * (x 1) ^ 2 / N (x 0) ^ 2 := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  rw [DiagonalMetric.christoffel_diag_lower_eq _ hx (by decide : (0 : Fin 4) ≠ 2),
      flrwLapse_partialDeriv_diag_2]
  simp only [flrwLapseDiag, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide]
  field_simp [hN0]
  ring

private lemma flrwLapse_chr_033 {x : Fin 4 → ℝ} (hx : x ∈ flrwLapseDomain a N k) :
    (flrwLapseDiag a N k ha hN).toMetricField.christoffel 0 3 3 x =
      a (x 0) * deriv a (x 0) * (x 1) ^ 2 * Real.sin (x 2) ^ 2 / N (x 0) ^ 2 := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  rw [DiagonalMetric.christoffel_diag_lower_eq _ hx (by decide : (0 : Fin 4) ≠ 3),
      flrwLapse_partialDeriv_diag_3]
  simp only [flrwLapseDiag, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 0 by decide]
  field_simp [hN0]
  ring

private lemma flrwLapse_chr_110 {x : Fin 4 → ℝ} (hx : x ∈ flrwLapseDomain a N k) :
    (flrwLapseDiag a N k ha hN).toMetricField.christoffel 1 1 0 x = deriv a (x 0) / a (x 0) := by
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hkr : 1 - k * (x 1) ^ 2 ≠ 0 := ne_of_gt hx.2.2.2.1
  rw [DiagonalMetric.christoffel_diag_first_eq _ hx (by decide : (1 : Fin 4) ≠ 0),
      flrwLapse_partialDeriv_diag_1 hx]
  simp only [flrwLapseDiag, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide]
  field_simp [ha0, hkr]
  ring

private lemma flrwLapse_chr_111 {x : Fin 4 → ℝ} (hx : x ∈ flrwLapseDomain a N k) :
    (flrwLapseDiag a N k ha hN).toMetricField.christoffel 1 1 1 x =
      k * x 1 / (1 - k * (x 1) ^ 2) := by
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hkr : 1 - k * (x 1) ^ 2 ≠ 0 := ne_of_gt hx.2.2.2.1
  rw [DiagonalMetric.christoffel_diag_eq _ hx 1, flrwLapse_partialDeriv_diag_1 hx]
  simp only [flrwLapseDiag, show (0 : Fin 4) ≠ 1 by decide, ↓reduceIte]
  field_simp [ha0, hkr]
  ring

private lemma flrwLapse_chr_112 {x : Fin 4 → ℝ} (hx : x ∈ flrwLapseDomain a N k) :
    (flrwLapseDiag a N k ha hN).toMetricField.christoffel 1 1 2 x = 0 := by
  rw [DiagonalMetric.christoffel_diag_first_eq _ hx (by decide : (1 : Fin 4) ≠ 2),
      flrwLapse_partialDeriv_diag_1 hx]
  simp

private lemma flrwLapse_chr_113 {x : Fin 4 → ℝ} (hx : x ∈ flrwLapseDomain a N k) :
    (flrwLapseDiag a N k ha hN).toMetricField.christoffel 1 1 3 x = 0 := by
  rw [DiagonalMetric.christoffel_diag_first_eq _ hx (by decide : (1 : Fin 4) ≠ 3),
      flrwLapse_partialDeriv_diag_1 hx]
  simp

private lemma flrwLapse_chr_122 {x : Fin 4 → ℝ} (hx : x ∈ flrwLapseDomain a N k) :
    (flrwLapseDiag a N k ha hN).toMetricField.christoffel 1 2 2 x =
      -(x 1 * (1 - k * (x 1) ^ 2)) := by
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hkr : 1 - k * (x 1) ^ 2 ≠ 0 := ne_of_gt hx.2.2.2.1
  rw [DiagonalMetric.christoffel_diag_lower_eq _ hx (by decide : (1 : Fin 4) ≠ 2),
      flrwLapse_partialDeriv_diag_2]
  simp only [flrwLapseDiag, show (0 : Fin 4) ≠ 1 by decide, ↓reduceIte]
  field_simp [ha0, hkr]
  ring

private lemma flrwLapse_chr_133 {x : Fin 4 → ℝ} (hx : x ∈ flrwLapseDomain a N k) :
    (flrwLapseDiag a N k ha hN).toMetricField.christoffel 1 3 3 x =
      -(x 1 * (1 - k * (x 1) ^ 2) * Real.sin (x 2) ^ 2) := by
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hkr : 1 - k * (x 1) ^ 2 ≠ 0 := ne_of_gt hx.2.2.2.1
  rw [DiagonalMetric.christoffel_diag_lower_eq _ hx (by decide : (1 : Fin 4) ≠ 3),
      flrwLapse_partialDeriv_diag_3]
  simp only [flrwLapseDiag, show (0 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 1 by decide,
    ↓reduceIte]
  field_simp [ha0, hkr]
  ring

private lemma flrwLapse_chr_220 {x : Fin 4 → ℝ} (hx : x ∈ flrwLapseDomain a N k) :
    (flrwLapseDiag a N k ha hN).toMetricField.christoffel 2 2 0 x = deriv a (x 0) / a (x 0) := by
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hr : x 1 ≠ 0 := ne_of_gt hx.2.2.1
  rw [DiagonalMetric.christoffel_diag_first_eq _ hx (by decide : (2 : Fin 4) ≠ 0),
      flrwLapse_partialDeriv_diag_2]
  simp only [flrwLapseDiag, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide]
  field_simp [ha0, hr]
  ring

private lemma flrwLapse_chr_212 {x : Fin 4 → ℝ} (hx : x ∈ flrwLapseDomain a N k) :
    (flrwLapseDiag a N k ha hN).toMetricField.christoffel 2 1 2 x = 1 / x 1 := by
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hr : x 1 ≠ 0 := ne_of_gt hx.2.2.1
  rw [DiagonalMetric.christoffel_diag_second_eq _ hx (by decide : (2 : Fin 4) ≠ 1),
      flrwLapse_partialDeriv_diag_2]
  simp only [flrwLapseDiag, show (0 : Fin 4) ≠ 1 by decide, ↓reduceIte]
  field_simp [ha0, hr]
  ring

private lemma flrwLapse_chr_221 {x : Fin 4 → ℝ} (hx : x ∈ flrwLapseDomain a N k) :
    (flrwLapseDiag a N k ha hN).toMetricField.christoffel 2 2 1 x = 1 / x 1 := by
  rw [(flrwLapseDiag a N k ha hN).toMetricField.christoffel_symm hx, flrwLapse_chr_212 hx]

private lemma flrwLapse_chr_222 {x : Fin 4 → ℝ} (hx : x ∈ flrwLapseDomain a N k) :
    (flrwLapseDiag a N k ha hN).toMetricField.christoffel 2 2 2 x = 0 := by
  rw [DiagonalMetric.christoffel_diag_eq _ hx 2, flrwLapse_partialDeriv_diag_2]
  simp

private lemma flrwLapse_chr_223 {x : Fin 4 → ℝ} (hx : x ∈ flrwLapseDomain a N k) :
    (flrwLapseDiag a N k ha hN).toMetricField.christoffel 2 2 3 x = 0 := by
  rw [DiagonalMetric.christoffel_diag_first_eq _ hx (by decide : (2 : Fin 4) ≠ 3),
      flrwLapse_partialDeriv_diag_2]
  simp

private lemma flrwLapse_chr_233 {x : Fin 4 → ℝ} (hx : x ∈ flrwLapseDomain a N k) :
    (flrwLapseDiag a N k ha hN).toMetricField.christoffel 2 3 3 x =
      -(Real.sin (x 2) * Real.cos (x 2)) := by
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hr : x 1 ≠ 0 := ne_of_gt hx.2.2.1
  rw [DiagonalMetric.christoffel_diag_lower_eq _ hx (by decide : (2 : Fin 4) ≠ 3),
      flrwLapse_partialDeriv_diag_3]
  simp only [flrwLapseDiag, show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide,
    ↓reduceIte]
  field_simp [ha0, hr]
  ring

private lemma flrwLapse_chr_313 {x : Fin 4 → ℝ} (hx : x ∈ flrwLapseDomain a N k) :
    (flrwLapseDiag a N k ha hN).toMetricField.christoffel 3 1 3 x = 1 / x 1 := by
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hr : x 1 ≠ 0 := ne_of_gt hx.2.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2.2.2
  rw [DiagonalMetric.christoffel_diag_second_eq _ hx (by decide : (3 : Fin 4) ≠ 1),
      flrwLapse_partialDeriv_diag_3]
  simp only [flrwLapseDiag, show (0 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 1 by decide,
    ↓reduceIte]
  field_simp [ha0, hr, hsin]
  ring

private lemma flrwLapse_chr_323 {x : Fin 4 → ℝ} (hx : x ∈ flrwLapseDomain a N k) :
    (flrwLapseDiag a N k ha hN).toMetricField.christoffel 3 2 3 x =
      Real.cos (x 2) / Real.sin (x 2) := by
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hr : x 1 ≠ 0 := ne_of_gt hx.2.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2.2.2
  rw [DiagonalMetric.christoffel_diag_second_eq _ hx (by decide : (3 : Fin 4) ≠ 2),
      flrwLapse_partialDeriv_diag_3]
  simp only [flrwLapseDiag, show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide,
    ↓reduceIte]
  field_simp [ha0, hr, hsin]
  ring

private lemma flrwLapse_hasDerivAt_neg_r_sub (k r : ℝ) :
    HasDerivAt (fun s : ℝ => -(s * (1 - k * s ^ 2))) (-1 + 3 * k * r ^ 2) r := by
  have h1 : HasDerivAt (fun s : ℝ => s) 1 r := hasDerivAt_id r
  have h2 : HasDerivAt (fun s : ℝ => 1 - k * s ^ 2) (-(2 * k * r)) r := by
    have hsq := hasDerivAt_pow 2 r
    convert (hasDerivAt_const r (1 : ℝ)).sub (hsq.const_mul k) using 1
    ring
  convert (h1.mul h2).neg using 1
  ring

private lemma flrwLapse_riemann_1212 {x : Fin 4 → ℝ} (hx : x ∈ flrwLapseDomain a N k) :
    (flrwLapseDiag a N k ha hN).toMetricField.riemann 1 2 1 2 x =
      (deriv a (x 0) ^ 2 / N (x 0) ^ 2 + k) * (x 1) ^ 2 := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hr : x 1 ≠ 0 := ne_of_gt hx.2.2.1
  have hkr : 1 - k * (x 1) ^ 2 ≠ 0 := ne_of_gt hx.2.2.2.1
  rw [DiagonalMetric.riemann_diag_pair _ hx (by decide : (1 : Fin 4) ≠ 2)]
  have hd1 : partialDeriv 1 ((flrwLapseDiag a N k ha hN).toMetricField.christoffel 1 2 2) x =
      -1 + 3 * k * (x 1) ^ 2 := by
    rw [partialDeriv_congr_on 1 (flrwLapseDiag a N k ha hN).isOpen_domain hx
      (fun _ hy => flrwLapse_chr_122 hy)]
    have h := flrwLapse_hasDerivAt_neg_r_sub k (x 1)
    rw [partialDeriv_comp_coord (φ := fun s => -(s * (1 - k * s ^ 2))) 1 1 h.differentiableAt,
        h.deriv]
    simp
  have hd2 : partialDeriv 2 ((flrwLapseDiag a N k ha hN).toMetricField.christoffel 1 1 2) x = 0 := by
    rw [partialDeriv_congr_on 2 (flrwLapseDiag a N k ha hN).isOpen_domain hx
      (fun _ hy => flrwLapse_chr_112 hy)]
    exact partialDeriv_const 2 0 x
  rw [hd1, hd2, Fin.sum_univ_four,
      flrwLapse_chr_110 hx, flrwLapse_chr_022 hx,
      flrwLapse_chr_111 hx, flrwLapse_chr_122 hx,
      flrwLapse_chr_112 hx, flrwLapse_chr_113 hx,
      flrwLapse_chr_212 hx]
  field_simp [hN0, ha0, hr, hkr]
  ring

private lemma flrwLapse_riemann_1313 {x : Fin 4 → ℝ} (hx : x ∈ flrwLapseDomain a N k) :
    (flrwLapseDiag a N k ha hN).toMetricField.riemann 1 3 1 3 x =
      (deriv a (x 0) ^ 2 / N (x 0) ^ 2 + k) * (x 1) ^ 2 * Real.sin (x 2) ^ 2 := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hr : x 1 ≠ 0 := ne_of_gt hx.2.2.1
  have hkr : 1 - k * (x 1) ^ 2 ≠ 0 := ne_of_gt hx.2.2.2.1
  rw [DiagonalMetric.riemann_diag_pair _ hx (by decide : (1 : Fin 4) ≠ 3)]
  have hd1 : partialDeriv 1 ((flrwLapseDiag a N k ha hN).toMetricField.christoffel 1 3 3) x =
      (-1 + 3 * k * (x 1) ^ 2) * Real.sin (x 2) ^ 2 := by
    rw [partialDeriv_congr_on 1 (flrwLapseDiag a N k ha hN).isOpen_domain hx
      (fun _ hy => flrwLapse_chr_133 hy)]
    have heq : (fun y : Fin 4 → ℝ => -(y 1 * (1 - k * (y 1) ^ 2) * Real.sin (y 2) ^ 2)) =
        fun y => (-(y 1 * (1 - k * (y 1) ^ 2))) * Real.sin (y 2) ^ 2 := by
      ext y; ring
    rw [heq]
    have h := flrwLapse_hasDerivAt_neg_r_sub k (x 1)
    have hdiff1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => -(y 1 * (1 - k * (y 1) ^ 2))) x :=
      ((differentiableAt_apply 1 x).fun_mul
        ((differentiableAt_const (1 : ℝ)).fun_sub
          ((differentiableAt_const k).fun_mul (diffAt_r_sq x)))).fun_neg
    rw [partialDeriv_mul 1 hdiff1 (diffAt_sin_sq x),
        partialDeriv_comp_coord (φ := fun s => -(s * (1 - k * s ^ 2))) 1 1 h.differentiableAt,
        h.deriv, partialDeriv_sin_sq 1 x]
    simp only [↓reduceIte, show (2 : Fin 4) ≠ 1 by decide]
    ring
  have hd2 : partialDeriv 3 ((flrwLapseDiag a N k ha hN).toMetricField.christoffel 1 1 3) x = 0 := by
    rw [partialDeriv_congr_on 3 (flrwLapseDiag a N k ha hN).isOpen_domain hx
      (fun _ hy => flrwLapse_chr_113 hy)]
    exact partialDeriv_const 3 0 x
  rw [hd1, hd2, Fin.sum_univ_four,
      flrwLapse_chr_110 hx, flrwLapse_chr_033 hx,
      flrwLapse_chr_111 hx, flrwLapse_chr_133 hx,
      flrwLapse_chr_112 hx, flrwLapse_chr_113 hx,
      flrwLapse_chr_313 hx]
  field_simp [hN0, ha0, hr, hkr]
  ring

private lemma flrwLapse_riemann_2323 {x : Fin 4 → ℝ} (hx : x ∈ flrwLapseDomain a N k) :
    (flrwLapseDiag a N k ha hN).toMetricField.riemann 2 3 2 3 x =
      (deriv a (x 0) ^ 2 / N (x 0) ^ 2 + k) * (x 1) ^ 2 * Real.sin (x 2) ^ 2 := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hr : x 1 ≠ 0 := ne_of_gt hx.2.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2.2.2
  rw [DiagonalMetric.riemann_diag_pair _ hx (by decide : (2 : Fin 4) ≠ 3)]
  have hd1 : partialDeriv 2 ((flrwLapseDiag a N k ha hN).toMetricField.christoffel 2 3 3) x =
      Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2 := by
    rw [partialDeriv_congr_on 2 (flrwLapseDiag a N k ha hN).isOpen_domain hx
      (fun _ hy => flrwLapse_chr_233 hy)]
    have h : HasDerivAt (fun θ => -(Real.sin θ * Real.cos θ))
        (Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2) (x 2) := by
      convert ((Real.hasDerivAt_sin (x 2)).mul (Real.hasDerivAt_cos (x 2))).neg using 1
      ring
    rw [partialDeriv_comp_coord (φ := fun θ => -(Real.sin θ * Real.cos θ)) 2 2 h.differentiableAt,
        h.deriv]
    simp
  have hd2 : partialDeriv 3 ((flrwLapseDiag a N k ha hN).toMetricField.christoffel 2 2 3) x = 0 := by
    rw [partialDeriv_congr_on 3 (flrwLapseDiag a N k ha hN).isOpen_domain hx
      (fun _ hy => flrwLapse_chr_223 hy)]
    exact partialDeriv_const 3 0 x
  rw [hd1, hd2, Fin.sum_univ_four,
      flrwLapse_chr_220 hx, flrwLapse_chr_033 hx,
      flrwLapse_chr_221 hx, flrwLapse_chr_133 hx,
      flrwLapse_chr_222 hx, flrwLapse_chr_223 hx,
      flrwLapse_chr_233 hx, flrwLapse_chr_323 hx]
  field_simp [hN0, ha0, hr, hsin]
  ring

/-- Exact scalar curvature of 4D FLRW spacetime with lapse `N(t)`. -/
theorem flrwLapse_scalarCurvature {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) :
    (flrwLapseMetric a N k ha hN).toMetricField.scalarCurvature x =
      6 * (deriv (deriv a) (x 0) / (a (x 0) * N (x 0) ^ 2) -
           deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3) +
           deriv a (x 0) ^ 2 / (a (x 0) ^ 2 * N (x 0) ^ 2) +
           k / a (x 0) ^ 2) := by
  rw [flrwLapseMetric_toMetricField,
      diag4_scalarCurvature (flrwLapseDiag a N k ha hN) hx (flrwLapse_isSmooth ha hN),
      flrwLapse_riemann_0101_scaled hx, flrwLapse_riemann_0202_scaled hx,
      flrwLapse_riemann_0303_scaled hx, flrwLapse_riemann_1212 hx,
      flrwLapse_riemann_1313 hx, flrwLapse_riemann_2323 hx]
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hr : x 1 ≠ 0 := ne_of_gt hx.2.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2.2.2
  simp only [flrwLapseDiag]
  field_simp [hN0, ha0, hr, hsin]
  ring

/-- Minisuperspace Einstein–Hilbert density identity for 4D FLRW spacetime with lapse `N(t)`. -/
theorem flrwLapse_density_identity {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) :
    N (x 0) * a (x 0) ^ 3 * (flrwLapseMetric a N k ha hN).toMetricField.scalarCurvature x =
      6 * deriv (fun t => a t ^ 2 * deriv a t / N t) (x 0) -
        6 * a (x 0) * deriv a (x 0) ^ 2 / N (x 0) +
        6 * k * N (x 0) * a (x 0) := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hd : HasDerivAt (fun t => a t ^ 2 * deriv a t / N t)
      (((2 * a (x 0) * deriv a (x 0) ^ 2 + a (x 0) ^ 2 * deriv (deriv a) (x 0)) * N (x 0) -
        a (x 0) ^ 2 * deriv a (x 0) * deriv N (x 0)) / N (x 0) ^ 2) (x 0) := by
    have ha_sq : HasDerivAt (fun t => a t ^ 2) (2 * a (x 0) * deriv a (x 0)) (x 0) := by
      have h := ((diffAt_of_contDiff2 ha (x 0)).hasDerivAt).pow 2
      convert h using 1
      ring
    have hnum : HasDerivAt (fun t => a t ^ 2 * deriv a t)
        (2 * a (x 0) * deriv a (x 0) ^ 2 + a (x 0) ^ 2 * deriv (deriv a) (x 0)) (x 0) := by
      convert ha_sq.mul ((diffAt_deriv_of_contDiff2 ha (x 0)).hasDerivAt) using 1
      ring
    exact hnum.div (diffAt_of_contDiff2 hN (x 0)).hasDerivAt hN0
  rw [flrwLapse_scalarCurvature hx, hd.deriv]
  field_simp [hN0, ha0]
  ring

/-- The `00` Einstein tensor component (Hamiltonian constraint) of 4D FLRW spacetime with
lapse `N(t)`. -/
theorem flrwLapse_einstein_00 {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) :
    (flrwLapseMetric a N k ha hN).toMetricField.einstein 0 0 x =
      3 * (deriv a (x 0) ^ 2 / a (x 0) ^ 2 + k * N (x 0) ^ 2 / a (x 0) ^ 2) := by
  rw [flrwLapseMetric_toMetricField,
      diag4_einstein_00 (flrwLapseDiag a N k ha hN) hx (flrwLapse_isSmooth ha hN),
      flrwLapse_riemann_1212 hx, flrwLapse_riemann_1313 hx, flrwLapse_riemann_2323 hx]
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hr : x 1 ≠ 0 := ne_of_gt hx.2.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2.2.2
  simp only [flrwLapseDiag]
  field_simp [hN0, ha0, hr, hsin]
  ring

/-- Every time slice `t` with `0 < N t` and `a t ≠ 0` contains a point in the FLRW lapse chart. -/
theorem flrwLapse_exists_point {t : ℝ} (hNt : 0 < N t) (hat : a t ≠ 0) :
    ∃ x ∈ (flrwLapseMetric a N k ha hN).domain, x 0 = t := by
  let r : ℝ := 1 / (|k| + 1)
  have hden : (0 : ℝ) < |k| + 1 := by positivity
  have hr : 0 < r := by positivity
  have hkr : 0 < 1 - k * r ^ 2 := by
    have hk_le : k * r ^ 2 ≤ |k| * r ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self k) (sq_nonneg r)
    have hlt : |k| * r ^ 2 < 1 := by
      dsimp only [r]
      have h1 : |k| * (1 / (|k| + 1)) ^ 2 = |k| / (|k| + 1) ^ 2 := by
        rw [one_div, inv_pow, ← div_eq_mul_inv]
      rw [h1, div_lt_one (pow_pos hden 2)]
      nlinarith [abs_nonneg k]
    linarith
  refine ⟨fun i => match i with | 0 => t | 1 => r | 2 => Real.pi / 2 | 3 => 0, ?_, rfl⟩
  refine ⟨hNt, hat, hr, hkr, ?_⟩
  simp [Real.sin_pi_div_two]

end FLRWLapseCurvature

end FLRWLapse

end PseudoRiemannian
