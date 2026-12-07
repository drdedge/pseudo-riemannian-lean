import PseudoRiemannian.Diagonal.Curvature
import PseudoRiemannian.Hypersurface.Lapse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cosmological spacetimes with a general lapse function `N(t)`

This file specializes `LapseMetric 3 (-1)` to three fundamental 4-dimensional cosmological
spacetimes with a general positive lapse function `N : ℝ → ℝ`:

1. **FLRW with lapse `N(t)`** (`flrwLapseDiag`, `flrwLapseMetric`):
   `ds² = -N(t)² dt² + a(t)² (dr² / (1 - k r²) + r² dθ² + r² sin² θ dφ²)`
2. **Kantowski–Sachs with lapse `N(t)`** (`ksLapseDiag`, `ksLapseMetric`):
   `ds² = -N(t)² dt² + a(t)² dr² + b(t)² (dθ² + sin² θ dφ²)`
3. **Bianchi I with lapse `N(t)`** (`bianchiILapseDiag`, `bianchiILapseMetric`):
   `ds² = -N(t)² dt² + a₁(t)² dx² + a₂(t)² dy² + a₃(t)² dz²`

For each family we prove:
* equality of `.toMetricField` between the `LapseMetric 3 (-1)` and `DiagonalMetric 4` packagings,
* the exact scalar curvature formula `R`,
* the minisuperspace Einstein–Hilbert density identity expressing `N √|det h_0| R` as a total
  time derivative plus kinetic and potential terms,
* the Hamiltonian constraint component `G_{00}`,
* existence of a chart point at any admissible time slice `t`.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-! ### Shared helpers for 4D diagonal metrics with a time-dependent lapse `N(t)` -/

section Helpers

private lemma metricField_eq {n : ℕ} {g₁ g₂ : MetricField n}
    (hdom : g₁.domain = g₂.domain) (hval : g₁.val = g₂.val) : g₁ = g₂ := by
  cases g₁; cases g₂; cases hdom; cases hval; rfl

private def diagToLapseMetric (d : DiagonalMetric 4) (N : ℝ → ℝ)
    (hN_pos : ∀ x ∈ d.domain, 0 < N (x 0)) : LapseMetric 3 (-1) where
  hs := by norm_num
  domain := d.domain
  isOpen_domain := d.isOpen_domain
  N := fun x => N (x 0)
  N_pos := hN_pos
  h := fun x => Matrix.diagonal (fun i : Fin 3 => d.diag i.succ x)
  h_symm := fun _ _ => Matrix.isSymm_diagonal _
  h_det_ne_zero := fun x hx => by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => d.diag_ne_zero x hx i.succ

private lemma diagToLapseMetric_toMetricField (d : DiagonalMetric 4) (N : ℝ → ℝ)
    (hN_pos : ∀ x ∈ d.domain, 0 < N (x 0))
    (hd0 : ∀ x, d.diag 0 x = -(N (x 0)) ^ 2) :
    (diagToLapseMetric d N hN_pos).toMetricField = d.toMetricField := by
  refine metricField_eq rfl ?_
  funext x i j
  change GaussianNormalMetric.blockMatrix ((-1 : ℝ) * (N (x 0)) ^ 2)
      (Matrix.diagonal (fun k : Fin 3 => d.diag k.succ x)) i j =
    Matrix.diagonal (fun k : Fin 4 => d.diag k x) i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp [GaussianNormalMetric.blockMatrix, hd0]
    · simp [GaussianNormalMetric.blockMatrix, Matrix.diagonal_apply, (Fin.succ_ne_zero j').symm]
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp [GaussianNormalMetric.blockMatrix, Matrix.diagonal_apply, Fin.succ_ne_zero i']
    · simp [GaussianNormalMetric.blockMatrix, Matrix.diagonal_apply]

private lemma diffAt_of_contDiff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    DifferentiableAt ℝ f t :=
  (hf.differentiable (by norm_num)).differentiableAt

private lemma diffAt_deriv_of_contDiff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    DifferentiableAt ℝ (deriv f) t := by
  have h1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  exact (h1.differentiable one_ne_zero).differentiableAt

private lemma partialDeriv_fn_sq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y : Fin 4 → ℝ => f (y 0) ^ 2) x =
      if (0 : Fin 4) = μ then 2 * f (x 0) * deriv f (x 0) else 0 := by
  have hφ : HasDerivAt (fun t : ℝ => f t ^ 2) (2 * f (x 0) * deriv f (x 0)) (x 0) := by
    have h := ((diffAt_of_contDiff2 hf (x 0)).hasDerivAt).pow 2
    convert h using 1
    ring
  rw [partialDeriv_comp_coord (φ := fun t => f t ^ 2) μ 0 hφ.differentiableAt, hφ.deriv]

private lemma partialDeriv_neg_fn_sq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (μ : Fin 4)
    (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y : Fin 4 → ℝ => -(f (y 0) ^ 2)) x =
      if (0 : Fin 4) = μ then -(2 * f (x 0) * deriv f (x 0)) else 0 := by
  have hφ : HasDerivAt (fun t : ℝ => -(f t ^ 2)) (-(2 * f (x 0) * deriv f (x 0))) (x 0) := by
    have h := (((diffAt_of_contDiff2 hf (x 0)).hasDerivAt).pow 2).neg
    convert h using 1
    ring
  rw [partialDeriv_comp_coord (φ := fun t => -(f t ^ 2)) μ 0 hφ.differentiableAt, hφ.deriv]

private lemma partialDeriv_r_sq (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y : Fin 4 → ℝ => (y 1) ^ 2) x =
      if (1 : Fin 4) = μ then 2 * x 1 else 0 := by
  have hφ : HasDerivAt (fun r : ℝ => r ^ 2) (2 * x 1) (x 1) := by
    have h := hasDerivAt_pow 2 (x 1)
    convert h using 1
    ring
  rw [partialDeriv_comp_coord (φ := fun r => r ^ 2) μ 1 hφ.differentiableAt, hφ.deriv]

private lemma partialDeriv_sin_sq (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x =
      if (2 : Fin 4) = μ then 2 * Real.sin (x 2) * Real.cos (x 2) else 0 := by
  have hφ : HasDerivAt (fun θ : ℝ => Real.sin θ ^ 2)
      (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
    have h := (Real.hasDerivAt_sin (x 2)).pow 2
    convert h using 1
    ring
  rw [partialDeriv_comp_coord (φ := fun θ => Real.sin θ ^ 2) μ 2 hφ.differentiableAt, hφ.deriv]

private lemma diffAt_fn_sq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ => f (y 0) ^ 2) x :=
  ((diffAt_of_contDiff2 hf (x 0)).comp x (differentiableAt_apply 0 x)).pow 2

private lemma diffAt_r_sq (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (y 1) ^ 2) x :=
  (differentiableAt_apply 1 x).pow 2

private lemma diffAt_sin_sq (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x :=
  ((Real.differentiableAt_sin).comp x (differentiableAt_apply 2 x)).pow 2

private lemma diag4_riemann_swap_pair (d : DiagonalMetric 4) {x : Fin 4 → ℝ}
    (hx : x ∈ d.domain) (hd : d.toMetricField.IsSmooth 2) (i j : Fin 4) :
    d.toMetricField.riemann j i j i x =
      d.diag i x * (d.diag j x)⁻¹ * d.toMetricField.riemann i j i j x := by
  rw [d.toMetricField.riemann_antisymm_last j i j i x,
      d.riemann_diag_swap_first hx hd i j i j]
  ring

private lemma diag4_scalarCurvature (d : DiagonalMetric 4) {x : Fin 4 → ℝ}
    (hx : x ∈ d.domain) (hd : d.toMetricField.IsSmooth 2) :
    d.toMetricField.scalarCurvature x =
      2 * ((d.diag 1 x)⁻¹ * d.toMetricField.riemann 0 1 0 1 x +
           (d.diag 2 x)⁻¹ * d.toMetricField.riemann 0 2 0 2 x +
           (d.diag 3 x)⁻¹ * d.toMetricField.riemann 0 3 0 3 x +
           (d.diag 2 x)⁻¹ * d.toMetricField.riemann 1 2 1 2 x +
           (d.diag 3 x)⁻¹ * d.toMetricField.riemann 1 3 1 3 x +
           (d.diag 3 x)⁻¹ * d.toMetricField.riemann 2 3 2 3 x) := by
  have hd0 : d.diag 0 x ≠ 0 := d.diag_ne_zero x hx 0
  have hd1 : d.diag 1 x ≠ 0 := d.diag_ne_zero x hx 1
  have hd2 : d.diag 2 x ≠ 0 := d.diag_ne_zero x hx 2
  have hd3 : d.diag 3 x ≠ 0 := d.diag_ne_zero x hx 3
  rw [d.scalarCurvature_diag hx, Fin.sum_univ_four]
  simp only [DiagonalMetric.ricci_diag, Fin.sum_univ_four, DiagonalMetric.riemann_diag_self_zero]
  rw [diag4_riemann_swap_pair d hx hd 0 1,
      diag4_riemann_swap_pair d hx hd 0 2,
      diag4_riemann_swap_pair d hx hd 0 3,
      diag4_riemann_swap_pair d hx hd 1 2,
      diag4_riemann_swap_pair d hx hd 1 3,
      diag4_riemann_swap_pair d hx hd 2 3]
  field_simp [hd0, hd1, hd2, hd3]
  ring

private lemma diag4_einstein_00 (d : DiagonalMetric 4) {x : Fin 4 → ℝ}
    (hx : x ∈ d.domain) (hd : d.toMetricField.IsSmooth 2) :
    d.toMetricField.einstein 0 0 x =
      -d.diag 0 x * ((d.diag 2 x)⁻¹ * d.toMetricField.riemann 1 2 1 2 x +
                     (d.diag 3 x)⁻¹ * d.toMetricField.riemann 1 3 1 3 x +
                     (d.diag 3 x)⁻¹ * d.toMetricField.riemann 2 3 2 3 x) := by
  rw [d.einstein_diag_self 0 x, diag4_scalarCurvature d hx hd,
      DiagonalMetric.ricci_diag, Fin.sum_univ_four,
      DiagonalMetric.riemann_diag_self_zero,
      diag4_riemann_swap_pair d hx hd 0 1,
      diag4_riemann_swap_pair d hx hd 0 2,
      diag4_riemann_swap_pair d hx hd 0 3]
  ring

private lemma diag4_lapse_christoffel_000 (d : DiagonalMetric 4) {N : ℝ → ℝ}
    (hN : ContDiff ℝ 2 N) (hd0 : ∀ y, d.diag 0 y = -(N (y 0) ^ 2))
    {x : Fin 4 → ℝ} (hx : x ∈ d.domain) (hN0 : N (x 0) ≠ 0) :
    d.toMetricField.christoffel 0 0 0 x = deriv N (x 0) / N (x 0) := by
  rw [d.christoffel_diag_eq hx 0]
  have heq : d.diag 0 = fun y : Fin 4 → ℝ => -(N (y 0) ^ 2) := funext hd0
  rw [heq, partialDeriv_neg_fn_sq hN 0 x]
  simp only [↓reduceIte]
  field_simp [hN0]

private lemma diag4_lapse_christoffel_00j (d : DiagonalMetric 4) {N : ℝ → ℝ}
    (hN : ContDiff ℝ 2 N) (hd0 : ∀ y, d.diag 0 y = -(N (y 0) ^ 2))
    {x : Fin 4 → ℝ} (hx : x ∈ d.domain) {j : Fin 4} (hj : j ≠ 0) :
    d.toMetricField.christoffel 0 0 j x = 0 := by
  rw [d.christoffel_diag_first_eq hx (Ne.symm hj)]
  have heq : d.diag 0 = fun y : Fin 4 → ℝ => -(N (y 0) ^ 2) := funext hd0
  rw [heq, partialDeriv_neg_fn_sq hN j x]
  simp only [Ne.symm hj, ↓reduceIte]
  ring

private lemma diag4_lapse_christoffel_0jj (d : DiagonalMetric 4) {N f : ℝ → ℝ}
    {c : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hd0 : ∀ y, d.diag 0 y = -(N (y 0) ^ 2))
    {j : Fin 4} (hj : j ≠ 0)
    (hdj : ∀ y ∈ d.domain, d.diag j y = f (y 0) ^ 2 * c y)
    (hc_diff : ∀ y ∈ d.domain, DifferentiableAt ℝ c y)
    (hc_p0 : ∀ y ∈ d.domain, partialDeriv 0 c y = 0)
    {x : Fin 4 → ℝ} (hx : x ∈ d.domain) (hN0 : N (x 0) ≠ 0) :
    d.toMetricField.christoffel 0 j j x =
      f (x 0) * deriv f (x 0) / N (x 0) ^ 2 * c x := by
  rw [d.christoffel_diag_lower_eq hx (Ne.symm hj), hd0 x,
      partialDeriv_congr_on 0 d.isOpen_domain hx hdj,
      partialDeriv_mul 0 (diffAt_fn_sq hf x) (hc_diff x hx),
      partialDeriv_fn_sq hf 0 x, hc_p0 x hx]
  simp only [↓reduceIte]
  field_simp [hN0]
  ring

private lemma diag4_lapse_christoffel_j0j (d : DiagonalMetric 4) {f : ℝ → ℝ}
    {c : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    {j : Fin 4} (hj : j ≠ 0)
    (hdj : ∀ y ∈ d.domain, d.diag j y = f (y 0) ^ 2 * c y)
    (hc_diff : ∀ y ∈ d.domain, DifferentiableAt ℝ c y)
    (hc_p0 : ∀ y ∈ d.domain, partialDeriv 0 c y = 0)
    {x : Fin 4 → ℝ} (hx : x ∈ d.domain) (hf0 : f (x 0) ≠ 0) (hc0 : c x ≠ 0) :
    d.toMetricField.christoffel j 0 j x = deriv f (x 0) / f (x 0) := by
  rw [d.christoffel_diag_second_eq hx hj, hdj x hx,
      partialDeriv_congr_on 0 d.isOpen_domain hx hdj,
      partialDeriv_mul 0 (diffAt_fn_sq hf x) (hc_diff x hx),
      partialDeriv_fn_sq hf 0 x, hc_p0 x hx]
  simp only [↓reduceIte]
  field_simp [hf0, hc0]
  ring

private lemma diag4_lapse_riemann_0j0j (d : DiagonalMetric 4) {N f : ℝ → ℝ}
    {c : (Fin 4 → ℝ) → ℝ} (hN : ContDiff ℝ 2 N) (hf : ContDiff ℝ 2 f)
    (hN_ne : ∀ y ∈ d.domain, N (y 0) ≠ 0)
    (hd0 : ∀ y, d.diag 0 y = -(N (y 0) ^ 2))
    {j : Fin 4} (hj : j ≠ 0)
    (hdj : ∀ y ∈ d.domain, d.diag j y = f (y 0) ^ 2 * c y)
    (hc_diff : ∀ y ∈ d.domain, DifferentiableAt ℝ c y)
    (hc_p0 : ∀ y ∈ d.domain, partialDeriv 0 c y = 0)
    {x : Fin 4 → ℝ} (hx : x ∈ d.domain) (hf0 : f (x 0) ≠ 0) (hc0 : c x ≠ 0) :
    (d.diag j x)⁻¹ * d.toMetricField.riemann 0 j 0 j x =
      deriv (deriv f) (x 0) / (f (x 0) * N (x 0) ^ 2) -
        deriv f (x 0) * deriv N (x 0) / (f (x 0) * N (x 0) ^ 3) := by
  have hN0 : N (x 0) ≠ 0 := hN_ne x hx
  have hφ : HasDerivAt (fun t : ℝ => f t * deriv f t / N t ^ 2)
      (((deriv f (x 0) ^ 2 + f (x 0) * deriv (deriv f) (x 0)) * N (x 0) ^ 2 -
        f (x 0) * deriv f (x 0) * (2 * N (x 0) * deriv N (x 0))) / (N (x 0) ^ 2) ^ 2) (x 0) := by
    have hnum : HasDerivAt (fun t : ℝ => f t * deriv f t)
        (deriv f (x 0) ^ 2 + f (x 0) * deriv (deriv f) (x 0)) (x 0) := by
      have h := ((diffAt_of_contDiff2 hf (x 0)).hasDerivAt).mul
        ((diffAt_deriv_of_contDiff2 hf (x 0)).hasDerivAt)
      convert h using 1
      ring
    have hden : HasDerivAt (fun t : ℝ => N t ^ 2) (2 * N (x 0) * deriv N (x 0)) (x 0) := by
      have h := ((diffAt_of_contDiff2 hN (x 0)).hasDerivAt).pow 2
      convert h using 1
      ring
    exact hnum.div hden (pow_ne_zero 2 hN0)
  have hd1 : partialDeriv 0 (d.toMetricField.christoffel 0 j j) x =
      (((deriv f (x 0) ^ 2 + f (x 0) * deriv (deriv f) (x 0)) * N (x 0) ^ 2 -
        f (x 0) * deriv f (x 0) * (2 * N (x 0) * deriv N (x 0))) / (N (x 0) ^ 2) ^ 2) * c x := by
    rw [partialDeriv_congr_on 0 d.isOpen_domain hx
      (fun y hy => diag4_lapse_christoffel_0jj d hf hd0 hj hdj hc_diff hc_p0 hy (hN_ne y hy))]
    have hdiff1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => f (y 0) * deriv f (y 0) / N (y 0) ^ 2) x := by
      change DifferentiableAt ℝ ((fun t : ℝ => f t * deriv f t / N t ^ 2) ∘ fun y : Fin 4 → ℝ => y 0) x
      exact hφ.differentiableAt.comp x (differentiableAt_apply 0 x)
    rw [partialDeriv_mul 0 hdiff1 (hc_diff x hx),
        partialDeriv_comp_coord (φ := fun t => f t * deriv f t / N t ^ 2) 0 0 hφ.differentiableAt,
        hφ.deriv, hc_p0 x hx]
    simp only [↓reduceIte, mul_zero, add_zero]
  have hd2 : partialDeriv j (d.toMetricField.christoffel 0 0 j) x = 0 := by
    rw [partialDeriv_congr_on j d.isOpen_domain hx
      (fun y hy => diag4_lapse_christoffel_00j d hN hd0 hy hj)]
    exact partialDeriv_const j 0 x
  have hsum : ∑ lam : Fin 4,
      d.toMetricField.christoffel 0 0 lam x * d.toMetricField.christoffel lam j j x =
      (deriv N (x 0) / N (x 0)) * (f (x 0) * deriv f (x 0) / N (x 0) ^ 2 * c x) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 4))]
    have hrest : ∑ lam ∈ (Finset.univ : Finset (Fin 4)).erase 0,
        d.toMetricField.christoffel 0 0 lam x * d.toMetricField.christoffel lam j j x = 0 := by
      refine Finset.sum_eq_zero fun lam hlam => ?_
      have hlam0 : lam ≠ 0 := (Finset.mem_erase.mp hlam).1
      rw [diag4_lapse_christoffel_00j d hN hd0 hx hlam0, zero_mul]
    rw [hrest, add_zero, diag4_lapse_christoffel_000 d hN hd0 hx hN0,
        diag4_lapse_christoffel_0jj d hf hd0 hj hdj hc_diff hc_p0 hx hN0]
  rw [d.riemann_diag_pair hx (Ne.symm hj), hd1, hd2, hsum,
      diag4_lapse_christoffel_00j d hN hd0 hx hj,
      diag4_lapse_christoffel_0jj d hf hd0 hj hdj hc_diff hc_p0 hx hN0,
      diag4_lapse_christoffel_j0j d hf hj hdj hc_diff hc_p0 hx hf0 hc0,
      hdj x hx]
  field_simp [hN0, hf0, hc0]
  ring

end Helpers

/-! ## 1. FLRW spacetime with lapse `N(t)` -/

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

/-! ## 2. Kantowski–Sachs spacetime with lapse `N(t)` -/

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

/-! ## 3. Bianchi I spacetime with lapse `N(t)` -/

section BianchiILapse

/-- The open coordinate domain for 4D Bianchi I spacetime with lapse `N(t)`:
`0 < N(t)`, `a₁(t) ≠ 0`, `a₂(t) ≠ 0`, and `a₃(t) ≠ 0`. -/
def bianchiILapseDomain (a₁ a₂ a₃ N : ℝ → ℝ) : Set (Fin 4 → ℝ) :=
  {x | 0 < N (x 0) ∧ a₁ (x 0) ≠ 0 ∧ a₂ (x 0) ≠ 0 ∧ a₃ (x 0) ≠ 0}

/-- `bianchiILapseDomain a₁ a₂ a₃ N` is open whenever `a₁`, `a₂`, `a₃`, and `N` are continuous. -/
theorem isOpen_bianchiILapseDomain {a₁ a₂ a₃ N : ℝ → ℝ}
    (h1 : Continuous a₁) (h2 : Continuous a₂) (h3 : Continuous a₃) (hN : Continuous N) :
    IsOpen (bianchiILapseDomain a₁ a₂ a₃ N) := by
  have h0 : IsOpen {x : Fin 4 → ℝ | 0 < N (x 0)} :=
    isOpen_lt continuous_const (hN.comp (continuous_apply 0))
  have ha1 : IsOpen {x : Fin 4 → ℝ | a₁ (x 0) ≠ 0} :=
    isOpen_ne_fun (h1.comp (continuous_apply 0)) continuous_const
  have ha2 : IsOpen {x : Fin 4 → ℝ | a₂ (x 0) ≠ 0} :=
    isOpen_ne_fun (h2.comp (continuous_apply 0)) continuous_const
  have ha3 : IsOpen {x : Fin 4 → ℝ | a₃ (x 0) ≠ 0} :=
    isOpen_ne_fun (h3.comp (continuous_apply 0)) continuous_const
  exact h0.inter (ha1.inter (ha2.inter ha3))

/-- The 4D Bianchi I metric with lapse `N(t)`, packaged as a `DiagonalMetric 4`:
`diag(-N(t)², a₁(t)², a₂(t)², a₃(t)²)`. -/
noncomputable def bianchiILapseDiag (a₁ a₂ a₃ N : ℝ → ℝ)
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    (hN : ContDiff ℝ 2 N) : DiagonalMetric 4 where
  domain := bianchiILapseDomain a₁ a₂ a₃ N
  isOpen_domain := isOpen_bianchiILapseDomain ha₁.continuous ha₂.continuous ha₃.continuous
    hN.continuous
  diag i x :=
    match i with
    | ⟨0, _⟩ => -(N (x 0) ^ 2)
    | ⟨1, _⟩ => a₁ (x 0) ^ 2
    | ⟨2, _⟩ => a₂ (x 0) ^ 2
    | ⟨3, _⟩ => a₃ (x 0) ^ 2
  diag_ne_zero x hx i := by
    rcases hx with ⟨hNpos, h1, h2, h3⟩
    fin_cases i
    · exact neg_ne_zero.mpr (pow_ne_zero 2 (ne_of_gt hNpos))
    · exact pow_ne_zero 2 h1
    · exact pow_ne_zero 2 h2
    · exact pow_ne_zero 2 h3

/-- The 4D Bianchi I metric with lapse `N(t)`, packaged as a `LapseMetric 3 (-1)`. -/
noncomputable def bianchiILapseMetric (a₁ a₂ a₃ N : ℝ → ℝ)
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    (hN : ContDiff ℝ 2 N) : LapseMetric 3 (-1) :=
  diagToLapseMetric (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN) N (fun _ hx => hx.1)

/-- `bianchiILapseMetric` and `bianchiILapseDiag` define the same ambient `MetricField 4`. -/
theorem bianchiILapseMetric_toMetricField (a₁ a₂ a₃ N : ℝ → ℝ)
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    (hN : ContDiff ℝ 2 N) :
    (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField =
      (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField :=
  diagToLapseMetric_toMetricField (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN) N
    (fun _ hx => hx.1) (fun _ => rfl)

/-- The 4D Bianchi I metric with lapse `N(t)` is `C^2` on its domain. -/
theorem bianchiILapse_isSmooth {a₁ a₂ a₃ N : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    (hN : ContDiff ℝ 2 N) :
    (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.IsSmooth 2 := by
  rw [DiagonalMetric.toMetricField_isSmooth]
  have hproj0 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => x 0) (bianchiILapseDomain a₁ a₂ a₃ N) :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).contDiffOn
  intro i
  fin_cases i
  · exact ((hN.contDiffOn.comp hproj0 (fun _ _ => Set.mem_univ _)).pow 2).neg
  · exact (ha₁.contDiffOn.comp hproj0 (fun _ _ => Set.mem_univ _)).pow 2
  · exact (ha₂.contDiffOn.comp hproj0 (fun _ _ => Set.mem_univ _)).pow 2
  · exact (ha₃.contDiffOn.comp hproj0 (fun _ _ => Set.mem_univ _)).pow 2

section BianchiILapseCurvature

variable {a₁ a₂ a₃ N : ℝ → ℝ}
  {ha₁ : ContDiff ℝ 2 a₁} {ha₂ : ContDiff ℝ 2 a₂} {ha₃ : ContDiff ℝ 2 a₃}
  {hN : ContDiff ℝ 2 N}

private def bianchiILapseScale (a₁ a₂ a₃ : ℝ → ℝ) : Fin 4 → ℝ → ℝ
  | ⟨0, _⟩ => fun _ => 1
  | ⟨1, _⟩ => a₁
  | ⟨2, _⟩ => a₂
  | ⟨3, _⟩ => a₃

private lemma bianchiILapse_scale_contDiff
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    (i : Fin 4) (hi : i ≠ 0) :
    ContDiff ℝ 2 (bianchiILapseScale a₁ a₂ a₃ i) := by
  fin_cases i
  · exact absurd rfl hi
  · exact ha₁
  · exact ha₂
  · exact ha₃

private lemma bianchiILapse_scale_ne_zero {x : Fin 4 → ℝ} (hx : x ∈ bianchiILapseDomain a₁ a₂ a₃ N)
    {i : Fin 4} (hi : i ≠ 0) : bianchiILapseScale a₁ a₂ a₃ i (x 0) ≠ 0 := by
  fin_cases i
  · exact absurd rfl hi
  · exact hx.2.1
  · exact hx.2.2.1
  · exact hx.2.2.2

private lemma bianchiILapse_diag_spatial {i : Fin 4} (hi : i ≠ 0) (x : Fin 4 → ℝ) :
    (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).diag i x =
      bianchiILapseScale a₁ a₂ a₃ i (x 0) ^ 2 := by
  fin_cases i
  · exact absurd rfl hi
  · rfl
  · rfl
  · rfl

private lemma bianchiILapse_riemann_0j0j_scaled {x : Fin 4 → ℝ}
    (hx : x ∈ bianchiILapseDomain a₁ a₂ a₃ N) {j : Fin 4} (hj : j ≠ 0) :
    ((bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).diag j x)⁻¹ *
      (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.riemann 0 j 0 j x =
      deriv (deriv (bianchiILapseScale a₁ a₂ a₃ j)) (x 0) /
          (bianchiILapseScale a₁ a₂ a₃ j (x 0) * N (x 0) ^ 2) -
        deriv (bianchiILapseScale a₁ a₂ a₃ j) (x 0) * deriv N (x 0) /
          (bianchiILapseScale a₁ a₂ a₃ j (x 0) * N (x 0) ^ 3) := by
  refine diag4_lapse_riemann_0j0j (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN) hN
    (bianchiILapse_scale_contDiff (ha₁ := ha₁) (ha₂ := ha₂) (ha₃ := ha₃) j hj)
    (fun y hy => ne_of_gt hy.1) (fun _ => rfl) hj
    (c := fun _ => (1 : ℝ))
    (fun y _ => by rw [bianchiILapse_diag_spatial hj y, mul_one])
    (fun _ _ => differentiableAt_const _)
    (fun y _ => partialDeriv_const 0 1 y)
    hx (bianchiILapse_scale_ne_zero hx hj) one_ne_zero

private lemma bianchiILapse_chr_0jj {x : Fin 4 → ℝ} (hx : x ∈ bianchiILapseDomain a₁ a₂ a₃ N)
    {j : Fin 4} (hj : j ≠ 0) :
    (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.christoffel 0 j j x =
      bianchiILapseScale a₁ a₂ a₃ j (x 0) *
        deriv (bianchiILapseScale a₁ a₂ a₃ j) (x 0) / N (x 0) ^ 2 := by
  have h := diag4_lapse_christoffel_0jj (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN)
    (bianchiILapse_scale_contDiff (ha₁ := ha₁) (ha₂ := ha₂) (ha₃ := ha₃) j hj)
    (fun _ => rfl) hj (c := fun _ => (1 : ℝ))
    (fun y _ => by rw [bianchiILapse_diag_spatial hj y, mul_one])
    (fun _ _ => differentiableAt_const _)
    (fun y _ => partialDeriv_const 0 1 y)
    hx (ne_of_gt hx.1)
  simpa using h

private lemma bianchiILapse_chr_ii0 {x : Fin 4 → ℝ} (hx : x ∈ bianchiILapseDomain a₁ a₂ a₃ N)
    {i : Fin 4} (hi : i ≠ 0) :
    (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.christoffel i i 0 x =
      deriv (bianchiILapseScale a₁ a₂ a₃ i) (x 0) / bianchiILapseScale a₁ a₂ a₃ i (x 0) := by
  rw [(bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.christoffel_symm hx]
  exact diag4_lapse_christoffel_j0j (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN)
    (bianchiILapse_scale_contDiff (ha₁ := ha₁) (ha₂ := ha₂) (ha₃ := ha₃) i hi)
    hi (c := fun _ => (1 : ℝ))
    (fun y _ => by rw [bianchiILapse_diag_spatial hi y, mul_one])
    (fun _ _ => differentiableAt_const _)
    (fun y _ => partialDeriv_const 0 1 y)
    hx (bianchiILapse_scale_ne_zero hx hi) one_ne_zero

private lemma bianchiILapse_chr_iij_spatial {x : Fin 4 → ℝ}
    (hx : x ∈ bianchiILapseDomain a₁ a₂ a₃ N) {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) :
    (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.christoffel i i j x = 0 := by
  have heq : (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).diag i =
      fun y : Fin 4 → ℝ => bianchiILapseScale a₁ a₂ a₃ i (y 0) ^ 2 :=
    funext (bianchiILapse_diag_spatial hi)
  have hfi := bianchiILapse_scale_contDiff (ha₁ := ha₁) (ha₂ := ha₂) (ha₃ := ha₃) i hi
  by_cases hij : i = j
  · subst hij
    rw [DiagonalMetric.christoffel_diag_eq _ hx i, heq, partialDeriv_fn_sq hfi i x]
    simp [Ne.symm hi]
  · rw [DiagonalMetric.christoffel_diag_first_eq _ hx hij, heq, partialDeriv_fn_sq hfi j x]
    simp [Ne.symm hj]

private lemma bianchiILapse_chr_ijj_spatial {x : Fin 4 → ℝ}
    (hx : x ∈ bianchiILapseDomain a₁ a₂ a₃ N) {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) :
    (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.christoffel i j j x = 0 := by
  by_cases hij : i = j
  · subst hij; exact bianchiILapse_chr_iij_spatial hx hi hi
  · have heq : (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).diag j =
        fun y : Fin 4 → ℝ => bianchiILapseScale a₁ a₂ a₃ j (y 0) ^ 2 :=
      funext (bianchiILapse_diag_spatial hj)
    have hfj := bianchiILapse_scale_contDiff (ha₁ := ha₁) (ha₂ := ha₂) (ha₃ := ha₃) j hj
    rw [DiagonalMetric.christoffel_diag_lower_eq _ hx hij, heq, partialDeriv_fn_sq hfj i x]
    simp [Ne.symm hi]

private lemma bianchiILapse_riemann_ijij_scaled {x : Fin 4 → ℝ}
    (hx : x ∈ bianchiILapseDomain a₁ a₂ a₃ N) {i j : Fin 4}
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    ((bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).diag j x)⁻¹ *
      (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.riemann i j i j x =
      deriv (bianchiILapseScale a₁ a₂ a₃ i) (x 0) *
        deriv (bianchiILapseScale a₁ a₂ a₃ j) (x 0) /
        (bianchiILapseScale a₁ a₂ a₃ i (x 0) * bianchiILapseScale a₁ a₂ a₃ j (x 0) *
          N (x 0) ^ 2) := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have hai : bianchiILapseScale a₁ a₂ a₃ i (x 0) ≠ 0 := bianchiILapse_scale_ne_zero hx hi
  have haj : bianchiILapseScale a₁ a₂ a₃ j (x 0) ≠ 0 := bianchiILapse_scale_ne_zero hx hj
  rw [DiagonalMetric.riemann_diag_pair _ hx hij]
  have hd1 : partialDeriv i
      ((bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.christoffel i j j) x = 0 := by
    rw [partialDeriv_congr_on i (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).isOpen_domain hx
      (fun _ hy => bianchiILapse_chr_ijj_spatial hy hi hj)]
    exact partialDeriv_const i 0 x
  have hd2 : partialDeriv j
      ((bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.christoffel i i j) x = 0 := by
    rw [partialDeriv_congr_on j (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).isOpen_domain hx
      (fun _ hy => bianchiILapse_chr_iij_spatial hy hi hj)]
    exact partialDeriv_const j 0 x
  have hsum : ∑ lam : Fin 4,
      (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.christoffel i i lam x *
      (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.christoffel lam j j x =
      (deriv (bianchiILapseScale a₁ a₂ a₃ i) (x 0) / bianchiILapseScale a₁ a₂ a₃ i (x 0)) *
      (bianchiILapseScale a₁ a₂ a₃ j (x 0) *
        deriv (bianchiILapseScale a₁ a₂ a₃ j) (x 0) / N (x 0) ^ 2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 4))]
    have hrest : ∑ lam ∈ (Finset.univ : Finset (Fin 4)).erase 0,
        (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.christoffel i i lam x *
        (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.christoffel lam j j x = 0 := by
      refine Finset.sum_eq_zero fun lam hlam => ?_
      have hlam0 : lam ≠ 0 := (Finset.mem_erase.mp hlam).1
      rw [bianchiILapse_chr_iij_spatial hx hi hlam0, zero_mul]
    rw [hrest, add_zero, bianchiILapse_chr_ii0 hx hi, bianchiILapse_chr_0jj hx hj]
  rw [hd1, hd2, hsum, bianchiILapse_chr_iij_spatial hx hi hj,
      bianchiILapse_chr_ijj_spatial hx hi hj, bianchiILapse_diag_spatial hj x]
  field_simp [hN0, hai, haj]
  ring

/-- Exact scalar curvature of 4D Bianchi I spacetime with lapse `N(t)`. -/
theorem bianchiILapse_scalarCurvature {x : Fin 4 → ℝ}
    (hx : x ∈ (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).domain) :
    (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.scalarCurvature x =
      2 * (deriv (deriv a₁) (x 0) / (a₁ (x 0) * N (x 0) ^ 2) -
           deriv a₁ (x 0) * deriv N (x 0) / (a₁ (x 0) * N (x 0) ^ 3) +
           deriv (deriv a₂) (x 0) / (a₂ (x 0) * N (x 0) ^ 2) -
           deriv a₂ (x 0) * deriv N (x 0) / (a₂ (x 0) * N (x 0) ^ 3) +
           deriv (deriv a₃) (x 0) / (a₃ (x 0) * N (x 0) ^ 2) -
           deriv a₃ (x 0) * deriv N (x 0) / (a₃ (x 0) * N (x 0) ^ 3) +
           deriv a₁ (x 0) * deriv a₂ (x 0) / (a₁ (x 0) * a₂ (x 0) * N (x 0) ^ 2) +
           deriv a₂ (x 0) * deriv a₃ (x 0) / (a₂ (x 0) * a₃ (x 0) * N (x 0) ^ 2) +
           deriv a₃ (x 0) * deriv a₁ (x 0) / (a₃ (x 0) * a₁ (x 0) * N (x 0) ^ 2)) := by
  rw [bianchiILapseMetric_toMetricField,
      diag4_scalarCurvature (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN) hx
        (bianchiILapse_isSmooth ha₁ ha₂ ha₃ hN),
      bianchiILapse_riemann_0j0j_scaled hx (by decide : (1 : Fin 4) ≠ 0),
      bianchiILapse_riemann_0j0j_scaled hx (by decide : (2 : Fin 4) ≠ 0),
      bianchiILapse_riemann_0j0j_scaled hx (by decide : (3 : Fin 4) ≠ 0),
      bianchiILapse_riemann_ijij_scaled hx (by decide : (1 : Fin 4) ≠ 0)
        (by decide : (2 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2),
      bianchiILapse_riemann_ijij_scaled hx (by decide : (1 : Fin 4) ≠ 0)
        (by decide : (3 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 3),
      bianchiILapse_riemann_ijij_scaled hx (by decide : (2 : Fin 4) ≠ 0)
        (by decide : (3 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 3)]
  simp only [bianchiILapseScale]
  ring

/-- Minisuperspace Einstein–Hilbert density identity for 4D Bianchi I spacetime with
lapse `N(t)`. -/
theorem bianchiILapse_density_identity {x : Fin 4 → ℝ}
    (hx : x ∈ (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).domain) :
    N (x 0) * (a₁ (x 0) * a₂ (x 0) * a₃ (x 0)) *
        (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.scalarCurvature x =
      2 * deriv (fun t => deriv (fun s => a₁ s * a₂ s * a₃ s) t / N t) (x 0) -
        2 * (deriv a₁ (x 0) * deriv a₂ (x 0) * a₃ (x 0) +
             deriv a₂ (x 0) * deriv a₃ (x 0) * a₁ (x 0) +
             deriv a₃ (x 0) * deriv a₁ (x 0) * a₂ (x 0)) / N (x 0) := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have h1 : a₁ (x 0) ≠ 0 := hx.2.1
  have h2 : a₂ (x 0) ≠ 0 := hx.2.2.1
  have h3 : a₃ (x 0) ≠ 0 := hx.2.2.2
  have hV' : ∀ t : ℝ, deriv (fun s => a₁ s * a₂ s * a₃ s) t =
      deriv a₁ t * a₂ t * a₃ t + a₁ t * deriv a₂ t * a₃ t + a₁ t * a₂ t * deriv a₃ t := by
    intro t
    have hd1 := (diffAt_of_contDiff2 ha₁ t).hasDerivAt
    have hd2 := (diffAt_of_contDiff2 ha₂ t).hasDerivAt
    have hd3 := (diffAt_of_contDiff2 ha₃ t).hasDerivAt
    have hmul := (hd1.mul hd2).mul hd3
    have hmul' : HasDerivAt (fun s => a₁ s * a₂ s * a₃ s)
        (deriv a₁ t * a₂ t * a₃ t + a₁ t * deriv a₂ t * a₃ t + a₁ t * a₂ t * deriv a₃ t) t := by
      convert hmul using 1
      simp only [Pi.mul_apply]
      ring
    exact hmul'.deriv
  have hd1 := (diffAt_of_contDiff2 ha₁ (x 0)).hasDerivAt
  have hd1' := (diffAt_deriv_of_contDiff2 ha₁ (x 0)).hasDerivAt
  have hd2 := (diffAt_of_contDiff2 ha₂ (x 0)).hasDerivAt
  have hd2' := (diffAt_deriv_of_contDiff2 ha₂ (x 0)).hasDerivAt
  have hd3 := (diffAt_of_contDiff2 ha₃ (x 0)).hasDerivAt
  have hd3' := (diffAt_deriv_of_contDiff2 ha₃ (x 0)).hasDerivAt
  have hdN := (diffAt_of_contDiff2 hN (x 0)).hasDerivAt
  have hV'' : HasDerivAt (fun t => deriv (fun s => a₁ s * a₂ s * a₃ s) t)
      (deriv (deriv a₁) (x 0) * a₂ (x 0) * a₃ (x 0) +
       a₁ (x 0) * deriv (deriv a₂) (x 0) * a₃ (x 0) +
       a₁ (x 0) * a₂ (x 0) * deriv (deriv a₃) (x 0) +
       2 * (deriv a₁ (x 0) * deriv a₂ (x 0) * a₃ (x 0) +
            deriv a₂ (x 0) * deriv a₃ (x 0) * a₁ (x 0) +
            deriv a₃ (x 0) * deriv a₁ (x 0) * a₂ (x 0))) (x 0) := by
    have heq : (fun t => deriv (fun s => a₁ s * a₂ s * a₃ s) t) =
        fun t => deriv a₁ t * a₂ t * a₃ t + a₁ t * deriv a₂ t * a₃ t + a₁ t * a₂ t * deriv a₃ t :=
      funext hV'
    rw [heq]
    have ht1 := (hd1'.mul hd2).mul hd3
    have ht2 := (hd1.mul hd2').mul hd3
    have ht3 := (hd1.mul hd2).mul hd3'
    convert (ht1.add ht2).add ht3 using 1
    simp only [Pi.mul_apply]
    ring
  have hdiv : HasDerivAt (fun t => deriv (fun s => a₁ s * a₂ s * a₃ s) t / N t)
      (((deriv (deriv a₁) (x 0) * a₂ (x 0) * a₃ (x 0) +
         a₁ (x 0) * deriv (deriv a₂) (x 0) * a₃ (x 0) +
         a₁ (x 0) * a₂ (x 0) * deriv (deriv a₃) (x 0) +
         2 * (deriv a₁ (x 0) * deriv a₂ (x 0) * a₃ (x 0) +
              deriv a₂ (x 0) * deriv a₃ (x 0) * a₁ (x 0) +
              deriv a₃ (x 0) * deriv a₁ (x 0) * a₂ (x 0))) * N (x 0) -
        deriv (fun s => a₁ s * a₂ s * a₃ s) (x 0) * deriv N (x 0)) / N (x 0) ^ 2) (x 0) :=
    hV''.div hdN hN0
  rw [bianchiILapse_scalarCurvature hx, hdiv.deriv, hV' (x 0)]
  field_simp [hN0, h1, h2, h3]
  ring

/-- The `00` Einstein tensor component (Hamiltonian constraint) of 4D Bianchi I spacetime
with lapse `N(t)`. -/
theorem bianchiILapse_einstein_00 {x : Fin 4 → ℝ}
    (hx : x ∈ (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).domain) :
    (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.einstein 0 0 x =
      deriv a₁ (x 0) * deriv a₂ (x 0) / (a₁ (x 0) * a₂ (x 0)) +
        deriv a₂ (x 0) * deriv a₃ (x 0) / (a₂ (x 0) * a₃ (x 0)) +
        deriv a₃ (x 0) * deriv a₁ (x 0) / (a₃ (x 0) * a₁ (x 0)) := by
  rw [bianchiILapseMetric_toMetricField,
      diag4_einstein_00 (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN) hx
        (bianchiILapse_isSmooth ha₁ ha₂ ha₃ hN),
      bianchiILapse_riemann_ijij_scaled hx (by decide : (1 : Fin 4) ≠ 0)
        (by decide : (2 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2),
      bianchiILapse_riemann_ijij_scaled hx (by decide : (1 : Fin 4) ≠ 0)
        (by decide : (3 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 3),
      bianchiILapse_riemann_ijij_scaled hx (by decide : (2 : Fin 4) ≠ 0)
        (by decide : (3 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 3)]
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have h1 : a₁ (x 0) ≠ 0 := hx.2.1
  have h2 : a₂ (x 0) ≠ 0 := hx.2.2.1
  have h3 : a₃ (x 0) ≠ 0 := hx.2.2.2
  simp only [bianchiILapseDiag, bianchiILapseScale]
  field_simp [hN0, h1, h2, h3]
  ring

/-- Every time slice `t` with `0 < N t` and `a₁ t, a₂ t, a₃ t ≠ 0` contains a point in the
Bianchi I lapse chart. -/
theorem bianchiILapse_exists_point {t : ℝ}
    (hNt : 0 < N t) (h1 : a₁ t ≠ 0) (h2 : a₂ t ≠ 0) (h3 : a₃ t ≠ 0) :
    ∃ x ∈ (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).domain, x 0 = t :=
  ⟨fun _ => t, ⟨hNt, h1, h2, h3⟩, rfl⟩

end BianchiILapseCurvature

end BianchiILapse

end PseudoRiemannian
