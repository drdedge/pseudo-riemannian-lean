import PseudoRiemannian.Diagonal.Curvature
import PseudoRiemannian.Hypersurface.Lapse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Shared Helpers for 4D Cosmological Spacetimes with a General Lapse Function `N(t)`

This file provides shared diagonal-to-lapse conversion helpers, `C²` differentiability lemmas,
and 4D diagonal curvature/Christoffel formulas used across the lapse-cosmology submodules
(`FLRW`, `KantowskiSachs`, and `BianchiI`).
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

section Helpers

/-- Package a 4D diagonal metric with positive lapse `N(x 0)` as a `LapseMetric 3 (-1)`. -/
def diagToLapseMetric (d : DiagonalMetric 4) (N : ℝ → ℝ)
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

/-- `diagToLapseMetric` produces the same ambient `MetricField 4` as the underlying
`DiagonalMetric 4` whenever `d.diag 0 x = -(N (x 0))²`. -/
lemma diagToLapseMetric_toMetricField (d : DiagonalMetric 4) (N : ℝ → ℝ)
    (hN_pos : ∀ x ∈ d.domain, 0 < N (x 0))
    (hd0 : ∀ x, d.diag 0 x = -(N (x 0)) ^ 2) :
    (diagToLapseMetric d N hN_pos).toMetricField = d.toMetricField := by
  refine MetricField.ext rfl ?_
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

/-- A `C²` real function is differentiable at every point. -/
lemma diffAt_of_contDiff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    DifferentiableAt ℝ f t :=
  (hf.differentiable (by norm_num)).differentiableAt

/-- The derivative of a `C²` real function is differentiable at every point. -/
lemma diffAt_deriv_of_contDiff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    DifferentiableAt ℝ (deriv f) t := by
  have h1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  exact (h1.differentiable one_ne_zero).differentiableAt

/-- Partial derivative of `y ↦ f (y 0)²` on `Fin 4 → ℝ`. -/
lemma partialDeriv_fn_sq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y : Fin 4 → ℝ => f (y 0) ^ 2) x =
      if (0 : Fin 4) = μ then 2 * f (x 0) * deriv f (x 0) else 0 := by
  have hφ : HasDerivAt (fun t : ℝ => f t ^ 2) (2 * f (x 0) * deriv f (x 0)) (x 0) := by
    have h := ((diffAt_of_contDiff2 hf (x 0)).hasDerivAt).pow 2
    convert h using 1
    ring
  rw [partialDeriv_comp_coord (φ := fun t => f t ^ 2) μ 0 hφ.differentiableAt, hφ.deriv]

/-- Partial derivative of `y ↦ -(f (y 0)²)` on `Fin 4 → ℝ`. -/
lemma partialDeriv_neg_fn_sq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (μ : Fin 4)
    (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y : Fin 4 → ℝ => -(f (y 0) ^ 2)) x =
      if (0 : Fin 4) = μ then -(2 * f (x 0) * deriv f (x 0)) else 0 := by
  have hφ : HasDerivAt (fun t : ℝ => -(f t ^ 2)) (-(2 * f (x 0) * deriv f (x 0))) (x 0) := by
    have h := (((diffAt_of_contDiff2 hf (x 0)).hasDerivAt).pow 2).neg
    convert h using 1
    ring
  rw [partialDeriv_comp_coord (φ := fun t => -(f t ^ 2)) μ 0 hφ.differentiableAt, hφ.deriv]

/-- Differentiability of `y ↦ f (y 0)²` on `Fin 4 → ℝ`. -/
lemma diffAt_fn_sq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ => f (y 0) ^ 2) x :=
  ((diffAt_of_contDiff2 hf (x 0)).comp x (differentiableAt_apply 0 x)).pow 2

/-- Differentiability of `y ↦ (y 1)²` on `Fin 4 → ℝ`. -/
lemma diffAt_r_sq (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (y 1) ^ 2) x :=
  (differentiableAt_apply 1 x).pow 2

/-- Differentiability of `y ↦ sin(y 2)²` on `Fin 4 → ℝ`. -/
lemma diffAt_sin_sq (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x :=
  ((Real.differentiableAt_sin).comp x (differentiableAt_apply 2 x)).pow 2

/-- Pair-swapping identity for diagonal Riemann components `R^j_{iji}` in terms of `R^i_{jij}`. -/
lemma diag4_riemann_swap_pair (d : DiagonalMetric 4) {x : Fin 4 → ℝ}
    (hx : x ∈ d.domain) (hd : d.toMetricField.IsSmooth 2) (i j : Fin 4) :
    d.toMetricField.riemann j i j i x =
      d.diag i x * (d.diag j x)⁻¹ * d.toMetricField.riemann i j i j x := by
  rw [d.toMetricField.riemann_antisymm_last j i j i x,
      d.riemann_diag_swap_first hx hd i j i j]
  ring

/-- Scalar curvature of a 4D diagonal metric in terms of its six ordered sectional pairs. -/
lemma diag4_scalarCurvature (d : DiagonalMetric 4) {x : Fin 4 → ℝ}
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

/-- `00`-component of the Einstein tensor of a 4D diagonal metric in terms of the three
spatial sectional pairs. -/
lemma diag4_einstein_00 (d : DiagonalMetric 4) {x : Fin 4 → ℝ}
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

/-- Christoffel symbol `Γ^0_{00} = N'(t) / N(t)` for a 4D diagonal metric with `g_{00} = -N(t)²`. -/
lemma diag4_lapse_christoffel_000 (d : DiagonalMetric 4) {N : ℝ → ℝ}
    (hN : ContDiff ℝ 2 N) (hd0 : ∀ y, d.diag 0 y = -(N (y 0) ^ 2))
    {x : Fin 4 → ℝ} (hx : x ∈ d.domain) (hN0 : N (x 0) ≠ 0) :
    d.toMetricField.christoffel 0 0 0 x = deriv N (x 0) / N (x 0) := by
  rw [d.christoffel_diag_eq hx 0]
  have heq : d.diag 0 = fun y : Fin 4 → ℝ => -(N (y 0) ^ 2) := funext hd0
  rw [heq, partialDeriv_neg_fn_sq hN 0 x]
  simp only [↓reduceIte]
  field_simp [hN0]

/-- Christoffel symbol `Γ^0_{0j} = 0` (`j ≠ 0`) for a 4D diagonal metric with `g_{00} = -N(t)²`. -/
lemma diag4_lapse_christoffel_00j (d : DiagonalMetric 4) {N : ℝ → ℝ}
    (hN : ContDiff ℝ 2 N) (hd0 : ∀ y, d.diag 0 y = -(N (y 0) ^ 2))
    {x : Fin 4 → ℝ} (hx : x ∈ d.domain) {j : Fin 4} (hj : j ≠ 0) :
    d.toMetricField.christoffel 0 0 j x = 0 := by
  rw [d.christoffel_diag_first_eq hx (Ne.symm hj)]
  have heq : d.diag 0 = fun y : Fin 4 → ℝ => -(N (y 0) ^ 2) := funext hd0
  rw [heq, partialDeriv_neg_fn_sq hN j x]
  simp only [Ne.symm hj, ↓reduceIte]
  ring

/-- Christoffel symbol `Γ^0_{jj}` (`j ≠ 0`) for a separable spatial component `f(t)² c(x)`. -/
lemma diag4_lapse_christoffel_0jj (d : DiagonalMetric 4) {N f : ℝ → ℝ}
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

/-- Christoffel symbol `Γ^j_{0j} = f'(t) / f(t)` (`j ≠ 0`) for a separable spatial component
`f(t)² c(x)`. -/
lemma diag4_lapse_christoffel_j0j (d : DiagonalMetric 4) {f : ℝ → ℝ}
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

/-- Scaled time-space Riemann component `(g_{jj})⁻¹ R^0_{j0j}` for a separable spatial component
`f(t)² c(x)` with lapse `N(t)`. -/
lemma diag4_lapse_riemann_0j0j (d : DiagonalMetric 4) {N f : ℝ → ℝ}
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

end PseudoRiemannian
