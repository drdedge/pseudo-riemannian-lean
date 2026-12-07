import PseudoRiemannian.Hypersurface.LapseCosmology
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Minisuperspace Reduced Lagrangians, Lapse Variations, and GHY Boundary Terms

This file develops the minisuperspace variational identities for the three 4-dimensional
cosmological spacetimes with general positive lapse `N(t) > 0` from
`PseudoRiemannian.Hypersurface.LapseCosmology`:

1. **Reduced Lagrangians and lapse partial derivatives** (Hamiltonian constraint from varying `N`):
   * `flrwReducedLagrangian`, `hasDerivAt_flrwReducedLagrangian_N`,
     `deriv_flrwReducedLagrangian_N_eq_hamiltonian`:
     `∂L_FLRW / ∂N = (2 a³ / N²) G_{00}`.
   * `ksReducedLagrangian`, `hasDerivAt_ksReducedLagrangian_N`,
     `deriv_ksReducedLagrangian_N_eq_hamiltonian`:
     `∂L_KS / ∂N = (2 a b² / N²) G_{00}`.
   * `bianchiIReducedLagrangian`, `hasDerivAt_bianchiIReducedLagrangian_N`,
     `deriv_bianchiIReducedLagrangian_N_eq_hamiltonian`:
     `∂L_BI / ∂N = (2 a₁ a₂ a₃ / N²) G_{00}`.

2. **Minisuperspace Gibbons–Hawking–York (GHY) boundary terms**:
   * **FLRW with lapse `N(t)`**:
     - `flrwGHY g_wt a N t = -6 g_wt (a(t)² a'(t) / N(t))`
     - `flrw_ghy_eq_boundaryTerm`: identifies `-2 g_wt √|h| K` with `flrwGHY g_wt a N t * √γ`.
     - `flrw_ghy_diff`, `flrw_ghy_unitLapse_half`: endpoint difference and unit-lapse half-action.
     - `flrw_eh_plus_ghy_interval`: exact interval Einstein–Hilbert + GHY action identity showing
       cancellation of the second-derivative boundary term at `g_wt = 1`.
   * **Kantowski–Sachs with lapse `N(t)`**:
     - `ksGHY g_wt a b N t = -2 g_wt (d(a b²)/dt / N(t))`
     - `ks_ghy_eq_boundaryTerm`: identifies `-2 g_wt √|h| K` with `ksGHY g_wt a b N t * |sin θ|`.
     - `ks_ghy_unitLapse_diff`: unit-lapse endpoint difference.
     - `ks_eh_plus_ghy_interval`: exact interval Einstein–Hilbert + GHY action identity showing
       cancellation of the second-derivative boundary term at `g_wt = 1`.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-! ## Shared helpers -/

section Helpers

private lemma diffAt_of_contDiff2' {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    DifferentiableAt ℝ f t :=
  (hf.differentiable (by norm_num)).differentiableAt

private lemma contDiff1_deriv_of_contDiff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) :=
  (contDiff_succ_iff_deriv.mp hf).2.2

private lemma diffAt_deriv_of_contDiff2' {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    DifferentiableAt ℝ (deriv f) t :=
  ((contDiff1_deriv_of_contDiff2 hf).differentiable one_ne_zero).differentiableAt

private lemma cont_deriv_deriv_of_contDiff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv (deriv f)) :=
  (contDiff_one_iff_deriv.mp (contDiff1_deriv_of_contDiff2 hf)).2

private lemma inv_diagonal_fin3 {v : Fin 3 → ℝ} (hv : ∀ i : Fin 3, v i ≠ 0) :
    (Matrix.diagonal v)⁻¹ = Matrix.diagonal (fun i => (v i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · subst h; exact mul_inv_cancel₀ (hv i)
  · simp

private lemma meanCurv_of_diagonal_h {lm : LapseMetric 3 (-1)} {x : Fin 4 → ℝ}
    {v : (Fin 4 → ℝ) → Fin 3 → ℝ}
    (hh : ∀ y, lm.h y = Matrix.diagonal (v y))
    (hv : ∀ i : Fin 3, v x i ≠ 0) :
    lm.meanCurv x =
      (1 / (2 * lm.N x)) *
        ∑ i : Fin 3, (v x i)⁻¹ * partialDeriv 0 (fun y => v y i) x := by
  have hhInv : lm.hInv x = Matrix.diagonal (fun i => (v x i)⁻¹) := by
    unfold LapseMetric.hInv
    rw [hh x]
    exact inv_diagonal_fin3 hv
  unfold LapseMetric.meanCurv LapseMetric.extCurvMixed LapseMetric.extCurv
  rw [hhInv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.diagonal_apply_eq]
    have hfun : (fun y => lm.h y i i) = fun y => v y i := by
      ext y; rw [hh y, Matrix.diagonal_apply_eq]
    rw [hfun]
    ring
  · intro j _ hji
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma partialDeriv_0_fn_sq_mul_const {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ)
    (x : Fin 4 → ℝ) :
    partialDeriv 0 (fun y : Fin 4 → ℝ => f (y 0) ^ 2 * c) x =
      2 * f (x 0) * deriv f (x 0) * c := by
  have hφ : HasDerivAt (fun s : ℝ => f s ^ 2 * c) (2 * f (x 0) * deriv f (x 0) * c) (x 0) := by
    have h := (((diffAt_of_contDiff2' hf (x 0)).hasDerivAt).pow 2).mul_const c
    convert h using 1
    ring
  rw [partialDeriv_comp_coord (φ := fun s => f s ^ 2 * c) 0 0 hφ.differentiableAt, hφ.deriv]
  simp

private lemma partialDeriv_0_fn_sq_mul_spatial {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {c : (Fin 4 → ℝ) → ℝ} (x : Fin 4 → ℝ)
    (hc_diff : DifferentiableAt ℝ c x) (hc_p0 : partialDeriv 0 c x = 0) :
    partialDeriv 0 (fun y : Fin 4 → ℝ => f (y 0) ^ 2 * c y) x =
      2 * f (x 0) * deriv f (x 0) * c x := by
  have hf_diff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => f (y 0) ^ 2) x :=
    ((diffAt_of_contDiff2' hf (x 0)).comp x (differentiableAt_apply 0 x)).pow 2
  have hφ : HasDerivAt (fun s : ℝ => f s ^ 2) (2 * f (x 0) * deriv f (x 0)) (x 0) := by
    have h := ((diffAt_of_contDiff2' hf (x 0)).hasDerivAt).pow 2
    convert h using 1
    ring
  rw [partialDeriv_mul 0 hf_diff hc_diff,
      partialDeriv_comp_coord (φ := fun s => f s ^ 2) 0 0 hφ.differentiableAt,
      hφ.deriv, hc_p0]
  simp

private lemma deriv_ks_vol {a b : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (t : ℝ) :
    deriv (fun s => a s * b s ^ 2) t = deriv a t * b t ^ 2 + 2 * a t * b t * deriv b t := by
  have hda := (diffAt_of_contDiff2' ha t).hasDerivAt
  have hdb := (diffAt_of_contDiff2' hb t).hasDerivAt
  have h : HasDerivAt (fun s => a s * b s ^ 2)
      (deriv a t * b t ^ 2 + 2 * a t * b t * deriv b t) t := by
    convert hda.mul (hdb.pow 2) using 1
    simp only [Pi.pow_apply]
    ring
  exact h.deriv

end Helpers

/-! ## 1. Minisuperspace Reduced Lagrangians and Lapse Partial Derivatives -/

section ReducedLagrangians

/-! ### 1a. FLRW reduced Lagrangian -/

/-- Minisuperspace reduced Einstein–Hilbert Lagrangian for 4D FLRW spacetime with curvature `k`,
scale factor `a`, velocity `adot`, and lapse `N`:
`L_FLRW(a, adot, N) = -6 a adot² / N + 6 k N a`. -/
noncomputable def flrwReducedLagrangian (k a adot N : ℝ) : ℝ :=
  -6 * a * adot ^ 2 / N + 6 * k * N * a

/-- Derivative of `flrwReducedLagrangian` with respect to the lapse `N` (for `N ≠ 0`). -/
theorem hasDerivAt_flrwReducedLagrangian_N (k a adot N : ℝ) (hN : N ≠ 0) :
    HasDerivAt (fun n => flrwReducedLagrangian k a adot n)
      (6 * a * adot ^ 2 / N ^ 2 + 6 * k * a) N := by
  unfold flrwReducedLagrangian
  have h1 : HasDerivAt (fun n : ℝ => (-6 * a * adot ^ 2) * n⁻¹)
      ((-6 * a * adot ^ 2) * (-(N ^ 2)⁻¹)) N :=
    (hasDerivAt_inv hN).const_mul (-6 * a * adot ^ 2)
  have h2 : HasDerivAt (fun n : ℝ => (6 * k * a) * n) (6 * k * a) N := by
    simpa using (hasDerivAt_id N).const_mul (6 * k * a)
  have hsum := h1.add h2
  have hfun : (fun n : ℝ => -6 * a * adot ^ 2 / n + 6 * k * n * a) =
      fun n : ℝ => (-6 * a * adot ^ 2) * n⁻¹ + (6 * k * a) * n := by
    ext n; ring
  rw [hfun]
  convert hsum using 1
  field_simp [hN]

/-- Varying the lapse in `flrwReducedLagrangian` reproduces the `00` Einstein tensor component
(Hamiltonian constraint) of 4D FLRW spacetime with lapse `N(t)`:
`∂L_FLRW / ∂N = (2 a(t)³ / N(t)²) G_{00}`. -/
theorem deriv_flrwReducedLagrangian_N_eq_hamiltonian
    {a N : ℝ → ℝ} {k : ℝ} {ha : ContDiff ℝ 2 a} {hN : ContDiff ℝ 2 N}
    {x : Fin 4 → ℝ} (hx : x ∈ (flrwLapseMetric a N k ha hN).domain)
    {t : ℝ} (ht : x 0 = t) :
    deriv (fun n => flrwReducedLagrangian k (a t) (deriv a t) n) (N t) =
      (2 * a t ^ 3 / N t ^ 2) * (flrwLapseMetric a N k ha hN).toMetricField.einstein 0 0 x := by
  have hN0 : N t ≠ 0 := by rw [← ht]; exact ne_of_gt hx.1
  have ha0 : a t ≠ 0 := by rw [← ht]; exact hx.2.1
  rw [(hasDerivAt_flrwReducedLagrangian_N k (a t) (deriv a t) (N t) hN0).deriv,
      flrwLapse_einstein_00 hx, ht]
  field_simp [hN0, ha0]
  ring

/-! ### 1b. Kantowski–Sachs reduced Lagrangian -/

/-- Minisuperspace reduced Einstein–Hilbert Lagrangian for 4D Kantowski–Sachs spacetime with
scale factors `a, b`, velocities `adot, bdot`, and lapse `N`:
`L_KS(a, adot, b, bdot, N) = -2 (2 adot b bdot + a bdot²) / N + 2 N a`. -/
noncomputable def ksReducedLagrangian (a adot b bdot N : ℝ) : ℝ :=
  -2 * (2 * adot * b * bdot + a * bdot ^ 2) / N + 2 * N * a

/-- Derivative of `ksReducedLagrangian` with respect to the lapse `N` (for `N ≠ 0`). -/
theorem hasDerivAt_ksReducedLagrangian_N (a adot b bdot N : ℝ) (hN : N ≠ 0) :
    HasDerivAt (fun n => ksReducedLagrangian a adot b bdot n)
      (2 * (2 * adot * b * bdot + a * bdot ^ 2) / N ^ 2 + 2 * a) N := by
  unfold ksReducedLagrangian
  have h1 : HasDerivAt (fun n : ℝ => (-2 * (2 * adot * b * bdot + a * bdot ^ 2)) * n⁻¹)
      ((-2 * (2 * adot * b * bdot + a * bdot ^ 2)) * (-(N ^ 2)⁻¹)) N :=
    (hasDerivAt_inv hN).const_mul (-2 * (2 * adot * b * bdot + a * bdot ^ 2))
  have h2 : HasDerivAt (fun n : ℝ => (2 * a) * n) (2 * a) N := by
    simpa using (hasDerivAt_id N).const_mul (2 * a)
  have hsum := h1.add h2
  have hfun : (fun n : ℝ => -2 * (2 * adot * b * bdot + a * bdot ^ 2) / n + 2 * n * a) =
      fun n : ℝ => (-2 * (2 * adot * b * bdot + a * bdot ^ 2)) * n⁻¹ + (2 * a) * n := by
    ext n; ring
  rw [hfun]
  convert hsum using 1
  field_simp [hN]

/-- Varying the lapse in `ksReducedLagrangian` reproduces the `00` Einstein tensor component
(Hamiltonian constraint) of 4D Kantowski–Sachs spacetime with lapse `N(t)`:
`∂L_KS / ∂N = (2 a(t) b(t)² / N(t)²) G_{00}`. -/
theorem deriv_ksReducedLagrangian_N_eq_hamiltonian
    {a b N : ℝ → ℝ} {ha : ContDiff ℝ 2 a} {hb : ContDiff ℝ 2 b} {hN : ContDiff ℝ 2 N}
    {x : Fin 4 → ℝ} (hx : x ∈ (ksLapseMetric a b N ha hb hN).domain)
    {t : ℝ} (ht : x 0 = t) :
    deriv (fun n => ksReducedLagrangian (a t) (deriv a t) (b t) (deriv b t) n) (N t) =
      (2 * a t * b t ^ 2 / N t ^ 2) *
        (ksLapseMetric a b N ha hb hN).toMetricField.einstein 0 0 x := by
  have hN0 : N t ≠ 0 := by rw [← ht]; exact ne_of_gt hx.1
  have ha0 : a t ≠ 0 := by rw [← ht]; exact hx.2.1
  have hb0 : b t ≠ 0 := by rw [← ht]; exact hx.2.2.1
  rw [(hasDerivAt_ksReducedLagrangian_N (a t) (deriv a t) (b t) (deriv b t) (N t) hN0).deriv,
      ksLapse_einstein_00 hx, ht]
  field_simp [hN0, ha0, hb0]

/-! ### 1c. Bianchi I reduced Lagrangian -/

/-- Minisuperspace reduced Einstein–Hilbert Lagrangian for 4D Bianchi I spacetime with scale
factors `a₁, a₂, a₃`, velocities `a₁dot, a₂dot, a₃dot`, and lapse `N`:
`L_BI = -2 (a₁dot a₂dot a₃ + a₂dot a₃dot a₁ + a₃dot a₁dot a₂) / N`. -/
noncomputable def bianchiIReducedLagrangian (a₁ a₁dot a₂ a₂dot a₃ a₃dot N : ℝ) : ℝ :=
  -2 * (a₁dot * a₂dot * a₃ + a₂dot * a₃dot * a₁ + a₃dot * a₁dot * a₂) / N

/-- Derivative of `bianchiIReducedLagrangian` with respect to the lapse `N` (for `N ≠ 0`). -/
theorem hasDerivAt_bianchiIReducedLagrangian_N
    (a₁ a₁dot a₂ a₂dot a₃ a₃dot N : ℝ) (hN : N ≠ 0) :
    HasDerivAt (fun n => bianchiIReducedLagrangian a₁ a₁dot a₂ a₂dot a₃ a₃dot n)
      (2 * (a₁dot * a₂dot * a₃ + a₂dot * a₃dot * a₁ + a₃dot * a₁dot * a₂) / N ^ 2) N := by
  unfold bianchiIReducedLagrangian
  set C := a₁dot * a₂dot * a₃ + a₂dot * a₃dot * a₁ + a₃dot * a₁dot * a₂
  have h1 : HasDerivAt (fun n : ℝ => (-2 * C) * n⁻¹) ((-2 * C) * (-(N ^ 2)⁻¹)) N :=
    (hasDerivAt_inv hN).const_mul (-2 * C)
  have hfun : (fun n : ℝ => -2 * C / n) = fun n : ℝ => (-2 * C) * n⁻¹ := by
    ext n; ring
  rw [hfun]
  convert h1 using 1
  field_simp [hN]

/-- Varying the lapse in `bianchiIReducedLagrangian` reproduces the `00` Einstein tensor component
(Hamiltonian constraint) of 4D Bianchi I spacetime with lapse `N(t)`:
`∂L_BI / ∂N = (2 a₁(t) a₂(t) a₃(t) / N(t)²) G_{00}`. -/
theorem deriv_bianchiIReducedLagrangian_N_eq_hamiltonian
    {a₁ a₂ a₃ N : ℝ → ℝ}
    {ha₁ : ContDiff ℝ 2 a₁} {ha₂ : ContDiff ℝ 2 a₂} {ha₃ : ContDiff ℝ 2 a₃}
    {hN : ContDiff ℝ 2 N}
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).domain)
    {t : ℝ} (ht : x 0 = t) :
    deriv (fun n => bianchiIReducedLagrangian
        (a₁ t) (deriv a₁ t) (a₂ t) (deriv a₂ t) (a₃ t) (deriv a₃ t) n) (N t) =
      (2 * a₁ t * a₂ t * a₃ t / N t ^ 2) *
        (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.einstein 0 0 x := by
  have hN0 : N t ≠ 0 := by rw [← ht]; exact ne_of_gt hx.1
  have h1 : a₁ t ≠ 0 := by rw [← ht]; exact hx.2.1
  have h2 : a₂ t ≠ 0 := by rw [← ht]; exact hx.2.2.1
  have h3 : a₃ t ≠ 0 := by rw [← ht]; exact hx.2.2.2
  rw [(hasDerivAt_bianchiIReducedLagrangian_N
        (a₁ t) (deriv a₁ t) (a₂ t) (deriv a₂ t) (a₃ t) (deriv a₃ t) (N t) hN0).deriv,
      bianchiILapse_einstein_00 hx, ht]
  field_simp [hN0, h1, h2, h3]

end ReducedLagrangians

/-! ## 2. Minisuperspace GHY Boundary-Term Corollaries -/

/-! ### 2a. FLRW with lapse `N(t)` -/

section FLRWGHY

/-- Minisuperspace Gibbons–Hawking–York (GHY) boundary term per unit comoving spatial volume
for 4D FLRW spacetime with lapse `N(t)` and weight `g_wt` (`g_wt = 1` is the standard GHY term):
`flrwGHY g_wt a N t = -6 g_wt (a(t)² a'(t) / N(t))`. -/
noncomputable def flrwGHY (g_wt : ℝ) (a N : ℝ → ℝ) (t : ℝ) : ℝ :=
  -6 * g_wt * (a t ^ 2 * deriv a t / N t)

/-- Induced spatial volume density `√|det h|` on a constant-`t` slice of 4D FLRW spacetime
with `a(t) > 0`. -/
private lemma flrwLapse_sliceVolDensity {a N : ℝ → ℝ} {k : ℝ}
    {ha : ContDiff ℝ 2 a} {hN : ContDiff ℝ 2 N}
    {x : Fin 4 → ℝ} (hx : x ∈ (flrwLapseMetric a N k ha hN).domain)
    {t : ℝ} (ht : x 0 = t) (hat : 0 < a t) :
    ((flrwLapseMetric a N k ha hN).sliceMetric t).volDensity (Fin.tail x) =
      a t ^ 3 * ((x 1) ^ 2 * |Real.sin (x 2)| / Real.sqrt (1 - k * (x 1) ^ 2)) := by
  rcases hx with ⟨_, _, hr, hkr, _⟩
  unfold MetricField.volDensity LapseMetric.sliceMetric
  dsimp only [flrwLapseMetric, flrwLapseDiag]
  have hcons : (Fin.cons t (Fin.tail x) : Fin 4 → ℝ) = x := by
    rw [← ht]; exact Fin.cons_self_tail x
  change Real.sqrt |(Matrix.diagonal (fun i : Fin 3 =>
    (flrwLapseDiag a N k ha hN).diag i.succ (Fin.cons t (Fin.tail x)))).det| = _
  rw [hcons, Matrix.det_diagonal, Fin.prod_univ_three]
  change Real.sqrt |((a (x 0) ^ 2 / (1 - k * x 1 ^ 2)) * (a (x 0) ^ 2 * x 1 ^ 2) *
    (a (x 0) ^ 2 * x 1 ^ 2 * Real.sin (x 2) ^ 2))| = _
  rw [ht]
  have hdet_eq :
      (a t ^ 2 / (1 - k * x 1 ^ 2)) * (a t ^ 2 * x 1 ^ 2) *
        (a t ^ 2 * x 1 ^ 2 * Real.sin (x 2) ^ 2) =
      (a t ^ 3 * (x 1) ^ 2 * |Real.sin (x 2)|) ^ 2 / (1 - k * x 1 ^ 2) := by
    rw [mul_pow, mul_pow, sq_abs]
    ring
  rw [hdet_eq, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos hkr,
      Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
  ring

/-- Mean curvature `K` of a constant-`t` slice of 4D FLRW spacetime with lapse `N(t)`. -/
private lemma flrwLapse_meanCurv {a N : ℝ → ℝ} {k : ℝ}
    {ha : ContDiff ℝ 2 a} {hN : ContDiff ℝ 2 N}
    {x : Fin 4 → ℝ} (hx : x ∈ (flrwLapseMetric a N k ha hN).domain)
    {t : ℝ} (ht : x 0 = t) :
    (flrwLapseMetric a N k ha hN).meanCurv x = 3 * deriv a t / (N t * a t) := by
  have hN0 : N t ≠ 0 := by rw [← ht]; exact ne_of_gt hx.1
  have ha0 : a t ≠ 0 := by rw [← ht]; exact hx.2.1
  have hr0 : x 1 ≠ 0 := ne_of_gt hx.2.2.1
  have hkr0 : 1 - k * x 1 ^ 2 ≠ 0 := ne_of_gt hx.2.2.2.1
  have hsin0 : Real.sin (x 2) ≠ 0 := hx.2.2.2.2
  rw [meanCurv_of_diagonal_h (v := fun y i => (flrwLapseDiag a N k ha hN).diag i.succ y)
      (fun _ => rfl) (fun i => (flrwLapseDiag a N k ha hN).diag_ne_zero x hx i.succ)]
  change (1 / (2 * N (x 0))) *
    ∑ i : Fin 3, ((flrwLapseDiag a N k ha hN).diag i.succ x)⁻¹ *
      partialDeriv 0 (fun y => (flrwLapseDiag a N k ha hN).diag i.succ y) x = _
  rw [Fin.sum_univ_three]
  have hd0 : partialDeriv 0 (fun y => (flrwLapseDiag a N k ha hN).diag 1 y) x =
      2 * a (x 0) * deriv a (x 0) / (1 - k * x 1 ^ 2) := by
    have heq : (fun y : Fin 4 → ℝ => (flrwLapseDiag a N k ha hN).diag 1 y) =
        fun y => a (y 0) ^ 2 * (1 - k * (y 1) ^ 2)⁻¹ := by
      ext y; simp [flrwLapseDiag, div_eq_mul_inv]
    rw [heq]
    have hc_diff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (1 - k * (y 1) ^ 2)⁻¹) x :=
      ((differentiableAt_const (1 : ℝ)).fun_sub
        ((differentiableAt_const k).fun_mul ((differentiableAt_apply 1 x).pow 2))).inv hkr0
    have hc_p0 : partialDeriv 0 (fun y : Fin 4 → ℝ => (1 - k * (y 1) ^ 2)⁻¹) x = 0 := by
      have hφ : DifferentiableAt ℝ (fun r : ℝ => (1 - k * r ^ 2)⁻¹) (x 1) :=
        ((differentiableAt_const (1 : ℝ)).fun_sub
          ((differentiableAt_const k).fun_mul (differentiableAt_id.pow 2))).inv hkr0
      rw [partialDeriv_comp_coord (φ := fun r => (1 - k * r ^ 2)⁻¹) 0 1 hφ]
      simp
    rw [partialDeriv_0_fn_sq_mul_spatial ha x hc_diff hc_p0, div_eq_mul_inv]
  have hd1 : partialDeriv 0 (fun y => (flrwLapseDiag a N k ha hN).diag 2 y) x =
      2 * a (x 0) * deriv a (x 0) * x 1 ^ 2 := by
    have hc_diff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (y 1) ^ 2) x :=
      (differentiableAt_apply 1 x).pow 2
    have hc_p0 : partialDeriv 0 (fun y : Fin 4 → ℝ => (y 1) ^ 2) x = 0 := by
      rw [partialDeriv_comp_coord (φ := fun r : ℝ => r ^ 2) 0 1 (differentiableAt_id.pow 2)]
      simp
    exact partialDeriv_0_fn_sq_mul_spatial ha x hc_diff hc_p0
  have hd2 : partialDeriv 0 (fun y => (flrwLapseDiag a N k ha hN).diag 3 y) x =
      2 * a (x 0) * deriv a (x 0) * (x 1 ^ 2 * Real.sin (x 2) ^ 2) := by
    have heq : (fun y : Fin 4 → ℝ => (flrwLapseDiag a N k ha hN).diag 3 y) =
        fun y => a (y 0) ^ 2 * ((y 1) ^ 2 * Real.sin (y 2) ^ 2) := by
      ext y; simp [flrwLapseDiag, mul_assoc]
    rw [heq]
    have hr_diff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (y 1) ^ 2) x :=
      (differentiableAt_apply 1 x).pow 2
    have hsin_diff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x :=
      (Real.differentiableAt_sin.comp x (differentiableAt_apply 2 x)).pow 2
    have hc_p0 : partialDeriv 0 (fun y : Fin 4 → ℝ => (y 1) ^ 2 * Real.sin (y 2) ^ 2) x = 0 := by
      rw [partialDeriv_mul 0 hr_diff hsin_diff,
          partialDeriv_comp_coord (φ := fun r : ℝ => r ^ 2) 0 1 (differentiableAt_id.pow 2),
          partialDeriv_comp_coord (φ := fun θ : ℝ => Real.sin θ ^ 2) 0 2
            (Real.differentiableAt_sin.pow 2)]
      simp
    exact partialDeriv_0_fn_sq_mul_spatial ha x (hr_diff.fun_mul hsin_diff) hc_p0
  change (1 / (2 * N (x 0))) *
    (((flrwLapseDiag a N k ha hN).diag 1 x)⁻¹ *
        partialDeriv 0 (fun y => (flrwLapseDiag a N k ha hN).diag 1 y) x +
     ((flrwLapseDiag a N k ha hN).diag 2 x)⁻¹ *
        partialDeriv 0 (fun y => (flrwLapseDiag a N k ha hN).diag 2 y) x +
     ((flrwLapseDiag a N k ha hN).diag 3 x)⁻¹ *
        partialDeriv 0 (fun y => (flrwLapseDiag a N k ha hN).diag 3 y) x) = _
  rw [hd0, hd1, hd2]
  dsimp only [flrwLapseDiag]
  rw [ht]
  field_simp [hN0, ha0, hr0, hkr0, hsin0]
  ring

/-- The Lorentzian GHY boundary density `-2 g_wt √|h| K` on a constant-`t` slice of 4D FLRW
spacetime equals `flrwGHY g_wt a N t` times the comoving spatial volume factor
`r² |sin θ| / √(1 - k r²)`. -/
theorem flrw_ghy_eq_boundaryTerm (g_wt : ℝ) {a N : ℝ → ℝ} {k : ℝ}
    {ha : ContDiff ℝ 2 a} {hN : ContDiff ℝ 2 N}
    {x : Fin 4 → ℝ} (hx : x ∈ (flrwLapseMetric a N k ha hN).domain)
    {t : ℝ} (ht : x 0 = t) (hat : 0 < a t) :
    -2 * g_wt * ((flrwLapseMetric a N k ha hN).sliceMetric t).volDensity (Fin.tail x) *
        (flrwLapseMetric a N k ha hN).meanCurv x =
      flrwGHY g_wt a N t * ((x 1) ^ 2 * |Real.sin (x 2)| / Real.sqrt (1 - k * (x 1) ^ 2)) := by
  have hN0 : N t ≠ 0 := by rw [← ht]; exact ne_of_gt hx.1
  have ha0 : a t ≠ 0 := ne_of_gt hat
  rw [flrwLapse_sliceVolDensity hx ht hat, flrwLapse_meanCurv hx ht]
  unfold flrwGHY
  field_simp [hN0, ha0]
  ring

/-- Endpoint difference of the FLRW GHY boundary term on `[t₁, t₂]`. -/
theorem flrw_ghy_diff (g_wt : ℝ) (a N : ℝ → ℝ) (t₁ t₂ : ℝ) :
    flrwGHY g_wt a N t₂ - flrwGHY g_wt a N t₁ =
      -6 * g_wt * (a t₂ ^ 2 * deriv a t₂ / N t₂ - a t₁ ^ 2 * deriv a t₁ / N t₁) := by
  unfold flrwGHY
  ring

/-- Unit-lapse (`N = 1`) half-action GHY boundary difference for 4D FLRW spacetime. -/
theorem flrw_ghy_unitLapse_half (g_wt : ℝ) (a : ℝ → ℝ) (t₁ t₂ : ℝ) :
    (1 / 2 : ℝ) * (flrwGHY g_wt a (fun _ => 1) t₂ - flrwGHY g_wt a (fun _ => 1) t₁) =
      -3 * g_wt * (a t₂ ^ 2 * deriv a t₂ - a t₁ ^ 2 * deriv a t₁) := by
  unfold flrwGHY
  ring

/-- **Integrated FLRW Einstein–Hilbert + GHY action identity** on `[t₁, t₂]`:
adding the GHY boundary term `flrwGHY g_wt a N t₂ - flrwGHY g_wt a N t₁` to the minisuperspace
Einstein–Hilbert integral `∫ t in t₁..t₂, N(t) a(t)³ R(t)` yields the reduced first-order
action `∫ t in t₁..t₂, flrwReducedLagrangian k (a t) (deriv a t) (N t)` plus a residual
boundary term proportional to `(1 - g_wt)`, which vanishes identically at `g_wt = 1`. -/
theorem flrw_eh_plus_ghy_interval (g_wt : ℝ) {a N : ℝ → ℝ} {k : ℝ}
    {ha : ContDiff ℝ 2 a} {hN : ContDiff ℝ 2 N}
    {t₁ t₂ : ℝ} {y : Fin 3 → ℝ}
    (hy : ∀ t ∈ Set.uIcc t₁ t₂, Fin.cons t y ∈ (flrwLapseMetric a N k ha hN).domain) :
    (∫ t in t₁..t₂,
        N t * a t ^ 3 *
          (flrwLapseMetric a N k ha hN).toMetricField.scalarCurvature (Fin.cons t y)) +
      (flrwGHY g_wt a N t₂ - flrwGHY g_wt a N t₁) =
    (∫ t in t₁..t₂, flrwReducedLagrangian k (a t) (deriv a t) (N t)) +
      6 * (1 - g_wt) * (a t₂ ^ 2 * deriv a t₂ / N t₂ - a t₁ ^ 2 * deriv a t₁ / N t₁) := by
  set F : ℝ → ℝ := fun t => a t ^ 2 * deriv a t / N t
  have hN_ne : ∀ t ∈ Set.uIcc t₁ t₂, N t ≠ 0 := fun t ht => ne_of_gt (hy t ht).1
  have hF_deriv : ∀ t ∈ Set.uIcc t₁ t₂,
      HasDerivAt F
        (((2 * a t * deriv a t ^ 2 + a t ^ 2 * deriv (deriv a) t) * N t -
          a t ^ 2 * deriv a t * deriv N t) / N t ^ 2) t := by
    intro t ht
    have ha_sq : HasDerivAt (fun s => a s ^ 2) (2 * a t * deriv a t) t := by
      convert ((diffAt_of_contDiff2' ha t).hasDerivAt).pow 2 using 1
      ring
    have hnum : HasDerivAt (fun s => a s ^ 2 * deriv a s)
        (2 * a t * deriv a t ^ 2 + a t ^ 2 * deriv (deriv a) t) t := by
      convert ha_sq.mul ((diffAt_deriv_of_contDiff2' ha t).hasDerivAt) using 1
      ring
    exact hnum.div (diffAt_of_contDiff2' hN t).hasDerivAt (hN_ne t ht)
  have hF'_eq : ∀ t ∈ Set.uIcc t₁ t₂,
      deriv F t =
        ((2 * a t * deriv a t ^ 2 + a t ^ 2 * deriv (deriv a) t) * N t -
          a t ^ 2 * deriv a t * deriv N t) / N t ^ 2 :=
    fun t ht => (hF_deriv t ht).deriv
  have hcont_a : Continuous a := ha.continuous
  have hcont_a' : Continuous (deriv a) := (contDiff1_deriv_of_contDiff2 ha).continuous
  have hcont_a'' : Continuous (deriv (deriv a)) := cont_deriv_deriv_of_contDiff2 ha
  have hcont_N : Continuous N := hN.continuous
  have hcont_N' : Continuous (deriv N) := (contDiff1_deriv_of_contDiff2 hN).continuous
  have hF'_cont : ContinuousOn (deriv F) (Set.uIcc t₁ t₂) := by
    have hcont_rhs : ContinuousOn
        (fun t => ((2 * a t * deriv a t ^ 2 + a t ^ 2 * deriv (deriv a) t) * N t -
          a t ^ 2 * deriv a t * deriv N t) / N t ^ 2) (Set.uIcc t₁ t₂) := by
      refine ContinuousOn.div ?_ (hcont_N.continuousOn.pow 2) (fun t ht => pow_ne_zero 2 (hN_ne t ht))
      exact (((((continuousOn_const.mul hcont_a.continuousOn).mul (hcont_a'.continuousOn.pow 2)).add
        ((hcont_a.continuousOn.pow 2).mul hcont_a''.continuousOn)).mul hcont_N.continuousOn).sub
        (((hcont_a.continuousOn.pow 2).mul hcont_a'.continuousOn).mul hcont_N'.continuousOn))
    exact hcont_rhs.congr hF'_eq
  have hL_cont : ContinuousOn (fun t => flrwReducedLagrangian k (a t) (deriv a t) (N t))
      (Set.uIcc t₁ t₂) := by
    unfold flrwReducedLagrangian
    refine ContinuousOn.add ?_ ?_
    · refine ContinuousOn.div ?_ hcont_N.continuousOn hN_ne
      exact (continuousOn_const.mul hcont_a.continuousOn).mul (hcont_a'.continuousOn.pow 2)
    · exact (continuousOn_const.mul hcont_N.continuousOn).mul hcont_a.continuousOn
  have hcongr :
      (∫ t in t₁..t₂,
        N t * a t ^ 3 *
          (flrwLapseMetric a N k ha hN).toMetricField.scalarCurvature (Fin.cons t y)) =
      ∫ t in t₁..t₂, (6 * deriv F t + flrwReducedLagrangian k (a t) (deriv a t) (N t)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    have hid := flrwLapse_density_identity (hx := hy t ht)
    simp only [Fin.cons_zero] at hid
    rw [hid]
    unfold flrwReducedLagrangian
    ring
  rw [hcongr,
      intervalIntegral.integral_add
        (hF'_cont.intervalIntegrable.const_mul 6)
        hL_cont.intervalIntegrable,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_deriv_eq_sub (fun t ht => (hF_deriv t ht).differentiableAt)
        hF'_cont.intervalIntegrable,
      flrw_ghy_diff]
  ring

end FLRWGHY

/-! ### 2b. Kantowski–Sachs with lapse `N(t)` -/

section KSGHY

/-- Minisuperspace Gibbons–Hawking–York (GHY) boundary term per unit angular factor `|sin θ|`
for 4D Kantowski–Sachs spacetime with lapse `N(t)` and weight `g_wt`:
`ksGHY g_wt a b N t = -2 g_wt (d(a b²)/dt / N(t))`. -/
noncomputable def ksGHY (g_wt : ℝ) (a b N : ℝ → ℝ) (t : ℝ) : ℝ :=
  -2 * g_wt * (deriv (fun s => a s * b s ^ 2) t / N t)

/-- Induced spatial volume density `√|det h|` on a constant-`t` slice of 4D Kantowski–Sachs
spacetime with `a(t) > 0` and `b(t) > 0`. -/
private lemma ksLapse_sliceVolDensity {a b N : ℝ → ℝ}
    {ha : ContDiff ℝ 2 a} {hb : ContDiff ℝ 2 b} {hN : ContDiff ℝ 2 N}
    {x : Fin 4 → ℝ} {t : ℝ} (ht : x 0 = t) (hat : 0 < a t) (hbt : 0 < b t) :
    ((ksLapseMetric a b N ha hb hN).sliceMetric t).volDensity (Fin.tail x) =
      a t * b t ^ 2 * |Real.sin (x 2)| := by
  unfold MetricField.volDensity LapseMetric.sliceMetric
  dsimp only [ksLapseMetric, ksLapseDiag]
  have hcons : (Fin.cons t (Fin.tail x) : Fin 4 → ℝ) = x := by
    rw [← ht]; exact Fin.cons_self_tail x
  change Real.sqrt |(Matrix.diagonal (fun i : Fin 3 =>
    (ksLapseDiag a b N ha hb hN).diag i.succ (Fin.cons t (Fin.tail x)))).det| = _
  rw [hcons, Matrix.det_diagonal, Fin.prod_univ_three]
  change Real.sqrt |(a (x 0) ^ 2 * b (x 0) ^ 2 * (b (x 0) ^ 2 * Real.sin (x 2) ^ 2))| = _
  rw [ht]
  have hdet_eq :
      a t ^ 2 * b t ^ 2 * (b t ^ 2 * Real.sin (x 2) ^ 2) =
        (a t * b t ^ 2 * |Real.sin (x 2)|) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]
    ring
  rw [hdet_eq, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Mean curvature `K` of a constant-`t` slice of 4D Kantowski–Sachs spacetime with lapse `N(t)`. -/
private lemma ksLapse_meanCurv {a b N : ℝ → ℝ}
    {ha : ContDiff ℝ 2 a} {hb : ContDiff ℝ 2 b} {hN : ContDiff ℝ 2 N}
    {x : Fin 4 → ℝ} (hx : x ∈ (ksLapseMetric a b N ha hb hN).domain)
    {t : ℝ} (ht : x 0 = t) :
    (ksLapseMetric a b N ha hb hN).meanCurv x =
      (deriv a t / a t + 2 * deriv b t / b t) / N t := by
  have hN0 : N t ≠ 0 := by rw [← ht]; exact ne_of_gt hx.1
  have ha0 : a t ≠ 0 := by rw [← ht]; exact hx.2.1
  have hb0 : b t ≠ 0 := by rw [← ht]; exact hx.2.2.1
  have hsin0 : Real.sin (x 2) ≠ 0 := hx.2.2.2
  rw [meanCurv_of_diagonal_h (v := fun y i => (ksLapseDiag a b N ha hb hN).diag i.succ y)
      (fun _ => rfl) (fun i => (ksLapseDiag a b N ha hb hN).diag_ne_zero x hx i.succ)]
  change (1 / (2 * N (x 0))) *
    ∑ i : Fin 3, ((ksLapseDiag a b N ha hb hN).diag i.succ x)⁻¹ *
      partialDeriv 0 (fun y => (ksLapseDiag a b N ha hb hN).diag i.succ y) x = _
  rw [Fin.sum_univ_three]
  have hd0 : partialDeriv 0 (fun y => (ksLapseDiag a b N ha hb hN).diag 1 y) x =
      2 * a (x 0) * deriv a (x 0) := by
    have heq : (fun y : Fin 4 → ℝ => (ksLapseDiag a b N ha hb hN).diag 1 y) =
        fun y => a (y 0) ^ 2 * 1 := by ext y; simp [ksLapseDiag]
    rw [heq, partialDeriv_0_fn_sq_mul_const ha 1 x, mul_one]
  have hd1 : partialDeriv 0 (fun y => (ksLapseDiag a b N ha hb hN).diag 2 y) x =
      2 * b (x 0) * deriv b (x 0) := by
    have heq : (fun y : Fin 4 → ℝ => (ksLapseDiag a b N ha hb hN).diag 2 y) =
        fun y => b (y 0) ^ 2 * 1 := by ext y; simp [ksLapseDiag]
    rw [heq, partialDeriv_0_fn_sq_mul_const hb 1 x, mul_one]
  have hd2 : partialDeriv 0 (fun y => (ksLapseDiag a b N ha hb hN).diag 3 y) x =
      2 * b (x 0) * deriv b (x 0) * Real.sin (x 2) ^ 2 := by
    have hsin_diff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x :=
      (Real.differentiableAt_sin.comp x (differentiableAt_apply 2 x)).pow 2
    have hsin_p0 : partialDeriv 0 (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x = 0 := by
      rw [partialDeriv_comp_coord (φ := fun θ : ℝ => Real.sin θ ^ 2) 0 2
            (Real.differentiableAt_sin.pow 2)]
      simp
    exact partialDeriv_0_fn_sq_mul_spatial hb x hsin_diff hsin_p0
  change (1 / (2 * N (x 0))) *
    (((ksLapseDiag a b N ha hb hN).diag 1 x)⁻¹ *
        partialDeriv 0 (fun y => (ksLapseDiag a b N ha hb hN).diag 1 y) x +
     ((ksLapseDiag a b N ha hb hN).diag 2 x)⁻¹ *
        partialDeriv 0 (fun y => (ksLapseDiag a b N ha hb hN).diag 2 y) x +
     ((ksLapseDiag a b N ha hb hN).diag 3 x)⁻¹ *
        partialDeriv 0 (fun y => (ksLapseDiag a b N ha hb hN).diag 3 y) x) = _
  rw [hd0, hd1, hd2]
  dsimp only [ksLapseDiag]
  rw [ht]
  field_simp [hN0, ha0, hb0, hsin0]
  ring

/-- The Lorentzian GHY boundary density `-2 g_wt √|h| K` on a constant-`t` slice of 4D
Kantowski–Sachs spacetime equals `ksGHY g_wt a b N t * |sin θ|`. -/
theorem ks_ghy_eq_boundaryTerm (g_wt : ℝ) {a b N : ℝ → ℝ}
    {ha : ContDiff ℝ 2 a} {hb : ContDiff ℝ 2 b} {hN : ContDiff ℝ 2 N}
    {x : Fin 4 → ℝ} (hx : x ∈ (ksLapseMetric a b N ha hb hN).domain)
    {t : ℝ} (ht : x 0 = t) (hat : 0 < a t) (hbt : 0 < b t) :
    -2 * g_wt * ((ksLapseMetric a b N ha hb hN).sliceMetric t).volDensity (Fin.tail x) *
        (ksLapseMetric a b N ha hb hN).meanCurv x =
      ksGHY g_wt a b N t * |Real.sin (x 2)| := by
  have hN0 : N t ≠ 0 := by rw [← ht]; exact ne_of_gt hx.1
  have ha0 : a t ≠ 0 := ne_of_gt hat
  have hb0 : b t ≠ 0 := ne_of_gt hbt
  rw [ksLapse_sliceVolDensity ht hat hbt, ksLapse_meanCurv hx ht]
  unfold ksGHY
  rw [deriv_ks_vol ha hb t]
  field_simp [hN0, ha0, hb0]

/-- Unit-lapse (`N = 1`) endpoint difference of the Kantowski–Sachs GHY boundary term. -/
theorem ks_ghy_unitLapse_diff (g_wt : ℝ) (a b : ℝ → ℝ) (t₁ t₂ : ℝ) :
    ksGHY g_wt a b (fun _ => 1) t₂ - ksGHY g_wt a b (fun _ => 1) t₁ =
      -2 * g_wt * (deriv (fun s => a s * b s ^ 2) t₂ - deriv (fun s => a s * b s ^ 2) t₁) := by
  unfold ksGHY
  ring

/-- **Integrated Kantowski–Sachs Einstein–Hilbert + GHY action identity** on `[t₁, t₂]`:
adding `ksGHY g_wt a b N t₂ - ksGHY g_wt a b N t₁` to the minisuperspace Einstein–Hilbert
integral `∫ t in t₁..t₂, N(t) a(t) b(t)² R_KS(t)` yields the reduced first-order action
`∫ t in t₁..t₂, ksReducedLagrangian (a t) (deriv a t) (b t) (deriv b t) (N t)` plus a residual
boundary term proportional to `(1 - g_wt)`, which vanishes identically at `g_wt = 1`. -/
theorem ks_eh_plus_ghy_interval (g_wt : ℝ) {a b N : ℝ → ℝ}
    {ha : ContDiff ℝ 2 a} {hb : ContDiff ℝ 2 b} {hN : ContDiff ℝ 2 N}
    {t₁ t₂ : ℝ} {y : Fin 3 → ℝ}
    (hy : ∀ t ∈ Set.uIcc t₁ t₂, Fin.cons t y ∈ (ksLapseMetric a b N ha hb hN).domain) :
    (∫ t in t₁..t₂,
        N t * a t * b t ^ 2 *
          (ksLapseMetric a b N ha hb hN).toMetricField.scalarCurvature (Fin.cons t y)) +
      (ksGHY g_wt a b N t₂ - ksGHY g_wt a b N t₁) =
    (∫ t in t₁..t₂, ksReducedLagrangian (a t) (deriv a t) (b t) (deriv b t) (N t)) +
      2 * (1 - g_wt) *
        (deriv (fun s => a s * b s ^ 2) t₂ / N t₂ -
         deriv (fun s => a s * b s ^ 2) t₁ / N t₁) := by
  set F : ℝ → ℝ := fun t => deriv (fun s => a s * b s ^ 2) t / N t
  have hF_eq : F = fun t => (deriv a t * b t ^ 2 + 2 * a t * b t * deriv b t) / N t := by
    ext t; exact congrArg (· / N t) (deriv_ks_vol ha hb t)
  have hN_ne : ∀ t ∈ Set.uIcc t₁ t₂, N t ≠ 0 := fun t ht => ne_of_gt (hy t ht).1
  have hF_deriv : ∀ t ∈ Set.uIcc t₁ t₂,
      HasDerivAt F
        (((deriv (deriv a) t * b t ^ 2 + 4 * deriv a t * b t * deriv b t +
            2 * a t * deriv b t ^ 2 + 2 * a t * b t * deriv (deriv b) t) * N t -
          (deriv a t * b t ^ 2 + 2 * a t * b t * deriv b t) * deriv N t) / N t ^ 2) t := by
    intro t ht
    rw [hF_eq]
    have hda := (diffAt_of_contDiff2' ha t).hasDerivAt
    have hda' := (diffAt_deriv_of_contDiff2' ha t).hasDerivAt
    have hdb := (diffAt_of_contDiff2' hb t).hasDerivAt
    have hdb' := (diffAt_deriv_of_contDiff2' hb t).hasDerivAt
    have hdN := (diffAt_of_contDiff2' hN t).hasDerivAt
    have hnum1 : HasDerivAt (fun s => deriv a s * b s ^ 2)
        (deriv (deriv a) t * b t ^ 2 + 2 * deriv a t * b t * deriv b t) t := by
      convert hda'.mul (hdb.pow 2) using 1
      simp only [Pi.pow_apply]
      ring
    have hnum2 : HasDerivAt (fun s => 2 * a s * b s * deriv b s)
        (2 * deriv a t * b t * deriv b t + 2 * a t * deriv b t ^ 2 +
          2 * a t * b t * deriv (deriv b) t) t := by
      convert ((hda.const_mul 2).mul hdb).mul hdb' using 1
      simp only [Pi.mul_apply]
      ring
    have hdiv := (hnum1.add hnum2).div hdN (hN_ne t ht)
    convert hdiv using 1
    simp only [Pi.add_apply]
    ring
  have hF'_eq : ∀ t ∈ Set.uIcc t₁ t₂,
      deriv F t =
        ((deriv (deriv a) t * b t ^ 2 + 4 * deriv a t * b t * deriv b t +
            2 * a t * deriv b t ^ 2 + 2 * a t * b t * deriv (deriv b) t) * N t -
          (deriv a t * b t ^ 2 + 2 * a t * b t * deriv b t) * deriv N t) / N t ^ 2 :=
    fun t ht => (hF_deriv t ht).deriv
  have hcont_a : Continuous a := ha.continuous
  have hcont_a' : Continuous (deriv a) := (contDiff1_deriv_of_contDiff2 ha).continuous
  have hcont_a'' : Continuous (deriv (deriv a)) := cont_deriv_deriv_of_contDiff2 ha
  have hcont_b : Continuous b := hb.continuous
  have hcont_b' : Continuous (deriv b) := (contDiff1_deriv_of_contDiff2 hb).continuous
  have hcont_b'' : Continuous (deriv (deriv b)) := cont_deriv_deriv_of_contDiff2 hb
  have hcont_N : Continuous N := hN.continuous
  have hcont_N' : Continuous (deriv N) := (contDiff1_deriv_of_contDiff2 hN).continuous
  have hF'_cont : ContinuousOn (deriv F) (Set.uIcc t₁ t₂) := by
    have hcont_rhs : ContinuousOn
        (fun t => ((deriv (deriv a) t * b t ^ 2 + 4 * deriv a t * b t * deriv b t +
            2 * a t * deriv b t ^ 2 + 2 * a t * b t * deriv (deriv b) t) * N t -
          (deriv a t * b t ^ 2 + 2 * a t * b t * deriv b t) * deriv N t) / N t ^ 2)
        (Set.uIcc t₁ t₂) := by
      refine ContinuousOn.div ?_ (hcont_N.continuousOn.pow 2) (fun t ht => pow_ne_zero 2 (hN_ne t ht))
      have ht1 : ContinuousOn (fun t => deriv (deriv a) t * b t ^ 2) (Set.uIcc t₁ t₂) :=
        hcont_a''.continuousOn.mul (hcont_b.continuousOn.pow 2)
      have ht2 : ContinuousOn (fun t => 4 * deriv a t * b t * deriv b t) (Set.uIcc t₁ t₂) :=
        ((continuousOn_const.mul hcont_a'.continuousOn).mul hcont_b.continuousOn).mul
          hcont_b'.continuousOn
      have ht3 : ContinuousOn (fun t => 2 * a t * deriv b t ^ 2) (Set.uIcc t₁ t₂) :=
        (continuousOn_const.mul hcont_a.continuousOn).mul (hcont_b'.continuousOn.pow 2)
      have ht4 : ContinuousOn (fun t => 2 * a t * b t * deriv (deriv b) t) (Set.uIcc t₁ t₂) :=
        ((continuousOn_const.mul hcont_a.continuousOn).mul hcont_b.continuousOn).mul
          hcont_b''.continuousOn
      have ht5 : ContinuousOn (fun t => deriv a t * b t ^ 2 + 2 * a t * b t * deriv b t)
          (Set.uIcc t₁ t₂) :=
        (hcont_a'.continuousOn.mul (hcont_b.continuousOn.pow 2)).add
          (((continuousOn_const.mul hcont_a.continuousOn).mul hcont_b.continuousOn).mul
            hcont_b'.continuousOn)
      exact (((ht1.add ht2).add ht3).add ht4).mul hcont_N.continuousOn |>.sub
        (ht5.mul hcont_N'.continuousOn)
    exact hcont_rhs.congr hF'_eq
  have hL_cont : ContinuousOn (fun t => ksReducedLagrangian (a t) (deriv a t) (b t) (deriv b t) (N t))
      (Set.uIcc t₁ t₂) := by
    unfold ksReducedLagrangian
    refine ContinuousOn.add ?_ ?_
    · refine ContinuousOn.div ?_ hcont_N.continuousOn hN_ne
      exact continuousOn_const.mul
        ((((continuousOn_const.mul hcont_a'.continuousOn).mul hcont_b.continuousOn).mul
          hcont_b'.continuousOn).add (hcont_a.continuousOn.mul (hcont_b'.continuousOn.pow 2)))
    · exact (continuousOn_const.mul hcont_N.continuousOn).mul hcont_a.continuousOn
  have hcongr :
      (∫ t in t₁..t₂,
        N t * a t * b t ^ 2 *
          (ksLapseMetric a b N ha hb hN).toMetricField.scalarCurvature (Fin.cons t y)) =
      ∫ t in t₁..t₂,
        (2 * deriv F t + ksReducedLagrangian (a t) (deriv a t) (b t) (deriv b t) (N t)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    have hid := ksLapse_density_identity (hx := hy t ht)
    simp only [Fin.cons_zero] at hid
    rw [hid, hF_eq]
    unfold ksReducedLagrangian
    ring
  rw [hcongr,
      intervalIntegral.integral_add
        (hF'_cont.intervalIntegrable.const_mul 2)
        hL_cont.intervalIntegrable,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_deriv_eq_sub (fun t ht => (hF_deriv t ht).differentiableAt)
        hF'_cont.intervalIntegrable]
  unfold ksGHY
  ring

end KSGHY

end PseudoRiemannian
