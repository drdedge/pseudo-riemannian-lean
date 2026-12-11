import PseudoRiemannian.Frame.Equivalence
import PseudoRiemannian.Basic.CurvatureDefs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Kerr Spacetime: Carter Orthonormal Tetrad and Spin Connection

This file constructs 4-dimensional Kerr spacetime in Boyer–Lindquist coordinates
`x = (t, r, θ, φ)` using the Carter orthonormal coframe (`OrthonormalCoframe 3 (kerrMetric M a) (-1)`)
and determines its exact Levi-Civita spin connection 1-form via Cartan's uniqueness theorem
(`OrthonormalCoframe.connForm_unique`).

## Contents
* Boyer–Lindquist metric functions `kerrSigma`, `kerrDelta`, open domain `kerrDomain`,
  Carter coframe matrix `kerrCoframeMatrix`, metric `kerrMetric`, and orthonormal coframe
  `kerrCoframe`.
* Smoothness `kerrCoframe_isSmooth` (`C^2` on `kerrDomain`).
* Explicit Carter spin connection `kerrSpinConn`, metric compatibility, Cartan's first structure
  equation, and uniqueness identification `kerr_connForm_eq`.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-! ## Calculus Helpers for Functions of `(r, θ) = (x 1, x 2)` -/

/-- A differentiable function depending only on `(x 1, x 2)` has zero `t`-partial derivative. -/
theorem partialDeriv_r_th_zero {F : ℝ → ℝ → ℝ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => F (y 1) (y 2)) x) :
    partialDeriv 0 (fun y : Fin 4 → ℝ => F (y 1) (y 2)) x = 0 := by
  have h1 := hasDerivAt_line_partialDeriv 0 hf
  have hconst : (fun t : ℝ => F ((x + t • (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ)) 1)
      ((x + t • (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ)) 2)) = fun _ => F (x 1) (x 2) := by
    ext t; simp
  rw [hconst] at h1
  exact h1.unique (hasDerivAt_const (0 : ℝ) (F (x 1) (x 2)))

/-- A differentiable function depending only on `(x 1, x 2)` has zero `φ`-partial derivative. -/
theorem partialDeriv_r_th_three {F : ℝ → ℝ → ℝ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => F (y 1) (y 2)) x) :
    partialDeriv 3 (fun y : Fin 4 → ℝ => F (y 1) (y 2)) x = 0 := by
  have h1 := hasDerivAt_line_partialDeriv 3 hf
  have hconst : (fun t : ℝ => F ((x + t • (Pi.single (3 : Fin 4) (1 : ℝ) : Fin 4 → ℝ)) 1)
      ((x + t • (Pi.single (3 : Fin 4) (1 : ℝ) : Fin 4 → ℝ)) 2)) = fun _ => F (x 1) (x 2) := by
    ext t; simp
  rw [hconst] at h1
  exact h1.unique (hasDerivAt_const (0 : ℝ) (F (x 1) (x 2)))

/-- `r`-partial derivative of a differentiable function `(x 1, x 2) ↦ F (x 1) (x 2)` from a
1-variable `HasDerivAt` in `r`. -/
theorem partialDeriv_r_th_one {F : ℝ → ℝ → ℝ} {x : Fin 4 → ℝ} {d : ℝ}
    (hf : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => F (y 1) (y 2)) x)
    (hd : HasDerivAt (fun r => F r (x 2)) d (x 1)) :
    partialDeriv 1 (fun y : Fin 4 → ℝ => F (y 1) (y 2)) x = d := by
  have h1 := hasDerivAt_line_partialDeriv 1 hf
  have heq : (fun t : ℝ => F ((x + t • (Pi.single (1 : Fin 4) (1 : ℝ) : Fin 4 → ℝ)) 1)
      ((x + t • (Pi.single (1 : Fin 4) (1 : ℝ) : Fin 4 → ℝ)) 2)) = fun t => F (x 1 + t) (x 2) := by
    ext t; simp
  rw [heq] at h1
  have hshift : HasDerivAt (fun t : ℝ => x 1 + t) 1 (0 : ℝ) :=
    (hasDerivAt_id (0 : ℝ)).const_add (x 1)
  have h0 : x 1 + (0 : ℝ) = x 1 := add_zero _
  have h2 := (h0.symm ▸ hd).comp (0 : ℝ) hshift
  rw [mul_one] at h2
  exact h1.unique h2

/-- `θ`-partial derivative of a differentiable function `(x 1, x 2) ↦ F (x 1) (x 2)` from a
1-variable `HasDerivAt` in `θ`. -/
theorem partialDeriv_r_th_two {F : ℝ → ℝ → ℝ} {x : Fin 4 → ℝ} {d : ℝ}
    (hf : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => F (y 1) (y 2)) x)
    (hd : HasDerivAt (fun θ => F (x 1) θ) d (x 2)) :
    partialDeriv 2 (fun y : Fin 4 → ℝ => F (y 1) (y 2)) x = d := by
  have h1 := hasDerivAt_line_partialDeriv 2 hf
  have heq : (fun t : ℝ => F ((x + t • (Pi.single (2 : Fin 4) (1 : ℝ) : Fin 4 → ℝ)) 1)
      ((x + t • (Pi.single (2 : Fin 4) (1 : ℝ) : Fin 4 → ℝ)) 2)) = fun t => F (x 1) (x 2 + t) := by
    ext t; simp
  rw [heq] at h1
  have hshift : HasDerivAt (fun t : ℝ => x 2 + t) 1 (0 : ℝ) :=
    (hasDerivAt_id (0 : ℝ)).const_add (x 2)
  have h0 : x 2 + (0 : ℝ) = x 2 := add_zero _
  have h2 := (h0.symm ▸ hd).comp (0 : ℝ) hshift
  rw [mul_one] at h2
  exact h1.unique h2

/-! ## Kerr Spacetime Functions, Domain, Coframe, and Metric -/

/-- The Boyer–Lindquist function `Σ(r, θ) = r² + a² cos²θ`. -/
noncomputable def kerrSigma (a r θ : ℝ) : ℝ :=
  r ^ 2 + a ^ 2 * Real.cos θ ^ 2

/-- The Boyer–Lindquist horizon function `Δ(r) = r² - 2 M r + a²`. -/
def kerrDelta (M a r : ℝ) : ℝ :=
  r ^ 2 - 2 * M * r + a ^ 2

/-- The Boyer–Lindquist domain of the real Carter coframe. The condition `Δ > 0`
includes both the exterior and the region inside the inner horizon for subextremal
Kerr. We also exclude the ring `Σ = 0` and polar axis `sin θ = 0`. -/
def kerrDomain (M a : ℝ) : Set (Fin 4 → ℝ) :=
  {x : Fin 4 → ℝ | 0 < kerrSigma a (x 1) (x 2) ∧ 0 < kerrDelta M a (x 1) ∧ Real.sin (x 2) ≠ 0}

/-- `kerrDomain M a` is an open subset of `Fin 4 → ℝ`. -/
theorem isOpen_kerrDomain (M a : ℝ) : IsOpen (kerrDomain M a) := by
  have h1 : Continuous (fun x : Fin 4 → ℝ => x 1) := continuous_apply 1
  have h2 : Continuous (fun x : Fin 4 → ℝ => x 2) := continuous_apply 2
  have hcos : Continuous Real.cos := (Real.contDiff_cos (n := 0)).continuous
  have hsin : Continuous Real.sin := (Real.contDiff_sin (n := 0)).continuous
  have hSigma : Continuous (fun x : Fin 4 → ℝ => kerrSigma a (x 1) (x 2)) :=
    (h1.pow 2).add (continuous_const.mul ((hcos.comp h2).pow 2))
  have hDelta : Continuous (fun x : Fin 4 → ℝ => kerrDelta M a (x 1)) :=
    ((h1.pow 2).sub (continuous_const.mul h1)).add continuous_const
  have hSin : Continuous (fun x : Fin 4 → ℝ => Real.sin (x 2)) := hsin.comp h2
  exact (isOpen_lt (continuous_const (y := (0 : ℝ))) hSigma).inter
    ((isOpen_lt (continuous_const (y := (0 : ℝ))) hDelta).inter
      ((isClosed_singleton (x := (0 : ℝ))).isOpen_compl.preimage hSin))

/-- The Carter orthonormal coframe matrix `e^c_μ(x)` for Kerr spacetime in Boyer–Lindquist
coordinates `x = (t, r, θ, φ)`:
* `e^0 = (√Δ / √Σ) (dt - a sin²θ dφ)`
* `e^1 = (√Σ / √Δ) dr`
* `e^2 = √Σ dθ`
* `e^3 = (sin θ / √Σ) (-a dt + (r² + a²) dφ)`. -/
noncomputable def kerrCoframeMatrix (M a : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let θ := x 2
  let sS := Real.sqrt (kerrSigma a r θ)
  let sD := Real.sqrt (kerrDelta M a r)
  Matrix.of fun c μ =>
    match c, μ with
    | 0, 0 => sD / sS
    | 0, 3 => -a * Real.sin θ ^ 2 * sD / sS
    | 1, 1 => sS / sD
    | 2, 2 => sS
    | 3, 0 => -a * Real.sin θ / sS
    | 3, 3 => (r ^ 2 + a ^ 2) * Real.sin θ / sS
    | _, _ => 0

/-- Determinant of the Carter coframe matrix on `kerrDomain M a`:
`det(e(x)) = Σ(r, θ) * sin θ`. -/
theorem kerrCoframeMatrix_det (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    (kerrCoframeMatrix M a x).det = kerrSigma a (x 1) (x 2) * Real.sin (x 2) := by
  have hS_pos : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD_pos : 0 < kerrDelta M a (x 1) := hx.2.1
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS_pos)
  have hsD : Real.sqrt (kerrDelta M a (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD_pos)
  have hsin2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove, kerrCoframeMatrix, Matrix.of_apply]
  norm_num
  field_simp [hsS, hsD]
  ring_nf
  unfold kerrSigma
  rw [show Real.sin (x 2) ^ 3 = Real.sin (x 2) * Real.sin (x 2) ^ 2 by ring, hsin2]
  ring

/-- Non-degeneracy of the Carter coframe matrix on `kerrDomain M a`. -/
theorem kerrCoframeMatrix_det_ne_zero (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    (kerrCoframeMatrix M a x).det ≠ 0 := by
  rw [kerrCoframeMatrix_det M a hx]
  exact mul_ne_zero (ne_of_gt hx.1) hx.2.2

/-- The 4D Lorentzian Kerr metric `g = eᵀ η e` in Boyer–Lindquist coordinates `(t, r, θ, φ)`. -/
noncomputable def kerrMetric (M a : ℝ) : MetricField 4 where
  domain := kerrDomain M a
  isOpen_domain := isOpen_kerrDomain M a
  val x := Matrix.of fun μ ν =>
    ∑ c : Fin 4, sigDiag 3 (-1) c *
      kerrCoframeMatrix M a x c μ * kerrCoframeMatrix M a x c ν
  symm x _ := by
    ext μ ν
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun c _ => by ring
  det_ne_zero x hx := by
    have hmat : Matrix.of (fun μ ν : Fin 4 =>
        ∑ c : Fin 4, sigDiag 3 (-1) c *
          kerrCoframeMatrix M a x c μ * kerrCoframeMatrix M a x c ν) =
        (kerrCoframeMatrix M a x)ᵀ * etaMatrix 3 (-1) * kerrCoframeMatrix M a x := by
      ext μ ν
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, etaMatrix,
        Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul]
      have : ∑ b : Fin 4,
          kerrCoframeMatrix M a x b μ * (if b = c then sigDiag 3 (-1) b else 0) *
            kerrCoframeMatrix M a x c ν =
          kerrCoframeMatrix M a x c μ * sigDiag 3 (-1) c * kerrCoframeMatrix M a x c ν := by
        simp
      rw [this]
      ring
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have heta : (etaMatrix 3 (-1)).det ≠ 0 := by
      simp [etaMatrix, Matrix.det_diagonal, Fin.prod_univ_succ]
    have he : (kerrCoframeMatrix M a x).det ≠ 0 := kerrCoframeMatrix_det_ne_zero M a hx
    exact mul_ne_zero (mul_ne_zero he heta) he

/-- The Carter orthonormal coframe `OrthonormalCoframe 3 (kerrMetric M a) (-1)` for Kerr spacetime. -/
noncomputable def kerrCoframe (M a : ℝ) : OrthonormalCoframe 3 (kerrMetric M a) (-1) where
  hs := by norm_num
  coframe := kerrCoframeMatrix M a
  det_ne_zero := fun _ hx => kerrCoframeMatrix_det_ne_zero M a hx
  metric_eq := fun _ _ _ _ => rfl

/-- Explicit Boyer–Lindquist off-diagonal frame-dragging component derived from the Carter coframe:
`g_{tφ} = -2 M a r sin²θ / Σ`. -/
theorem kerrMetric_val_03 (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).val x 0 3 =
      -2 * M * a * x 1 * Real.sin (x 2) ^ 2 / kerrSigma a (x 1) (x 2) := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < kerrDelta M a (x 1) := hx.2.1
  simp only [kerrMetric, Matrix.of_apply, Fin.sum_univ_four, kerrCoframeMatrix]
  have hs0 : sigDiag 3 (-1) 0 = -1 := rfl
  have hs1 : sigDiag 3 (-1) 1 = 1 := rfl
  have hs2 : sigDiag 3 (-1) 2 = 1 := rfl
  have hs3 : sigDiag 3 (-1) 3 = 1 := rfl
  rw [hs0, hs1, hs2, hs3]
  have hsqS : Real.sqrt (kerrSigma a (x 1) (x 2)) ^ 2 = kerrSigma a (x 1) (x 2) :=
    Real.sq_sqrt hS.le
  have hsqD : Real.sqrt (kerrDelta M a (x 1)) ^ 2 = kerrDelta M a (x 1) :=
    Real.sq_sqrt hD.le
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  field_simp [hsS, hS_ne]
  rw [hsqS, hsqD, kerrDelta]
  ring

/-- Explicit Boyer–Lindquist `g_{tt}` component: `g_{tt} = -(1 - 2 M r / Σ)`. -/
theorem kerrMetric_val_00 (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).val x 0 0 =
      -(1 - 2 * M * x 1 / kerrSigma a (x 1) (x 2)) := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < kerrDelta M a (x 1) := hx.2.1
  simp only [kerrMetric, Matrix.of_apply, Fin.sum_univ_four, kerrCoframeMatrix]
  have hs0 : sigDiag 3 (-1) 0 = -1 := rfl
  have hs1 : sigDiag 3 (-1) 1 = 1 := rfl
  have hs2 : sigDiag 3 (-1) 2 = 1 := rfl
  have hs3 : sigDiag 3 (-1) 3 = 1 := rfl
  rw [hs0, hs1, hs2, hs3]
  have hsqS : Real.sqrt (kerrSigma a (x 1) (x 2)) ^ 2 = kerrSigma a (x 1) (x 2) :=
    Real.sq_sqrt hS.le
  have hsqD : Real.sqrt (kerrDelta M a (x 1)) ^ 2 = kerrDelta M a (x 1) :=
    Real.sq_sqrt hD.le
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  have hsin : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  field_simp [hsS, hS_ne]
  rw [hsqS, hsqD, hsin, kerrSigma, kerrDelta]
  ring

/-- Explicit Boyer–Lindquist `g_{rr}` component: `g_{rr} = Σ / Δ`. -/
theorem kerrMetric_val_11 (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).val x 1 1 =
      kerrSigma a (x 1) (x 2) / kerrDelta M a (x 1) := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < kerrDelta M a (x 1) := hx.2.1
  simp only [kerrMetric, Matrix.of_apply, Fin.sum_univ_four, kerrCoframeMatrix]
  have hs0 : sigDiag 3 (-1) 0 = -1 := rfl
  have hs1 : sigDiag 3 (-1) 1 = 1 := rfl
  have hs2 : sigDiag 3 (-1) 2 = 1 := rfl
  have hs3 : sigDiag 3 (-1) 3 = 1 := rfl
  rw [hs0, hs1, hs2, hs3]
  have hsqS : Real.sqrt (kerrSigma a (x 1) (x 2)) ^ 2 = kerrSigma a (x 1) (x 2) :=
    Real.sq_sqrt hS.le
  have hsqD : Real.sqrt (kerrDelta M a (x 1)) ^ 2 = kerrDelta M a (x 1) :=
    Real.sq_sqrt hD.le
  have hsD : Real.sqrt (kerrDelta M a (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  have hD_ne : kerrDelta M a (x 1) ≠ 0 := ne_of_gt hD
  field_simp [hsD, hD_ne]
  rw [hsqS, hsqD]
  ring

/-- Explicit Boyer–Lindquist `g_{θθ}` component: `g_{θθ} = Σ`. -/
theorem kerrMetric_val_22 (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).val x 2 2 = kerrSigma a (x 1) (x 2) := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  simp only [kerrMetric, Matrix.of_apply, Fin.sum_univ_four, kerrCoframeMatrix]
  have hs0 : sigDiag 3 (-1) 0 = -1 := rfl
  have hs1 : sigDiag 3 (-1) 1 = 1 := rfl
  have hs2 : sigDiag 3 (-1) 2 = 1 := rfl
  have hs3 : sigDiag 3 (-1) 3 = 1 := rfl
  rw [hs0, hs1, hs2, hs3]
  simp only [mul_zero, add_zero, zero_add, one_mul]
  exact Real.mul_self_sqrt hS.le

/-- Explicit Boyer–Lindquist `g_{φφ}` component:
`g_{φφ} = ((r² + a²)² - Δ a² sin²θ) sin²θ / Σ`. -/
theorem kerrMetric_val_33 (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).val x 3 3 =
      (((x 1) ^ 2 + a ^ 2) ^ 2 - kerrDelta M a (x 1) * a ^ 2 * Real.sin (x 2) ^ 2) *
        Real.sin (x 2) ^ 2 / kerrSigma a (x 1) (x 2) := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < kerrDelta M a (x 1) := hx.2.1
  simp only [kerrMetric, Matrix.of_apply, Fin.sum_univ_four, kerrCoframeMatrix]
  have hs0 : sigDiag 3 (-1) 0 = -1 := rfl
  have hs1 : sigDiag 3 (-1) 1 = 1 := rfl
  have hs2 : sigDiag 3 (-1) 2 = 1 := rfl
  have hs3 : sigDiag 3 (-1) 3 = 1 := rfl
  rw [hs0, hs1, hs2, hs3]
  have hsqS : Real.sqrt (kerrSigma a (x 1) (x 2)) ^ 2 = kerrSigma a (x 1) (x 2) :=
    Real.sq_sqrt hS.le
  have hsqD : Real.sqrt (kerrDelta M a (x 1)) ^ 2 = kerrDelta M a (x 1) :=
    Real.sq_sqrt hD.le
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  field_simp [hsS, hS_ne]
  rw [hsqS, hsqD]
  ring

/-- Smoothness (`C^2`) of `√Σ` on `kerrDomain M a`. -/
theorem contDiffOn_sqrt_kerrSigma (M a : ℝ) :
    ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => Real.sqrt (kerrSigma a (x 1) (x 2))) (kerrDomain M a) := by
  have h1 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => x 1) (kerrDomain M a) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (1 : Fin 4)).contDiff.contDiffOn
  have h2 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => x 2) (kerrDomain M a) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (2 : Fin 4)).contDiff.contDiffOn
  have hS : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => kerrSigma a (x 1) (x 2)) (kerrDomain M a) :=
    (h1.pow 2).add (contDiffOn_const.mul ((Real.contDiff_cos.comp_contDiffOn h2).pow 2))
  exact hS.sqrt (fun _ hx => ne_of_gt hx.1)

/-- Smoothness (`C^2`) of `√Δ` on `kerrDomain M a`. -/
theorem contDiffOn_sqrt_kerrDelta (M a : ℝ) :
    ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => Real.sqrt (kerrDelta M a (x 1))) (kerrDomain M a) := by
  have h1 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => x 1) (kerrDomain M a) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (1 : Fin 4)).contDiff.contDiffOn
  have hD : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => kerrDelta M a (x 1)) (kerrDomain M a) :=
    ((h1.pow 2).sub (contDiffOn_const.mul h1)).add contDiffOn_const
  exact hD.sqrt (fun _ hx => ne_of_gt hx.2.1)

/-- The Carter orthonormal coframe is `C^2` on `kerrDomain M a`. -/
theorem kerrCoframe_isSmooth (M a : ℝ) : (kerrCoframe M a).IsSmooth 2 := by
  have h1 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => x 1) (kerrDomain M a) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (1 : Fin 4)).contDiff.contDiffOn
  have h2 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => x 2) (kerrDomain M a) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (2 : Fin 4)).contDiff.contDiffOn
  have hsin : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => Real.sin (x 2)) (kerrDomain M a) :=
    Real.contDiff_sin.comp_contDiffOn h2
  have hsS := contDiffOn_sqrt_kerrSigma M a
  have hsD := contDiffOn_sqrt_kerrDelta M a
  have hsS_ne : ∀ x ∈ kerrDomain M a, Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 :=
    fun _ hx => ne_of_gt (Real.sqrt_pos.mpr hx.1)
  have hsD_ne : ∀ x ∈ kerrDomain M a, Real.sqrt (kerrDelta M a (x 1)) ≠ 0 :=
    fun _ hx => ne_of_gt (Real.sqrt_pos.mpr hx.2.1)
  intro c μ
  change ContDiffOn ℝ 2 (fun x => kerrCoframeMatrix M a x c μ) (kerrDomain M a)
  fin_cases c <;> fin_cases μ <;> simp only [kerrCoframeMatrix, Matrix.of_apply]
  · exact hsD.div hsS hsS_ne
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact ((contDiffOn_const.mul (hsin.pow 2)).mul hsD).div hsS hsS_ne
  · exact contDiffOn_const
  · exact hsS.div hsD hsD_ne
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact hsS
  · exact contDiffOn_const
  · exact (contDiffOn_const.mul hsin).div hsS hsS_ne
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact (((h1.pow 2).add contDiffOn_const).mul hsin).div hsS hsS_ne

/-! ## Explicit Carter Spin Connection and Cartan's First Structure Equation -/

/-- The explicit Levi-Civita spin connection 1-form `ω^c_{dμ}(x)` in the Carter orthonormal
coframe for Kerr spacetime. -/
noncomputable def kerrSpinConn (M a : ℝ) (c d μ : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  let r := x 1
  let θ := x 2
  let s := Real.sin θ
  let co := Real.cos θ
  let S := kerrSigma a r θ
  let sD := Real.sqrt (kerrDelta M a r)
  match c, d, μ with
  | 0, 1, 0 => M * (r ^ 2 - a ^ 2 * co ^ 2) / S ^ 2
  | 1, 0, 0 => M * (r ^ 2 - a ^ 2 * co ^ 2) / S ^ 2
  | 0, 1, 3 => -a * s ^ 2 * (r * S + M * (r ^ 2 - a ^ 2 * co ^ 2)) / S ^ 2
  | 1, 0, 3 => -a * s ^ 2 * (r * S + M * (r ^ 2 - a ^ 2 * co ^ 2)) / S ^ 2
  | 0, 2, 3 => -a * sD * s * co / S
  | 2, 0, 3 => -a * sD * s * co / S
  | 0, 3, 1 => -a * r * s / (S * sD)
  | 3, 0, 1 => -a * r * s / (S * sD)
  | 0, 3, 2 => a * sD * co / S
  | 3, 0, 2 => a * sD * co / S
  | 1, 2, 1 => -a ^ 2 * s * co / (S * sD)
  | 2, 1, 1 => a ^ 2 * s * co / (S * sD)
  | 1, 2, 2 => -r * sD / S
  | 2, 1, 2 => r * sD / S
  | 1, 3, 3 => -r * sD * s / S
  | 3, 1, 3 => r * sD * s / S
  | 2, 3, 0 => 2 * M * a * r * co / S ^ 2
  | 3, 2, 0 => -(2 * M * a * r * co / S ^ 2)
  | 2, 3, 3 => -co * ((r ^ 2 + a ^ 2) * S + 2 * M * a ^ 2 * r * s ^ 2) / S ^ 2
  | 3, 2, 3 => co * ((r ^ 2 + a ^ 2) * S + 2 * M * a ^ 2 * r * s ^ 2) / S ^ 2
  | _, _, _ => 0

/-- Metric compatibility of `kerrSpinConn`:
`η_c ω^c_{dμ} + η_d ω^d_{cμ} = 0`. -/
theorem kerrSpinConn_metric_compat (M a : ℝ) (x : Fin 4 → ℝ) (c d μ : Fin 4) :
    sigDiag 3 (-1) c * kerrSpinConn M a c d μ x +
      sigDiag 3 (-1) d * kerrSpinConn M a d c μ x = 0 := by
  have hs0 : sigDiag 3 (-1) 0 = -1 := rfl
  have hs1 : sigDiag 3 (-1) 1 = 1 := rfl
  have hs2 : sigDiag 3 (-1) 2 = 1 := rfl
  have hs3 : sigDiag 3 (-1) 3 = 1 := rfl
  fin_cases c <;> fin_cases d <;> fin_cases μ <;>
    simp [kerrSpinConn, hs0, hs1, hs2, hs3] <;> ring

/-! ### 1-Variable `HasDerivAt` Building Blocks for `r` and `θ` -/

theorem hasDerivAt_kerrSigma_r (a r θ : ℝ) :
    HasDerivAt (fun r' => kerrSigma a r' θ) (2 * r) r := by
  unfold kerrSigma
  have h := (hasDerivAt_pow 2 r).add (hasDerivAt_const r (a ^ 2 * Real.cos θ ^ 2))
  convert h using 1
  simp

theorem hasDerivAt_kerrSigma_th (a r θ : ℝ) :
    HasDerivAt (fun θ' => kerrSigma a r θ') (-2 * a ^ 2 * Real.cos θ * Real.sin θ) θ := by
  unfold kerrSigma
  have hcos2 : HasDerivAt (fun θ' => Real.cos θ' ^ 2)
      ((2 : ℕ) * Real.cos θ ^ (2 - 1) * (-Real.sin θ)) θ :=
    (Real.hasDerivAt_cos θ).pow 2
  have h := (hasDerivAt_const θ (r ^ 2)).add (hcos2.const_mul (a ^ 2))
  convert h using 1
  norm_num
  ring

theorem hasDerivAt_kerrDelta_r (M a r : ℝ) :
    HasDerivAt (fun r' => kerrDelta M a r') (2 * (r - M)) r := by
  unfold kerrDelta
  have h1 : HasDerivAt (fun r' : ℝ => r' ^ 2) ((2 : ℕ) * r ^ (2 - 1)) r := hasDerivAt_pow 2 r
  have h2 : HasDerivAt (fun r' : ℝ => 2 * M * r') (2 * M * 1) r := (hasDerivAt_id r).const_mul (2 * M)
  have h := (h1.sub h2).add (hasDerivAt_const r (a ^ 2))
  convert h using 1
  norm_num
  ring

theorem hasDerivAt_sqrt_kerrSigma_r (a r θ : ℝ) (hS : 0 < kerrSigma a r θ) :
    HasDerivAt (fun r' => Real.sqrt (kerrSigma a r' θ))
      (r / Real.sqrt (kerrSigma a r θ)) r := by
  have h := (hasDerivAt_kerrSigma_r a r θ).sqrt (ne_of_gt hS)
  convert h using 1
  ring

theorem hasDerivAt_sqrt_kerrSigma_th (a r θ : ℝ) (hS : 0 < kerrSigma a r θ) :
    HasDerivAt (fun θ' => Real.sqrt (kerrSigma a r θ'))
      (-a ^ 2 * Real.cos θ * Real.sin θ / Real.sqrt (kerrSigma a r θ)) θ := by
  have h := (hasDerivAt_kerrSigma_th a r θ).sqrt (ne_of_gt hS)
  convert h using 1
  ring

theorem hasDerivAt_sqrt_kerrDelta_r (M a r : ℝ) (hD : 0 < kerrDelta M a r) :
    HasDerivAt (fun r' => Real.sqrt (kerrDelta M a r'))
      ((r - M) / Real.sqrt (kerrDelta M a r)) r := by
  have h := (hasDerivAt_kerrDelta_r M a r).sqrt (ne_of_gt hD)
  convert h using 1
  ring

/-! ### Partial Derivatives of the 6 Nonzero Carter Coframe Components -/

private theorem partialDeriv_kerrCoframe_00_r (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 1 (fun y => kerrCoframeMatrix M a y 0 0) x =
      ((x 1 - M) * kerrSigma a (x 1) (x 2) - x 1 * kerrDelta M a (x 1)) /
        (kerrSigma a (x 1) (x 2) * Real.sqrt (kerrSigma a (x 1) (x 2)) *
          Real.sqrt (kerrDelta M a (x 1))) := by
  have hdiff := (kerrCoframe M a).differentiableAt_coframe hx (by norm_num)
    (kerrCoframe_isSmooth M a) 0 0
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < kerrDelta M a (x 1) := hx.2.1
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (kerrDelta M a (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  refine partialDeriv_r_th_one (F := fun r θ => Real.sqrt (kerrDelta M a r) / Real.sqrt (kerrSigma a r θ))
    hdiff ?_
  have hd := (hasDerivAt_sqrt_kerrDelta_r M a (x 1) hD).div
    (hasDerivAt_sqrt_kerrSigma_r a (x 1) (x 2) hS) hsS
  convert hd using 1
  field_simp [hsS, hsD]
  rw [Real.sq_sqrt (le_of_lt hS), Real.sq_sqrt (le_of_lt hD)]
  ring

private theorem partialDeriv_kerrCoframe_00_th (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 2 (fun y => kerrCoframeMatrix M a y 0 0) x =
      a ^ 2 * Real.cos (x 2) * Real.sin (x 2) * Real.sqrt (kerrDelta M a (x 1)) /
        (kerrSigma a (x 1) (x 2) * Real.sqrt (kerrSigma a (x 1) (x 2))) := by
  have hdiff := (kerrCoframe M a).differentiableAt_coframe hx (by norm_num)
    (kerrCoframe_isSmooth M a) 0 0
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  refine partialDeriv_r_th_two (F := fun r θ => Real.sqrt (kerrDelta M a r) / Real.sqrt (kerrSigma a r θ))
    hdiff ?_
  have hd := (hasDerivAt_const (x 2) (Real.sqrt (kerrDelta M a (x 1)))).div
    (hasDerivAt_sqrt_kerrSigma_th a (x 1) (x 2) hS) hsS
  convert hd using 1
  field_simp [hsS]
  rw [Real.sq_sqrt (le_of_lt hS)]
  ring

private theorem partialDeriv_kerrCoframe_03_r (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 1 (fun y => kerrCoframeMatrix M a y 0 3) x =
      -a * Real.sin (x 2) ^ 2 * ((x 1 - M) * kerrSigma a (x 1) (x 2) - x 1 * kerrDelta M a (x 1)) /
        (kerrSigma a (x 1) (x 2) * Real.sqrt (kerrSigma a (x 1) (x 2)) *
          Real.sqrt (kerrDelta M a (x 1))) := by
  have hdiff := (kerrCoframe M a).differentiableAt_coframe hx (by norm_num)
    (kerrCoframe_isSmooth M a) 0 3
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < kerrDelta M a (x 1) := hx.2.1
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (kerrDelta M a (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  refine partialDeriv_r_th_one
    (F := fun r θ => -a * Real.sin θ ^ 2 * Real.sqrt (kerrDelta M a r) / Real.sqrt (kerrSigma a r θ))
    hdiff ?_
  have hnum := (hasDerivAt_sqrt_kerrDelta_r M a (x 1) hD).const_mul (-a * Real.sin (x 2) ^ 2)
  have hd := hnum.div (hasDerivAt_sqrt_kerrSigma_r a (x 1) (x 2) hS) hsS
  convert hd using 1
  field_simp [hsS, hsD]
  rw [Real.sq_sqrt (le_of_lt hS), Real.sq_sqrt (le_of_lt hD)]
  ring

private theorem partialDeriv_kerrCoframe_03_th (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 2 (fun y => kerrCoframeMatrix M a y 0 3) x =
      -a * Real.sin (x 2) * Real.cos (x 2) * Real.sqrt (kerrDelta M a (x 1)) *
        (2 * kerrSigma a (x 1) (x 2) + a ^ 2 * Real.sin (x 2) ^ 2) /
        (kerrSigma a (x 1) (x 2) * Real.sqrt (kerrSigma a (x 1) (x 2))) := by
  have hdiff := (kerrCoframe M a).differentiableAt_coframe hx (by norm_num)
    (kerrCoframe_isSmooth M a) 0 3
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  refine partialDeriv_r_th_two
    (F := fun r θ => -a * Real.sin θ ^ 2 * Real.sqrt (kerrDelta M a r) / Real.sqrt (kerrSigma a r θ))
    hdiff ?_
  have hsin2 : HasDerivAt (fun θ => Real.sin θ ^ 2)
      ((2 : ℕ) * Real.sin (x 2) ^ (2 - 1) * Real.cos (x 2)) (x 2) :=
    (Real.hasDerivAt_sin (x 2)).pow 2
  have hnum := (hsin2.const_mul (-a)).mul_const (Real.sqrt (kerrDelta M a (x 1)))
  have hd := hnum.div (hasDerivAt_sqrt_kerrSigma_th a (x 1) (x 2) hS) hsS
  convert hd using 1
  field_simp [hsS]
  rw [Real.sq_sqrt (le_of_lt hS)]
  ring

private theorem partialDeriv_kerrCoframe_11_th (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 2 (fun y => kerrCoframeMatrix M a y 1 1) x =
      -a ^ 2 * Real.cos (x 2) * Real.sin (x 2) /
        (Real.sqrt (kerrSigma a (x 1) (x 2)) * Real.sqrt (kerrDelta M a (x 1))) := by
  have hdiff := (kerrCoframe M a).differentiableAt_coframe hx (by norm_num)
    (kerrCoframe_isSmooth M a) 1 1
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (kerrDelta M a (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx.2.1)
  refine partialDeriv_r_th_two
    (F := fun r θ => Real.sqrt (kerrSigma a r θ) / Real.sqrt (kerrDelta M a r)) hdiff ?_
  have hd := (hasDerivAt_sqrt_kerrSigma_th a (x 1) (x 2) hS).div_const (Real.sqrt (kerrDelta M a (x 1)))
  convert hd using 1
  field_simp [hsS, hsD]

private theorem partialDeriv_kerrCoframe_22_r (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 1 (fun y => kerrCoframeMatrix M a y 2 2) x =
      x 1 / Real.sqrt (kerrSigma a (x 1) (x 2)) := by
  have hdiff := (kerrCoframe M a).differentiableAt_coframe hx (by norm_num)
    (kerrCoframe_isSmooth M a) 2 2
  refine partialDeriv_r_th_one (F := fun r θ => Real.sqrt (kerrSigma a r θ)) hdiff
    (hasDerivAt_sqrt_kerrSigma_r a (x 1) (x 2) hx.1)

private theorem partialDeriv_kerrCoframe_30_r (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 1 (fun y => kerrCoframeMatrix M a y 3 0) x =
      a * x 1 * Real.sin (x 2) /
        (kerrSigma a (x 1) (x 2) * Real.sqrt (kerrSigma a (x 1) (x 2))) := by
  have hdiff := (kerrCoframe M a).differentiableAt_coframe hx (by norm_num)
    (kerrCoframe_isSmooth M a) 3 0
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  refine partialDeriv_r_th_one
    (F := fun r θ => -a * Real.sin θ / Real.sqrt (kerrSigma a r θ)) hdiff ?_
  have hd := (hasDerivAt_const (x 1) (-a * Real.sin (x 2))).div
    (hasDerivAt_sqrt_kerrSigma_r a (x 1) (x 2) hS) hsS
  convert hd using 1
  field_simp [hsS]
  rw [Real.sq_sqrt (le_of_lt hS)]
  ring

private theorem partialDeriv_kerrCoframe_30_th (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 2 (fun y => kerrCoframeMatrix M a y 3 0) x =
      -a * Real.cos (x 2) * (x 1 ^ 2 + a ^ 2) /
        (kerrSigma a (x 1) (x 2) * Real.sqrt (kerrSigma a (x 1) (x 2))) := by
  have hdiff := (kerrCoframe M a).differentiableAt_coframe hx (by norm_num)
    (kerrCoframe_isSmooth M a) 3 0
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsin2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  refine partialDeriv_r_th_two
    (F := fun r θ => -a * Real.sin θ / Real.sqrt (kerrSigma a r θ)) hdiff ?_
  have hnum := (Real.hasDerivAt_sin (x 2)).const_mul (-a)
  have hd := hnum.div (hasDerivAt_sqrt_kerrSigma_th a (x 1) (x 2) hS) hsS
  convert hd using 1
  field_simp [hsS]
  ring_nf
  rw [Real.sq_sqrt (le_of_lt hS), hsin2]
  unfold kerrSigma
  ring

private theorem partialDeriv_kerrCoframe_33_r (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 1 (fun y => kerrCoframeMatrix M a y 3 3) x =
      x 1 * Real.sin (x 2) * (2 * kerrSigma a (x 1) (x 2) - (x 1 ^ 2 + a ^ 2)) /
        (kerrSigma a (x 1) (x 2) * Real.sqrt (kerrSigma a (x 1) (x 2))) := by
  have hdiff := (kerrCoframe M a).differentiableAt_coframe hx (by norm_num)
    (kerrCoframe_isSmooth M a) 3 3
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  refine partialDeriv_r_th_one
    (F := fun r θ => (r ^ 2 + a ^ 2) * Real.sin θ / Real.sqrt (kerrSigma a r θ)) hdiff ?_
  have hnum := ((hasDerivAt_pow 2 (x 1)).add (hasDerivAt_const (x 1) (a ^ 2))).mul_const
    (Real.sin (x 2))
  have hd := hnum.div (hasDerivAt_sqrt_kerrSigma_r a (x 1) (x 2) hS) hsS
  convert hd using 1
  field_simp [hsS]
  rw [Real.sq_sqrt (le_of_lt hS)]
  norm_num
  ring

private theorem partialDeriv_kerrCoframe_33_th (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 2 (fun y => kerrCoframeMatrix M a y 3 3) x =
      (x 1 ^ 2 + a ^ 2) ^ 2 * Real.cos (x 2) /
        (kerrSigma a (x 1) (x 2) * Real.sqrt (kerrSigma a (x 1) (x 2))) := by
  have hdiff := (kerrCoframe M a).differentiableAt_coframe hx (by norm_num)
    (kerrCoframe_isSmooth M a) 3 3
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsin2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  refine partialDeriv_r_th_two
    (F := fun r θ => (r ^ 2 + a ^ 2) * Real.sin θ / Real.sqrt (kerrSigma a r θ)) hdiff ?_
  have hnum := (Real.hasDerivAt_sin (x 2)).const_mul (x 1 ^ 2 + a ^ 2)
  have hd := hnum.div (hasDerivAt_sqrt_kerrSigma_th a (x 1) (x 2) hS) hsS
  convert hd using 1
  field_simp [hsS]
  ring_nf
  rw [Real.sq_sqrt (le_of_lt hS), hsin2]
  unfold kerrSigma
  ring

private theorem partialDeriv_kerrCoframe_zero (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (c ν : Fin 4) :
    partialDeriv 0 (fun y => kerrCoframeMatrix M a y c ν) x = 0 := by
  have hdiff : DifferentiableAt ℝ (fun y => kerrCoframeMatrix M a y c ν) x :=
    (kerrCoframe M a).differentiableAt_coframe hx (by norm_num) (kerrCoframe_isSmooth M a) c ν
  fin_cases c <;> fin_cases ν <;>
    (dsimp only [kerrCoframeMatrix, Matrix.of_apply] at hdiff ⊢)
  · exact partialDeriv_r_th_zero (F := fun r θ => Real.sqrt (kerrDelta M a r) / Real.sqrt (kerrSigma a r θ)) hdiff
  · exact partialDeriv_const 0 0 x
  · exact partialDeriv_const 0 0 x
  · exact partialDeriv_r_th_zero (F := fun r θ => -a * Real.sin θ ^ 2 * Real.sqrt (kerrDelta M a r) / Real.sqrt (kerrSigma a r θ)) hdiff
  · exact partialDeriv_const 0 0 x
  · exact partialDeriv_r_th_zero (F := fun r θ => Real.sqrt (kerrSigma a r θ) / Real.sqrt (kerrDelta M a r)) hdiff
  · exact partialDeriv_const 0 0 x
  · exact partialDeriv_const 0 0 x
  · exact partialDeriv_const 0 0 x
  · exact partialDeriv_const 0 0 x
  · exact partialDeriv_r_th_zero (F := fun r θ => Real.sqrt (kerrSigma a r θ)) hdiff
  · exact partialDeriv_const 0 0 x
  · exact partialDeriv_r_th_zero (F := fun r θ => -a * Real.sin θ / Real.sqrt (kerrSigma a r θ)) hdiff
  · exact partialDeriv_const 0 0 x
  · exact partialDeriv_const 0 0 x
  · exact partialDeriv_r_th_zero (F := fun r θ => (r ^ 2 + a ^ 2) * Real.sin θ / Real.sqrt (kerrSigma a r θ)) hdiff

private theorem partialDeriv_kerrCoframe_three (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (c ν : Fin 4) :
    partialDeriv 3 (fun y => kerrCoframeMatrix M a y c ν) x = 0 := by
  have hdiff : DifferentiableAt ℝ (fun y => kerrCoframeMatrix M a y c ν) x :=
    (kerrCoframe M a).differentiableAt_coframe hx (by norm_num) (kerrCoframe_isSmooth M a) c ν
  fin_cases c <;> fin_cases ν <;>
    (dsimp only [kerrCoframeMatrix, Matrix.of_apply] at hdiff ⊢)
  · exact partialDeriv_r_th_three (F := fun r θ => Real.sqrt (kerrDelta M a r) / Real.sqrt (kerrSigma a r θ)) hdiff
  · exact partialDeriv_const 3 0 x
  · exact partialDeriv_const 3 0 x
  · exact partialDeriv_r_th_three (F := fun r θ => -a * Real.sin θ ^ 2 * Real.sqrt (kerrDelta M a r) / Real.sqrt (kerrSigma a r θ)) hdiff
  · exact partialDeriv_const 3 0 x
  · exact partialDeriv_r_th_three (F := fun r θ => Real.sqrt (kerrSigma a r θ) / Real.sqrt (kerrDelta M a r)) hdiff
  · exact partialDeriv_const 3 0 x
  · exact partialDeriv_const 3 0 x
  · exact partialDeriv_const 3 0 x
  · exact partialDeriv_const 3 0 x
  · exact partialDeriv_r_th_three (F := fun r θ => Real.sqrt (kerrSigma a r θ)) hdiff
  · exact partialDeriv_const 3 0 x
  · exact partialDeriv_r_th_three (F := fun r θ => -a * Real.sin θ / Real.sqrt (kerrSigma a r θ)) hdiff
  · exact partialDeriv_const 3 0 x
  · exact partialDeriv_const 3 0 x
  · exact partialDeriv_r_th_three (F := fun r θ => (r ^ 2 + a ^ 2) * Real.sin θ / Real.sqrt (kerrSigma a r θ)) hdiff

private theorem fin4_mk_0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
private theorem fin4_mk_1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
private theorem fin4_mk_2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
private theorem fin4_mk_3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl

private theorem kerrSpinConn_cartan_first_0 (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (μ ν : Fin 4) (hμν : μ < ν) :
    partialDeriv μ (fun y => kerrCoframeMatrix M a y 0 ν) x -
      partialDeriv ν (fun y => kerrCoframeMatrix M a y 0 μ) x +
      ∑ b : Fin 4,
        (kerrSpinConn M a 0 b μ x * kerrCoframeMatrix M a x b ν -
         kerrSpinConn M a 0 b ν x * kerrCoframeMatrix M a x b μ) = 0 := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < kerrDelta M a (x 1) := hx.2.1
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (kerrDelta M a (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  have hsin2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  fin_cases μ <;> fin_cases ν <;> try (exfalso; revert hμν; decide)
  all_goals dsimp only; simp only [fin4_mk_0, fin4_mk_1, fin4_mk_2, fin4_mk_3]
  · -- (0, 1)
    rw [partialDeriv_kerrCoframe_zero M a hx 0 1, partialDeriv_kerrCoframe_00_r M a hx]
    simp only [Fin.sum_univ_four, kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hS), hsin2]
    unfold kerrSigma kerrDelta
    ring
  · -- (0, 2)
    rw [partialDeriv_kerrCoframe_zero M a hx 0 2, partialDeriv_kerrCoframe_00_th M a hx]
    simp only [Fin.sum_univ_four, kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply]
    field_simp [hS_ne, hsS, hsD]
    ring
  · -- (0, 3)
    rw [partialDeriv_kerrCoframe_zero M a hx 0 3, partialDeriv_kerrCoframe_three M a hx 0 0]
    simp [Fin.sum_univ_four, kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply]
  · -- (1, 2)
    simp [Fin.sum_univ_four, kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply]
  · -- (1, 3)
    rw [partialDeriv_kerrCoframe_03_r M a hx, partialDeriv_kerrCoframe_three M a hx 0 1]
    simp only [Fin.sum_univ_four, kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hS)]
    unfold kerrSigma kerrDelta
    ring
  · -- (2, 3)
    rw [partialDeriv_kerrCoframe_03_th M a hx, partialDeriv_kerrCoframe_three M a hx 0 2]
    simp only [Fin.sum_univ_four, kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hS)]
    unfold kerrSigma
    rw [show Real.sin (x 2) ^ 3 = Real.sin (x 2) * Real.sin (x 2) ^ 2 by ring, hsin2]
    ring

private theorem kerrSpinConn_cartan_first_1 (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (μ ν : Fin 4) (hμν : μ < ν) :
    partialDeriv μ (fun y => kerrCoframeMatrix M a y 1 ν) x -
      partialDeriv ν (fun y => kerrCoframeMatrix M a y 1 μ) x +
      ∑ b : Fin 4,
        (kerrSpinConn M a 1 b μ x * kerrCoframeMatrix M a x b ν -
         kerrSpinConn M a 1 b ν x * kerrCoframeMatrix M a x b μ) = 0 := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < kerrDelta M a (x 1) := hx.2.1
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (kerrDelta M a (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  fin_cases μ <;> fin_cases ν <;> try (exfalso; revert hμν; decide)
  all_goals dsimp only; simp only [fin4_mk_0, fin4_mk_1, fin4_mk_2, fin4_mk_3]
  · -- (0, 1)
    rw [partialDeriv_kerrCoframe_zero M a hx 1 1]
    simp [Fin.sum_univ_four, kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply]
  · -- (0, 2)
    simp [Fin.sum_univ_four, kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply]
  · -- (0, 3)
    simp only [Fin.sum_univ_four, kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply,
      partialDeriv_const, sub_self, zero_add]
    field_simp [hS_ne, hsS, hsD]
    ring
  · -- (1, 2)
    rw [partialDeriv_kerrCoframe_11_th M a hx]
    simp only [Fin.sum_univ_four, kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply,
      partialDeriv_const, zero_sub]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hS)]
    ring
  · -- (1, 3)
    rw [partialDeriv_kerrCoframe_three M a hx 1 1]
    simp [Fin.sum_univ_four, kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply]
  · -- (2, 3)
    simp [Fin.sum_univ_four, kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply]

private theorem kerrSpinConn_cartan_first_2 (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (μ ν : Fin 4) (hμν : μ < ν) :
    partialDeriv μ (fun y => kerrCoframeMatrix M a y 2 ν) x -
      partialDeriv ν (fun y => kerrCoframeMatrix M a y 2 μ) x +
      ∑ b : Fin 4,
        (kerrSpinConn M a 2 b μ x * kerrCoframeMatrix M a x b ν -
         kerrSpinConn M a 2 b ν x * kerrCoframeMatrix M a x b μ) = 0 := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < kerrDelta M a (x 1) := hx.2.1
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (kerrDelta M a (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  have hsin2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  fin_cases μ <;> fin_cases ν <;> try (exfalso; revert hμν; decide)
  all_goals dsimp only; simp only [fin4_mk_0, fin4_mk_1, fin4_mk_2, fin4_mk_3]
  · -- (0, 1)
    simp [Fin.sum_univ_four, kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply]
  · -- (0, 2)
    rw [partialDeriv_kerrCoframe_zero M a hx 2 2]
    simp [Fin.sum_univ_four, kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply]
  · -- (0, 3)
    simp only [Fin.sum_univ_four, kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply,
      partialDeriv_const, sub_self, zero_add]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hD)]
    unfold kerrSigma kerrDelta
    rw [show Real.sin (x 2) ^ 3 = Real.sin (x 2) * Real.sin (x 2) ^ 2 by ring, hsin2]
    ring
  · -- (1, 2)
    rw [partialDeriv_kerrCoframe_22_r M a hx]
    simp only [Fin.sum_univ_four, kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply,
      partialDeriv_const, sub_zero]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hS)]
    ring
  · -- (1, 3)
    simp [Fin.sum_univ_four, kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply]
  · -- (2, 3)
    rw [partialDeriv_kerrCoframe_three M a hx 2 2]
    simp [Fin.sum_univ_four, kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply]

private theorem kerrSpinConn_cartan_first_3 (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (μ ν : Fin 4) (hμν : μ < ν) :
    partialDeriv μ (fun y => kerrCoframeMatrix M a y 3 ν) x -
      partialDeriv ν (fun y => kerrCoframeMatrix M a y 3 μ) x +
      ∑ b : Fin 4,
        (kerrSpinConn M a 3 b μ x * kerrCoframeMatrix M a x b ν -
         kerrSpinConn M a 3 b ν x * kerrCoframeMatrix M a x b μ) = 0 := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < kerrDelta M a (x 1) := hx.2.1
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (kerrDelta M a (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  have hsin2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  fin_cases μ <;> fin_cases ν <;> try (exfalso; revert hμν; decide)
  all_goals dsimp only; simp only [fin4_mk_0, fin4_mk_1, fin4_mk_2, fin4_mk_3]
  · -- (0, 1)
    rw [partialDeriv_kerrCoframe_zero M a hx 3 1, partialDeriv_kerrCoframe_30_r M a hx]
    simp only [Fin.sum_univ_four, kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply]
    field_simp [hS_ne, hsS, hsD]
    ring
  · -- (0, 2)
    rw [partialDeriv_kerrCoframe_zero M a hx 3 2, partialDeriv_kerrCoframe_30_th M a hx]
    simp only [Fin.sum_univ_four, kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hS), Real.sq_sqrt (le_of_lt hD)]
    unfold kerrSigma kerrDelta
    ring
  · -- (0, 3)
    rw [partialDeriv_kerrCoframe_zero M a hx 3 3, partialDeriv_kerrCoframe_three M a hx 3 0]
    simp [Fin.sum_univ_four, kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply]
  · -- (1, 2)
    simp only [Fin.sum_univ_four, kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply,
      partialDeriv_const, sub_self, zero_add]
    field_simp [hS_ne, hsS, hsD]
    ring
  · -- (1, 3)
    rw [partialDeriv_kerrCoframe_33_r M a hx, partialDeriv_kerrCoframe_three M a hx 3 1]
    simp only [Fin.sum_univ_four, kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hS)]
    unfold kerrSigma
    rw [show Real.sin (x 2) ^ 3 = Real.sin (x 2) * Real.sin (x 2) ^ 2 by ring, hsin2]
    ring
  · -- (2, 3)
    rw [partialDeriv_kerrCoframe_33_th M a hx, partialDeriv_kerrCoframe_three M a hx 3 2]
    simp only [Fin.sum_univ_four, kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hS), Real.sq_sqrt (le_of_lt hD), hsin2]
    unfold kerrSigma kerrDelta
    ring

/-- Cartan's First Structure Equation (zero torsion) for the Carter spin connection on
`kerrDomain M a`. -/
theorem kerrSpinConn_cartan_first_structure (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (c μ ν : Fin 4) :
    partialDeriv μ (fun y => (kerrCoframe M a).coframe y c ν) x -
      partialDeriv ν (fun y => (kerrCoframe M a).coframe y c μ) x +
      ∑ b : Fin 4,
        (kerrSpinConn M a c b μ x * (kerrCoframe M a).coframe x b ν -
         kerrSpinConn M a c b ν x * (kerrCoframe M a).coframe x b μ) = 0 := by
  dsimp only [kerrCoframe]
  suffices hlt : ∀ c μ ν : Fin 4, μ < ν →
      partialDeriv μ (fun y => kerrCoframeMatrix M a y c ν) x -
        partialDeriv ν (fun y => kerrCoframeMatrix M a y c μ) x +
        ∑ b : Fin 4,
          (kerrSpinConn M a c b μ x * kerrCoframeMatrix M a x b ν -
           kerrSpinConn M a c b ν x * kerrCoframeMatrix M a x b μ) = 0 by
    rcases lt_trichotomy μ ν with h | rfl | h
    · exact hlt c μ ν h
    · simp
    · have h' := hlt c ν μ h
      have hsum : ∑ b : Fin 4,
          (kerrSpinConn M a c b μ x * kerrCoframeMatrix M a x b ν -
           kerrSpinConn M a c b ν x * kerrCoframeMatrix M a x b μ) =
        - ∑ b : Fin 4,
          (kerrSpinConn M a c b ν x * kerrCoframeMatrix M a x b μ -
           kerrSpinConn M a c b μ x * kerrCoframeMatrix M a x b ν) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hsum]
      linarith
  intro c μ ν hμν
  fin_cases c
  · exact kerrSpinConn_cartan_first_0 M a hx μ ν hμν
  · exact kerrSpinConn_cartan_first_1 M a hx μ ν hμν
  · exact kerrSpinConn_cartan_first_2 M a hx μ ν hμν
  · exact kerrSpinConn_cartan_first_3 M a hx μ ν hμν

/-- Identification of the Levi-Civita spin connection `(kerrCoframe M a).connForm` with the
explicit Carter spin connection `kerrSpinConn M a` on `kerrDomain M a`. -/
theorem kerr_connForm_eq (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (c d μ : Fin 4) :
    (kerrCoframe M a).connForm c d μ x = kerrSpinConn M a c d μ x := by
  have he1 : (kerrCoframe M a).IsSmooth 1 := (kerrCoframe_isSmooth M a).of_le (by norm_num)
  exact ((kerrCoframe M a).connForm_unique hx he1
    (fun c d μ => kerrSpinConn M a c d μ x)
    (kerrSpinConn_metric_compat M a x)
    (kerrSpinConn_cartan_first_structure M a hx) c d μ).symm

end PseudoRiemannian
