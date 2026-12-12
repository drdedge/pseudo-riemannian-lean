import PseudoRiemannian.Solutions.KerrTetrad

/-!
# Kerr–Newman spacetime: Boyer–Lindquist chart, Carter coframe and metric

The Kerr–Newman metric with mass `M`, spin parameter `a` and charge `Q` (Gaussian units,
`G = c = 1`) in Boyer–Lindquist coordinates `x = (t, r, θ, φ)`, built from the Carter orthonormal
coframe exactly as `kerrMetric` in `KerrTetrad.lean`, with the horizon function
`Δ = r² - 2 M r + a² + Q²` in place of `r² - 2 M r + a²`. `Σ = r² + a² cos²θ` is `kerrSigma`.

## Contents
* `knDelta`, `knDomain` (`Σ > 0`, `Δ > 0`, `sin θ ≠ 0`), `knCoframeMatrix`, `knMetric`,
  `knCoframe : OrthonormalCoframe 3 (knMetric M a Q) (-1)`.
* Boyer–Lindquist components `knMetric_val_00`, `_03`, `_11`, `_22`, `_33`.
* `knCoframe_isSmooth`: the coframe is `C²` on `knDomain M a Q`.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-- The Kerr–Newman horizon function `Δ(r) = r² - 2 M r + a² + Q²`. -/
def knDelta (M a Q r : ℝ) : ℝ :=
  r ^ 2 - 2 * M * r + a ^ 2 + Q ^ 2

/-- The Boyer–Lindquist domain of the real Carter coframe. The condition `Δ > 0`
includes both the exterior and the region inside the inner horizon for subextremal
Kerr. We also exclude the ring `Σ = 0` and polar axis `sin θ = 0`. -/
def knDomain (M a Q : ℝ) : Set (Fin 4 → ℝ) :=
  {x : Fin 4 → ℝ | 0 < kerrSigma a (x 1) (x 2) ∧ 0 < knDelta M a Q (x 1) ∧ Real.sin (x 2) ≠ 0}

/-- `knDomain M a Q` is an open subset of `Fin 4 → ℝ`. -/
theorem isOpen_knDomain (M a Q : ℝ) : IsOpen (knDomain M a Q) := by
  have h1 : Continuous (fun x : Fin 4 → ℝ => x 1) := continuous_apply 1
  have h2 : Continuous (fun x : Fin 4 → ℝ => x 2) := continuous_apply 2
  have hcos : Continuous Real.cos := (Real.contDiff_cos (n := 0)).continuous
  have hsin : Continuous Real.sin := (Real.contDiff_sin (n := 0)).continuous
  have hSigma : Continuous (fun x : Fin 4 → ℝ => kerrSigma a (x 1) (x 2)) :=
    (h1.pow 2).add (continuous_const.mul ((hcos.comp h2).pow 2))
  have hDelta : Continuous (fun x : Fin 4 → ℝ => knDelta M a Q (x 1)) :=
    (((h1.pow 2).sub (continuous_const.mul h1)).add continuous_const).add continuous_const
  have hSin : Continuous (fun x : Fin 4 → ℝ => Real.sin (x 2)) := hsin.comp h2
  exact (isOpen_lt (continuous_const (y := (0 : ℝ))) hSigma).inter
    ((isOpen_lt (continuous_const (y := (0 : ℝ))) hDelta).inter
      ((isClosed_singleton (x := (0 : ℝ))).isOpen_compl.preimage hSin))

/-- The Carter orthonormal coframe matrix `e^c_μ(x)` for Kerr–Newman spacetime in Boyer–Lindquist
coordinates `x = (t, r, θ, φ)`:
* `e^0 = (√Δ / √Σ) (dt - a sin²θ dφ)`
* `e^1 = (√Σ / √Δ) dr`
* `e^2 = √Σ dθ`
* `e^3 = (sin θ / √Σ) (-a dt + (r² + a²) dφ)`. -/
noncomputable def knCoframeMatrix (M a Q : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let θ := x 2
  let sS := Real.sqrt (kerrSigma a r θ)
  let sD := Real.sqrt (knDelta M a Q r)
  Matrix.of fun c μ =>
    match c, μ with
    | 0, 0 => sD / sS
    | 0, 3 => -a * Real.sin θ ^ 2 * sD / sS
    | 1, 1 => sS / sD
    | 2, 2 => sS
    | 3, 0 => -a * Real.sin θ / sS
    | 3, 3 => (r ^ 2 + a ^ 2) * Real.sin θ / sS
    | _, _ => 0

/-- Determinant of the Carter coframe matrix on `knDomain M a Q`:
`det(e(x)) = Σ(r, θ) * sin θ`. -/
theorem knCoframeMatrix_det (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    (knCoframeMatrix M a Q x).det = kerrSigma a (x 1) (x 2) * Real.sin (x 2) := by
  have hS_pos : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD_pos : 0 < knDelta M a Q (x 1) := hx.2.1
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS_pos)
  have hsD : Real.sqrt (knDelta M a Q (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD_pos)
  have hsin2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove, knCoframeMatrix, Matrix.of_apply]
  norm_num
  field_simp [hsS, hsD]
  ring_nf
  unfold kerrSigma
  rw [show Real.sin (x 2) ^ 3 = Real.sin (x 2) * Real.sin (x 2) ^ 2 by ring, hsin2]
  ring

/-- Non-degeneracy of the Carter coframe matrix on `knDomain M a Q`. -/
theorem knCoframeMatrix_det_ne_zero (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    (knCoframeMatrix M a Q x).det ≠ 0 := by
  rw [knCoframeMatrix_det M a Q hx]
  exact mul_ne_zero (ne_of_gt hx.1) hx.2.2

/-- The 4D Lorentzian Kerr–Newman metric `g = eᵀ η e` in Boyer–Lindquist coordinates `(t, r, θ, φ)`. -/
noncomputable def knMetric (M a Q : ℝ) : MetricField 4 where
  domain := knDomain M a Q
  isOpen_domain := isOpen_knDomain M a Q
  val x := Matrix.of fun μ ν =>
    ∑ c : Fin 4, sigDiag 3 (-1) c *
      knCoframeMatrix M a Q x c μ * knCoframeMatrix M a Q x c ν
  symm x _ := by
    ext μ ν
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun c _ => by ring
  det_ne_zero x hx := by
    have hmat : Matrix.of (fun μ ν : Fin 4 =>
        ∑ c : Fin 4, sigDiag 3 (-1) c *
          knCoframeMatrix M a Q x c μ * knCoframeMatrix M a Q x c ν) =
        (knCoframeMatrix M a Q x)ᵀ * etaMatrix 3 (-1) * knCoframeMatrix M a Q x := by
      ext μ ν
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, etaMatrix,
        Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul]
      have : ∑ b : Fin 4,
          knCoframeMatrix M a Q x b μ * (if b = c then sigDiag 3 (-1) b else 0) *
            knCoframeMatrix M a Q x c ν =
          knCoframeMatrix M a Q x c μ * sigDiag 3 (-1) c * knCoframeMatrix M a Q x c ν := by
        simp
      rw [this]
      ring
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have heta : (etaMatrix 3 (-1)).det ≠ 0 := by
      simp [etaMatrix, Matrix.det_diagonal, Fin.prod_univ_succ]
    have he : (knCoframeMatrix M a Q x).det ≠ 0 := knCoframeMatrix_det_ne_zero M a Q hx
    exact mul_ne_zero (mul_ne_zero he heta) he

/-- The Carter orthonormal coframe `OrthonormalCoframe 3 (knMetric M a Q) (-1)` for Kerr–Newman spacetime. -/
noncomputable def knCoframe (M a Q : ℝ) : OrthonormalCoframe 3 (knMetric M a Q) (-1) where
  hs := by norm_num
  coframe := knCoframeMatrix M a Q
  det_ne_zero := fun _ hx => knCoframeMatrix_det_ne_zero M a Q hx
  metric_eq := fun _ _ _ _ => rfl

/-- Explicit Boyer–Lindquist off-diagonal frame-dragging component derived from the Carter coframe:
`g_{tφ} = -a (2 M r - Q²) sin²θ / Σ`. -/
theorem knMetric_val_03 (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    (knMetric M a Q).val x 0 3 =
      -a * (2 * M * x 1 - Q ^ 2) * Real.sin (x 2) ^ 2 / kerrSigma a (x 1) (x 2) := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < knDelta M a Q (x 1) := hx.2.1
  simp only [knMetric, Matrix.of_apply, Fin.sum_univ_four, knCoframeMatrix]
  have hs0 : sigDiag 3 (-1) 0 = -1 := rfl
  have hs1 : sigDiag 3 (-1) 1 = 1 := rfl
  have hs2 : sigDiag 3 (-1) 2 = 1 := rfl
  have hs3 : sigDiag 3 (-1) 3 = 1 := rfl
  rw [hs0, hs1, hs2, hs3]
  have hsqS : Real.sqrt (kerrSigma a (x 1) (x 2)) ^ 2 = kerrSigma a (x 1) (x 2) :=
    Real.sq_sqrt hS.le
  have hsqD : Real.sqrt (knDelta M a Q (x 1)) ^ 2 = knDelta M a Q (x 1) :=
    Real.sq_sqrt hD.le
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  field_simp [hsS, hS_ne]
  rw [hsqS, hsqD, knDelta]
  ring

/-- Explicit Boyer–Lindquist `g_{tt}` component: `g_{tt} = -(1 - (2 M r - Q²) / Σ)`. -/
theorem knMetric_val_00 (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    (knMetric M a Q).val x 0 0 =
      -(1 - (2 * M * x 1 - Q ^ 2) / kerrSigma a (x 1) (x 2)) := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < knDelta M a Q (x 1) := hx.2.1
  simp only [knMetric, Matrix.of_apply, Fin.sum_univ_four, knCoframeMatrix]
  have hs0 : sigDiag 3 (-1) 0 = -1 := rfl
  have hs1 : sigDiag 3 (-1) 1 = 1 := rfl
  have hs2 : sigDiag 3 (-1) 2 = 1 := rfl
  have hs3 : sigDiag 3 (-1) 3 = 1 := rfl
  rw [hs0, hs1, hs2, hs3]
  have hsqS : Real.sqrt (kerrSigma a (x 1) (x 2)) ^ 2 = kerrSigma a (x 1) (x 2) :=
    Real.sq_sqrt hS.le
  have hsqD : Real.sqrt (knDelta M a Q (x 1)) ^ 2 = knDelta M a Q (x 1) :=
    Real.sq_sqrt hD.le
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  have hsin : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  field_simp [hsS, hS_ne]
  rw [hsqS, hsqD, hsin, kerrSigma, knDelta]
  ring

/-- Explicit Boyer–Lindquist `g_{rr}` component: `g_{rr} = Σ / Δ`. -/
theorem knMetric_val_11 (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    (knMetric M a Q).val x 1 1 =
      kerrSigma a (x 1) (x 2) / knDelta M a Q (x 1) := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < knDelta M a Q (x 1) := hx.2.1
  simp only [knMetric, Matrix.of_apply, Fin.sum_univ_four, knCoframeMatrix]
  have hs0 : sigDiag 3 (-1) 0 = -1 := rfl
  have hs1 : sigDiag 3 (-1) 1 = 1 := rfl
  have hs2 : sigDiag 3 (-1) 2 = 1 := rfl
  have hs3 : sigDiag 3 (-1) 3 = 1 := rfl
  rw [hs0, hs1, hs2, hs3]
  have hsqS : Real.sqrt (kerrSigma a (x 1) (x 2)) ^ 2 = kerrSigma a (x 1) (x 2) :=
    Real.sq_sqrt hS.le
  have hsqD : Real.sqrt (knDelta M a Q (x 1)) ^ 2 = knDelta M a Q (x 1) :=
    Real.sq_sqrt hD.le
  have hsD : Real.sqrt (knDelta M a Q (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  have hD_ne : knDelta M a Q (x 1) ≠ 0 := ne_of_gt hD
  field_simp [hsD, hD_ne]
  rw [hsqS, hsqD]
  ring

/-- Explicit Boyer–Lindquist `g_{θθ}` component: `g_{θθ} = Σ`. -/
theorem knMetric_val_22 (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    (knMetric M a Q).val x 2 2 = kerrSigma a (x 1) (x 2) := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  simp only [knMetric, Matrix.of_apply, Fin.sum_univ_four, knCoframeMatrix]
  have hs0 : sigDiag 3 (-1) 0 = -1 := rfl
  have hs1 : sigDiag 3 (-1) 1 = 1 := rfl
  have hs2 : sigDiag 3 (-1) 2 = 1 := rfl
  have hs3 : sigDiag 3 (-1) 3 = 1 := rfl
  rw [hs0, hs1, hs2, hs3]
  simp only [mul_zero, add_zero, zero_add, one_mul]
  exact Real.mul_self_sqrt hS.le

/-- Explicit Boyer–Lindquist `g_{φφ}` component:
`g_{φφ} = ((r² + a²)² - Δ a² sin²θ) sin²θ / Σ`. -/
theorem knMetric_val_33 (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    (knMetric M a Q).val x 3 3 =
      (((x 1) ^ 2 + a ^ 2) ^ 2 - knDelta M a Q (x 1) * a ^ 2 * Real.sin (x 2) ^ 2) *
        Real.sin (x 2) ^ 2 / kerrSigma a (x 1) (x 2) := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < knDelta M a Q (x 1) := hx.2.1
  simp only [knMetric, Matrix.of_apply, Fin.sum_univ_four, knCoframeMatrix]
  have hs0 : sigDiag 3 (-1) 0 = -1 := rfl
  have hs1 : sigDiag 3 (-1) 1 = 1 := rfl
  have hs2 : sigDiag 3 (-1) 2 = 1 := rfl
  have hs3 : sigDiag 3 (-1) 3 = 1 := rfl
  rw [hs0, hs1, hs2, hs3]
  have hsqS : Real.sqrt (kerrSigma a (x 1) (x 2)) ^ 2 = kerrSigma a (x 1) (x 2) :=
    Real.sq_sqrt hS.le
  have hsqD : Real.sqrt (knDelta M a Q (x 1)) ^ 2 = knDelta M a Q (x 1) :=
    Real.sq_sqrt hD.le
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  field_simp [hsS, hS_ne]
  rw [hsqS, hsqD]
  ring

/-- Smoothness (`C^2`) of `√Σ` on `knDomain M a Q`. -/
theorem contDiffOn_sqrt_knSigma (M a Q : ℝ) :
    ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => Real.sqrt (kerrSigma a (x 1) (x 2))) (knDomain M a Q) := by
  have h1 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => x 1) (knDomain M a Q) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (1 : Fin 4)).contDiff.contDiffOn
  have h2 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => x 2) (knDomain M a Q) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (2 : Fin 4)).contDiff.contDiffOn
  have hS : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => kerrSigma a (x 1) (x 2)) (knDomain M a Q) :=
    (h1.pow 2).add (contDiffOn_const.mul ((Real.contDiff_cos.comp_contDiffOn h2).pow 2))
  exact hS.sqrt (fun _ hx => ne_of_gt hx.1)

/-- Smoothness (`C^2`) of `√Δ` on `knDomain M a Q`. -/
theorem contDiffOn_sqrt_knDelta (M a Q : ℝ) :
    ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => Real.sqrt (knDelta M a Q (x 1))) (knDomain M a Q) := by
  have h1 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => x 1) (knDomain M a Q) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (1 : Fin 4)).contDiff.contDiffOn
  have hD : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => knDelta M a Q (x 1)) (knDomain M a Q) :=
    (((h1.pow 2).sub (contDiffOn_const.mul h1)).add contDiffOn_const).add contDiffOn_const
  exact hD.sqrt (fun _ hx => ne_of_gt hx.2.1)

/-- The Carter orthonormal coframe is `C^2` on `knDomain M a Q`. -/
theorem knCoframe_isSmooth (M a Q : ℝ) : (knCoframe M a Q).IsSmooth 2 := by
  have h1 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => x 1) (knDomain M a Q) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (1 : Fin 4)).contDiff.contDiffOn
  have h2 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => x 2) (knDomain M a Q) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (2 : Fin 4)).contDiff.contDiffOn
  have hsin : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => Real.sin (x 2)) (knDomain M a Q) :=
    Real.contDiff_sin.comp_contDiffOn h2
  have hsS := contDiffOn_sqrt_knSigma M a Q
  have hsD := contDiffOn_sqrt_knDelta M a Q
  have hsS_ne : ∀ x ∈ knDomain M a Q, Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 :=
    fun _ hx => ne_of_gt (Real.sqrt_pos.mpr hx.1)
  have hsD_ne : ∀ x ∈ knDomain M a Q, Real.sqrt (knDelta M a Q (x 1)) ≠ 0 :=
    fun _ hx => ne_of_gt (Real.sqrt_pos.mpr hx.2.1)
  intro c μ
  change ContDiffOn ℝ 2 (fun x => knCoframeMatrix M a Q x c μ) (knDomain M a Q)
  fin_cases c <;> fin_cases μ <;> simp only [knCoframeMatrix, Matrix.of_apply]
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

/-! ## Uncharged limit -/

/-- At `Q = 0` the Kerr–Newman horizon function is the Kerr one. -/
theorem knDelta_charge_zero (M a r : ℝ) : knDelta M a 0 r = kerrDelta M a r := by
  unfold knDelta kerrDelta
  ring

/-- At `Q = 0` the Kerr–Newman chart is the Kerr chart. -/
theorem knDomain_charge_zero (M a : ℝ) : knDomain M a 0 = kerrDomain M a := by
  ext x
  simp [knDomain, kerrDomain, knDelta_charge_zero]

/-- At `Q = 0` the Kerr–Newman Carter coframe is the Kerr Carter coframe. -/
theorem knCoframeMatrix_charge_zero (M a : ℝ) :
    knCoframeMatrix M a 0 = kerrCoframeMatrix M a := by
  funext x
  ext c μ
  fin_cases c <;> fin_cases μ <;> simp [knCoframeMatrix, kerrCoframeMatrix, knDelta_charge_zero]

/-- **Kerr–Newman → Kerr**: the uncharged Kerr–Newman metric is the Kerr metric. -/
theorem knMetric_charge_zero (M a : ℝ) : knMetric M a 0 = kerrMetric M a := by
  refine MetricField.ext (knDomain_charge_zero M a) ?_
  funext x
  simp only [knMetric, kerrMetric, knCoframeMatrix_charge_zero]

end PseudoRiemannian
