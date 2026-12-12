import PseudoRiemannian.Solutions.KerrNewmanMetric

/-!
# Kerr–Newman spacetime: Carter spin connection

The Levi-Civita spin connection of the Kerr–Newman Carter coframe `knCoframe M a Q`
(`KerrNewmanMetric.lean`), identified via Cartan's uniqueness theorem
(`OrthonormalCoframe.connForm_unique`), exactly as for Kerr in `KerrTetrad.lean`.
Relative to Kerr, the entries containing `M` acquire charge terms: `2 M r` becomes
`2 M r - Q²` and `M (r² - a² cos²θ)` becomes `M (r² - a² cos²θ) - Q² r`.

## Contents
* `knSpinConn`, `knSpinConn_metric_compat`.
* `hasDerivAt_knDelta_r`, `hasDerivAt_sqrt_knDelta_r`.
* `knSpinConn_cartan_first_structure`, `kn_connForm_eq`.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-! ## Explicit Carter Spin Connection and Cartan's First Structure Equation -/

/-- The explicit Levi-Civita spin connection 1-form `ω^c_{dμ}(x)` in the Carter orthonormal
coframe for Kerr–Newman spacetime. -/
noncomputable def knSpinConn (M a Q : ℝ) (c d μ : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  let r := x 1
  let θ := x 2
  let s := Real.sin θ
  let co := Real.cos θ
  let S := kerrSigma a r θ
  let sD := Real.sqrt (knDelta M a Q r)
  match c, d, μ with
  | 0, 1, 0 => (M * (r ^ 2 - a ^ 2 * co ^ 2) - Q ^ 2 * r) / S ^ 2
  | 1, 0, 0 => (M * (r ^ 2 - a ^ 2 * co ^ 2) - Q ^ 2 * r) / S ^ 2
  | 0, 1, 3 => -a * s ^ 2 * (r * S + M * (r ^ 2 - a ^ 2 * co ^ 2) - Q ^ 2 * r) / S ^ 2
  | 1, 0, 3 => -a * s ^ 2 * (r * S + M * (r ^ 2 - a ^ 2 * co ^ 2) - Q ^ 2 * r) / S ^ 2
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
  | 2, 3, 0 => a * (2 * M * r - Q ^ 2) * co / S ^ 2
  | 3, 2, 0 => -(a * (2 * M * r - Q ^ 2) * co / S ^ 2)
  | 2, 3, 3 => -co * ((r ^ 2 + a ^ 2) * S + (2 * M * r - Q ^ 2) * a ^ 2 * s ^ 2) / S ^ 2
  | 3, 2, 3 => co * ((r ^ 2 + a ^ 2) * S + (2 * M * r - Q ^ 2) * a ^ 2 * s ^ 2) / S ^ 2
  | _, _, _ => 0

/-- Metric compatibility of `knSpinConn`:
`η_c ω^c_{dμ} + η_d ω^d_{cμ} = 0`. -/
theorem knSpinConn_metric_compat (M a Q : ℝ) (x : Fin 4 → ℝ) (c d μ : Fin 4) :
    sigDiag 3 (-1) c * knSpinConn M a Q c d μ x +
      sigDiag 3 (-1) d * knSpinConn M a Q d c μ x = 0 := by
  have hs0 : sigDiag 3 (-1) 0 = -1 := rfl
  have hs1 : sigDiag 3 (-1) 1 = 1 := rfl
  have hs2 : sigDiag 3 (-1) 2 = 1 := rfl
  have hs3 : sigDiag 3 (-1) 3 = 1 := rfl
  fin_cases c <;> fin_cases d <;> fin_cases μ <;>
    simp [knSpinConn, hs0, hs1, hs2, hs3] <;> ring

/-! ### 1-Variable `HasDerivAt` Building Blocks for `Δ = knDelta` -/

theorem hasDerivAt_knDelta_r (M a Q r : ℝ) :
    HasDerivAt (fun r' => knDelta M a Q r') (2 * (r - M)) r := by
  unfold knDelta
  have h1 : HasDerivAt (fun r' : ℝ => r' ^ 2) ((2 : ℕ) * r ^ (2 - 1)) r := hasDerivAt_pow 2 r
  have h2 : HasDerivAt (fun r' : ℝ => 2 * M * r') (2 * M * 1) r := (hasDerivAt_id r).const_mul (2 * M)
  have h := ((h1.sub h2).add (hasDerivAt_const r (a ^ 2))).add (hasDerivAt_const r (Q ^ 2))
  convert h using 1
  norm_num
  ring

theorem hasDerivAt_sqrt_knDelta_r (M a Q r : ℝ) (hD : 0 < knDelta M a Q r) :
    HasDerivAt (fun r' => Real.sqrt (knDelta M a Q r'))
      ((r - M) / Real.sqrt (knDelta M a Q r)) r := by
  have h := (hasDerivAt_knDelta_r M a Q r).sqrt (ne_of_gt hD)
  convert h using 1
  ring
/-! ### Partial Derivatives of the 6 Nonzero Carter Coframe Components -/

private theorem partialDeriv_knCoframe_00_r (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 1 (fun y => knCoframeMatrix M a Q y 0 0) x =
      ((x 1 - M) * kerrSigma a (x 1) (x 2) - x 1 * knDelta M a Q (x 1)) /
        (kerrSigma a (x 1) (x 2) * Real.sqrt (kerrSigma a (x 1) (x 2)) *
          Real.sqrt (knDelta M a Q (x 1))) := by
  have hdiff := (knCoframe M a Q).differentiableAt_coframe hx (by norm_num)
    (knCoframe_isSmooth M a Q) 0 0
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < knDelta M a Q (x 1) := hx.2.1
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (knDelta M a Q (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  refine partialDeriv_r_th_one (F := fun r θ => Real.sqrt (knDelta M a Q r) / Real.sqrt (kerrSigma a r θ))
    hdiff ?_
  have hd := (hasDerivAt_sqrt_knDelta_r M a Q (x 1) hD).div
    (hasDerivAt_sqrt_kerrSigma_r a (x 1) (x 2) hS) hsS
  convert hd using 1
  field_simp [hsS, hsD]
  rw [Real.sq_sqrt (le_of_lt hS), Real.sq_sqrt (le_of_lt hD)]
  ring

private theorem partialDeriv_knCoframe_00_th (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 2 (fun y => knCoframeMatrix M a Q y 0 0) x =
      a ^ 2 * Real.cos (x 2) * Real.sin (x 2) * Real.sqrt (knDelta M a Q (x 1)) /
        (kerrSigma a (x 1) (x 2) * Real.sqrt (kerrSigma a (x 1) (x 2))) := by
  have hdiff := (knCoframe M a Q).differentiableAt_coframe hx (by norm_num)
    (knCoframe_isSmooth M a Q) 0 0
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  refine partialDeriv_r_th_two (F := fun r θ => Real.sqrt (knDelta M a Q r) / Real.sqrt (kerrSigma a r θ))
    hdiff ?_
  have hd := (hasDerivAt_const (x 2) (Real.sqrt (knDelta M a Q (x 1)))).div
    (hasDerivAt_sqrt_kerrSigma_th a (x 1) (x 2) hS) hsS
  convert hd using 1
  field_simp [hsS]
  rw [Real.sq_sqrt (le_of_lt hS)]
  ring

private theorem partialDeriv_knCoframe_03_r (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 1 (fun y => knCoframeMatrix M a Q y 0 3) x =
      -a * Real.sin (x 2) ^ 2 * ((x 1 - M) * kerrSigma a (x 1) (x 2) - x 1 * knDelta M a Q (x 1)) /
        (kerrSigma a (x 1) (x 2) * Real.sqrt (kerrSigma a (x 1) (x 2)) *
          Real.sqrt (knDelta M a Q (x 1))) := by
  have hdiff := (knCoframe M a Q).differentiableAt_coframe hx (by norm_num)
    (knCoframe_isSmooth M a Q) 0 3
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < knDelta M a Q (x 1) := hx.2.1
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (knDelta M a Q (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  refine partialDeriv_r_th_one
    (F := fun r θ => -a * Real.sin θ ^ 2 * Real.sqrt (knDelta M a Q r) / Real.sqrt (kerrSigma a r θ))
    hdiff ?_
  have hnum := (hasDerivAt_sqrt_knDelta_r M a Q (x 1) hD).const_mul (-a * Real.sin (x 2) ^ 2)
  have hd := hnum.div (hasDerivAt_sqrt_kerrSigma_r a (x 1) (x 2) hS) hsS
  convert hd using 1
  field_simp [hsS, hsD]
  rw [Real.sq_sqrt (le_of_lt hS), Real.sq_sqrt (le_of_lt hD)]
  ring

private theorem partialDeriv_knCoframe_03_th (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 2 (fun y => knCoframeMatrix M a Q y 0 3) x =
      -a * Real.sin (x 2) * Real.cos (x 2) * Real.sqrt (knDelta M a Q (x 1)) *
        (2 * kerrSigma a (x 1) (x 2) + a ^ 2 * Real.sin (x 2) ^ 2) /
        (kerrSigma a (x 1) (x 2) * Real.sqrt (kerrSigma a (x 1) (x 2))) := by
  have hdiff := (knCoframe M a Q).differentiableAt_coframe hx (by norm_num)
    (knCoframe_isSmooth M a Q) 0 3
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  refine partialDeriv_r_th_two
    (F := fun r θ => -a * Real.sin θ ^ 2 * Real.sqrt (knDelta M a Q r) / Real.sqrt (kerrSigma a r θ))
    hdiff ?_
  have hsin2 : HasDerivAt (fun θ => Real.sin θ ^ 2)
      ((2 : ℕ) * Real.sin (x 2) ^ (2 - 1) * Real.cos (x 2)) (x 2) :=
    (Real.hasDerivAt_sin (x 2)).pow 2
  have hnum := (hsin2.const_mul (-a)).mul_const (Real.sqrt (knDelta M a Q (x 1)))
  have hd := hnum.div (hasDerivAt_sqrt_kerrSigma_th a (x 1) (x 2) hS) hsS
  convert hd using 1
  field_simp [hsS]
  rw [Real.sq_sqrt (le_of_lt hS)]
  ring

private theorem partialDeriv_knCoframe_11_th (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 2 (fun y => knCoframeMatrix M a Q y 1 1) x =
      -a ^ 2 * Real.cos (x 2) * Real.sin (x 2) /
        (Real.sqrt (kerrSigma a (x 1) (x 2)) * Real.sqrt (knDelta M a Q (x 1))) := by
  have hdiff := (knCoframe M a Q).differentiableAt_coframe hx (by norm_num)
    (knCoframe_isSmooth M a Q) 1 1
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (knDelta M a Q (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx.2.1)
  refine partialDeriv_r_th_two
    (F := fun r θ => Real.sqrt (kerrSigma a r θ) / Real.sqrt (knDelta M a Q r)) hdiff ?_
  have hd := (hasDerivAt_sqrt_kerrSigma_th a (x 1) (x 2) hS).div_const (Real.sqrt (knDelta M a Q (x 1)))
  convert hd using 1
  field_simp [hsS, hsD]

private theorem partialDeriv_knCoframe_22_r (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 1 (fun y => knCoframeMatrix M a Q y 2 2) x =
      x 1 / Real.sqrt (kerrSigma a (x 1) (x 2)) := by
  have hdiff := (knCoframe M a Q).differentiableAt_coframe hx (by norm_num)
    (knCoframe_isSmooth M a Q) 2 2
  refine partialDeriv_r_th_one (F := fun r θ => Real.sqrt (kerrSigma a r θ)) hdiff
    (hasDerivAt_sqrt_kerrSigma_r a (x 1) (x 2) hx.1)

private theorem partialDeriv_knCoframe_30_r (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 1 (fun y => knCoframeMatrix M a Q y 3 0) x =
      a * x 1 * Real.sin (x 2) /
        (kerrSigma a (x 1) (x 2) * Real.sqrt (kerrSigma a (x 1) (x 2))) := by
  have hdiff := (knCoframe M a Q).differentiableAt_coframe hx (by norm_num)
    (knCoframe_isSmooth M a Q) 3 0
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

private theorem partialDeriv_knCoframe_30_th (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 2 (fun y => knCoframeMatrix M a Q y 3 0) x =
      -a * Real.cos (x 2) * (x 1 ^ 2 + a ^ 2) /
        (kerrSigma a (x 1) (x 2) * Real.sqrt (kerrSigma a (x 1) (x 2))) := by
  have hdiff := (knCoframe M a Q).differentiableAt_coframe hx (by norm_num)
    (knCoframe_isSmooth M a Q) 3 0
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

private theorem partialDeriv_knCoframe_33_r (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 1 (fun y => knCoframeMatrix M a Q y 3 3) x =
      x 1 * Real.sin (x 2) * (2 * kerrSigma a (x 1) (x 2) - (x 1 ^ 2 + a ^ 2)) /
        (kerrSigma a (x 1) (x 2) * Real.sqrt (kerrSigma a (x 1) (x 2))) := by
  have hdiff := (knCoframe M a Q).differentiableAt_coframe hx (by norm_num)
    (knCoframe_isSmooth M a Q) 3 3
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

private theorem partialDeriv_knCoframe_33_th (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 2 (fun y => knCoframeMatrix M a Q y 3 3) x =
      (x 1 ^ 2 + a ^ 2) ^ 2 * Real.cos (x 2) /
        (kerrSigma a (x 1) (x 2) * Real.sqrt (kerrSigma a (x 1) (x 2))) := by
  have hdiff := (knCoframe M a Q).differentiableAt_coframe hx (by norm_num)
    (knCoframe_isSmooth M a Q) 3 3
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

private theorem partialDeriv_knCoframe_zero (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q)
    (c ν : Fin 4) :
    partialDeriv 0 (fun y => knCoframeMatrix M a Q y c ν) x = 0 := by
  have hdiff : DifferentiableAt ℝ (fun y => knCoframeMatrix M a Q y c ν) x :=
    (knCoframe M a Q).differentiableAt_coframe hx (by norm_num) (knCoframe_isSmooth M a Q) c ν
  fin_cases c <;> fin_cases ν <;>
    (dsimp only [knCoframeMatrix, Matrix.of_apply] at hdiff ⊢)
  · exact partialDeriv_r_th_zero (F := fun r θ => Real.sqrt (knDelta M a Q r) / Real.sqrt (kerrSigma a r θ)) hdiff
  · exact partialDeriv_const 0 0 x
  · exact partialDeriv_const 0 0 x
  · exact partialDeriv_r_th_zero (F := fun r θ => -a * Real.sin θ ^ 2 * Real.sqrt (knDelta M a Q r) / Real.sqrt (kerrSigma a r θ)) hdiff
  · exact partialDeriv_const 0 0 x
  · exact partialDeriv_r_th_zero (F := fun r θ => Real.sqrt (kerrSigma a r θ) / Real.sqrt (knDelta M a Q r)) hdiff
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

private theorem partialDeriv_knCoframe_three (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q)
    (c ν : Fin 4) :
    partialDeriv 3 (fun y => knCoframeMatrix M a Q y c ν) x = 0 := by
  have hdiff : DifferentiableAt ℝ (fun y => knCoframeMatrix M a Q y c ν) x :=
    (knCoframe M a Q).differentiableAt_coframe hx (by norm_num) (knCoframe_isSmooth M a Q) c ν
  fin_cases c <;> fin_cases ν <;>
    (dsimp only [knCoframeMatrix, Matrix.of_apply] at hdiff ⊢)
  · exact partialDeriv_r_th_three (F := fun r θ => Real.sqrt (knDelta M a Q r) / Real.sqrt (kerrSigma a r θ)) hdiff
  · exact partialDeriv_const 3 0 x
  · exact partialDeriv_const 3 0 x
  · exact partialDeriv_r_th_three (F := fun r θ => -a * Real.sin θ ^ 2 * Real.sqrt (knDelta M a Q r) / Real.sqrt (kerrSigma a r θ)) hdiff
  · exact partialDeriv_const 3 0 x
  · exact partialDeriv_r_th_three (F := fun r θ => Real.sqrt (kerrSigma a r θ) / Real.sqrt (knDelta M a Q r)) hdiff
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

private theorem knSpinConn_cartan_first_0 (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q)
    (μ ν : Fin 4) (hμν : μ < ν) :
    partialDeriv μ (fun y => knCoframeMatrix M a Q y 0 ν) x -
      partialDeriv ν (fun y => knCoframeMatrix M a Q y 0 μ) x +
      ∑ b : Fin 4,
        (knSpinConn M a Q 0 b μ x * knCoframeMatrix M a Q x b ν -
         knSpinConn M a Q 0 b ν x * knCoframeMatrix M a Q x b μ) = 0 := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < knDelta M a Q (x 1) := hx.2.1
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (knDelta M a Q (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  have hsin2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  fin_cases μ <;> fin_cases ν <;> try (exfalso; revert hμν; decide)
  all_goals dsimp only; simp only [fin4_mk_0, fin4_mk_1, fin4_mk_2, fin4_mk_3]
  · -- (0, 1)
    rw [partialDeriv_knCoframe_zero M a Q hx 0 1, partialDeriv_knCoframe_00_r M a Q hx]
    simp only [Fin.sum_univ_four, knSpinConn, knCoframeMatrix, Matrix.of_apply]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hS), hsin2]
    unfold kerrSigma knDelta
    ring
  · -- (0, 2)
    rw [partialDeriv_knCoframe_zero M a Q hx 0 2, partialDeriv_knCoframe_00_th M a Q hx]
    simp only [Fin.sum_univ_four, knSpinConn, knCoframeMatrix, Matrix.of_apply]
    field_simp [hS_ne, hsS, hsD]
    ring
  · -- (0, 3)
    rw [partialDeriv_knCoframe_zero M a Q hx 0 3, partialDeriv_knCoframe_three M a Q hx 0 0]
    simp [Fin.sum_univ_four, knSpinConn, knCoframeMatrix, Matrix.of_apply]
  · -- (1, 2)
    simp [Fin.sum_univ_four, knSpinConn, knCoframeMatrix, Matrix.of_apply]
  · -- (1, 3)
    rw [partialDeriv_knCoframe_03_r M a Q hx, partialDeriv_knCoframe_three M a Q hx 0 1]
    simp only [Fin.sum_univ_four, knSpinConn, knCoframeMatrix, Matrix.of_apply]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hS)]
    unfold kerrSigma knDelta
    ring
  · -- (2, 3)
    rw [partialDeriv_knCoframe_03_th M a Q hx, partialDeriv_knCoframe_three M a Q hx 0 2]
    simp only [Fin.sum_univ_four, knSpinConn, knCoframeMatrix, Matrix.of_apply]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hS)]
    unfold kerrSigma
    rw [show Real.sin (x 2) ^ 3 = Real.sin (x 2) * Real.sin (x 2) ^ 2 by ring, hsin2]
    ring

private theorem knSpinConn_cartan_first_1 (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q)
    (μ ν : Fin 4) (hμν : μ < ν) :
    partialDeriv μ (fun y => knCoframeMatrix M a Q y 1 ν) x -
      partialDeriv ν (fun y => knCoframeMatrix M a Q y 1 μ) x +
      ∑ b : Fin 4,
        (knSpinConn M a Q 1 b μ x * knCoframeMatrix M a Q x b ν -
         knSpinConn M a Q 1 b ν x * knCoframeMatrix M a Q x b μ) = 0 := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < knDelta M a Q (x 1) := hx.2.1
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (knDelta M a Q (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  fin_cases μ <;> fin_cases ν <;> try (exfalso; revert hμν; decide)
  all_goals dsimp only; simp only [fin4_mk_0, fin4_mk_1, fin4_mk_2, fin4_mk_3]
  · -- (0, 1)
    rw [partialDeriv_knCoframe_zero M a Q hx 1 1]
    simp [Fin.sum_univ_four, knSpinConn, knCoframeMatrix, Matrix.of_apply]
  · -- (0, 2)
    simp [Fin.sum_univ_four, knSpinConn, knCoframeMatrix, Matrix.of_apply]
  · -- (0, 3)
    simp only [Fin.sum_univ_four, knSpinConn, knCoframeMatrix, Matrix.of_apply,
      partialDeriv_const, sub_self, zero_add]
    field_simp [hS_ne, hsS, hsD]
    ring
  · -- (1, 2)
    rw [partialDeriv_knCoframe_11_th M a Q hx]
    simp only [Fin.sum_univ_four, knSpinConn, knCoframeMatrix, Matrix.of_apply,
      partialDeriv_const, zero_sub]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hS)]
    ring
  · -- (1, 3)
    rw [partialDeriv_knCoframe_three M a Q hx 1 1]
    simp [Fin.sum_univ_four, knSpinConn, knCoframeMatrix, Matrix.of_apply]
  · -- (2, 3)
    simp [Fin.sum_univ_four, knSpinConn, knCoframeMatrix, Matrix.of_apply]

private theorem knSpinConn_cartan_first_2 (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q)
    (μ ν : Fin 4) (hμν : μ < ν) :
    partialDeriv μ (fun y => knCoframeMatrix M a Q y 2 ν) x -
      partialDeriv ν (fun y => knCoframeMatrix M a Q y 2 μ) x +
      ∑ b : Fin 4,
        (knSpinConn M a Q 2 b μ x * knCoframeMatrix M a Q x b ν -
         knSpinConn M a Q 2 b ν x * knCoframeMatrix M a Q x b μ) = 0 := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < knDelta M a Q (x 1) := hx.2.1
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (knDelta M a Q (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  have hsin2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  fin_cases μ <;> fin_cases ν <;> try (exfalso; revert hμν; decide)
  all_goals dsimp only; simp only [fin4_mk_0, fin4_mk_1, fin4_mk_2, fin4_mk_3]
  · -- (0, 1)
    simp [Fin.sum_univ_four, knSpinConn, knCoframeMatrix, Matrix.of_apply]
  · -- (0, 2)
    rw [partialDeriv_knCoframe_zero M a Q hx 2 2]
    simp [Fin.sum_univ_four, knSpinConn, knCoframeMatrix, Matrix.of_apply]
  · -- (0, 3)
    simp only [Fin.sum_univ_four, knSpinConn, knCoframeMatrix, Matrix.of_apply,
      partialDeriv_const, sub_self, zero_add]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hD)]
    unfold kerrSigma knDelta
    rw [show Real.sin (x 2) ^ 3 = Real.sin (x 2) * Real.sin (x 2) ^ 2 by ring, hsin2]
    ring
  · -- (1, 2)
    rw [partialDeriv_knCoframe_22_r M a Q hx]
    simp only [Fin.sum_univ_four, knSpinConn, knCoframeMatrix, Matrix.of_apply,
      partialDeriv_const, sub_zero]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hS)]
    ring
  · -- (1, 3)
    simp [Fin.sum_univ_four, knSpinConn, knCoframeMatrix, Matrix.of_apply]
  · -- (2, 3)
    rw [partialDeriv_knCoframe_three M a Q hx 2 2]
    simp [Fin.sum_univ_four, knSpinConn, knCoframeMatrix, Matrix.of_apply]

private theorem knSpinConn_cartan_first_3 (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q)
    (μ ν : Fin 4) (hμν : μ < ν) :
    partialDeriv μ (fun y => knCoframeMatrix M a Q y 3 ν) x -
      partialDeriv ν (fun y => knCoframeMatrix M a Q y 3 μ) x +
      ∑ b : Fin 4,
        (knSpinConn M a Q 3 b μ x * knCoframeMatrix M a Q x b ν -
         knSpinConn M a Q 3 b ν x * knCoframeMatrix M a Q x b μ) = 0 := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < knDelta M a Q (x 1) := hx.2.1
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (knDelta M a Q (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  have hsin2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  fin_cases μ <;> fin_cases ν <;> try (exfalso; revert hμν; decide)
  all_goals dsimp only; simp only [fin4_mk_0, fin4_mk_1, fin4_mk_2, fin4_mk_3]
  · -- (0, 1)
    rw [partialDeriv_knCoframe_zero M a Q hx 3 1, partialDeriv_knCoframe_30_r M a Q hx]
    simp only [Fin.sum_univ_four, knSpinConn, knCoframeMatrix, Matrix.of_apply]
    field_simp [hS_ne, hsS, hsD]
    ring
  · -- (0, 2)
    rw [partialDeriv_knCoframe_zero M a Q hx 3 2, partialDeriv_knCoframe_30_th M a Q hx]
    simp only [Fin.sum_univ_four, knSpinConn, knCoframeMatrix, Matrix.of_apply]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hS), Real.sq_sqrt (le_of_lt hD)]
    unfold kerrSigma knDelta
    ring
  · -- (0, 3)
    rw [partialDeriv_knCoframe_zero M a Q hx 3 3, partialDeriv_knCoframe_three M a Q hx 3 0]
    simp [Fin.sum_univ_four, knSpinConn, knCoframeMatrix, Matrix.of_apply]
  · -- (1, 2)
    simp only [Fin.sum_univ_four, knSpinConn, knCoframeMatrix, Matrix.of_apply,
      partialDeriv_const, sub_self, zero_add]
    field_simp [hS_ne, hsS, hsD]
    ring
  · -- (1, 3)
    rw [partialDeriv_knCoframe_33_r M a Q hx, partialDeriv_knCoframe_three M a Q hx 3 1]
    simp only [Fin.sum_univ_four, knSpinConn, knCoframeMatrix, Matrix.of_apply]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hS)]
    unfold kerrSigma
    rw [show Real.sin (x 2) ^ 3 = Real.sin (x 2) * Real.sin (x 2) ^ 2 by ring, hsin2]
    ring
  · -- (2, 3)
    rw [partialDeriv_knCoframe_33_th M a Q hx, partialDeriv_knCoframe_three M a Q hx 3 2]
    simp only [Fin.sum_univ_four, knSpinConn, knCoframeMatrix, Matrix.of_apply]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hS), Real.sq_sqrt (le_of_lt hD), hsin2]
    unfold kerrSigma knDelta
    ring

/-- Cartan's First Structure Equation (zero torsion) for the Carter spin connection on
`knDomain M a Q`. -/
theorem knSpinConn_cartan_first_structure (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q)
    (c μ ν : Fin 4) :
    partialDeriv μ (fun y => (knCoframe M a Q).coframe y c ν) x -
      partialDeriv ν (fun y => (knCoframe M a Q).coframe y c μ) x +
      ∑ b : Fin 4,
        (knSpinConn M a Q c b μ x * (knCoframe M a Q).coframe x b ν -
         knSpinConn M a Q c b ν x * (knCoframe M a Q).coframe x b μ) = 0 := by
  dsimp only [knCoframe]
  suffices hlt : ∀ c μ ν : Fin 4, μ < ν →
      partialDeriv μ (fun y => knCoframeMatrix M a Q y c ν) x -
        partialDeriv ν (fun y => knCoframeMatrix M a Q y c μ) x +
        ∑ b : Fin 4,
          (knSpinConn M a Q c b μ x * knCoframeMatrix M a Q x b ν -
           knSpinConn M a Q c b ν x * knCoframeMatrix M a Q x b μ) = 0 by
    rcases lt_trichotomy μ ν with h | rfl | h
    · exact hlt c μ ν h
    · simp
    · have h' := hlt c ν μ h
      have hsum : ∑ b : Fin 4,
          (knSpinConn M a Q c b μ x * knCoframeMatrix M a Q x b ν -
           knSpinConn M a Q c b ν x * knCoframeMatrix M a Q x b μ) =
        - ∑ b : Fin 4,
          (knSpinConn M a Q c b ν x * knCoframeMatrix M a Q x b μ -
           knSpinConn M a Q c b μ x * knCoframeMatrix M a Q x b ν) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hsum]
      linarith
  intro c μ ν hμν
  fin_cases c
  · exact knSpinConn_cartan_first_0 M a Q hx μ ν hμν
  · exact knSpinConn_cartan_first_1 M a Q hx μ ν hμν
  · exact knSpinConn_cartan_first_2 M a Q hx μ ν hμν
  · exact knSpinConn_cartan_first_3 M a Q hx μ ν hμν

/-- Identification of the Levi-Civita spin connection `(knCoframe M a Q).connForm` with the
explicit Carter spin connection `knSpinConn M a` on `knDomain M a Q`. -/
theorem kn_connForm_eq (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q)
    (c d μ : Fin 4) :
    (knCoframe M a Q).connForm c d μ x = knSpinConn M a Q c d μ x := by
  have he1 : (knCoframe M a Q).IsSmooth 1 := (knCoframe_isSmooth M a Q).of_le (by norm_num)
  exact ((knCoframe M a Q).connForm_unique hx he1
    (fun c d μ => knSpinConn M a Q c d μ x)
    (knSpinConn_metric_compat M a Q x)
    (knSpinConn_cartan_first_structure M a Q hx) c d μ).symm

end PseudoRiemannian
