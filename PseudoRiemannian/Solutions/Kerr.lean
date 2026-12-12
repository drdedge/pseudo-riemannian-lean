import PseudoRiemannian.Solutions.KerrTetrad
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The 4D Kerr Vacuum Spacetime

This file proves the curvature theorems for 4-dimensional Kerr spacetime in Boyer–Lindquist
coordinates `x = (t, r, θ, φ)` using the Carter orthonormal tetrad from
`PseudoRiemannian.Solutions.KerrTetrad` and Cartan's second structure equation.

## Main results

* `kerrFrameR`: the explicit orthonormal-frame Riemann tensor `R_{abcd}` in the Carter tetrad,
  expressed solely in terms of the real and imaginary parts `I, J` of the Weyl scalar `Ψ₂`.
* `kerr_curvFormLower_eq`: exact evaluation of Cartan's lowered curvature 2-form `Ω_{abμν}` on
  `kerrDomain M a`.
* `kerr_ricci_zero`: `(kerrMetric M a).ricci μ ν x = 0` on `kerrDomain M a`.
* `kerr_scalarCurvature_zero`: `(kerrMetric M a).scalarCurvature x = 0` on `kerrDomain M a`.
* `kerr_einstein_zero`: `(kerrMetric M a).einstein μ ν x = 0` on `kerrDomain M a` (Kerr is an
  exact vacuum solution of the Einstein field equations for all `M, a : ℝ`).
* `kerr_kretschmann`: exact Kretschmann scalar
  `K(x) = 48 M² (r⁶ - 15 r⁴ a² cos²θ + 15 r² a⁴ cos⁴θ - a⁶ cos⁶θ) / Σ⁶`.
* `kerr_exists_point`: non-emptiness of `kerrDomain M a` at every exterior radius
  `r > |M| + √(M² + a²) + 1`.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-! ## Partial Derivatives of the Carter Spin Connection -/

private theorem kerrSpinConn_eq_r_th (M a : ℝ) (c d ν : Fin 4) (y : Fin 4 → ℝ) :
    kerrSpinConn M a c d ν y = kerrSpinConn M a c d ν ![0, y 1, y 2, 0] := by
  fin_cases c <;> fin_cases d <;> fin_cases ν <;> rfl

private theorem kerrSpinConn_differentiableAt (M a : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) (c d ν : Fin 4) :
    DifferentiableAt ℝ (kerrSpinConn M a c d ν) x := by
  have hd : DifferentiableAt ℝ ((kerrCoframe M a).connForm c d ν) x :=
    (kerrCoframe M a).differentiableAt_connForm hx (kerrCoframe_isSmooth M a) c d ν
  have hev : (kerrCoframe M a).connForm c d ν =ᶠ[nhds x] kerrSpinConn M a c d ν :=
    Filter.eventuallyEq_of_mem ((isOpen_kerrDomain M a).mem_nhds hx)
      (fun _ hy => kerr_connForm_eq M a hy c d ν)
  exact (hev.differentiableAt_iff).mp hd

private theorem partialDeriv_kerrConn_eq (M a : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) (c d μ ν : Fin 4) :
    partialDeriv μ ((kerrCoframe M a).connForm c d ν) x =
      partialDeriv μ (kerrSpinConn M a c d ν) x :=
  partialDeriv_congr_on μ (isOpen_kerrDomain M a) hx
    (fun _ hy => kerr_connForm_eq M a hy c d ν)

private theorem partialDeriv_kerrConn_zero (M a : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) (c d ν : Fin 4) :
    partialDeriv 0 ((kerrCoframe M a).connForm c d ν) x = 0 := by
  rw [partialDeriv_kerrConn_eq M a hx c d 0 ν]
  have heq : kerrSpinConn M a c d ν = fun y => kerrSpinConn M a c d ν ![0, y 1, y 2, 0] :=
    funext (kerrSpinConn_eq_r_th M a c d ν)
  rw [heq]
  exact partialDeriv_r_th_zero (F := fun r θ => kerrSpinConn M a c d ν ![0, r, θ, 0])
    (heq ▸ kerrSpinConn_differentiableAt M a hx c d ν)

private theorem partialDeriv_kerrConn_three (M a : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) (c d ν : Fin 4) :
    partialDeriv 3 ((kerrCoframe M a).connForm c d ν) x = 0 := by
  rw [partialDeriv_kerrConn_eq M a hx c d 3 ν]
  have heq : kerrSpinConn M a c d ν = fun y => kerrSpinConn M a c d ν ![0, y 1, y 2, 0] :=
    funext (kerrSpinConn_eq_r_th M a c d ν)
  rw [heq]
  exact partialDeriv_r_th_three (F := fun r θ => kerrSpinConn M a c d ν ![0, r, θ, 0])
    (heq ▸ kerrSpinConn_differentiableAt M a hx c d ν)

private theorem partialDeriv_kerrConn_one (M a : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) (c d ν : Fin 4) {val : ℝ}
    (hd : HasDerivAt (fun r => kerrSpinConn M a c d ν ![0, r, x 2, 0]) val (x 1)) :
    partialDeriv 1 ((kerrCoframe M a).connForm c d ν) x = val := by
  rw [partialDeriv_kerrConn_eq M a hx c d 1 ν]
  have heq : kerrSpinConn M a c d ν = fun y => kerrSpinConn M a c d ν ![0, y 1, y 2, 0] :=
    funext (kerrSpinConn_eq_r_th M a c d ν)
  rw [heq]
  exact partialDeriv_r_th_one (F := fun r θ => kerrSpinConn M a c d ν ![0, r, θ, 0])
    (heq ▸ kerrSpinConn_differentiableAt M a hx c d ν) hd

private theorem partialDeriv_kerrConn_two (M a : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) (c d ν : Fin 4) {val : ℝ}
    (hd : HasDerivAt (fun θ => kerrSpinConn M a c d ν ![0, x 1, θ, 0]) val (x 2)) :
    partialDeriv 2 ((kerrCoframe M a).connForm c d ν) x = val := by
  rw [partialDeriv_kerrConn_eq M a hx c d 2 ν]
  have heq : kerrSpinConn M a c d ν = fun y => kerrSpinConn M a c d ν ![0, y 1, y 2, 0] :=
    funext (kerrSpinConn_eq_r_th M a c d ν)
  rw [heq]
  exact partialDeriv_r_th_two (F := fun r θ => kerrSpinConn M a c d ν ![0, r, θ, 0])
    (heq ▸ kerrSpinConn_differentiableAt M a hx c d ν) hd

private theorem partialDeriv_kerrConn_const_zero (M a : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) (c d μ ν : Fin 4)
    (h0 : kerrSpinConn M a c d ν = fun _ => 0) :
    partialDeriv μ ((kerrCoframe M a).connForm c d ν) x = 0 := by
  rw [partialDeriv_kerrConn_eq M a hx c d μ ν, h0]
  exact partialDeriv_const μ 0 x

/-! ### Auxiliary 1-Variable `HasDerivAt` Lemmas for `Σ²` -/

private theorem hasDerivAt_kerrSigma_sq_r (a r θ : ℝ) :
    HasDerivAt (fun r' => kerrSigma a r' θ ^ 2) (4 * r * kerrSigma a r θ) r := by
  have h := (hasDerivAt_kerrSigma_r a r θ).pow 2
  convert h using 1
  norm_num
  ring

private theorem hasDerivAt_kerrSigma_sq_th (a r θ : ℝ) :
    HasDerivAt (fun θ' => kerrSigma a r θ' ^ 2)
      (-4 * a ^ 2 * Real.cos θ * Real.sin θ * kerrSigma a r θ) θ := by
  have h := (hasDerivAt_kerrSigma_th a r θ).pow 2
  convert h using 1
  norm_num
  ring

/-! ### The 16 Required Partial Derivatives of `kerrSpinConn` -/

private theorem partialDeriv_conn_010_r (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 1 ((kerrCoframe M a).connForm 0 1 0) x =
      -2 * M * x 1 * (x 1 ^ 2 - 3 * a ^ 2 * Real.cos (x 2) ^ 2) /
        kerrSigma a (x 1) (x 2) ^ 3 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  refine partialDeriv_kerrConn_one M a hx 0 1 0 ?_
  have hnum : HasDerivAt (fun r => M * (r ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2)) (2 * M * x 1) (x 1) := by
    have h1 := ((hasDerivAt_pow 2 (x 1)).sub (hasDerivAt_const (x 1) (a ^ 2 * Real.cos (x 2) ^ 2))).const_mul M
    convert h1 using 1; norm_num; ring
  have hd := hnum.div (hasDerivAt_kerrSigma_sq_r a (x 1) (x 2)) (pow_ne_zero 2 hS)
  convert hd using 1
  · ext r; simp [kerrSpinConn]
  · field_simp [hS]; unfold kerrSigma; ring

private theorem partialDeriv_conn_010_th (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 2 ((kerrCoframe M a).connForm 0 1 0) x =
      2 * M * a ^ 2 * (3 * x 1 ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2) *
        Real.sin (x 2) * Real.cos (x 2) / kerrSigma a (x 1) (x 2) ^ 3 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  refine partialDeriv_kerrConn_two M a hx 0 1 0 ?_
  have hcos2 := (Real.hasDerivAt_cos (x 2)).pow 2
  have hnum := ((hasDerivAt_const (x 2) (x 1 ^ 2)).sub (hcos2.const_mul (a ^ 2))).const_mul M
  have hd := hnum.div (hasDerivAt_kerrSigma_sq_th a (x 1) (x 2)) (pow_ne_zero 2 hS)
  convert hd using 1
  · ext θ; simp [kerrSpinConn]
  · field_simp [hS]; unfold kerrSigma; norm_num; ring

private theorem partialDeriv_conn_013_r (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 1 ((kerrCoframe M a).connForm 0 1 3) x =
      a * Real.sin (x 2) ^ 2 *
        (x 1 ^ 4 - a ^ 4 * Real.cos (x 2) ^ 4 + 2 * M * x 1 ^ 3 -
          6 * M * a ^ 2 * x 1 * Real.cos (x 2) ^ 2) /
        kerrSigma a (x 1) (x 2) ^ 3 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  refine partialDeriv_kerrConn_one M a hx 0 1 3 ?_
  have hrS := (hasDerivAt_id (x 1)).mul (hasDerivAt_kerrSigma_r a (x 1) (x 2))
  have hM := ((hasDerivAt_pow 2 (x 1)).sub (hasDerivAt_const (x 1) (a ^ 2 * Real.cos (x 2) ^ 2))).const_mul M
  have hnum := (hrS.add hM).const_mul (-a * Real.sin (x 2) ^ 2)
  have hd := hnum.div (hasDerivAt_kerrSigma_sq_r a (x 1) (x 2)) (pow_ne_zero 2 hS)
  convert hd using 1
  · ext r; simp [kerrSpinConn]
  · simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id_eq]; field_simp [hS]; unfold kerrSigma; norm_num; left; ring

private theorem partialDeriv_conn_013_th (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 2 ((kerrCoframe M a).connForm 0 1 3) x =
      -2 * a * Real.sin (x 2) * Real.cos (x 2) *
        (x 1 * kerrSigma a (x 1) (x 2) ^ 2 +
          x 1 * a ^ 2 * Real.sin (x 2) ^ 2 * kerrSigma a (x 1) (x 2) +
          M * (x 1 ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2) * kerrSigma a (x 1) (x 2) +
          M * a ^ 2 * Real.sin (x 2) ^ 2 * (3 * x 1 ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2)) /
        kerrSigma a (x 1) (x 2) ^ 3 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  refine partialDeriv_kerrConn_two M a hx 0 1 3 ?_
  have hsin2 := (Real.hasDerivAt_sin (x 2)).pow 2
  have hcos2 := (Real.hasDerivAt_cos (x 2)).pow 2
  have hfac1 := hsin2.const_mul (-a)
  have hfac2 := ((hasDerivAt_kerrSigma_th a (x 1) (x 2)).const_mul (x 1)).add
    (((hasDerivAt_const (x 2) (x 1 ^ 2)).sub (hcos2.const_mul (a ^ 2))).const_mul M)
  have hnum := hfac1.mul hfac2
  have hd := hnum.div (hasDerivAt_kerrSigma_sq_th a (x 1) (x 2)) (pow_ne_zero 2 hS)
  convert hd using 1
  · ext θ; simp [kerrSpinConn]
  · field_simp [hS]; unfold kerrSigma; norm_num; ring

private theorem partialDeriv_conn_023_r (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 1 ((kerrCoframe M a).connForm 0 2 3) x =
      -a * Real.sin (x 2) * Real.cos (x 2) *
        ((x 1 - M) * kerrSigma a (x 1) (x 2) - 2 * x 1 * kerrDelta M a (x 1)) /
        (kerrSigma a (x 1) (x 2) ^ 2 * Real.sqrt (kerrDelta M a (x 1))) := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  have hD : 0 < kerrDelta M a (x 1) := hx.2.1
  have hsD : Real.sqrt (kerrDelta M a (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  refine partialDeriv_kerrConn_one M a hx 0 2 3 ?_
  have hnum := (((hasDerivAt_sqrt_kerrDelta_r M a (x 1) hD).const_mul (-a)).mul_const
    (Real.sin (x 2))).mul_const (Real.cos (x 2))
  have hd := hnum.div (hasDerivAt_kerrSigma_r a (x 1) (x 2)) hS
  convert hd using 1
  · ext r; simp [kerrSpinConn]
  · field_simp [hS, hsD]; ring_nf; rw [Real.sq_sqrt (le_of_lt hD)]

private theorem partialDeriv_conn_023_th (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 2 ((kerrCoframe M a).connForm 0 2 3) x =
      -a * Real.sqrt (kerrDelta M a (x 1)) *
        ((Real.cos (x 2) ^ 2 - Real.sin (x 2) ^ 2) * kerrSigma a (x 1) (x 2) +
          2 * a ^ 2 * Real.sin (x 2) ^ 2 * Real.cos (x 2) ^ 2) /
        kerrSigma a (x 1) (x 2) ^ 2 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  refine partialDeriv_kerrConn_two M a hx 0 2 3 ?_
  have hsc := (Real.hasDerivAt_sin (x 2)).mul (Real.hasDerivAt_cos (x 2))
  have hnum := hsc.const_mul (-a * Real.sqrt (kerrDelta M a (x 1)))
  have hd := hnum.div (hasDerivAt_kerrSigma_th a (x 1) (x 2)) hS
  convert hd using 1
  · ext θ; simp [kerrSpinConn]; ring
  · field_simp [hS]; norm_num; ring

private theorem partialDeriv_conn_031_th (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 2 ((kerrCoframe M a).connForm 0 3 1) x =
      -a * x 1 * Real.cos (x 2) * (kerrSigma a (x 1) (x 2) + 2 * a ^ 2 * Real.sin (x 2) ^ 2) /
        (kerrSigma a (x 1) (x 2) ^ 2 * Real.sqrt (kerrDelta M a (x 1))) := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  have hsD : Real.sqrt (kerrDelta M a (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx.2.1)
  refine partialDeriv_kerrConn_two M a hx 0 3 1 ?_
  have hnum := (Real.hasDerivAt_sin (x 2)).const_mul (-a * x 1)
  have hden := (hasDerivAt_kerrSigma_th a (x 1) (x 2)).mul_const (Real.sqrt (kerrDelta M a (x 1)))
  have hd := hnum.div hden (mul_ne_zero hS hsD)
  convert hd using 1
  · ext θ; simp [kerrSpinConn]
  · field_simp [hS, hsD]; ring

private theorem partialDeriv_conn_032_r (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 1 ((kerrCoframe M a).connForm 0 3 2) x =
      a * Real.cos (x 2) *
        ((x 1 - M) * kerrSigma a (x 1) (x 2) - 2 * x 1 * kerrDelta M a (x 1)) /
        (kerrSigma a (x 1) (x 2) ^ 2 * Real.sqrt (kerrDelta M a (x 1))) := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  have hD : 0 < kerrDelta M a (x 1) := hx.2.1
  have hsD : Real.sqrt (kerrDelta M a (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  refine partialDeriv_kerrConn_one M a hx 0 3 2 ?_
  have hnum := ((hasDerivAt_sqrt_kerrDelta_r M a (x 1) hD).const_mul a).mul_const (Real.cos (x 2))
  have hd := hnum.div (hasDerivAt_kerrSigma_r a (x 1) (x 2)) hS
  convert hd using 1
  · ext r; simp [kerrSpinConn]
  · field_simp [hS, hsD]; ring_nf; rw [Real.sq_sqrt (le_of_lt hD)]

private theorem partialDeriv_conn_121_th (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 2 ((kerrCoframe M a).connForm 1 2 1) x =
      -a ^ 2 *
        ((Real.cos (x 2) ^ 2 - Real.sin (x 2) ^ 2) * kerrSigma a (x 1) (x 2) +
          2 * a ^ 2 * Real.sin (x 2) ^ 2 * Real.cos (x 2) ^ 2) /
        (kerrSigma a (x 1) (x 2) ^ 2 * Real.sqrt (kerrDelta M a (x 1))) := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  have hsD : Real.sqrt (kerrDelta M a (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx.2.1)
  refine partialDeriv_kerrConn_two M a hx 1 2 1 ?_
  have hsc := (Real.hasDerivAt_sin (x 2)).mul (Real.hasDerivAt_cos (x 2))
  have hnum := hsc.const_mul (-a ^ 2)
  have hden := (hasDerivAt_kerrSigma_th a (x 1) (x 2)).mul_const (Real.sqrt (kerrDelta M a (x 1)))
  have hd := hnum.div hden (mul_ne_zero hS hsD)
  convert hd using 1
  · ext θ; simp [kerrSpinConn]; ring
  · field_simp [hS, hsD]; norm_num; ring

private theorem partialDeriv_conn_122_r (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 1 ((kerrCoframe M a).connForm 1 2 2) x =
      -((kerrDelta M a (x 1) + x 1 * (x 1 - M)) * kerrSigma a (x 1) (x 2) -
          2 * x 1 ^ 2 * kerrDelta M a (x 1)) /
        (kerrSigma a (x 1) (x 2) ^ 2 * Real.sqrt (kerrDelta M a (x 1))) := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  have hD : 0 < kerrDelta M a (x 1) := hx.2.1
  have hsD : Real.sqrt (kerrDelta M a (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  refine partialDeriv_kerrConn_one M a hx 1 2 2 ?_
  have hnum := ((hasDerivAt_id (x 1)).neg).mul (hasDerivAt_sqrt_kerrDelta_r M a (x 1) hD)
  have hd := hnum.div (hasDerivAt_kerrSigma_r a (x 1) (x 2)) hS
  convert hd using 1
  · ext r; simp [kerrSpinConn]
  · simp only [Pi.mul_apply, Pi.neg_apply, id_eq]; field_simp [hS, hsD]; ring_nf; rw [Real.sq_sqrt (le_of_lt hD)]; ring

private theorem partialDeriv_conn_133_r (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 1 ((kerrCoframe M a).connForm 1 3 3) x =
      -Real.sin (x 2) *
        ((kerrDelta M a (x 1) + x 1 * (x 1 - M)) * kerrSigma a (x 1) (x 2) -
          2 * x 1 ^ 2 * kerrDelta M a (x 1)) /
        (kerrSigma a (x 1) (x 2) ^ 2 * Real.sqrt (kerrDelta M a (x 1))) := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  have hD : 0 < kerrDelta M a (x 1) := hx.2.1
  have hsD : Real.sqrt (kerrDelta M a (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  refine partialDeriv_kerrConn_one M a hx 1 3 3 ?_
  have hnum := (((hasDerivAt_id (x 1)).neg).mul
    (hasDerivAt_sqrt_kerrDelta_r M a (x 1) hD)).mul_const (Real.sin (x 2))
  have hd := hnum.div (hasDerivAt_kerrSigma_r a (x 1) (x 2)) hS
  convert hd using 1
  · ext r; simp [kerrSpinConn]
  · simp only [Pi.mul_apply, Pi.neg_apply, id_eq]; field_simp [hS, hsD]; ring_nf; rw [Real.sq_sqrt (le_of_lt hD)]; ring

private theorem partialDeriv_conn_133_th (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 2 ((kerrCoframe M a).connForm 1 3 3) x =
      -x 1 * Real.sqrt (kerrDelta M a (x 1)) * Real.cos (x 2) *
        (kerrSigma a (x 1) (x 2) + 2 * a ^ 2 * Real.sin (x 2) ^ 2) /
        kerrSigma a (x 1) (x 2) ^ 2 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  refine partialDeriv_kerrConn_two M a hx 1 3 3 ?_
  have hnum := (Real.hasDerivAt_sin (x 2)).const_mul (-x 1 * Real.sqrt (kerrDelta M a (x 1)))
  have hd := hnum.div (hasDerivAt_kerrSigma_th a (x 1) (x 2)) hS
  convert hd using 1
  · ext θ; simp [kerrSpinConn]
  · field_simp [hS]; ring

private theorem partialDeriv_conn_230_r (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 1 ((kerrCoframe M a).connForm 2 3 0) x =
      -2 * M * a * Real.cos (x 2) * (3 * x 1 ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2) /
        kerrSigma a (x 1) (x 2) ^ 3 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  refine partialDeriv_kerrConn_one M a hx 2 3 0 ?_
  have hnum := ((hasDerivAt_id (x 1)).const_mul (2 * M * a)).mul_const (Real.cos (x 2))
  have hd := hnum.div (hasDerivAt_kerrSigma_sq_r a (x 1) (x 2)) (pow_ne_zero 2 hS)
  convert hd using 1
  · ext r; simp [kerrSpinConn]
  · field_simp [hS]; unfold kerrSigma; norm_num; ring

private theorem partialDeriv_conn_230_th (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 2 ((kerrCoframe M a).connForm 2 3 0) x =
      -2 * M * a * x 1 * Real.sin (x 2) * (x 1 ^ 2 - 3 * a ^ 2 * Real.cos (x 2) ^ 2) /
        kerrSigma a (x 1) (x 2) ^ 3 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  refine partialDeriv_kerrConn_two M a hx 2 3 0 ?_
  have hnum := (Real.hasDerivAt_cos (x 2)).const_mul (2 * M * a * x 1)
  have hd := hnum.div (hasDerivAt_kerrSigma_sq_th a (x 1) (x 2)) (pow_ne_zero 2 hS)
  convert hd using 1
  · ext θ; simp [kerrSpinConn]
  · field_simp [hS]; unfold kerrSigma; norm_num; ring

private theorem partialDeriv_conn_233_r (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 1 ((kerrCoframe M a).connForm 2 3 3) x =
      -Real.cos (x 2) *
        ((2 * x 1 * kerrSigma a (x 1) (x 2) + (x 1 ^ 2 + a ^ 2) * (2 * x 1) +
            2 * M * a ^ 2 * Real.sin (x 2) ^ 2) * kerrSigma a (x 1) (x 2) -
          4 * x 1 * ((x 1 ^ 2 + a ^ 2) * kerrSigma a (x 1) (x 2) +
            2 * M * a ^ 2 * x 1 * Real.sin (x 2) ^ 2)) /
        kerrSigma a (x 1) (x 2) ^ 3 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  refine partialDeriv_kerrConn_one M a hx 2 3 3 ?_
  have hr2 : HasDerivAt (fun r : ℝ => r ^ 2 + a ^ 2) (2 * x 1) (x 1) := by
    have h1 := (hasDerivAt_pow 2 (x 1)).add (hasDerivAt_const (x 1) (a ^ 2))
    convert h1 using 1; simp
  have hterm1 := hr2.mul (hasDerivAt_kerrSigma_r a (x 1) (x 2))
  have hterm2 := ((hasDerivAt_id (x 1)).const_mul (2 * M * a ^ 2)).mul_const (Real.sin (x 2) ^ 2)
  have hnum := (hterm1.add hterm2).const_mul (-Real.cos (x 2))
  have hd := hnum.div (hasDerivAt_kerrSigma_sq_r a (x 1) (x 2)) (pow_ne_zero 2 hS)
  convert hd using 1
  · ext r; simp [kerrSpinConn]
  · field_simp [hS]; norm_num; ring

private theorem partialDeriv_conn_233_th (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    partialDeriv 2 ((kerrCoframe M a).connForm 2 3 3) x =
      Real.sin (x 2) *
        ((((x 1 ^ 2 + a ^ 2) * kerrSigma a (x 1) (x 2) +
            2 * M * a ^ 2 * x 1 * Real.sin (x 2) ^ 2) -
          Real.cos (x 2) * (-2 * a ^ 2 * Real.cos (x 2) * (x 1 ^ 2 + a ^ 2) +
            4 * M * a ^ 2 * x 1 * Real.cos (x 2))) * kerrSigma a (x 1) (x 2) -
          4 * a ^ 2 * Real.cos (x 2) ^ 2 *
            ((x 1 ^ 2 + a ^ 2) * kerrSigma a (x 1) (x 2) +
              2 * M * a ^ 2 * x 1 * Real.sin (x 2) ^ 2)) /
        kerrSigma a (x 1) (x 2) ^ 3 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  refine partialDeriv_kerrConn_two M a hx 2 3 3 ?_
  have hsin2 := (Real.hasDerivAt_sin (x 2)).pow 2
  have hfac1 := (Real.hasDerivAt_cos (x 2)).neg
  have hfac2 := ((hasDerivAt_kerrSigma_th a (x 1) (x 2)).const_mul (x 1 ^ 2 + a ^ 2)).add
    (hsin2.const_mul (2 * M * a ^ 2 * x 1))
  have hnum := hfac1.mul hfac2
  have hd := hnum.div (hasDerivAt_kerrSigma_sq_th a (x 1) (x 2)) (pow_ne_zero 2 hS)
  convert hd using 1
  · ext θ; simp [kerrSpinConn]
  · field_simp [hS]; norm_num; ring

/-! ## Explicit Orthonormal-Frame Riemann Tensor `R_{abcd}` in the Carter Tetrad -/

/-- The electric-type Weyl curvature function `I(r, θ) = M r (r² - 3 a² cos²θ) / Σ³`. -/
noncomputable def kerrCurvI (M a r θ : ℝ) : ℝ :=
  M * r * (r ^ 2 - 3 * a ^ 2 * Real.cos θ ^ 2) / kerrSigma a r θ ^ 3

/-- The magnetic-type Weyl curvature function `J(r, θ) = M a cos θ (3 r² - a² cos²θ) / Σ³`. -/
noncomputable def kerrCurvJ (M a r θ : ℝ) : ℝ :=
  M * a * Real.cos θ * (3 * r ^ 2 - a ^ 2 * Real.cos θ ^ 2) / kerrSigma a r θ ^ 3

/-- Upper-triangular (`p < q`, `c < d`) components of the Carter orthonormal-frame Riemann
tensor `R_{pqcd}`. -/
noncomputable def kerrFrameRUpper (M a : ℝ) (x : Fin 4 → ℝ) (p q c d : Fin 4) : ℝ :=
  let I := kerrCurvI M a (x 1) (x 2)
  let J := kerrCurvJ M a (x 1) (x 2)
  match p, q, c, d with
  | 0, 1, 0, 1 => -2 * I
  | 0, 1, 2, 3 => 2 * J
  | 0, 2, 0, 2 => I
  | 0, 2, 1, 3 => J
  | 0, 3, 0, 3 => I
  | 0, 3, 1, 2 => -J
  | 1, 2, 0, 3 => -J
  | 1, 2, 1, 2 => -I
  | 1, 3, 0, 2 => J
  | 1, 3, 1, 3 => -I
  | 2, 3, 0, 1 => 2 * J
  | 2, 3, 2, 3 => 2 * I
  | _, _, _, _ => 0

/-- The full `(0, 4)` orthonormal-frame Riemann tensor `R_{pqcd}` of Kerr spacetime in the
Carter tetrad, extended from `p < q`, `c < d` by antisymmetry in both pairs. -/
noncomputable def kerrFrameR (M a : ℝ) (x : Fin 4 → ℝ) (p q c d : Fin 4) : ℝ :=
  let s1 : ℝ := if p < q then 1 else if q < p then -1 else 0
  let s2 : ℝ := if c < d then 1 else if d < c then -1 else 0
  s1 * s2 * kerrFrameRUpper M a x (min p q) (max p q) (min c d) (max c d)

theorem kerrFrameR_antisymm_first (M a : ℝ) (x : Fin 4 → ℝ) (p q c d : Fin 4) :
    kerrFrameR M a x p q c d = -kerrFrameR M a x q p c d := by
  unfold kerrFrameR
  rw [min_comm p q, max_comm p q]
  rcases lt_trichotomy p q with h | rfl | h
  · have h' : ¬ q < p := not_lt.mpr (le_of_lt h)
    simp only [h, h', ↓reduceIte]; split_ifs <;> ring
  · simp
  · have h' : ¬ p < q := not_lt.mpr (le_of_lt h)
    simp only [h, h', ↓reduceIte]; split_ifs <;> ring

theorem kerrFrameR_antisymm_last (M a : ℝ) (x : Fin 4 → ℝ) (p q c d : Fin 4) :
    kerrFrameR M a x p q c d = -kerrFrameR M a x p q d c := by
  unfold kerrFrameR
  rw [min_comm c d, max_comm c d]
  rcases lt_trichotomy c d with h | rfl | h
  · have h' : ¬ d < c := not_lt.mpr (le_of_lt h)
    simp only [h, h', ↓reduceIte]; split_ifs <;> ring
  · simp
  · have h' : ¬ c < d := not_lt.mpr (le_of_lt h)
    simp only [h, h', ↓reduceIte]; split_ifs <;> ring

/-! ### Compact Coframe Expansions of `∑ c d, R_{pqcd} e^c_μ e^d_ν` -/

private theorem kerr_rhs_01 (M a : ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    ∑ c : Fin 4, ∑ d : Fin 4,
        kerrFrameR M a x 0 1 c d * kerrCoframeMatrix M a x c μ * kerrCoframeMatrix M a x d ν =
      (-2 * kerrCurvI M a (x 1) (x 2)) *
        (kerrCoframeMatrix M a x 0 μ * kerrCoframeMatrix M a x 1 ν -
         kerrCoframeMatrix M a x 1 μ * kerrCoframeMatrix M a x 0 ν) +
      (2 * kerrCurvJ M a (x 1) (x 2)) *
        (kerrCoframeMatrix M a x 2 μ * kerrCoframeMatrix M a x 3 ν -
         kerrCoframeMatrix M a x 3 μ * kerrCoframeMatrix M a x 2 ν) := by
  simp only [Fin.sum_univ_four]
  simp only [kerrFrameR, kerrFrameRUpper]
  norm_num; ring

private theorem kerr_rhs_02 (M a : ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    ∑ c : Fin 4, ∑ d : Fin 4,
        kerrFrameR M a x 0 2 c d * kerrCoframeMatrix M a x c μ * kerrCoframeMatrix M a x d ν =
      kerrCurvI M a (x 1) (x 2) *
        (kerrCoframeMatrix M a x 0 μ * kerrCoframeMatrix M a x 2 ν -
         kerrCoframeMatrix M a x 2 μ * kerrCoframeMatrix M a x 0 ν) +
      kerrCurvJ M a (x 1) (x 2) *
        (kerrCoframeMatrix M a x 1 μ * kerrCoframeMatrix M a x 3 ν -
         kerrCoframeMatrix M a x 3 μ * kerrCoframeMatrix M a x 1 ν) := by
  simp only [Fin.sum_univ_four]
  simp only [kerrFrameR, kerrFrameRUpper]
  norm_num; ring

private theorem kerr_rhs_03 (M a : ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    ∑ c : Fin 4, ∑ d : Fin 4,
        kerrFrameR M a x 0 3 c d * kerrCoframeMatrix M a x c μ * kerrCoframeMatrix M a x d ν =
      kerrCurvI M a (x 1) (x 2) *
        (kerrCoframeMatrix M a x 0 μ * kerrCoframeMatrix M a x 3 ν -
         kerrCoframeMatrix M a x 3 μ * kerrCoframeMatrix M a x 0 ν) -
      kerrCurvJ M a (x 1) (x 2) *
        (kerrCoframeMatrix M a x 1 μ * kerrCoframeMatrix M a x 2 ν -
         kerrCoframeMatrix M a x 2 μ * kerrCoframeMatrix M a x 1 ν) := by
  simp only [Fin.sum_univ_four]
  simp only [kerrFrameR, kerrFrameRUpper]
  norm_num; ring

private theorem kerr_rhs_12 (M a : ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    ∑ c : Fin 4, ∑ d : Fin 4,
        kerrFrameR M a x 1 2 c d * kerrCoframeMatrix M a x c μ * kerrCoframeMatrix M a x d ν =
      -kerrCurvJ M a (x 1) (x 2) *
        (kerrCoframeMatrix M a x 0 μ * kerrCoframeMatrix M a x 3 ν -
         kerrCoframeMatrix M a x 3 μ * kerrCoframeMatrix M a x 0 ν) -
      kerrCurvI M a (x 1) (x 2) *
        (kerrCoframeMatrix M a x 1 μ * kerrCoframeMatrix M a x 2 ν -
         kerrCoframeMatrix M a x 2 μ * kerrCoframeMatrix M a x 1 ν) := by
  simp only [Fin.sum_univ_four]
  simp only [kerrFrameR, kerrFrameRUpper]
  norm_num; ring

private theorem kerr_rhs_13 (M a : ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    ∑ c : Fin 4, ∑ d : Fin 4,
        kerrFrameR M a x 1 3 c d * kerrCoframeMatrix M a x c μ * kerrCoframeMatrix M a x d ν =
      kerrCurvJ M a (x 1) (x 2) *
        (kerrCoframeMatrix M a x 0 μ * kerrCoframeMatrix M a x 2 ν -
         kerrCoframeMatrix M a x 2 μ * kerrCoframeMatrix M a x 0 ν) -
      kerrCurvI M a (x 1) (x 2) *
        (kerrCoframeMatrix M a x 1 μ * kerrCoframeMatrix M a x 3 ν -
         kerrCoframeMatrix M a x 3 μ * kerrCoframeMatrix M a x 1 ν) := by
  simp only [Fin.sum_univ_four]
  simp only [kerrFrameR, kerrFrameRUpper]
  norm_num; ring

private theorem kerr_rhs_23 (M a : ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    ∑ c : Fin 4, ∑ d : Fin 4,
        kerrFrameR M a x 2 3 c d * kerrCoframeMatrix M a x c μ * kerrCoframeMatrix M a x d ν =
      (2 * kerrCurvJ M a (x 1) (x 2)) *
        (kerrCoframeMatrix M a x 0 μ * kerrCoframeMatrix M a x 1 ν -
         kerrCoframeMatrix M a x 1 μ * kerrCoframeMatrix M a x 0 ν) +
      (2 * kerrCurvI M a (x 1) (x 2)) *
        (kerrCoframeMatrix M a x 2 μ * kerrCoframeMatrix M a x 3 ν -
         kerrCoframeMatrix M a x 3 μ * kerrCoframeMatrix M a x 2 ν) := by
  simp only [Fin.sum_univ_four]
  simp only [kerrFrameR, kerrFrameRUpper]
  norm_num; ring

/-! ## Cartan's Second Structure Equation for Kerr Spacetime -/

private theorem fin4_mk_0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
private theorem fin4_mk_1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
private theorem fin4_mk_2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
private theorem fin4_mk_3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl

private theorem kerr_curvFormLower_01 (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (μ ν : Fin 4) (hμν : μ < ν) :
    (kerrCoframe M a).curvFormLower 0 1 μ ν x =
      ∑ c : Fin 4, ∑ d : Fin 4,
        kerrFrameR M a x 0 1 c d *
          (kerrCoframe M a).coframe x c μ * (kerrCoframe M a).coframe x d ν := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < kerrDelta M a (x 1) := hx.2.1
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (kerrDelta M a (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  have hsin2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  have hsig0 : sigDiag 3 (-1) 0 = -1 := rfl
  rw [show (kerrCoframe M a).coframe = kerrCoframeMatrix M a from rfl, kerr_rhs_01]
  unfold OrthonormalCoframe.curvFormLower OrthonormalCoframe.curvForm
  rw [hsig0]
  simp_rw [kerr_connForm_eq M a hx]
  fin_cases μ <;> fin_cases ν <;> try (exfalso; revert hμν; decide)
  all_goals dsimp only; simp only [fin4_mk_0, fin4_mk_1, fin4_mk_2, fin4_mk_3]
  · -- (0, 1)
    rw [partialDeriv_kerrConn_const_zero M a hx 0 1 0 1 rfl, partialDeriv_conn_010_r M a hx]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    field_simp [hS_ne, hsS, hsD]; ring
  · -- (0, 2)
    rw [partialDeriv_kerrConn_const_zero M a hx 0 1 0 2 rfl, partialDeriv_conn_010_th M a hx]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    field_simp [hS_ne, hsS, hsD]; ring
  · -- (0, 3)
    rw [partialDeriv_kerrConn_zero M a hx 0 1 3, partialDeriv_kerrConn_three M a hx 0 1 0]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    ring
  · -- (1, 2)
    rw [partialDeriv_kerrConn_const_zero M a hx 0 1 1 2 rfl,
        partialDeriv_kerrConn_const_zero M a hx 0 1 2 1 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    field_simp [hS_ne, hsS, hsD]; ring
  · -- (1, 3)
    rw [partialDeriv_conn_013_r M a hx, partialDeriv_kerrConn_const_zero M a hx 0 1 3 1 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring_nf; unfold kerrSigma; ring
  · -- (2, 3)
    rw [partialDeriv_conn_013_th M a hx, partialDeriv_kerrConn_const_zero M a hx 0 1 3 2 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hD)]
    unfold kerrSigma kerrDelta
    rw [show Real.sin (x 2) ^ 3 = Real.sin (x 2) * Real.sin (x 2) ^ 2 by ring, hsin2]
    ring

private theorem kerr_curvFormLower_02 (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (μ ν : Fin 4) (hμν : μ < ν) :
    (kerrCoframe M a).curvFormLower 0 2 μ ν x =
      ∑ c : Fin 4, ∑ d : Fin 4,
        kerrFrameR M a x 0 2 c d *
          (kerrCoframe M a).coframe x c μ * (kerrCoframe M a).coframe x d ν := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < kerrDelta M a (x 1) := hx.2.1
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (kerrDelta M a (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  have hsin2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  have hsig0 : sigDiag 3 (-1) 0 = -1 := rfl
  rw [show (kerrCoframe M a).coframe = kerrCoframeMatrix M a from rfl, kerr_rhs_02]
  unfold OrthonormalCoframe.curvFormLower OrthonormalCoframe.curvForm
  rw [hsig0]
  simp_rw [kerr_connForm_eq M a hx]
  fin_cases μ <;> fin_cases ν <;> try (exfalso; revert hμν; decide)
  all_goals dsimp only; simp only [fin4_mk_0, fin4_mk_1, fin4_mk_2, fin4_mk_3]
  · -- (0, 1)
    rw [partialDeriv_kerrConn_const_zero M a hx 0 2 0 1 rfl,
        partialDeriv_kerrConn_const_zero M a hx 0 2 1 0 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring
  · -- (0, 2)
    rw [partialDeriv_kerrConn_const_zero M a hx 0 2 0 2 rfl,
        partialDeriv_kerrConn_const_zero M a hx 0 2 2 0 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring
  · -- (0, 3)
    rw [partialDeriv_kerrConn_zero M a hx 0 2 3,
        partialDeriv_kerrConn_const_zero M a hx 0 2 3 0 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    ring
  · -- (1, 2)
    rw [partialDeriv_kerrConn_const_zero M a hx 0 2 1 2 rfl,
        partialDeriv_kerrConn_const_zero M a hx 0 2 2 1 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    ring
  · -- (1, 3)
    rw [partialDeriv_conn_023_r M a hx, partialDeriv_kerrConn_const_zero M a hx 0 2 3 1 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    unfold kerrSigma kerrDelta
    rw [show Real.sin (x 2) ^ 3 = Real.sin (x 2) * Real.sin (x 2) ^ 2 by ring, hsin2]
    ring
  · -- (2, 3)
    rw [partialDeriv_conn_023_th M a hx, partialDeriv_kerrConn_const_zero M a hx 0 2 3 2 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    unfold kerrSigma
    rw [hsin2]
    ring

private theorem kerr_curvFormLower_03 (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (μ ν : Fin 4) (hμν : μ < ν) :
    (kerrCoframe M a).curvFormLower 0 3 μ ν x =
      ∑ c : Fin 4, ∑ d : Fin 4,
        kerrFrameR M a x 0 3 c d *
          (kerrCoframe M a).coframe x c μ * (kerrCoframe M a).coframe x d ν := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < kerrDelta M a (x 1) := hx.2.1
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (kerrDelta M a (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  have hsin2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  have hsig0 : sigDiag 3 (-1) 0 = -1 := rfl
  rw [show (kerrCoframe M a).coframe = kerrCoframeMatrix M a from rfl, kerr_rhs_03]
  unfold OrthonormalCoframe.curvFormLower OrthonormalCoframe.curvForm
  rw [hsig0]
  simp_rw [kerr_connForm_eq M a hx]
  fin_cases μ <;> fin_cases ν <;> try (exfalso; revert hμν; decide)
  all_goals dsimp only; simp only [fin4_mk_0, fin4_mk_1, fin4_mk_2, fin4_mk_3]
  · -- (0, 1)
    rw [partialDeriv_kerrConn_zero M a hx 0 3 1,
        partialDeriv_kerrConn_const_zero M a hx 0 3 1 0 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    ring
  · -- (0, 2)
    rw [partialDeriv_kerrConn_zero M a hx 0 3 2,
        partialDeriv_kerrConn_const_zero M a hx 0 3 2 0 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    ring
  · -- (0, 3)
    rw [partialDeriv_kerrConn_const_zero M a hx 0 3 0 3 rfl,
        partialDeriv_kerrConn_const_zero M a hx 0 3 3 0 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hS)]
    unfold kerrSigma
    rw [show Real.sin (x 2) ^ 3 = Real.sin (x 2) * Real.sin (x 2) ^ 2 by ring, hsin2]
    ring
  · -- (1, 2)
    rw [partialDeriv_conn_032_r M a hx, partialDeriv_conn_031_th M a hx]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hS)]
    unfold kerrSigma kerrDelta
    rw [hsin2]
    ring
  · -- (1, 3)
    rw [partialDeriv_kerrConn_const_zero M a hx 0 3 1 3 rfl,
        partialDeriv_kerrConn_three M a hx 0 3 1]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    ring
  · -- (2, 3)
    rw [partialDeriv_kerrConn_const_zero M a hx 0 3 2 3 rfl,
        partialDeriv_kerrConn_three M a hx 0 3 2]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    ring

private theorem kerr_curvFormLower_12 (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (μ ν : Fin 4) (hμν : μ < ν) :
    (kerrCoframe M a).curvFormLower 1 2 μ ν x =
      ∑ c : Fin 4, ∑ d : Fin 4,
        kerrFrameR M a x 1 2 c d *
          (kerrCoframe M a).coframe x c μ * (kerrCoframe M a).coframe x d ν := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < kerrDelta M a (x 1) := hx.2.1
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (kerrDelta M a (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  have hsin2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  have hsig1 : sigDiag 3 (-1) 1 = 1 := rfl
  rw [show (kerrCoframe M a).coframe = kerrCoframeMatrix M a from rfl, kerr_rhs_12]
  unfold OrthonormalCoframe.curvFormLower OrthonormalCoframe.curvForm
  rw [hsig1]
  simp_rw [kerr_connForm_eq M a hx]
  fin_cases μ <;> fin_cases ν <;> try (exfalso; revert hμν; decide)
  all_goals dsimp only; simp only [fin4_mk_0, fin4_mk_1, fin4_mk_2, fin4_mk_3]
  · -- (0, 1)
    rw [partialDeriv_kerrConn_zero M a hx 1 2 1,
        partialDeriv_kerrConn_const_zero M a hx 1 2 1 0 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    ring
  · -- (0, 2)
    rw [partialDeriv_kerrConn_zero M a hx 1 2 2,
        partialDeriv_kerrConn_const_zero M a hx 1 2 2 0 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    ring
  · -- (0, 3)
    rw [partialDeriv_kerrConn_const_zero M a hx 1 2 0 3 rfl,
        partialDeriv_kerrConn_const_zero M a hx 1 2 3 0 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hS)]
    unfold kerrSigma
    rw [show Real.sin (x 2) ^ 3 = Real.sin (x 2) * Real.sin (x 2) ^ 2 by ring, hsin2]
    ring
  · -- (1, 2)
    rw [partialDeriv_conn_122_r M a hx, partialDeriv_conn_121_th M a hx]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hS)]
    unfold kerrSigma kerrDelta
    rw [hsin2]
    ring
  · -- (1, 3)
    rw [partialDeriv_kerrConn_const_zero M a hx 1 2 1 3 rfl,
        partialDeriv_kerrConn_three M a hx 1 2 1]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    ring
  · -- (2, 3)
    rw [partialDeriv_kerrConn_const_zero M a hx 1 2 2 3 rfl,
        partialDeriv_kerrConn_three M a hx 1 2 2]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    ring

private theorem kerr_curvFormLower_13 (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (μ ν : Fin 4) (hμν : μ < ν) :
    (kerrCoframe M a).curvFormLower 1 3 μ ν x =
      ∑ c : Fin 4, ∑ d : Fin 4,
        kerrFrameR M a x 1 3 c d *
          (kerrCoframe M a).coframe x c μ * (kerrCoframe M a).coframe x d ν := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < kerrDelta M a (x 1) := hx.2.1
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (kerrDelta M a (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  have hsin2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  have hsig1 : sigDiag 3 (-1) 1 = 1 := rfl
  rw [show (kerrCoframe M a).coframe = kerrCoframeMatrix M a from rfl, kerr_rhs_13]
  unfold OrthonormalCoframe.curvFormLower OrthonormalCoframe.curvForm
  rw [hsig1]
  simp_rw [kerr_connForm_eq M a hx]
  fin_cases μ <;> fin_cases ν <;> try (exfalso; revert hμν; decide)
  all_goals dsimp only; simp only [fin4_mk_0, fin4_mk_1, fin4_mk_2, fin4_mk_3]
  · -- (0, 1)
    rw [partialDeriv_kerrConn_const_zero M a hx 1 3 0 1 rfl,
        partialDeriv_kerrConn_const_zero M a hx 1 3 1 0 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring
  · -- (0, 2)
    rw [partialDeriv_kerrConn_const_zero M a hx 1 3 0 2 rfl,
        partialDeriv_kerrConn_const_zero M a hx 1 3 2 0 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring
  · -- (0, 3)
    rw [partialDeriv_kerrConn_zero M a hx 1 3 3,
        partialDeriv_kerrConn_const_zero M a hx 1 3 3 0 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    ring
  · -- (1, 2)
    rw [partialDeriv_kerrConn_const_zero M a hx 1 3 1 2 rfl,
        partialDeriv_kerrConn_const_zero M a hx 1 3 2 1 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    ring
  · -- (1, 3)
    rw [partialDeriv_conn_133_r M a hx, partialDeriv_kerrConn_const_zero M a hx 1 3 3 1 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    unfold kerrSigma kerrDelta
    rw [show Real.sin (x 2) ^ 3 = Real.sin (x 2) * Real.sin (x 2) ^ 2 by ring, hsin2]
    ring
  · -- (2, 3)
    rw [partialDeriv_conn_133_th M a hx, partialDeriv_kerrConn_const_zero M a hx 1 3 3 2 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    unfold kerrSigma
    rw [hsin2]
    ring

private theorem kerr_curvFormLower_23 (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (μ ν : Fin 4) (hμν : μ < ν) :
    (kerrCoframe M a).curvFormLower 2 3 μ ν x =
      ∑ c : Fin 4, ∑ d : Fin 4,
        kerrFrameR M a x 2 3 c d *
          (kerrCoframe M a).coframe x c μ * (kerrCoframe M a).coframe x d ν := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < kerrDelta M a (x 1) := hx.2.1
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (kerrDelta M a (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  have hsin2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  have hsig2 : sigDiag 3 (-1) 2 = 1 := rfl
  rw [show (kerrCoframe M a).coframe = kerrCoframeMatrix M a from rfl, kerr_rhs_23]
  unfold OrthonormalCoframe.curvFormLower OrthonormalCoframe.curvForm
  rw [hsig2]
  simp_rw [kerr_connForm_eq M a hx]
  fin_cases μ <;> fin_cases ν <;> try (exfalso; revert hμν; decide)
  all_goals dsimp only; simp only [fin4_mk_0, fin4_mk_1, fin4_mk_2, fin4_mk_3]
  · -- (0, 1)
    rw [partialDeriv_kerrConn_const_zero M a hx 2 3 0 1 rfl, partialDeriv_conn_230_r M a hx]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    field_simp [hS_ne, hsS, hsD]; ring
  · -- (0, 2)
    rw [partialDeriv_kerrConn_const_zero M a hx 2 3 0 2 rfl, partialDeriv_conn_230_th M a hx]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    field_simp [hS_ne, hsS, hsD]; ring
  · -- (0, 3)
    rw [partialDeriv_kerrConn_zero M a hx 2 3 3, partialDeriv_kerrConn_three M a hx 2 3 0]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    ring
  · -- (1, 2)
    rw [partialDeriv_kerrConn_const_zero M a hx 2 3 1 2 rfl,
        partialDeriv_kerrConn_const_zero M a hx 2 3 2 1 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    field_simp [hS_ne, hsS, hsD]; ring
  · -- (1, 3)
    rw [partialDeriv_conn_233_r M a hx, partialDeriv_kerrConn_const_zero M a hx 2 3 3 1 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    unfold kerrSigma
    rw [hsin2]
    ring
  · -- (2, 3)
    rw [partialDeriv_conn_233_th M a hx, partialDeriv_kerrConn_const_zero M a hx 2 3 3 2 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [kerrSpinConn, kerrCoframeMatrix, Matrix.of_apply, kerrCurvI, kerrCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hD)]
    unfold kerrSigma kerrDelta
    rw [show Real.sin (x 2) ^ 3 = Real.sin (x 2) * Real.sin (x 2) ^ 2 by ring, hsin2]
    ring

/-- Full Cartan second structure equation for Kerr spacetime: the lowered curvature 2-form
`Ω_{pqμν}` expands in the Carter coframe with frame curvature components `kerrFrameR`. -/
theorem kerr_curvFormLower_eq (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (p q μ ν : Fin 4) :
    (kerrCoframe M a).curvFormLower p q μ ν x =
      ∑ c : Fin 4, ∑ d : Fin 4,
        kerrFrameR M a x p q c d *
          (kerrCoframe M a).coframe x c μ * (kerrCoframe M a).coframe x d ν := by
  have hS_rhs_coord : ∀ a' b' μ' ν' : Fin 4,
      (∑ c : Fin 4, ∑ d : Fin 4, kerrFrameR M a x a' b' c d *
          (kerrCoframe M a).coframe x c μ' * (kerrCoframe M a).coframe x d ν') =
      -(∑ c : Fin 4, ∑ d : Fin 4, kerrFrameR M a x a' b' c d *
          (kerrCoframe M a).coframe x c ν' * (kerrCoframe M a).coframe x d μ') := by
    intro a' b' μ' ν'
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [kerrFrameR_antisymm_last M a x a' b' c d]
    ring
  have hS_rhs_frame : ∀ a' b' μ' ν' : Fin 4,
      (∑ c : Fin 4, ∑ d : Fin 4, kerrFrameR M a x a' b' c d *
          (kerrCoframe M a).coframe x c μ' * (kerrCoframe M a).coframe x d ν') =
      -(∑ c : Fin 4, ∑ d : Fin 4, kerrFrameR M a x b' a' c d *
          (kerrCoframe M a).coframe x c μ' * (kerrCoframe M a).coframe x d ν') := by
    intro a' b' μ' ν'
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [kerrFrameR_antisymm_first M a x a' b' c d]
    ring
  have hlt_both : ∀ p' q' μ' ν' : Fin 4, p' < q' → μ' < ν' →
      (kerrCoframe M a).curvFormLower p' q' μ' ν' x =
        ∑ c : Fin 4, ∑ d : Fin 4,
          kerrFrameR M a x p' q' c d *
            (kerrCoframe M a).coframe x c μ' * (kerrCoframe M a).coframe x d ν' := by
    intro p' q' μ' ν' hpq hμν
    fin_cases p' <;> fin_cases q' <;> try (exfalso; revert hpq; decide)
    · exact kerr_curvFormLower_01 M a hx μ' ν' hμν
    · exact kerr_curvFormLower_02 M a hx μ' ν' hμν
    · exact kerr_curvFormLower_03 M a hx μ' ν' hμν
    · exact kerr_curvFormLower_12 M a hx μ' ν' hμν
    · exact kerr_curvFormLower_13 M a hx μ' ν' hμν
    · exact kerr_curvFormLower_23 M a hx μ' ν' hμν
  have hlt_frame : ∀ p' q' μ' ν' : Fin 4, p' < q' →
      (kerrCoframe M a).curvFormLower p' q' μ' ν' x =
        ∑ c : Fin 4, ∑ d : Fin 4,
          kerrFrameR M a x p' q' c d *
            (kerrCoframe M a).coframe x c μ' * (kerrCoframe M a).coframe x d ν' := by
    intro p' q' μ' ν' hpq
    rcases lt_trichotomy μ' ν' with h | rfl | h
    · exact hlt_both p' q' μ' ν' hpq h
    · have hl := (kerrCoframe M a).curvFormLower_antisymm_coord p' q' μ' μ' x
      have hr := hS_rhs_coord p' q' μ' μ'
      linarith
    · rw [(kerrCoframe M a).curvFormLower_antisymm_coord p' q' μ' ν' x,
          hlt_both p' q' ν' μ' hpq h, hS_rhs_coord p' q' μ' ν']
  rcases lt_trichotomy p q with h | rfl | h
  · exact hlt_frame p q μ ν h
  · have hl := (kerrCoframe M a).curvFormLower_antisymm_frame hx (kerrCoframe_isSmooth M a) p p μ ν
    have hr := hS_rhs_frame p p μ ν
    linarith
  · rw [(kerrCoframe M a).curvFormLower_antisymm_frame hx (kerrCoframe_isSmooth M a) p q μ ν,
        hlt_frame q p μ ν h, hS_rhs_frame p q μ ν]

/-! ## Headline Vacuum and Kretschmann Curvature Theorems -/

/-- Every frame-basis Ricci contraction `∑ a, η_a R_{abad}` vanishes identically in Kerr spacetime. -/
theorem kerrFrameR_ricci_zero (M a : ℝ) (x : Fin 4 → ℝ) (b d : Fin 4) :
    ∑ p : Fin 4, sigDiag 3 (-1) p * kerrFrameR M a x p b p d = 0 := by
  have hs0 : sigDiag 3 (-1) 0 = -1 := rfl
  have hs1 : sigDiag 3 (-1) 1 = 1 := rfl
  have hs2 : sigDiag 3 (-1) 2 = 1 := rfl
  have hs3 : sigDiag 3 (-1) 3 = 1 := rfl
  fin_cases b <;> fin_cases d <;>
    simp [Fin.sum_univ_four, kerrFrameR, kerrFrameRUpper, hs0, hs1, hs2, hs3] <;> ring

/-- **Kerr spacetime is Ricci-flat**: `R_{μν}(x) = 0` everywhere on `kerrDomain M a`. -/
theorem kerr_ricci_zero (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (μ ν : Fin 4) :
    (kerrMetric M a).ricci μ ν x = 0 := by
  rw [(kerrCoframe M a).ricci_eq_sum_frameR hx (kerrCoframe_isSmooth M a)
    (kerrFrameR M a x) (kerr_curvFormLower_eq M a hx) μ ν]
  simp [kerrFrameR_ricci_zero]

/-- **Kerr spacetime has vanishing Ricci scalar**: `R(x) = 0` everywhere on `kerrDomain M a`. -/
theorem kerr_scalarCurvature_zero (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).scalarCurvature x = 0 := by
  unfold MetricField.scalarCurvature
  simp [kerr_ricci_zero M a hx]

/-- **Kerr spacetime is a vacuum solution of Einstein's equations**:
`G_{μν}(x) = 0` everywhere on `kerrDomain M a`. -/
theorem kerr_einstein_zero (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (μ ν : Fin 4) :
    (kerrMetric M a).einstein μ ν x = 0 := by
  unfold MetricField.einstein
  rw [kerr_ricci_zero M a hx μ ν, kerr_scalarCurvature_zero M a hx]
  ring

private theorem kerrFrameR_kretschmann_pair (M a : ℝ) (x : Fin 4 → ℝ) (p q : Fin 4) :
    ∑ c : Fin 4, ∑ d : Fin 4,
      sigDiag 3 (-1) p * sigDiag 3 (-1) q * sigDiag 3 (-1) c * sigDiag 3 (-1) d *
        (kerrFrameR M a x p q c d) ^ 2 =
      if p = q then 0
      else if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then
        8 * kerrCurvI M a (x 1) (x 2) ^ 2 - 8 * kerrCurvJ M a (x 1) (x 2) ^ 2
      else
        2 * kerrCurvI M a (x 1) (x 2) ^ 2 - 2 * kerrCurvJ M a (x 1) (x 2) ^ 2 := by
  have hs0 : sigDiag 3 (-1) 0 = -1 := rfl
  have hs1 : sigDiag 3 (-1) 1 = 1 := rfl
  have hs2 : sigDiag 3 (-1) 2 = 1 := rfl
  have hs3 : sigDiag 3 (-1) 3 = 1 := rfl
  fin_cases p <;> fin_cases q <;>
    simp [Fin.sum_univ_four, kerrFrameR, kerrFrameRUpper, hs0, hs1, hs2, hs3] <;> ring

/-- **Exact Kretschmann scalar of Kerr spacetime**:
`K(x) = 48 M² (r⁶ - 15 r⁴ a² cos²θ + 15 r² a⁴ cos⁴θ - a⁶ cos⁶θ) / Σ(r, θ)⁶`. -/
theorem kerr_kretschmann (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).kretschmann x =
      48 * M ^ 2 *
        ((x 1) ^ 6 - 15 * (x 1) ^ 4 * a ^ 2 * Real.cos (x 2) ^ 2 +
          15 * (x 1) ^ 2 * a ^ 4 * Real.cos (x 2) ^ 4 - a ^ 6 * Real.cos (x 2) ^ 6) /
        (kerrSigma a (x 1) (x 2)) ^ 6 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  rw [(kerrCoframe M a).kretschmann_eq_sum_frameR hx (kerrCoframe_isSmooth M a)
    (kerrFrameR M a x) (kerr_curvFormLower_eq M a hx)]
  have hpair :
      (∑ p : Fin 4, ∑ q : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        sigDiag 3 (-1) p * sigDiag 3 (-1) q * sigDiag 3 (-1) c * sigDiag 3 (-1) d *
          (kerrFrameR M a x p q c d) ^ 2) =
      ∑ p : Fin 4, ∑ q : Fin 4,
        if p = q then (0 : ℝ)
        else if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then
          8 * kerrCurvI M a (x 1) (x 2) ^ 2 - 8 * kerrCurvJ M a (x 1) (x 2) ^ 2
        else
          2 * kerrCurvI M a (x 1) (x 2) ^ 2 - 2 * kerrCurvJ M a (x 1) (x 2) ^ 2 :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      kerrFrameR_kretschmann_pair M a x p q
  rw [hpair]
  have hsum :
      (∑ p : Fin 4, ∑ q : Fin 4,
        if p = q then (0 : ℝ)
        else if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then
          8 * kerrCurvI M a (x 1) (x 2) ^ 2 - 8 * kerrCurvJ M a (x 1) (x 2) ^ 2
        else
          2 * kerrCurvI M a (x 1) (x 2) ^ 2 - 2 * kerrCurvJ M a (x 1) (x 2) ^ 2) =
      48 * (kerrCurvI M a (x 1) (x 2) ^ 2 - kerrCurvJ M a (x 1) (x 2) ^ 2) := by
    simp only [Fin.sum_univ_four]
    norm_num
    ring
  rw [hsum]
  unfold kerrCurvI kerrCurvJ
  field_simp [hS]
  ring

/-- Non-emptiness of `kerrDomain M a` at every exterior radius `r > |M| + √(M² + a²) + 1`. -/
theorem kerr_exists_point (M a r : ℝ) (hr : |M| + Real.sqrt (M ^ 2 + a ^ 2) + 1 < r) :
    ∃ x ∈ kerrDomain M a, x 1 = r := by
  refine ⟨![0, r, Real.pi / 2, 0], ?_, rfl⟩
  have habs : 0 ≤ |M| := abs_nonneg M
  have hsqrt : 0 ≤ Real.sqrt (M ^ 2 + a ^ 2) := Real.sqrt_nonneg _
  have hr_pos : 0 < r := by linarith
  have hM_le : M ≤ |M| := le_abs_self M
  have hrM : Real.sqrt (M ^ 2 + a ^ 2) < r - M := by linarith
  have hsq : M ^ 2 + a ^ 2 < (r - M) ^ 2 := by
    have h1 := mul_self_lt_mul_self hsqrt hrM
    rw [Real.mul_self_sqrt (by positivity)] at h1
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- 0 < kerrSigma a r (π / 2)
    change 0 < kerrSigma a r (Real.pi / 2)
    unfold kerrSigma
    rw [Real.cos_pi_div_two]
    nlinarith
  · -- 0 < kerrDelta M a r
    change 0 < kerrDelta M a r
    unfold kerrDelta
    nlinarith [sq_nonneg a]
  · -- Real.sin (π / 2) ≠ 0
    change Real.sin (Real.pi / 2) ≠ 0
    rw [Real.sin_pi_div_two]
    exact one_ne_zero

end PseudoRiemannian
