import PseudoRiemannian.Solutions.KerrNewmanTetrad

/-!
# Kerr–Newman spacetime: curvature and the electrovacuum-form Ricci tensor

Curvature of the Kerr–Newman metric `knMetric M a Q` in Boyer–Lindquist coordinates, from the
Carter spin connection `knSpinConn` (`KerrNewmanTetrad.lean`) and Cartan's second structure
equation, following `Kerr.lean`.

## Main results

* `knFrameR`: the Carter-frame Riemann tensor `R_{abcd}`: the Kerr Weyl pattern with
  `I + i J = -Ψ₂ = (M ζ - Q²) ζ² / Σ³` (`ζ = r + i a cos θ`), plus the trace-free Ricci part,
  which adds `Q² / Σ²` to `R_{0101}` and `R_{2323}`.
* `kn_curvFormLower_eq`: Cartan's second structure equation on `knDomain M a Q`.
* `knFrameR_ricci`: frame Ricci tensor `R_{ab} = (Q² / Σ²) diag(1, -1, 1, 1)`.
* `kn_ricci_eq`: `R_{μν} = (Q² / Σ²) (e⁰_μ e⁰_ν - e¹_μ e¹_ν + e²_μ e²_ν + e³_μ e³_ν)`.
* `kn_scalarCurvature_zero`, `kn_einstein_eq_ricci`: `R = 0` and `G_{μν} = R_{μν}`.
* `kn_kretschmann`: `K = 48 (I² - J²) + 8 Q⁴ / Σ⁴ = 48 Re Ψ₂² + 8 Q⁴ / Σ⁴`.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix
/-! ## Partial Derivatives of the Carter Spin Connection -/

private theorem knSpinConn_eq_r_th (M a Q : ℝ) (c d ν : Fin 4) (y : Fin 4 → ℝ) :
    knSpinConn M a Q c d ν y = knSpinConn M a Q c d ν ![0, y 1, y 2, 0] := by
  fin_cases c <;> fin_cases d <;> fin_cases ν <;> rfl

private theorem knSpinConn_differentiableAt (M a Q : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ knDomain M a Q) (c d ν : Fin 4) :
    DifferentiableAt ℝ (knSpinConn M a Q c d ν) x := by
  have hd : DifferentiableAt ℝ ((knCoframe M a Q).connForm c d ν) x :=
    (knCoframe M a Q).differentiableAt_connForm hx (knCoframe_isSmooth M a Q) c d ν
  have hev : (knCoframe M a Q).connForm c d ν =ᶠ[nhds x] knSpinConn M a Q c d ν :=
    Filter.eventuallyEq_of_mem ((isOpen_knDomain M a Q).mem_nhds hx)
      (fun _ hy => kn_connForm_eq M a Q hy c d ν)
  exact (hev.differentiableAt_iff).mp hd

private theorem partialDeriv_knConn_eq (M a Q : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ knDomain M a Q) (c d μ ν : Fin 4) :
    partialDeriv μ ((knCoframe M a Q).connForm c d ν) x =
      partialDeriv μ (knSpinConn M a Q c d ν) x :=
  partialDeriv_congr_on μ (isOpen_knDomain M a Q) hx
    (fun _ hy => kn_connForm_eq M a Q hy c d ν)

private theorem partialDeriv_knConn_zero (M a Q : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ knDomain M a Q) (c d ν : Fin 4) :
    partialDeriv 0 ((knCoframe M a Q).connForm c d ν) x = 0 := by
  rw [partialDeriv_knConn_eq M a Q hx c d 0 ν]
  have heq : knSpinConn M a Q c d ν = fun y => knSpinConn M a Q c d ν ![0, y 1, y 2, 0] :=
    funext (knSpinConn_eq_r_th M a Q c d ν)
  rw [heq]
  exact partialDeriv_r_th_zero (F := fun r θ => knSpinConn M a Q c d ν ![0, r, θ, 0])
    (heq ▸ knSpinConn_differentiableAt M a Q hx c d ν)

private theorem partialDeriv_knConn_three (M a Q : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ knDomain M a Q) (c d ν : Fin 4) :
    partialDeriv 3 ((knCoframe M a Q).connForm c d ν) x = 0 := by
  rw [partialDeriv_knConn_eq M a Q hx c d 3 ν]
  have heq : knSpinConn M a Q c d ν = fun y => knSpinConn M a Q c d ν ![0, y 1, y 2, 0] :=
    funext (knSpinConn_eq_r_th M a Q c d ν)
  rw [heq]
  exact partialDeriv_r_th_three (F := fun r θ => knSpinConn M a Q c d ν ![0, r, θ, 0])
    (heq ▸ knSpinConn_differentiableAt M a Q hx c d ν)

private theorem partialDeriv_knConn_one (M a Q : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ knDomain M a Q) (c d ν : Fin 4) {val : ℝ}
    (hd : HasDerivAt (fun r => knSpinConn M a Q c d ν ![0, r, x 2, 0]) val (x 1)) :
    partialDeriv 1 ((knCoframe M a Q).connForm c d ν) x = val := by
  rw [partialDeriv_knConn_eq M a Q hx c d 1 ν]
  have heq : knSpinConn M a Q c d ν = fun y => knSpinConn M a Q c d ν ![0, y 1, y 2, 0] :=
    funext (knSpinConn_eq_r_th M a Q c d ν)
  rw [heq]
  exact partialDeriv_r_th_one (F := fun r θ => knSpinConn M a Q c d ν ![0, r, θ, 0])
    (heq ▸ knSpinConn_differentiableAt M a Q hx c d ν) hd

private theorem partialDeriv_knConn_two (M a Q : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ knDomain M a Q) (c d ν : Fin 4) {val : ℝ}
    (hd : HasDerivAt (fun θ => knSpinConn M a Q c d ν ![0, x 1, θ, 0]) val (x 2)) :
    partialDeriv 2 ((knCoframe M a Q).connForm c d ν) x = val := by
  rw [partialDeriv_knConn_eq M a Q hx c d 2 ν]
  have heq : knSpinConn M a Q c d ν = fun y => knSpinConn M a Q c d ν ![0, y 1, y 2, 0] :=
    funext (knSpinConn_eq_r_th M a Q c d ν)
  rw [heq]
  exact partialDeriv_r_th_two (F := fun r θ => knSpinConn M a Q c d ν ![0, r, θ, 0])
    (heq ▸ knSpinConn_differentiableAt M a Q hx c d ν) hd

private theorem partialDeriv_knConn_const_zero (M a Q : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ knDomain M a Q) (c d μ ν : Fin 4)
    (h0 : knSpinConn M a Q c d ν = fun _ => 0) :
    partialDeriv μ ((knCoframe M a Q).connForm c d ν) x = 0 := by
  rw [partialDeriv_knConn_eq M a Q hx c d μ ν, h0]
  exact partialDeriv_const μ 0 x

/-! ### Auxiliary 1-Variable `HasDerivAt` Lemmas for `Σ²` -/

private theorem hasDerivAt_knSigma_sq_r (a r θ : ℝ) :
    HasDerivAt (fun r' => kerrSigma a r' θ ^ 2) (4 * r * kerrSigma a r θ) r := by
  have h := (hasDerivAt_kerrSigma_r a r θ).pow 2
  convert h using 1
  norm_num
  ring

private theorem hasDerivAt_knSigma_sq_th (a r θ : ℝ) :
    HasDerivAt (fun θ' => kerrSigma a r θ' ^ 2)
      (-4 * a ^ 2 * Real.cos θ * Real.sin θ * kerrSigma a r θ) θ := by
  have h := (hasDerivAt_kerrSigma_th a r θ).pow 2
  convert h using 1
  norm_num
  ring

/-! ### The 16 Required Partial Derivatives of `knSpinConn` -/

private theorem partialDeriv_knSpin_010_r (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 1 ((knCoframe M a Q).connForm 0 1 0) x =
      ((2 * M * x 1 - Q ^ 2) * kerrSigma a (x 1) (x 2) -
          4 * x 1 * (M * (x 1 ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2) - Q ^ 2 * x 1)) /
        kerrSigma a (x 1) (x 2) ^ 3 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  refine partialDeriv_knConn_one M a Q hx 0 1 0 ?_
  have hnum := (((hasDerivAt_pow 2 (x 1)).sub
    (hasDerivAt_const (x 1) (a ^ 2 * Real.cos (x 2) ^ 2))).const_mul M).sub
    ((hasDerivAt_id (x 1)).const_mul (Q ^ 2))
  have hd := hnum.div (hasDerivAt_knSigma_sq_r a (x 1) (x 2)) (pow_ne_zero 2 hS)
  convert hd using 1
  · ext r; simp [knSpinConn]
  · simp only [Pi.sub_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hS]
    ring

private theorem partialDeriv_knSpin_010_th (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 2 ((knCoframe M a Q).connForm 0 1 0) x =
      (2 * M * a ^ 2 * Real.cos (x 2) * Real.sin (x 2) * kerrSigma a (x 1) (x 2) +
          4 * a ^ 2 * Real.cos (x 2) * Real.sin (x 2) *
            (M * (x 1 ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2) - Q ^ 2 * x 1)) /
        kerrSigma a (x 1) (x 2) ^ 3 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  refine partialDeriv_knConn_two M a Q hx 0 1 0 ?_
  have hcos2 := (Real.hasDerivAt_cos (x 2)).pow 2
  have hnum := (((hasDerivAt_const (x 2) (x 1 ^ 2)).sub (hcos2.const_mul (a ^ 2))).const_mul M).sub
    (hasDerivAt_const (x 2) (Q ^ 2 * x 1))
  have hd := hnum.div (hasDerivAt_knSigma_sq_th a (x 1) (x 2)) (pow_ne_zero 2 hS)
  convert hd using 1
  · ext θ; simp [knSpinConn]
  · simp only [Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
    field_simp [hS]
    ring

private theorem partialDeriv_knSpin_013_r (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 1 ((knCoframe M a Q).connForm 0 1 3) x =
      (-a * Real.sin (x 2) ^ 2 * (kerrSigma a (x 1) (x 2) + 2 * x 1 ^ 2 + 2 * M * x 1 - Q ^ 2) *
            kerrSigma a (x 1) (x 2) +
          4 * x 1 * a * Real.sin (x 2) ^ 2 *
            (x 1 * kerrSigma a (x 1) (x 2) + M * (x 1 ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2) -
              Q ^ 2 * x 1)) /
        kerrSigma a (x 1) (x 2) ^ 3 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  refine partialDeriv_knConn_one M a Q hx 0 1 3 ?_
  have hrS := (hasDerivAt_id (x 1)).mul (hasDerivAt_kerrSigma_r a (x 1) (x 2))
  have hM := ((hasDerivAt_pow 2 (x 1)).sub
    (hasDerivAt_const (x 1) (a ^ 2 * Real.cos (x 2) ^ 2))).const_mul M
  have hQ := (hasDerivAt_id (x 1)).const_mul (Q ^ 2)
  have hnum := ((hrS.add hM).sub hQ).const_mul (-a * Real.sin (x 2) ^ 2)
  have hd := hnum.div (hasDerivAt_knSigma_sq_r a (x 1) (x 2)) (pow_ne_zero 2 hS)
  convert hd using 1
  · ext r; simp [knSpinConn]
  · simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub,
      pow_one]
    field_simp [hS]
    ring

private theorem partialDeriv_knSpin_013_th (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 2 ((knCoframe M a Q).connForm 0 1 3) x =
      ((-2 * a * Real.sin (x 2) * Real.cos (x 2) *
              (x 1 * kerrSigma a (x 1) (x 2) + M * (x 1 ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2) -
                Q ^ 2 * x 1) -
            a * Real.sin (x 2) ^ 2 *
              (-2 * a ^ 2 * x 1 * Real.cos (x 2) * Real.sin (x 2) +
                2 * M * a ^ 2 * Real.cos (x 2) * Real.sin (x 2))) *
            kerrSigma a (x 1) (x 2) -
          4 * a ^ 3 * Real.cos (x 2) * Real.sin (x 2) ^ 3 *
            (x 1 * kerrSigma a (x 1) (x 2) + M * (x 1 ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2) -
              Q ^ 2 * x 1)) /
        kerrSigma a (x 1) (x 2) ^ 3 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  refine partialDeriv_knConn_two M a Q hx 0 1 3 ?_
  have hsin2 := (Real.hasDerivAt_sin (x 2)).pow 2
  have hcos2 := (Real.hasDerivAt_cos (x 2)).pow 2
  have hfac1 := hsin2.const_mul (-a)
  have hfac2 := (((hasDerivAt_kerrSigma_th a (x 1) (x 2)).const_mul (x 1)).add
    (((hasDerivAt_const (x 2) (x 1 ^ 2)).sub (hcos2.const_mul (a ^ 2))).const_mul M)).sub
    (hasDerivAt_const (x 2) (Q ^ 2 * x 1))
  have hnum := hfac1.mul hfac2
  have hd := hnum.div (hasDerivAt_knSigma_sq_th a (x 1) (x 2)) (pow_ne_zero 2 hS)
  convert hd using 1
  · ext θ; simp [knSpinConn]
  · simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one,
      Pi.pow_apply]
    field_simp [hS]
    ring

private theorem partialDeriv_knSpin_023_r (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 1 ((knCoframe M a Q).connForm 0 2 3) x =
      -a * Real.sin (x 2) * Real.cos (x 2) *
        ((x 1 - M) * kerrSigma a (x 1) (x 2) - 2 * x 1 * knDelta M a Q (x 1)) /
        (kerrSigma a (x 1) (x 2) ^ 2 * Real.sqrt (knDelta M a Q (x 1))) := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  have hD : 0 < knDelta M a Q (x 1) := hx.2.1
  have hsD : Real.sqrt (knDelta M a Q (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  refine partialDeriv_knConn_one M a Q hx 0 2 3 ?_
  have hnum := (((hasDerivAt_sqrt_knDelta_r M a Q (x 1) hD).const_mul (-a)).mul_const
    (Real.sin (x 2))).mul_const (Real.cos (x 2))
  have hd := hnum.div (hasDerivAt_kerrSigma_r a (x 1) (x 2)) hS
  convert hd using 1
  · ext r; simp [knSpinConn]
  · field_simp [hS, hsD]; ring_nf; rw [Real.sq_sqrt (le_of_lt hD)]

private theorem partialDeriv_knSpin_023_th (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 2 ((knCoframe M a Q).connForm 0 2 3) x =
      -a * Real.sqrt (knDelta M a Q (x 1)) *
        ((Real.cos (x 2) ^ 2 - Real.sin (x 2) ^ 2) * kerrSigma a (x 1) (x 2) +
          2 * a ^ 2 * Real.sin (x 2) ^ 2 * Real.cos (x 2) ^ 2) /
        kerrSigma a (x 1) (x 2) ^ 2 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  refine partialDeriv_knConn_two M a Q hx 0 2 3 ?_
  have hsc := (Real.hasDerivAt_sin (x 2)).mul (Real.hasDerivAt_cos (x 2))
  have hnum := hsc.const_mul (-a * Real.sqrt (knDelta M a Q (x 1)))
  have hd := hnum.div (hasDerivAt_kerrSigma_th a (x 1) (x 2)) hS
  convert hd using 1
  · ext θ; simp [knSpinConn]; ring
  · field_simp [hS]; norm_num; ring

private theorem partialDeriv_knSpin_031_th (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 2 ((knCoframe M a Q).connForm 0 3 1) x =
      -a * x 1 * Real.cos (x 2) * (kerrSigma a (x 1) (x 2) + 2 * a ^ 2 * Real.sin (x 2) ^ 2) /
        (kerrSigma a (x 1) (x 2) ^ 2 * Real.sqrt (knDelta M a Q (x 1))) := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  have hsD : Real.sqrt (knDelta M a Q (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx.2.1)
  refine partialDeriv_knConn_two M a Q hx 0 3 1 ?_
  have hnum := (Real.hasDerivAt_sin (x 2)).const_mul (-a * x 1)
  have hden := (hasDerivAt_kerrSigma_th a (x 1) (x 2)).mul_const (Real.sqrt (knDelta M a Q (x 1)))
  have hd := hnum.div hden (mul_ne_zero hS hsD)
  convert hd using 1
  · ext θ; simp [knSpinConn]
  · field_simp [hS, hsD]; ring

private theorem partialDeriv_knSpin_032_r (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 1 ((knCoframe M a Q).connForm 0 3 2) x =
      a * Real.cos (x 2) *
        ((x 1 - M) * kerrSigma a (x 1) (x 2) - 2 * x 1 * knDelta M a Q (x 1)) /
        (kerrSigma a (x 1) (x 2) ^ 2 * Real.sqrt (knDelta M a Q (x 1))) := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  have hD : 0 < knDelta M a Q (x 1) := hx.2.1
  have hsD : Real.sqrt (knDelta M a Q (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  refine partialDeriv_knConn_one M a Q hx 0 3 2 ?_
  have hnum := ((hasDerivAt_sqrt_knDelta_r M a Q (x 1) hD).const_mul a).mul_const (Real.cos (x 2))
  have hd := hnum.div (hasDerivAt_kerrSigma_r a (x 1) (x 2)) hS
  convert hd using 1
  · ext r; simp [knSpinConn]
  · field_simp [hS, hsD]; ring_nf; rw [Real.sq_sqrt (le_of_lt hD)]

private theorem partialDeriv_knSpin_121_th (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 2 ((knCoframe M a Q).connForm 1 2 1) x =
      -a ^ 2 *
        ((Real.cos (x 2) ^ 2 - Real.sin (x 2) ^ 2) * kerrSigma a (x 1) (x 2) +
          2 * a ^ 2 * Real.sin (x 2) ^ 2 * Real.cos (x 2) ^ 2) /
        (kerrSigma a (x 1) (x 2) ^ 2 * Real.sqrt (knDelta M a Q (x 1))) := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  have hsD : Real.sqrt (knDelta M a Q (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx.2.1)
  refine partialDeriv_knConn_two M a Q hx 1 2 1 ?_
  have hsc := (Real.hasDerivAt_sin (x 2)).mul (Real.hasDerivAt_cos (x 2))
  have hnum := hsc.const_mul (-a ^ 2)
  have hden := (hasDerivAt_kerrSigma_th a (x 1) (x 2)).mul_const (Real.sqrt (knDelta M a Q (x 1)))
  have hd := hnum.div hden (mul_ne_zero hS hsD)
  convert hd using 1
  · ext θ; simp [knSpinConn]; ring
  · field_simp [hS, hsD]; norm_num; ring

private theorem partialDeriv_knSpin_122_r (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 1 ((knCoframe M a Q).connForm 1 2 2) x =
      -((knDelta M a Q (x 1) + x 1 * (x 1 - M)) * kerrSigma a (x 1) (x 2) -
          2 * x 1 ^ 2 * knDelta M a Q (x 1)) /
        (kerrSigma a (x 1) (x 2) ^ 2 * Real.sqrt (knDelta M a Q (x 1))) := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  have hD : 0 < knDelta M a Q (x 1) := hx.2.1
  have hsD : Real.sqrt (knDelta M a Q (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  refine partialDeriv_knConn_one M a Q hx 1 2 2 ?_
  have hnum := ((hasDerivAt_id (x 1)).neg).mul (hasDerivAt_sqrt_knDelta_r M a Q (x 1) hD)
  have hd := hnum.div (hasDerivAt_kerrSigma_r a (x 1) (x 2)) hS
  convert hd using 1
  · ext r; simp [knSpinConn]
  · simp only [Pi.mul_apply, Pi.neg_apply, id_eq]; field_simp [hS, hsD]; ring_nf; rw [Real.sq_sqrt (le_of_lt hD)]; ring

private theorem partialDeriv_knSpin_133_r (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 1 ((knCoframe M a Q).connForm 1 3 3) x =
      -Real.sin (x 2) *
        ((knDelta M a Q (x 1) + x 1 * (x 1 - M)) * kerrSigma a (x 1) (x 2) -
          2 * x 1 ^ 2 * knDelta M a Q (x 1)) /
        (kerrSigma a (x 1) (x 2) ^ 2 * Real.sqrt (knDelta M a Q (x 1))) := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  have hD : 0 < knDelta M a Q (x 1) := hx.2.1
  have hsD : Real.sqrt (knDelta M a Q (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  refine partialDeriv_knConn_one M a Q hx 1 3 3 ?_
  have hnum := (((hasDerivAt_id (x 1)).neg).mul
    (hasDerivAt_sqrt_knDelta_r M a Q (x 1) hD)).mul_const (Real.sin (x 2))
  have hd := hnum.div (hasDerivAt_kerrSigma_r a (x 1) (x 2)) hS
  convert hd using 1
  · ext r; simp [knSpinConn]
  · simp only [Pi.mul_apply, Pi.neg_apply, id_eq]; field_simp [hS, hsD]; ring_nf; rw [Real.sq_sqrt (le_of_lt hD)]; ring

private theorem partialDeriv_knSpin_133_th (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 2 ((knCoframe M a Q).connForm 1 3 3) x =
      -x 1 * Real.sqrt (knDelta M a Q (x 1)) * Real.cos (x 2) *
        (kerrSigma a (x 1) (x 2) + 2 * a ^ 2 * Real.sin (x 2) ^ 2) /
        kerrSigma a (x 1) (x 2) ^ 2 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  refine partialDeriv_knConn_two M a Q hx 1 3 3 ?_
  have hnum := (Real.hasDerivAt_sin (x 2)).const_mul (-x 1 * Real.sqrt (knDelta M a Q (x 1)))
  have hd := hnum.div (hasDerivAt_kerrSigma_th a (x 1) (x 2)) hS
  convert hd using 1
  · ext θ; simp [knSpinConn]
  · field_simp [hS]; ring

private theorem partialDeriv_knSpin_230_r (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 1 ((knCoframe M a Q).connForm 2 3 0) x =
      (2 * M * a * Real.cos (x 2) * kerrSigma a (x 1) (x 2) -
          4 * x 1 * a * (2 * M * x 1 - Q ^ 2) * Real.cos (x 2)) /
        kerrSigma a (x 1) (x 2) ^ 3 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  refine partialDeriv_knConn_one M a Q hx 2 3 0 ?_
  have hnum := ((((hasDerivAt_id (x 1)).const_mul (2 * M)).sub
    (hasDerivAt_const (x 1) (Q ^ 2))).const_mul a).mul_const (Real.cos (x 2))
  have hd := hnum.div (hasDerivAt_knSigma_sq_r a (x 1) (x 2)) (pow_ne_zero 2 hS)
  convert hd using 1
  · ext r; simp [knSpinConn]
  · simp only [Pi.sub_apply, id_eq]
    field_simp [hS]
    ring

private theorem partialDeriv_knSpin_230_th (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 2 ((knCoframe M a Q).connForm 2 3 0) x =
      (-a * (2 * M * x 1 - Q ^ 2) * Real.sin (x 2) * kerrSigma a (x 1) (x 2) +
          4 * a ^ 3 * Real.cos (x 2) ^ 2 * Real.sin (x 2) * (2 * M * x 1 - Q ^ 2)) /
        kerrSigma a (x 1) (x 2) ^ 3 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  refine partialDeriv_knConn_two M a Q hx 2 3 0 ?_
  have hnum := (Real.hasDerivAt_cos (x 2)).const_mul (a * (2 * M * x 1 - Q ^ 2))
  have hd := hnum.div (hasDerivAt_knSigma_sq_th a (x 1) (x 2)) (pow_ne_zero 2 hS)
  convert hd using 1
  · ext θ; simp [knSpinConn]
  · field_simp [hS]
    ring

private theorem partialDeriv_knSpin_233_r (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 1 ((knCoframe M a Q).connForm 2 3 3) x =
      (-Real.cos (x 2) *
            (2 * x 1 * kerrSigma a (x 1) (x 2) + (x 1 ^ 2 + a ^ 2) * (2 * x 1) +
              2 * M * a ^ 2 * Real.sin (x 2) ^ 2) * kerrSigma a (x 1) (x 2) +
          4 * x 1 * Real.cos (x 2) *
            ((x 1 ^ 2 + a ^ 2) * kerrSigma a (x 1) (x 2) +
              (2 * M * x 1 - Q ^ 2) * a ^ 2 * Real.sin (x 2) ^ 2)) /
        kerrSigma a (x 1) (x 2) ^ 3 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  refine partialDeriv_knConn_one M a Q hx 2 3 3 ?_
  have hr2 : HasDerivAt (fun r : ℝ => r ^ 2 + a ^ 2) (2 * x 1) (x 1) := by
    have h1 := (hasDerivAt_pow 2 (x 1)).add (hasDerivAt_const (x 1) (a ^ 2))
    convert h1 using 1; simp
  have hterm1 := hr2.mul (hasDerivAt_kerrSigma_r a (x 1) (x 2))
  have hterm2 := ((((hasDerivAt_id (x 1)).const_mul (2 * M)).sub
    (hasDerivAt_const (x 1) (Q ^ 2))).mul_const (a ^ 2)).mul_const (Real.sin (x 2) ^ 2)
  have hnum := (hterm1.add hterm2).const_mul (-Real.cos (x 2))
  have hd := hnum.div (hasDerivAt_knSigma_sq_r a (x 1) (x 2)) (pow_ne_zero 2 hS)
  convert hd using 1
  · ext r; simp [knSpinConn]
  · simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
    field_simp [hS]
    ring

private theorem partialDeriv_knSpin_233_th (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    partialDeriv 2 ((knCoframe M a Q).connForm 2 3 3) x =
      ((Real.sin (x 2) *
              ((x 1 ^ 2 + a ^ 2) * kerrSigma a (x 1) (x 2) +
                (2 * M * x 1 - Q ^ 2) * a ^ 2 * Real.sin (x 2) ^ 2) -
            Real.cos (x 2) *
              (-2 * a ^ 2 * Real.cos (x 2) * Real.sin (x 2) * (x 1 ^ 2 + a ^ 2) +
                (2 * M * x 1 - Q ^ 2) * a ^ 2 * (2 * Real.sin (x 2) * Real.cos (x 2)))) *
            kerrSigma a (x 1) (x 2) -
          4 * a ^ 2 * Real.cos (x 2) ^ 2 * Real.sin (x 2) *
            ((x 1 ^ 2 + a ^ 2) * kerrSigma a (x 1) (x 2) +
              (2 * M * x 1 - Q ^ 2) * a ^ 2 * Real.sin (x 2) ^ 2)) /
        kerrSigma a (x 1) (x 2) ^ 3 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  refine partialDeriv_knConn_two M a Q hx 2 3 3 ?_
  have hsin2 := (Real.hasDerivAt_sin (x 2)).pow 2
  have hfac1 := (Real.hasDerivAt_cos (x 2)).neg
  have hfac2 := ((hasDerivAt_kerrSigma_th a (x 1) (x 2)).const_mul (x 1 ^ 2 + a ^ 2)).add
    (hsin2.const_mul ((2 * M * x 1 - Q ^ 2) * a ^ 2))
  have hnum := hfac1.mul hfac2
  have hd := hnum.div (hasDerivAt_knSigma_sq_th a (x 1) (x 2)) (pow_ne_zero 2 hS)
  convert hd using 1
  · ext θ; simp [knSpinConn]
  · simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one,
      Pi.pow_apply]
    field_simp [hS]
    ring

/-! ## Explicit Orthonormal-Frame Riemann Tensor `R_{abcd}` in the Carter Tetrad -/

/-- The electric-type Weyl curvature function
`I(r, θ) = (M r (r² - 3 a² cos²θ) - Q² (r² - a² cos²θ)) / Σ³ = -Re Ψ₂`. -/
noncomputable def knCurvI (M a Q r θ : ℝ) : ℝ :=
  (M * r * (r ^ 2 - 3 * a ^ 2 * Real.cos θ ^ 2) - Q ^ 2 * (r ^ 2 - a ^ 2 * Real.cos θ ^ 2)) /
    kerrSigma a r θ ^ 3

/-- The magnetic-type Weyl curvature function
`J(r, θ) = a cos θ (M (3 r² - a² cos²θ) - 2 Q² r) / Σ³ = -Im Ψ₂`. -/
noncomputable def knCurvJ (M a Q r θ : ℝ) : ℝ :=
  a * Real.cos θ * (M * (3 * r ^ 2 - a ^ 2 * Real.cos θ ^ 2) - 2 * Q ^ 2 * r) /
    kerrSigma a r θ ^ 3

/-- Upper-triangular (`p < q`, `c < d`) components of the Carter orthonormal-frame Riemann
tensor `R_{pqcd}` of Kerr–Newman spacetime: the Kerr Weyl pattern in `I, J`, plus the
electrovacuum Ricci part `Q² / Σ²` in `R_{0101}` and `R_{2323}`. -/
noncomputable def knFrameRUpper (M a Q : ℝ) (x : Fin 4 → ℝ) (p q c d : Fin 4) : ℝ :=
  let I := knCurvI M a Q (x 1) (x 2)
  let J := knCurvJ M a Q (x 1) (x 2)
  let ρ := Q ^ 2 / kerrSigma a (x 1) (x 2) ^ 2
  match p, q, c, d with
  | 0, 1, 0, 1 => -2 * I + ρ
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
  | 2, 3, 2, 3 => 2 * I + ρ
  | _, _, _, _ => 0

/-- The full `(0, 4)` orthonormal-frame Riemann tensor `R_{pqcd}` of Kerr–Newman spacetime in the
Carter tetrad, extended from `p < q`, `c < d` by antisymmetry in both pairs. -/
noncomputable def knFrameR (M a Q : ℝ) (x : Fin 4 → ℝ) (p q c d : Fin 4) : ℝ :=
  let s1 : ℝ := if p < q then 1 else if q < p then -1 else 0
  let s2 : ℝ := if c < d then 1 else if d < c then -1 else 0
  s1 * s2 * knFrameRUpper M a Q x (min p q) (max p q) (min c d) (max c d)

theorem knFrameR_antisymm_first (M a Q : ℝ) (x : Fin 4 → ℝ) (p q c d : Fin 4) :
    knFrameR M a Q x p q c d = -knFrameR M a Q x q p c d := by
  unfold knFrameR
  rw [min_comm p q, max_comm p q]
  rcases lt_trichotomy p q with h | rfl | h
  · have h' : ¬ q < p := not_lt.mpr (le_of_lt h)
    simp only [h, h', ↓reduceIte]; split_ifs <;> ring
  · simp
  · have h' : ¬ p < q := not_lt.mpr (le_of_lt h)
    simp only [h, h', ↓reduceIte]; split_ifs <;> ring

theorem knFrameR_antisymm_last (M a Q : ℝ) (x : Fin 4 → ℝ) (p q c d : Fin 4) :
    knFrameR M a Q x p q c d = -knFrameR M a Q x p q d c := by
  unfold knFrameR
  rw [min_comm c d, max_comm c d]
  rcases lt_trichotomy c d with h | rfl | h
  · have h' : ¬ d < c := not_lt.mpr (le_of_lt h)
    simp only [h, h', ↓reduceIte]; split_ifs <;> ring
  · simp
  · have h' : ¬ c < d := not_lt.mpr (le_of_lt h)
    simp only [h, h', ↓reduceIte]; split_ifs <;> ring

/-! ### Compact Coframe Expansions of `∑ c d, R_{pqcd} e^c_μ e^d_ν` -/

private theorem kn_rhs_01 (M a Q : ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    ∑ c : Fin 4, ∑ d : Fin 4,
        knFrameR M a Q x 0 1 c d * knCoframeMatrix M a Q x c μ * knCoframeMatrix M a Q x d ν =
      (-2 * knCurvI M a Q (x 1) (x 2) + Q ^ 2 / kerrSigma a (x 1) (x 2) ^ 2) *
        (knCoframeMatrix M a Q x 0 μ * knCoframeMatrix M a Q x 1 ν -
         knCoframeMatrix M a Q x 1 μ * knCoframeMatrix M a Q x 0 ν) +
      (2 * knCurvJ M a Q (x 1) (x 2)) *
        (knCoframeMatrix M a Q x 2 μ * knCoframeMatrix M a Q x 3 ν -
         knCoframeMatrix M a Q x 3 μ * knCoframeMatrix M a Q x 2 ν) := by
  simp only [Fin.sum_univ_four]
  simp only [knFrameR, knFrameRUpper]
  norm_num; ring

private theorem kn_rhs_02 (M a Q : ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    ∑ c : Fin 4, ∑ d : Fin 4,
        knFrameR M a Q x 0 2 c d * knCoframeMatrix M a Q x c μ * knCoframeMatrix M a Q x d ν =
      knCurvI M a Q (x 1) (x 2) *
        (knCoframeMatrix M a Q x 0 μ * knCoframeMatrix M a Q x 2 ν -
         knCoframeMatrix M a Q x 2 μ * knCoframeMatrix M a Q x 0 ν) +
      knCurvJ M a Q (x 1) (x 2) *
        (knCoframeMatrix M a Q x 1 μ * knCoframeMatrix M a Q x 3 ν -
         knCoframeMatrix M a Q x 3 μ * knCoframeMatrix M a Q x 1 ν) := by
  simp only [Fin.sum_univ_four]
  simp only [knFrameR, knFrameRUpper]
  norm_num; ring

private theorem kn_rhs_03 (M a Q : ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    ∑ c : Fin 4, ∑ d : Fin 4,
        knFrameR M a Q x 0 3 c d * knCoframeMatrix M a Q x c μ * knCoframeMatrix M a Q x d ν =
      knCurvI M a Q (x 1) (x 2) *
        (knCoframeMatrix M a Q x 0 μ * knCoframeMatrix M a Q x 3 ν -
         knCoframeMatrix M a Q x 3 μ * knCoframeMatrix M a Q x 0 ν) -
      knCurvJ M a Q (x 1) (x 2) *
        (knCoframeMatrix M a Q x 1 μ * knCoframeMatrix M a Q x 2 ν -
         knCoframeMatrix M a Q x 2 μ * knCoframeMatrix M a Q x 1 ν) := by
  simp only [Fin.sum_univ_four]
  simp only [knFrameR, knFrameRUpper]
  norm_num; ring

private theorem kn_rhs_12 (M a Q : ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    ∑ c : Fin 4, ∑ d : Fin 4,
        knFrameR M a Q x 1 2 c d * knCoframeMatrix M a Q x c μ * knCoframeMatrix M a Q x d ν =
      -knCurvJ M a Q (x 1) (x 2) *
        (knCoframeMatrix M a Q x 0 μ * knCoframeMatrix M a Q x 3 ν -
         knCoframeMatrix M a Q x 3 μ * knCoframeMatrix M a Q x 0 ν) -
      knCurvI M a Q (x 1) (x 2) *
        (knCoframeMatrix M a Q x 1 μ * knCoframeMatrix M a Q x 2 ν -
         knCoframeMatrix M a Q x 2 μ * knCoframeMatrix M a Q x 1 ν) := by
  simp only [Fin.sum_univ_four]
  simp only [knFrameR, knFrameRUpper]
  norm_num; ring

private theorem kn_rhs_13 (M a Q : ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    ∑ c : Fin 4, ∑ d : Fin 4,
        knFrameR M a Q x 1 3 c d * knCoframeMatrix M a Q x c μ * knCoframeMatrix M a Q x d ν =
      knCurvJ M a Q (x 1) (x 2) *
        (knCoframeMatrix M a Q x 0 μ * knCoframeMatrix M a Q x 2 ν -
         knCoframeMatrix M a Q x 2 μ * knCoframeMatrix M a Q x 0 ν) -
      knCurvI M a Q (x 1) (x 2) *
        (knCoframeMatrix M a Q x 1 μ * knCoframeMatrix M a Q x 3 ν -
         knCoframeMatrix M a Q x 3 μ * knCoframeMatrix M a Q x 1 ν) := by
  simp only [Fin.sum_univ_four]
  simp only [knFrameR, knFrameRUpper]
  norm_num; ring

private theorem kn_rhs_23 (M a Q : ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    ∑ c : Fin 4, ∑ d : Fin 4,
        knFrameR M a Q x 2 3 c d * knCoframeMatrix M a Q x c μ * knCoframeMatrix M a Q x d ν =
      (2 * knCurvJ M a Q (x 1) (x 2)) *
        (knCoframeMatrix M a Q x 0 μ * knCoframeMatrix M a Q x 1 ν -
         knCoframeMatrix M a Q x 1 μ * knCoframeMatrix M a Q x 0 ν) +
      (2 * knCurvI M a Q (x 1) (x 2) + Q ^ 2 / kerrSigma a (x 1) (x 2) ^ 2) *
        (knCoframeMatrix M a Q x 2 μ * knCoframeMatrix M a Q x 3 ν -
         knCoframeMatrix M a Q x 3 μ * knCoframeMatrix M a Q x 2 ν) := by
  simp only [Fin.sum_univ_four]
  simp only [knFrameR, knFrameRUpper]
  norm_num; ring

/-! ## Cartan's Second Structure Equation for Kerr–Newman Spacetime -/

private theorem fin4_mk_0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
private theorem fin4_mk_1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
private theorem fin4_mk_2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
private theorem fin4_mk_3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl

private theorem kn_curvFormLower_01 (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q)
    (μ ν : Fin 4) (hμν : μ < ν) :
    (knCoframe M a Q).curvFormLower 0 1 μ ν x =
      ∑ c : Fin 4, ∑ d : Fin 4,
        knFrameR M a Q x 0 1 c d *
          (knCoframe M a Q).coframe x c μ * (knCoframe M a Q).coframe x d ν := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < knDelta M a Q (x 1) := hx.2.1
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (knDelta M a Q (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  have hsin2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  have hsig0 : sigDiag 3 (-1) 0 = -1 := rfl
  rw [show (knCoframe M a Q).coframe = knCoframeMatrix M a Q from rfl, kn_rhs_01]
  unfold OrthonormalCoframe.curvFormLower OrthonormalCoframe.curvForm
  rw [hsig0]
  simp_rw [kn_connForm_eq M a Q hx]
  fin_cases μ <;> fin_cases ν <;> try (exfalso; revert hμν; decide)
  all_goals dsimp only; simp only [fin4_mk_0, fin4_mk_1, fin4_mk_2, fin4_mk_3]
  · -- (0, 1)
    rw [partialDeriv_knConn_const_zero M a Q hx 0 1 0 1 rfl, partialDeriv_knSpin_010_r M a Q hx]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    field_simp [hS_ne, hsS, hsD]; unfold kerrSigma; ring
  · -- (0, 2)
    rw [partialDeriv_knConn_const_zero M a Q hx 0 1 0 2 rfl, partialDeriv_knSpin_010_th M a Q hx]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    field_simp [hS_ne, hsS, hsD]; unfold kerrSigma; ring
  · -- (0, 3)
    rw [partialDeriv_knConn_zero M a Q hx 0 1 3, partialDeriv_knConn_three M a Q hx 0 1 0]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    ring
  · -- (1, 2)
    rw [partialDeriv_knConn_const_zero M a Q hx 0 1 1 2 rfl,
        partialDeriv_knConn_const_zero M a Q hx 0 1 2 1 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    field_simp [hS_ne, hsS, hsD]; ring
  · -- (1, 3)
    rw [partialDeriv_knSpin_013_r M a Q hx, partialDeriv_knConn_const_zero M a Q hx 0 1 3 1 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring_nf; unfold kerrSigma; ring
  · -- (2, 3)
    rw [partialDeriv_knSpin_013_th M a Q hx, partialDeriv_knConn_const_zero M a Q hx 0 1 3 2 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hD)]
    unfold kerrSigma knDelta
    rw [show Real.sin (x 2) ^ 3 = Real.sin (x 2) * Real.sin (x 2) ^ 2 by ring, hsin2]
    ring

private theorem kn_curvFormLower_02 (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q)
    (μ ν : Fin 4) (hμν : μ < ν) :
    (knCoframe M a Q).curvFormLower 0 2 μ ν x =
      ∑ c : Fin 4, ∑ d : Fin 4,
        knFrameR M a Q x 0 2 c d *
          (knCoframe M a Q).coframe x c μ * (knCoframe M a Q).coframe x d ν := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < knDelta M a Q (x 1) := hx.2.1
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (knDelta M a Q (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  have hsin2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  have hsig0 : sigDiag 3 (-1) 0 = -1 := rfl
  rw [show (knCoframe M a Q).coframe = knCoframeMatrix M a Q from rfl, kn_rhs_02]
  unfold OrthonormalCoframe.curvFormLower OrthonormalCoframe.curvForm
  rw [hsig0]
  simp_rw [kn_connForm_eq M a Q hx]
  fin_cases μ <;> fin_cases ν <;> try (exfalso; revert hμν; decide)
  all_goals dsimp only; simp only [fin4_mk_0, fin4_mk_1, fin4_mk_2, fin4_mk_3]
  · -- (0, 1)
    rw [partialDeriv_knConn_const_zero M a Q hx 0 2 0 1 rfl,
        partialDeriv_knConn_const_zero M a Q hx 0 2 1 0 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring
  · -- (0, 2)
    rw [partialDeriv_knConn_const_zero M a Q hx 0 2 0 2 rfl,
        partialDeriv_knConn_const_zero M a Q hx 0 2 2 0 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring
  · -- (0, 3)
    rw [partialDeriv_knConn_zero M a Q hx 0 2 3,
        partialDeriv_knConn_const_zero M a Q hx 0 2 3 0 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    ring
  · -- (1, 2)
    rw [partialDeriv_knConn_const_zero M a Q hx 0 2 1 2 rfl,
        partialDeriv_knConn_const_zero M a Q hx 0 2 2 1 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    ring
  · -- (1, 3)
    rw [partialDeriv_knSpin_023_r M a Q hx, partialDeriv_knConn_const_zero M a Q hx 0 2 3 1 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    unfold kerrSigma knDelta
    rw [show Real.sin (x 2) ^ 3 = Real.sin (x 2) * Real.sin (x 2) ^ 2 by ring, hsin2]
    ring
  · -- (2, 3)
    rw [partialDeriv_knSpin_023_th M a Q hx, partialDeriv_knConn_const_zero M a Q hx 0 2 3 2 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    unfold kerrSigma
    rw [hsin2]
    ring

private theorem kn_curvFormLower_03 (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q)
    (μ ν : Fin 4) (hμν : μ < ν) :
    (knCoframe M a Q).curvFormLower 0 3 μ ν x =
      ∑ c : Fin 4, ∑ d : Fin 4,
        knFrameR M a Q x 0 3 c d *
          (knCoframe M a Q).coframe x c μ * (knCoframe M a Q).coframe x d ν := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < knDelta M a Q (x 1) := hx.2.1
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (knDelta M a Q (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  have hsin2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  have hsig0 : sigDiag 3 (-1) 0 = -1 := rfl
  rw [show (knCoframe M a Q).coframe = knCoframeMatrix M a Q from rfl, kn_rhs_03]
  unfold OrthonormalCoframe.curvFormLower OrthonormalCoframe.curvForm
  rw [hsig0]
  simp_rw [kn_connForm_eq M a Q hx]
  fin_cases μ <;> fin_cases ν <;> try (exfalso; revert hμν; decide)
  all_goals dsimp only; simp only [fin4_mk_0, fin4_mk_1, fin4_mk_2, fin4_mk_3]
  · -- (0, 1)
    rw [partialDeriv_knConn_zero M a Q hx 0 3 1,
        partialDeriv_knConn_const_zero M a Q hx 0 3 1 0 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    ring
  · -- (0, 2)
    rw [partialDeriv_knConn_zero M a Q hx 0 3 2,
        partialDeriv_knConn_const_zero M a Q hx 0 3 2 0 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    ring
  · -- (0, 3)
    rw [partialDeriv_knConn_const_zero M a Q hx 0 3 0 3 rfl,
        partialDeriv_knConn_const_zero M a Q hx 0 3 3 0 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hS)]
    unfold kerrSigma
    rw [show Real.sin (x 2) ^ 3 = Real.sin (x 2) * Real.sin (x 2) ^ 2 by ring, hsin2]
    ring
  · -- (1, 2)
    rw [partialDeriv_knSpin_032_r M a Q hx, partialDeriv_knSpin_031_th M a Q hx]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hS)]
    unfold kerrSigma knDelta
    rw [hsin2]
    ring
  · -- (1, 3)
    rw [partialDeriv_knConn_const_zero M a Q hx 0 3 1 3 rfl,
        partialDeriv_knConn_three M a Q hx 0 3 1]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    ring
  · -- (2, 3)
    rw [partialDeriv_knConn_const_zero M a Q hx 0 3 2 3 rfl,
        partialDeriv_knConn_three M a Q hx 0 3 2]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    ring

private theorem kn_curvFormLower_12 (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q)
    (μ ν : Fin 4) (hμν : μ < ν) :
    (knCoframe M a Q).curvFormLower 1 2 μ ν x =
      ∑ c : Fin 4, ∑ d : Fin 4,
        knFrameR M a Q x 1 2 c d *
          (knCoframe M a Q).coframe x c μ * (knCoframe M a Q).coframe x d ν := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < knDelta M a Q (x 1) := hx.2.1
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (knDelta M a Q (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  have hsin2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  have hsig1 : sigDiag 3 (-1) 1 = 1 := rfl
  rw [show (knCoframe M a Q).coframe = knCoframeMatrix M a Q from rfl, kn_rhs_12]
  unfold OrthonormalCoframe.curvFormLower OrthonormalCoframe.curvForm
  rw [hsig1]
  simp_rw [kn_connForm_eq M a Q hx]
  fin_cases μ <;> fin_cases ν <;> try (exfalso; revert hμν; decide)
  all_goals dsimp only; simp only [fin4_mk_0, fin4_mk_1, fin4_mk_2, fin4_mk_3]
  · -- (0, 1)
    rw [partialDeriv_knConn_zero M a Q hx 1 2 1,
        partialDeriv_knConn_const_zero M a Q hx 1 2 1 0 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    ring
  · -- (0, 2)
    rw [partialDeriv_knConn_zero M a Q hx 1 2 2,
        partialDeriv_knConn_const_zero M a Q hx 1 2 2 0 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    ring
  · -- (0, 3)
    rw [partialDeriv_knConn_const_zero M a Q hx 1 2 0 3 rfl,
        partialDeriv_knConn_const_zero M a Q hx 1 2 3 0 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hS)]
    unfold kerrSigma
    rw [show Real.sin (x 2) ^ 3 = Real.sin (x 2) * Real.sin (x 2) ^ 2 by ring, hsin2]
    ring
  · -- (1, 2)
    rw [partialDeriv_knSpin_122_r M a Q hx, partialDeriv_knSpin_121_th M a Q hx]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hS)]
    unfold kerrSigma knDelta
    rw [hsin2]
    ring
  · -- (1, 3)
    rw [partialDeriv_knConn_const_zero M a Q hx 1 2 1 3 rfl,
        partialDeriv_knConn_three M a Q hx 1 2 1]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    ring
  · -- (2, 3)
    rw [partialDeriv_knConn_const_zero M a Q hx 1 2 2 3 rfl,
        partialDeriv_knConn_three M a Q hx 1 2 2]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    ring

private theorem kn_curvFormLower_13 (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q)
    (μ ν : Fin 4) (hμν : μ < ν) :
    (knCoframe M a Q).curvFormLower 1 3 μ ν x =
      ∑ c : Fin 4, ∑ d : Fin 4,
        knFrameR M a Q x 1 3 c d *
          (knCoframe M a Q).coframe x c μ * (knCoframe M a Q).coframe x d ν := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < knDelta M a Q (x 1) := hx.2.1
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (knDelta M a Q (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  have hsin2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  have hsig1 : sigDiag 3 (-1) 1 = 1 := rfl
  rw [show (knCoframe M a Q).coframe = knCoframeMatrix M a Q from rfl, kn_rhs_13]
  unfold OrthonormalCoframe.curvFormLower OrthonormalCoframe.curvForm
  rw [hsig1]
  simp_rw [kn_connForm_eq M a Q hx]
  fin_cases μ <;> fin_cases ν <;> try (exfalso; revert hμν; decide)
  all_goals dsimp only; simp only [fin4_mk_0, fin4_mk_1, fin4_mk_2, fin4_mk_3]
  · -- (0, 1)
    rw [partialDeriv_knConn_const_zero M a Q hx 1 3 0 1 rfl,
        partialDeriv_knConn_const_zero M a Q hx 1 3 1 0 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring
  · -- (0, 2)
    rw [partialDeriv_knConn_const_zero M a Q hx 1 3 0 2 rfl,
        partialDeriv_knConn_const_zero M a Q hx 1 3 2 0 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring
  · -- (0, 3)
    rw [partialDeriv_knConn_zero M a Q hx 1 3 3,
        partialDeriv_knConn_const_zero M a Q hx 1 3 3 0 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    ring
  · -- (1, 2)
    rw [partialDeriv_knConn_const_zero M a Q hx 1 3 1 2 rfl,
        partialDeriv_knConn_const_zero M a Q hx 1 3 2 1 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    ring
  · -- (1, 3)
    rw [partialDeriv_knSpin_133_r M a Q hx, partialDeriv_knConn_const_zero M a Q hx 1 3 3 1 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    unfold kerrSigma knDelta
    rw [show Real.sin (x 2) ^ 3 = Real.sin (x 2) * Real.sin (x 2) ^ 2 by ring, hsin2]
    ring
  · -- (2, 3)
    rw [partialDeriv_knSpin_133_th M a Q hx, partialDeriv_knConn_const_zero M a Q hx 1 3 3 2 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    unfold kerrSigma
    rw [hsin2]
    ring

private theorem kn_curvFormLower_23 (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q)
    (μ ν : Fin 4) (hμν : μ < ν) :
    (knCoframe M a Q).curvFormLower 2 3 μ ν x =
      ∑ c : Fin 4, ∑ d : Fin 4,
        knFrameR M a Q x 2 3 c d *
          (knCoframe M a Q).coframe x c μ * (knCoframe M a Q).coframe x d ν := by
  have hS : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hD : 0 < knDelta M a Q (x 1) := hx.2.1
  have hS_ne : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hS
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hS)
  have hsD : Real.sqrt (knDelta M a Q (x 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD)
  have hsin2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  have hsig2 : sigDiag 3 (-1) 2 = 1 := rfl
  rw [show (knCoframe M a Q).coframe = knCoframeMatrix M a Q from rfl, kn_rhs_23]
  unfold OrthonormalCoframe.curvFormLower OrthonormalCoframe.curvForm
  rw [hsig2]
  simp_rw [kn_connForm_eq M a Q hx]
  fin_cases μ <;> fin_cases ν <;> try (exfalso; revert hμν; decide)
  all_goals dsimp only; simp only [fin4_mk_0, fin4_mk_1, fin4_mk_2, fin4_mk_3]
  · -- (0, 1)
    rw [partialDeriv_knConn_const_zero M a Q hx 2 3 0 1 rfl, partialDeriv_knSpin_230_r M a Q hx]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    field_simp [hS_ne, hsS, hsD]; unfold kerrSigma; ring
  · -- (0, 2)
    rw [partialDeriv_knConn_const_zero M a Q hx 2 3 0 2 rfl, partialDeriv_knSpin_230_th M a Q hx]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    field_simp [hS_ne, hsS, hsD]; unfold kerrSigma; ring
  · -- (0, 3)
    rw [partialDeriv_knConn_zero M a Q hx 2 3 3, partialDeriv_knConn_three M a Q hx 2 3 0]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    ring
  · -- (1, 2)
    rw [partialDeriv_knConn_const_zero M a Q hx 2 3 1 2 rfl,
        partialDeriv_knConn_const_zero M a Q hx 2 3 2 1 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    field_simp [hS_ne, hsS, hsD]; ring
  · -- (1, 3)
    rw [partialDeriv_knSpin_233_r M a Q hx, partialDeriv_knConn_const_zero M a Q hx 2 3 3 1 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    unfold kerrSigma
    rw [hsin2]
    ring
  · -- (2, 3)
    rw [partialDeriv_knSpin_233_th M a Q hx, partialDeriv_knConn_const_zero M a Q hx 2 3 3 2 rfl]
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    simp only [knSpinConn, knCoframeMatrix, Matrix.of_apply, knCurvI, knCurvJ]
    field_simp [hS_ne, hsS, hsD]
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hD)]
    unfold kerrSigma knDelta
    rw [show Real.sin (x 2) ^ 3 = Real.sin (x 2) * Real.sin (x 2) ^ 2 by ring, hsin2]
    ring

/-- Full Cartan second structure equation for Kerr–Newman spacetime: the lowered curvature 2-form
`Ω_{pqμν}` expands in the Carter coframe with frame curvature components `knFrameR`. -/
theorem kn_curvFormLower_eq (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q)
    (p q μ ν : Fin 4) :
    (knCoframe M a Q).curvFormLower p q μ ν x =
      ∑ c : Fin 4, ∑ d : Fin 4,
        knFrameR M a Q x p q c d *
          (knCoframe M a Q).coframe x c μ * (knCoframe M a Q).coframe x d ν := by
  have hS_rhs_coord : ∀ a' b' μ' ν' : Fin 4,
      (∑ c : Fin 4, ∑ d : Fin 4, knFrameR M a Q x a' b' c d *
          (knCoframe M a Q).coframe x c μ' * (knCoframe M a Q).coframe x d ν') =
      -(∑ c : Fin 4, ∑ d : Fin 4, knFrameR M a Q x a' b' c d *
          (knCoframe M a Q).coframe x c ν' * (knCoframe M a Q).coframe x d μ') := by
    intro a' b' μ' ν'
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [knFrameR_antisymm_last M a Q x a' b' c d]
    ring
  have hS_rhs_frame : ∀ a' b' μ' ν' : Fin 4,
      (∑ c : Fin 4, ∑ d : Fin 4, knFrameR M a Q x a' b' c d *
          (knCoframe M a Q).coframe x c μ' * (knCoframe M a Q).coframe x d ν') =
      -(∑ c : Fin 4, ∑ d : Fin 4, knFrameR M a Q x b' a' c d *
          (knCoframe M a Q).coframe x c μ' * (knCoframe M a Q).coframe x d ν') := by
    intro a' b' μ' ν'
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [knFrameR_antisymm_first M a Q x a' b' c d]
    ring
  have hlt_both : ∀ p' q' μ' ν' : Fin 4, p' < q' → μ' < ν' →
      (knCoframe M a Q).curvFormLower p' q' μ' ν' x =
        ∑ c : Fin 4, ∑ d : Fin 4,
          knFrameR M a Q x p' q' c d *
            (knCoframe M a Q).coframe x c μ' * (knCoframe M a Q).coframe x d ν' := by
    intro p' q' μ' ν' hpq hμν
    fin_cases p' <;> fin_cases q' <;> try (exfalso; revert hpq; decide)
    · exact kn_curvFormLower_01 M a Q hx μ' ν' hμν
    · exact kn_curvFormLower_02 M a Q hx μ' ν' hμν
    · exact kn_curvFormLower_03 M a Q hx μ' ν' hμν
    · exact kn_curvFormLower_12 M a Q hx μ' ν' hμν
    · exact kn_curvFormLower_13 M a Q hx μ' ν' hμν
    · exact kn_curvFormLower_23 M a Q hx μ' ν' hμν
  have hlt_frame : ∀ p' q' μ' ν' : Fin 4, p' < q' →
      (knCoframe M a Q).curvFormLower p' q' μ' ν' x =
        ∑ c : Fin 4, ∑ d : Fin 4,
          knFrameR M a Q x p' q' c d *
            (knCoframe M a Q).coframe x c μ' * (knCoframe M a Q).coframe x d ν' := by
    intro p' q' μ' ν' hpq
    rcases lt_trichotomy μ' ν' with h | rfl | h
    · exact hlt_both p' q' μ' ν' hpq h
    · have hl := (knCoframe M a Q).curvFormLower_antisymm_coord p' q' μ' μ' x
      have hr := hS_rhs_coord p' q' μ' μ'
      linarith
    · rw [(knCoframe M a Q).curvFormLower_antisymm_coord p' q' μ' ν' x,
          hlt_both p' q' ν' μ' hpq h, hS_rhs_coord p' q' μ' ν']
  rcases lt_trichotomy p q with h | rfl | h
  · exact hlt_frame p q μ ν h
  · have hl := (knCoframe M a Q).curvFormLower_antisymm_frame hx (knCoframe_isSmooth M a Q) p p μ ν
    have hr := hS_rhs_frame p p μ ν
    linarith
  · rw [(knCoframe M a Q).curvFormLower_antisymm_frame hx (knCoframe_isSmooth M a Q) p q μ ν,
        hlt_frame q p μ ν h, hS_rhs_frame p q μ ν]

/-! ## Ricci Tensor, Scalar Curvature and Einstein Tensor -/

/-- The Kerr–Newman frame Ricci tensor `R_{bd} = ∑ p, η_p R_{pbpd}` is
`(Q² / Σ²) diag(1, -1, 1, 1)` in the Carter frame. -/
theorem knFrameR_ricci (M a Q : ℝ) (x : Fin 4 → ℝ) (b d : Fin 4) :
    ∑ p : Fin 4, sigDiag 3 (-1) p * knFrameR M a Q x p b p d =
      (if b = d then (if b = 1 then -1 else 1) else 0) *
        (Q ^ 2 / kerrSigma a (x 1) (x 2) ^ 2) := by
  have hs0 : sigDiag 3 (-1) 0 = -1 := rfl
  have hs1 : sigDiag 3 (-1) 1 = 1 := rfl
  have hs2 : sigDiag 3 (-1) 2 = 1 := rfl
  have hs3 : sigDiag 3 (-1) 3 = 1 := rfl
  fin_cases b <;> fin_cases d <;>
    simp [Fin.sum_univ_four, knFrameR, knFrameRUpper, hs0, hs1, hs2, hs3] <;> ring

/-- **Kerr–Newman Ricci tensor**: on `knDomain M a Q`,
`R_{μν} = (Q² / Σ²) (e⁰_μ e⁰_ν - e¹_μ e¹_ν + e²_μ e²_ν + e³_μ e³_ν)` in terms of the Carter
coframe `e = knCoframeMatrix M a Q x`. This Ricci tensor has electrovacuum form (trace-free); the Maxwell field is in `KerrNewmanMaxwell`. -/
theorem kn_ricci_eq (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) (μ ν : Fin 4) :
    (knMetric M a Q).ricci μ ν x =
      Q ^ 2 / kerrSigma a (x 1) (x 2) ^ 2 *
        (knCoframeMatrix M a Q x 0 μ * knCoframeMatrix M a Q x 0 ν -
          knCoframeMatrix M a Q x 1 μ * knCoframeMatrix M a Q x 1 ν +
          knCoframeMatrix M a Q x 2 μ * knCoframeMatrix M a Q x 2 ν +
          knCoframeMatrix M a Q x 3 μ * knCoframeMatrix M a Q x 3 ν) := by
  rw [(knCoframe M a Q).ricci_eq_sum_frameR hx (knCoframe_isSmooth M a Q)
    (knFrameR M a Q x) (kn_curvFormLower_eq M a Q hx) μ ν]
  simp only [Nat.reduceAdd, knFrameR_ricci]
  rw [show (knCoframe M a Q).coframe = knCoframeMatrix M a Q from rfl]
  simp [Fin.sum_univ_four]
  ring

/-- **Kerr–Newman has vanishing Ricci scalar**: `R(x) = 0` on `knDomain M a Q`. -/
theorem kn_scalarCurvature_zero (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    (knMetric M a Q).scalarCurvature x = 0 := by
  have hcf : (knCoframe M a Q).coframe = knCoframeMatrix M a Q := rfl
  have key : ∀ b : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4,
      (knMetric M a Q).inv x σ ν * (knCoframeMatrix M a Q x b σ * knCoframeMatrix M a Q x b ν) =
        sigDiag 3 (-1) b := by
    intro b
    have hinv := fun σ => (knCoframe M a Q).sum_inv_mul_coframe hx σ b
    have hcof := (knCoframe M a Q).sum_coframe_mul_frame hx b b
    rw [hcf] at hinv hcof
    calc ∑ σ : Fin 4, ∑ ν : Fin 4,
          (knMetric M a Q).inv x σ ν * (knCoframeMatrix M a Q x b σ * knCoframeMatrix M a Q x b ν)
        = ∑ σ : Fin 4, knCoframeMatrix M a Q x b σ *
            ∑ ν : Fin 4, (knMetric M a Q).inv x σ ν * knCoframeMatrix M a Q x b ν := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ν _ => by ring
      _ = ∑ σ : Fin 4, knCoframeMatrix M a Q x b σ *
            (sigDiag 3 (-1) b * (knCoframe M a Q).frame x σ b) := by
          exact Finset.sum_congr rfl fun σ _ => by rw [hinv σ]
      _ = sigDiag 3 (-1) b *
            ∑ σ : Fin 4, knCoframeMatrix M a Q x b σ * (knCoframe M a Q).frame x σ b := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ => by ring
      _ = sigDiag 3 (-1) b := by rw [hcof]; simp
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  have k3 := key 3
  have hs0 : sigDiag 3 (-1) 0 = -1 := rfl
  have hs1 : sigDiag 3 (-1) 1 = 1 := rfl
  have hs2 : sigDiag 3 (-1) 2 = 1 := rfl
  have hs3 : sigDiag 3 (-1) 3 = 1 := rfl
  rw [hs0] at k0
  rw [hs1] at k1
  rw [hs2] at k2
  rw [hs3] at k3
  unfold MetricField.scalarCurvature
  simp_rw [kn_ricci_eq M a Q hx]
  simp only [Fin.sum_univ_four] at k0 k1 k2 k3 ⊢
  linear_combination (Q ^ 2 / kerrSigma a (x 1) (x 2) ^ 2) * (k0 - k1 + k2 + k3)

/-- **Kerr–Newman Einstein tensor**: `G_{μν} = R_{μν}` on `knDomain M a Q`, since `R = 0`. -/
theorem kn_einstein_eq_ricci (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q)
    (μ ν : Fin 4) :
    (knMetric M a Q).einstein μ ν x = (knMetric M a Q).ricci μ ν x := by
  unfold MetricField.einstein
  rw [kn_scalarCurvature_zero M a Q hx]
  ring

/-! ## Kretschmann Scalar -/

private theorem knFrameR_kretschmann_pair (M a Q : ℝ) (x : Fin 4 → ℝ) (p q : Fin 4) :
    ∑ c : Fin 4, ∑ d : Fin 4,
      sigDiag 3 (-1) p * sigDiag 3 (-1) q * sigDiag 3 (-1) c * sigDiag 3 (-1) d *
        (knFrameR M a Q x p q c d) ^ 2 =
      if p = q then 0
      else if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) then
        2 * (-2 * knCurvI M a Q (x 1) (x 2) + Q ^ 2 / kerrSigma a (x 1) (x 2) ^ 2) ^ 2 -
          8 * knCurvJ M a Q (x 1) (x 2) ^ 2
      else if (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then
        2 * (2 * knCurvI M a Q (x 1) (x 2) + Q ^ 2 / kerrSigma a (x 1) (x 2) ^ 2) ^ 2 -
          8 * knCurvJ M a Q (x 1) (x 2) ^ 2
      else
        2 * knCurvI M a Q (x 1) (x 2) ^ 2 - 2 * knCurvJ M a Q (x 1) (x 2) ^ 2 := by
  have hs0 : sigDiag 3 (-1) 0 = -1 := rfl
  have hs1 : sigDiag 3 (-1) 1 = 1 := rfl
  have hs2 : sigDiag 3 (-1) 2 = 1 := rfl
  have hs3 : sigDiag 3 (-1) 3 = 1 := rfl
  fin_cases p <;> fin_cases q <;>
    simp [Fin.sum_univ_four, knFrameR, knFrameRUpper, hs0, hs1, hs2, hs3] <;> ring

/-- **Kretschmann scalar of Kerr–Newman spacetime**:
`K = 48 (I² - J²) + 8 Q⁴ / Σ⁴`, i.e. `48 Re Ψ₂² + 8 Q⁴ / Σ⁴` with `I + i J = -Ψ₂`. -/
theorem kn_kretschmann (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    (knMetric M a Q).kretschmann x =
      48 * (knCurvI M a Q (x 1) (x 2) ^ 2 - knCurvJ M a Q (x 1) (x 2) ^ 2) +
        8 * Q ^ 4 / kerrSigma a (x 1) (x 2) ^ 4 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  rw [(knCoframe M a Q).kretschmann_eq_sum_frameR hx (knCoframe_isSmooth M a Q)
    (knFrameR M a Q x) (kn_curvFormLower_eq M a Q hx)]
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    knFrameR_kretschmann_pair M a Q x p q]
  simp only [Nat.reduceAdd, Fin.sum_univ_four]
  norm_num
  field_simp
  ring

end PseudoRiemannian