import PseudoRiemannian.Solutions.KerrSpecification
import PseudoRiemannian.Solutions.CarterMetricKerrAlgebra
import PseudoRiemannian.Symmetry.KillingTensor
import PseudoRiemannian.Symmetry.LowerCovDeriv

/-!
# Carter's Killing tensor on the Kerr metric

For the verified Kerr metric `kerrMetric M a` (Boyer–Lindquist coordinates `(t, r, θ, φ)`, built
from the Carter coframe) we define Carter's Killing tensor

`K = r² g + Δ (dt - a sin²θ dφ)² - (Σ² / Δ) dr²  = a² cos²θ ((e⁰)² - (e¹)²) + r² ((e²)² + (e³)²)`

and prove:

* `kerr_isKillingTensorAt_carter`: `K` satisfies Killing's equation `∇_(a K_bc) = 0` at every point
  of `kerrDomain M a`;
* `kerr_carterConstant_const`: the Carter constant `K_ab γ'^a γ'^b` is conserved along every
  (`C²`) geodesic of `kerrMetric M a`;
* `kerrCarterTensor_quadratic_eq`: Carter's explicit form
  `K(v, v) = p_θ² + (a E sin θ - L / sin θ)² + a² cos²θ μ²` with `p = g v`, `E = -p_t`, `L = p_φ`,
  `μ² = -g(v, v)`;
* energy and axial angular momentum conservation (`∂_t`, `∂_φ` are Killing vectors);
* the zero-spin check: at `a = 0` the Carter constant is the total angular momentum squared
  `r⁴ (θ'² + sin²θ φ'²)`.

The Killing equation is checked by the inverse-free formula `covDerivTensor02_eq_lower` with the
polynomial mixed tensor `K^a_b`; the resulting identity is the polynomial identity
`CarterKerr.cyc_poly`.
-/

namespace PseudoRiemannian

open CarterKerr

/-- **Carter's Killing tensor** of the Kerr metric in Boyer–Lindquist coordinates `(t, r, θ, φ)`:
`K = r² g + Δ (dt - a sin²θ dφ) ⊗ (dt - a sin²θ dφ) - (Σ² / Δ) dr ⊗ dr`. -/
noncomputable def kerrCarterTensor (M a : ℝ) (y : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  kT M a (y 1) (Real.cos (y 2)) i j

namespace CarterKerr

/-! ### One-variable derivatives -/

private theorem hR2 (r : ℝ) : HasDerivAt (fun r' : ℝ => r' ^ 2) (2 * r) r := by
  simpa using hasDerivAt_pow 2 r

private theorem hSr (a r c : ℝ) :
    HasDerivAt (fun r' : ℝ => r' ^ 2 + a ^ 2 * c ^ 2) (2 * r) r := by
  simpa using (hR2 r).add_const (a ^ 2 * c ^ 2)

private theorem hSa (a r : ℝ) : HasDerivAt (fun r' : ℝ => r' ^ 2 + a ^ 2) (2 * r) r := by
  simpa using (hR2 r).add_const (a ^ 2)

private theorem hDr (M a r : ℝ) :
    HasDerivAt (fun r' : ℝ => r' ^ 2 - 2 * M * r' + a ^ 2) (2 * r - 2 * M) r := by
  have h := ((hR2 r).sub ((hasDerivAt_id' r).const_mul (2 * M))).add_const (a ^ 2)
  convert h using 1
  ring

private theorem hSc (a r c : ℝ) :
    HasDerivAt (fun c' : ℝ => r ^ 2 + a ^ 2 * c' ^ 2) (2 * a ^ 2 * c) c := by
  have h := ((hR2 c).const_mul (a ^ 2)).const_add (r ^ 2)
  convert h using 1
  ring

private theorem hqc (c : ℝ) : HasDerivAt (fun c' : ℝ => 1 - c' ^ 2) (-2 * c) c := by
  have h := (hR2 c).const_sub 1
  convert h using 1
  ring

/-- Closes a derivative-value identity against a numerator table over `Σ² Δ²`
(the argument is a proof of `den M a r c ≠ 0`). -/
local macro "close_deriv " hQ:ident : tactic =>
  `(tactic| (rw [eq_div_iff $hQ]; simp only [den, gT, gRn, gCn, kRn, kCn, Pi.add_apply,
    Pi.sub_apply, Pi.neg_apply, Pi.pow_apply, Pi.mul_apply] <;> field_simp <;> ring))

/-- `r`-derivatives of the metric table. -/
theorem hasDerivAt_gT_r (M a r c : ℝ) (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0)
    (hD : r ^ 2 - 2 * M * r + a ^ 2 ≠ 0) (i j : Fin 4) :
    HasDerivAt (fun r' => gT M a r' c i j) (gRn M a r c i j / den M a r c) r := by
  have hQ : den M a r c ≠ 0 := mul_ne_zero (pow_ne_zero 2 hS) (pow_ne_zero 2 hD)
  have hD' : r * (r - 2 * M) + a ^ 2 ≠ 0 := fun h => hD (by linear_combination h)
  fin_cases i <;> fin_cases j <;>
    simp only [gT, gRn, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  all_goals try (simpa using hasDerivAt_const r (0 : ℝ))
  · refine (((hasDerivAt_const r (1 : ℝ)).sub
      (((hasDerivAt_id' r).const_mul (2 * M)).div (hSr a r c) hS)).neg).congr_deriv ?_
    close_deriv hQ
  · refine ((((hasDerivAt_id' r).const_mul (-2 * M * a)).mul_const (1 - c ^ 2)).div
      (hSr a r c) hS).congr_deriv ?_
    close_deriv hQ
  · refine ((hSr a r c).div (hDr M a r) hD).congr_deriv ?_
    close_deriv hQ
  · refine (hSr a r c).congr_deriv ?_
    close_deriv hQ
  · refine ((((hasDerivAt_id' r).const_mul (-2 * M * a)).mul_const (1 - c ^ 2)).div
      (hSr a r c) hS).congr_deriv ?_
    close_deriv hQ
  · refine (((((hSa a r).pow 2).sub (((hDr M a r).mul_const (a ^ 2)).mul_const (1 - c ^ 2))).mul_const
      (1 - c ^ 2)).div (hSr a r c) hS).congr_deriv ?_
    close_deriv hQ
/-- `c`-derivatives (`c = cos θ`) of the metric table. -/
theorem hasDerivAt_gT_c (M a r c : ℝ) (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0)
    (hD : r ^ 2 - 2 * M * r + a ^ 2 ≠ 0) (i j : Fin 4) :
    HasDerivAt (fun c' => gT M a r c' i j) (gCn M a r c i j / den M a r c) c := by
  have hQ : den M a r c ≠ 0 := mul_ne_zero (pow_ne_zero 2 hS) (pow_ne_zero 2 hD)
  have hD' : r * (r - 2 * M) + a ^ 2 ≠ 0 := fun h => hD (by linear_combination h)
  fin_cases i <;> fin_cases j <;>
    simp only [gT, gCn, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  all_goals try (simpa using hasDerivAt_const c (0 : ℝ))
  · refine (((hasDerivAt_const c (1 : ℝ)).sub
      ((hasDerivAt_const c (2 * M * r)).div (hSc a r c) hS)).neg).congr_deriv ?_
    close_deriv hQ
  · refine (((hqc c).const_mul (-2 * M * a * r)).div (hSc a r c) hS).congr_deriv ?_
    close_deriv hQ
  · refine ((hSc a r c).div (hasDerivAt_const c (r ^ 2 - 2 * M * r + a ^ 2)) hD).congr_deriv ?_
    close_deriv hQ
  · refine (hSc a r c).congr_deriv ?_
    close_deriv hQ
  · refine (((hqc c).const_mul (-2 * M * a * r)).div (hSc a r c) hS).congr_deriv ?_
    close_deriv hQ
  · refine ((((hasDerivAt_const c ((r ^ 2 + a ^ 2) ^ 2)).sub
      ((hqc c).const_mul ((r ^ 2 - 2 * M * r + a ^ 2) * a ^ 2))).mul (hqc c)).div
      (hSc a r c) hS).congr_deriv ?_
    close_deriv hQ
private theorem kT_r_of (M a r c : ℝ) (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0)
    (hD : r ^ 2 - 2 * M * r + a ^ 2 ≠ 0) (i j : Fin 4) {X : ℝ}
    (hx : HasDerivAt (fun r' => xT M a r' c i j) X r)
    (hX : 2 * r * gT M a r c i j + r ^ 2 * (gRn M a r c i j / den M a r c) + X =
      kRn M a r c i j / den M a r c) :
    HasDerivAt (fun r' => kT M a r' c i j) (kRn M a r c i j / den M a r c) r :=
  (((hR2 r).mul (hasDerivAt_gT_r M a r c hS hD i j)).add hx).congr_deriv hX

private theorem kT_c_of (M a r c : ℝ) (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0)
    (hD : r ^ 2 - 2 * M * r + a ^ 2 ≠ 0) (i j : Fin 4) {X : ℝ}
    (hx : HasDerivAt (fun c' => xT M a r c' i j) X c)
    (hX : 0 * gT M a r c i j + r ^ 2 * (gCn M a r c i j / den M a r c) + X =
      kCn M a r c i j / den M a r c) :
    HasDerivAt (fun c' => kT M a r c' i j) (kCn M a r c i j / den M a r c) c :=
  (((hasDerivAt_const c (r ^ 2)).mul (hasDerivAt_gT_c M a r c hS hD i j)).add hx).congr_deriv hX

private theorem kT_r_00 (M a r c : ℝ) (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0)
    (hD : r ^ 2 - 2 * M * r + a ^ 2 ≠ 0) :
    HasDerivAt (fun r' => kT M a r' c 0 0) (kRn M a r c 0 0 / den M a r c) r := by
  have hQ : den M a r c ≠ 0 := mul_ne_zero (pow_ne_zero 2 hS) (pow_ne_zero 2 hD)
  have hD' : r * (r - 2 * M) + a ^ 2 ≠ 0 := fun h => hD (by linear_combination h)
  refine kT_r_of M a r c hS hD 0 0 (hDr M a r) ?_
  close_deriv hQ
private theorem kT_r_03 (M a r c : ℝ) (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0)
    (hD : r ^ 2 - 2 * M * r + a ^ 2 ≠ 0) :
    HasDerivAt (fun r' => kT M a r' c 0 3) (kRn M a r c 0 3 / den M a r c) r := by
  have hQ : den M a r c ≠ 0 := mul_ne_zero (pow_ne_zero 2 hS) (pow_ne_zero 2 hD)
  have hD' : r * (r - 2 * M) + a ^ 2 ≠ 0 := fun h => hD (by linear_combination h)
  refine kT_r_of M a r c hS hD 0 3 (((hDr M a r).neg.mul_const a).mul_const (1 - c ^ 2)) ?_
  close_deriv hQ
private theorem kT_r_11 (M a r c : ℝ) (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0)
    (hD : r ^ 2 - 2 * M * r + a ^ 2 ≠ 0) :
    HasDerivAt (fun r' => kT M a r' c 1 1) (kRn M a r c 1 1 / den M a r c) r := by
  have hQ : den M a r c ≠ 0 := mul_ne_zero (pow_ne_zero 2 hS) (pow_ne_zero 2 hD)
  have hD' : r * (r - 2 * M) + a ^ 2 ≠ 0 := fun h => hD (by linear_combination h)
  refine kT_r_of M a r c hS hD 1 1 (((hSr a r c).pow 2).neg.div (hDr M a r) hD) ?_
  close_deriv hQ
private theorem kT_r_22 (M a r c : ℝ) (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0)
    (hD : r ^ 2 - 2 * M * r + a ^ 2 ≠ 0) :
    HasDerivAt (fun r' => kT M a r' c 2 2) (kRn M a r c 2 2 / den M a r c) r := by
  have hQ : den M a r c ≠ 0 := mul_ne_zero (pow_ne_zero 2 hS) (pow_ne_zero 2 hD)
  have hD' : r * (r - 2 * M) + a ^ 2 ≠ 0 := fun h => hD (by linear_combination h)
  refine kT_r_of M a r c hS hD 2 2 (hasDerivAt_const r (0 : ℝ)) ?_
  close_deriv hQ
private theorem kT_r_33 (M a r c : ℝ) (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0)
    (hD : r ^ 2 - 2 * M * r + a ^ 2 ≠ 0) :
    HasDerivAt (fun r' => kT M a r' c 3 3) (kRn M a r c 3 3 / den M a r c) r := by
  have hQ : den M a r c ≠ 0 := mul_ne_zero (pow_ne_zero 2 hS) (pow_ne_zero 2 hD)
  have hD' : r * (r - 2 * M) + a ^ 2 ≠ 0 := fun h => hD (by linear_combination h)
  refine kT_r_of M a r c hS hD 3 3
    (((hDr M a r).mul_const (a ^ 2)).mul_const ((1 - c ^ 2) ^ 2)) ?_
  close_deriv hQ
private theorem kT_c_00 (M a r c : ℝ) (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0)
    (hD : r ^ 2 - 2 * M * r + a ^ 2 ≠ 0) :
    HasDerivAt (fun c' => kT M a r c' 0 0) (kCn M a r c 0 0 / den M a r c) c := by
  have hQ : den M a r c ≠ 0 := mul_ne_zero (pow_ne_zero 2 hS) (pow_ne_zero 2 hD)
  have hD' : r * (r - 2 * M) + a ^ 2 ≠ 0 := fun h => hD (by linear_combination h)
  refine kT_c_of M a r c hS hD 0 0 (hasDerivAt_const c (r ^ 2 - 2 * M * r + a ^ 2)) ?_
  close_deriv hQ
private theorem kT_c_03 (M a r c : ℝ) (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0)
    (hD : r ^ 2 - 2 * M * r + a ^ 2 ≠ 0) :
    HasDerivAt (fun c' => kT M a r c' 0 3) (kCn M a r c 0 3 / den M a r c) c := by
  have hQ : den M a r c ≠ 0 := mul_ne_zero (pow_ne_zero 2 hS) (pow_ne_zero 2 hD)
  have hD' : r * (r - 2 * M) + a ^ 2 ≠ 0 := fun h => hD (by linear_combination h)
  refine kT_c_of M a r c hS hD 0 3 ((hqc c).const_mul (-(r ^ 2 - 2 * M * r + a ^ 2) * a)) ?_
  close_deriv hQ
private theorem kT_c_11 (M a r c : ℝ) (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0)
    (hD : r ^ 2 - 2 * M * r + a ^ 2 ≠ 0) :
    HasDerivAt (fun c' => kT M a r c' 1 1) (kCn M a r c 1 1 / den M a r c) c := by
  have hQ : den M a r c ≠ 0 := mul_ne_zero (pow_ne_zero 2 hS) (pow_ne_zero 2 hD)
  have hD' : r * (r - 2 * M) + a ^ 2 ≠ 0 := fun h => hD (by linear_combination h)
  refine kT_c_of M a r c hS hD 1 1 (((hSc a r c).pow 2).neg.div
    (hasDerivAt_const c (r ^ 2 - 2 * M * r + a ^ 2)) hD) ?_
  close_deriv hQ
private theorem kT_c_22 (M a r c : ℝ) (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0)
    (hD : r ^ 2 - 2 * M * r + a ^ 2 ≠ 0) :
    HasDerivAt (fun c' => kT M a r c' 2 2) (kCn M a r c 2 2 / den M a r c) c := by
  have hQ : den M a r c ≠ 0 := mul_ne_zero (pow_ne_zero 2 hS) (pow_ne_zero 2 hD)
  have hD' : r * (r - 2 * M) + a ^ 2 ≠ 0 := fun h => hD (by linear_combination h)
  refine kT_c_of M a r c hS hD 2 2 (hasDerivAt_const c (0 : ℝ)) ?_
  close_deriv hQ
private theorem kT_c_33 (M a r c : ℝ) (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0)
    (hD : r ^ 2 - 2 * M * r + a ^ 2 ≠ 0) :
    HasDerivAt (fun c' => kT M a r c' 3 3) (kCn M a r c 3 3 / den M a r c) c := by
  have hQ : den M a r c ≠ 0 := mul_ne_zero (pow_ne_zero 2 hS) (pow_ne_zero 2 hD)
  have hD' : r * (r - 2 * M) + a ^ 2 ≠ 0 := fun h => hD (by linear_combination h)
  refine kT_c_of M a r c hS hD 3 3
    (((hqc c).pow 2).const_mul ((r ^ 2 - 2 * M * r + a ^ 2) * a ^ 2)) ?_
  close_deriv hQ
/-- `r`-derivatives of the Carter tensor table. -/
theorem hasDerivAt_kT_r (M a r c : ℝ) (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0)
    (hD : r ^ 2 - 2 * M * r + a ^ 2 ≠ 0) (i j : Fin 4) :
    HasDerivAt (fun r' => kT M a r' c i j) (kRn M a r c i j / den M a r c) r := by
  fin_cases i <;> fin_cases j
  · exact kT_r_00 M a r c hS hD
  · simpa [kT, gT, xT, kRn] using hasDerivAt_const r (0 : ℝ)
  · simpa [kT, gT, xT, kRn] using hasDerivAt_const r (0 : ℝ)
  · exact kT_r_03 M a r c hS hD
  · simpa [kT, gT, xT, kRn] using hasDerivAt_const r (0 : ℝ)
  · exact kT_r_11 M a r c hS hD
  · simpa [kT, gT, xT, kRn] using hasDerivAt_const r (0 : ℝ)
  · simpa [kT, gT, xT, kRn] using hasDerivAt_const r (0 : ℝ)
  · simpa [kT, gT, xT, kRn] using hasDerivAt_const r (0 : ℝ)
  · simpa [kT, gT, xT, kRn] using hasDerivAt_const r (0 : ℝ)
  · exact kT_r_22 M a r c hS hD
  · simpa [kT, gT, xT, kRn] using hasDerivAt_const r (0 : ℝ)
  · exact kT_r_03 M a r c hS hD
  · simpa [kT, gT, xT, kRn] using hasDerivAt_const r (0 : ℝ)
  · simpa [kT, gT, xT, kRn] using hasDerivAt_const r (0 : ℝ)
  · exact kT_r_33 M a r c hS hD

/-- `c`-derivatives (`c = cos θ`) of the Carter tensor table. -/
theorem hasDerivAt_kT_c (M a r c : ℝ) (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0)
    (hD : r ^ 2 - 2 * M * r + a ^ 2 ≠ 0) (i j : Fin 4) :
    HasDerivAt (fun c' => kT M a r c' i j) (kCn M a r c i j / den M a r c) c := by
  fin_cases i <;> fin_cases j
  · exact kT_c_00 M a r c hS hD
  · simpa [kT, gT, xT, kCn] using hasDerivAt_const c (0 : ℝ)
  · simpa [kT, gT, xT, kCn] using hasDerivAt_const c (0 : ℝ)
  · exact kT_c_03 M a r c hS hD
  · simpa [kT, gT, xT, kCn] using hasDerivAt_const c (0 : ℝ)
  · exact kT_c_11 M a r c hS hD
  · simpa [kT, gT, xT, kCn] using hasDerivAt_const c (0 : ℝ)
  · simpa [kT, gT, xT, kCn] using hasDerivAt_const c (0 : ℝ)
  · simpa [kT, gT, xT, kCn] using hasDerivAt_const c (0 : ℝ)
  · simpa [kT, gT, xT, kCn] using hasDerivAt_const c (0 : ℝ)
  · exact kT_c_22 M a r c hS hD
  · simpa [kT, gT, xT, kCn] using hasDerivAt_const c (0 : ℝ)
  · exact kT_c_03 M a r c hS hD
  · simpa [kT, gT, xT, kCn] using hasDerivAt_const c (0 : ℝ)
  · simpa [kT, gT, xT, kCn] using hasDerivAt_const c (0 : ℝ)
  · exact kT_c_33 M a r c hS hD

/-! ### Coordinate calculus on the Kerr domain -/

variable {M a : ℝ} {x : Fin 4 → ℝ}

/-- `Σ ≠ 0` on the Kerr domain, in the `(r, cos θ)` form used by the tables. -/
theorem sigma_ne (hx : x ∈ kerrDomain M a) : x 1 ^ 2 + a ^ 2 * Real.cos (x 2) ^ 2 ≠ 0 :=
  hx.1.ne'

/-- `Δ ≠ 0` on the Kerr domain, in the form used by the tables. -/
theorem delta_ne (hx : x ∈ kerrDomain M a) : x 1 ^ 2 - 2 * M * x 1 + a ^ 2 ≠ 0 :=
  hx.2.1.ne'

/-- On the Kerr domain the metric is the `(r, cos θ)` table. -/
theorem val_eq (hx : x ∈ kerrDomain M a) (i j : Fin 4) :
    (kerrMetric M a).val x i j = gT M a (x 1) (Real.cos (x 2)) i j := by
  rw [kerrMetric_eq_boyerLindquist M a hx]
  have hs : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := Real.sin_sq (x 2)
  fin_cases i <;> fin_cases j <;>
    simp [kerrBoyerLindquistMatrix, gT, kerrSigma, kerrDelta, hs]

/-- Partial derivatives of a differentiable function of `(r, cos θ)`. -/
theorem partialDeriv_rc {F : ℝ → ℝ → ℝ} {dr dc : ℝ}
    (hf : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => F (y 1) (Real.cos (y 2))) x)
    (hr : HasDerivAt (fun r => F r (Real.cos (x 2))) dr (x 1))
    (hc : HasDerivAt (fun c => F (x 1) c) dc (Real.cos (x 2))) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => F (y 1) (Real.cos (y 2))) x =
      rcD dr dc (Real.sin (x 2)) μ := by
  have hθ : HasDerivAt (fun θ => F (x 1) (Real.cos θ)) (dc * -Real.sin (x 2)) (x 2) :=
    hc.comp (x 2) (Real.hasDerivAt_cos (x 2))
  have h0 := partialDeriv_r_th_zero (F := fun r θ => F r (Real.cos θ)) hf
  have h1 := partialDeriv_r_th_one (F := fun r θ => F r (Real.cos θ)) hf hr
  have h2 := partialDeriv_r_th_two (F := fun r θ => F r (Real.cos θ)) hf hθ
  have h3 := partialDeriv_r_th_three (F := fun r θ => F r (Real.cos θ)) hf
  fin_cases μ
  · exact h0
  · exact h1
  · rw [show ((fun i => i) ⟨2, by decide⟩ : Fin 4) = 2 from rfl, h2]
    simp only [rcD]
    ring
  · exact h3

/-- The metric table is differentiable in `x` on the Kerr domain. -/
theorem differentiableAt_gT (hx : x ∈ kerrDomain M a) (i j : Fin 4) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ => gT M a (y 1) (Real.cos (y 2)) i j) x := by
  have hS := sigma_ne hx
  have hD := delta_ne hx
  fin_cases i <;> fin_cases j <;>
    simp only [gT, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    fun_prop (disch := assumption)

/-- The Carter tensor table is differentiable in `x` on the Kerr domain. -/
theorem differentiableAt_kT (hx : x ∈ kerrDomain M a) (i j : Fin 4) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ => kT M a (y 1) (Real.cos (y 2)) i j) x := by
  have hD := delta_ne hx
  unfold kT
  refine DifferentiableAt.add ?_ ?_
  · exact (by fun_prop : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y 1 ^ 2) x).mul
      (differentiableAt_gT hx i j)
  · fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      fun_prop (disch := assumption)

/-- Partial derivatives of the Kerr metric on its domain, from the polynomial tables. -/
theorem partialDeriv_val (hx : x ∈ kerrDomain M a) (μ i j : Fin 4) :
    partialDeriv μ (fun y => (kerrMetric M a).val y i j) x =
      dGn M a (x 1) (Real.cos (x 2)) (Real.sin (x 2)) μ i j *
        (den M a (x 1) (Real.cos (x 2)))⁻¹ := by
  rw [partialDeriv_congr_on μ (isOpen_kerrDomain M a) hx (fun y hy => val_eq hy i j),
    partialDeriv_rc (F := fun r c => gT M a r c i j) (differentiableAt_gT hx i j)
      (hasDerivAt_gT_r M a _ _ (sigma_ne hx) (delta_ne hx) i j)
      (hasDerivAt_gT_c M a _ _ (sigma_ne hx) (delta_ne hx) i j) μ,
    dGn, ← rcD_mul]
  simp only [div_eq_mul_inv]

/-- Partial derivatives of Carter's tensor on the Kerr domain, from the polynomial tables. -/
theorem partialDeriv_carter (hx : x ∈ kerrDomain M a) (μ i j : Fin 4) :
    partialDeriv μ (fun y => kerrCarterTensor M a y i j) x =
      dKn M a (x 1) (Real.cos (x 2)) (Real.sin (x 2)) μ i j *
        (den M a (x 1) (Real.cos (x 2)))⁻¹ := by
  unfold kerrCarterTensor
  rw [partialDeriv_rc (F := fun r c => kT M a r c i j) (differentiableAt_kT hx i j)
      (hasDerivAt_kT_r M a _ _ (sigma_ne hx) (delta_ne hx) i j)
      (hasDerivAt_kT_c M a _ _ (sigma_ne hx) (delta_ne hx) i j) μ,
    dKn, ← rcD_mul]
  simp only [div_eq_mul_inv]

end CarterKerr

variable {M a : ℝ} {x : Fin 4 → ℝ}

/-- Carter's tensor is symmetric. -/
theorem kerrCarterTensor_symm (y : Fin 4 → ℝ) (i j : Fin 4) :
    kerrCarterTensor M a y i j = kerrCarterTensor M a y j i :=
  kT_symm M a _ _ i j

/-- Carter's tensor `K = r² g + Δ w ⊗ w - (Σ² / Δ) dr ⊗ dr` written with the Kerr metric itself
(`w = dt - a sin²θ dφ`). -/
theorem kerrCarterTensor_eq (hx : x ∈ kerrDomain M a) (i j : Fin 4) :
    kerrCarterTensor M a x i j =
      x 1 ^ 2 * (kerrMetric M a).val x i j + xT M a (x 1) (Real.cos (x 2)) i j := by
  rw [CarterKerr.val_eq hx]
  rfl

/-- Raising an index of Carter's tensor: `g_{de} L^e_b = K_{db}` with the polynomial mixed tensor
`L = r² 𝟙 - ((r² + a²) ∂_t + a ∂_φ) ⊗ (dt - a sin²θ dφ) - Σ ∂_r ⊗ dr`. -/
theorem kerr_sum_val_mul_carterMixed (hx : x ∈ kerrDomain M a) (d b : Fin 4) :
    ∑ e : Fin 4, (kerrMetric M a).val x d e * lT a (x 1) (Real.cos (x 2)) e b =
      kerrCarterTensor M a x d b := by
  simp only [CarterKerr.val_eq hx]
  exact sum_gT_mul_lT M a _ _ (CarterKerr.sigma_ne hx) d b

/-- **Carter's tensor is a Killing tensor of Kerr**: `∇_(a K_bc) = 0` at every point of the
Boyer–Lindquist domain `kerrDomain M a` (`Σ > 0`, `Δ > 0`, `sin θ ≠ 0`). -/
theorem kerr_isKillingTensorAt_carter (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).IsKillingTensorAt (kerrCarterTensor M a) x := by
  have hL := kerr_sum_val_mul_carterMixed hx
  have hR : ∀ d b : Fin 4, ∑ e : Fin 4, (kerrMetric M a).val x d e *
      lT a (x 1) (Real.cos (x 2)) e b = kerrCarterTensor M a x b d :=
    fun d b => (hL d b).trans (kerrCarterTensor_symm x d b)
  have hcov : ∀ i j k : Fin 4, (kerrMetric M a).covDerivTensor02 (kerrCarterTensor M a) i j k x =
      covGen (dKn M a (x 1) (Real.cos (x 2)) (Real.sin (x 2)))
        (dGn M a (x 1) (Real.cos (x 2)) (Real.sin (x 2))) (lT a (x 1) (Real.cos (x 2))) i j k *
        (den M a (x 1) (Real.cos (x 2)))⁻¹ := by
    intro i j k
    rw [MetricField.covDerivTensor02_eq_lower _ hx hL hR, ← covGen_mul]
    unfold covGen MetricField.christoffelLower
    simp only [CarterKerr.partialDeriv_val hx, CarterKerr.partialDeriv_carter hx]
  intro i j k
  rw [hcov, hcov, hcov, ← add_mul, ← add_mul,
    cyc_poly M a (x 1) (Real.cos (x 2)) (Real.sin (x 2)) i j k, zero_mul]

/-- The components of Carter's tensor are differentiable on the Kerr domain. -/
theorem differentiableAt_kerrCarterTensor (hx : x ∈ kerrDomain M a) (i j : Fin 4) :
    DifferentiableAt ℝ (fun y => kerrCarterTensor M a y i j) x :=
  CarterKerr.differentiableAt_kT hx i j

/-- **Conservation of the Carter constant.** Along every geodesic `γ` of the Kerr metric on a
convex parameter set `I` (with `C²` coordinate components), `K_{ab} γ'^a γ'^b` is constant. -/
theorem kerr_carterConstant_const {γ : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hγ : ∀ s ∈ I, ∀ μ : Fin 4, ContDiffAt ℝ 2 (fun t => γ t μ) s)
    (hgeo : (kerrMetric M a).IsGeodesic γ I) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    MetricField.killingTensorInner (kerrCarterTensor M a) γ s₁ =
      MetricField.killingTensorInner (kerrCarterTensor M a) γ s₂ :=
  (kerrMetric M a).killingTensorInner_const hI
    (fun s hs => differentiableAt_kerrCarterTensor (hgeo s hs).1) hγ
    (fun s hs => kerr_isKillingTensorAt_carter (hgeo s hs).1) hgeo hs₁ hs₂

/-! ### Energy and axial angular momentum -/

/-- The Kerr metric is `C¹` on its domain. -/
theorem kerrMetric_isSmooth_one (M a : ℝ) : (kerrMetric M a).IsSmooth 1 :=
  (kerrCoframe M a).metric_isSmooth ((kerrCoframe_isSmooth M a).of_le (by norm_num))

/-- `∂_t = Pi.single 0 1` is a Killing vector of Kerr. -/
theorem kerr_time_isKillingAt (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).IsKillingAt (fun _ => Pi.single (M := fun _ : Fin 4 => ℝ) 0 1) x :=
  (kerrMetric M a).coordBasis_isKillingAt hx 0 fun μ ν => by
    rw [CarterKerr.partialDeriv_val hx]
    simp [dGn, rcD]

/-- `∂_φ = Pi.single 3 1` is a Killing vector of Kerr. -/
theorem kerr_phi_isKillingAt (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).IsKillingAt (fun _ => Pi.single (M := fun _ : Fin 4 => ℝ) 3 1) x :=
  (kerrMetric M a).coordBasis_isKillingAt hx 3 fun μ ν => by
    rw [CarterKerr.partialDeriv_val hx]
    simp [dGn, rcD]

/-- **Energy conservation**: `g(∂_t, γ') = -E` is constant along Kerr geodesics. -/
theorem kerr_energy_const {γ : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hγ : ∀ s ∈ I, ∀ μ : Fin 4, ContDiffAt ℝ 2 (fun t => γ t μ) s)
    (hgeo : (kerrMetric M a).IsGeodesic γ I) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    (kerrMetric M a).killingInner (fun _ => Pi.single (M := fun _ : Fin 4 => ℝ) 0 1) γ s₁ =
      (kerrMetric M a).killingInner (fun _ => Pi.single (M := fun _ : Fin 4 => ℝ) 0 1) γ s₂ :=
  (kerrMetric M a).killingInner_const (K := fun _ => Pi.single (M := fun _ : Fin 4 => ℝ) 0 1) hI
    (kerrMetric_isSmooth_one M a) (fun _ _ _ => differentiableAt_const _) hγ
    (fun s hs => kerr_time_isKillingAt (M := M) (a := a) (hgeo s hs).1) hgeo hs₁ hs₂

/-- **Axial angular momentum conservation**: `g(∂_φ, γ') = L` is constant along Kerr geodesics. -/
theorem kerr_angularMomentum_const {γ : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hγ : ∀ s ∈ I, ∀ μ : Fin 4, ContDiffAt ℝ 2 (fun t => γ t μ) s)
    (hgeo : (kerrMetric M a).IsGeodesic γ I) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    (kerrMetric M a).killingInner (fun _ => Pi.single (M := fun _ : Fin 4 => ℝ) 3 1) γ s₁ =
      (kerrMetric M a).killingInner (fun _ => Pi.single (M := fun _ : Fin 4 => ℝ) 3 1) γ s₂ :=
  (kerrMetric M a).killingInner_const (K := fun _ => Pi.single (M := fun _ : Fin 4 => ℝ) 3 1) hI
    (kerrMetric_isSmooth_one M a) (fun _ _ _ => differentiableAt_const _) hγ
    (fun s hs => kerr_phi_isKillingAt (M := M) (a := a) (hgeo s hs).1) hgeo hs₁ hs₂

/-! ### Carter's form of the constant and the zero-spin check -/

/-- Covariant components `p_μ = g_{μν} v^ν` of a vector `v` at `x` in the Kerr metric. -/
noncomputable def kerrMomentum (M a : ℝ) (x v : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  ∑ ν : Fin 4, (kerrMetric M a).val x μ ν * v ν

/-- **Carter's form of the Carter constant.** For every vector `v` at `x ∈ kerrDomain M a`, with
`p = g v`, `E = -p_t`, `L = p_φ` and `μ² = -g(v, v)`:
`K(v, v) = p_θ² + (a E sin θ - L / sin θ)² + a² cos²θ μ²`. -/
theorem kerrCarterTensor_quadratic_eq (hx : x ∈ kerrDomain M a) (v : Fin 4 → ℝ) :
    ∑ i : Fin 4, ∑ j : Fin 4, kerrCarterTensor M a x i j * v i * v j =
      kerrMomentum M a x v 2 ^ 2 +
        (a * (-kerrMomentum M a x v 0) * Real.sin (x 2) -
          kerrMomentum M a x v 3 / Real.sin (x 2)) ^ 2 +
        a ^ 2 * Real.cos (x 2) ^ 2 *
          (-∑ i : Fin 4, ∑ j : Fin 4, (kerrMetric M a).val x i j * v i * v j) := by
  have hS := CarterKerr.sigma_ne hx
  have hD := CarterKerr.delta_ne hx
  have hD' : x 1 * (x 1 - 2 * M) + a ^ 2 ≠ 0 := fun h => hD (by linear_combination h)
  have hs : Real.sin (x 2) ≠ 0 := hx.2.2
  have hsq : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := Real.sin_sq (x 2)
  have hq : 1 - Real.cos (x 2) ^ 2 ≠ 0 := hsq ▸ pow_ne_zero 2 hs
  have key : ∀ A B : ℝ, (A * Real.sin (x 2) - B / Real.sin (x 2)) ^ 2 =
      A ^ 2 * (1 - Real.cos (x 2) ^ 2) - 2 * A * B + B ^ 2 / (1 - Real.cos (x 2) ^ 2) := by
    intro A B
    rw [← hsq]
    field_simp
    ring
  rw [key]
  simp only [kerrMomentum, kerrCarterTensor, CarterKerr.val_eq hx, Fin.sum_univ_four, kT, gT, xT]
  field_simp
  ring

/-- Carter's constant in momentum form: `p_θ² + (a E sin θ - L / sin θ)² + a² cos²θ μ²` for the
vector `v` at `x`, where `p = g v`, `E = -p_t`, `L = p_φ`, `μ² = -g(v, v)`. -/
noncomputable def kerrCarterConstant (M a : ℝ) (x v : Fin 4 → ℝ) : ℝ :=
  kerrMomentum M a x v 2 ^ 2 +
    (a * (-kerrMomentum M a x v 0) * Real.sin (x 2) - kerrMomentum M a x v 3 / Real.sin (x 2)) ^ 2 +
    a ^ 2 * Real.cos (x 2) ^ 2 *
      (-∑ i : Fin 4, ∑ j : Fin 4, (kerrMetric M a).val x i j * v i * v j)

/-- **Conservation of Carter's constant in momentum form** along every (`C²`) Kerr geodesic on a
convex parameter set. -/
theorem kerr_carterConstant_momentum_const {γ : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hγ : ∀ s ∈ I, ∀ μ : Fin 4, ContDiffAt ℝ 2 (fun t => γ t μ) s)
    (hgeo : (kerrMetric M a).IsGeodesic γ I) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    kerrCarterConstant M a (γ s₁) (fun μ => curveVel γ μ s₁) =
      kerrCarterConstant M a (γ s₂) (fun μ => curveVel γ μ s₂) := by
  unfold kerrCarterConstant
  rw [← kerrCarterTensor_quadratic_eq (hgeo s₁ hs₁).1,
    ← kerrCarterTensor_quadratic_eq (hgeo s₂ hs₂).1]
  exact kerr_carterConstant_const hI hγ hgeo hs₁ hs₂

/-- **Zero-spin check.** At `a = 0` Carter's quadratic quantity is the total angular momentum
squared `r⁴ (θ'² + sin²θ φ'²)` (no domain hypothesis needed). -/
theorem kerr_carterConstant_zero_spin (M : ℝ) (γ : ℝ → Fin 4 → ℝ) (s : ℝ) :
    MetricField.killingTensorInner (kerrCarterTensor M 0) γ s =
      γ s 1 ^ 4 * (curveVel γ 2 s ^ 2 + Real.sin (γ s 2) ^ 2 * curveVel γ 3 s ^ 2) := by
  unfold MetricField.killingTensorInner kerrCarterTensor
  simp only [Fin.sum_univ_four, kT, gT, xT]
  rw [Real.sin_sq]
  by_cases hr : γ s 1 = 0
  · simp [hr]
  · field_simp
    ring

end PseudoRiemannian
