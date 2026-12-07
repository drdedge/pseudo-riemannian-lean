import PseudoRiemannian.Diagonal.Curvature
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The 4D Reissner–Nordström Electrovacuum Solution

This file formalizes the 4-dimensional Reissner–Nordström charged black-hole metric in
Schwarzschild-like coordinates `(t, r, θ, φ) = (x 0, x 1, x 2, x 3)` with mass `M : ℝ` and
electric charge `Q : ℝ`:

`f(r) = 1 - 2 M / r + Q² / r²`
`ds² = -f(r) dt² + f(r)⁻¹ dr² + r² dθ² + r² sin²(θ) dφ²`

defined on the open coordinate domain
`rnDomain M Q = {x : Fin 4 → ℝ | 0 < x 1 ∧ rnF M Q (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0}`.

## Main results

* `rnF`, `rnDomain`, `rnDiag`, `reissnerNordstrom`: lapse function, open domain, diagonal metric,
  and `MetricField 4`
* `rn_isSmooth`: smoothness of all orders on `rnDomain M Q`
* Explicit formulas for all 13 nonzero Christoffel symbols and vanishing of the remaining 51
* Explicit formulas for all 12 nonzero sectional Riemann components and vanishing of the rest
* Explicit Ricci tensor: `R_{00} = f(r) Q² / r⁴`, `R_{11} = -Q² / (f(r) r⁴)`,
  `R_{22} = Q² / r²`, `R_{33} = Q² sin² θ / r²`, and `R_{μν} = 0` for `μ ≠ ν`
* `rn_scalarCurvature_zero`: `R = 0`
* `rn_einstein`, `rn_electrovacuum`: `G_{μν} = R_{μν} = 8 π T^{EM}_{μν}` for the radial electric
  field stress-energy tensor
* `rn_kretschmann`: `K = 48 M² / r⁶ - 96 M Q² / r⁷ + 56 Q⁴ / r⁸`
-/

namespace PseudoRiemannian

open scoped ContDiff

section DomainAndMetric

/-- The Reissner–Nordström metric lapse function `f(r) = 1 - 2 M / r + Q² / r²`. -/
noncomputable def rnF (M Q r : ℝ) : ℝ :=
  1 - 2 * M / r + Q ^ 2 / r ^ 2

/-- The open Reissner–Nordström coordinate domain in `(t, r, θ, φ)` coordinates:
`r > 0`, `f(r) ≠ 0`, and `sin θ ≠ 0`. -/
def rnDomain (M Q : ℝ) : Set (Fin 4 → ℝ) :=
  {x | 0 < x 1 ∧ rnF M Q (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0}

/-- The Reissner–Nordström coordinate domain is open in `Fin 4 → ℝ`. -/
theorem isOpen_rnDomain (M Q : ℝ) : IsOpen (rnDomain M Q) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rcases hx with ⟨hr, hf, hsin⟩
  have h1 : {y : Fin 4 → ℝ | 0 < y 1} ∈ nhds x :=
    (isOpen_lt continuous_const (continuous_apply (1 : Fin 4))).mem_nhds hr
  have hf_cont : ContinuousAt (fun y : Fin 4 → ℝ => rnF M Q (y 1)) x := by
    unfold rnF
    exact (continuousAt_const.sub
      (continuousAt_const.div (continuous_apply (1 : Fin 4)).continuousAt hr.ne')).add
      (continuousAt_const.div ((continuous_apply (1 : Fin 4)).pow 2).continuousAt
        (pow_ne_zero 2 hr.ne'))
  have h2 : {y : Fin 4 → ℝ | rnF M Q (y 1) ≠ 0} ∈ nhds x :=
    hf_cont.eventually_ne hf
  have h3 : {y : Fin 4 → ℝ | Real.sin (y 2) ≠ 0} ∈ nhds x :=
    (Real.differentiable_sin.continuous.comp (continuous_apply (2 : Fin 4))).continuousAt.eventually_ne
      hsin
  exact Filter.mem_of_superset (Filter.inter_mem h1 (Filter.inter_mem h2 h3))
    (fun _ ⟨hy1, hy2, hy3⟩ => ⟨hy1, hy2, hy3⟩)

/-- The 4D Reissner–Nordström metric as a `DiagonalMetric 4` on `rnDomain M Q`. -/
noncomputable def rnDiag (M Q : ℝ) : DiagonalMetric 4 where
  domain := rnDomain M Q
  isOpen_domain := isOpen_rnDomain M Q
  diag i x :=
    match i with
    | 0 => -rnF M Q (x 1)
    | 1 => (rnF M Q (x 1))⁻¹
    | 2 => (x 1) ^ 2
    | 3 => (x 1) ^ 2 * Real.sin (x 2) ^ 2
  diag_ne_zero x hx i := by
    rcases hx with ⟨hr, hf, hsin⟩
    fin_cases i
    · exact neg_ne_zero.mpr hf
    · exact inv_ne_zero hf
    · exact pow_ne_zero 2 hr.ne'
    · exact mul_ne_zero (pow_ne_zero 2 hr.ne') (pow_ne_zero 2 hsin)

/-- The 4D Reissner–Nordström metric as a `MetricField 4` on `rnDomain M Q`. -/
noncomputable def reissnerNordstrom (M Q : ℝ) : MetricField 4 :=
  (rnDiag M Q).toMetricField

/-- The domain of `rnDiag M Q` is `rnDomain M Q`. -/
@[simp]
theorem rnDiag_domain (M Q : ℝ) :
    (rnDiag M Q).domain = rnDomain M Q := rfl

/-- The domain of `reissnerNordstrom M Q` is `rnDomain M Q`. -/
@[simp]
theorem reissnerNordstrom_domain (M Q : ℝ) :
    (reissnerNordstrom M Q).domain = rnDomain M Q := rfl

/-- The `0`-th diagonal entry of `rnDiag M Q` is `-rnF M Q (x 1)`. -/
@[simp]
theorem rnDiag_diag_0 (M Q : ℝ) (x : Fin 4 → ℝ) :
    (rnDiag M Q).diag 0 x = -rnF M Q (x 1) := rfl

/-- The `1`-st diagonal entry of `rnDiag M Q` is `(rnF M Q (x 1))⁻¹`. -/
@[simp]
theorem rnDiag_diag_1 (M Q : ℝ) (x : Fin 4 → ℝ) :
    (rnDiag M Q).diag 1 x = (rnF M Q (x 1))⁻¹ := rfl

/-- The `2`-nd diagonal entry of `rnDiag M Q` is `(x 1) ^ 2`. -/
@[simp]
theorem rnDiag_diag_2 (M Q : ℝ) (x : Fin 4 → ℝ) :
    (rnDiag M Q).diag 2 x = (x 1) ^ 2 := rfl

/-- The `3`-rd diagonal entry of `rnDiag M Q` is `(x 1) ^ 2 * Real.sin (x 2) ^ 2`. -/
@[simp]
theorem rnDiag_diag_3 (M Q : ℝ) (x : Fin 4 → ℝ) :
    (rnDiag M Q).diag 3 x = (x 1) ^ 2 * Real.sin (x 2) ^ 2 := rfl

private theorem rnDiag_diag_0_eq (M Q : ℝ) :
    (rnDiag M Q).diag 0 = fun x : Fin 4 → ℝ => -rnF M Q (x 1) := rfl

private theorem rnDiag_diag_1_eq (M Q : ℝ) :
    (rnDiag M Q).diag 1 = fun x : Fin 4 → ℝ => (rnF M Q (x 1))⁻¹ := rfl

private theorem rnDiag_diag_2_eq (M Q : ℝ) :
    (rnDiag M Q).diag 2 = fun x : Fin 4 → ℝ => (x 1) ^ 2 := rfl

private theorem rnDiag_diag_3_eq (M Q : ℝ) :
    (rnDiag M Q).diag 3 = fun x : Fin 4 → ℝ => (x 1) ^ 2 * Real.sin (x 2) ^ 2 := rfl

/-- The Reissner–Nordström metric is `C^k` on `rnDomain M Q` for every smoothness order `k`. -/
theorem rn_isSmooth (M Q : ℝ) (k : WithTop ℕ∞) :
    (reissnerNordstrom M Q).IsSmooth k := by
  rw [reissnerNordstrom, DiagonalMetric.toMetricField_isSmooth]
  have h1 : ContDiffOn ℝ k (fun x : Fin 4 → ℝ => x 1) (rnDomain M Q) :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (1 : Fin 4)).contDiffOn
  have h2 : ContDiffOn ℝ k (fun x : Fin 4 → ℝ => x 2) (rnDomain M Q) :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (2 : Fin 4)).contDiffOn
  have hf : ContDiffOn ℝ k (fun x : Fin 4 → ℝ => rnF M Q (x 1)) (rnDomain M Q) := by
    unfold rnF
    exact (contDiffOn_const.sub (contDiffOn_const.div h1 fun _ hx => hx.1.ne')).add
      (contDiffOn_const.div (h1.pow 2) fun _ hx => pow_ne_zero 2 hx.1.ne')
  intro i
  fin_cases i
  · exact hf.neg
  · exact hf.inv fun _ hx => hx.2.1
  · exact h1.pow 2
  · exact (h1.pow 2).mul ((Real.contDiff_sin.comp_contDiffOn h2).pow 2)

end DomainAndMetric

section PartialDerivHelpers

private theorem rn_partialDeriv_comp_coord {n : ℕ} {φ : ℝ → ℝ} {d : ℝ}
    {x : Fin n → ℝ} (μ ν : Fin n) (hφ : HasDerivAt φ d (x ν)) :
    partialDeriv μ (fun y : Fin n → ℝ => φ (y ν)) x = if ν = μ then d else 0 := by
  rw [partialDeriv_comp_coord μ ν hφ.differentiableAt, hφ.deriv]

private theorem hasDerivAt_rnF (M Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun u : ℝ => rnF M Q u) (2 * (M * r - Q ^ 2) / r ^ 3) r := by
  unfold rnF
  have h1 : HasDerivAt (fun u : ℝ => 2 * M / u) (-(2 * M / r ^ 2)) r := by
    simpa [div_eq_mul_inv, mul_neg] using (hasDerivAt_inv hr).const_mul (2 * M)
  have h2 : HasDerivAt (fun u : ℝ => Q ^ 2 / u ^ 2) (-(2 * Q ^ 2 / r ^ 3)) r := by
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hdiv := (hasDerivAt_const r (Q ^ 2)).fun_div hsq (pow_ne_zero 2 hr)
    convert hdiv using 1
    field_simp
    ring
  have htot := ((hasDerivAt_const r (1 : ℝ)).fun_sub h1).fun_add h2
  convert htot using 1
  field_simp
  ring

private theorem rn_partialDeriv_neg_f {M Q : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ rnDomain M Q)
    (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => -rnF M Q (y 1)) x =
      if (1 : Fin 4) = μ then -(2 * (M * x 1 - Q ^ 2) / (x 1) ^ 3) else 0 :=
  rn_partialDeriv_comp_coord μ 1 (hasDerivAt_rnF M Q hx.1.ne').fun_neg

private theorem rn_partialDeriv_inv_f {M Q : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ rnDomain M Q)
    (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => (rnF M Q (y 1))⁻¹) x =
      if (1 : Fin 4) = μ then
        -(2 * (M * x 1 - Q ^ 2) / (x 1) ^ 3) / rnF M Q (x 1) ^ 2
      else 0 :=
  rn_partialDeriv_comp_coord μ 1 ((hasDerivAt_rnF M Q hx.1.ne').inv hx.2.1)

private theorem rn_partialDeriv_r_sq (x : Fin 4 → ℝ) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => (y 1) ^ 2) x =
      if (1 : Fin 4) = μ then 2 * x 1 else 0 := by
  have h : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x 1) (x 1) := by
    simpa using hasDerivAt_pow 2 (x 1)
  exact rn_partialDeriv_comp_coord μ 1 h

private theorem rn_partialDeriv_sin_sq (x : Fin 4 → ℝ) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x =
      if (2 : Fin 4) = μ then 2 * Real.sin (x 2) * Real.cos (x 2) else 0 := by
  have h : HasDerivAt (fun u : ℝ => Real.sin u ^ 2)
      (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
    simpa [mul_assoc] using (Real.hasDerivAt_sin (x 2)).fun_pow 2
  exact rn_partialDeriv_comp_coord μ 2 h

private theorem rn_partialDeriv_r_sq_sin_sq (x : Fin 4 → ℝ) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => (y 1) ^ 2 * Real.sin (y 2) ^ 2) x =
      (if (1 : Fin 4) = μ then 2 * x 1 else 0) * Real.sin (x 2) ^ 2 +
      (x 1) ^ 2 * (if (2 : Fin 4) = μ then 2 * Real.sin (x 2) * Real.cos (x 2) else 0) := by
  have h1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (y 1) ^ 2) x :=
    ((differentiable_apply (1 : Fin 4)).pow 2).differentiableAt
  have h2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x :=
    ((Real.differentiable_sin.comp (differentiable_apply (2 : Fin 4))).pow 2).differentiableAt
  rw [partialDeriv_mul μ h1 h2, rn_partialDeriv_r_sq, rn_partialDeriv_sin_sq]

private theorem rn_partialDeriv_gamma_0_0_1 {M Q : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ rnDomain M Q) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => (M * y 1 - Q ^ 2) / ((y 1) ^ 3 * rnF M Q (y 1))) x =
      if (1 : Fin 4) = μ then
        (M * ((x 1) ^ 3 * rnF M Q (x 1)) -
          (M * x 1 - Q ^ 2) *
            (3 * (x 1) ^ 2 * rnF M Q (x 1) +
              (x 1) ^ 3 * (2 * (M * x 1 - Q ^ 2) / (x 1) ^ 3))) /
          ((x 1) ^ 3 * rnF M Q (x 1)) ^ 2
      else 0 := by
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : rnF M Q (x 1) ≠ 0 := hx.2.1
  have hdenom_ne : (x 1) ^ 3 * rnF M Q (x 1) ≠ 0 := mul_ne_zero (pow_ne_zero 3 hr) hf
  have hnum : HasDerivAt (fun u : ℝ => M * u - Q ^ 2) M (x 1) := by
    have h := ((hasDerivAt_id' (x 1)).const_mul M).fun_sub (hasDerivAt_const (x 1) (Q ^ 2))
    simpa using h
  have hcube : HasDerivAt (fun u : ℝ => u ^ 3) (3 * (x 1) ^ 2) (x 1) := by
    simpa using hasDerivAt_pow 3 (x 1)
  have hden : HasDerivAt (fun u : ℝ => u ^ 3 * rnF M Q u)
      (3 * (x 1) ^ 2 * rnF M Q (x 1) +
        (x 1) ^ 3 * (2 * (M * x 1 - Q ^ 2) / (x 1) ^ 3)) (x 1) :=
    hcube.fun_mul (hasDerivAt_rnF M Q hr)
  have hquot := hnum.fun_div hden hdenom_ne
  exact rn_partialDeriv_comp_coord μ 1 hquot

private theorem hasDerivAt_r_mul_rnF (M Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun u : ℝ => u * rnF M Q u) (1 - Q ^ 2 / r ^ 2) r := by
  have h := (hasDerivAt_id' r).fun_mul (hasDerivAt_rnF M Q hr)
  convert h using 1
  unfold rnF
  field_simp
  ring

private theorem rn_partialDeriv_gamma_1_2_2 {M Q : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ rnDomain M Q) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => -(y 1 * rnF M Q (y 1))) x =
      if (1 : Fin 4) = μ then -(1 - Q ^ 2 / (x 1) ^ 2) else 0 :=
  rn_partialDeriv_comp_coord μ 1 (hasDerivAt_r_mul_rnF M Q hx.1.ne').fun_neg

private theorem rn_partialDeriv_gamma_1_3_3 {M Q : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ rnDomain M Q) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => -(y 1 * rnF M Q (y 1) * Real.sin (y 2) ^ 2)) x =
      (if (1 : Fin 4) = μ then -(1 - Q ^ 2 / (x 1) ^ 2) else 0) * Real.sin (x 2) ^ 2 +
      -(x 1 * rnF M Q (x 1)) *
        (if (2 : Fin 4) = μ then 2 * Real.sin (x 2) * Real.cos (x 2) else 0) := by
  have h1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => -(y 1 * rnF M Q (y 1))) x := by
    change DifferentiableAt ℝ ((fun u : ℝ => -(u * rnF M Q u)) ∘ fun y : Fin 4 → ℝ => y 1) x
    exact (hasDerivAt_r_mul_rnF M Q hx.1.ne').fun_neg.differentiableAt.comp x
      (differentiableAt_apply 1 x)
  have h2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x :=
    ((Real.differentiable_sin.comp (differentiable_apply (2 : Fin 4))).pow 2).differentiableAt
  have hfun : (fun y : Fin 4 → ℝ => -(y 1 * rnF M Q (y 1) * Real.sin (y 2) ^ 2)) =
      (fun y : Fin 4 → ℝ => -(y 1 * rnF M Q (y 1)) * Real.sin (y 2) ^ 2) := by
    ext y; ring
  rw [hfun, partialDeriv_mul μ h1 h2, rn_partialDeriv_gamma_1_2_2 hx, rn_partialDeriv_sin_sq]

private theorem rn_partialDeriv_gamma_2_3_3 (x : Fin 4 → ℝ) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => -(Real.sin (y 2) * Real.cos (y 2))) x =
      if (2 : Fin 4) = μ then Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2 else 0 := by
  have h : HasDerivAt (fun u : ℝ => -(Real.sin u * Real.cos u))
      (Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2) (x 2) := by
    have hsc := (Real.hasDerivAt_sin (x 2)).fun_mul (Real.hasDerivAt_cos (x 2))
    convert hsc.fun_neg using 1
    ring
  exact rn_partialDeriv_comp_coord μ 2 h

private theorem rn_partialDeriv_inv_r {M Q : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ rnDomain M Q) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => (y 1)⁻¹) x =
      if (1 : Fin 4) = μ then -((x 1) ^ 2)⁻¹ else 0 :=
  rn_partialDeriv_comp_coord μ 1 (hasDerivAt_inv hx.1.ne')

private theorem rn_partialDeriv_cot_theta {M Q : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ rnDomain M Q) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => Real.cos (y 2) / Real.sin (y 2)) x =
      if (2 : Fin 4) = μ then -(1 / Real.sin (x 2) ^ 2) else 0 := by
  have h : HasDerivAt (fun u : ℝ => Real.cos u / Real.sin u)
      (-(1 / Real.sin (x 2) ^ 2)) (x 2) := by
    have hq := (Real.hasDerivAt_cos (x 2)).fun_div (Real.hasDerivAt_sin (x 2)) hx.2.2
    convert hq using 1
    have hsc : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 2)
    have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
    field_simp
    nlinarith
  exact rn_partialDeriv_comp_coord μ 2 h

end PartialDerivHelpers

section ChristoffelSymbols

variable {M Q : ℝ} {x : Fin 4 → ℝ}

/-- Nonzero Christoffel symbol `Γ^0_{01} = (M r - Q²) / (r³ f)`. -/
theorem rn_christoffel_0_0_1 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).christoffel 0 0 1 x =
      (M * x 1 - Q ^ 2) / ((x 1) ^ 3 * rnF M Q (x 1)) := by
  rw [reissnerNordstrom, (rnDiag M Q).christoffel_diag_first_eq hx (by decide),
      rnDiag_diag_0_eq, rn_partialDeriv_neg_f hx 1]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : rnF M Q (x 1) ≠ 0 := hx.2.1
  simp only [↓reduceIte]
  field_simp

/-- Nonzero Christoffel symbol `Γ^0_{10} = (M r - Q²) / (r³ f)`. -/
theorem rn_christoffel_0_1_0 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).christoffel 0 1 0 x =
      (M * x 1 - Q ^ 2) / ((x 1) ^ 3 * rnF M Q (x 1)) := by
  rw [(reissnerNordstrom M Q).christoffel_symm hx 0 1 0]
  exact rn_christoffel_0_0_1 hx

/-- Nonzero Christoffel symbol `Γ^1_{00} = (M r - Q²) f / r³`. -/
theorem rn_christoffel_1_0_0 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).christoffel 1 0 0 x =
      (M * x 1 - Q ^ 2) * rnF M Q (x 1) / (x 1) ^ 3 := by
  rw [reissnerNordstrom, (rnDiag M Q).christoffel_diag_lower_eq hx (by decide),
      rnDiag_diag_1, rnDiag_diag_0_eq, inv_inv, rn_partialDeriv_neg_f hx 1]
  have hr : x 1 ≠ 0 := hx.1.ne'
  simp only [↓reduceIte]
  field_simp

/-- Nonzero Christoffel symbol `Γ^1_{11} = -(M r - Q²) / (r³ f)`. -/
theorem rn_christoffel_1_1_1 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).christoffel 1 1 1 x =
      -(M * x 1 - Q ^ 2) / ((x 1) ^ 3 * rnF M Q (x 1)) := by
  rw [reissnerNordstrom, (rnDiag M Q).christoffel_diag_eq hx 1,
      rnDiag_diag_1_eq, inv_inv, rn_partialDeriv_inv_f hx 1]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : rnF M Q (x 1) ≠ 0 := hx.2.1
  simp only [↓reduceIte]
  field_simp

/-- Nonzero Christoffel symbol `Γ^1_{22} = -r f`. -/
theorem rn_christoffel_1_2_2 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).christoffel 1 2 2 x = -(x 1 * rnF M Q (x 1)) := by
  rw [reissnerNordstrom, (rnDiag M Q).christoffel_diag_lower_eq hx (by decide),
      rnDiag_diag_1, rnDiag_diag_2_eq, inv_inv, rn_partialDeriv_r_sq x 1]
  simp only [↓reduceIte]
  ring

/-- Nonzero Christoffel symbol `Γ^1_{33} = -r f sin² θ`. -/
theorem rn_christoffel_1_3_3 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).christoffel 1 3 3 x =
      -(x 1 * rnF M Q (x 1) * Real.sin (x 2) ^ 2) := by
  rw [reissnerNordstrom, (rnDiag M Q).christoffel_diag_lower_eq hx (by decide),
      rnDiag_diag_1, rnDiag_diag_3_eq, inv_inv, rn_partialDeriv_r_sq_sin_sq x 1]
  simp only [↓reduceIte, show ((2 : Fin 4) = 1) = False by decide, mul_zero, add_zero]
  ring

/-- Nonzero Christoffel symbol `Γ^2_{12} = 1 / r`. -/
theorem rn_christoffel_2_1_2 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).christoffel 2 1 2 x = (x 1)⁻¹ := by
  rw [reissnerNordstrom, (rnDiag M Q).christoffel_diag_second_eq hx (by decide),
      rnDiag_diag_2_eq, rn_partialDeriv_r_sq x 1]
  have hr : x 1 ≠ 0 := hx.1.ne'
  simp only [↓reduceIte]
  field_simp

/-- Nonzero Christoffel symbol `Γ^2_{21} = 1 / r`. -/
theorem rn_christoffel_2_2_1 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).christoffel 2 2 1 x = (x 1)⁻¹ := by
  rw [(reissnerNordstrom M Q).christoffel_symm hx 2 2 1]
  exact rn_christoffel_2_1_2 hx

/-- Nonzero Christoffel symbol `Γ^2_{33} = -sin θ cos θ`. -/
theorem rn_christoffel_2_3_3 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).christoffel 2 3 3 x = -(Real.sin (x 2) * Real.cos (x 2)) := by
  rw [reissnerNordstrom, (rnDiag M Q).christoffel_diag_lower_eq hx (by decide),
      rnDiag_diag_2, rnDiag_diag_3_eq, rn_partialDeriv_r_sq_sin_sq x 2]
  have hr : x 1 ≠ 0 := hx.1.ne'
  simp only [show ((1 : Fin 4) = 2) = False by decide, ↓reduceIte, zero_mul, zero_add]
  field_simp

/-- Nonzero Christoffel symbol `Γ^3_{13} = 1 / r`. -/
theorem rn_christoffel_3_1_3 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).christoffel 3 1 3 x = (x 1)⁻¹ := by
  rw [reissnerNordstrom, (rnDiag M Q).christoffel_diag_second_eq hx (by decide),
      rnDiag_diag_3_eq, rn_partialDeriv_r_sq_sin_sq x 1]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  simp only [↓reduceIte, show ((2 : Fin 4) = 1) = False by decide, mul_zero, add_zero]
  field_simp

/-- Nonzero Christoffel symbol `Γ^3_{31} = 1 / r`. -/
theorem rn_christoffel_3_3_1 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).christoffel 3 3 1 x = (x 1)⁻¹ := by
  rw [(reissnerNordstrom M Q).christoffel_symm hx 3 3 1]
  exact rn_christoffel_3_1_3 hx

/-- Nonzero Christoffel symbol `Γ^3_{23} = cos θ / sin θ`. -/
theorem rn_christoffel_3_2_3 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).christoffel 3 2 3 x = Real.cos (x 2) / Real.sin (x 2) := by
  rw [reissnerNordstrom, (rnDiag M Q).christoffel_diag_second_eq hx (by decide),
      rnDiag_diag_3_eq, rn_partialDeriv_r_sq_sin_sq x 2]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  simp only [show ((1 : Fin 4) = 2) = False by decide, ↓reduceIte, zero_mul, zero_add]
  field_simp

/-- Nonzero Christoffel symbol `Γ^3_{32} = cos θ / sin θ`. -/
theorem rn_christoffel_3_3_2 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).christoffel 3 3 2 x = Real.cos (x 2) / Real.sin (x 2) := by
  rw [(reissnerNordstrom M Q).christoffel_symm hx 3 3 2]
  exact rn_christoffel_3_2_3 hx

private theorem rn_partialDeriv_diag_0 (hx : x ∈ rnDomain M Q)
    {μ : Fin 4} (hμ : μ ≠ 1) :
    partialDeriv μ ((rnDiag M Q).diag 0) x = 0 := by
  rw [rnDiag_diag_0_eq, rn_partialDeriv_neg_f hx μ]
  simp [hμ.symm]

private theorem rn_partialDeriv_diag_1 (hx : x ∈ rnDomain M Q)
    {μ : Fin 4} (hμ : μ ≠ 1) :
    partialDeriv μ ((rnDiag M Q).diag 1) x = 0 := by
  rw [rnDiag_diag_1_eq, rn_partialDeriv_inv_f hx μ]
  simp [hμ.symm]

private theorem rn_partialDeriv_diag_2 {μ : Fin 4} (hμ : μ ≠ 1) :
    partialDeriv μ ((rnDiag M Q).diag 2) x = 0 := by
  rw [rnDiag_diag_2_eq, rn_partialDeriv_r_sq x μ]
  simp [hμ.symm]

private theorem rn_partialDeriv_diag_3 {μ : Fin 4} (h1 : μ ≠ 1) (h2 : μ ≠ 2) :
    partialDeriv μ ((rnDiag M Q).diag 3) x = 0 := by
  rw [rnDiag_diag_3_eq, rn_partialDeriv_r_sq_sin_sq x μ]
  simp [h1.symm, h2.symm]

/-- Predicate identifying the 13 index triples `(i, j, k)` where the Reissner–Nordström Christoffel
symbol `Γ^i_{jk}` is generically nonzero. -/
def rnChristoffelSupport (i j k : Fin 4) : Prop :=
  (i = 0 ∧ ((j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0))) ∨
  (i = 1 ∧ ((j = 0 ∧ k = 0) ∨ (j = 1 ∧ k = 1) ∨ (j = 2 ∧ k = 2) ∨ (j = 3 ∧ k = 3))) ∨
  (i = 2 ∧ ((j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1) ∨ (j = 3 ∧ k = 3))) ∨
  (i = 3 ∧ ((j = 1 ∧ k = 3) ∨ (j = 3 ∧ k = 1) ∨ (j = 2 ∧ k = 3) ∨ (j = 3 ∧ k = 2)))

/-- All Reissner–Nordström Christoffel symbols outside `rnChristoffelSupport` vanish on
`rnDomain M Q`. -/
theorem rn_christoffel_eq_zero (hx : x ∈ rnDomain M Q)
    {i j k : Fin 4} (h : ¬rnChristoffelSupport i j k) :
    (reissnerNordstrom M Q).christoffel i j k x = 0 := by
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik
      rw [reissnerNordstrom, (rnDiag M Q).christoffel_diag_eq hx i]
      match i with
      | 0 => rw [rn_partialDeriv_diag_0 hx (by decide)]; ring
      | 1 => exact absurd (by simp [rnChristoffelSupport]) h
      | 2 => rw [rn_partialDeriv_diag_2 (by decide)]; ring
      | 3 => rw [rn_partialDeriv_diag_3 (by decide) (by decide)]; ring
    · rw [reissnerNordstrom, (rnDiag M Q).christoffel_diag_first_eq hx hik]
      fin_cases i <;> fin_cases k <;>
        simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at h hik ⊢ <;>
        first
        | exact absurd trivial hik
        | (exfalso; simp [rnChristoffelSupport] at h; done)
        | (rw [rn_partialDeriv_diag_0 hx (by decide)]; ring)
        | (rw [rn_partialDeriv_diag_1 hx (by decide)]; ring)
        | (rw [rn_partialDeriv_diag_2 (by decide)]; ring)
        | (rw [rn_partialDeriv_diag_3 (by decide) (by decide)]; ring)
  · by_cases hik : i = k
    · subst hik
      rw [reissnerNordstrom, (rnDiag M Q).christoffel_diag_second_eq hx hij]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at h hij ⊢ <;>
        first
        | exact absurd trivial hij
        | (exfalso; simp [rnChristoffelSupport] at h; done)
        | (rw [rn_partialDeriv_diag_0 hx (by decide)]; ring)
        | (rw [rn_partialDeriv_diag_1 hx (by decide)]; ring)
        | (rw [rn_partialDeriv_diag_2 (by decide)]; ring)
        | (rw [rn_partialDeriv_diag_3 (by decide) (by decide)]; ring)
    · by_cases hjk : j = k
      · subst hjk
        rw [reissnerNordstrom, (rnDiag M Q).christoffel_diag_lower_eq hx hij]
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at h hij ⊢ <;>
          first
          | exact absurd trivial hij
          | (exfalso; simp [rnChristoffelSupport] at h; done)
          | (rw [rn_partialDeriv_diag_0 hx (by decide)]; ring)
          | (rw [rn_partialDeriv_diag_1 hx (by decide)]; ring)
          | (rw [rn_partialDeriv_diag_2 (by decide)]; ring)
          | (rw [rn_partialDeriv_diag_3 (by decide) (by decide)]; ring)
      · exact (rnDiag M Q).christoffel_diag_all_ne hx hij hik hjk

end ChristoffelSymbols

section RiemannTensor

variable {M Q : ℝ} {x : Fin 4 → ℝ}

private theorem rn_poly_ne_zero (hx : x ∈ rnDomain M Q) :
    (x 1) ^ 2 - 2 * M * x 1 + Q ^ 2 ≠ 0 := by
  intro h
  apply hx.2.1
  unfold rnF
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp
  linarith

private theorem rn_f_eq_div (hx : x ∈ rnDomain M Q) :
    rnF M Q (x 1) = ((x 1) ^ 2 - 2 * M * x 1 + Q ^ 2) / (x 1) ^ 2 := by
  unfold rnF
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp

private theorem rn_partialDeriv_christoffel_zero (hx : x ∈ rnDomain M Q)
    (μ : Fin 4) {i j k : Fin 4} (h : ¬rnChristoffelSupport i j k) :
    partialDeriv μ ((reissnerNordstrom M Q).christoffel i j k) x = 0 := by
  rw [partialDeriv_congr_on μ (isOpen_rnDomain M Q) hx
    (fun _ hy => rn_christoffel_eq_zero hy h)]
  exact partialDeriv_const μ 0 x

private theorem rn_riemann_pair (hx : x ∈ rnDomain M Q)
    {i j : Fin 4} (hij : i ≠ j) :
    (reissnerNordstrom M Q).riemann i j i j x =
      partialDeriv i ((reissnerNordstrom M Q).christoffel i j j) x -
      partialDeriv j ((reissnerNordstrom M Q).christoffel i i j) x +
      (∑ lam : Fin 4,
        (reissnerNordstrom M Q).christoffel i i lam x *
          (reissnerNordstrom M Q).christoffel lam j j x) -
      ((reissnerNordstrom M Q).christoffel i i j x ^ 2 +
       (reissnerNordstrom M Q).christoffel i j j x *
         (reissnerNordstrom M Q).christoffel j i j x) :=
  (rnDiag M Q).riemann_diag_pair hx hij

/-- Nonzero Riemann component `R^0_{101} = (2 M r - 3 Q²) / (r⁴ f)`. -/
theorem rn_riemann_0_1_0_1 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).riemann 0 1 0 1 x =
      (2 * M * x 1 - 3 * Q ^ 2) / ((x 1) ^ 4 * rnF M Q (x 1)) := by
  rw [rn_riemann_pair hx (by decide), Fin.sum_univ_four]
  rw [rn_partialDeriv_christoffel_zero hx 0 (by simp [rnChristoffelSupport])]
  rw [partialDeriv_congr_on 1 (isOpen_rnDomain M Q) hx
    (fun _ hy => rn_christoffel_0_0_1 hy)]
  rw [rn_partialDeriv_gamma_0_0_1 hx 1]
  rw [rn_christoffel_eq_zero hx (i := 0) (j := 0) (k := 0) (by simp [rnChristoffelSupport]),
      rn_christoffel_0_0_1 hx,
      rn_christoffel_1_1_1 hx,
      rn_christoffel_eq_zero hx (i := 0) (j := 0) (k := 2) (by simp [rnChristoffelSupport]),
      rn_christoffel_eq_zero hx (i := 0) (j := 0) (k := 3) (by simp [rnChristoffelSupport]),
      rn_christoffel_eq_zero hx (i := 0) (j := 1) (k := 1) (by simp [rnChristoffelSupport])]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hp : (x 1) ^ 2 - 2 * M * x 1 + Q ^ 2 ≠ 0 := rn_poly_ne_zero hx
  rw [rn_f_eq_div hx]
  set p := (x 1) ^ 2 - 2 * M * x 1 + Q ^ 2 with hp_def
  simp only [↓reduceIte, zero_mul, add_zero, zero_add]
  field_simp
  rw [hp_def]
  ring

/-- Nonzero Riemann component `R^0_{202} = -(M r - Q²) / r²`. -/
theorem rn_riemann_0_2_0_2 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).riemann 0 2 0 2 x = -(M * x 1 - Q ^ 2) / (x 1) ^ 2 := by
  rw [rn_riemann_pair hx (by decide), Fin.sum_univ_four]
  rw [rn_partialDeriv_christoffel_zero hx 0 (by simp [rnChristoffelSupport]),
      rn_partialDeriv_christoffel_zero hx 2 (by simp [rnChristoffelSupport])]
  rw [rn_christoffel_eq_zero hx (i := 0) (j := 0) (k := 0) (by simp [rnChristoffelSupport]),
      rn_christoffel_0_0_1 hx,
      rn_christoffel_1_2_2 hx,
      rn_christoffel_eq_zero hx (i := 0) (j := 0) (k := 2) (by simp [rnChristoffelSupport]),
      rn_christoffel_eq_zero hx (i := 0) (j := 0) (k := 3) (by simp [rnChristoffelSupport]),
      rn_christoffel_eq_zero hx (i := 0) (j := 2) (k := 2) (by simp [rnChristoffelSupport])]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : rnF M Q (x 1) ≠ 0 := hx.2.1
  simp only [zero_mul, add_zero, zero_add, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  field_simp

/-- Nonzero Riemann component `R^0_{303} = -((M r - Q²) / r²) sin² θ`. -/
theorem rn_riemann_0_3_0_3 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).riemann 0 3 0 3 x =
      -((M * x 1 - Q ^ 2) / (x 1) ^ 2 * Real.sin (x 2) ^ 2) := by
  rw [rn_riemann_pair hx (by decide), Fin.sum_univ_four]
  rw [rn_partialDeriv_christoffel_zero hx 0 (by simp [rnChristoffelSupport]),
      rn_partialDeriv_christoffel_zero hx 3 (by simp [rnChristoffelSupport])]
  rw [rn_christoffel_eq_zero hx (i := 0) (j := 0) (k := 0) (by simp [rnChristoffelSupport]),
      rn_christoffel_0_0_1 hx,
      rn_christoffel_1_3_3 hx,
      rn_christoffel_eq_zero hx (i := 0) (j := 0) (k := 2) (by simp [rnChristoffelSupport]),
      rn_christoffel_eq_zero hx (i := 0) (j := 0) (k := 3) (by simp [rnChristoffelSupport]),
      rn_christoffel_eq_zero hx (i := 0) (j := 3) (k := 3) (by simp [rnChristoffelSupport])]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : rnF M Q (x 1) ≠ 0 := hx.2.1
  simp only [zero_mul, add_zero, zero_add, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  field_simp

/-- Nonzero Riemann component `R^1_{212} = -(M r - Q²) / r²`. -/
theorem rn_riemann_1_2_1_2 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).riemann 1 2 1 2 x = -(M * x 1 - Q ^ 2) / (x 1) ^ 2 := by
  rw [rn_riemann_pair hx (by decide), Fin.sum_univ_four]
  rw [partialDeriv_congr_on 1 (isOpen_rnDomain M Q) hx
    (fun _ hy => rn_christoffel_1_2_2 hy)]
  rw [rn_partialDeriv_gamma_1_2_2 hx 1]
  rw [rn_partialDeriv_christoffel_zero hx 2 (by simp [rnChristoffelSupport])]
  rw [rn_christoffel_eq_zero hx (i := 1) (j := 1) (k := 0) (by simp [rnChristoffelSupport]),
      rn_christoffel_1_1_1 hx,
      rn_christoffel_1_2_2 hx,
      rn_christoffel_eq_zero hx (i := 1) (j := 1) (k := 2) (by simp [rnChristoffelSupport]),
      rn_christoffel_eq_zero hx (i := 1) (j := 1) (k := 3) (by simp [rnChristoffelSupport]),
      rn_christoffel_2_1_2 hx]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hp : (x 1) ^ 2 - 2 * M * x 1 + Q ^ 2 ≠ 0 := rn_poly_ne_zero hx
  rw [rn_f_eq_div hx]
  set p := (x 1) ^ 2 - 2 * M * x 1 + Q ^ 2 with hp_def
  simp only [↓reduceIte, zero_mul, add_zero, zero_add]
  field_simp
  rw [hp_def]
  ring

/-- Nonzero Riemann component `R^1_{313} = -((M r - Q²) / r²) sin² θ`. -/
theorem rn_riemann_1_3_1_3 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).riemann 1 3 1 3 x =
      -((M * x 1 - Q ^ 2) / (x 1) ^ 2 * Real.sin (x 2) ^ 2) := by
  rw [rn_riemann_pair hx (by decide), Fin.sum_univ_four]
  rw [partialDeriv_congr_on 1 (isOpen_rnDomain M Q) hx
    (fun _ hy => rn_christoffel_1_3_3 hy)]
  rw [rn_partialDeriv_gamma_1_3_3 hx 1]
  rw [rn_partialDeriv_christoffel_zero hx 3 (by simp [rnChristoffelSupport])]
  rw [rn_christoffel_eq_zero hx (i := 1) (j := 1) (k := 0) (by simp [rnChristoffelSupport]),
      rn_christoffel_1_1_1 hx,
      rn_christoffel_1_3_3 hx,
      rn_christoffel_eq_zero hx (i := 1) (j := 1) (k := 2) (by simp [rnChristoffelSupport]),
      rn_christoffel_eq_zero hx (i := 1) (j := 1) (k := 3) (by simp [rnChristoffelSupport]),
      rn_christoffel_3_1_3 hx]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hp : (x 1) ^ 2 - 2 * M * x 1 + Q ^ 2 ≠ 0 := rn_poly_ne_zero hx
  rw [rn_f_eq_div hx]
  set p := (x 1) ^ 2 - 2 * M * x 1 + Q ^ 2 with hp_def
  simp only [↓reduceIte, show ((2 : Fin 4) = 1) = False by decide, mul_zero, zero_mul, add_zero,
    zero_add]
  field_simp
  rw [hp_def]
  ring

/-- Nonzero Riemann component `R^2_{323} = ((2 M r - Q²) / r²) sin² θ`. -/
theorem rn_riemann_2_3_2_3 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).riemann 2 3 2 3 x =
      (2 * M * x 1 - Q ^ 2) / (x 1) ^ 2 * Real.sin (x 2) ^ 2 := by
  rw [rn_riemann_pair hx (by decide), Fin.sum_univ_four]
  rw [partialDeriv_congr_on 2 (isOpen_rnDomain M Q) hx
    (fun _ hy => rn_christoffel_2_3_3 hy)]
  rw [rn_partialDeriv_gamma_2_3_3 x 2]
  rw [rn_partialDeriv_christoffel_zero hx 3 (by simp [rnChristoffelSupport])]
  rw [rn_christoffel_eq_zero hx (i := 2) (j := 2) (k := 0) (by simp [rnChristoffelSupport]),
      rn_christoffel_2_2_1 hx,
      rn_christoffel_1_3_3 hx,
      rn_christoffel_eq_zero hx (i := 2) (j := 2) (k := 2) (by simp [rnChristoffelSupport]),
      rn_christoffel_eq_zero hx (i := 2) (j := 2) (k := 3) (by simp [rnChristoffelSupport]),
      rn_christoffel_2_3_3 hx,
      rn_christoffel_3_2_3 hx]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  rw [rn_f_eq_div hx]
  simp only [↓reduceIte, zero_mul, add_zero, zero_add]
  field_simp
  ring

private theorem rn_riemann_swap_first (hx : x ∈ rnDomain M Q)
    (α σ μ ν : Fin 4) :
    (reissnerNordstrom M Q).riemann σ α μ ν x =
      -((rnDiag M Q).diag α x * ((rnDiag M Q).diag σ x)⁻¹) *
        (reissnerNordstrom M Q).riemann α σ μ ν x :=
  (rnDiag M Q).riemann_diag_swap_first hx (rn_isSmooth M Q 2) α σ μ ν

private theorem rn_riemann_swap_pair (hx : x ∈ rnDomain M Q) (i j : Fin 4) :
    (reissnerNordstrom M Q).riemann j i j i x =
      (rnDiag M Q).diag i x * ((rnDiag M Q).diag j x)⁻¹ *
        (reissnerNordstrom M Q).riemann i j i j x := by
  rw [(reissnerNordstrom M Q).riemann_antisymm_last j i j i x,
      rn_riemann_swap_first hx i j i j]
  ring

/-- Nonzero Riemann component `R^1_{010} = -(2 M r - 3 Q²) f / r⁴`. -/
theorem rn_riemann_1_0_1_0 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).riemann 1 0 1 0 x =
      -(2 * M * x 1 - 3 * Q ^ 2) * rnF M Q (x 1) / (x 1) ^ 4 := by
  rw [rn_riemann_swap_pair hx 0 1, rn_riemann_0_1_0_1 hx]
  simp only [rnDiag_diag_0, rnDiag_diag_1, inv_inv]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : rnF M Q (x 1) ≠ 0 := hx.2.1
  field_simp

/-- Nonzero Riemann component `R^2_{020} = (M r - Q²) f / r⁴`. -/
theorem rn_riemann_2_0_2_0 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).riemann 2 0 2 0 x =
      (M * x 1 - Q ^ 2) * rnF M Q (x 1) / (x 1) ^ 4 := by
  rw [rn_riemann_swap_pair hx 0 2, rn_riemann_0_2_0_2 hx]
  simp only [rnDiag_diag_0, rnDiag_diag_2]
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp

/-- Nonzero Riemann component `R^3_{030} = (M r - Q²) f / r⁴`. -/
theorem rn_riemann_3_0_3_0 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).riemann 3 0 3 0 x =
      (M * x 1 - Q ^ 2) * rnF M Q (x 1) / (x 1) ^ 4 := by
  rw [rn_riemann_swap_pair hx 0 3, rn_riemann_0_3_0_3 hx]
  simp only [rnDiag_diag_0, rnDiag_diag_3]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  field_simp

/-- Nonzero Riemann component `R^2_{121} = -(M r - Q²) / (r⁴ f)`. -/
theorem rn_riemann_2_1_2_1 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).riemann 2 1 2 1 x =
      -(M * x 1 - Q ^ 2) / ((x 1) ^ 4 * rnF M Q (x 1)) := by
  rw [rn_riemann_swap_pair hx 1 2, rn_riemann_1_2_1_2 hx]
  simp only [rnDiag_diag_1, rnDiag_diag_2]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : rnF M Q (x 1) ≠ 0 := hx.2.1
  field_simp

/-- Nonzero Riemann component `R^3_{131} = -(M r - Q²) / (r⁴ f)`. -/
theorem rn_riemann_3_1_3_1 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).riemann 3 1 3 1 x =
      -(M * x 1 - Q ^ 2) / ((x 1) ^ 4 * rnF M Q (x 1)) := by
  rw [rn_riemann_swap_pair hx 1 3, rn_riemann_1_3_1_3 hx]
  simp only [rnDiag_diag_1, rnDiag_diag_3]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : rnF M Q (x 1) ≠ 0 := hx.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  field_simp

/-- Nonzero Riemann component `R^3_{232} = (2 M r - Q²) / r²`. -/
theorem rn_riemann_3_2_3_2 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).riemann 3 2 3 2 x =
      (2 * M * x 1 - Q ^ 2) / (x 1) ^ 2 := by
  rw [rn_riemann_swap_pair hx 2 3, rn_riemann_2_3_2_3 hx]
  simp only [rnDiag_diag_2, rnDiag_diag_3]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  field_simp

private theorem rn_riemann_triple_zero (hx : x ∈ rnDomain M Q)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (reissnerNordstrom M Q).riemann i j i k x = 0 := by
  unfold MetricField.riemann
  have h1 : partialDeriv i ((reissnerNordstrom M Q).christoffel i k j) x = 0 := by
    have hall : ∀ y ∈ rnDomain M Q, (reissnerNordstrom M Q).christoffel i k j y = 0 :=
      fun _ hy => (rnDiag M Q).christoffel_diag_all_ne hy hik hij hjk.symm
    rw [partialDeriv_congr_on i (isOpen_rnDomain M Q) hx hall]
    exact partialDeriv_const i 0 x
  have h2 : partialDeriv k ((reissnerNordstrom M Q).christoffel i i j) x = 0 := by
    by_cases hsup : rnChristoffelSupport i i j
    · rcases hsup with ⟨rfl, ⟨_, rfl⟩ | ⟨h01, _⟩⟩ | ⟨rfl, ⟨h10, _⟩ | ⟨_, rfl⟩ | ⟨h12, _⟩ | ⟨h13, _⟩⟩ |
        ⟨rfl, ⟨h21, _⟩ | ⟨_, rfl⟩ | ⟨h23, _⟩⟩ | ⟨rfl, ⟨h31, _⟩ | ⟨_, rfl⟩ | ⟨h32, _⟩ | ⟨_, rfl⟩⟩
      · rw [partialDeriv_congr_on k (isOpen_rnDomain M Q) hx
          (fun _ hy => rn_christoffel_0_0_1 hy), rn_partialDeriv_gamma_0_0_1 hx k]
        exact ite_eq_right_iff.mpr fun h => absurd h hjk
      · exact absurd h01 (by decide)
      · exact absurd h10 (by decide)
      · exact absurd rfl hij
      · exact absurd h12 (by decide)
      · exact absurd h13 (by decide)
      · exact absurd h21 (by decide)
      · rw [partialDeriv_congr_on k (isOpen_rnDomain M Q) hx
          (fun _ hy => rn_christoffel_2_2_1 hy), rn_partialDeriv_inv_r hx k]
        exact ite_eq_right_iff.mpr fun h => absurd h hjk
      · exact absurd h23 (by decide)
      · exact absurd h31 (by decide)
      · rw [partialDeriv_congr_on k (isOpen_rnDomain M Q) hx
          (fun _ hy => rn_christoffel_3_3_1 hy), rn_partialDeriv_inv_r hx k]
        exact ite_eq_right_iff.mpr fun h => absurd h hjk
      · exact absurd h32 (by decide)
      · rw [partialDeriv_congr_on k (isOpen_rnDomain M Q) hx
          (fun _ hy => rn_christoffel_3_3_2 hy), rn_partialDeriv_cot_theta hx k]
        exact ite_eq_right_iff.mpr fun h => absurd h hjk
    · exact rn_partialDeriv_christoffel_zero hx k hsup
  have hsum :
      ∑ lam : Fin 4,
        (reissnerNordstrom M Q).christoffel i i lam x *
          (reissnerNordstrom M Q).christoffel lam k j x -
      ∑ lam : Fin 4,
        (reissnerNordstrom M Q).christoffel i k lam x *
          (reissnerNordstrom M Q).christoffel lam i j x = 0 := by
    have hkill : ∀ lam : Fin 4,
        (reissnerNordstrom M Q).christoffel i i lam x *
          (reissnerNordstrom M Q).christoffel lam k j x =
          if lam = j then
            (reissnerNordstrom M Q).christoffel i i j x *
              (reissnerNordstrom M Q).christoffel j k j x
          else if lam = k then
            (reissnerNordstrom M Q).christoffel i i k x *
              (reissnerNordstrom M Q).christoffel k k j x
          else 0 := by
      intro lam
      split_ifs with hlj hlk
      · rw [hlj]
      · rw [hlk]
      · have h0 : (reissnerNordstrom M Q).christoffel lam k j x = 0 :=
          (rnDiag M Q).christoffel_diag_all_ne hx hlk hlj hjk.symm
        rw [h0, mul_zero]
    have hkill2 : ∀ lam : Fin 4,
        (reissnerNordstrom M Q).christoffel i k lam x *
          (reissnerNordstrom M Q).christoffel lam i j x =
          if lam = i then
            (reissnerNordstrom M Q).christoffel i k i x *
              (reissnerNordstrom M Q).christoffel i i j x
          else 0 := by
      intro lam
      split_ifs with hli
      · rw [hli]
      · by_cases hlk : lam = k
        · rw [hlk]
          have h0 : (reissnerNordstrom M Q).christoffel k i j x = 0 :=
            (rnDiag M Q).christoffel_diag_all_ne hx hik.symm hjk.symm hij
          rw [h0, mul_zero]
        · have h0 : (reissnerNordstrom M Q).christoffel i k lam x = 0 :=
            (rnDiag M Q).christoffel_diag_all_ne hx hik (Ne.symm hli) (Ne.symm hlk)
          rw [h0, zero_mul]
    rw [Finset.sum_congr rfl (fun lam _ => hkill lam),
        Finset.sum_congr rfl (fun lam _ => hkill2 lam)]
    have hsum1 :
        ∑ lam : Fin 4,
          (if lam = j then
            (reissnerNordstrom M Q).christoffel i i j x *
              (reissnerNordstrom M Q).christoffel j k j x
           else if lam = k then
            (reissnerNordstrom M Q).christoffel i i k x *
              (reissnerNordstrom M Q).christoffel k k j x
           else 0) =
        (reissnerNordstrom M Q).christoffel i i j x *
          (reissnerNordstrom M Q).christoffel j k j x +
        (reissnerNordstrom M Q).christoffel i i k x *
          (reissnerNordstrom M Q).christoffel k k j x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      have hk_mem : k ∈ (Finset.univ : Finset (Fin 4)).erase j :=
        Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
      rw [← Finset.add_sum_erase _ _ hk_mem]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hjk.symm),
          ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      have hrest : ∑ lam ∈ ((Finset.univ : Finset (Fin 4)).erase j).erase k,
          (if lam = j then
            (reissnerNordstrom M Q).christoffel i i j x *
              (reissnerNordstrom M Q).christoffel j k j x
           else if lam = k then
            (reissnerNordstrom M Q).christoffel i i k x *
              (reissnerNordstrom M Q).christoffel k k j x
           else 0) = 0 := by
        refine Finset.sum_eq_zero fun lam hlam => ?_
        have hlk : lam ≠ k := (Finset.mem_erase.mp hlam).1
        have hlj : lam ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hlam).2).1
        rw [ite_eq_right_iff.mpr (fun h => absurd h hlj),
            ite_eq_right_iff.mpr (fun h => absurd h hlk)]
      rw [hrest, add_zero]
    have hsum2 :
        ∑ lam : Fin 4,
          (if lam = i then
            (reissnerNordstrom M Q).christoffel i k i x *
              (reissnerNordstrom M Q).christoffel i i j x
           else 0) =
        (reissnerNordstrom M Q).christoffel i k i x *
          (reissnerNordstrom M Q).christoffel i i j x := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum1, hsum2, (reissnerNordstrom M Q).christoffel_symm hx i k i,
        (reissnerNordstrom M Q).christoffel_symm hx j k j]
    clear h1 h2 hkill hkill2 hsum1 hsum2
    have h1_zero : ∀ b : Fin 4, b ≠ 1 → (reissnerNordstrom M Q).christoffel 1 1 b x = 0 := by
      intro b hb
      refine rn_christoffel_eq_zero hx ?_
      match b with
      | 0 => simp [rnChristoffelSupport]
      | 1 => exact absurd rfl hb
      | 2 => simp [rnChristoffelSupport]
      | 3 => simp [rnChristoffelSupport]
    have h0_zero : ∀ b : Fin 4, b ≠ 1 → (reissnerNordstrom M Q).christoffel 0 0 b x = 0 := by
      intro b hb
      refine rn_christoffel_eq_zero hx ?_
      match b with
      | 0 => simp [rnChristoffelSupport]
      | 1 => exact absurd rfl hb
      | 2 => simp [rnChristoffelSupport]
      | 3 => simp [rnChristoffelSupport]
    have h2_zero : ∀ b : Fin 4, b ≠ 1 → (reissnerNordstrom M Q).christoffel 2 2 b x = 0 := by
      intro b hb
      refine rn_christoffel_eq_zero hx ?_
      match b with
      | 0 => simp [rnChristoffelSupport]
      | 1 => exact absurd rfl hb
      | 2 => simp [rnChristoffelSupport]
      | 3 => simp [rnChristoffelSupport]
    have h3_zero : (reissnerNordstrom M Q).christoffel 3 3 0 x = 0 :=
      rn_christoffel_eq_zero hx (by simp [rnChristoffelSupport])
    match i with
    | 0 =>
      by_cases hj1 : j = 1
      · subst hj1
        rw [h0_zero k hjk.symm, h1_zero k hjk.symm]; ring
      · by_cases hk1 : k = 1
        · subst hk1
          rw [h0_zero j hj1, h1_zero j hj1]; ring
        · rw [h0_zero j hj1, h0_zero k hk1]; ring
    | 1 =>
      rw [h1_zero j hij.symm, h1_zero k hik.symm]; ring
    | 2 =>
      by_cases hj1 : j = 1
      · subst hj1
        rw [h2_zero k hjk.symm, h1_zero k hjk.symm]; ring
      · by_cases hk1 : k = 1
        · subst hk1
          rw [h2_zero j hj1, h1_zero j hj1]; ring
        · rw [h2_zero j hj1, h2_zero k hk1]; ring
    | 3 =>
      match j with
      | 0 =>
        match k with
        | 0 => exact absurd rfl hjk
        | 1 => rw [h3_zero, h1_zero 0 (by decide)]; ring
        | 2 => rw [h3_zero, h2_zero 0 (by decide)]; ring
        | 3 => exact absurd rfl hik
      | 1 =>
        match k with
        | 0 => rw [h3_zero, h1_zero 0 (by decide)]; ring
        | 1 => exact absurd rfl hjk
        | 2 =>
          rw [rn_christoffel_3_3_1 hx, rn_christoffel_3_3_2 hx,
              rn_christoffel_2_2_1 hx, h1_zero 2 (by decide)]
          ring
        | 3 => exact absurd rfl hik
      | 2 =>
        match k with
        | 0 => rw [h3_zero, h2_zero 0 (by decide)]; ring
        | 1 =>
          rw [rn_christoffel_3_3_1 hx, rn_christoffel_3_3_2 hx,
              rn_christoffel_2_2_1 hx, h1_zero 2 (by decide)]
          ring
        | 2 => exact absurd rfl hjk
        | 3 => exact absurd rfl hik
      | 3 => exact absurd rfl hij
  rw [h1, h2]
  linarith

/-- Every Riemann tensor component `R^ρ_{σμν}` vanishes on `rnDomain M Q` unless
`ρ ≠ σ` and `{ρ, σ} = {μ, ν}` (i.e. `(ρ = μ ∧ σ = ν) ∨ (ρ = ν ∧ σ = μ)`). -/
theorem rn_riemann_eq_zero (hx : x ∈ rnDomain M Q)
    {ρ σ μ ν : Fin 4}
    (h : ρ = σ ∨ μ = ν ∨ (¬(ρ = μ ∧ σ = ν) ∧ ¬(ρ = ν ∧ σ = μ))) :
    (reissnerNordstrom M Q).riemann ρ σ μ ν x = 0 := by
  rcases h with rfl | rfl | ⟨h1, h2⟩
  · exact (rnDiag M Q).riemann_diag_first_eq_zero hx (rn_isSmooth M Q 2) ρ μ ν
  · exact (rnDiag M Q).riemann_diag_self_zero ρ σ μ x
  · by_cases hρσ : ρ = σ
    · subst hρσ
      exact (rnDiag M Q).riemann_diag_first_eq_zero hx (rn_isSmooth M Q 2) ρ μ ν
    · by_cases hμν : μ = ν
      · subst hμν
        exact (rnDiag M Q).riemann_diag_self_zero ρ σ μ x
      · by_cases hρμ : ρ = μ
        · subst hρμ
          have hσν : σ ≠ ν := fun h' => h1 ⟨rfl, h'⟩
          exact rn_riemann_triple_zero hx hρσ hμν hσν
        · by_cases hρν : ρ = ν
          · subst hρν
            have hσμ : σ ≠ μ := fun h' => h2 ⟨rfl, h'⟩
            rw [(reissnerNordstrom M Q).riemann_antisymm_last ρ σ μ ρ x,
                rn_riemann_triple_zero hx hρσ (Ne.symm hμν) hσμ, neg_zero]
          · by_cases hσμ : σ = μ
            · subst hσμ
              rw [rn_riemann_swap_first hx σ ρ σ ν,
                  rn_riemann_triple_zero hx (Ne.symm hρσ) hμν hρν, mul_zero]
            · by_cases hσν : σ = ν
              · subst hσν
                rw [(reissnerNordstrom M Q).riemann_antisymm_last ρ σ μ σ x,
                    rn_riemann_swap_first hx σ ρ σ μ,
                    rn_riemann_triple_zero hx (Ne.symm hρσ) (Ne.symm hμν) hρμ,
                    mul_zero, neg_zero]
              · exact (rnDiag M Q).riemann_diag_all_ne hx hρσ hρμ hρν hσμ hσν hμν

end RiemannTensor

section RicciScalarEinstein

variable {M Q : ℝ} {x : Fin 4 → ℝ}

/-- Time-time Ricci component `R_{00} = f(r) Q² / r⁴`. -/
theorem rn_ricci_0_0 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).ricci 0 0 x = rnF M Q (x 1) * Q ^ 2 / (x 1) ^ 4 := by
  have h00 : (reissnerNordstrom M Q).riemann 0 0 0 0 x = 0 :=
    (rnDiag M Q).riemann_diag_self_zero 0 0 0 x
  change ∑ ρ : Fin 4, (reissnerNordstrom M Q).riemann ρ 0 ρ 0 x = _
  rw [Fin.sum_univ_four, h00,
      rn_riemann_1_0_1_0 hx, rn_riemann_2_0_2_0 hx, rn_riemann_3_0_3_0 hx]
  ring

/-- Radial Ricci component `R_{11} = -Q² / (f(r) r⁴)`. -/
theorem rn_ricci_1_1 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).ricci 1 1 x = -Q ^ 2 / (rnF M Q (x 1) * (x 1) ^ 4) := by
  have h11 : (reissnerNordstrom M Q).riemann 1 1 1 1 x = 0 :=
    (rnDiag M Q).riemann_diag_self_zero 1 1 1 x
  change ∑ ρ : Fin 4, (reissnerNordstrom M Q).riemann ρ 1 ρ 1 x = _
  rw [Fin.sum_univ_four, rn_riemann_0_1_0_1 hx, h11,
      rn_riemann_2_1_2_1 hx, rn_riemann_3_1_3_1 hx]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : rnF M Q (x 1) ≠ 0 := hx.2.1
  field_simp
  ring

/-- Polar Ricci component `R_{22} = Q² / r²`. -/
theorem rn_ricci_2_2 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).ricci 2 2 x = Q ^ 2 / (x 1) ^ 2 := by
  have h22 : (reissnerNordstrom M Q).riemann 2 2 2 2 x = 0 :=
    (rnDiag M Q).riemann_diag_self_zero 2 2 2 x
  change ∑ ρ : Fin 4, (reissnerNordstrom M Q).riemann ρ 2 ρ 2 x = _
  rw [Fin.sum_univ_four, rn_riemann_0_2_0_2 hx, rn_riemann_1_2_1_2 hx,
      h22, rn_riemann_3_2_3_2 hx]
  ring

/-- Azimuthal Ricci component `R_{33} = Q² sin² θ / r²`. -/
theorem rn_ricci_3_3 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).ricci 3 3 x = Q ^ 2 * Real.sin (x 2) ^ 2 / (x 1) ^ 2 := by
  have h33 : (reissnerNordstrom M Q).riemann 3 3 3 3 x = 0 :=
    (rnDiag M Q).riemann_diag_self_zero 3 3 3 x
  change ∑ ρ : Fin 4, (reissnerNordstrom M Q).riemann ρ 3 ρ 3 x = _
  rw [Fin.sum_univ_four, rn_riemann_0_3_0_3 hx, rn_riemann_1_3_1_3 hx,
      rn_riemann_2_3_2_3 hx, h33]
  ring

/-- Off-diagonal components of the Reissner–Nordström Ricci tensor vanish:
`R_{μν} = 0` for `μ ≠ ν`. -/
theorem rn_ricci_offDiag (hx : x ∈ rnDomain M Q) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (reissnerNordstrom M Q).ricci μ ν x = 0 := by
  change ∑ ρ : Fin 4, (reissnerNordstrom M Q).riemann ρ μ ρ ν x = 0
  refine Finset.sum_eq_zero fun ρ _ => ?_
  refine rn_riemann_eq_zero hx (Or.inr (Or.inr ⟨?_, ?_⟩))
  · intro h; exact hμν h.2
  · intro h; exact hμν (h.2.trans h.1)

/-- The Reissner–Nordström metric has vanishing Ricci scalar curvature (`R = 0`) on
`rnDomain M Q`. -/
theorem rn_scalarCurvature_zero (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).scalarCurvature x = 0 := by
  have h := (rnDiag M Q).scalarCurvature_diag hx
  change (reissnerNordstrom M Q).scalarCurvature x =
    ∑ i : Fin 4, ((rnDiag M Q).diag i x)⁻¹ * (reissnerNordstrom M Q).ricci i i x at h
  rw [h, Fin.sum_univ_four, rn_ricci_0_0 hx, rn_ricci_1_1 hx, rn_ricci_2_2 hx, rn_ricci_3_3 hx]
  simp only [rnDiag_diag_0, rnDiag_diag_1, rnDiag_diag_2, rnDiag_diag_3, inv_inv]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : rnF M Q (x 1) ≠ 0 := hx.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  field_simp
  ring

/-- Because `R = 0`, the Reissner–Nordström Einstein tensor equals the Ricci tensor:
`G_{μν} = R_{μν}` on `rnDomain M Q`. -/
theorem rn_einstein (hx : x ∈ rnDomain M Q) (μ ν : Fin 4) :
    (reissnerNordstrom M Q).einstein μ ν x = (reissnerNordstrom M Q).ricci μ ν x := by
  unfold MetricField.einstein
  rw [rn_scalarCurvature_zero hx]
  ring

/-- The radial electric field Faraday 2-form `F_{μν}` of a point charge `Q` in
Reissner–Nordström spacetime: `F_{01} = -Q / r²`, `F_{10} = Q / r²`, all other components `0`. -/
noncomputable def rnFaraday (Q : ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  if μ = 0 ∧ ν = 1 then -Q / (x 1) ^ 2
  else if μ = 1 ∧ ν = 0 then Q / (x 1) ^ 2
  else 0

/-- The electromagnetic stress-energy tensor
`T^{EM}_{μν} = (1 / (4 π)) (F_{μα} g^{αβ} F_{νβ} - (1 / 4) g_{μν} F_{αβ} F^{αβ})`
generated by the radial electric field `rnFaraday Q` on the Reissner–Nordström background. -/
noncomputable def rnEMStressEnergy (M Q : ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * (
    (∑ α : Fin 4, ∑ β : Fin 4,
      rnFaraday Q μ α x * (reissnerNordstrom M Q).inv x α β * rnFaraday Q ν β x) -
    (1 / 4 : ℝ) * (reissnerNordstrom M Q).val x μ ν *
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        rnFaraday Q α β x * (reissnerNordstrom M Q).inv x α γ *
          (reissnerNordstrom M Q).inv x β δ * rnFaraday Q γ δ x))

private theorem rn_faraday_sq (hx : x ∈ rnDomain M Q) :
    (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
      rnFaraday Q α β x * (reissnerNordstrom M Q).inv x α γ *
        (reissnerNordstrom M Q).inv x β δ * rnFaraday Q γ δ x) =
      -2 * Q ^ 2 / (x 1) ^ 4 := by
  have hinv : ∀ i j : Fin 4, (reissnerNordstrom M Q).inv x i j =
      if i = j then ((rnDiag M Q).diag i x)⁻¹ else 0 :=
    fun i j => (rnDiag M Q).toMetricField_inv_apply hx i j
  simp_rw [hinv]
  simp only [Fin.sum_univ_four, rnFaraday, rnDiag_diag_0, rnDiag_diag_1, inv_inv, ↓reduceIte,
    show ((0 : Fin 4) = 1) = False by decide, show ((1 : Fin 4) = 0) = False by decide,
    show ((2 : Fin 4) = 0) = False by decide, show ((2 : Fin 4) = 1) = False by decide,
    show ((3 : Fin 4) = 0) = False by decide, show ((3 : Fin 4) = 1) = False by decide,
    and_false, and_true, zero_mul, mul_zero, add_zero, zero_add]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : rnF M Q (x 1) ≠ 0 := hx.2.1
  field_simp
  ring

/-- The Reissner–Nordström metric satisfies the electrovacuum Einstein field equations
`G_{μν} = 8 π T^{EM}_{μν}` everywhere on `rnDomain M Q`. -/
theorem rn_electrovacuum (hx : x ∈ rnDomain M Q) (μ ν : Fin 4) :
    (reissnerNordstrom M Q).einstein μ ν x = 8 * Real.pi * rnEMStressEnergy M Q μ ν x := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : rnF M Q (x 1) ≠ 0 := hx.2.1
  have hinv : ∀ i j : Fin 4, (reissnerNordstrom M Q).inv x i j =
      if i = j then ((rnDiag M Q).diag i x)⁻¹ else 0 :=
    fun i j => (rnDiag M Q).toMetricField_inv_apply hx i j
  rw [rn_einstein hx, rnEMStressEnergy, rn_faraday_sq hx]
  simp_rw [hinv]
  by_cases hμν : μ = ν
  · subst hμν
    rw [reissnerNordstrom, DiagonalMetric.toMetricField_val_diag, ← reissnerNordstrom]
    match μ with
    | 0 =>
      rw [rn_ricci_0_0 hx]
      simp only [Fin.sum_univ_four, rnFaraday, rnDiag_diag_0, rnDiag_diag_1, inv_inv, ↓reduceIte,
        show ((0 : Fin 4) = 1) = False by decide,
        show ((2 : Fin 4) = 0) = False by decide, show ((2 : Fin 4) = 1) = False by decide,
        show ((3 : Fin 4) = 0) = False by decide, show ((3 : Fin 4) = 1) = False by decide,
        and_false, and_true, zero_mul, mul_zero, add_zero, zero_add]
      field_simp [hpi, hr, hf]
      ring
    | 1 =>
      rw [rn_ricci_1_1 hx]
      simp only [Fin.sum_univ_four, rnFaraday, rnDiag_diag_0, rnDiag_diag_1, ↓reduceIte,
        show ((0 : Fin 4) = 1) = False by decide, show ((1 : Fin 4) = 0) = False by decide,
        show ((2 : Fin 4) = 0) = False by decide, show ((2 : Fin 4) = 1) = False by decide,
        show ((3 : Fin 4) = 0) = False by decide, show ((3 : Fin 4) = 1) = False by decide,
        and_false, and_true, zero_mul, mul_zero, add_zero]
      field_simp [hpi, hr, hf]
      ring
    | 2 =>
      rw [rn_ricci_2_2 hx]
      simp only [Fin.sum_univ_four, rnFaraday, rnDiag_diag_2, ↓reduceIte,
        show ((2 : Fin 4) = 0) = False by decide, show ((2 : Fin 4) = 1) = False by decide,
        false_and, zero_mul, mul_zero, add_zero]
      field_simp [hpi, hr]
      ring
    | 3 =>
      rw [rn_ricci_3_3 hx]
      simp only [Fin.sum_univ_four, rnFaraday, rnDiag_diag_3, ↓reduceIte,
        show ((3 : Fin 4) = 0) = False by decide, show ((3 : Fin 4) = 1) = False by decide,
        false_and, zero_mul, mul_zero, add_zero]
      field_simp [hpi, hr]
      ring
  · rw [rn_ricci_offDiag hx hμν,
        reissnerNordstrom, DiagonalMetric.toMetricField_val_offDiag _ x hμν]
    have hsum0 :
        ∑ α : Fin 4, ∑ β : Fin 4,
          rnFaraday Q μ α x * (if α = β then ((rnDiag M Q).diag α x)⁻¹ else 0) *
            rnFaraday Q ν β x = 0 := by
      refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
      by_cases hαβ : α = β
      · subst hαβ
        simp only [↓reduceIte, rnFaraday]
        split_ifs <;> simp_all
      · simp [hαβ]
    rw [hsum0]
    ring

end RicciScalarEinstein

section Kretschmann

variable {M Q : ℝ} {x : Fin 4 → ℝ}

private theorem rn_kretschmann_inner_sum (hx : x ∈ rnDomain M Q) (ρ σ : Fin 4) :
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      (rnDiag M Q).diag ρ x * ((rnDiag M Q).diag σ x)⁻¹ *
        ((rnDiag M Q).diag μ x)⁻¹ * ((rnDiag M Q).diag ν x)⁻¹ *
        (reissnerNordstrom M Q).riemann ρ σ μ ν x ^ 2 =
      if ρ = σ then 0
      else 2 * ((rnDiag M Q).diag σ x)⁻¹ ^ 2 *
        (reissnerNordstrom M Q).riemann ρ σ ρ σ x ^ 2 := by
  by_cases hρσ : ρ = σ
  · subst hρσ
    simp only [↓reduceIte]
    refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
    have h0 : (reissnerNordstrom M Q).riemann ρ ρ μ ν x = 0 :=
      (rnDiag M Q).riemann_diag_first_eq_zero hx (rn_isSmooth M Q 2) ρ μ ν
    rw [h0]
    ring
  · simp only [hρσ, ↓reduceIte]
    have hρ_ne : (rnDiag M Q).diag ρ x ≠ 0 :=
      (rnDiag M Q).diag_ne_zero x hx ρ
    have hterm : ∀ μ ν : Fin 4,
        (rnDiag M Q).diag ρ x * ((rnDiag M Q).diag σ x)⁻¹ *
          ((rnDiag M Q).diag μ x)⁻¹ * ((rnDiag M Q).diag ν x)⁻¹ *
          (reissnerNordstrom M Q).riemann ρ σ μ ν x ^ 2 =
        if (μ = ρ ∧ ν = σ) ∨ (μ = σ ∧ ν = ρ) then
          ((rnDiag M Q).diag σ x)⁻¹ ^ 2 * (reissnerNordstrom M Q).riemann ρ σ ρ σ x ^ 2
        else 0 := by
      intro μ ν
      split_ifs with h
      · rcases h with ⟨hμ, hν⟩ | ⟨hμ, hν⟩
        · rw [hμ, hν]
          have hcancel : (rnDiag M Q).diag ρ x * ((rnDiag M Q).diag ρ x)⁻¹ = 1 :=
            mul_inv_cancel₀ hρ_ne
          calc
            (rnDiag M Q).diag ρ x * ((rnDiag M Q).diag σ x)⁻¹ *
                ((rnDiag M Q).diag ρ x)⁻¹ * ((rnDiag M Q).diag σ x)⁻¹ *
                (reissnerNordstrom M Q).riemann ρ σ ρ σ x ^ 2
              = ((rnDiag M Q).diag ρ x * ((rnDiag M Q).diag ρ x)⁻¹) *
                  (((rnDiag M Q).diag σ x)⁻¹ ^ 2 *
                    (reissnerNordstrom M Q).riemann ρ σ ρ σ x ^ 2) := by ring
            _ = ((rnDiag M Q).diag σ x)⁻¹ ^ 2 *
                  (reissnerNordstrom M Q).riemann ρ σ ρ σ x ^ 2 := by rw [hcancel, one_mul]
        · rw [hμ, hν, (reissnerNordstrom M Q).riemann_antisymm_last ρ σ σ ρ x, neg_sq]
          have hcancel : (rnDiag M Q).diag ρ x * ((rnDiag M Q).diag ρ x)⁻¹ = 1 :=
            mul_inv_cancel₀ hρ_ne
          calc
            (rnDiag M Q).diag ρ x * ((rnDiag M Q).diag σ x)⁻¹ *
                ((rnDiag M Q).diag σ x)⁻¹ * ((rnDiag M Q).diag ρ x)⁻¹ *
                (reissnerNordstrom M Q).riemann ρ σ ρ σ x ^ 2
              = ((rnDiag M Q).diag ρ x * ((rnDiag M Q).diag ρ x)⁻¹) *
                  (((rnDiag M Q).diag σ x)⁻¹ ^ 2 *
                    (reissnerNordstrom M Q).riemann ρ σ ρ σ x ^ 2) := by ring
            _ = ((rnDiag M Q).diag σ x)⁻¹ ^ 2 *
                  (reissnerNordstrom M Q).riemann ρ σ ρ σ x ^ 2 := by rw [hcancel, one_mul]
      · push Not at h
        have hzero : (reissnerNordstrom M Q).riemann ρ σ μ ν x = 0 := by
          refine rn_riemann_eq_zero hx (Or.inr (Or.inr ⟨?_, ?_⟩))
          · intro h'; exact h.1 h'.1.symm h'.2.symm
          · intro h'; exact h.2 h'.2.symm h'.1.symm
        rw [hzero]
        ring
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ρ)]
    have hσ_mem : σ ∈ (Finset.univ : Finset (Fin 4)).erase ρ :=
      Finset.mem_erase.mpr ⟨Ne.symm hρσ, Finset.mem_univ σ⟩
    rw [← Finset.add_sum_erase _ _ hσ_mem]
    have hrest : ∑ μ ∈ ((Finset.univ : Finset (Fin 4)).erase ρ).erase σ,
        ∑ ν : Fin 4,
          (if (μ = ρ ∧ ν = σ) ∨ (μ = σ ∧ ν = ρ) then
            ((rnDiag M Q).diag σ x)⁻¹ ^ 2 * (reissnerNordstrom M Q).riemann ρ σ ρ σ x ^ 2
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun μ hμ => Finset.sum_eq_zero fun ν _ => ?_
      have hμσ : μ ≠ σ := (Finset.mem_erase.mp hμ).1
      have hμρ : μ ≠ ρ := (Finset.mem_erase.mp (Finset.mem_erase.mp hμ).2).1
      simp [hμρ, hμσ]
    have hρ_sum : ∑ ν : Fin 4,
        (if (ρ = ρ ∧ ν = σ) ∨ (ρ = σ ∧ ν = ρ) then
          ((rnDiag M Q).diag σ x)⁻¹ ^ 2 * (reissnerNordstrom M Q).riemann ρ σ ρ σ x ^ 2
        else 0) =
        ((rnDiag M Q).diag σ x)⁻¹ ^ 2 * (reissnerNordstrom M Q).riemann ρ σ ρ σ x ^ 2 := by
      simp [hρσ]
    have hσ_sum : ∑ ν : Fin 4,
        (if (σ = ρ ∧ ν = σ) ∨ (σ = σ ∧ ν = ρ) then
          ((rnDiag M Q).diag σ x)⁻¹ ^ 2 * (reissnerNordstrom M Q).riemann ρ σ ρ σ x ^ 2
        else 0) =
        ((rnDiag M Q).diag σ x)⁻¹ ^ 2 * (reissnerNordstrom M Q).riemann ρ σ ρ σ x ^ 2 := by
      simp [Ne.symm hρσ]
    rw [hrest, hρ_sum, hσ_sum]
    ring

/-- The Kretschmann scalar curvature invariant of the 4D Reissner–Nordström metric is
`K = 48 M² / r⁶ - 96 M Q² / r⁷ + 56 Q⁴ / r⁸` everywhere on `rnDomain M Q`. -/
theorem rn_kretschmann (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).kretschmann x =
      48 * M ^ 2 / (x 1) ^ 6 - 96 * M * Q ^ 2 / (x 1) ^ 7 + 56 * Q ^ 4 / (x 1) ^ 8 := by
  have hk := (rnDiag M Q).kretschmann_diag hx
  change (reissnerNordstrom M Q).kretschmann x =
    ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      (rnDiag M Q).diag ρ x * ((rnDiag M Q).diag σ x)⁻¹ *
        ((rnDiag M Q).diag μ x)⁻¹ * ((rnDiag M Q).diag ν x)⁻¹ *
        (reissnerNordstrom M Q).riemann ρ σ μ ν x ^ 2 at hk
  rw [hk]
  simp_rw [rn_kretschmann_inner_sum hx]
  simp only [Fin.sum_univ_four]
  simp only [↓reduceIte, show ((0 : Fin 4) = 1) = False by decide,
    show ((0 : Fin 4) = 2) = False by decide, show ((0 : Fin 4) = 3) = False by decide,
    show ((1 : Fin 4) = 0) = False by decide, show ((1 : Fin 4) = 2) = False by decide,
    show ((1 : Fin 4) = 3) = False by decide, show ((2 : Fin 4) = 0) = False by decide,
    show ((2 : Fin 4) = 1) = False by decide, show ((2 : Fin 4) = 3) = False by decide,
    show ((3 : Fin 4) = 0) = False by decide, show ((3 : Fin 4) = 1) = False by decide,
    show ((3 : Fin 4) = 2) = False by decide]
  rw [rn_riemann_0_1_0_1 hx, rn_riemann_0_2_0_2 hx, rn_riemann_0_3_0_3 hx,
      rn_riemann_1_0_1_0 hx, rn_riemann_1_2_1_2 hx, rn_riemann_1_3_1_3 hx,
      rn_riemann_2_0_2_0 hx, rn_riemann_2_1_2_1 hx, rn_riemann_2_3_2_3 hx,
      rn_riemann_3_0_3_0 hx, rn_riemann_3_1_3_1 hx, rn_riemann_3_2_3_2 hx]
  simp only [rnDiag_diag_0, rnDiag_diag_1, rnDiag_diag_2, rnDiag_diag_3, inv_inv]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : rnF M Q (x 1) ≠ 0 := hx.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  field_simp [hr, hf, hsin]
  ring

end Kretschmann

end PseudoRiemannian
