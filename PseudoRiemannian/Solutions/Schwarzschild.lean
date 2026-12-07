import PseudoRiemannian.Diagonal.Curvature
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The 4D Schwarzschild Vacuum Solution

This file formalizes the 4-dimensional Schwarzschild metric in Schwarzschild coordinates
`(t, r, θ, φ) = (x 0, x 1, x 2, x 3)` with mass parameter `M : ℝ`:

`ds² = -(1 - 2M/r) dt² + (1 - 2M/r)⁻¹ dr² + r² dθ² + r² sin²(θ) dφ²`

defined on the unified open domain
`schwarzschildDomain M = {x : Fin 4 → ℝ | 0 < x 1 ∧ 1 - 2 * M / x 1 ≠ 0 ∧ Real.sin (x 2) ≠ 0}`,
which covers both the exterior region (`r > 2M`) and the black-hole interior (`0 < r < 2M`).

## Main results

* `schwarzschildDiag`, `schwarzschild`: the diagonal metric and `MetricField 4`
* `schwarzschild_isSmooth`: smoothness of all orders on `schwarzschildDomain M`
* Explicit formulas for all 9 nonzero Christoffel symbols and vanishing of the remaining components
* Explicit formulas for all 12 nonzero sectional Riemann components and vanishing of the rest
* `schwarzschild_ricci_zero`, `schwarzschild_scalarCurvature_zero`, `schwarzschild_einstein_zero`:
  the Schwarzschild metric is a vacuum solution of the Einstein field equations
* `schwarzschild_kretschmann`: `K = 48 M² / r⁶`
-/

namespace PseudoRiemannian

open scoped ContDiff

section DomainAndMetric

/-- The Schwarzschild metric lapse function `f(r) = 1 - 2 * M / r`. -/
noncomputable def schwarzschildF (M r : ℝ) : ℝ :=
  1 - 2 * M / r

/-- The unified open Schwarzschild coordinate domain in `(t, r, θ, φ)` coordinates,
covering both the exterior (`r > 2M`) and interior (`0 < r < 2M`) regions away from the
coordinate polar axis `sin θ = 0`. -/
def schwarzschildDomain (M : ℝ) : Set (Fin 4 → ℝ) :=
  {x | 0 < x 1 ∧ 1 - 2 * M / x 1 ≠ 0 ∧ Real.sin (x 2) ≠ 0}

/-- The exterior Schwarzschild region `r > 2M`, `r > 0`, `sin θ ≠ 0`. -/
def schwarzschildExterior (M : ℝ) : Set (Fin 4 → ℝ) :=
  {x | 2 * M < x 1 ∧ 0 < x 1 ∧ Real.sin (x 2) ≠ 0}

/-- The interior Schwarzschild region `0 < r < 2M`, `sin θ ≠ 0`. -/
def schwarzschildInterior (M : ℝ) : Set (Fin 4 → ℝ) :=
  {x | 0 < x 1 ∧ x 1 < 2 * M ∧ Real.sin (x 2) ≠ 0}

/-- Every point of the exterior Schwarzschild region belongs to `schwarzschildDomain M`. -/
theorem mem_schwarzschildDomain_of_exterior {M : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildExterior M) : x ∈ schwarzschildDomain M := by
  rcases hx with ⟨h2M, hr, hsin⟩
  refine ⟨hr, ?_, hsin⟩
  have hlt : 2 * M / x 1 < 1 := (div_lt_one hr).mpr h2M
  linarith

/-- The exterior Schwarzschild region is a subset of `schwarzschildDomain M`. -/
theorem schwarzschildExterior_subset_domain (M : ℝ) :
    schwarzschildExterior M ⊆ schwarzschildDomain M :=
  fun _ hx => mem_schwarzschildDomain_of_exterior hx

/-- Every point of the interior Schwarzschild region belongs to `schwarzschildDomain M`. -/
theorem mem_schwarzschildDomain_of_interior {M : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildInterior M) : x ∈ schwarzschildDomain M := by
  rcases hx with ⟨hr, h2M, hsin⟩
  refine ⟨hr, ?_, hsin⟩
  have hgt : 1 < 2 * M / x 1 := (one_lt_div hr).mpr h2M
  linarith

/-- The interior Schwarzschild region is a subset of `schwarzschildDomain M`. -/
theorem schwarzschildInterior_subset_domain (M : ℝ) :
    schwarzschildInterior M ⊆ schwarzschildDomain M :=
  fun _ hx => mem_schwarzschildDomain_of_interior hx

/-- The Schwarzschild coordinate domain is open in `Fin 4 → ℝ`. -/
theorem isOpen_schwarzschildDomain (M : ℝ) : IsOpen (schwarzschildDomain M) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rcases hx with ⟨hr, hf, hsin⟩
  have h1 : {y : Fin 4 → ℝ | 0 < y 1} ∈ nhds x :=
    (isOpen_lt continuous_const (continuous_apply (1 : Fin 4))).mem_nhds hr
  have hf_cont : ContinuousAt (fun y : Fin 4 → ℝ => 1 - 2 * M / y 1) x :=
    continuousAt_const.sub (continuousAt_const.div (continuous_apply (1 : Fin 4)).continuousAt hr.ne')
  have h2 : {y : Fin 4 → ℝ | 1 - 2 * M / y 1 ≠ 0} ∈ nhds x :=
    hf_cont.eventually_ne hf
  have h3 : {y : Fin 4 → ℝ | Real.sin (y 2) ≠ 0} ∈ nhds x :=
    (Real.differentiable_sin.continuous.comp (continuous_apply (2 : Fin 4))).continuousAt.eventually_ne
      hsin
  exact Filter.mem_of_superset (Filter.inter_mem h1 (Filter.inter_mem h2 h3))
    (fun _ ⟨hy1, hy2, hy3⟩ => ⟨hy1, hy2, hy3⟩)

/-- The 4D Schwarzschild metric as a `DiagonalMetric 4` on `schwarzschildDomain M`. -/
noncomputable def schwarzschildDiag (M : ℝ) : DiagonalMetric 4 where
  domain := schwarzschildDomain M
  isOpen_domain := isOpen_schwarzschildDomain M
  diag i x :=
    match i with
    | 0 => -(1 - 2 * M / x 1)
    | 1 => (1 - 2 * M / x 1)⁻¹
    | 2 => (x 1) ^ 2
    | 3 => (x 1) ^ 2 * Real.sin (x 2) ^ 2
  diag_ne_zero x hx i := by
    rcases hx with ⟨hr, hf, hsin⟩
    fin_cases i
    · exact neg_ne_zero.mpr hf
    · exact inv_ne_zero hf
    · exact pow_ne_zero 2 hr.ne'
    · exact mul_ne_zero (pow_ne_zero 2 hr.ne') (pow_ne_zero 2 hsin)

/-- The 4D Schwarzschild metric as a `MetricField 4` on `schwarzschildDomain M`. -/
noncomputable def schwarzschild (M : ℝ) : MetricField 4 :=
  (schwarzschildDiag M).toMetricField

/-- The domain of `schwarzschildDiag M` is `schwarzschildDomain M`. -/
@[simp]
theorem schwarzschildDiag_domain (M : ℝ) :
    (schwarzschildDiag M).domain = schwarzschildDomain M := rfl

/-- The domain of `schwarzschild M` is `schwarzschildDomain M`. -/
@[simp]
theorem schwarzschild_domain (M : ℝ) :
    (schwarzschild M).domain = schwarzschildDomain M := rfl

/-- The `0`-th diagonal entry of `schwarzschildDiag M` is `-(1 - 2 * M / x 1)`. -/
@[simp]
theorem schwarzschildDiag_diag_0 (M : ℝ) (x : Fin 4 → ℝ) :
    (schwarzschildDiag M).diag 0 x = -(1 - 2 * M / x 1) := rfl

/-- The `1`-st diagonal entry of `schwarzschildDiag M` is `(1 - 2 * M / x 1)⁻¹`. -/
@[simp]
theorem schwarzschildDiag_diag_1 (M : ℝ) (x : Fin 4 → ℝ) :
    (schwarzschildDiag M).diag 1 x = (1 - 2 * M / x 1)⁻¹ := rfl

/-- The `2`-nd diagonal entry of `schwarzschildDiag M` is `(x 1) ^ 2`. -/
@[simp]
theorem schwarzschildDiag_diag_2 (M : ℝ) (x : Fin 4 → ℝ) :
    (schwarzschildDiag M).diag 2 x = (x 1) ^ 2 := rfl

/-- The `3`-rd diagonal entry of `schwarzschildDiag M` is `(x 1) ^ 2 * Real.sin (x 2) ^ 2`. -/
@[simp]
theorem schwarzschildDiag_diag_3 (M : ℝ) (x : Fin 4 → ℝ) :
    (schwarzschildDiag M).diag 3 x = (x 1) ^ 2 * Real.sin (x 2) ^ 2 := rfl

private theorem schwarzschildDiag_diag_0_eq (M : ℝ) :
    (schwarzschildDiag M).diag 0 = fun x : Fin 4 → ℝ => -(1 - 2 * M / x 1) := rfl

private theorem schwarzschildDiag_diag_1_eq (M : ℝ) :
    (schwarzschildDiag M).diag 1 = fun x : Fin 4 → ℝ => (1 - 2 * M / x 1)⁻¹ := rfl

private theorem schwarzschildDiag_diag_2_eq (M : ℝ) :
    (schwarzschildDiag M).diag 2 = fun x : Fin 4 → ℝ => (x 1) ^ 2 := rfl

private theorem schwarzschildDiag_diag_3_eq (M : ℝ) :
    (schwarzschildDiag M).diag 3 = fun x : Fin 4 → ℝ => (x 1) ^ 2 * Real.sin (x 2) ^ 2 := rfl

/-- The Schwarzschild metric is `C^k` on `schwarzschildDomain M` for every smoothness order `k`. -/
theorem schwarzschild_isSmooth (M : ℝ) (k : WithTop ℕ∞) :
    (schwarzschild M).IsSmooth k := by
  rw [schwarzschild, DiagonalMetric.toMetricField_isSmooth]
  have h1 : ContDiffOn ℝ k (fun x : Fin 4 → ℝ => x 1) (schwarzschildDomain M) :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (1 : Fin 4)).contDiffOn
  have h2 : ContDiffOn ℝ k (fun x : Fin 4 → ℝ => x 2) (schwarzschildDomain M) :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (2 : Fin 4)).contDiffOn
  have hf : ContDiffOn ℝ k (fun x : Fin 4 → ℝ => 1 - 2 * M / x 1) (schwarzschildDomain M) :=
    contDiffOn_const.sub (contDiffOn_const.div h1 fun _ hx => hx.1.ne')
  intro i
  fin_cases i
  · exact hf.neg
  · exact hf.inv fun _ hx => hx.2.1
  · exact h1.pow 2
  · exact (h1.pow 2).mul ((Real.contDiff_sin.comp_contDiffOn h2).pow 2)

end DomainAndMetric

section PartialDerivHelpers

private theorem partialDeriv_comp_coord_of_hasDerivAt {n : ℕ} {φ : ℝ → ℝ} {d : ℝ}
    {x : Fin n → ℝ} (μ ν : Fin n) (hφ : HasDerivAt φ d (x ν)) :
    partialDeriv μ (fun y : Fin n → ℝ => φ (y ν)) x = if ν = μ then d else 0 := by
  rw [partialDeriv_comp_coord μ ν hφ.differentiableAt, hφ.deriv]

private theorem hasDerivAt_schwarzschildF (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun u : ℝ => 1 - 2 * M / u) (2 * M / r ^ 2) r := by
  have hinv : HasDerivAt (fun u : ℝ => u⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr
  have hdiv : HasDerivAt (fun u : ℝ => 2 * M / u) (-(2 * M / r ^ 2)) r := by
    simpa [div_eq_mul_inv, mul_neg] using hinv.const_mul (2 * M)
  have hsub := (hasDerivAt_const r (1 : ℝ)).fun_sub hdiv
  simpa using hsub

private theorem partialDeriv_neg_f {M : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ schwarzschildDomain M)
    (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => -(1 - 2 * M / y 1)) x =
      if (1 : Fin 4) = μ then -(2 * M / (x 1) ^ 2) else 0 :=
  partialDeriv_comp_coord_of_hasDerivAt μ 1 (hasDerivAt_schwarzschildF M hx.1.ne').fun_neg

private theorem partialDeriv_inv_f {M : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ schwarzschildDomain M)
    (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => (1 - 2 * M / y 1)⁻¹) x =
      if (1 : Fin 4) = μ then -(2 * M / (x 1) ^ 2) / (1 - 2 * M / x 1) ^ 2 else 0 :=
  partialDeriv_comp_coord_of_hasDerivAt μ 1 ((hasDerivAt_schwarzschildF M hx.1.ne').inv hx.2.1)

private theorem partialDeriv_r_sq (x : Fin 4 → ℝ) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => (y 1) ^ 2) x =
      if (1 : Fin 4) = μ then 2 * x 1 else 0 := by
  have h : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x 1) (x 1) := by
    simpa using hasDerivAt_pow 2 (x 1)
  exact partialDeriv_comp_coord_of_hasDerivAt μ 1 h

private theorem partialDeriv_sin_sq (x : Fin 4 → ℝ) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x =
      if (2 : Fin 4) = μ then 2 * Real.sin (x 2) * Real.cos (x 2) else 0 := by
  have h : HasDerivAt (fun u : ℝ => Real.sin u ^ 2) (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
    simpa [mul_assoc] using (Real.hasDerivAt_sin (x 2)).fun_pow 2
  exact partialDeriv_comp_coord_of_hasDerivAt μ 2 h

private theorem partialDeriv_r_sq_sin_sq (x : Fin 4 → ℝ) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => (y 1) ^ 2 * Real.sin (y 2) ^ 2) x =
      (if (1 : Fin 4) = μ then 2 * x 1 else 0) * Real.sin (x 2) ^ 2 +
      (x 1) ^ 2 * (if (2 : Fin 4) = μ then 2 * Real.sin (x 2) * Real.cos (x 2) else 0) := by
  have h1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (y 1) ^ 2) x :=
    ((differentiable_apply (1 : Fin 4)).pow 2).differentiableAt
  have h2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x :=
    ((Real.differentiable_sin.comp (differentiable_apply (2 : Fin 4))).pow 2).differentiableAt
  rw [partialDeriv_mul μ h1 h2, partialDeriv_r_sq, partialDeriv_sin_sq]

private theorem partialDeriv_gamma_0_0_1 {M : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain M) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => M / ((y 1) ^ 2 * (1 - 2 * M / y 1))) x =
      if (1 : Fin 4) = μ then
        -M * (2 * x 1 * (1 - 2 * M / x 1) + (x 1) ^ 2 * (2 * M / (x 1) ^ 2)) /
          ((x 1) ^ 2 * (1 - 2 * M / x 1)) ^ 2
      else 0 := by
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : 1 - 2 * M / x 1 ≠ 0 := hx.2.1
  have hdenom_ne : (x 1) ^ 2 * (1 - 2 * M / x 1) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr) hf
  have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x 1) (x 1) := by
    simpa using hasDerivAt_pow 2 (x 1)
  have hprod : HasDerivAt (fun u : ℝ => u ^ 2 * (1 - 2 * M / u))
      (2 * x 1 * (1 - 2 * M / x 1) + (x 1) ^ 2 * (2 * M / (x 1) ^ 2)) (x 1) :=
    hsq.fun_mul (hasDerivAt_schwarzschildF M hr)
  have hquot : HasDerivAt (fun u : ℝ => M / (u ^ 2 * (1 - 2 * M / u)))
      (-M * (2 * x 1 * (1 - 2 * M / x 1) + (x 1) ^ 2 * (2 * M / (x 1) ^ 2)) /
        ((x 1) ^ 2 * (1 - 2 * M / x 1)) ^ 2) (x 1) := by
    have h := (hasDerivAt_const (x 1) M).fun_div hprod hdenom_ne
    convert h using 1
    ring
  exact partialDeriv_comp_coord_of_hasDerivAt μ 1 hquot

private theorem hasDerivAt_r_mul_f (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun u : ℝ => u * (1 - 2 * M / u)) 1 r := by
  have h := (hasDerivAt_id' r).fun_mul (hasDerivAt_schwarzschildF M hr)
  convert h using 1
  field_simp
  ring

private theorem partialDeriv_gamma_1_2_2 {M : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain M) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => -(y 1 * (1 - 2 * M / y 1))) x =
      if (1 : Fin 4) = μ then -1 else 0 :=
  partialDeriv_comp_coord_of_hasDerivAt μ 1 (hasDerivAt_r_mul_f M hx.1.ne').fun_neg

private theorem partialDeriv_gamma_1_3_3 {M : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain M) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => -(y 1 * (1 - 2 * M / y 1) * Real.sin (y 2) ^ 2)) x =
      (if (1 : Fin 4) = μ then (-1 : ℝ) else 0) * Real.sin (x 2) ^ 2 +
      -(x 1 * (1 - 2 * M / x 1)) *
        (if (2 : Fin 4) = μ then 2 * Real.sin (x 2) * Real.cos (x 2) else 0) := by
  have hr1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y 1) x :=
    (differentiable_apply (1 : Fin 4)).differentiableAt
  have hdiv : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => 2 * M / y 1) x := by
    have h := (hr1.inv hx.1.ne').const_mul (2 * M)
    simpa [div_eq_mul_inv] using h
  have h1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => -(y 1 * (1 - 2 * M / y 1))) x :=
    (hr1.fun_mul
      ((differentiableAt_const (1 : ℝ) : DifferentiableAt ℝ (fun _ : Fin 4 → ℝ => (1 : ℝ)) x).fun_sub
        hdiv)).fun_neg
  have h2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x :=
    ((Real.differentiable_sin.comp (differentiable_apply (2 : Fin 4))).pow 2).differentiableAt
  have hfun : (fun y : Fin 4 → ℝ => -(y 1 * (1 - 2 * M / y 1) * Real.sin (y 2) ^ 2)) =
      (fun y : Fin 4 → ℝ => -(y 1 * (1 - 2 * M / y 1)) * Real.sin (y 2) ^ 2) := by
    ext y; ring
  rw [hfun, partialDeriv_mul μ h1 h2, partialDeriv_gamma_1_2_2 hx, partialDeriv_sin_sq]

private theorem partialDeriv_gamma_2_3_3 (x : Fin 4 → ℝ) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => -(Real.sin (y 2) * Real.cos (y 2))) x =
      if (2 : Fin 4) = μ then Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2 else 0 := by
  have h : HasDerivAt (fun u : ℝ => -(Real.sin u * Real.cos u))
      (Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2) (x 2) := by
    have hsc := (Real.hasDerivAt_sin (x 2)).fun_mul (Real.hasDerivAt_cos (x 2))
    convert hsc.fun_neg using 1
    ring
  exact partialDeriv_comp_coord_of_hasDerivAt μ 2 h

private theorem partialDeriv_inv_r {M : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain M) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => (y 1)⁻¹) x =
      if (1 : Fin 4) = μ then -((x 1) ^ 2)⁻¹ else 0 :=
  partialDeriv_comp_coord_of_hasDerivAt μ 1 (hasDerivAt_inv hx.1.ne')

private theorem partialDeriv_cot_theta {M : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain M) (μ : Fin 4) :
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
  exact partialDeriv_comp_coord_of_hasDerivAt μ 2 h

end PartialDerivHelpers

section ChristoffelSymbols

variable {M : ℝ} {x : Fin 4 → ℝ}

/-- Nonzero Christoffel symbol `Γ^0_{01} = M / (r² f)`. -/
theorem schwarzschild_christoffel_0_0_1 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 0 0 1 x = M / ((x 1) ^ 2 * (1 - 2 * M / x 1)) := by
  rw [schwarzschild, (schwarzschildDiag M).christoffel_diag_first_eq hx (by decide),
      schwarzschildDiag_diag_0_eq, partialDeriv_neg_f hx 1]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : 1 - 2 * M / x 1 ≠ 0 := hx.2.1
  simp only [↓reduceIte]
  field_simp

/-- Nonzero Christoffel symbol `Γ^0_{10} = M / (r² f)`. -/
theorem schwarzschild_christoffel_0_1_0 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 0 1 0 x = M / ((x 1) ^ 2 * (1 - 2 * M / x 1)) := by
  rw [(schwarzschild M).christoffel_symm hx 0 1 0]
  exact schwarzschild_christoffel_0_0_1 hx

/-- Nonzero Christoffel symbol `Γ^1_{00} = M f / r²`. -/
theorem schwarzschild_christoffel_1_0_0 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 1 0 0 x = M * (1 - 2 * M / x 1) / (x 1) ^ 2 := by
  rw [schwarzschild, (schwarzschildDiag M).christoffel_diag_lower_eq hx (by decide),
      schwarzschildDiag_diag_1, schwarzschildDiag_diag_0_eq, inv_inv, partialDeriv_neg_f hx 1]
  have hr : x 1 ≠ 0 := hx.1.ne'
  simp only [↓reduceIte]
  field_simp

/-- Nonzero Christoffel symbol `Γ^1_{11} = -M / (r² f)`. -/
theorem schwarzschild_christoffel_1_1_1 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 1 1 1 x = -M / ((x 1) ^ 2 * (1 - 2 * M / x 1)) := by
  rw [schwarzschild, (schwarzschildDiag M).christoffel_diag_eq hx 1,
      schwarzschildDiag_diag_1_eq, inv_inv, partialDeriv_inv_f hx 1]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : 1 - 2 * M / x 1 ≠ 0 := hx.2.1
  simp only [↓reduceIte]
  field_simp

/-- Nonzero Christoffel symbol `Γ^1_{22} = -r f`. -/
theorem schwarzschild_christoffel_1_2_2 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 1 2 2 x = -(x 1 * (1 - 2 * M / x 1)) := by
  rw [schwarzschild, (schwarzschildDiag M).christoffel_diag_lower_eq hx (by decide),
      schwarzschildDiag_diag_1, schwarzschildDiag_diag_2_eq, inv_inv, partialDeriv_r_sq x 1]
  simp only [↓reduceIte]
  ring

/-- Nonzero Christoffel symbol `Γ^1_{33} = -r f sin² θ`. -/
theorem schwarzschild_christoffel_1_3_3 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 1 3 3 x =
      -(x 1 * (1 - 2 * M / x 1) * Real.sin (x 2) ^ 2) := by
  rw [schwarzschild, (schwarzschildDiag M).christoffel_diag_lower_eq hx (by decide),
      schwarzschildDiag_diag_1, schwarzschildDiag_diag_3_eq, inv_inv, partialDeriv_r_sq_sin_sq x 1]
  simp only [↓reduceIte, show ((2 : Fin 4) = 1) = False by decide, mul_zero, add_zero]
  ring

/-- Nonzero Christoffel symbol `Γ^2_{12} = 1 / r`. -/
theorem schwarzschild_christoffel_2_1_2 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 2 1 2 x = (x 1)⁻¹ := by
  rw [schwarzschild, (schwarzschildDiag M).christoffel_diag_second_eq hx (by decide),
      schwarzschildDiag_diag_2_eq, partialDeriv_r_sq x 1]
  have hr : x 1 ≠ 0 := hx.1.ne'
  simp only [↓reduceIte]
  field_simp

/-- Nonzero Christoffel symbol `Γ^2_{21} = 1 / r`. -/
theorem schwarzschild_christoffel_2_2_1 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 2 2 1 x = (x 1)⁻¹ := by
  rw [(schwarzschild M).christoffel_symm hx 2 2 1]
  exact schwarzschild_christoffel_2_1_2 hx

/-- Nonzero Christoffel symbol `Γ^2_{33} = -sin θ cos θ`. -/
theorem schwarzschild_christoffel_2_3_3 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 2 3 3 x = -(Real.sin (x 2) * Real.cos (x 2)) := by
  rw [schwarzschild, (schwarzschildDiag M).christoffel_diag_lower_eq hx (by decide),
      schwarzschildDiag_diag_2, schwarzschildDiag_diag_3_eq, partialDeriv_r_sq_sin_sq x 2]
  have hr : x 1 ≠ 0 := hx.1.ne'
  simp only [show ((1 : Fin 4) = 2) = False by decide, ↓reduceIte, zero_mul, zero_add]
  field_simp

/-- Nonzero Christoffel symbol `Γ^3_{13} = 1 / r`. -/
theorem schwarzschild_christoffel_3_1_3 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 3 1 3 x = (x 1)⁻¹ := by
  rw [schwarzschild, (schwarzschildDiag M).christoffel_diag_second_eq hx (by decide),
      schwarzschildDiag_diag_3_eq, partialDeriv_r_sq_sin_sq x 1]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  simp only [↓reduceIte, show ((2 : Fin 4) = 1) = False by decide, mul_zero, add_zero]
  field_simp

/-- Nonzero Christoffel symbol `Γ^3_{31} = 1 / r`. -/
theorem schwarzschild_christoffel_3_3_1 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 3 3 1 x = (x 1)⁻¹ := by
  rw [(schwarzschild M).christoffel_symm hx 3 3 1]
  exact schwarzschild_christoffel_3_1_3 hx

/-- Nonzero Christoffel symbol `Γ^3_{23} = cos θ / sin θ`. -/
theorem schwarzschild_christoffel_3_2_3 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 3 2 3 x = Real.cos (x 2) / Real.sin (x 2) := by
  rw [schwarzschild, (schwarzschildDiag M).christoffel_diag_second_eq hx (by decide),
      schwarzschildDiag_diag_3_eq, partialDeriv_r_sq_sin_sq x 2]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  simp only [show ((1 : Fin 4) = 2) = False by decide, ↓reduceIte, zero_mul, zero_add]
  field_simp

/-- Nonzero Christoffel symbol `Γ^3_{32} = cos θ / sin θ`. -/
theorem schwarzschild_christoffel_3_3_2 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 3 3 2 x = Real.cos (x 2) / Real.sin (x 2) := by
  rw [(schwarzschild M).christoffel_symm hx 3 3 2]
  exact schwarzschild_christoffel_3_2_3 hx

private theorem schwarzschild_partialDeriv_diag_0 (hx : x ∈ schwarzschildDomain M)
    {μ : Fin 4} (hμ : μ ≠ 1) :
    partialDeriv μ ((schwarzschildDiag M).diag 0) x = 0 := by
  rw [schwarzschildDiag_diag_0_eq, partialDeriv_neg_f hx μ]
  simp [hμ.symm]

private theorem schwarzschild_partialDeriv_diag_1 (hx : x ∈ schwarzschildDomain M)
    {μ : Fin 4} (hμ : μ ≠ 1) :
    partialDeriv μ ((schwarzschildDiag M).diag 1) x = 0 := by
  rw [schwarzschildDiag_diag_1_eq, partialDeriv_inv_f hx μ]
  simp [hμ.symm]

private theorem schwarzschild_partialDeriv_diag_2 {μ : Fin 4} (hμ : μ ≠ 1) :
    partialDeriv μ ((schwarzschildDiag M).diag 2) x = 0 := by
  rw [schwarzschildDiag_diag_2_eq, partialDeriv_r_sq x μ]
  simp [hμ.symm]

private theorem schwarzschild_partialDeriv_diag_3 {μ : Fin 4} (h1 : μ ≠ 1) (h2 : μ ≠ 2) :
    partialDeriv μ ((schwarzschildDiag M).diag 3) x = 0 := by
  rw [schwarzschildDiag_diag_3_eq, partialDeriv_r_sq_sin_sq x μ]
  simp [h1.symm, h2.symm]

/-- Predicate identifying the 13 index triples `(i, j, k)` where the Schwarzschild Christoffel
symbol `Γ^i_{jk}` is generically nonzero. -/
def schwarzschildChristoffelSupport (i j k : Fin 4) : Prop :=
  (i = 0 ∧ ((j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0))) ∨
  (i = 1 ∧ ((j = 0 ∧ k = 0) ∨ (j = 1 ∧ k = 1) ∨ (j = 2 ∧ k = 2) ∨ (j = 3 ∧ k = 3))) ∨
  (i = 2 ∧ ((j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1) ∨ (j = 3 ∧ k = 3))) ∨
  (i = 3 ∧ ((j = 1 ∧ k = 3) ∨ (j = 3 ∧ k = 1) ∨ (j = 2 ∧ k = 3) ∨ (j = 3 ∧ k = 2)))

/-- All Schwarzschild Christoffel symbols outside `schwarzschildChristoffelSupport` vanish on
`schwarzschildDomain M`. -/
theorem schwarzschild_christoffel_eq_zero (hx : x ∈ schwarzschildDomain M)
    {i j k : Fin 4} (h : ¬schwarzschildChristoffelSupport i j k) :
    (schwarzschild M).christoffel i j k x = 0 := by
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik
      rw [schwarzschild, (schwarzschildDiag M).christoffel_diag_eq hx i]
      match i with
      | 0 => rw [schwarzschild_partialDeriv_diag_0 hx (by decide)]; ring
      | 1 => exact absurd (by simp [schwarzschildChristoffelSupport]) h
      | 2 => rw [schwarzschild_partialDeriv_diag_2 (by decide)]; ring
      | 3 => rw [schwarzschild_partialDeriv_diag_3 (by decide) (by decide)]; ring
    · rw [schwarzschild, (schwarzschildDiag M).christoffel_diag_first_eq hx hik]
      fin_cases i <;> fin_cases k <;>
        simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at h hik ⊢ <;>
        first
        | exact absurd trivial hik
        | (exfalso; simp [schwarzschildChristoffelSupport] at h; done)
        | (rw [schwarzschild_partialDeriv_diag_0 hx (by decide)]; ring)
        | (rw [schwarzschild_partialDeriv_diag_1 hx (by decide)]; ring)
        | (rw [schwarzschild_partialDeriv_diag_2 (by decide)]; ring)
        | (rw [schwarzschild_partialDeriv_diag_3 (by decide) (by decide)]; ring)
  · by_cases hik : i = k
    · subst hik
      rw [schwarzschild, (schwarzschildDiag M).christoffel_diag_second_eq hx hij]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at h hij ⊢ <;>
        first
        | exact absurd trivial hij
        | (exfalso; simp [schwarzschildChristoffelSupport] at h; done)
        | (rw [schwarzschild_partialDeriv_diag_0 hx (by decide)]; ring)
        | (rw [schwarzschild_partialDeriv_diag_1 hx (by decide)]; ring)
        | (rw [schwarzschild_partialDeriv_diag_2 (by decide)]; ring)
        | (rw [schwarzschild_partialDeriv_diag_3 (by decide) (by decide)]; ring)
    · by_cases hjk : j = k
      · subst hjk
        rw [schwarzschild, (schwarzschildDiag M).christoffel_diag_lower_eq hx hij]
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at h hij ⊢ <;>
          first
          | exact absurd trivial hij
          | (exfalso; simp [schwarzschildChristoffelSupport] at h; done)
          | (rw [schwarzschild_partialDeriv_diag_0 hx (by decide)]; ring)
          | (rw [schwarzschild_partialDeriv_diag_1 hx (by decide)]; ring)
          | (rw [schwarzschild_partialDeriv_diag_2 (by decide)]; ring)
          | (rw [schwarzschild_partialDeriv_diag_3 (by decide) (by decide)]; ring)
      · exact (schwarzschildDiag M).christoffel_diag_all_ne hx hij hik hjk

end ChristoffelSymbols

section RiemannTensor

variable {M : ℝ} {x : Fin 4 → ℝ}

private theorem schwarzschild_r_sub_two_M_ne_zero (hx : x ∈ schwarzschildDomain M) :
    x 1 - 2 * M ≠ 0 := by
  intro h
  apply hx.2.1
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp
  linarith

private theorem schwarzschild_f_eq_div (hx : x ∈ schwarzschildDomain M) :
    1 - 2 * M / x 1 = (x 1 - 2 * M) / x 1 := by
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp

private theorem partialDeriv_christoffel_zero (hx : x ∈ schwarzschildDomain M)
    (μ : Fin 4) {i j k : Fin 4} (h : ¬schwarzschildChristoffelSupport i j k) :
    partialDeriv μ ((schwarzschild M).christoffel i j k) x = 0 := by
  rw [partialDeriv_congr_on μ (isOpen_schwarzschildDomain M) hx
    (fun _ hy => schwarzschild_christoffel_eq_zero hy h)]
  exact partialDeriv_const μ 0 x

private theorem schwarzschild_riemann_pair (hx : x ∈ schwarzschildDomain M)
    {i j : Fin 4} (hij : i ≠ j) :
    (schwarzschild M).riemann i j i j x =
      partialDeriv i ((schwarzschild M).christoffel i j j) x -
      partialDeriv j ((schwarzschild M).christoffel i i j) x +
      (∑ lam : Fin 4,
        (schwarzschild M).christoffel i i lam x * (schwarzschild M).christoffel lam j j x) -
      ((schwarzschild M).christoffel i i j x ^ 2 +
       (schwarzschild M).christoffel i j j x * (schwarzschild M).christoffel j i j x) :=
  (schwarzschildDiag M).riemann_diag_pair hx hij

/-- Nonzero Riemann component `R^0_{101} = 2 M / (r³ f)`. -/
theorem schwarzschild_riemann_0_1_0_1 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).riemann 0 1 0 1 x = 2 * M / ((x 1) ^ 3 * (1 - 2 * M / x 1)) := by
  rw [schwarzschild_riemann_pair hx (by decide), Fin.sum_univ_four]
  rw [partialDeriv_christoffel_zero hx 0 (by simp [schwarzschildChristoffelSupport])]
  rw [partialDeriv_congr_on 1 (isOpen_schwarzschildDomain M) hx
    (fun _ hy => schwarzschild_christoffel_0_0_1 hy)]
  rw [partialDeriv_gamma_0_0_1 hx 1]
  rw [schwarzschild_christoffel_eq_zero hx (i := 0) (j := 0) (k := 0) (by simp [schwarzschildChristoffelSupport]),
      schwarzschild_christoffel_0_0_1 hx,
      schwarzschild_christoffel_1_1_1 hx,
      schwarzschild_christoffel_eq_zero hx (i := 0) (j := 0) (k := 2) (by simp [schwarzschildChristoffelSupport]),
      schwarzschild_christoffel_eq_zero hx (i := 0) (j := 0) (k := 3) (by simp [schwarzschildChristoffelSupport]),
      schwarzschild_christoffel_eq_zero hx (i := 0) (j := 1) (k := 1) (by simp [schwarzschildChristoffelSupport])]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have ha : x 1 - 2 * M ≠ 0 := schwarzschild_r_sub_two_M_ne_zero hx
  rw [schwarzschild_f_eq_div hx]
  set a := x 1 - 2 * M with ha_def
  simp only [↓reduceIte, zero_mul, add_zero, zero_add]
  field_simp
  rw [ha_def]
  ring

/-- Nonzero Riemann component `R^0_{202} = -M / r`. -/
theorem schwarzschild_riemann_0_2_0_2 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).riemann 0 2 0 2 x = -M / x 1 := by
  rw [schwarzschild_riemann_pair hx (by decide), Fin.sum_univ_four]
  rw [partialDeriv_christoffel_zero hx 0 (by simp [schwarzschildChristoffelSupport]),
      partialDeriv_christoffel_zero hx 2 (by simp [schwarzschildChristoffelSupport])]
  rw [schwarzschild_christoffel_eq_zero hx (i := 0) (j := 0) (k := 0) (by simp [schwarzschildChristoffelSupport]),
      schwarzschild_christoffel_0_0_1 hx,
      schwarzschild_christoffel_1_2_2 hx,
      schwarzschild_christoffel_eq_zero hx (i := 0) (j := 0) (k := 2) (by simp [schwarzschildChristoffelSupport]),
      schwarzschild_christoffel_eq_zero hx (i := 0) (j := 0) (k := 3) (by simp [schwarzschildChristoffelSupport]),
      schwarzschild_christoffel_eq_zero hx (i := 0) (j := 2) (k := 2) (by simp [schwarzschildChristoffelSupport])]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have ha : x 1 - 2 * M ≠ 0 := schwarzschild_r_sub_two_M_ne_zero hx
  rw [schwarzschild_f_eq_div hx]
  set a := x 1 - 2 * M
  simp only [zero_mul, add_zero, zero_add, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  field_simp

/-- Nonzero Riemann component `R^0_{303} = -(M / r) sin² θ`. -/
theorem schwarzschild_riemann_0_3_0_3 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).riemann 0 3 0 3 x = -(M / x 1 * Real.sin (x 2) ^ 2) := by
  rw [schwarzschild_riemann_pair hx (by decide), Fin.sum_univ_four]
  rw [partialDeriv_christoffel_zero hx 0 (by simp [schwarzschildChristoffelSupport]),
      partialDeriv_christoffel_zero hx 3 (by simp [schwarzschildChristoffelSupport])]
  rw [schwarzschild_christoffel_eq_zero hx (i := 0) (j := 0) (k := 0) (by simp [schwarzschildChristoffelSupport]),
      schwarzschild_christoffel_0_0_1 hx,
      schwarzschild_christoffel_1_3_3 hx,
      schwarzschild_christoffel_eq_zero hx (i := 0) (j := 0) (k := 2) (by simp [schwarzschildChristoffelSupport]),
      schwarzschild_christoffel_eq_zero hx (i := 0) (j := 0) (k := 3) (by simp [schwarzschildChristoffelSupport]),
      schwarzschild_christoffel_eq_zero hx (i := 0) (j := 3) (k := 3) (by simp [schwarzschildChristoffelSupport])]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have ha : x 1 - 2 * M ≠ 0 := schwarzschild_r_sub_two_M_ne_zero hx
  rw [schwarzschild_f_eq_div hx]
  set a := x 1 - 2 * M
  simp only [zero_mul, add_zero, zero_add, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  field_simp

/-- Nonzero Riemann component `R^1_{212} = -M / r`. -/
theorem schwarzschild_riemann_1_2_1_2 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).riemann 1 2 1 2 x = -M / x 1 := by
  rw [schwarzschild_riemann_pair hx (by decide), Fin.sum_univ_four]
  rw [partialDeriv_congr_on 1 (isOpen_schwarzschildDomain M) hx
    (fun _ hy => schwarzschild_christoffel_1_2_2 hy)]
  rw [partialDeriv_gamma_1_2_2 hx 1]
  rw [partialDeriv_christoffel_zero hx 2 (by simp [schwarzschildChristoffelSupport])]
  rw [schwarzschild_christoffel_eq_zero hx (i := 1) (j := 1) (k := 0) (by simp [schwarzschildChristoffelSupport]),
      schwarzschild_christoffel_1_1_1 hx,
      schwarzschild_christoffel_1_2_2 hx,
      schwarzschild_christoffel_eq_zero hx (i := 1) (j := 1) (k := 2) (by simp [schwarzschildChristoffelSupport]),
      schwarzschild_christoffel_eq_zero hx (i := 1) (j := 1) (k := 3) (by simp [schwarzschildChristoffelSupport]),
      schwarzschild_christoffel_2_1_2 hx]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have ha : x 1 - 2 * M ≠ 0 := schwarzschild_r_sub_two_M_ne_zero hx
  rw [schwarzschild_f_eq_div hx]
  set a := x 1 - 2 * M with ha_def
  simp only [↓reduceIte, zero_mul, add_zero, zero_add]
  field_simp
  rw [ha_def]
  ring

/-- Nonzero Riemann component `R^1_{313} = -(M / r) sin² θ`. -/
theorem schwarzschild_riemann_1_3_1_3 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).riemann 1 3 1 3 x = -(M / x 1 * Real.sin (x 2) ^ 2) := by
  rw [schwarzschild_riemann_pair hx (by decide), Fin.sum_univ_four]
  rw [partialDeriv_congr_on 1 (isOpen_schwarzschildDomain M) hx
    (fun _ hy => schwarzschild_christoffel_1_3_3 hy)]
  rw [partialDeriv_gamma_1_3_3 hx 1]
  rw [partialDeriv_christoffel_zero hx 3 (by simp [schwarzschildChristoffelSupport])]
  rw [schwarzschild_christoffel_eq_zero hx (i := 1) (j := 1) (k := 0) (by simp [schwarzschildChristoffelSupport]),
      schwarzschild_christoffel_1_1_1 hx,
      schwarzschild_christoffel_1_3_3 hx,
      schwarzschild_christoffel_eq_zero hx (i := 1) (j := 1) (k := 2) (by simp [schwarzschildChristoffelSupport]),
      schwarzschild_christoffel_eq_zero hx (i := 1) (j := 1) (k := 3) (by simp [schwarzschildChristoffelSupport]),
      schwarzschild_christoffel_3_1_3 hx]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have ha : x 1 - 2 * M ≠ 0 := schwarzschild_r_sub_two_M_ne_zero hx
  rw [schwarzschild_f_eq_div hx]
  set a := x 1 - 2 * M with ha_def
  simp only [↓reduceIte, show ((2 : Fin 4) = 1) = False by decide, mul_zero, zero_mul, add_zero,
    zero_add]
  field_simp
  rw [ha_def]
  ring

/-- Nonzero Riemann component `R^2_{323} = (2 M / r) sin² θ`. -/
theorem schwarzschild_riemann_2_3_2_3 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).riemann 2 3 2 3 x = 2 * M / x 1 * Real.sin (x 2) ^ 2 := by
  rw [schwarzschild_riemann_pair hx (by decide), Fin.sum_univ_four]
  rw [partialDeriv_congr_on 2 (isOpen_schwarzschildDomain M) hx
    (fun _ hy => schwarzschild_christoffel_2_3_3 hy)]
  rw [partialDeriv_gamma_2_3_3 x 2]
  rw [partialDeriv_christoffel_zero hx 3 (by simp [schwarzschildChristoffelSupport])]
  rw [schwarzschild_christoffel_eq_zero hx (i := 2) (j := 2) (k := 0) (by simp [schwarzschildChristoffelSupport]),
      schwarzschild_christoffel_2_2_1 hx,
      schwarzschild_christoffel_1_3_3 hx,
      schwarzschild_christoffel_eq_zero hx (i := 2) (j := 2) (k := 2) (by simp [schwarzschildChristoffelSupport]),
      schwarzschild_christoffel_eq_zero hx (i := 2) (j := 2) (k := 3) (by simp [schwarzschildChristoffelSupport]),
      schwarzschild_christoffel_2_3_3 hx,
      schwarzschild_christoffel_3_2_3 hx]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  simp only [↓reduceIte, zero_mul, add_zero, zero_add]
  field_simp
  ring

private theorem schwarzschild_riemann_swap_first (hx : x ∈ schwarzschildDomain M)
    (α σ μ ν : Fin 4) :
    (schwarzschild M).riemann σ α μ ν x =
      -((schwarzschildDiag M).diag α x * ((schwarzschildDiag M).diag σ x)⁻¹) *
        (schwarzschild M).riemann α σ μ ν x :=
  (schwarzschildDiag M).riemann_diag_swap_first hx (schwarzschild_isSmooth M 2) α σ μ ν

private theorem schwarzschild_riemann_swap_pair (hx : x ∈ schwarzschildDomain M) (i j : Fin 4) :
    (schwarzschild M).riemann j i j i x =
      (schwarzschildDiag M).diag i x * ((schwarzschildDiag M).diag j x)⁻¹ *
        (schwarzschild M).riemann i j i j x := by
  rw [(schwarzschild M).riemann_antisymm_last j i j i x,
      schwarzschild_riemann_swap_first hx i j i j]
  ring

/-- Nonzero Riemann component `R^1_{010} = -2 M f / r³`. -/
theorem schwarzschild_riemann_1_0_1_0 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).riemann 1 0 1 0 x = -2 * M * (1 - 2 * M / x 1) / (x 1) ^ 3 := by
  rw [schwarzschild_riemann_swap_pair hx 0 1, schwarzschild_riemann_0_1_0_1 hx]
  simp only [schwarzschildDiag_diag_0, schwarzschildDiag_diag_1, inv_inv]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : 1 - 2 * M / x 1 ≠ 0 := hx.2.1
  field_simp

/-- Nonzero Riemann component `R^2_{020} = M f / r³`. -/
theorem schwarzschild_riemann_2_0_2_0 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).riemann 2 0 2 0 x = M * (1 - 2 * M / x 1) / (x 1) ^ 3 := by
  rw [schwarzschild_riemann_swap_pair hx 0 2, schwarzschild_riemann_0_2_0_2 hx]
  simp only [schwarzschildDiag_diag_0, schwarzschildDiag_diag_2]
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp

/-- Nonzero Riemann component `R^3_{030} = M f / r³`. -/
theorem schwarzschild_riemann_3_0_3_0 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).riemann 3 0 3 0 x = M * (1 - 2 * M / x 1) / (x 1) ^ 3 := by
  rw [schwarzschild_riemann_swap_pair hx 0 3, schwarzschild_riemann_0_3_0_3 hx]
  simp only [schwarzschildDiag_diag_0, schwarzschildDiag_diag_3]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  field_simp

/-- Nonzero Riemann component `R^2_{121} = -M / (r³ f)`. -/
theorem schwarzschild_riemann_2_1_2_1 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).riemann 2 1 2 1 x = -M / ((x 1) ^ 3 * (1 - 2 * M / x 1)) := by
  rw [schwarzschild_riemann_swap_pair hx 1 2, schwarzschild_riemann_1_2_1_2 hx]
  simp only [schwarzschildDiag_diag_1, schwarzschildDiag_diag_2]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : 1 - 2 * M / x 1 ≠ 0 := hx.2.1
  field_simp

/-- Nonzero Riemann component `R^3_{131} = -M / (r³ f)`. -/
theorem schwarzschild_riemann_3_1_3_1 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).riemann 3 1 3 1 x = -M / ((x 1) ^ 3 * (1 - 2 * M / x 1)) := by
  rw [schwarzschild_riemann_swap_pair hx 1 3, schwarzschild_riemann_1_3_1_3 hx]
  simp only [schwarzschildDiag_diag_1, schwarzschildDiag_diag_3]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : 1 - 2 * M / x 1 ≠ 0 := hx.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  field_simp

/-- Nonzero Riemann component `R^3_{232} = 2 M / r`. -/
theorem schwarzschild_riemann_3_2_3_2 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).riemann 3 2 3 2 x = 2 * M / x 1 := by
  rw [schwarzschild_riemann_swap_pair hx 2 3, schwarzschild_riemann_2_3_2_3 hx]
  simp only [schwarzschildDiag_diag_2, schwarzschildDiag_diag_3]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  field_simp

private theorem schwarzschild_riemann_triple_zero (hx : x ∈ schwarzschildDomain M)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (schwarzschild M).riemann i j i k x = 0 := by
  unfold MetricField.riemann
  have h1 : partialDeriv i ((schwarzschild M).christoffel i k j) x = 0 := by
    have hall : ∀ y ∈ schwarzschildDomain M, (schwarzschild M).christoffel i k j y = 0 :=
      fun _ hy => (schwarzschildDiag M).christoffel_diag_all_ne hy hik hij hjk.symm
    rw [partialDeriv_congr_on i (isOpen_schwarzschildDomain M) hx hall]
    exact partialDeriv_const i 0 x
  have h2 : partialDeriv k ((schwarzschild M).christoffel i i j) x = 0 := by
    by_cases hsup : schwarzschildChristoffelSupport i i j
    · rcases hsup with ⟨rfl, ⟨_, rfl⟩ | ⟨h01, _⟩⟩ | ⟨rfl, ⟨h10, _⟩ | ⟨_, rfl⟩ | ⟨h12, _⟩ | ⟨h13, _⟩⟩ |
        ⟨rfl, ⟨h21, _⟩ | ⟨_, rfl⟩ | ⟨h23, _⟩⟩ | ⟨rfl, ⟨h31, _⟩ | ⟨_, rfl⟩ | ⟨h32, _⟩ | ⟨_, rfl⟩⟩
      · rw [partialDeriv_congr_on k (isOpen_schwarzschildDomain M) hx
          (fun _ hy => schwarzschild_christoffel_0_0_1 hy), partialDeriv_gamma_0_0_1 hx k]
        exact ite_eq_right_iff.mpr fun h => absurd h hjk
      · exact absurd h01 (by decide)
      · exact absurd h10 (by decide)
      · exact absurd rfl hij
      · exact absurd h12 (by decide)
      · exact absurd h13 (by decide)
      · exact absurd h21 (by decide)
      · rw [partialDeriv_congr_on k (isOpen_schwarzschildDomain M) hx
          (fun _ hy => schwarzschild_christoffel_2_2_1 hy), partialDeriv_inv_r hx k]
        exact ite_eq_right_iff.mpr fun h => absurd h hjk
      · exact absurd h23 (by decide)
      · exact absurd h31 (by decide)
      · rw [partialDeriv_congr_on k (isOpen_schwarzschildDomain M) hx
          (fun _ hy => schwarzschild_christoffel_3_3_1 hy), partialDeriv_inv_r hx k]
        exact ite_eq_right_iff.mpr fun h => absurd h hjk
      · exact absurd h32 (by decide)
      · rw [partialDeriv_congr_on k (isOpen_schwarzschildDomain M) hx
          (fun _ hy => schwarzschild_christoffel_3_3_2 hy), partialDeriv_cot_theta hx k]
        exact ite_eq_right_iff.mpr fun h => absurd h hjk
    · exact partialDeriv_christoffel_zero hx k hsup
  have hsum :
      ∑ lam : Fin 4, (schwarzschild M).christoffel i i lam x * (schwarzschild M).christoffel lam k j x -
      ∑ lam : Fin 4, (schwarzschild M).christoffel i k lam x * (schwarzschild M).christoffel lam i j x = 0 := by
    have hkill : ∀ lam : Fin 4,
        (schwarzschild M).christoffel i i lam x * (schwarzschild M).christoffel lam k j x =
          if lam = j then (schwarzschild M).christoffel i i j x * (schwarzschild M).christoffel j k j x
          else if lam = k then (schwarzschild M).christoffel i i k x * (schwarzschild M).christoffel k k j x
          else 0 := by
      intro lam
      split_ifs with hlj hlk
      · rw [hlj]
      · rw [hlk]
      · have h0 : (schwarzschild M).christoffel lam k j x = 0 :=
          (schwarzschildDiag M).christoffel_diag_all_ne hx hlk hlj hjk.symm
        rw [h0, mul_zero]
    have hkill2 : ∀ lam : Fin 4,
        (schwarzschild M).christoffel i k lam x * (schwarzschild M).christoffel lam i j x =
          if lam = i then (schwarzschild M).christoffel i k i x * (schwarzschild M).christoffel i i j x
          else 0 := by
      intro lam
      split_ifs with hli
      · rw [hli]
      · by_cases hlk : lam = k
        · rw [hlk]
          have h0 : (schwarzschild M).christoffel k i j x = 0 :=
            (schwarzschildDiag M).christoffel_diag_all_ne hx hik.symm hjk.symm hij
          rw [h0, mul_zero]
        · have h0 : (schwarzschild M).christoffel i k lam x = 0 :=
            (schwarzschildDiag M).christoffel_diag_all_ne hx hik (Ne.symm hli) (Ne.symm hlk)
          rw [h0, zero_mul]
    rw [Finset.sum_congr rfl (fun lam _ => hkill lam),
        Finset.sum_congr rfl (fun lam _ => hkill2 lam)]
    have hsum1 :
        ∑ lam : Fin 4,
          (if lam = j then (schwarzschild M).christoffel i i j x * (schwarzschild M).christoffel j k j x
           else if lam = k then (schwarzschild M).christoffel i i k x * (schwarzschild M).christoffel k k j x
           else 0) =
        (schwarzschild M).christoffel i i j x * (schwarzschild M).christoffel j k j x +
        (schwarzschild M).christoffel i i k x * (schwarzschild M).christoffel k k j x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      have hk_mem : k ∈ (Finset.univ : Finset (Fin 4)).erase j :=
        Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
      rw [← Finset.add_sum_erase _ _ hk_mem]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hjk.symm),
          ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      have hrest : ∑ lam ∈ ((Finset.univ : Finset (Fin 4)).erase j).erase k,
          (if lam = j then (schwarzschild M).christoffel i i j x * (schwarzschild M).christoffel j k j x
           else if lam = k then (schwarzschild M).christoffel i i k x * (schwarzschild M).christoffel k k j x
           else 0) = 0 := by
        refine Finset.sum_eq_zero fun lam hlam => ?_
        have hlk : lam ≠ k := (Finset.mem_erase.mp hlam).1
        have hlj : lam ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hlam).2).1
        rw [ite_eq_right_iff.mpr (fun h => absurd h hlj),
            ite_eq_right_iff.mpr (fun h => absurd h hlk)]
      rw [hrest, add_zero]
    have hsum2 :
        ∑ lam : Fin 4,
          (if lam = i then (schwarzschild M).christoffel i k i x * (schwarzschild M).christoffel i i j x
           else 0) =
        (schwarzschild M).christoffel i k i x * (schwarzschild M).christoffel i i j x := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum1, hsum2, (schwarzschild M).christoffel_symm hx i k i,
        (schwarzschild M).christoffel_symm hx j k j]
    clear h1 h2 hkill hkill2 hsum1 hsum2
    have h1_zero : ∀ b : Fin 4, b ≠ 1 → (schwarzschild M).christoffel 1 1 b x = 0 := by
      intro b hb
      refine schwarzschild_christoffel_eq_zero hx ?_
      match b with
      | 0 => simp [schwarzschildChristoffelSupport]
      | 1 => exact absurd rfl hb
      | 2 => simp [schwarzschildChristoffelSupport]
      | 3 => simp [schwarzschildChristoffelSupport]
    have h0_zero : ∀ b : Fin 4, b ≠ 1 → (schwarzschild M).christoffel 0 0 b x = 0 := by
      intro b hb
      refine schwarzschild_christoffel_eq_zero hx ?_
      match b with
      | 0 => simp [schwarzschildChristoffelSupport]
      | 1 => exact absurd rfl hb
      | 2 => simp [schwarzschildChristoffelSupport]
      | 3 => simp [schwarzschildChristoffelSupport]
    have h2_zero : ∀ b : Fin 4, b ≠ 1 → (schwarzschild M).christoffel 2 2 b x = 0 := by
      intro b hb
      refine schwarzschild_christoffel_eq_zero hx ?_
      match b with
      | 0 => simp [schwarzschildChristoffelSupport]
      | 1 => exact absurd rfl hb
      | 2 => simp [schwarzschildChristoffelSupport]
      | 3 => simp [schwarzschildChristoffelSupport]
    have h3_zero : (schwarzschild M).christoffel 3 3 0 x = 0 :=
      schwarzschild_christoffel_eq_zero hx (by simp [schwarzschildChristoffelSupport])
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
          rw [schwarzschild_christoffel_3_3_1 hx, schwarzschild_christoffel_3_3_2 hx,
              schwarzschild_christoffel_2_2_1 hx, h1_zero 2 (by decide)]
          ring
        | 3 => exact absurd rfl hik
      | 2 =>
        match k with
        | 0 => rw [h3_zero, h2_zero 0 (by decide)]; ring
        | 1 =>
          rw [schwarzschild_christoffel_3_3_1 hx, schwarzschild_christoffel_3_3_2 hx,
              schwarzschild_christoffel_2_2_1 hx, h1_zero 2 (by decide)]
          ring
        | 2 => exact absurd rfl hjk
        | 3 => exact absurd rfl hik
      | 3 => exact absurd rfl hij
  rw [h1, h2]
  linarith

/-- Every Riemann tensor component `R^ρ_{σμν}` vanishes on `schwarzschildDomain M` unless
`ρ ≠ σ` and `{ρ, σ} = {μ, ν}` (i.e. `(ρ = μ ∧ σ = ν) ∨ (ρ = ν ∧ σ = μ)`). -/
theorem schwarzschild_riemann_eq_zero (hx : x ∈ schwarzschildDomain M)
    {ρ σ μ ν : Fin 4}
    (h : ρ = σ ∨ μ = ν ∨ (¬(ρ = μ ∧ σ = ν) ∧ ¬(ρ = ν ∧ σ = μ))) :
    (schwarzschild M).riemann ρ σ μ ν x = 0 := by
  rcases h with rfl | rfl | ⟨h1, h2⟩
  · exact (schwarzschildDiag M).riemann_diag_first_eq_zero hx (schwarzschild_isSmooth M 2) ρ μ ν
  · exact (schwarzschildDiag M).riemann_diag_self_zero ρ σ μ x
  · by_cases hρσ : ρ = σ
    · subst hρσ
      exact (schwarzschildDiag M).riemann_diag_first_eq_zero hx (schwarzschild_isSmooth M 2) ρ μ ν
    · by_cases hμν : μ = ν
      · subst hμν
        exact (schwarzschildDiag M).riemann_diag_self_zero ρ σ μ x
      · by_cases hρμ : ρ = μ
        · subst hρμ
          have hσν : σ ≠ ν := fun h' => h1 ⟨rfl, h'⟩
          exact schwarzschild_riemann_triple_zero hx hρσ hμν hσν
        · by_cases hρν : ρ = ν
          · subst hρν
            have hσμ : σ ≠ μ := fun h' => h2 ⟨rfl, h'⟩
            rw [(schwarzschild M).riemann_antisymm_last ρ σ μ ρ x,
                schwarzschild_riemann_triple_zero hx hρσ (Ne.symm hμν) hσμ, neg_zero]
          · by_cases hσμ : σ = μ
            · subst hσμ
              rw [schwarzschild_riemann_swap_first hx σ ρ σ ν,
                  schwarzschild_riemann_triple_zero hx (Ne.symm hρσ) hμν hρν, mul_zero]
            · by_cases hσν : σ = ν
              · subst hσν
                rw [(schwarzschild M).riemann_antisymm_last ρ σ μ σ x,
                    schwarzschild_riemann_swap_first hx σ ρ σ μ,
                    schwarzschild_riemann_triple_zero hx (Ne.symm hρσ) (Ne.symm hμν) hρμ,
                    mul_zero, neg_zero]
              · exact (schwarzschildDiag M).riemann_diag_all_ne hx hρσ hρμ hρν hσμ hσν hμν

end RiemannTensor

section VacuumEquations

variable {M : ℝ} {x : Fin 4 → ℝ}

/-- The Schwarzschild metric is Ricci-flat (`R_{μν} = 0`) everywhere on `schwarzschildDomain M`. -/
theorem schwarzschild_ricci_zero (hx : x ∈ schwarzschildDomain M) (μ ν : Fin 4) :
    (schwarzschild M).ricci μ ν x = 0 := by
  change ∑ ρ : Fin 4, (schwarzschild M).riemann ρ μ ρ ν x = 0
  by_cases hμν : μ = ν
  · subst hμν
    rw [Fin.sum_univ_four]
    have hself : ∀ i : Fin 4, (schwarzschild M).riemann i i i i x = 0 :=
      fun i => (schwarzschildDiag M).riemann_diag_self_zero i i i x
    match μ with
    | 0 =>
      rw [hself 0, schwarzschild_riemann_1_0_1_0 hx, schwarzschild_riemann_2_0_2_0 hx,
          schwarzschild_riemann_3_0_3_0 hx]
      ring
    | 1 =>
      rw [schwarzschild_riemann_0_1_0_1 hx, hself 1, schwarzschild_riemann_2_1_2_1 hx,
          schwarzschild_riemann_3_1_3_1 hx]
      ring
    | 2 =>
      rw [schwarzschild_riemann_0_2_0_2 hx, schwarzschild_riemann_1_2_1_2 hx, hself 2,
          schwarzschild_riemann_3_2_3_2 hx]
      ring
    | 3 =>
      rw [schwarzschild_riemann_0_3_0_3 hx, schwarzschild_riemann_1_3_1_3 hx,
          schwarzschild_riemann_2_3_2_3 hx, hself 3]
      ring
  · refine Finset.sum_eq_zero fun ρ _ => ?_
    refine schwarzschild_riemann_eq_zero hx (Or.inr (Or.inr ⟨?_, ?_⟩))
    · intro h; exact hμν h.2
    · intro h; exact hμν (h.2.trans h.1)

/-- The Schwarzschild metric has vanishing Ricci scalar curvature (`R = 0`) on
`schwarzschildDomain M`. -/
theorem schwarzschild_scalarCurvature_zero (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).scalarCurvature x = 0 := by
  have h := (schwarzschildDiag M).scalarCurvature_diag hx
  change (schwarzschild M).scalarCurvature x =
    ∑ i : Fin 4, ((schwarzschildDiag M).diag i x)⁻¹ * (schwarzschild M).ricci i i x at h
  rw [h]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [schwarzschild_ricci_zero hx i i, mul_zero]

/-- The Schwarzschild metric satisfies the vacuum Einstein field equations (`G_{μν} = 0`) on
`schwarzschildDomain M`. -/
theorem schwarzschild_einstein_zero (hx : x ∈ schwarzschildDomain M) (μ ν : Fin 4) :
    (schwarzschild M).einstein μ ν x = 0 := by
  unfold MetricField.einstein
  rw [schwarzschild_ricci_zero hx μ ν, schwarzschild_scalarCurvature_zero hx]
  ring

end VacuumEquations

section Kretschmann

variable {M : ℝ} {x : Fin 4 → ℝ}

private theorem kretschmann_inner_sum (hx : x ∈ schwarzschildDomain M) (ρ σ : Fin 4) :
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      (schwarzschildDiag M).diag ρ x * ((schwarzschildDiag M).diag σ x)⁻¹ *
        ((schwarzschildDiag M).diag μ x)⁻¹ * ((schwarzschildDiag M).diag ν x)⁻¹ *
        (schwarzschild M).riemann ρ σ μ ν x ^ 2 =
      if ρ = σ then 0
      else 2 * ((schwarzschildDiag M).diag σ x)⁻¹ ^ 2 *
        (schwarzschild M).riemann ρ σ ρ σ x ^ 2 := by
  by_cases hρσ : ρ = σ
  · subst hρσ
    simp only [↓reduceIte]
    refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
    have h0 : (schwarzschild M).riemann ρ ρ μ ν x = 0 :=
      (schwarzschildDiag M).riemann_diag_first_eq_zero hx (schwarzschild_isSmooth M 2) ρ μ ν
    rw [h0]
    ring
  · simp only [hρσ, ↓reduceIte]
    have hρ_ne : (schwarzschildDiag M).diag ρ x ≠ 0 :=
      (schwarzschildDiag M).diag_ne_zero x hx ρ
    have hterm : ∀ μ ν : Fin 4,
        (schwarzschildDiag M).diag ρ x * ((schwarzschildDiag M).diag σ x)⁻¹ *
          ((schwarzschildDiag M).diag μ x)⁻¹ * ((schwarzschildDiag M).diag ν x)⁻¹ *
          (schwarzschild M).riemann ρ σ μ ν x ^ 2 =
        if (μ = ρ ∧ ν = σ) ∨ (μ = σ ∧ ν = ρ) then
          ((schwarzschildDiag M).diag σ x)⁻¹ ^ 2 * (schwarzschild M).riemann ρ σ ρ σ x ^ 2
        else 0 := by
      intro μ ν
      split_ifs with h
      · rcases h with ⟨hμ, hν⟩ | ⟨hμ, hν⟩
        · rw [hμ, hν]
          have hcancel : (schwarzschildDiag M).diag ρ x * ((schwarzschildDiag M).diag ρ x)⁻¹ = 1 :=
            mul_inv_cancel₀ hρ_ne
          calc
            (schwarzschildDiag M).diag ρ x * ((schwarzschildDiag M).diag σ x)⁻¹ *
                ((schwarzschildDiag M).diag ρ x)⁻¹ * ((schwarzschildDiag M).diag σ x)⁻¹ *
                (schwarzschild M).riemann ρ σ ρ σ x ^ 2
              = ((schwarzschildDiag M).diag ρ x * ((schwarzschildDiag M).diag ρ x)⁻¹) *
                  (((schwarzschildDiag M).diag σ x)⁻¹ ^ 2 *
                    (schwarzschild M).riemann ρ σ ρ σ x ^ 2) := by ring
            _ = ((schwarzschildDiag M).diag σ x)⁻¹ ^ 2 *
                  (schwarzschild M).riemann ρ σ ρ σ x ^ 2 := by rw [hcancel, one_mul]
        · rw [hμ, hν, (schwarzschild M).riemann_antisymm_last ρ σ σ ρ x, neg_sq]
          have hcancel : (schwarzschildDiag M).diag ρ x * ((schwarzschildDiag M).diag ρ x)⁻¹ = 1 :=
            mul_inv_cancel₀ hρ_ne
          calc
            (schwarzschildDiag M).diag ρ x * ((schwarzschildDiag M).diag σ x)⁻¹ *
                ((schwarzschildDiag M).diag σ x)⁻¹ * ((schwarzschildDiag M).diag ρ x)⁻¹ *
                (schwarzschild M).riemann ρ σ ρ σ x ^ 2
              = ((schwarzschildDiag M).diag ρ x * ((schwarzschildDiag M).diag ρ x)⁻¹) *
                  (((schwarzschildDiag M).diag σ x)⁻¹ ^ 2 *
                    (schwarzschild M).riemann ρ σ ρ σ x ^ 2) := by ring
            _ = ((schwarzschildDiag M).diag σ x)⁻¹ ^ 2 *
                  (schwarzschild M).riemann ρ σ ρ σ x ^ 2 := by rw [hcancel, one_mul]
      · push Not at h
        have hzero : (schwarzschild M).riemann ρ σ μ ν x = 0 := by
          refine schwarzschild_riemann_eq_zero hx (Or.inr (Or.inr ⟨?_, ?_⟩))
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
            ((schwarzschildDiag M).diag σ x)⁻¹ ^ 2 * (schwarzschild M).riemann ρ σ ρ σ x ^ 2
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun μ hμ => Finset.sum_eq_zero fun ν _ => ?_
      have hμσ : μ ≠ σ := (Finset.mem_erase.mp hμ).1
      have hμρ : μ ≠ ρ := (Finset.mem_erase.mp (Finset.mem_erase.mp hμ).2).1
      simp [hμρ, hμσ]
    have hρ_sum : ∑ ν : Fin 4,
        (if (ρ = ρ ∧ ν = σ) ∨ (ρ = σ ∧ ν = ρ) then
          ((schwarzschildDiag M).diag σ x)⁻¹ ^ 2 * (schwarzschild M).riemann ρ σ ρ σ x ^ 2
        else 0) =
        ((schwarzschildDiag M).diag σ x)⁻¹ ^ 2 * (schwarzschild M).riemann ρ σ ρ σ x ^ 2 := by
      simp [hρσ]
    have hσ_sum : ∑ ν : Fin 4,
        (if (σ = ρ ∧ ν = σ) ∨ (σ = σ ∧ ν = ρ) then
          ((schwarzschildDiag M).diag σ x)⁻¹ ^ 2 * (schwarzschild M).riemann ρ σ ρ σ x ^ 2
        else 0) =
        ((schwarzschildDiag M).diag σ x)⁻¹ ^ 2 * (schwarzschild M).riemann ρ σ ρ σ x ^ 2 := by
      simp [Ne.symm hρσ]
    rw [hrest, hρ_sum, hσ_sum]
    ring

/-- The Kretschmann scalar curvature invariant of the 4D Schwarzschild metric is
`K = 48 M² / r⁶` everywhere on `schwarzschildDomain M`. -/
theorem schwarzschild_kretschmann (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).kretschmann x = 48 * M ^ 2 / (x 1) ^ 6 := by
  have hk := (schwarzschildDiag M).kretschmann_diag hx
  change (schwarzschild M).kretschmann x =
    ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      (schwarzschildDiag M).diag ρ x * ((schwarzschildDiag M).diag σ x)⁻¹ *
        ((schwarzschildDiag M).diag μ x)⁻¹ * ((schwarzschildDiag M).diag ν x)⁻¹ *
        (schwarzschild M).riemann ρ σ μ ν x ^ 2 at hk
  rw [hk]
  simp_rw [kretschmann_inner_sum hx]
  simp only [Fin.sum_univ_four]
  simp only [↓reduceIte, show ((0 : Fin 4) = 1) = False by decide,
    show ((0 : Fin 4) = 2) = False by decide, show ((0 : Fin 4) = 3) = False by decide,
    show ((1 : Fin 4) = 0) = False by decide, show ((1 : Fin 4) = 2) = False by decide,
    show ((1 : Fin 4) = 3) = False by decide, show ((2 : Fin 4) = 0) = False by decide,
    show ((2 : Fin 4) = 1) = False by decide, show ((2 : Fin 4) = 3) = False by decide,
    show ((3 : Fin 4) = 0) = False by decide, show ((3 : Fin 4) = 1) = False by decide,
    show ((3 : Fin 4) = 2) = False by decide]
  rw [schwarzschild_riemann_0_1_0_1 hx, schwarzschild_riemann_0_2_0_2 hx,
      schwarzschild_riemann_0_3_0_3 hx, schwarzschild_riemann_1_0_1_0 hx,
      schwarzschild_riemann_1_2_1_2 hx, schwarzschild_riemann_1_3_1_3 hx,
      schwarzschild_riemann_2_0_2_0 hx, schwarzschild_riemann_2_1_2_1 hx,
      schwarzschild_riemann_2_3_2_3 hx, schwarzschild_riemann_3_0_3_0 hx,
      schwarzschild_riemann_3_1_3_1 hx, schwarzschild_riemann_3_2_3_2 hx]
  simp only [schwarzschildDiag_diag_0, schwarzschildDiag_diag_1, schwarzschildDiag_diag_2,
    schwarzschildDiag_diag_3, inv_inv]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf' : x 1 - 2 * M ≠ 0 := schwarzschild_r_sub_two_M_ne_zero hx
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  rw [schwarzschild_f_eq_div hx]
  field_simp
  ring

end Kretschmann

end PseudoRiemannian
