import PseudoRiemannian.Diagonal.Curvature
import PseudoRiemannian.Solutions.GaussBonnetSolutions

/-!
# The 4D Schwarzschild–de Sitter (Kottler) Solution

This file formalizes the 4-dimensional Schwarzschild–de Sitter (Kottler) spacetime in static
spherical coordinates `(t, r, θ, φ) = (x 0, x 1, x 2, x 3)` with mass parameter `M : ℝ` and
cosmological constant `Λ : ℝ`:

`f(r) = 1 - 2 M / r - Λ r² / 3`
`ds² = -f(r) dt² + f(r)⁻¹ dr² + r² dθ² + r² sin²(θ) dφ²`

defined on the unified open coordinate domain
`sdsDomain M Λ = {x : Fin 4 → ℝ | 0 < x 1 ∧ sdsF M Λ (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0}`,
which covers all static (`f(r) > 0`) and dynamic (`f(r) < 0`) regions simultaneously, as well as
Schwarzschild–anti-de Sitter (`Λ < 0`) and pure Schwarzschild (`Λ = 0`).

## Main results

* `sdsF`, `sdsDomain`, `sdsDiag`, `schwarzschildDeSitter`: lapse function, unified open domain,
  diagonal metric, and `MetricField 4`
* `sds_isSmooth`: smoothness of all orders on `sdsDomain M Λ`
* Explicit formulas for all 13 nonzero Christoffel symbols and vanishing of the remaining 51
* Explicit formulas for all 12 nonzero sectional Riemann components and vanishing of the rest
* `sds_ricci`: `R_{μν} = Λ g_{μν}` (Einstein manifold with cosmological constant `Λ`)
* `sds_scalarCurvature`: `R = 4 Λ`
* `sds_einstein`: `G_{μν} + Λ g_{μν} = 0`
* `sds_kretschmann`: `K = 48 M² / r⁶ + (8 / 3) Λ²`
* `sds_gaussBonnetDensity`: `𝒢 = 48 M² / r⁶ + (8 / 3) Λ²`
* `sds_zero_lambda_eq_schwarzschild`: reduction to Schwarzschild at `Λ = 0`
-/

namespace PseudoRiemannian

open scoped ContDiff

section DomainAndMetric

/-- The Schwarzschild–de Sitter metric lapse function `f(r) = 1 - 2 M / r - Λ r² / 3`. -/
noncomputable def sdsF (M Λ r : ℝ) : ℝ :=
  1 - 2 * M / r - Λ * r ^ 2 / 3

/-- Helper function `h(r) = f'(r) / 2 = M / r² - Λ r / 3`. -/
private noncomputable def sdsH (M Λ r : ℝ) : ℝ :=
  M / r ^ 2 - Λ * r / 3

/-- The unified open Schwarzschild–de Sitter coordinate domain in `(t, r, θ, φ)` coordinates:
`r > 0`, `f(r) ≠ 0`, and `sin θ ≠ 0`, covering all static and dynamic regions. -/
def sdsDomain (M Λ : ℝ) : Set (Fin 4 → ℝ) :=
  {x | 0 < x 1 ∧ sdsF M Λ (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0}

/-- The Schwarzschild–de Sitter coordinate domain is open in `Fin 4 → ℝ`. -/
theorem isOpen_sdsDomain (M Λ : ℝ) : IsOpen (sdsDomain M Λ) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rcases hx with ⟨hr, hf, hsin⟩
  have h1 : {y : Fin 4 → ℝ | 0 < y 1} ∈ nhds x :=
    (isOpen_lt continuous_const (continuous_apply (1 : Fin 4))).mem_nhds hr
  have hf_cont : ContinuousAt (fun y : Fin 4 → ℝ => sdsF M Λ (y 1)) x := by
    unfold sdsF
    exact (continuousAt_const.sub
      (continuousAt_const.div (continuous_apply (1 : Fin 4)).continuousAt hr.ne')).sub
      ((continuousAt_const.mul ((continuous_apply (1 : Fin 4)).pow 2).continuousAt).div
        continuousAt_const three_ne_zero)
  have h2 : {y : Fin 4 → ℝ | sdsF M Λ (y 1) ≠ 0} ∈ nhds x :=
    hf_cont.eventually_ne hf
  have h3 : {y : Fin 4 → ℝ | Real.sin (y 2) ≠ 0} ∈ nhds x :=
    (Real.differentiable_sin.continuous.comp (continuous_apply (2 : Fin 4))).continuousAt.eventually_ne
      hsin
  exact Filter.mem_of_superset (Filter.inter_mem h1 (Filter.inter_mem h2 h3))
    (fun _ ⟨hy1, hy2, hy3⟩ => ⟨hy1, hy2, hy3⟩)

/-- The 4D Schwarzschild–de Sitter metric as a `DiagonalMetric 4` on `sdsDomain M Λ`. -/
noncomputable def sdsDiag (M Λ : ℝ) : DiagonalMetric 4 where
  domain := sdsDomain M Λ
  isOpen_domain := isOpen_sdsDomain M Λ
  diag i x :=
    match i with
    | 0 => -sdsF M Λ (x 1)
    | 1 => (sdsF M Λ (x 1))⁻¹
    | 2 => (x 1) ^ 2
    | 3 => (x 1) ^ 2 * Real.sin (x 2) ^ 2
  diag_ne_zero x hx i := by
    rcases hx with ⟨hr, hf, hsin⟩
    fin_cases i
    · exact neg_ne_zero.mpr hf
    · exact inv_ne_zero hf
    · exact pow_ne_zero 2 hr.ne'
    · exact mul_ne_zero (pow_ne_zero 2 hr.ne') (pow_ne_zero 2 hsin)

/-- The 4D Schwarzschild–de Sitter metric as a `MetricField 4` on `sdsDomain M Λ`. -/
noncomputable def schwarzschildDeSitter (M Λ : ℝ) : MetricField 4 :=
  (sdsDiag M Λ).toMetricField

/-- The domain of `sdsDiag M Λ` is `sdsDomain M Λ`. -/
@[simp]
theorem sdsDiag_domain (M Λ : ℝ) :
    (sdsDiag M Λ).domain = sdsDomain M Λ := rfl

/-- The domain of `schwarzschildDeSitter M Λ` is `sdsDomain M Λ`. -/
@[simp]
theorem schwarzschildDeSitter_domain (M Λ : ℝ) :
    (schwarzschildDeSitter M Λ).domain = sdsDomain M Λ := rfl

/-- The `0`-th diagonal entry of `sdsDiag M Λ` is `-sdsF M Λ (x 1)`. -/
@[simp]
theorem sdsDiag_diag_0 (M Λ : ℝ) (x : Fin 4 → ℝ) :
    (sdsDiag M Λ).diag 0 x = -sdsF M Λ (x 1) := rfl

/-- The `1`-st diagonal entry of `sdsDiag M Λ` is `(sdsF M Λ (x 1))⁻¹`. -/
@[simp]
theorem sdsDiag_diag_1 (M Λ : ℝ) (x : Fin 4 → ℝ) :
    (sdsDiag M Λ).diag 1 x = (sdsF M Λ (x 1))⁻¹ := rfl

/-- The `2`-nd diagonal entry of `sdsDiag M Λ` is `(x 1) ^ 2`. -/
@[simp]
theorem sdsDiag_diag_2 (M Λ : ℝ) (x : Fin 4 → ℝ) :
    (sdsDiag M Λ).diag 2 x = (x 1) ^ 2 := rfl

/-- The `3`-rd diagonal entry of `sdsDiag M Λ` is `(x 1) ^ 2 * Real.sin (x 2) ^ 2`. -/
@[simp]
theorem sdsDiag_diag_3 (M Λ : ℝ) (x : Fin 4 → ℝ) :
    (sdsDiag M Λ).diag 3 x = (x 1) ^ 2 * Real.sin (x 2) ^ 2 := rfl

private theorem sdsDiag_diag_0_eq (M Λ : ℝ) :
    (sdsDiag M Λ).diag 0 = fun x : Fin 4 → ℝ => -sdsF M Λ (x 1) := rfl

private theorem sdsDiag_diag_1_eq (M Λ : ℝ) :
    (sdsDiag M Λ).diag 1 = fun x : Fin 4 → ℝ => (sdsF M Λ (x 1))⁻¹ := rfl

private theorem sdsDiag_diag_2_eq (M Λ : ℝ) :
    (sdsDiag M Λ).diag 2 = fun x : Fin 4 → ℝ => (x 1) ^ 2 := rfl

private theorem sdsDiag_diag_3_eq (M Λ : ℝ) :
    (sdsDiag M Λ).diag 3 = fun x : Fin 4 → ℝ => (x 1) ^ 2 * Real.sin (x 2) ^ 2 := rfl

/-- The Schwarzschild–de Sitter metric is `C^k` on `sdsDomain M Λ` for every smoothness order `k`. -/
theorem sds_isSmooth_of (M Λ : ℝ) (k : WithTop ℕ∞) :
    (schwarzschildDeSitter M Λ).IsSmooth k := by
  rw [schwarzschildDeSitter, DiagonalMetric.toMetricField_isSmooth]
  have h1 : ContDiffOn ℝ k (fun x : Fin 4 → ℝ => x 1) (sdsDomain M Λ) :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (1 : Fin 4)).contDiffOn
  have h2 : ContDiffOn ℝ k (fun x : Fin 4 → ℝ => x 2) (sdsDomain M Λ) :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (2 : Fin 4)).contDiffOn
  have hf : ContDiffOn ℝ k (fun x : Fin 4 → ℝ => sdsF M Λ (x 1)) (sdsDomain M Λ) := by
    unfold sdsF
    exact (contDiffOn_const.sub (contDiffOn_const.div h1 fun _ hx => hx.1.ne')).sub
      ((contDiffOn_const.mul (h1.pow 2)).div contDiffOn_const fun _ _ => by norm_num)
  intro i
  fin_cases i
  · exact hf.neg
  · exact hf.inv fun _ hx => hx.2.1
  · exact h1.pow 2
  · exact (h1.pow 2).mul ((Real.contDiff_sin.comp_contDiffOn h2).pow 2)

/-- The Schwarzschild–de Sitter metric is `C^2` smooth on `sdsDomain M Λ`. -/
theorem sds_isSmooth (M Λ : ℝ) :
    (schwarzschildDeSitter M Λ).IsSmooth 2 :=
  sds_isSmooth_of M Λ 2

end DomainAndMetric

section PartialDerivHelpers

private theorem sds_partialDeriv_comp_coord {n : ℕ} {φ : ℝ → ℝ} {d : ℝ}
    {x : Fin n → ℝ} (μ ν : Fin n) (hφ : HasDerivAt φ d (x ν)) :
    partialDeriv μ (fun y : Fin n → ℝ => φ (y ν)) x = if ν = μ then d else 0 := by
  rw [partialDeriv_comp_coord μ ν hφ.differentiableAt, hφ.deriv]

private theorem hasDerivAt_sdsF (M Λ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun u : ℝ => sdsF M Λ u) (2 * sdsH M Λ r) r := by
  unfold sdsF sdsH
  have h1 : HasDerivAt (fun u : ℝ => 2 * M / u) (-(2 * M / r ^ 2)) r := by
    simpa [div_eq_mul_inv, mul_neg] using (hasDerivAt_inv hr).const_mul (2 * M)
  have h2 : HasDerivAt (fun u : ℝ => Λ * u ^ 2 / 3) (2 * Λ * r / 3) r := by
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hmul := (hsq.const_mul Λ).div_const 3
    convert hmul using 1
    ring
  have htot := ((hasDerivAt_const r (1 : ℝ)).fun_sub h1).fun_sub h2
  convert htot using 1
  ring

private theorem hasDerivAt_sdsH (M Λ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun u : ℝ => sdsH M Λ u) (-(2 * M / r ^ 3 + Λ / 3)) r := by
  unfold sdsH
  have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h1 : HasDerivAt (fun u : ℝ => M / u ^ 2) (-(2 * M / r ^ 3)) r := by
    have hdiv := (hasDerivAt_const r M).fun_div hsq (pow_ne_zero 2 hr)
    convert hdiv using 1
    field_simp
    ring
  have h2 : HasDerivAt (fun u : ℝ => Λ * u / 3) (Λ / 3) r := by
    have hmul := ((hasDerivAt_id' r).const_mul Λ).div_const 3
    convert hmul using 1
    ring
  have htot := h1.fun_sub h2
  convert htot using 1
  ring

private theorem sds_partialDeriv_neg_f {M Λ : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ sdsDomain M Λ)
    (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => -sdsF M Λ (y 1)) x =
      if (1 : Fin 4) = μ then -(2 * sdsH M Λ (x 1)) else 0 :=
  sds_partialDeriv_comp_coord μ 1 (hasDerivAt_sdsF M Λ hx.1.ne').fun_neg

private theorem sds_partialDeriv_inv_f {M Λ : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ sdsDomain M Λ)
    (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => (sdsF M Λ (y 1))⁻¹) x =
      if (1 : Fin 4) = μ then -(2 * sdsH M Λ (x 1)) / sdsF M Λ (x 1) ^ 2 else 0 :=
  sds_partialDeriv_comp_coord μ 1 ((hasDerivAt_sdsF M Λ hx.1.ne').inv hx.2.1)

private theorem sds_partialDeriv_r_sq (x : Fin 4 → ℝ) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => (y 1) ^ 2) x =
      if (1 : Fin 4) = μ then 2 * x 1 else 0 := by
  have h : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x 1) (x 1) := by
    simpa using hasDerivAt_pow 2 (x 1)
  exact sds_partialDeriv_comp_coord μ 1 h

private theorem sds_partialDeriv_sin_sq (x : Fin 4 → ℝ) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x =
      if (2 : Fin 4) = μ then 2 * Real.sin (x 2) * Real.cos (x 2) else 0 := by
  have h : HasDerivAt (fun u : ℝ => Real.sin u ^ 2) (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
    simpa [mul_assoc] using (Real.hasDerivAt_sin (x 2)).fun_pow 2
  exact sds_partialDeriv_comp_coord μ 2 h

private theorem sds_partialDeriv_r_sq_sin_sq (x : Fin 4 → ℝ) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => (y 1) ^ 2 * Real.sin (y 2) ^ 2) x =
      (if (1 : Fin 4) = μ then 2 * x 1 else 0) * Real.sin (x 2) ^ 2 +
      (x 1) ^ 2 * (if (2 : Fin 4) = μ then 2 * Real.sin (x 2) * Real.cos (x 2) else 0) := by
  have h1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (y 1) ^ 2) x :=
    ((differentiable_apply (1 : Fin 4)).pow 2).differentiableAt
  have h2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x :=
    ((Real.differentiable_sin.comp (differentiable_apply (2 : Fin 4))).pow 2).differentiableAt
  rw [partialDeriv_mul μ h1 h2, sds_partialDeriv_r_sq, sds_partialDeriv_sin_sq]

private theorem sds_partialDeriv_gamma_0_0_1 {M Λ : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ sdsDomain M Λ) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => sdsH M Λ (y 1) / sdsF M Λ (y 1)) x =
      if (1 : Fin 4) = μ then
        (-(2 * M / (x 1) ^ 3 + Λ / 3) * sdsF M Λ (x 1) -
          sdsH M Λ (x 1) * (2 * sdsH M Λ (x 1))) / sdsF M Λ (x 1) ^ 2
      else 0 := by
  have hquot : HasDerivAt (fun u : ℝ => sdsH M Λ u / sdsF M Λ u)
      ((-(2 * M / (x 1) ^ 3 + Λ / 3) * sdsF M Λ (x 1) -
        sdsH M Λ (x 1) * (2 * sdsH M Λ (x 1))) / sdsF M Λ (x 1) ^ 2) (x 1) :=
    (hasDerivAt_sdsH M Λ hx.1.ne').fun_div (hasDerivAt_sdsF M Λ hx.1.ne') hx.2.1
  exact sds_partialDeriv_comp_coord μ 1 hquot

private theorem hasDerivAt_r_mul_sdsF (M Λ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun u : ℝ => u * sdsF M Λ u) (1 - Λ * r ^ 2) r := by
  have h := (hasDerivAt_id' r).fun_mul (hasDerivAt_sdsF M Λ hr)
  convert h using 1
  unfold sdsF sdsH
  field_simp
  ring

private theorem sds_partialDeriv_gamma_1_2_2 {M Λ : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ sdsDomain M Λ) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => -(y 1 * sdsF M Λ (y 1))) x =
      if (1 : Fin 4) = μ then -(1 - Λ * (x 1) ^ 2) else 0 :=
  sds_partialDeriv_comp_coord μ 1 (hasDerivAt_r_mul_sdsF M Λ hx.1.ne').fun_neg

private theorem sds_partialDeriv_gamma_1_3_3 {M Λ : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ sdsDomain M Λ) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => -(y 1 * sdsF M Λ (y 1) * Real.sin (y 2) ^ 2)) x =
      (if (1 : Fin 4) = μ then -(1 - Λ * (x 1) ^ 2) else 0) * Real.sin (x 2) ^ 2 +
      -(x 1 * sdsF M Λ (x 1)) *
        (if (2 : Fin 4) = μ then 2 * Real.sin (x 2) * Real.cos (x 2) else 0) := by
  have h1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => -(y 1 * sdsF M Λ (y 1))) x :=
    DifferentiableAt.comp x (f := fun y : Fin 4 → ℝ => y 1)
      (g := fun u : ℝ => -(u * sdsF M Λ u))
      (hasDerivAt_r_mul_sdsF M Λ hx.1.ne').fun_neg.differentiableAt
      (differentiable_apply (1 : Fin 4)).differentiableAt
  have h2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x :=
    ((Real.differentiable_sin.comp (differentiable_apply (2 : Fin 4))).pow 2).differentiableAt
  have hfun : (fun y : Fin 4 → ℝ => -(y 1 * sdsF M Λ (y 1) * Real.sin (y 2) ^ 2)) =
      (fun y : Fin 4 → ℝ => -(y 1 * sdsF M Λ (y 1)) * Real.sin (y 2) ^ 2) := by
    ext y; ring
  rw [hfun, partialDeriv_mul μ h1 h2, sds_partialDeriv_gamma_1_2_2 hx, sds_partialDeriv_sin_sq]

private theorem sds_partialDeriv_gamma_2_3_3 (x : Fin 4 → ℝ) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => -(Real.sin (y 2) * Real.cos (y 2))) x =
      if (2 : Fin 4) = μ then Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2 else 0 := by
  have h : HasDerivAt (fun u : ℝ => -(Real.sin u * Real.cos u))
      (Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2) (x 2) := by
    have hsc := (Real.hasDerivAt_sin (x 2)).fun_mul (Real.hasDerivAt_cos (x 2))
    convert hsc.fun_neg using 1
    ring
  exact sds_partialDeriv_comp_coord μ 2 h

private theorem sds_partialDeriv_inv_r {M Λ : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ sdsDomain M Λ) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => (y 1)⁻¹) x =
      if (1 : Fin 4) = μ then -((x 1) ^ 2)⁻¹ else 0 :=
  sds_partialDeriv_comp_coord μ 1 (hasDerivAt_inv hx.1.ne')

private theorem sds_partialDeriv_cot_theta {M Λ : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ sdsDomain M Λ) (μ : Fin 4) :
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
  exact sds_partialDeriv_comp_coord μ 2 h

end PartialDerivHelpers

section ChristoffelSymbols

variable {M Λ : ℝ} {x : Fin 4 → ℝ}

private theorem sds_christoffel_0_0_1_h (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 0 0 1 x = sdsH M Λ (x 1) / sdsF M Λ (x 1) := by
  rw [schwarzschildDeSitter, (sdsDiag M Λ).christoffel_diag_first_eq hx (by decide),
      sdsDiag_diag_0_eq, sds_partialDeriv_neg_f hx 1]
  have hf : sdsF M Λ (x 1) ≠ 0 := hx.2.1
  simp only [↓reduceIte]
  field_simp

/-- Nonzero Christoffel symbol `Γ^0_{01} = (M / r² - Λ r / 3) / f(r)`. -/
theorem sds_christoffel_0_0_1 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 0 0 1 x =
      (M / (x 1) ^ 2 - Λ * x 1 / 3) / sdsF M Λ (x 1) :=
  sds_christoffel_0_0_1_h hx

/-- Nonzero Christoffel symbol `Γ^0_{10} = (M / r² - Λ r / 3) / f(r)`. -/
theorem sds_christoffel_0_1_0 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 0 1 0 x =
      (M / (x 1) ^ 2 - Λ * x 1 / 3) / sdsF M Λ (x 1) := by
  rw [(schwarzschildDeSitter M Λ).christoffel_symm hx 0 1 0]
  exact sds_christoffel_0_0_1 hx

/-- Nonzero Christoffel symbol `Γ^1_{00} = f(r) (M / r² - Λ r / 3)`. -/
theorem sds_christoffel_1_0_0 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 1 0 0 x =
      sdsF M Λ (x 1) * (M / (x 1) ^ 2 - Λ * x 1 / 3) := by
  rw [schwarzschildDeSitter, (sdsDiag M Λ).christoffel_diag_lower_eq hx (by decide),
      sdsDiag_diag_1, sdsDiag_diag_0_eq, inv_inv, sds_partialDeriv_neg_f hx 1]
  simp only [↓reduceIte, sdsH]
  ring

private theorem sds_christoffel_1_1_1_h (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 1 1 1 x = -(sdsH M Λ (x 1) / sdsF M Λ (x 1)) := by
  rw [schwarzschildDeSitter, (sdsDiag M Λ).christoffel_diag_eq hx 1,
      sdsDiag_diag_1_eq, inv_inv, sds_partialDeriv_inv_f hx 1]
  have hf : sdsF M Λ (x 1) ≠ 0 := hx.2.1
  simp only [↓reduceIte]
  field_simp

/-- Nonzero Christoffel symbol `Γ^1_{11} = -(M / r² - Λ r / 3) / f(r)`. -/
theorem sds_christoffel_1_1_1 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 1 1 1 x =
      -((M / (x 1) ^ 2 - Λ * x 1 / 3) / sdsF M Λ (x 1)) :=
  sds_christoffel_1_1_1_h hx

/-- Nonzero Christoffel symbol `Γ^1_{22} = -r f(r)`. -/
theorem sds_christoffel_1_2_2 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 1 2 2 x = -(x 1 * sdsF M Λ (x 1)) := by
  rw [schwarzschildDeSitter, (sdsDiag M Λ).christoffel_diag_lower_eq hx (by decide),
      sdsDiag_diag_1, sdsDiag_diag_2_eq, inv_inv, sds_partialDeriv_r_sq x 1]
  simp only [↓reduceIte]
  ring

/-- Nonzero Christoffel symbol `Γ^1_{33} = -r f(r) sin² θ`. -/
theorem sds_christoffel_1_3_3 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 1 3 3 x =
      -(x 1 * sdsF M Λ (x 1) * Real.sin (x 2) ^ 2) := by
  rw [schwarzschildDeSitter, (sdsDiag M Λ).christoffel_diag_lower_eq hx (by decide),
      sdsDiag_diag_1, sdsDiag_diag_3_eq, inv_inv, sds_partialDeriv_r_sq_sin_sq x 1]
  simp only [↓reduceIte, show ((2 : Fin 4) = 1) = False by decide, mul_zero, add_zero]
  ring

/-- Nonzero Christoffel symbol `Γ^2_{12} = 1 / r`. -/
theorem sds_christoffel_2_1_2 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 2 1 2 x = (x 1)⁻¹ := by
  rw [schwarzschildDeSitter, (sdsDiag M Λ).christoffel_diag_second_eq hx (by decide),
      sdsDiag_diag_2_eq, sds_partialDeriv_r_sq x 1]
  have hr : x 1 ≠ 0 := hx.1.ne'
  simp only [↓reduceIte]
  field_simp

/-- Nonzero Christoffel symbol `Γ^2_{21} = 1 / r`. -/
theorem sds_christoffel_2_2_1 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 2 2 1 x = (x 1)⁻¹ := by
  rw [(schwarzschildDeSitter M Λ).christoffel_symm hx 2 2 1]
  exact sds_christoffel_2_1_2 hx

/-- Nonzero Christoffel symbol `Γ^2_{33} = -sin θ cos θ`. -/
theorem sds_christoffel_2_3_3 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 2 3 3 x = -(Real.sin (x 2) * Real.cos (x 2)) := by
  rw [schwarzschildDeSitter, (sdsDiag M Λ).christoffel_diag_lower_eq hx (by decide),
      sdsDiag_diag_2, sdsDiag_diag_3_eq, sds_partialDeriv_r_sq_sin_sq x 2]
  have hr : x 1 ≠ 0 := hx.1.ne'
  simp only [show ((1 : Fin 4) = 2) = False by decide, ↓reduceIte, zero_mul, zero_add]
  field_simp

/-- Nonzero Christoffel symbol `Γ^3_{13} = 1 / r`. -/
theorem sds_christoffel_3_1_3 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 3 1 3 x = (x 1)⁻¹ := by
  rw [schwarzschildDeSitter, (sdsDiag M Λ).christoffel_diag_second_eq hx (by decide),
      sdsDiag_diag_3_eq, sds_partialDeriv_r_sq_sin_sq x 1]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  simp only [↓reduceIte, show ((2 : Fin 4) = 1) = False by decide, mul_zero, add_zero]
  field_simp

/-- Nonzero Christoffel symbol `Γ^3_{31} = 1 / r`. -/
theorem sds_christoffel_3_3_1 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 3 3 1 x = (x 1)⁻¹ := by
  rw [(schwarzschildDeSitter M Λ).christoffel_symm hx 3 3 1]
  exact sds_christoffel_3_1_3 hx

/-- Nonzero Christoffel symbol `Γ^3_{23} = cos θ / sin θ`. -/
theorem sds_christoffel_3_2_3 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 3 2 3 x = Real.cos (x 2) / Real.sin (x 2) := by
  rw [schwarzschildDeSitter, (sdsDiag M Λ).christoffel_diag_second_eq hx (by decide),
      sdsDiag_diag_3_eq, sds_partialDeriv_r_sq_sin_sq x 2]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  simp only [show ((1 : Fin 4) = 2) = False by decide, ↓reduceIte, zero_mul, zero_add]
  field_simp

/-- Nonzero Christoffel symbol `Γ^3_{32} = cos θ / sin θ`. -/
theorem sds_christoffel_3_3_2 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 3 3 2 x = Real.cos (x 2) / Real.sin (x 2) := by
  rw [(schwarzschildDeSitter M Λ).christoffel_symm hx 3 3 2]
  exact sds_christoffel_3_2_3 hx

private theorem sds_partialDeriv_diag_0 (hx : x ∈ sdsDomain M Λ)
    {μ : Fin 4} (hμ : μ ≠ 1) :
    partialDeriv μ ((sdsDiag M Λ).diag 0) x = 0 := by
  rw [sdsDiag_diag_0_eq, sds_partialDeriv_neg_f hx μ]
  simp [hμ.symm]

private theorem sds_partialDeriv_diag_1 (hx : x ∈ sdsDomain M Λ)
    {μ : Fin 4} (hμ : μ ≠ 1) :
    partialDeriv μ ((sdsDiag M Λ).diag 1) x = 0 := by
  rw [sdsDiag_diag_1_eq, sds_partialDeriv_inv_f hx μ]
  simp [hμ.symm]

private theorem sds_partialDeriv_diag_2 {μ : Fin 4} (hμ : μ ≠ 1) :
    partialDeriv μ ((sdsDiag M Λ).diag 2) x = 0 := by
  rw [sdsDiag_diag_2_eq, sds_partialDeriv_r_sq x μ]
  simp [hμ.symm]

private theorem sds_partialDeriv_diag_3 {μ : Fin 4} (h1 : μ ≠ 1) (h2 : μ ≠ 2) :
    partialDeriv μ ((sdsDiag M Λ).diag 3) x = 0 := by
  rw [sdsDiag_diag_3_eq, sds_partialDeriv_r_sq_sin_sq x μ]
  simp [h1.symm, h2.symm]

/-- Predicate identifying the 13 index triples `(i, j, k)` where the Schwarzschild–de Sitter
Christoffel symbol `Γ^i_{jk}` is generically nonzero. -/
def sdsChristoffelSupport (i j k : Fin 4) : Prop :=
  (i = 0 ∧ ((j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0))) ∨
  (i = 1 ∧ ((j = 0 ∧ k = 0) ∨ (j = 1 ∧ k = 1) ∨ (j = 2 ∧ k = 2) ∨ (j = 3 ∧ k = 3))) ∨
  (i = 2 ∧ ((j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1) ∨ (j = 3 ∧ k = 3))) ∨
  (i = 3 ∧ ((j = 1 ∧ k = 3) ∨ (j = 3 ∧ k = 1) ∨ (j = 2 ∧ k = 3) ∨ (j = 3 ∧ k = 2)))

/-- All Schwarzschild–de Sitter Christoffel symbols outside `sdsChristoffelSupport` vanish on
`sdsDomain M Λ`. -/
theorem sds_christoffel_eq_zero (hx : x ∈ sdsDomain M Λ)
    {i j k : Fin 4} (h : ¬sdsChristoffelSupport i j k) :
    (schwarzschildDeSitter M Λ).christoffel i j k x = 0 := by
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik
      rw [schwarzschildDeSitter, (sdsDiag M Λ).christoffel_diag_eq hx i]
      match i with
      | 0 => rw [sds_partialDeriv_diag_0 hx (by decide)]; ring
      | 1 => exact absurd (by simp [sdsChristoffelSupport]) h
      | 2 => rw [sds_partialDeriv_diag_2 (by decide)]; ring
      | 3 => rw [sds_partialDeriv_diag_3 (by decide) (by decide)]; ring
    · rw [schwarzschildDeSitter, (sdsDiag M Λ).christoffel_diag_first_eq hx hik]
      fin_cases i <;> fin_cases k <;>
        simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at h hik ⊢ <;>
        first
        | exact absurd trivial hik
        | (exfalso; simp [sdsChristoffelSupport] at h; done)
        | (rw [sds_partialDeriv_diag_0 hx (by decide)]; ring)
        | (rw [sds_partialDeriv_diag_1 hx (by decide)]; ring)
        | (rw [sds_partialDeriv_diag_2 (by decide)]; ring)
        | (rw [sds_partialDeriv_diag_3 (by decide) (by decide)]; ring)
  · by_cases hik : i = k
    · subst hik
      rw [schwarzschildDeSitter, (sdsDiag M Λ).christoffel_diag_second_eq hx hij]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at h hij ⊢ <;>
        first
        | exact absurd trivial hij
        | (exfalso; simp [sdsChristoffelSupport] at h; done)
        | (rw [sds_partialDeriv_diag_0 hx (by decide)]; ring)
        | (rw [sds_partialDeriv_diag_1 hx (by decide)]; ring)
        | (rw [sds_partialDeriv_diag_2 (by decide)]; ring)
        | (rw [sds_partialDeriv_diag_3 (by decide) (by decide)]; ring)
    · by_cases hjk : j = k
      · subst hjk
        rw [schwarzschildDeSitter, (sdsDiag M Λ).christoffel_diag_lower_eq hx hij]
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at h hij ⊢ <;>
          first
          | exact absurd trivial hij
          | (exfalso; simp [sdsChristoffelSupport] at h; done)
          | (rw [sds_partialDeriv_diag_0 hx (by decide)]; ring)
          | (rw [sds_partialDeriv_diag_1 hx (by decide)]; ring)
          | (rw [sds_partialDeriv_diag_2 (by decide)]; ring)
          | (rw [sds_partialDeriv_diag_3 (by decide) (by decide)]; ring)
      · exact (sdsDiag M Λ).christoffel_diag_all_ne hx hij hik hjk

end ChristoffelSymbols

section RiemannTensor

variable {M Λ : ℝ} {x : Fin 4 → ℝ}

private theorem sds_partialDeriv_christoffel_zero (hx : x ∈ sdsDomain M Λ)
    (μ : Fin 4) {i j k : Fin 4} (h : ¬sdsChristoffelSupport i j k) :
    partialDeriv μ ((schwarzschildDeSitter M Λ).christoffel i j k) x = 0 := by
  rw [partialDeriv_congr_on μ (isOpen_sdsDomain M Λ) hx
    (fun _ hy => sds_christoffel_eq_zero hy h)]
  exact partialDeriv_const μ 0 x

private theorem sds_riemann_pair (hx : x ∈ sdsDomain M Λ)
    {i j : Fin 4} (hij : i ≠ j) :
    (schwarzschildDeSitter M Λ).riemann i j i j x =
      partialDeriv i ((schwarzschildDeSitter M Λ).christoffel i j j) x -
      partialDeriv j ((schwarzschildDeSitter M Λ).christoffel i i j) x +
      (∑ lam : Fin 4,
        (schwarzschildDeSitter M Λ).christoffel i i lam x *
          (schwarzschildDeSitter M Λ).christoffel lam j j x) -
      ((schwarzschildDeSitter M Λ).christoffel i i j x ^ 2 +
       (schwarzschildDeSitter M Λ).christoffel i j j x *
         (schwarzschildDeSitter M Λ).christoffel j i j x) :=
  (sdsDiag M Λ).riemann_diag_pair hx hij

/-- Nonzero Riemann component `R^0_{101} = (2 M / r³ + Λ / 3) / f(r)`. -/
theorem sds_riemann_0_1_0_1 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).riemann 0 1 0 1 x =
      (2 * M / (x 1) ^ 3 + Λ / 3) / sdsF M Λ (x 1) := by
  rw [sds_riemann_pair hx (by decide), Fin.sum_univ_four]
  rw [sds_partialDeriv_christoffel_zero hx 0 (by simp [sdsChristoffelSupport])]
  rw [partialDeriv_congr_on 1 (isOpen_sdsDomain M Λ) hx
    (fun _ hy => sds_christoffel_0_0_1_h hy)]
  rw [sds_partialDeriv_gamma_0_0_1 hx 1]
  rw [sds_christoffel_eq_zero hx (i := 0) (j := 0) (k := 0) (by simp [sdsChristoffelSupport]),
      sds_christoffel_0_0_1_h hx,
      sds_christoffel_1_1_1_h hx,
      sds_christoffel_eq_zero hx (i := 0) (j := 0) (k := 2) (by simp [sdsChristoffelSupport]),
      sds_christoffel_eq_zero hx (i := 0) (j := 0) (k := 3) (by simp [sdsChristoffelSupport]),
      sds_christoffel_eq_zero hx (i := 0) (j := 1) (k := 1) (by simp [sdsChristoffelSupport])]
  have hf : sdsF M Λ (x 1) ≠ 0 := hx.2.1
  simp only [↓reduceIte, zero_mul, add_zero, zero_add]
  field_simp [hf]
  ring

/-- Nonzero Riemann component `R^0_{202} = -M / r + Λ r² / 3`. -/
theorem sds_riemann_0_2_0_2 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).riemann 0 2 0 2 x =
      -M / x 1 + Λ * (x 1) ^ 2 / 3 := by
  rw [sds_riemann_pair hx (by decide), Fin.sum_univ_four]
  rw [sds_partialDeriv_christoffel_zero hx 0 (by simp [sdsChristoffelSupport]),
      sds_partialDeriv_christoffel_zero hx 2 (by simp [sdsChristoffelSupport])]
  rw [sds_christoffel_eq_zero hx (i := 0) (j := 0) (k := 0) (by simp [sdsChristoffelSupport]),
      sds_christoffel_0_0_1_h hx,
      sds_christoffel_1_2_2 hx,
      sds_christoffel_eq_zero hx (i := 0) (j := 0) (k := 2) (by simp [sdsChristoffelSupport]),
      sds_christoffel_eq_zero hx (i := 0) (j := 0) (k := 3) (by simp [sdsChristoffelSupport]),
      sds_christoffel_eq_zero hx (i := 0) (j := 2) (k := 2) (by simp [sdsChristoffelSupport])]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : sdsF M Λ (x 1) ≠ 0 := hx.2.1
  simp only [sdsH, zero_mul, add_zero, zero_add, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  field_simp [hr, hf]
  ring

/-- Nonzero Riemann component `R^0_{303} = (-M / r + Λ r² / 3) sin² θ`. -/
theorem sds_riemann_0_3_0_3 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).riemann 0 3 0 3 x =
      (-M / x 1 + Λ * (x 1) ^ 2 / 3) * Real.sin (x 2) ^ 2 := by
  rw [sds_riemann_pair hx (by decide), Fin.sum_univ_four]
  rw [sds_partialDeriv_christoffel_zero hx 0 (by simp [sdsChristoffelSupport]),
      sds_partialDeriv_christoffel_zero hx 3 (by simp [sdsChristoffelSupport])]
  rw [sds_christoffel_eq_zero hx (i := 0) (j := 0) (k := 0) (by simp [sdsChristoffelSupport]),
      sds_christoffel_0_0_1_h hx,
      sds_christoffel_1_3_3 hx,
      sds_christoffel_eq_zero hx (i := 0) (j := 0) (k := 2) (by simp [sdsChristoffelSupport]),
      sds_christoffel_eq_zero hx (i := 0) (j := 0) (k := 3) (by simp [sdsChristoffelSupport]),
      sds_christoffel_eq_zero hx (i := 0) (j := 3) (k := 3) (by simp [sdsChristoffelSupport])]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : sdsF M Λ (x 1) ≠ 0 := hx.2.1
  simp only [sdsH, zero_mul, add_zero, zero_add, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  field_simp [hr, hf]
  ring

/-- Nonzero Riemann component `R^1_{212} = -M / r + Λ r² / 3`. -/
theorem sds_riemann_1_2_1_2 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).riemann 1 2 1 2 x =
      -M / x 1 + Λ * (x 1) ^ 2 / 3 := by
  rw [sds_riemann_pair hx (by decide), Fin.sum_univ_four]
  rw [partialDeriv_congr_on 1 (isOpen_sdsDomain M Λ) hx
    (fun _ hy => sds_christoffel_1_2_2 hy)]
  rw [sds_partialDeriv_gamma_1_2_2 hx 1]
  rw [sds_partialDeriv_christoffel_zero hx 2 (by simp [sdsChristoffelSupport])]
  rw [sds_christoffel_eq_zero hx (i := 1) (j := 1) (k := 0) (by simp [sdsChristoffelSupport]),
      sds_christoffel_1_1_1_h hx,
      sds_christoffel_1_2_2 hx,
      sds_christoffel_eq_zero hx (i := 1) (j := 1) (k := 2) (by simp [sdsChristoffelSupport]),
      sds_christoffel_eq_zero hx (i := 1) (j := 1) (k := 3) (by simp [sdsChristoffelSupport]),
      sds_christoffel_2_1_2 hx]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : sdsF M Λ (x 1) ≠ 0 := hx.2.1
  have hcancel :
      -(sdsH M Λ (x 1) / sdsF M Λ (x 1)) * -(x 1 * sdsF M Λ (x 1)) = x 1 * sdsH M Λ (x 1) := by
    field_simp [hf]
  simp only [↓reduceIte, zero_mul, add_zero, zero_add]
  rw [hcancel]
  unfold sdsF sdsH
  field_simp [hr]
  ring

/-- Nonzero Riemann component `R^1_{313} = (-M / r + Λ r² / 3) sin² θ`. -/
theorem sds_riemann_1_3_1_3 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).riemann 1 3 1 3 x =
      (-M / x 1 + Λ * (x 1) ^ 2 / 3) * Real.sin (x 2) ^ 2 := by
  rw [sds_riemann_pair hx (by decide), Fin.sum_univ_four]
  rw [partialDeriv_congr_on 1 (isOpen_sdsDomain M Λ) hx
    (fun _ hy => sds_christoffel_1_3_3 hy)]
  rw [sds_partialDeriv_gamma_1_3_3 hx 1]
  rw [sds_partialDeriv_christoffel_zero hx 3 (by simp [sdsChristoffelSupport])]
  rw [sds_christoffel_eq_zero hx (i := 1) (j := 1) (k := 0) (by simp [sdsChristoffelSupport]),
      sds_christoffel_1_1_1_h hx,
      sds_christoffel_1_3_3 hx,
      sds_christoffel_eq_zero hx (i := 1) (j := 1) (k := 2) (by simp [sdsChristoffelSupport]),
      sds_christoffel_eq_zero hx (i := 1) (j := 1) (k := 3) (by simp [sdsChristoffelSupport]),
      sds_christoffel_3_1_3 hx]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : sdsF M Λ (x 1) ≠ 0 := hx.2.1
  have hcancel :
      -(sdsH M Λ (x 1) / sdsF M Λ (x 1)) * -(x 1 * sdsF M Λ (x 1) * Real.sin (x 2) ^ 2) =
        x 1 * sdsH M Λ (x 1) * Real.sin (x 2) ^ 2 := by
    field_simp [hf]
  simp only [↓reduceIte, show ((2 : Fin 4) = 1) = False by decide, mul_zero, zero_mul, add_zero,
    zero_add]
  rw [hcancel]
  unfold sdsF sdsH
  field_simp [hr]
  ring

/-- Nonzero Riemann component `R^2_{323} = (2 M / r + Λ r² / 3) sin² θ`. -/
theorem sds_riemann_2_3_2_3 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).riemann 2 3 2 3 x =
      (2 * M / x 1 + Λ * (x 1) ^ 2 / 3) * Real.sin (x 2) ^ 2 := by
  rw [sds_riemann_pair hx (by decide), Fin.sum_univ_four]
  rw [partialDeriv_congr_on 2 (isOpen_sdsDomain M Λ) hx
    (fun _ hy => sds_christoffel_2_3_3 hy)]
  rw [sds_partialDeriv_gamma_2_3_3 x 2]
  rw [sds_partialDeriv_christoffel_zero hx 3 (by simp [sdsChristoffelSupport])]
  rw [sds_christoffel_eq_zero hx (i := 2) (j := 2) (k := 0) (by simp [sdsChristoffelSupport]),
      sds_christoffel_2_2_1 hx,
      sds_christoffel_1_3_3 hx,
      sds_christoffel_eq_zero hx (i := 2) (j := 2) (k := 2) (by simp [sdsChristoffelSupport]),
      sds_christoffel_eq_zero hx (i := 2) (j := 2) (k := 3) (by simp [sdsChristoffelSupport]),
      sds_christoffel_2_3_3 hx,
      sds_christoffel_3_2_3 hx]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  simp only [↓reduceIte, zero_mul, add_zero, zero_add, sdsF]
  field_simp [hr, hsin]
  ring

private theorem sds_riemann_swap_first (hx : x ∈ sdsDomain M Λ)
    (α σ μ ν : Fin 4) :
    (schwarzschildDeSitter M Λ).riemann σ α μ ν x =
      -((sdsDiag M Λ).diag α x * ((sdsDiag M Λ).diag σ x)⁻¹) *
        (schwarzschildDeSitter M Λ).riemann α σ μ ν x :=
  (sdsDiag M Λ).riemann_diag_swap_first hx (sds_isSmooth M Λ) α σ μ ν

private theorem sds_riemann_swap_pair (hx : x ∈ sdsDomain M Λ) (i j : Fin 4) :
    (schwarzschildDeSitter M Λ).riemann j i j i x =
      (sdsDiag M Λ).diag i x * ((sdsDiag M Λ).diag j x)⁻¹ *
        (schwarzschildDeSitter M Λ).riemann i j i j x := by
  rw [(schwarzschildDeSitter M Λ).riemann_antisymm_last j i j i x,
      sds_riemann_swap_first hx i j i j]
  ring

/-- Nonzero Riemann component `R^1_{010} = -f(r) (2 M / r³ + Λ / 3)`. -/
theorem sds_riemann_1_0_1_0 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).riemann 1 0 1 0 x =
      -sdsF M Λ (x 1) * (2 * M / (x 1) ^ 3 + Λ / 3) := by
  rw [sds_riemann_swap_pair hx 0 1, sds_riemann_0_1_0_1 hx]
  simp only [sdsDiag_diag_0, sdsDiag_diag_1, inv_inv]
  have hf : sdsF M Λ (x 1) ≠ 0 := hx.2.1
  field_simp [hf]

/-- Nonzero Riemann component `R^2_{020} = f(r) (M / r³ - Λ / 3)`. -/
theorem sds_riemann_2_0_2_0 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).riemann 2 0 2 0 x =
      sdsF M Λ (x 1) * (M / (x 1) ^ 3 - Λ / 3) := by
  rw [sds_riemann_swap_pair hx 0 2, sds_riemann_0_2_0_2 hx]
  simp only [sdsDiag_diag_0, sdsDiag_diag_2]
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]
  ring

/-- Nonzero Riemann component `R^3_{030} = f(r) (M / r³ - Λ / 3)`. -/
theorem sds_riemann_3_0_3_0 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).riemann 3 0 3 0 x =
      sdsF M Λ (x 1) * (M / (x 1) ^ 3 - Λ / 3) := by
  rw [sds_riemann_swap_pair hx 0 3, sds_riemann_0_3_0_3 hx]
  simp only [sdsDiag_diag_0, sdsDiag_diag_3]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  field_simp [hr, hsin]
  ring

/-- Nonzero Riemann component `R^2_{121} = (-M / r³ + Λ / 3) / f(r)`. -/
theorem sds_riemann_2_1_2_1 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).riemann 2 1 2 1 x =
      (-M / (x 1) ^ 3 + Λ / 3) / sdsF M Λ (x 1) := by
  rw [sds_riemann_swap_pair hx 1 2, sds_riemann_1_2_1_2 hx]
  simp only [sdsDiag_diag_1, sdsDiag_diag_2]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : sdsF M Λ (x 1) ≠ 0 := hx.2.1
  field_simp [hr, hf]

/-- Nonzero Riemann component `R^3_{131} = (-M / r³ + Λ / 3) / f(r)`. -/
theorem sds_riemann_3_1_3_1 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).riemann 3 1 3 1 x =
      (-M / (x 1) ^ 3 + Λ / 3) / sdsF M Λ (x 1) := by
  rw [sds_riemann_swap_pair hx 1 3, sds_riemann_1_3_1_3 hx]
  simp only [sdsDiag_diag_1, sdsDiag_diag_3]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : sdsF M Λ (x 1) ≠ 0 := hx.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  field_simp [hr, hf, hsin]

/-- Nonzero Riemann component `R^3_{232} = 2 M / r + Λ r² / 3`. -/
theorem sds_riemann_3_2_3_2 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).riemann 3 2 3 2 x =
      2 * M / x 1 + Λ * (x 1) ^ 2 / 3 := by
  rw [sds_riemann_swap_pair hx 2 3, sds_riemann_2_3_2_3 hx]
  simp only [sdsDiag_diag_2, sdsDiag_diag_3]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  field_simp [hr, hsin]

private theorem sds_riemann_triple_zero (hx : x ∈ sdsDomain M Λ)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (schwarzschildDeSitter M Λ).riemann i j i k x = 0 := by
  unfold MetricField.riemann
  have h1 : partialDeriv i ((schwarzschildDeSitter M Λ).christoffel i k j) x = 0 := by
    have hall : ∀ y ∈ sdsDomain M Λ, (schwarzschildDeSitter M Λ).christoffel i k j y = 0 :=
      fun _ hy => (sdsDiag M Λ).christoffel_diag_all_ne hy hik hij hjk.symm
    rw [partialDeriv_congr_on i (isOpen_sdsDomain M Λ) hx hall]
    exact partialDeriv_const i 0 x
  have h2 : partialDeriv k ((schwarzschildDeSitter M Λ).christoffel i i j) x = 0 := by
    by_cases hsup : sdsChristoffelSupport i i j
    · rcases hsup with ⟨rfl, ⟨_, rfl⟩ | ⟨h01, _⟩⟩ | ⟨rfl, ⟨h10, _⟩ | ⟨_, rfl⟩ | ⟨h12, _⟩ | ⟨h13, _⟩⟩ |
        ⟨rfl, ⟨h21, _⟩ | ⟨_, rfl⟩ | ⟨h23, _⟩⟩ | ⟨rfl, ⟨h31, _⟩ | ⟨_, rfl⟩ | ⟨h32, _⟩ | ⟨_, rfl⟩⟩
      · rw [partialDeriv_congr_on k (isOpen_sdsDomain M Λ) hx
          (fun _ hy => sds_christoffel_0_0_1_h hy), sds_partialDeriv_gamma_0_0_1 hx k]
        exact ite_eq_right_iff.mpr fun h => absurd h hjk
      · exact absurd h01 (by decide)
      · exact absurd h10 (by decide)
      · exact absurd rfl hij
      · exact absurd h12 (by decide)
      · exact absurd h13 (by decide)
      · exact absurd h21 (by decide)
      · rw [partialDeriv_congr_on k (isOpen_sdsDomain M Λ) hx
          (fun _ hy => sds_christoffel_2_2_1 hy), sds_partialDeriv_inv_r hx k]
        exact ite_eq_right_iff.mpr fun h => absurd h hjk
      · exact absurd h23 (by decide)
      · exact absurd h31 (by decide)
      · rw [partialDeriv_congr_on k (isOpen_sdsDomain M Λ) hx
          (fun _ hy => sds_christoffel_3_3_1 hy), sds_partialDeriv_inv_r hx k]
        exact ite_eq_right_iff.mpr fun h => absurd h hjk
      · exact absurd h32 (by decide)
      · rw [partialDeriv_congr_on k (isOpen_sdsDomain M Λ) hx
          (fun _ hy => sds_christoffel_3_3_2 hy), sds_partialDeriv_cot_theta hx k]
        exact ite_eq_right_iff.mpr fun h => absurd h hjk
    · exact sds_partialDeriv_christoffel_zero hx k hsup
  have hsum :
      ∑ lam : Fin 4, (schwarzschildDeSitter M Λ).christoffel i i lam x *
          (schwarzschildDeSitter M Λ).christoffel lam k j x -
      ∑ lam : Fin 4, (schwarzschildDeSitter M Λ).christoffel i k lam x *
          (schwarzschildDeSitter M Λ).christoffel lam i j x = 0 := by
    have hkill : ∀ lam : Fin 4,
        (schwarzschildDeSitter M Λ).christoffel i i lam x *
            (schwarzschildDeSitter M Λ).christoffel lam k j x =
          if lam = j then
            (schwarzschildDeSitter M Λ).christoffel i i j x *
              (schwarzschildDeSitter M Λ).christoffel j k j x
          else if lam = k then
            (schwarzschildDeSitter M Λ).christoffel i i k x *
              (schwarzschildDeSitter M Λ).christoffel k k j x
          else 0 := by
      intro lam
      split_ifs with hlj hlk
      · rw [hlj]
      · rw [hlk]
      · have h0 : (schwarzschildDeSitter M Λ).christoffel lam k j x = 0 :=
          (sdsDiag M Λ).christoffel_diag_all_ne hx hlk hlj hjk.symm
        rw [h0, mul_zero]
    have hkill2 : ∀ lam : Fin 4,
        (schwarzschildDeSitter M Λ).christoffel i k lam x *
            (schwarzschildDeSitter M Λ).christoffel lam i j x =
          if lam = i then
            (schwarzschildDeSitter M Λ).christoffel i k i x *
              (schwarzschildDeSitter M Λ).christoffel i i j x
          else 0 := by
      intro lam
      split_ifs with hli
      · rw [hli]
      · by_cases hlk : lam = k
        · rw [hlk]
          have h0 : (schwarzschildDeSitter M Λ).christoffel k i j x = 0 :=
            (sdsDiag M Λ).christoffel_diag_all_ne hx hik.symm hjk.symm hij
          rw [h0, mul_zero]
        · have h0 : (schwarzschildDeSitter M Λ).christoffel i k lam x = 0 :=
            (sdsDiag M Λ).christoffel_diag_all_ne hx hik (Ne.symm hli) (Ne.symm hlk)
          rw [h0, zero_mul]
    rw [Finset.sum_congr rfl (fun lam _ => hkill lam),
        Finset.sum_congr rfl (fun lam _ => hkill2 lam)]
    have hsum1 :
        ∑ lam : Fin 4,
          (if lam = j then
            (schwarzschildDeSitter M Λ).christoffel i i j x *
              (schwarzschildDeSitter M Λ).christoffel j k j x
           else if lam = k then
            (schwarzschildDeSitter M Λ).christoffel i i k x *
              (schwarzschildDeSitter M Λ).christoffel k k j x
           else 0) =
        (schwarzschildDeSitter M Λ).christoffel i i j x *
          (schwarzschildDeSitter M Λ).christoffel j k j x +
        (schwarzschildDeSitter M Λ).christoffel i i k x *
          (schwarzschildDeSitter M Λ).christoffel k k j x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      have hk_mem : k ∈ (Finset.univ : Finset (Fin 4)).erase j :=
        Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
      rw [← Finset.add_sum_erase _ _ hk_mem]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hjk.symm),
          ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      have hrest : ∑ lam ∈ ((Finset.univ : Finset (Fin 4)).erase j).erase k,
          (if lam = j then
            (schwarzschildDeSitter M Λ).christoffel i i j x *
              (schwarzschildDeSitter M Λ).christoffel j k j x
           else if lam = k then
            (schwarzschildDeSitter M Λ).christoffel i i k x *
              (schwarzschildDeSitter M Λ).christoffel k k j x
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
            (schwarzschildDeSitter M Λ).christoffel i k i x *
              (schwarzschildDeSitter M Λ).christoffel i i j x
           else 0) =
        (schwarzschildDeSitter M Λ).christoffel i k i x *
          (schwarzschildDeSitter M Λ).christoffel i i j x := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum1, hsum2, (schwarzschildDeSitter M Λ).christoffel_symm hx i k i,
        (schwarzschildDeSitter M Λ).christoffel_symm hx j k j]
    clear h1 h2 hkill hkill2 hsum1 hsum2
    have h1_zero : ∀ b : Fin 4, b ≠ 1 → (schwarzschildDeSitter M Λ).christoffel 1 1 b x = 0 := by
      intro b hb
      refine sds_christoffel_eq_zero hx ?_
      match b with
      | 0 => simp [sdsChristoffelSupport]
      | 1 => exact absurd rfl hb
      | 2 => simp [sdsChristoffelSupport]
      | 3 => simp [sdsChristoffelSupport]
    have h0_zero : ∀ b : Fin 4, b ≠ 1 → (schwarzschildDeSitter M Λ).christoffel 0 0 b x = 0 := by
      intro b hb
      refine sds_christoffel_eq_zero hx ?_
      match b with
      | 0 => simp [sdsChristoffelSupport]
      | 1 => exact absurd rfl hb
      | 2 => simp [sdsChristoffelSupport]
      | 3 => simp [sdsChristoffelSupport]
    have h2_zero : ∀ b : Fin 4, b ≠ 1 → (schwarzschildDeSitter M Λ).christoffel 2 2 b x = 0 := by
      intro b hb
      refine sds_christoffel_eq_zero hx ?_
      match b with
      | 0 => simp [sdsChristoffelSupport]
      | 1 => exact absurd rfl hb
      | 2 => simp [sdsChristoffelSupport]
      | 3 => simp [sdsChristoffelSupport]
    have h3_zero : (schwarzschildDeSitter M Λ).christoffel 3 3 0 x = 0 :=
      sds_christoffel_eq_zero hx (by simp [sdsChristoffelSupport])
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
          rw [sds_christoffel_3_3_1 hx, sds_christoffel_3_3_2 hx,
              sds_christoffel_2_2_1 hx, h1_zero 2 (by decide)]
          ring
        | 3 => exact absurd rfl hik
      | 2 =>
        match k with
        | 0 => rw [h3_zero, h2_zero 0 (by decide)]; ring
        | 1 =>
          rw [sds_christoffel_3_3_1 hx, sds_christoffel_3_3_2 hx,
              sds_christoffel_2_2_1 hx, h1_zero 2 (by decide)]
          ring
        | 2 => exact absurd rfl hjk
        | 3 => exact absurd rfl hik
      | 3 => exact absurd rfl hij
  rw [h1, h2]
  linarith

/-- Every Riemann tensor component `R^ρ_{σμν}` vanishes on `sdsDomain M Λ` unless
`ρ ≠ σ` and `{ρ, σ} = {μ, ν}` (i.e. `(ρ = μ ∧ σ = ν) ∨ (ρ = ν ∧ σ = μ)`). -/
theorem sds_riemann_eq_zero (hx : x ∈ sdsDomain M Λ)
    {ρ σ μ ν : Fin 4}
    (h : ρ = σ ∨ μ = ν ∨ (¬(ρ = μ ∧ σ = ν) ∧ ¬(ρ = ν ∧ σ = μ))) :
    (schwarzschildDeSitter M Λ).riemann ρ σ μ ν x = 0 := by
  rcases h with rfl | rfl | ⟨h1, h2⟩
  · exact (sdsDiag M Λ).riemann_diag_first_eq_zero hx (sds_isSmooth M Λ) ρ μ ν
  · exact (sdsDiag M Λ).riemann_diag_self_zero ρ σ μ x
  · by_cases hρσ : ρ = σ
    · subst hρσ
      exact (sdsDiag M Λ).riemann_diag_first_eq_zero hx (sds_isSmooth M Λ) ρ μ ν
    · by_cases hμν : μ = ν
      · subst hμν
        exact (sdsDiag M Λ).riemann_diag_self_zero ρ σ μ x
      · by_cases hρμ : ρ = μ
        · subst hρμ
          have hσν : σ ≠ ν := fun h' => h1 ⟨rfl, h'⟩
          exact sds_riemann_triple_zero hx hρσ hμν hσν
        · by_cases hρν : ρ = ν
          · subst hρν
            have hσμ : σ ≠ μ := fun h' => h2 ⟨rfl, h'⟩
            rw [(schwarzschildDeSitter M Λ).riemann_antisymm_last ρ σ μ ρ x,
                sds_riemann_triple_zero hx hρσ (Ne.symm hμν) hσμ, neg_zero]
          · by_cases hσμ : σ = μ
            · subst hσμ
              rw [sds_riemann_swap_first hx σ ρ σ ν,
                  sds_riemann_triple_zero hx (Ne.symm hρσ) hμν hρν, mul_zero]
            · by_cases hσν : σ = ν
              · subst hσν
                rw [(schwarzschildDeSitter M Λ).riemann_antisymm_last ρ σ μ σ x,
                    sds_riemann_swap_first hx σ ρ σ μ,
                    sds_riemann_triple_zero hx (Ne.symm hρσ) (Ne.symm hμν) hρμ,
                    mul_zero, neg_zero]
              · exact (sdsDiag M Λ).riemann_diag_all_ne hx hρσ hρμ hρν hσμ hσν hμν

end RiemannTensor

section EinsteinEquations

variable {M Λ : ℝ} {x : Fin 4 → ℝ}

/-- Schwarzschild–de Sitter spacetime is an Einstein manifold with cosmological constant `Λ`:
`R_{μν} = Λ g_{μν}` everywhere on `sdsDomain M Λ`. -/
theorem sds_ricci (hx : x ∈ sdsDomain M Λ) (μ ν : Fin 4) :
    (schwarzschildDeSitter M Λ).ricci μ ν x = Λ * (schwarzschildDeSitter M Λ).val x μ ν := by
  change ∑ ρ : Fin 4, (schwarzschildDeSitter M Λ).riemann ρ μ ρ ν x =
    Λ * (schwarzschildDeSitter M Λ).val x μ ν
  by_cases hμν : μ = ν
  · subst hμν
    have hval : (schwarzschildDeSitter M Λ).val x μ μ = (sdsDiag M Λ).diag μ x :=
      (sdsDiag M Λ).toMetricField_val_diag x μ
    rw [Fin.sum_univ_four, hval]
    have hself : ∀ i : Fin 4, (schwarzschildDeSitter M Λ).riemann i i i i x = 0 :=
      fun i => (sdsDiag M Λ).riemann_diag_self_zero i i i x
    match μ with
    | 0 =>
      rw [hself 0, sds_riemann_1_0_1_0 hx, sds_riemann_2_0_2_0 hx, sds_riemann_3_0_3_0 hx,
          sdsDiag_diag_0]
      ring
    | 1 =>
      rw [sds_riemann_0_1_0_1 hx, hself 1, sds_riemann_2_1_2_1 hx, sds_riemann_3_1_3_1 hx,
          sdsDiag_diag_1]
      have hf : sdsF M Λ (x 1) ≠ 0 := hx.2.1
      field_simp [hf]
      ring
    | 2 =>
      rw [sds_riemann_0_2_0_2 hx, sds_riemann_1_2_1_2 hx, hself 2, sds_riemann_3_2_3_2 hx,
          sdsDiag_diag_2]
      ring
    | 3 =>
      rw [sds_riemann_0_3_0_3 hx, sds_riemann_1_3_1_3 hx, sds_riemann_2_3_2_3 hx, hself 3,
          sdsDiag_diag_3]
      ring
  · rw [schwarzschildDeSitter, DiagonalMetric.toMetricField_val_offDiag _ x hμν, mul_zero]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    refine sds_riemann_eq_zero hx (Or.inr (Or.inr ⟨?_, ?_⟩))
    · intro h; exact hμν h.2
    · intro h; exact hμν (h.2.trans h.1)

/-- The Ricci scalar curvature of Schwarzschild–de Sitter spacetime is `R = 4 Λ` on
`sdsDomain M Λ`. -/
theorem sds_scalarCurvature (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).scalarCurvature x = 4 * Λ := by
  have h := (sdsDiag M Λ).scalarCurvature_diag hx
  change (schwarzschildDeSitter M Λ).scalarCurvature x =
    ∑ i : Fin 4, ((sdsDiag M Λ).diag i x)⁻¹ * (schwarzschildDeSitter M Λ).ricci i i x at h
  rw [h]
  have hterm : ∀ i : Fin 4,
      ((sdsDiag M Λ).diag i x)⁻¹ * (schwarzschildDeSitter M Λ).ricci i i x = Λ := by
    intro i
    have hi : (sdsDiag M Λ).diag i x ≠ 0 := (sdsDiag M Λ).diag_ne_zero x hx i
    rw [sds_ricci hx i i, schwarzschildDeSitter, DiagonalMetric.toMetricField_val_diag]
    field_simp [hi]
  simp_rw [hterm]
  rw [Fin.sum_univ_four]
  ring

/-- Schwarzschild–de Sitter spacetime satisfies the vacuum Einstein field equations with
cosmological constant `Λ`: `G_{μν} + Λ g_{μν} = 0` on `sdsDomain M Λ`. -/
theorem sds_einstein (hx : x ∈ sdsDomain M Λ) (μ ν : Fin 4) :
    (schwarzschildDeSitter M Λ).einstein μ ν x +
      Λ * (schwarzschildDeSitter M Λ).val x μ ν = 0 := by
  unfold MetricField.einstein
  rw [sds_ricci hx μ ν, sds_scalarCurvature hx]
  ring

end EinsteinEquations

section CurvatureInvariants

variable {M Λ : ℝ} {x : Fin 4 → ℝ}

private theorem sds_kretschmann_inner_sum (hx : x ∈ sdsDomain M Λ) (ρ σ : Fin 4) :
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      (sdsDiag M Λ).diag ρ x * ((sdsDiag M Λ).diag σ x)⁻¹ *
        ((sdsDiag M Λ).diag μ x)⁻¹ * ((sdsDiag M Λ).diag ν x)⁻¹ *
        (schwarzschildDeSitter M Λ).riemann ρ σ μ ν x ^ 2 =
      if ρ = σ then 0
      else 2 * ((sdsDiag M Λ).diag σ x)⁻¹ ^ 2 *
        (schwarzschildDeSitter M Λ).riemann ρ σ ρ σ x ^ 2 := by
  by_cases hρσ : ρ = σ
  · subst hρσ
    simp only [↓reduceIte]
    refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
    have h0 : (schwarzschildDeSitter M Λ).riemann ρ ρ μ ν x = 0 :=
      (sdsDiag M Λ).riemann_diag_first_eq_zero hx (sds_isSmooth M Λ) ρ μ ν
    rw [h0]
    ring
  · simp only [hρσ, ↓reduceIte]
    have hρ_ne : (sdsDiag M Λ).diag ρ x ≠ 0 :=
      (sdsDiag M Λ).diag_ne_zero x hx ρ
    have hterm : ∀ μ ν : Fin 4,
        (sdsDiag M Λ).diag ρ x * ((sdsDiag M Λ).diag σ x)⁻¹ *
          ((sdsDiag M Λ).diag μ x)⁻¹ * ((sdsDiag M Λ).diag ν x)⁻¹ *
          (schwarzschildDeSitter M Λ).riemann ρ σ μ ν x ^ 2 =
        if (μ = ρ ∧ ν = σ) ∨ (μ = σ ∧ ν = ρ) then
          ((sdsDiag M Λ).diag σ x)⁻¹ ^ 2 * (schwarzschildDeSitter M Λ).riemann ρ σ ρ σ x ^ 2
        else 0 := by
      intro μ ν
      split_ifs with h
      · rcases h with ⟨hμ, hν⟩ | ⟨hμ, hν⟩
        · rw [hμ, hν]
          have hcancel : (sdsDiag M Λ).diag ρ x * ((sdsDiag M Λ).diag ρ x)⁻¹ = 1 :=
            mul_inv_cancel₀ hρ_ne
          calc
            (sdsDiag M Λ).diag ρ x * ((sdsDiag M Λ).diag σ x)⁻¹ *
                ((sdsDiag M Λ).diag ρ x)⁻¹ * ((sdsDiag M Λ).diag σ x)⁻¹ *
                (schwarzschildDeSitter M Λ).riemann ρ σ ρ σ x ^ 2
              = ((sdsDiag M Λ).diag ρ x * ((sdsDiag M Λ).diag ρ x)⁻¹) *
                  (((sdsDiag M Λ).diag σ x)⁻¹ ^ 2 *
                    (schwarzschildDeSitter M Λ).riemann ρ σ ρ σ x ^ 2) := by ring
            _ = ((sdsDiag M Λ).diag σ x)⁻¹ ^ 2 *
                  (schwarzschildDeSitter M Λ).riemann ρ σ ρ σ x ^ 2 := by rw [hcancel, one_mul]
        · rw [hμ, hν, (schwarzschildDeSitter M Λ).riemann_antisymm_last ρ σ σ ρ x, neg_sq]
          have hcancel : (sdsDiag M Λ).diag ρ x * ((sdsDiag M Λ).diag ρ x)⁻¹ = 1 :=
            mul_inv_cancel₀ hρ_ne
          calc
            (sdsDiag M Λ).diag ρ x * ((sdsDiag M Λ).diag σ x)⁻¹ *
                ((sdsDiag M Λ).diag σ x)⁻¹ * ((sdsDiag M Λ).diag ρ x)⁻¹ *
                (schwarzschildDeSitter M Λ).riemann ρ σ ρ σ x ^ 2
              = ((sdsDiag M Λ).diag ρ x * ((sdsDiag M Λ).diag ρ x)⁻¹) *
                  (((sdsDiag M Λ).diag σ x)⁻¹ ^ 2 *
                    (schwarzschildDeSitter M Λ).riemann ρ σ ρ σ x ^ 2) := by ring
            _ = ((sdsDiag M Λ).diag σ x)⁻¹ ^ 2 *
                  (schwarzschildDeSitter M Λ).riemann ρ σ ρ σ x ^ 2 := by rw [hcancel, one_mul]
      · push Not at h
        have hzero : (schwarzschildDeSitter M Λ).riemann ρ σ μ ν x = 0 := by
          refine sds_riemann_eq_zero hx (Or.inr (Or.inr ⟨?_, ?_⟩))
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
            ((sdsDiag M Λ).diag σ x)⁻¹ ^ 2 * (schwarzschildDeSitter M Λ).riemann ρ σ ρ σ x ^ 2
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun μ hμ => Finset.sum_eq_zero fun ν _ => ?_
      have hμσ : μ ≠ σ := (Finset.mem_erase.mp hμ).1
      have hμρ : μ ≠ ρ := (Finset.mem_erase.mp (Finset.mem_erase.mp hμ).2).1
      simp [hμρ, hμσ]
    have hρ_sum : ∑ ν : Fin 4,
        (if (ρ = ρ ∧ ν = σ) ∨ (ρ = σ ∧ ν = ρ) then
          ((sdsDiag M Λ).diag σ x)⁻¹ ^ 2 * (schwarzschildDeSitter M Λ).riemann ρ σ ρ σ x ^ 2
        else 0) =
        ((sdsDiag M Λ).diag σ x)⁻¹ ^ 2 * (schwarzschildDeSitter M Λ).riemann ρ σ ρ σ x ^ 2 := by
      simp [hρσ]
    have hσ_sum : ∑ ν : Fin 4,
        (if (σ = ρ ∧ ν = σ) ∨ (σ = σ ∧ ν = ρ) then
          ((sdsDiag M Λ).diag σ x)⁻¹ ^ 2 * (schwarzschildDeSitter M Λ).riemann ρ σ ρ σ x ^ 2
        else 0) =
        ((sdsDiag M Λ).diag σ x)⁻¹ ^ 2 * (schwarzschildDeSitter M Λ).riemann ρ σ ρ σ x ^ 2 := by
      simp [Ne.symm hρσ]
    rw [hrest, hρ_sum, hσ_sum]
    ring

/-- The Kretschmann scalar curvature invariant of the 4D Schwarzschild–de Sitter metric is
`K = 48 M² / r⁶ + (8 / 3) Λ²` everywhere on `sdsDomain M Λ`. -/
theorem sds_kretschmann (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).kretschmann x =
      48 * M ^ 2 / (x 1) ^ 6 + 8 / 3 * Λ ^ 2 := by
  have hk := (sdsDiag M Λ).kretschmann_diag hx
  change (schwarzschildDeSitter M Λ).kretschmann x =
    ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      (sdsDiag M Λ).diag ρ x * ((sdsDiag M Λ).diag σ x)⁻¹ *
        ((sdsDiag M Λ).diag μ x)⁻¹ * ((sdsDiag M Λ).diag ν x)⁻¹ *
        (schwarzschildDeSitter M Λ).riemann ρ σ μ ν x ^ 2 at hk
  rw [hk]
  simp_rw [sds_kretschmann_inner_sum hx]
  simp only [Fin.sum_univ_four]
  simp only [↓reduceIte, show ((0 : Fin 4) = 1) = False by decide,
    show ((0 : Fin 4) = 2) = False by decide, show ((0 : Fin 4) = 3) = False by decide,
    show ((1 : Fin 4) = 0) = False by decide, show ((1 : Fin 4) = 2) = False by decide,
    show ((1 : Fin 4) = 3) = False by decide, show ((2 : Fin 4) = 0) = False by decide,
    show ((2 : Fin 4) = 1) = False by decide, show ((2 : Fin 4) = 3) = False by decide,
    show ((3 : Fin 4) = 0) = False by decide, show ((3 : Fin 4) = 1) = False by decide,
    show ((3 : Fin 4) = 2) = False by decide]
  rw [sds_riemann_0_1_0_1 hx, sds_riemann_0_2_0_2 hx, sds_riemann_0_3_0_3 hx,
      sds_riemann_1_0_1_0 hx, sds_riemann_1_2_1_2 hx, sds_riemann_1_3_1_3 hx,
      sds_riemann_2_0_2_0 hx, sds_riemann_2_1_2_1 hx, sds_riemann_2_3_2_3 hx,
      sds_riemann_3_0_3_0 hx, sds_riemann_3_1_3_1 hx, sds_riemann_3_2_3_2 hx]
  simp only [sdsDiag_diag_0, sdsDiag_diag_1, sdsDiag_diag_2, sdsDiag_diag_3, inv_inv]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : sdsF M Λ (x 1) ≠ 0 := hx.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  field_simp [hr, hf, hsin]
  ring

/-- The 4D Gauss–Bonnet (Euler) scalar curvature density of Schwarzschild–de Sitter spacetime
equals its Kretschmann scalar: `𝒢 = 48 M² / r⁶ + (8 / 3) Λ²`. -/
theorem sds_gaussBonnetDensity (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).gaussBonnetDensity x =
      48 * M ^ 2 / (x 1) ^ 6 + 8 / 3 * Λ ^ 2 := by
  have hric_off : ∀ μ ν : Fin 4, μ ≠ ν → (schwarzschildDeSitter M Λ).ricci μ ν x = 0 := by
    intro μ ν hμν
    rw [sds_ricci hx μ ν, schwarzschildDeSitter,
        DiagonalMetric.toMetricField_val_offDiag _ x hμν, mul_zero]
  rw [schwarzschildDeSitter, DiagonalMetric.gaussBonnetDensity_diag _ hx hric_off]
  change (schwarzschildDeSitter M Λ).kretschmann x -
      4 * (∑ μ : Fin 4,
        ((sdsDiag M Λ).diag μ x)⁻¹ ^ 2 * ((schwarzschildDeSitter M Λ).ricci μ μ x) ^ 2) +
      ((schwarzschildDeSitter M Λ).scalarCurvature x) ^ 2 = _
  have hterm : ∀ μ : Fin 4,
      ((sdsDiag M Λ).diag μ x)⁻¹ ^ 2 * ((schwarzschildDeSitter M Λ).ricci μ μ x) ^ 2 = Λ ^ 2 := by
    intro μ
    have hμ : (sdsDiag M Λ).diag μ x ≠ 0 := (sdsDiag M Λ).diag_ne_zero x hx μ
    rw [sds_ricci hx μ μ, schwarzschildDeSitter, DiagonalMetric.toMetricField_val_diag]
    field_simp [hμ]
  simp_rw [hterm]
  rw [Fin.sum_univ_four, sds_kretschmann hx, sds_scalarCurvature hx]
  ring

end CurvatureInvariants

section SchwarzschildLimit

/-- At `Λ = 0`, the Schwarzschild–de Sitter lapse function reduces to `1 - 2 M / r`. -/
theorem sdsF_zero_lambda (M r : ℝ) :
    sdsF M 0 r = 1 - 2 * M / r := by
  unfold sdsF
  ring

/-- At `Λ = 0`, `sdsDomain M 0` coincides with `schwarzschildDomain M`. -/
theorem sdsDomain_zero_lambda (M : ℝ) :
    sdsDomain M 0 = schwarzschildDomain M := by
  ext x
  simp [sdsDomain, schwarzschildDomain, sdsF_zero_lambda]

/-- At `Λ = 0`, the Schwarzschild–de Sitter lapse function reduces to `1 - 2 M / r` and the
Kretschmann scalar reduces to the Schwarzschild value `48 M² / r⁶`. -/
theorem sds_zero_lambda_eq_schwarzschild (M : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ sdsDomain M 0) :
    sdsF M 0 (x 1) = 1 - 2 * M / x 1 ∧
      (schwarzschildDeSitter M 0).kretschmann x = 48 * M ^ 2 / (x 1) ^ 6 := by
  refine ⟨sdsF_zero_lambda M (x 1), ?_⟩
  rw [sds_kretschmann hx]
  ring

end SchwarzschildLimit

end PseudoRiemannian
