import PseudoRiemannian.Diagonal.Curvature

/-!
# General 4D Static Spherically Symmetric Spacetimes

This file formalizes the general 4-dimensional static spherically symmetric metric in
Schwarzschild-like coordinates `(t, r, θ, φ) = (x 0, x 1, x 2, x 3)`, parameterized by an arbitrary
radial lapse function `f : ℝ → ℝ`:

`ds² = -f(r) dt² + f(r)⁻¹ dr² + r² dθ² + r² sin²(θ) dφ²`

defined on the unified open domain
`staticSphericalDomain f = {x : Fin 4 → ℝ | 0 < x 1 ∧ f (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0}`.

This unifies the curvature calculations for Schwarzschild (`f(r) = 1 - 2M/r`),
Schwarzschild–de Sitter (`f(r) = 1 - 2M/r - Λr²/3`), Reissner–Nordström
(`f(r) = 1 - 2M/r + Q²/r²`), and any other static spherically symmetric metric with `g_{tt} g_{rr} = -1`.

## Main results

* `staticSphericalDomain`, `staticSphericalDiag`, `staticSpherical`: unified domain, diagonal
  metric, and `MetricField 4`
* `isOpen_staticSphericalDomain`, `staticSpherical_isSmooth_of`: openness and `C^k` smoothness
* All 13 generically nonzero Christoffel symbols and `staticSpherical_christoffel_eq_zero`
* All 12 generically nonzero sectional Riemann components and `staticSpherical_riemann_eq_zero`
* All Ricci tensor components (`staticSpherical_ricci_*`)
* `staticSpherical_scalarCurvature`: `R = -f'' - 4 f' / r + 2 (1 - f) / r²`
* All Einstein tensor components (`staticSpherical_einstein_*`)
* `staticSpherical_kretschmann`: `K = (f'')² + 4 (f')² / r² + 4 (1 - f)² / r⁴`
-/

namespace PseudoRiemannian

open scoped ContDiff

section DomainAndMetric

/-- The unified open coordinate domain for a static spherically symmetric metric with lapse `f`:
`r > 0`, `f(r) ≠ 0`, and `sin θ ≠ 0`. -/
def staticSphericalDomain (f : ℝ → ℝ) : Set (Fin 4 → ℝ) :=
  {x | 0 < x 1 ∧ f (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0}

/-- If `f` is continuous on `{r | 0 < r}`, then `staticSphericalDomain f` is open in `Fin 4 → ℝ`. -/
theorem isOpen_staticSphericalDomain {f : ℝ → ℝ} (hf : ContinuousOn f {r | 0 < r}) :
    IsOpen (staticSphericalDomain f) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rcases hx with ⟨hr, hf0, hsin⟩
  have h1 : {y : Fin 4 → ℝ | 0 < y 1} ∈ nhds x :=
    (isOpen_lt continuous_const (continuous_apply (1 : Fin 4))).mem_nhds hr
  have hopen_pos : IsOpen {r : ℝ | 0 < r} := isOpen_lt continuous_const continuous_id
  have hf_at : ContinuousAt f (x 1) := hf.continuousAt (hopen_pos.mem_nhds hr)
  have hf_cont : ContinuousAt (fun y : Fin 4 → ℝ => f (y 1)) x :=
    ContinuousAt.comp (f := fun y : Fin 4 → ℝ => y 1) hf_at (continuous_apply (1 : Fin 4)).continuousAt
  have h2 : {y : Fin 4 → ℝ | f (y 1) ≠ 0} ∈ nhds x :=
    hf_cont.eventually_ne hf0
  have h3 : {y : Fin 4 → ℝ | Real.sin (y 2) ≠ 0} ∈ nhds x :=
    (Real.differentiable_sin.continuous.comp (continuous_apply (2 : Fin 4))).continuousAt.eventually_ne
      hsin
  exact Filter.mem_of_superset (Filter.inter_mem h1 (Filter.inter_mem h2 h3))
    (fun _ ⟨hy1, hy2, hy3⟩ => ⟨hy1, hy2, hy3⟩)

/-- The 4D static spherically symmetric metric with lapse `f` as a `DiagonalMetric 4`. -/
noncomputable def staticSphericalDiag (f : ℝ → ℝ) (hf : ContinuousOn f {r | 0 < r}) :
    DiagonalMetric 4 where
  domain := staticSphericalDomain f
  isOpen_domain := isOpen_staticSphericalDomain hf
  diag i x :=
    match i with
    | 0 => -f (x 1)
    | 1 => (f (x 1))⁻¹
    | 2 => (x 1) ^ 2
    | 3 => (x 1) ^ 2 * Real.sin (x 2) ^ 2
  diag_ne_zero x hx i := by
    rcases hx with ⟨hr, hf0, hsin⟩
    fin_cases i
    · exact neg_ne_zero.mpr hf0
    · exact inv_ne_zero hf0
    · exact pow_ne_zero 2 hr.ne'
    · exact mul_ne_zero (pow_ne_zero 2 hr.ne') (pow_ne_zero 2 hsin)

/-- The 4D static spherically symmetric metric with lapse `f` as a `MetricField 4`. -/
noncomputable def staticSpherical (f : ℝ → ℝ) (hf : ContinuousOn f {r | 0 < r}) :
    MetricField 4 :=
  (staticSphericalDiag f hf).toMetricField

/-- The domain of `staticSphericalDiag f hf` is `staticSphericalDomain f`. -/
@[simp]
theorem staticSphericalDiag_domain (f : ℝ → ℝ) (hf : ContinuousOn f {r | 0 < r}) :
    (staticSphericalDiag f hf).domain = staticSphericalDomain f := rfl

/-- The domain of `staticSpherical f hf` is `staticSphericalDomain f`. -/
@[simp]
theorem staticSpherical_domain (f : ℝ → ℝ) (hf : ContinuousOn f {r | 0 < r}) :
    (staticSpherical f hf).domain = staticSphericalDomain f := rfl

/-- The `0`-th diagonal entry of `staticSphericalDiag f hf` is `-f (x 1)`. -/
@[simp]
theorem staticSphericalDiag_diag_0 (f : ℝ → ℝ) (hf : ContinuousOn f {r | 0 < r}) (x : Fin 4 → ℝ) :
    (staticSphericalDiag f hf).diag 0 x = -f (x 1) := rfl

/-- The `1`-st diagonal entry of `staticSphericalDiag f hf` is `(f (x 1))⁻¹`. -/
@[simp]
theorem staticSphericalDiag_diag_1 (f : ℝ → ℝ) (hf : ContinuousOn f {r | 0 < r}) (x : Fin 4 → ℝ) :
    (staticSphericalDiag f hf).diag 1 x = (f (x 1))⁻¹ := rfl

/-- The `2`-nd diagonal entry of `staticSphericalDiag f hf` is `(x 1) ^ 2`. -/
@[simp]
theorem staticSphericalDiag_diag_2 (f : ℝ → ℝ) (hf : ContinuousOn f {r | 0 < r}) (x : Fin 4 → ℝ) :
    (staticSphericalDiag f hf).diag 2 x = (x 1) ^ 2 := rfl

/-- The `3`-rd diagonal entry of `staticSphericalDiag f hf` is `(x 1) ^ 2 * Real.sin (x 2) ^ 2`. -/
@[simp]
theorem staticSphericalDiag_diag_3 (f : ℝ → ℝ) (hf : ContinuousOn f {r | 0 < r}) (x : Fin 4 → ℝ) :
    (staticSphericalDiag f hf).diag 3 x = (x 1) ^ 2 * Real.sin (x 2) ^ 2 := rfl

private theorem staticSphericalDiag_diag_0_eq (f : ℝ → ℝ) (hf : ContinuousOn f {r | 0 < r}) :
    (staticSphericalDiag f hf).diag 0 = fun x : Fin 4 → ℝ => -f (x 1) := rfl

private theorem staticSphericalDiag_diag_1_eq (f : ℝ → ℝ) (hf : ContinuousOn f {r | 0 < r}) :
    (staticSphericalDiag f hf).diag 1 = fun x : Fin 4 → ℝ => (f (x 1))⁻¹ := rfl

private theorem staticSphericalDiag_diag_2_eq (f : ℝ → ℝ) (hf : ContinuousOn f {r | 0 < r}) :
    (staticSphericalDiag f hf).diag 2 = fun x : Fin 4 → ℝ => (x 1) ^ 2 := rfl

private theorem staticSphericalDiag_diag_3_eq (f : ℝ → ℝ) (hf : ContinuousOn f {r | 0 < r}) :
    (staticSphericalDiag f hf).diag 3 = fun x : Fin 4 → ℝ => (x 1) ^ 2 * Real.sin (x 2) ^ 2 := rfl

/-- If `f` is `C^k` on `{r | 0 < r}`, then `staticSpherical f hf.continuousOn` is `C^k` on
`staticSphericalDomain f`. -/
theorem staticSpherical_isSmooth_of {f : ℝ → ℝ} {k : WithTop ℕ∞}
    (hf : ContDiffOn ℝ k f {r | 0 < r}) :
    (staticSpherical f hf.continuousOn).IsSmooth k := by
  rw [staticSpherical, DiagonalMetric.toMetricField_isSmooth]
  have h1 : ContDiffOn ℝ k (fun x : Fin 4 → ℝ => x 1) (staticSphericalDomain f) :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (1 : Fin 4)).contDiffOn
  have h2 : ContDiffOn ℝ k (fun x : Fin 4 → ℝ => x 2) (staticSphericalDomain f) :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (2 : Fin 4)).contDiffOn
  have hf_comp : ContDiffOn ℝ k (fun x : Fin 4 → ℝ => f (x 1)) (staticSphericalDomain f) :=
    hf.comp h1 (fun _ hx => hx.1)
  intro i
  fin_cases i
  · exact hf_comp.neg
  · exact hf_comp.inv fun _ hx => hx.2.1
  · exact h1.pow 2
  · exact (h1.pow 2).mul ((Real.contDiff_sin.comp_contDiffOn h2).pow 2)

end DomainAndMetric

section PartialDerivHelpers

private theorem differentiableAt_of_contDiffOn_pos {f : ℝ → ℝ} {r : ℝ}
    (hf : ContDiffOn ℝ 2 f {u | 0 < u}) (hr : 0 < r) :
    DifferentiableAt ℝ f r :=
  (hf.differentiableOn (by decide) r hr).differentiableAt
    ((isOpen_lt continuous_const continuous_id).mem_nhds hr)

private theorem differentiableAt_deriv_of_contDiffOn_pos {f : ℝ → ℝ} {r : ℝ}
    (hf : ContDiffOn ℝ 2 f {u | 0 < u}) (hr : 0 < r) :
    DifferentiableAt ℝ (deriv f) r := by
  have hopen : IsOpen {u : ℝ | 0 < u} := isOpen_lt continuous_const continuous_id
  have h1 : ContDiffOn ℝ 1 (deriv f) {u | 0 < u} := hf.deriv_of_isOpen hopen (by norm_num)
  exact (h1.differentiableOn one_ne_zero r hr).differentiableAt (hopen.mem_nhds hr)

private theorem ss_partialDeriv_neg_f {f : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hfd : DifferentiableAt ℝ f (x 1)) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => -f (y 1)) x =
      if (1 : Fin 4) = μ then -deriv f (x 1) else 0 :=
  partialDeriv_comp_coord_of_hasDerivAt μ 1 hfd.hasDerivAt.fun_neg

private theorem ss_partialDeriv_inv_f {f : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hfd : DifferentiableAt ℝ f (x 1)) (hf0 : f (x 1) ≠ 0) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => (f (y 1))⁻¹) x =
      if (1 : Fin 4) = μ then -deriv f (x 1) / f (x 1) ^ 2 else 0 :=
  partialDeriv_comp_coord_of_hasDerivAt μ 1 (hfd.hasDerivAt.inv hf0)

private theorem ss_partialDeriv_r_sq_sin_sq (x : Fin 4 → ℝ) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => (y 1) ^ 2 * Real.sin (y 2) ^ 2) x =
      (if (1 : Fin 4) = μ then 2 * x 1 else 0) * Real.sin (x 2) ^ 2 +
      (x 1) ^ 2 * (if (2 : Fin 4) = μ then 2 * Real.sin (x 2) * Real.cos (x 2) else 0) := by
  have h1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (y 1) ^ 2) x :=
    ((differentiable_apply (1 : Fin 4)).pow 2).differentiableAt
  have h2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x :=
    ((Real.differentiable_sin.comp (differentiable_apply (2 : Fin 4))).pow 2).differentiableAt
  rw [partialDeriv_mul μ h1 h2, partialDeriv_r_sq, partialDeriv_sin_sq]

private theorem ss_partialDeriv_gamma_0_0_1 {f : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hf : ContDiffOn ℝ 2 f {r | 0 < r}) (hx : x ∈ staticSphericalDomain f) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => deriv f (y 1) / (2 * f (y 1))) x =
      if (1 : Fin 4) = μ then
        (deriv (deriv f) (x 1) * (2 * f (x 1)) - deriv f (x 1) * (2 * deriv f (x 1))) /
          (2 * f (x 1)) ^ 2
      else 0 := by
  have hfd : DifferentiableAt ℝ f (x 1) := differentiableAt_of_contDiffOn_pos hf hx.1
  have hfd2 : DifferentiableAt ℝ (deriv f) (x 1) := differentiableAt_deriv_of_contDiffOn_pos hf hx.1
  have hden : HasDerivAt (fun u : ℝ => 2 * f u) (2 * deriv f (x 1)) (x 1) :=
    hfd.hasDerivAt.const_mul 2
  have hden_ne : 2 * f (x 1) ≠ 0 := mul_ne_zero two_ne_zero hx.2.1
  exact partialDeriv_comp_coord_of_hasDerivAt μ 1 (hfd2.hasDerivAt.fun_div hden hden_ne)

private theorem hasDerivAt_r_mul_f {f : ℝ → ℝ} {r : ℝ} (hfd : DifferentiableAt ℝ f r) :
    HasDerivAt (fun u : ℝ => u * f u) (f r + r * deriv f r) r := by
  have h := (hasDerivAt_id' r).fun_mul hfd.hasDerivAt
  convert h using 1
  ring

private theorem ss_partialDeriv_gamma_1_2_2 {f : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hfd : DifferentiableAt ℝ f (x 1)) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => -(y 1 * f (y 1))) x =
      if (1 : Fin 4) = μ then -(f (x 1) + x 1 * deriv f (x 1)) else 0 :=
  partialDeriv_comp_coord_of_hasDerivAt μ 1 (hasDerivAt_r_mul_f hfd).fun_neg

private theorem ss_partialDeriv_gamma_1_3_3 {f : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hfd : DifferentiableAt ℝ f (x 1)) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => -(y 1 * f (y 1) * Real.sin (y 2) ^ 2)) x =
      (if (1 : Fin 4) = μ then -(f (x 1) + x 1 * deriv f (x 1)) else 0) * Real.sin (x 2) ^ 2 +
      -(x 1 * f (x 1)) *
        (if (2 : Fin 4) = μ then 2 * Real.sin (x 2) * Real.cos (x 2) else 0) := by
  have h1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => -(y 1 * f (y 1))) x :=
    DifferentiableAt.comp x (f := fun y : Fin 4 → ℝ => y 1)
      (g := fun u : ℝ => -(u * f u))
      (hasDerivAt_r_mul_f hfd).fun_neg.differentiableAt
      (differentiable_apply (1 : Fin 4)).differentiableAt
  have h2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x :=
    ((Real.differentiable_sin.comp (differentiable_apply (2 : Fin 4))).pow 2).differentiableAt
  have hfun : (fun y : Fin 4 → ℝ => -(y 1 * f (y 1) * Real.sin (y 2) ^ 2)) =
      (fun y : Fin 4 → ℝ => -(y 1 * f (y 1)) * Real.sin (y 2) ^ 2) := by
    ext y; ring
  rw [hfun, partialDeriv_mul μ h1 h2, ss_partialDeriv_gamma_1_2_2 hfd, partialDeriv_sin_sq]

private theorem ss_partialDeriv_gamma_2_3_3 (x : Fin 4 → ℝ) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => -(Real.sin (y 2) * Real.cos (y 2))) x =
      if (2 : Fin 4) = μ then Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2 else 0 := by
  have h : HasDerivAt (fun u : ℝ => -(Real.sin u * Real.cos u))
      (Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2) (x 2) := by
    have hsc := (Real.hasDerivAt_sin (x 2)).fun_mul (Real.hasDerivAt_cos (x 2))
    convert hsc.fun_neg using 1
    ring
  exact partialDeriv_comp_coord_of_hasDerivAt μ 2 h

private theorem ss_partialDeriv_inv_r {x : Fin 4 → ℝ} (hr : x 1 ≠ 0) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => (y 1)⁻¹) x =
      if (1 : Fin 4) = μ then -((x 1) ^ 2)⁻¹ else 0 :=
  partialDeriv_comp_coord_of_hasDerivAt μ 1 (hasDerivAt_inv hr)

private theorem ss_partialDeriv_cot_theta {x : Fin 4 → ℝ} (hsin : Real.sin (x 2) ≠ 0) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => Real.cos (y 2) / Real.sin (y 2)) x =
      if (2 : Fin 4) = μ then -(1 / Real.sin (x 2) ^ 2) else 0 := by
  have h : HasDerivAt (fun u : ℝ => Real.cos u / Real.sin u)
      (-(1 / Real.sin (x 2) ^ 2)) (x 2) := by
    have hq := (Real.hasDerivAt_cos (x 2)).fun_div (Real.hasDerivAt_sin (x 2)) hsin
    convert hq using 1
    have hsc : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 2)
    field_simp
    nlinarith
  exact partialDeriv_comp_coord_of_hasDerivAt μ 2 h

end PartialDerivHelpers

section ChristoffelSymbols

variable {f : ℝ → ℝ} {hf : ContinuousOn f {r | 0 < r}} {x : Fin 4 → ℝ}

/-- Nonzero Christoffel symbol `Γ^0_{01} = f'(r) / (2 f(r))`. -/
theorem staticSpherical_christoffel_0_0_1 (hx : x ∈ staticSphericalDomain f)
    (hfd : DifferentiableAt ℝ f (x 1)) :
    (staticSpherical f hf).christoffel 0 0 1 x = deriv f (x 1) / (2 * f (x 1)) := by
  rw [staticSpherical, (staticSphericalDiag f hf).christoffel_diag_first_eq hx (by decide),
      staticSphericalDiag_diag_0_eq, ss_partialDeriv_neg_f hfd 1]
  have hf0 : f (x 1) ≠ 0 := hx.2.1
  simp only [↓reduceIte]
  field_simp

/-- Nonzero Christoffel symbol `Γ^0_{10} = f'(r) / (2 f(r))`. -/
theorem staticSpherical_christoffel_0_1_0 (hx : x ∈ staticSphericalDomain f)
    (hfd : DifferentiableAt ℝ f (x 1)) :
    (staticSpherical f hf).christoffel 0 1 0 x = deriv f (x 1) / (2 * f (x 1)) := by
  rw [(staticSpherical f hf).christoffel_symm hx 0 1 0]
  exact staticSpherical_christoffel_0_0_1 hx hfd

/-- Nonzero Christoffel symbol `Γ^1_{00} = f(r) f'(r) / 2`. -/
theorem staticSpherical_christoffel_1_0_0 (hx : x ∈ staticSphericalDomain f)
    (hfd : DifferentiableAt ℝ f (x 1)) :
    (staticSpherical f hf).christoffel 1 0 0 x = f (x 1) * deriv f (x 1) / 2 := by
  rw [staticSpherical, (staticSphericalDiag f hf).christoffel_diag_lower_eq hx (by decide),
      staticSphericalDiag_diag_1, staticSphericalDiag_diag_0_eq, inv_inv,
      ss_partialDeriv_neg_f hfd 1]
  simp only [↓reduceIte]
  ring

/-- Nonzero Christoffel symbol `Γ^1_{11} = -f'(r) / (2 f(r))`. -/
theorem staticSpherical_christoffel_1_1_1 (hx : x ∈ staticSphericalDomain f)
    (hfd : DifferentiableAt ℝ f (x 1)) :
    (staticSpherical f hf).christoffel 1 1 1 x = -deriv f (x 1) / (2 * f (x 1)) := by
  rw [staticSpherical, (staticSphericalDiag f hf).christoffel_diag_eq hx 1,
      staticSphericalDiag_diag_1_eq, inv_inv, ss_partialDeriv_inv_f hfd hx.2.1 1]
  have hf0 : f (x 1) ≠ 0 := hx.2.1
  simp only [↓reduceIte]
  field_simp

/-- Nonzero Christoffel symbol `Γ^1_{22} = -r f(r)`. -/
theorem staticSpherical_christoffel_1_2_2 (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf).christoffel 1 2 2 x = -(x 1 * f (x 1)) := by
  rw [staticSpherical, (staticSphericalDiag f hf).christoffel_diag_lower_eq hx (by decide),
      staticSphericalDiag_diag_1, staticSphericalDiag_diag_2_eq, inv_inv, partialDeriv_r_sq 1 x]
  simp only [↓reduceIte]
  ring

/-- Nonzero Christoffel symbol `Γ^1_{33} = -r f(r) sin² θ`. -/
theorem staticSpherical_christoffel_1_3_3 (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf).christoffel 1 3 3 x = -(x 1 * f (x 1) * Real.sin (x 2) ^ 2) := by
  rw [staticSpherical, (staticSphericalDiag f hf).christoffel_diag_lower_eq hx (by decide),
      staticSphericalDiag_diag_1, staticSphericalDiag_diag_3_eq, inv_inv,
      ss_partialDeriv_r_sq_sin_sq x 1]
  simp only [↓reduceIte, show ((2 : Fin 4) = 1) = False by decide, mul_zero, add_zero]
  ring

/-- Nonzero Christoffel symbol `Γ^2_{12} = 1 / r`. -/
theorem staticSpherical_christoffel_2_1_2 (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf).christoffel 2 1 2 x = (x 1)⁻¹ := by
  rw [staticSpherical, (staticSphericalDiag f hf).christoffel_diag_second_eq hx (by decide),
      staticSphericalDiag_diag_2_eq, partialDeriv_r_sq 1 x]
  have hr : x 1 ≠ 0 := hx.1.ne'
  simp only [↓reduceIte]
  field_simp

/-- Nonzero Christoffel symbol `Γ^2_{21} = 1 / r`. -/
theorem staticSpherical_christoffel_2_2_1 (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf).christoffel 2 2 1 x = (x 1)⁻¹ := by
  rw [(staticSpherical f hf).christoffel_symm hx 2 2 1]
  exact staticSpherical_christoffel_2_1_2 hx

/-- Nonzero Christoffel symbol `Γ^2_{33} = -sin θ cos θ`. -/
theorem staticSpherical_christoffel_2_3_3 (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf).christoffel 2 3 3 x = -(Real.sin (x 2) * Real.cos (x 2)) := by
  rw [staticSpherical, (staticSphericalDiag f hf).christoffel_diag_lower_eq hx (by decide),
      staticSphericalDiag_diag_2, staticSphericalDiag_diag_3_eq, ss_partialDeriv_r_sq_sin_sq x 2]
  have hr : x 1 ≠ 0 := hx.1.ne'
  simp only [show ((1 : Fin 4) = 2) = False by decide, ↓reduceIte, zero_mul, zero_add]
  field_simp

/-- Nonzero Christoffel symbol `Γ^3_{13} = 1 / r`. -/
theorem staticSpherical_christoffel_3_1_3 (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf).christoffel 3 1 3 x = (x 1)⁻¹ := by
  rw [staticSpherical, (staticSphericalDiag f hf).christoffel_diag_second_eq hx (by decide),
      staticSphericalDiag_diag_3_eq, ss_partialDeriv_r_sq_sin_sq x 1]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  simp only [↓reduceIte, show ((2 : Fin 4) = 1) = False by decide, mul_zero, add_zero]
  field_simp

/-- Nonzero Christoffel symbol `Γ^3_{31} = 1 / r`. -/
theorem staticSpherical_christoffel_3_3_1 (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf).christoffel 3 3 1 x = (x 1)⁻¹ := by
  rw [(staticSpherical f hf).christoffel_symm hx 3 3 1]
  exact staticSpherical_christoffel_3_1_3 hx

/-- Nonzero Christoffel symbol `Γ^3_{23} = cos θ / sin θ`. -/
theorem staticSpherical_christoffel_3_2_3 (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf).christoffel 3 2 3 x = Real.cos (x 2) / Real.sin (x 2) := by
  rw [staticSpherical, (staticSphericalDiag f hf).christoffel_diag_second_eq hx (by decide),
      staticSphericalDiag_diag_3_eq, ss_partialDeriv_r_sq_sin_sq x 2]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  simp only [show ((1 : Fin 4) = 2) = False by decide, ↓reduceIte, zero_mul, zero_add]
  field_simp

/-- Nonzero Christoffel symbol `Γ^3_{32} = cos θ / sin θ`. -/
theorem staticSpherical_christoffel_3_3_2 (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf).christoffel 3 3 2 x = Real.cos (x 2) / Real.sin (x 2) := by
  rw [(staticSpherical f hf).christoffel_symm hx 3 3 2]
  exact staticSpherical_christoffel_3_2_3 hx

private theorem ss_partialDeriv_diag_0 (hfd : DifferentiableAt ℝ f (x 1))
    {μ : Fin 4} (hμ : μ ≠ 1) :
    partialDeriv μ ((staticSphericalDiag f hf).diag 0) x = 0 := by
  rw [staticSphericalDiag_diag_0_eq, ss_partialDeriv_neg_f hfd μ]
  simp [hμ.symm]

private theorem ss_partialDeriv_diag_1 (hx : x ∈ staticSphericalDomain f)
    (hfd : DifferentiableAt ℝ f (x 1)) {μ : Fin 4} (hμ : μ ≠ 1) :
    partialDeriv μ ((staticSphericalDiag f hf).diag 1) x = 0 := by
  rw [staticSphericalDiag_diag_1_eq, ss_partialDeriv_inv_f hfd hx.2.1 μ]
  simp [hμ.symm]

private theorem ss_partialDeriv_diag_2 {μ : Fin 4} (hμ : μ ≠ 1) :
    partialDeriv μ ((staticSphericalDiag f hf).diag 2) x = 0 := by
  rw [staticSphericalDiag_diag_2_eq, partialDeriv_r_sq μ x]
  simp [hμ.symm]

private theorem ss_partialDeriv_diag_3 {μ : Fin 4} (h1 : μ ≠ 1) (h2 : μ ≠ 2) :
    partialDeriv μ ((staticSphericalDiag f hf).diag 3) x = 0 := by
  rw [staticSphericalDiag_diag_3_eq, ss_partialDeriv_r_sq_sin_sq x μ]
  simp [h1.symm, h2.symm]

/-- Predicate identifying the 13 index triples `(i, j, k)` where the static spherically symmetric
Christoffel symbol `Γ^i_{jk}` is generically nonzero. -/
abbrev staticSphericalChristoffelSupport (i j k : Fin 4) : Prop :=
  (i = 0 ∧ ((j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0))) ∨
  (i = 1 ∧ ((j = 0 ∧ k = 0) ∨ (j = 1 ∧ k = 1) ∨ (j = 2 ∧ k = 2) ∨ (j = 3 ∧ k = 3))) ∨
  (i = 2 ∧ ((j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1) ∨ (j = 3 ∧ k = 3))) ∨
  (i = 3 ∧ ((j = 1 ∧ k = 3) ∨ (j = 3 ∧ k = 1) ∨ (j = 2 ∧ k = 3) ∨ (j = 3 ∧ k = 2)))

/-- All Christoffel symbols outside `staticSphericalChristoffelSupport` vanish on
`staticSphericalDomain f`. -/
theorem staticSpherical_christoffel_eq_zero (hx : x ∈ staticSphericalDomain f)
    (hfd : DifferentiableAt ℝ f (x 1)) {i j k : Fin 4}
    (h : ¬staticSphericalChristoffelSupport i j k) :
    (staticSpherical f hf).christoffel i j k x = 0 := by
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik
      rw [staticSpherical, (staticSphericalDiag f hf).christoffel_diag_eq hx i]
      match i with
      | 0 => rw [ss_partialDeriv_diag_0 hfd (by decide)]; ring
      | 1 => exact absurd (by simp [staticSphericalChristoffelSupport]) h
      | 2 => rw [ss_partialDeriv_diag_2 (by decide)]; ring
      | 3 => rw [ss_partialDeriv_diag_3 (by decide) (by decide)]; ring
    · rw [staticSpherical, (staticSphericalDiag f hf).christoffel_diag_first_eq hx hik]
      fin_cases i <;> fin_cases k <;>
        simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at h hik ⊢ <;>
        first
        | exact absurd trivial hik
        | (exfalso; simp [staticSphericalChristoffelSupport] at h; done)
        | (rw [ss_partialDeriv_diag_0 hfd (by decide)]; ring)
        | (rw [ss_partialDeriv_diag_1 hx hfd (by decide)]; ring)
        | (rw [ss_partialDeriv_diag_2 (by decide)]; ring)
        | (rw [ss_partialDeriv_diag_3 (by decide) (by decide)]; ring)
  · by_cases hik : i = k
    · subst hik
      rw [staticSpherical, (staticSphericalDiag f hf).christoffel_diag_second_eq hx hij]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at h hij ⊢ <;>
        first
        | exact absurd trivial hij
        | (exfalso; simp [staticSphericalChristoffelSupport] at h; done)
        | (rw [ss_partialDeriv_diag_0 hfd (by decide)]; ring)
        | (rw [ss_partialDeriv_diag_1 hx hfd (by decide)]; ring)
        | (rw [ss_partialDeriv_diag_2 (by decide)]; ring)
        | (rw [ss_partialDeriv_diag_3 (by decide) (by decide)]; ring)
    · by_cases hjk : j = k
      · subst hjk
        rw [staticSpherical, (staticSphericalDiag f hf).christoffel_diag_lower_eq hx hij]
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at h hij ⊢ <;>
          first
          | exact absurd trivial hij
          | (exfalso; simp [staticSphericalChristoffelSupport] at h; done)
          | (rw [ss_partialDeriv_diag_0 hfd (by decide)]; ring)
          | (rw [ss_partialDeriv_diag_1 hx hfd (by decide)]; ring)
          | (rw [ss_partialDeriv_diag_2 (by decide)]; ring)
          | (rw [ss_partialDeriv_diag_3 (by decide) (by decide)]; ring)
      · exact (staticSphericalDiag f hf).christoffel_diag_all_ne hx hij hik hjk

end ChristoffelSymbols

section RiemannTensor

variable {f : ℝ → ℝ} {x : Fin 4 → ℝ}

private theorem ss_partialDeriv_christoffel_zero (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) (μ : Fin 4) {i j k : Fin 4}
    (h : ¬staticSphericalChristoffelSupport i j k) :
    partialDeriv μ ((staticSpherical f hf.continuousOn).christoffel i j k) x = 0 := by
  rw [partialDeriv_congr_on μ (isOpen_staticSphericalDomain hf.continuousOn) hx
    (fun _ hy => staticSpherical_christoffel_eq_zero hy
      (differentiableAt_of_contDiffOn_pos hf hy.1) h)]
  exact partialDeriv_const μ 0 x

private theorem ss_riemann_pair (hf : ContinuousOn f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) {i j : Fin 4} (hij : i ≠ j) :
    (staticSpherical f hf).riemann i j i j x =
      partialDeriv i ((staticSpherical f hf).christoffel i j j) x -
      partialDeriv j ((staticSpherical f hf).christoffel i i j) x +
      (∑ lam : Fin 4,
        (staticSpherical f hf).christoffel i i lam x *
          (staticSpherical f hf).christoffel lam j j x) -
      ((staticSpherical f hf).christoffel i i j x ^ 2 +
       (staticSpherical f hf).christoffel i j j x *
         (staticSpherical f hf).christoffel j i j x) :=
  (staticSphericalDiag f hf).riemann_diag_pair hx hij

/-- Nonzero Riemann component `R^0_{101} = -f''(r) / (2 f(r))`. -/
theorem staticSpherical_riemann_0_1_0_1 (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf.continuousOn).riemann 0 1 0 1 x =
      -deriv (deriv f) (x 1) / (2 * f (x 1)) := by
  have hfd : DifferentiableAt ℝ f (x 1) := differentiableAt_of_contDiffOn_pos hf hx.1
  rw [ss_riemann_pair hf.continuousOn hx (by decide), Fin.sum_univ_four]
  rw [ss_partialDeriv_christoffel_zero hf hx 0 (by simp [staticSphericalChristoffelSupport])]
  rw [partialDeriv_congr_on 1 (isOpen_staticSphericalDomain hf.continuousOn) hx
    (fun _ hy => staticSpherical_christoffel_0_0_1 hy (differentiableAt_of_contDiffOn_pos hf hy.1))]
  rw [ss_partialDeriv_gamma_0_0_1 hf hx 1]
  rw [staticSpherical_christoffel_eq_zero hx hfd (i := 0) (j := 0) (k := 0)
        (by simp [staticSphericalChristoffelSupport]),
      staticSpherical_christoffel_0_0_1 hx hfd,
      staticSpherical_christoffel_1_1_1 hx hfd,
      staticSpherical_christoffel_eq_zero hx hfd (i := 0) (j := 0) (k := 2)
        (by simp [staticSphericalChristoffelSupport]),
      staticSpherical_christoffel_eq_zero hx hfd (i := 0) (j := 0) (k := 3)
        (by simp [staticSphericalChristoffelSupport]),
      staticSpherical_christoffel_eq_zero hx hfd (i := 0) (j := 1) (k := 1)
        (by simp [staticSphericalChristoffelSupport])]
  have hf0 : f (x 1) ≠ 0 := hx.2.1
  simp only [↓reduceIte, zero_mul, add_zero, zero_add]
  field_simp [hf0]
  ring

/-- Nonzero Riemann component `R^0_{202} = -r f'(r) / 2`. -/
theorem staticSpherical_riemann_0_2_0_2 (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf.continuousOn).riemann 0 2 0 2 x = -x 1 * deriv f (x 1) / 2 := by
  have hfd : DifferentiableAt ℝ f (x 1) := differentiableAt_of_contDiffOn_pos hf hx.1
  rw [ss_riemann_pair hf.continuousOn hx (by decide), Fin.sum_univ_four]
  rw [ss_partialDeriv_christoffel_zero hf hx 0 (by simp [staticSphericalChristoffelSupport]),
      ss_partialDeriv_christoffel_zero hf hx 2 (by simp [staticSphericalChristoffelSupport])]
  rw [staticSpherical_christoffel_eq_zero hx hfd (i := 0) (j := 0) (k := 0)
        (by simp [staticSphericalChristoffelSupport]),
      staticSpherical_christoffel_0_0_1 hx hfd,
      staticSpherical_christoffel_1_2_2 hx,
      staticSpherical_christoffel_eq_zero hx hfd (i := 0) (j := 0) (k := 2)
        (by simp [staticSphericalChristoffelSupport]),
      staticSpherical_christoffel_eq_zero hx hfd (i := 0) (j := 0) (k := 3)
        (by simp [staticSphericalChristoffelSupport]),
      staticSpherical_christoffel_eq_zero hx hfd (i := 0) (j := 2) (k := 2)
        (by simp [staticSphericalChristoffelSupport])]
  have hf0 : f (x 1) ≠ 0 := hx.2.1
  simp only [zero_mul, add_zero, zero_add, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  field_simp [hf0]

/-- Nonzero Riemann component `R^0_{303} = -(r f'(r) / 2) sin² θ`. -/
theorem staticSpherical_riemann_0_3_0_3 (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf.continuousOn).riemann 0 3 0 3 x =
      -(x 1 * deriv f (x 1) / 2) * Real.sin (x 2) ^ 2 := by
  have hfd : DifferentiableAt ℝ f (x 1) := differentiableAt_of_contDiffOn_pos hf hx.1
  rw [ss_riemann_pair hf.continuousOn hx (by decide), Fin.sum_univ_four]
  rw [ss_partialDeriv_christoffel_zero hf hx 0 (by simp [staticSphericalChristoffelSupport]),
      ss_partialDeriv_christoffel_zero hf hx 3 (by simp [staticSphericalChristoffelSupport])]
  rw [staticSpherical_christoffel_eq_zero hx hfd (i := 0) (j := 0) (k := 0)
        (by simp [staticSphericalChristoffelSupport]),
      staticSpherical_christoffel_0_0_1 hx hfd,
      staticSpherical_christoffel_1_3_3 hx,
      staticSpherical_christoffel_eq_zero hx hfd (i := 0) (j := 0) (k := 2)
        (by simp [staticSphericalChristoffelSupport]),
      staticSpherical_christoffel_eq_zero hx hfd (i := 0) (j := 0) (k := 3)
        (by simp [staticSphericalChristoffelSupport]),
      staticSpherical_christoffel_eq_zero hx hfd (i := 0) (j := 3) (k := 3)
        (by simp [staticSphericalChristoffelSupport])]
  have hf0 : f (x 1) ≠ 0 := hx.2.1
  simp only [zero_mul, add_zero, zero_add, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  field_simp [hf0]

/-- Nonzero Riemann component `R^1_{212} = -r f'(r) / 2`. -/
theorem staticSpherical_riemann_1_2_1_2 (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf.continuousOn).riemann 1 2 1 2 x = -x 1 * deriv f (x 1) / 2 := by
  have hfd : DifferentiableAt ℝ f (x 1) := differentiableAt_of_contDiffOn_pos hf hx.1
  rw [ss_riemann_pair hf.continuousOn hx (by decide), Fin.sum_univ_four]
  rw [partialDeriv_congr_on 1 (isOpen_staticSphericalDomain hf.continuousOn) hx
    (fun _ hy => staticSpherical_christoffel_1_2_2 hy)]
  rw [ss_partialDeriv_gamma_1_2_2 hfd 1]
  rw [ss_partialDeriv_christoffel_zero hf hx 2 (by simp [staticSphericalChristoffelSupport])]
  rw [staticSpherical_christoffel_eq_zero hx hfd (i := 1) (j := 1) (k := 0)
        (by simp [staticSphericalChristoffelSupport]),
      staticSpherical_christoffel_1_1_1 hx hfd,
      staticSpherical_christoffel_1_2_2 hx,
      staticSpherical_christoffel_eq_zero hx hfd (i := 1) (j := 1) (k := 2)
        (by simp [staticSphericalChristoffelSupport]),
      staticSpherical_christoffel_eq_zero hx hfd (i := 1) (j := 1) (k := 3)
        (by simp [staticSphericalChristoffelSupport]),
      staticSpherical_christoffel_2_1_2 hx]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf0 : f (x 1) ≠ 0 := hx.2.1
  simp only [↓reduceIte, zero_mul, add_zero, zero_add]
  field_simp [hr, hf0]
  ring

/-- Nonzero Riemann component `R^1_{313} = -(r f'(r) / 2) sin² θ`. -/
theorem staticSpherical_riemann_1_3_1_3 (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf.continuousOn).riemann 1 3 1 3 x =
      -(x 1 * deriv f (x 1) / 2) * Real.sin (x 2) ^ 2 := by
  have hfd : DifferentiableAt ℝ f (x 1) := differentiableAt_of_contDiffOn_pos hf hx.1
  rw [ss_riemann_pair hf.continuousOn hx (by decide), Fin.sum_univ_four]
  rw [partialDeriv_congr_on 1 (isOpen_staticSphericalDomain hf.continuousOn) hx
    (fun _ hy => staticSpherical_christoffel_1_3_3 hy)]
  rw [ss_partialDeriv_gamma_1_3_3 hfd 1]
  rw [ss_partialDeriv_christoffel_zero hf hx 3 (by simp [staticSphericalChristoffelSupport])]
  rw [staticSpherical_christoffel_eq_zero hx hfd (i := 1) (j := 1) (k := 0)
        (by simp [staticSphericalChristoffelSupport]),
      staticSpherical_christoffel_1_1_1 hx hfd,
      staticSpherical_christoffel_1_3_3 hx,
      staticSpherical_christoffel_eq_zero hx hfd (i := 1) (j := 1) (k := 2)
        (by simp [staticSphericalChristoffelSupport]),
      staticSpherical_christoffel_eq_zero hx hfd (i := 1) (j := 1) (k := 3)
        (by simp [staticSphericalChristoffelSupport]),
      staticSpherical_christoffel_3_1_3 hx]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf0 : f (x 1) ≠ 0 := hx.2.1
  simp only [↓reduceIte, show ((2 : Fin 4) = 1) = False by decide, mul_zero, zero_mul, add_zero,
    zero_add]
  field_simp [hr, hf0]
  ring

/-- Nonzero Riemann component `R^2_{323} = (1 - f(r)) sin² θ`. -/
theorem staticSpherical_riemann_2_3_2_3 (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf.continuousOn).riemann 2 3 2 3 x =
      (1 - f (x 1)) * Real.sin (x 2) ^ 2 := by
  have hfd : DifferentiableAt ℝ f (x 1) := differentiableAt_of_contDiffOn_pos hf hx.1
  rw [ss_riemann_pair hf.continuousOn hx (by decide), Fin.sum_univ_four]
  rw [partialDeriv_congr_on 2 (isOpen_staticSphericalDomain hf.continuousOn) hx
    (fun _ hy => staticSpherical_christoffel_2_3_3 hy)]
  rw [ss_partialDeriv_gamma_2_3_3 x 2]
  rw [ss_partialDeriv_christoffel_zero hf hx 3 (by simp [staticSphericalChristoffelSupport])]
  rw [staticSpherical_christoffel_eq_zero hx hfd (i := 2) (j := 2) (k := 0)
        (by simp [staticSphericalChristoffelSupport]),
      staticSpherical_christoffel_2_2_1 hx,
      staticSpherical_christoffel_1_3_3 hx,
      staticSpherical_christoffel_eq_zero hx hfd (i := 2) (j := 2) (k := 2)
        (by simp [staticSphericalChristoffelSupport]),
      staticSpherical_christoffel_eq_zero hx hfd (i := 2) (j := 2) (k := 3)
        (by simp [staticSphericalChristoffelSupport]),
      staticSpherical_christoffel_2_3_3 hx,
      staticSpherical_christoffel_3_2_3 hx]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  simp only [↓reduceIte, zero_mul, add_zero, zero_add]
  field_simp [hr, hsin]
  ring

/-- Nonzero Riemann component `R^1_{010} = f(r) f''(r) / 2`. -/
theorem staticSpherical_riemann_1_0_1_0 (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf.continuousOn).riemann 1 0 1 0 x =
      f (x 1) * deriv (deriv f) (x 1) / 2 := by
  rw [staticSpherical, (staticSphericalDiag f hf.continuousOn).riemann_diag_swap_pair hx
        (staticSpherical_isSmooth_of hf) 0 1,
      ← staticSpherical, staticSpherical_riemann_0_1_0_1 hf hx]
  simp only [staticSphericalDiag_diag_0, staticSphericalDiag_diag_1, inv_inv]
  have hf0 : f (x 1) ≠ 0 := hx.2.1
  field_simp [hf0]

/-- Nonzero Riemann component `R^2_{020} = f(r) f'(r) / (2 r)`. -/
theorem staticSpherical_riemann_2_0_2_0 (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf.continuousOn).riemann 2 0 2 0 x =
      f (x 1) * deriv f (x 1) / (2 * x 1) := by
  rw [staticSpherical, (staticSphericalDiag f hf.continuousOn).riemann_diag_swap_pair hx
        (staticSpherical_isSmooth_of hf) 0 2,
      ← staticSpherical, staticSpherical_riemann_0_2_0_2 hf hx]
  simp only [staticSphericalDiag_diag_0, staticSphericalDiag_diag_2]
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]

/-- Nonzero Riemann component `R^3_{030} = f(r) f'(r) / (2 r)`. -/
theorem staticSpherical_riemann_3_0_3_0 (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf.continuousOn).riemann 3 0 3 0 x =
      f (x 1) * deriv f (x 1) / (2 * x 1) := by
  rw [staticSpherical, (staticSphericalDiag f hf.continuousOn).riemann_diag_swap_pair hx
        (staticSpherical_isSmooth_of hf) 0 3,
      ← staticSpherical, staticSpherical_riemann_0_3_0_3 hf hx]
  simp only [staticSphericalDiag_diag_0, staticSphericalDiag_diag_3]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  field_simp [hr, hsin]

/-- Nonzero Riemann component `R^2_{121} = -f'(r) / (2 r f(r))`. -/
theorem staticSpherical_riemann_2_1_2_1 (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf.continuousOn).riemann 2 1 2 1 x =
      -deriv f (x 1) / (2 * x 1 * f (x 1)) := by
  rw [staticSpherical, (staticSphericalDiag f hf.continuousOn).riemann_diag_swap_pair hx
        (staticSpherical_isSmooth_of hf) 1 2,
      ← staticSpherical, staticSpherical_riemann_1_2_1_2 hf hx]
  simp only [staticSphericalDiag_diag_1, staticSphericalDiag_diag_2]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf0 : f (x 1) ≠ 0 := hx.2.1
  field_simp [hr, hf0]

/-- Nonzero Riemann component `R^3_{131} = -f'(r) / (2 r f(r))`. -/
theorem staticSpherical_riemann_3_1_3_1 (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf.continuousOn).riemann 3 1 3 1 x =
      -deriv f (x 1) / (2 * x 1 * f (x 1)) := by
  rw [staticSpherical, (staticSphericalDiag f hf.continuousOn).riemann_diag_swap_pair hx
        (staticSpherical_isSmooth_of hf) 1 3,
      ← staticSpherical, staticSpherical_riemann_1_3_1_3 hf hx]
  simp only [staticSphericalDiag_diag_1, staticSphericalDiag_diag_3]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf0 : f (x 1) ≠ 0 := hx.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  field_simp [hr, hf0, hsin]

/-- Nonzero Riemann component `R^3_{232} = 1 - f(r)`. -/
theorem staticSpherical_riemann_3_2_3_2 (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf.continuousOn).riemann 3 2 3 2 x = 1 - f (x 1) := by
  rw [staticSpherical, (staticSphericalDiag f hf.continuousOn).riemann_diag_swap_pair hx
        (staticSpherical_isSmooth_of hf) 2 3,
      ← staticSpherical, staticSpherical_riemann_2_3_2_3 hf hx]
  simp only [staticSphericalDiag_diag_2, staticSphericalDiag_diag_3]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  field_simp [hr, hsin]

private theorem ss_riemann_triple_zero (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) {i j l : Fin 4}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    (staticSpherical f hf.continuousOn).riemann i j i l x = 0 := by
  have hfd : DifferentiableAt ℝ f (x 1) := differentiableAt_of_contDiffOn_pos hf hx.1
  rw [staticSpherical, (staticSphericalDiag f hf.continuousOn).riemann_diag_three_distinct hx hij hil hjl]
  change -partialDeriv l ((staticSpherical f hf.continuousOn).christoffel i i j) x +
    (staticSpherical f hf.continuousOn).christoffel i i l x *
      (staticSpherical f hf.continuousOn).christoffel l l j x +
    (staticSpherical f hf.continuousOn).christoffel i i j x *
      (staticSpherical f hf.continuousOn).christoffel j l j x -
    (staticSpherical f hf.continuousOn).christoffel i i l x *
      (staticSpherical f hf.continuousOn).christoffel i i j x = 0
  have hd : partialDeriv l ((staticSpherical f hf.continuousOn).christoffel i i j) x = 0 := by
    by_cases hsup : staticSphericalChristoffelSupport i i j
    · rcases hsup with ⟨rfl, ⟨_, rfl⟩ | ⟨h01, _⟩⟩ | ⟨rfl, ⟨h10, _⟩ | ⟨_, rfl⟩ | ⟨h12, _⟩ | ⟨h13, _⟩⟩ |
        ⟨rfl, ⟨h21, _⟩ | ⟨_, rfl⟩ | ⟨h23, _⟩⟩ | ⟨rfl, ⟨h31, _⟩ | ⟨_, rfl⟩ | ⟨h32, _⟩ | ⟨_, rfl⟩⟩
      · rw [partialDeriv_congr_on l (isOpen_staticSphericalDomain hf.continuousOn) hx
          (fun _ hy => staticSpherical_christoffel_0_0_1 hy (differentiableAt_of_contDiffOn_pos hf hy.1)),
          ss_partialDeriv_gamma_0_0_1 hf hx l]
        exact ite_eq_right_iff.mpr fun h => absurd h hjl
      · exact absurd h01 (by decide)
      · exact absurd h10 (by decide)
      · exact absurd rfl hij
      · exact absurd h12 (by decide)
      · exact absurd h13 (by decide)
      · exact absurd h21 (by decide)
      · rw [partialDeriv_congr_on l (isOpen_staticSphericalDomain hf.continuousOn) hx
          (fun _ hy => staticSpherical_christoffel_2_2_1 hy), ss_partialDeriv_inv_r hx.1.ne' l]
        exact ite_eq_right_iff.mpr fun h => absurd h hjl
      · exact absurd h23 (by decide)
      · exact absurd h31 (by decide)
      · rw [partialDeriv_congr_on l (isOpen_staticSphericalDomain hf.continuousOn) hx
          (fun _ hy => staticSpherical_christoffel_3_3_1 hy), ss_partialDeriv_inv_r hx.1.ne' l]
        exact ite_eq_right_iff.mpr fun h => absurd h hjl
      · exact absurd h32 (by decide)
      · rw [partialDeriv_congr_on l (isOpen_staticSphericalDomain hf.continuousOn) hx
          (fun _ hy => staticSpherical_christoffel_3_3_2 hy), ss_partialDeriv_cot_theta hx.2.2 l]
        exact ite_eq_right_iff.mpr fun h => absurd h hjl
    · exact ss_partialDeriv_christoffel_zero hf hx l hsup
  rw [hd, (staticSpherical f hf.continuousOn).christoffel_symm hx j l j]
  have h1_zero : ∀ b : Fin 4, b ≠ 1 → (staticSpherical f hf.continuousOn).christoffel 1 1 b x = 0 := by
    intro b hb
    refine staticSpherical_christoffel_eq_zero hx hfd ?_
    match b with
    | 0 => simp [staticSphericalChristoffelSupport]
    | 1 => exact absurd rfl hb
    | 2 => simp [staticSphericalChristoffelSupport]
    | 3 => simp [staticSphericalChristoffelSupport]
  have h0_zero : ∀ b : Fin 4, b ≠ 1 → (staticSpherical f hf.continuousOn).christoffel 0 0 b x = 0 := by
    intro b hb
    refine staticSpherical_christoffel_eq_zero hx hfd ?_
    match b with
    | 0 => simp [staticSphericalChristoffelSupport]
    | 1 => exact absurd rfl hb
    | 2 => simp [staticSphericalChristoffelSupport]
    | 3 => simp [staticSphericalChristoffelSupport]
  have h2_zero : ∀ b : Fin 4, b ≠ 1 → (staticSpherical f hf.continuousOn).christoffel 2 2 b x = 0 := by
    intro b hb
    refine staticSpherical_christoffel_eq_zero hx hfd ?_
    match b with
    | 0 => simp [staticSphericalChristoffelSupport]
    | 1 => exact absurd rfl hb
    | 2 => simp [staticSphericalChristoffelSupport]
    | 3 => simp [staticSphericalChristoffelSupport]
  have h3_zero : (staticSpherical f hf.continuousOn).christoffel 3 3 0 x = 0 :=
    staticSpherical_christoffel_eq_zero hx hfd (by simp [staticSphericalChristoffelSupport])
  match i with
  | 0 =>
    by_cases hj1 : j = 1
    · subst hj1
      rw [h0_zero l hjl.symm, h1_zero l hjl.symm]; ring
    · by_cases hl1 : l = 1
      · subst hl1
        rw [h0_zero j hj1, h1_zero j hj1]; ring
      · rw [h0_zero j hj1, h0_zero l hl1]; ring
  | 1 =>
    rw [h1_zero j hij.symm, h1_zero l hil.symm]; ring
  | 2 =>
    by_cases hj1 : j = 1
    · subst hj1
      rw [h2_zero l hjl.symm, h1_zero l hjl.symm]; ring
    · by_cases hl1 : l = 1
      · subst hl1
        rw [h2_zero j hj1, h1_zero j hj1]; ring
      · rw [h2_zero j hj1, h2_zero l hl1]; ring
  | 3 =>
    match j with
    | 0 =>
      match l with
      | 0 => exact absurd rfl hjl
      | 1 => rw [h3_zero, h1_zero 0 (by decide)]; ring
      | 2 => rw [h3_zero, h2_zero 0 (by decide)]; ring
      | 3 => exact absurd rfl hil
    | 1 =>
      match l with
      | 0 => rw [h3_zero, h1_zero 0 (by decide)]; ring
      | 1 => exact absurd rfl hjl
      | 2 =>
        rw [staticSpherical_christoffel_3_3_1 hx, staticSpherical_christoffel_3_3_2 hx,
            staticSpherical_christoffel_2_2_1 hx, h1_zero 2 (by decide)]
        ring
      | 3 => exact absurd rfl hil
    | 2 =>
      match l with
      | 0 => rw [h3_zero, h2_zero 0 (by decide)]; ring
      | 1 =>
        rw [staticSpherical_christoffel_3_3_1 hx, staticSpherical_christoffel_3_3_2 hx,
            staticSpherical_christoffel_2_2_1 hx, h1_zero 2 (by decide)]
        ring
      | 2 => exact absurd rfl hjl
      | 3 => exact absurd rfl hil
    | 3 => exact absurd rfl hij

/-- Every Riemann tensor component `R^ρ_{σμν}` vanishes on `staticSphericalDomain f` unless
`ρ ≠ σ` and `{ρ, σ} = {μ, ν}` (i.e. `(ρ = μ ∧ σ = ν) ∨ (ρ = ν ∧ σ = μ)`). -/
theorem staticSpherical_riemann_eq_zero (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) {ρ σ μ ν : Fin 4}
    (h : ρ = σ ∨ μ = ν ∨ (¬(ρ = μ ∧ σ = ν) ∧ ¬(ρ = ν ∧ σ = μ))) :
    (staticSpherical f hf.continuousOn).riemann ρ σ μ ν x = 0 := by
  have hs : (staticSpherical f hf.continuousOn).IsSmooth 2 := staticSpherical_isSmooth_of hf
  rcases h with rfl | rfl | ⟨h1, h2⟩
  · exact (staticSphericalDiag f hf.continuousOn).riemann_diag_first_eq_zero hx hs ρ μ ν
  · exact (staticSphericalDiag f hf.continuousOn).riemann_diag_self_zero ρ σ μ x
  · by_cases hρσ : ρ = σ
    · subst hρσ
      exact (staticSphericalDiag f hf.continuousOn).riemann_diag_first_eq_zero hx hs ρ μ ν
    · by_cases hμν : μ = ν
      · subst hμν
        exact (staticSphericalDiag f hf.continuousOn).riemann_diag_self_zero ρ σ μ x
      · by_cases hρμ : ρ = μ
        · subst hρμ
          have hσν : σ ≠ ν := fun h' => h1 ⟨rfl, h'⟩
          exact ss_riemann_triple_zero hf hx hρσ hμν hσν
        · by_cases hρν : ρ = ν
          · subst hρν
            have hσμ : σ ≠ μ := fun h' => h2 ⟨rfl, h'⟩
            rw [(staticSpherical f hf.continuousOn).riemann_antisymm_last ρ σ μ ρ x,
                ss_riemann_triple_zero hf hx hρσ (Ne.symm hμν) hσμ, neg_zero]
          · by_cases hσμ : σ = μ
            · subst hσμ
              rw [staticSpherical, (staticSphericalDiag f hf.continuousOn).riemann_diag_swap_first hx hs σ ρ σ ν,
                  ← staticSpherical, ss_riemann_triple_zero hf hx (Ne.symm hρσ) hμν hρν, mul_zero]
            · by_cases hσν : σ = ν
              · subst hσν
                rw [(staticSpherical f hf.continuousOn).riemann_antisymm_last ρ σ μ σ x,
                    staticSpherical, (staticSphericalDiag f hf.continuousOn).riemann_diag_swap_first hx hs σ ρ σ μ,
                    ← staticSpherical, ss_riemann_triple_zero hf hx (Ne.symm hρσ) (Ne.symm hμν) hρμ,
                    mul_zero, neg_zero]
              · exact (staticSphericalDiag f hf.continuousOn).riemann_diag_all_ne hx hρσ hρμ hρν hσμ hσν hμν

end RiemannTensor

section RicciScalarEinstein

variable {f : ℝ → ℝ} {x : Fin 4 → ℝ}

/-- Time-time Ricci component `R_{00} = f(r) (f''(r) / 2 + f'(r) / r)`. -/
theorem staticSpherical_ricci_0_0 (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf.continuousOn).ricci 0 0 x =
      f (x 1) * (deriv (deriv f) (x 1) / 2 + deriv f (x 1) / x 1) := by
  have h00 : (staticSpherical f hf.continuousOn).riemann 0 0 0 0 x = 0 :=
    (staticSphericalDiag f hf.continuousOn).riemann_diag_self_zero 0 0 0 x
  change ∑ ρ : Fin 4, (staticSpherical f hf.continuousOn).riemann ρ 0 ρ 0 x = _
  rw [Fin.sum_univ_four, h00,
      staticSpherical_riemann_1_0_1_0 hf hx,
      staticSpherical_riemann_2_0_2_0 hf hx,
      staticSpherical_riemann_3_0_3_0 hf hx]
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]
  ring

/-- Radial Ricci component `R_{11} = -(f''(r) / 2 + f'(r) / r) / f(r)`. -/
theorem staticSpherical_ricci_1_1 (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf.continuousOn).ricci 1 1 x =
      -(deriv (deriv f) (x 1) / 2 + deriv f (x 1) / x 1) / f (x 1) := by
  have h11 : (staticSpherical f hf.continuousOn).riemann 1 1 1 1 x = 0 :=
    (staticSphericalDiag f hf.continuousOn).riemann_diag_self_zero 1 1 1 x
  change ∑ ρ : Fin 4, (staticSpherical f hf.continuousOn).riemann ρ 1 ρ 1 x = _
  rw [Fin.sum_univ_four,
      staticSpherical_riemann_0_1_0_1 hf hx, h11,
      staticSpherical_riemann_2_1_2_1 hf hx,
      staticSpherical_riemann_3_1_3_1 hf hx]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf0 : f (x 1) ≠ 0 := hx.2.1
  field_simp [hr, hf0]
  ring

/-- Polar Ricci component `R_{22} = 1 - f(r) - r f'(r)`. -/
theorem staticSpherical_ricci_2_2 (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf.continuousOn).ricci 2 2 x =
      1 - f (x 1) - x 1 * deriv f (x 1) := by
  have h22 : (staticSpherical f hf.continuousOn).riemann 2 2 2 2 x = 0 :=
    (staticSphericalDiag f hf.continuousOn).riemann_diag_self_zero 2 2 2 x
  change ∑ ρ : Fin 4, (staticSpherical f hf.continuousOn).riemann ρ 2 ρ 2 x = _
  rw [Fin.sum_univ_four,
      staticSpherical_riemann_0_2_0_2 hf hx,
      staticSpherical_riemann_1_2_1_2 hf hx, h22,
      staticSpherical_riemann_3_2_3_2 hf hx]
  ring

/-- Azimuthal Ricci component `R_{33} = (1 - f(r) - r f'(r)) sin² θ`. -/
theorem staticSpherical_ricci_3_3 (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf.continuousOn).ricci 3 3 x =
      (1 - f (x 1) - x 1 * deriv f (x 1)) * Real.sin (x 2) ^ 2 := by
  have h33 : (staticSpherical f hf.continuousOn).riemann 3 3 3 3 x = 0 :=
    (staticSphericalDiag f hf.continuousOn).riemann_diag_self_zero 3 3 3 x
  change ∑ ρ : Fin 4, (staticSpherical f hf.continuousOn).riemann ρ 3 ρ 3 x = _
  rw [Fin.sum_univ_four,
      staticSpherical_riemann_0_3_0_3 hf hx,
      staticSpherical_riemann_1_3_1_3 hf hx,
      staticSpherical_riemann_2_3_2_3 hf hx, h33]
  ring

/-- Off-diagonal components of the Ricci tensor vanish: `R_{μν} = 0` for `μ ≠ ν`. -/
theorem staticSpherical_ricci_offDiag (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (staticSpherical f hf.continuousOn).ricci μ ν x = 0 := by
  change ∑ ρ : Fin 4, (staticSpherical f hf.continuousOn).riemann ρ μ ρ ν x = 0
  refine Finset.sum_eq_zero fun ρ _ => ?_
  refine staticSpherical_riemann_eq_zero hf hx (Or.inr (Or.inr ⟨?_, ?_⟩))
  · intro h; exact hμν h.2
  · intro h; exact hμν (h.2.trans h.1)

/-- The Ricci scalar curvature of a 4D static spherically symmetric spacetime:
`R = -f''(r) - 4 f'(r) / r + 2 (1 - f(r)) / r²`. -/
theorem staticSpherical_scalarCurvature (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf.continuousOn).scalarCurvature x =
      -deriv (deriv f) (x 1) - 4 * deriv f (x 1) / x 1 + 2 * (1 - f (x 1)) / (x 1) ^ 2 := by
  have h := (staticSphericalDiag f hf.continuousOn).scalarCurvature_diag hx
  change (staticSpherical f hf.continuousOn).scalarCurvature x =
    ∑ i : Fin 4, ((staticSphericalDiag f hf.continuousOn).diag i x)⁻¹ *
      (staticSpherical f hf.continuousOn).ricci i i x at h
  rw [h, Fin.sum_univ_four,
      staticSpherical_ricci_0_0 hf hx, staticSpherical_ricci_1_1 hf hx,
      staticSpherical_ricci_2_2 hf hx, staticSpherical_ricci_3_3 hf hx]
  simp only [staticSphericalDiag_diag_0, staticSphericalDiag_diag_1,
    staticSphericalDiag_diag_2, staticSphericalDiag_diag_3, inv_inv]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf0 : f (x 1) ≠ 0 := hx.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  field_simp [hr, hf0, hsin]
  ring

/-- Time-time Einstein component `G_{00} = f(r) (1 - f(r) - r f'(r)) / r²`. -/
theorem staticSpherical_einstein_0_0 (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf.continuousOn).einstein 0 0 x =
      f (x 1) * (1 - f (x 1) - x 1 * deriv f (x 1)) / (x 1) ^ 2 := by
  rw [staticSpherical, (staticSphericalDiag f hf.continuousOn).einstein_diag_self 0 x,
      ← staticSpherical, staticSpherical_ricci_0_0 hf hx, staticSpherical_scalarCurvature hf hx,
      staticSphericalDiag_diag_0]
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]
  ring

/-- Radial Einstein component `G_{11} = -(1 - f(r) - r f'(r)) / (f(r) r²)`. -/
theorem staticSpherical_einstein_1_1 (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf.continuousOn).einstein 1 1 x =
      -(1 - f (x 1) - x 1 * deriv f (x 1)) / (f (x 1) * (x 1) ^ 2) := by
  rw [staticSpherical, (staticSphericalDiag f hf.continuousOn).einstein_diag_self 1 x,
      ← staticSpherical, staticSpherical_ricci_1_1 hf hx, staticSpherical_scalarCurvature hf hx,
      staticSphericalDiag_diag_1]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf0 : f (x 1) ≠ 0 := hx.2.1
  field_simp [hr, hf0]
  ring

/-- Polar Einstein component `G_{22} = r² (f''(r) / 2 + f'(r) / r)`. -/
theorem staticSpherical_einstein_2_2 (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf.continuousOn).einstein 2 2 x =
      (x 1) ^ 2 * (deriv (deriv f) (x 1) / 2 + deriv f (x 1) / x 1) := by
  rw [staticSpherical, (staticSphericalDiag f hf.continuousOn).einstein_diag_self 2 x,
      ← staticSpherical, staticSpherical_ricci_2_2 hf hx, staticSpherical_scalarCurvature hf hx,
      staticSphericalDiag_diag_2]
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]
  ring

/-- Azimuthal Einstein component `G_{33} = r² (f''(r) / 2 + f'(r) / r) sin² θ`. -/
theorem staticSpherical_einstein_3_3 (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf.continuousOn).einstein 3 3 x =
      (x 1) ^ 2 * (deriv (deriv f) (x 1) / 2 + deriv f (x 1) / x 1) * Real.sin (x 2) ^ 2 := by
  rw [staticSpherical, (staticSphericalDiag f hf.continuousOn).einstein_diag_self 3 x,
      ← staticSpherical, staticSpherical_ricci_3_3 hf hx, staticSpherical_scalarCurvature hf hx,
      staticSphericalDiag_diag_3]
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]
  ring

/-- Off-diagonal components of the Einstein tensor vanish: `G_{μν} = 0` for `μ ≠ ν`. -/
theorem staticSpherical_einstein_offDiag (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (staticSpherical f hf.continuousOn).einstein μ ν x = 0 := by
  rw [staticSpherical, (staticSphericalDiag f hf.continuousOn).einstein_diag_offDiag hμν x,
      ← staticSpherical, staticSpherical_ricci_offDiag hf hx hμν]

end RicciScalarEinstein

section Kretschmann

variable {f : ℝ → ℝ} {x : Fin 4 → ℝ}

/-- The Kretschmann scalar curvature invariant of a 4D static spherically symmetric spacetime:
`K = (f''(r))² + 4 (f'(r))² / r² + 4 (1 - f(r))² / r⁴`. -/
theorem staticSpherical_kretschmann (hf : ContDiffOn ℝ 2 f {r | 0 < r})
    (hx : x ∈ staticSphericalDomain f) :
    (staticSpherical f hf.continuousOn).kretschmann x =
      deriv (deriv f) (x 1) ^ 2 +
      4 * deriv f (x 1) ^ 2 / (x 1) ^ 2 +
      4 * (1 - f (x 1)) ^ 2 / (x 1) ^ 4 := by
  rw [staticSpherical,
      (staticSphericalDiag f hf.continuousOn).kretschmann_diag_of_pair_only_four hx
        (staticSpherical_isSmooth_of hf)
        (fun ρ σ μ ν _ _ h1 h2 => staticSpherical_riemann_eq_zero hf hx (Or.inr (Or.inr ⟨h1, h2⟩)))]
  change 4 * (((staticSpherical f hf.continuousOn).riemann 0 1 0 1 x /
      (staticSphericalDiag f hf.continuousOn).diag 1 x) ^ 2 +
    ((staticSpherical f hf.continuousOn).riemann 0 2 0 2 x /
      (staticSphericalDiag f hf.continuousOn).diag 2 x) ^ 2 +
    ((staticSpherical f hf.continuousOn).riemann 0 3 0 3 x /
      (staticSphericalDiag f hf.continuousOn).diag 3 x) ^ 2 +
    ((staticSpherical f hf.continuousOn).riemann 1 2 1 2 x /
      (staticSphericalDiag f hf.continuousOn).diag 2 x) ^ 2 +
    ((staticSpherical f hf.continuousOn).riemann 1 3 1 3 x /
      (staticSphericalDiag f hf.continuousOn).diag 3 x) ^ 2 +
    ((staticSpherical f hf.continuousOn).riemann 2 3 2 3 x /
      (staticSphericalDiag f hf.continuousOn).diag 3 x) ^ 2) = _
  rw [staticSpherical_riemann_0_1_0_1 hf hx, staticSpherical_riemann_0_2_0_2 hf hx,
      staticSpherical_riemann_0_3_0_3 hf hx, staticSpherical_riemann_1_2_1_2 hf hx,
      staticSpherical_riemann_1_3_1_3 hf hx, staticSpherical_riemann_2_3_2_3 hf hx]
  simp only [staticSphericalDiag_diag_1, staticSphericalDiag_diag_2, staticSphericalDiag_diag_3]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf0 : f (x 1) ≠ 0 := hx.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  field_simp [hr, hf0, hsin]
  ring

end Kretschmann

end PseudoRiemannian
