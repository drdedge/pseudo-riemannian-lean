import PseudoRiemannian.Solutions.StaticSpherical
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The 4D Reissner–Nordström Electrovacuum Solution

This file formalizes the 4-dimensional Reissner–Nordström charged black-hole metric in
Schwarzschild-like coordinates `(t, r, θ, φ) = (x 0, x 1, x 2, x 3)` with mass `M : ℝ` and
electric charge `Q : ℝ`:

`f(r) = 1 - 2 M / r + Q² / r²`
`ds² = -f(r) dt² + f(r)⁻¹ dr² + r² dθ² + r² sin²(θ) dφ²`

defined on the open coordinate domain
`rnDomain M Q = {x : Fin 4 → ℝ | 0 < x 1 ∧ rnF M Q (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0}`,
by specializing the general static spherically symmetric framework in `StaticSpherical.lean`.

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

private theorem contDiffOn_rnF (M Q : ℝ) (k : WithTop ℕ∞) :
    ContDiffOn ℝ k (rnF M Q) {r | 0 < r} := by
  unfold rnF
  exact (contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id fun (r : ℝ) (hr : 0 < r) => hr.ne')).add
    (contDiffOn_const.div (contDiffOn_id.pow 2) fun (r : ℝ) (hr : 0 < r) => pow_ne_zero 2 hr.ne')

/-- The Reissner–Nordström coordinate domain is open in `Fin 4 → ℝ`. -/
theorem isOpen_rnDomain (M Q : ℝ) : IsOpen (rnDomain M Q) :=
  isOpen_staticSphericalDomain (contDiffOn_rnF M Q 2).continuousOn

/-- The 4D Reissner–Nordström metric as a `DiagonalMetric 4` on `rnDomain M Q`. -/
noncomputable def rnDiag (M Q : ℝ) : DiagonalMetric 4 :=
  staticSphericalDiag (rnF M Q) (contDiffOn_rnF M Q 2).continuousOn

/-- The 4D Reissner–Nordström metric as a `MetricField 4` on `rnDomain M Q`. -/
noncomputable def reissnerNordstrom (M Q : ℝ) : MetricField 4 :=
  (rnDiag M Q).toMetricField

private theorem rn_eq (M Q : ℝ) :
    reissnerNordstrom M Q =
      staticSpherical (rnF M Q) (contDiffOn_rnF M Q 2).continuousOn := rfl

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

/-- The Reissner–Nordström metric is `C^k` on `rnDomain M Q` for every smoothness order `k`. -/
theorem rn_isSmooth (M Q : ℝ) (k : WithTop ℕ∞) :
    (reissnerNordstrom M Q).IsSmooth k :=
  staticSpherical_isSmooth_of (contDiffOn_rnF M Q k)

end DomainAndMetric

section DerivHelpers

private theorem hasDerivAt_rnF (M Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (rnF M Q) (2 * (M * r - Q ^ 2) / r ^ 3) r := by
  unfold rnF
  have h1 : HasDerivAt (fun u : ℝ => 2 * M / u) (-(2 * M / r ^ 2)) r := by
    simpa [div_eq_mul_inv, mul_neg] using (hasDerivAt_inv hr).const_mul (2 * M)
  have h2 : HasDerivAt (fun u : ℝ => Q ^ 2 / u ^ 2) (-(2 * Q ^ 2 / r ^ 3)) r := by
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hdiv := (hasDerivAt_const r (Q ^ 2)).fun_div hsq (pow_ne_zero 2 hr)
    convert hdiv using 1
    field_simp [hr]
    ring
  have htot := ((hasDerivAt_const r (1 : ℝ)).fun_sub h1).fun_add h2
  convert htot using 1
  field_simp [hr]
  ring

private theorem deriv_rnF (M Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (rnF M Q) r = 2 * (M * r - Q ^ 2) / r ^ 3 :=
  (hasDerivAt_rnF M Q hr).deriv

private theorem deriv_deriv_rnF (M Q : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (rnF M Q)) r = (-4 * M * r + 6 * Q ^ 2) / r ^ 4 := by
  have hopen : IsOpen {u : ℝ | 0 < u} := isOpen_lt continuous_const continuous_id
  have heq : deriv (rnF M Q) =ᶠ[nhds r] fun u : ℝ => 2 * (M * u - Q ^ 2) / u ^ 3 :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hr) fun _ hu => deriv_rnF M Q hu.ne'
  have hnum : HasDerivAt (fun u : ℝ => 2 * (M * u - Q ^ 2)) (2 * M) r := by
    have h := (((hasDerivAt_id' r).const_mul M).fun_sub (hasDerivAt_const r (Q ^ 2))).const_mul 2
    convert h using 1
    ring
  have hden : HasDerivAt (fun u : ℝ => u ^ 3) (3 * r ^ 2) r := by
    simpa using hasDerivAt_pow 3 r
  have hdiv : HasDerivAt (fun u : ℝ => 2 * (M * u - Q ^ 2) / u ^ 3)
      ((-4 * M * r + 6 * Q ^ 2) / r ^ 4) r := by
    have h := hnum.fun_div hden (pow_ne_zero 3 hr.ne')
    convert h using 1
    field_simp [hr.ne']
    ring
  exact (hdiv.congr_of_eventuallyEq heq).deriv

end DerivHelpers

section ChristoffelSymbols

variable {M Q : ℝ} {x : Fin 4 → ℝ}

/-- Nonzero Christoffel symbol `Γ^0_{01} = (M r - Q²) / (r³ f)`. -/
theorem rn_christoffel_0_0_1 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).christoffel 0 0 1 x =
      (M * x 1 - Q ^ 2) / ((x 1) ^ 3 * rnF M Q (x 1)) := by
  rw [rn_eq,
      staticSpherical_christoffel_0_0_1 hx (hasDerivAt_rnF M Q hx.1.ne').differentiableAt,
      deriv_rnF M Q hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : rnF M Q (x 1) ≠ 0 := hx.2.1
  field_simp [hr, hf]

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
  rw [rn_eq,
      staticSpherical_christoffel_1_0_0 hx (hasDerivAt_rnF M Q hx.1.ne').differentiableAt,
      deriv_rnF M Q hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]

/-- Nonzero Christoffel symbol `Γ^1_{11} = -(M r - Q²) / (r³ f)`. -/
theorem rn_christoffel_1_1_1 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).christoffel 1 1 1 x =
      -(M * x 1 - Q ^ 2) / ((x 1) ^ 3 * rnF M Q (x 1)) := by
  rw [rn_eq,
      staticSpherical_christoffel_1_1_1 hx (hasDerivAt_rnF M Q hx.1.ne').differentiableAt,
      deriv_rnF M Q hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : rnF M Q (x 1) ≠ 0 := hx.2.1
  field_simp [hr, hf]

/-- Nonzero Christoffel symbol `Γ^1_{22} = -r f`. -/
theorem rn_christoffel_1_2_2 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).christoffel 1 2 2 x = -(x 1 * rnF M Q (x 1)) :=
  staticSpherical_christoffel_1_2_2 hx

/-- Nonzero Christoffel symbol `Γ^1_{33} = -r f sin² θ`. -/
theorem rn_christoffel_1_3_3 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).christoffel 1 3 3 x =
      -(x 1 * rnF M Q (x 1) * Real.sin (x 2) ^ 2) :=
  staticSpherical_christoffel_1_3_3 hx

/-- Nonzero Christoffel symbol `Γ^2_{12} = 1 / r`. -/
theorem rn_christoffel_2_1_2 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).christoffel 2 1 2 x = (x 1)⁻¹ :=
  staticSpherical_christoffel_2_1_2 hx

/-- Nonzero Christoffel symbol `Γ^2_{21} = 1 / r`. -/
theorem rn_christoffel_2_2_1 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).christoffel 2 2 1 x = (x 1)⁻¹ :=
  staticSpherical_christoffel_2_2_1 hx

/-- Nonzero Christoffel symbol `Γ^2_{33} = -sin θ cos θ`. -/
theorem rn_christoffel_2_3_3 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).christoffel 2 3 3 x = -(Real.sin (x 2) * Real.cos (x 2)) :=
  staticSpherical_christoffel_2_3_3 hx

/-- Nonzero Christoffel symbol `Γ^3_{13} = 1 / r`. -/
theorem rn_christoffel_3_1_3 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).christoffel 3 1 3 x = (x 1)⁻¹ :=
  staticSpherical_christoffel_3_1_3 hx

/-- Nonzero Christoffel symbol `Γ^3_{31} = 1 / r`. -/
theorem rn_christoffel_3_3_1 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).christoffel 3 3 1 x = (x 1)⁻¹ :=
  staticSpherical_christoffel_3_3_1 hx

/-- Nonzero Christoffel symbol `Γ^3_{23} = cos θ / sin θ`. -/
theorem rn_christoffel_3_2_3 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).christoffel 3 2 3 x = Real.cos (x 2) / Real.sin (x 2) :=
  staticSpherical_christoffel_3_2_3 hx

/-- Nonzero Christoffel symbol `Γ^3_{32} = cos θ / sin θ`. -/
theorem rn_christoffel_3_3_2 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).christoffel 3 3 2 x = Real.cos (x 2) / Real.sin (x 2) :=
  staticSpherical_christoffel_3_3_2 hx

/-- Predicate identifying the 13 index triples `(i, j, k)` where the Reissner–Nordström Christoffel
symbol `Γ^i_{jk}` is generically nonzero. -/
def rnChristoffelSupport (i j k : Fin 4) : Prop :=
  staticSphericalChristoffelSupport i j k

/-- All Reissner–Nordström Christoffel symbols outside `rnChristoffelSupport` vanish on
`rnDomain M Q`. -/
theorem rn_christoffel_eq_zero (hx : x ∈ rnDomain M Q)
    {i j k : Fin 4} (h : ¬rnChristoffelSupport i j k) :
    (reissnerNordstrom M Q).christoffel i j k x = 0 :=
  staticSpherical_christoffel_eq_zero hx (hasDerivAt_rnF M Q hx.1.ne').differentiableAt h

end ChristoffelSymbols

section RiemannTensor

variable {M Q : ℝ} {x : Fin 4 → ℝ}

/-- Nonzero Riemann component `R^0_{101} = (2 M r - 3 Q²) / (r⁴ f)`. -/
theorem rn_riemann_0_1_0_1 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).riemann 0 1 0 1 x =
      (2 * M * x 1 - 3 * Q ^ 2) / ((x 1) ^ 4 * rnF M Q (x 1)) := by
  rw [rn_eq,
      staticSpherical_riemann_0_1_0_1 (contDiffOn_rnF M Q 2) hx,
      deriv_deriv_rnF M Q hx.1]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : rnF M Q (x 1) ≠ 0 := hx.2.1
  field_simp [hr, hf]
  ring

/-- Nonzero Riemann component `R^0_{202} = -(M r - Q²) / r²`. -/
theorem rn_riemann_0_2_0_2 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).riemann 0 2 0 2 x = -(M * x 1 - Q ^ 2) / (x 1) ^ 2 := by
  rw [rn_eq,
      staticSpherical_riemann_0_2_0_2 (contDiffOn_rnF M Q 2) hx,
      deriv_rnF M Q hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]

/-- Nonzero Riemann component `R^0_{303} = -((M r - Q²) / r²) sin² θ`. -/
theorem rn_riemann_0_3_0_3 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).riemann 0 3 0 3 x =
      -((M * x 1 - Q ^ 2) / (x 1) ^ 2 * Real.sin (x 2) ^ 2) := by
  rw [rn_eq,
      staticSpherical_riemann_0_3_0_3 (contDiffOn_rnF M Q 2) hx,
      deriv_rnF M Q hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]

/-- Nonzero Riemann component `R^1_{212} = -(M r - Q²) / r²`. -/
theorem rn_riemann_1_2_1_2 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).riemann 1 2 1 2 x = -(M * x 1 - Q ^ 2) / (x 1) ^ 2 := by
  rw [rn_eq,
      staticSpherical_riemann_1_2_1_2 (contDiffOn_rnF M Q 2) hx,
      deriv_rnF M Q hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]

/-- Nonzero Riemann component `R^1_{313} = -((M r - Q²) / r²) sin² θ`. -/
theorem rn_riemann_1_3_1_3 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).riemann 1 3 1 3 x =
      -((M * x 1 - Q ^ 2) / (x 1) ^ 2 * Real.sin (x 2) ^ 2) := by
  rw [rn_eq,
      staticSpherical_riemann_1_3_1_3 (contDiffOn_rnF M Q 2) hx,
      deriv_rnF M Q hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]

/-- Nonzero Riemann component `R^2_{323} = ((2 M r - Q²) / r²) sin² θ`. -/
theorem rn_riemann_2_3_2_3 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).riemann 2 3 2 3 x =
      (2 * M * x 1 - Q ^ 2) / (x 1) ^ 2 * Real.sin (x 2) ^ 2 := by
  rw [rn_eq,
      staticSpherical_riemann_2_3_2_3 (contDiffOn_rnF M Q 2) hx]
  unfold rnF
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]
  ring

/-- Nonzero Riemann component `R^1_{010} = -(2 M r - 3 Q²) f / r⁴`. -/
theorem rn_riemann_1_0_1_0 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).riemann 1 0 1 0 x =
      -(2 * M * x 1 - 3 * Q ^ 2) * rnF M Q (x 1) / (x 1) ^ 4 := by
  rw [rn_eq,
      staticSpherical_riemann_1_0_1_0 (contDiffOn_rnF M Q 2) hx,
      deriv_deriv_rnF M Q hx.1]
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]
  ring

/-- Nonzero Riemann component `R^2_{020} = (M r - Q²) f / r⁴`. -/
theorem rn_riemann_2_0_2_0 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).riemann 2 0 2 0 x =
      (M * x 1 - Q ^ 2) * rnF M Q (x 1) / (x 1) ^ 4 := by
  rw [rn_eq,
      staticSpherical_riemann_2_0_2_0 (contDiffOn_rnF M Q 2) hx,
      deriv_rnF M Q hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]

/-- Nonzero Riemann component `R^3_{030} = (M r - Q²) f / r⁴`. -/
theorem rn_riemann_3_0_3_0 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).riemann 3 0 3 0 x =
      (M * x 1 - Q ^ 2) * rnF M Q (x 1) / (x 1) ^ 4 := by
  rw [rn_eq,
      staticSpherical_riemann_3_0_3_0 (contDiffOn_rnF M Q 2) hx,
      deriv_rnF M Q hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]

/-- Nonzero Riemann component `R^2_{121} = -(M r - Q²) / (r⁴ f)`. -/
theorem rn_riemann_2_1_2_1 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).riemann 2 1 2 1 x =
      -(M * x 1 - Q ^ 2) / ((x 1) ^ 4 * rnF M Q (x 1)) := by
  rw [rn_eq,
      staticSpherical_riemann_2_1_2_1 (contDiffOn_rnF M Q 2) hx,
      deriv_rnF M Q hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : rnF M Q (x 1) ≠ 0 := hx.2.1
  field_simp [hr, hf]

/-- Nonzero Riemann component `R^3_{131} = -(M r - Q²) / (r⁴ f)`. -/
theorem rn_riemann_3_1_3_1 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).riemann 3 1 3 1 x =
      -(M * x 1 - Q ^ 2) / ((x 1) ^ 4 * rnF M Q (x 1)) := by
  rw [rn_eq,
      staticSpherical_riemann_3_1_3_1 (contDiffOn_rnF M Q 2) hx,
      deriv_rnF M Q hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : rnF M Q (x 1) ≠ 0 := hx.2.1
  field_simp [hr, hf]

/-- Nonzero Riemann component `R^3_{232} = (2 M r - Q²) / r²`. -/
theorem rn_riemann_3_2_3_2 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).riemann 3 2 3 2 x =
      (2 * M * x 1 - Q ^ 2) / (x 1) ^ 2 := by
  rw [rn_eq,
      staticSpherical_riemann_3_2_3_2 (contDiffOn_rnF M Q 2) hx]
  unfold rnF
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]
  ring

/-- Every Riemann tensor component `R^ρ_{σμν}` vanishes on `rnDomain M Q` unless
`ρ ≠ σ` and `{ρ, σ} = {μ, ν}` (i.e. `(ρ = μ ∧ σ = ν) ∨ (ρ = ν ∧ σ = μ)`). -/
theorem rn_riemann_eq_zero (hx : x ∈ rnDomain M Q)
    {ρ σ μ ν : Fin 4}
    (h : ρ = σ ∨ μ = ν ∨ (¬(ρ = μ ∧ σ = ν) ∧ ¬(ρ = ν ∧ σ = μ))) :
    (reissnerNordstrom M Q).riemann ρ σ μ ν x = 0 :=
  staticSpherical_riemann_eq_zero (contDiffOn_rnF M Q 2) hx h

end RiemannTensor

section RicciScalarEinstein

variable {M Q : ℝ} {x : Fin 4 → ℝ}

/-- Time-time Ricci component `R_{00} = f(r) Q² / r⁴`. -/
theorem rn_ricci_0_0 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).ricci 0 0 x = rnF M Q (x 1) * Q ^ 2 / (x 1) ^ 4 := by
  have hr : x 1 ≠ 0 := hx.1.ne'
  rw [rn_eq,
      staticSpherical_ricci_0_0 (contDiffOn_rnF M Q 2) hx,
      deriv_rnF M Q hr, deriv_deriv_rnF M Q hx.1]
  field_simp [hr]
  ring

/-- Radial Ricci component `R_{11} = -Q² / (f(r) r⁴)`. -/
theorem rn_ricci_1_1 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).ricci 1 1 x = -Q ^ 2 / (rnF M Q (x 1) * (x 1) ^ 4) := by
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : rnF M Q (x 1) ≠ 0 := hx.2.1
  rw [rn_eq,
      staticSpherical_ricci_1_1 (contDiffOn_rnF M Q 2) hx,
      deriv_rnF M Q hr, deriv_deriv_rnF M Q hx.1]
  field_simp [hr, hf]
  ring

/-- Polar Ricci component `R_{22} = Q² / r²`. -/
theorem rn_ricci_2_2 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).ricci 2 2 x = Q ^ 2 / (x 1) ^ 2 := by
  have hr : x 1 ≠ 0 := hx.1.ne'
  rw [rn_eq,
      staticSpherical_ricci_2_2 (contDiffOn_rnF M Q 2) hx,
      deriv_rnF M Q hr]
  unfold rnF
  field_simp [hr]
  ring

/-- Azimuthal Ricci component `R_{33} = Q² sin² θ / r²`. -/
theorem rn_ricci_3_3 (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).ricci 3 3 x = Q ^ 2 * Real.sin (x 2) ^ 2 / (x 1) ^ 2 := by
  have hr : x 1 ≠ 0 := hx.1.ne'
  rw [rn_eq,
      staticSpherical_ricci_3_3 (contDiffOn_rnF M Q 2) hx,
      deriv_rnF M Q hr]
  unfold rnF
  field_simp [hr]
  ring

/-- Off-diagonal components of the Reissner–Nordström Ricci tensor vanish:
`R_{μν} = 0` for `μ ≠ ν`. -/
theorem rn_ricci_offDiag (hx : x ∈ rnDomain M Q) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (reissnerNordstrom M Q).ricci μ ν x = 0 :=
  staticSpherical_ricci_offDiag (contDiffOn_rnF M Q 2) hx hμν

/-- The Reissner–Nordström metric has vanishing Ricci scalar curvature (`R = 0`) on
`rnDomain M Q`. -/
theorem rn_scalarCurvature_zero (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).scalarCurvature x = 0 := by
  have hr : x 1 ≠ 0 := hx.1.ne'
  rw [rn_eq,
      staticSpherical_scalarCurvature (contDiffOn_rnF M Q 2) hx,
      deriv_rnF M Q hr, deriv_deriv_rnF M Q hx.1]
  unfold rnF
  field_simp [hr]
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

/-- The Kretschmann scalar curvature invariant of the 4D Reissner–Nordström metric is
`K = 48 M² / r⁶ - 96 M Q² / r⁷ + 56 Q⁴ / r⁸` everywhere on `rnDomain M Q`. -/
theorem rn_kretschmann (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).kretschmann x =
      48 * M ^ 2 / (x 1) ^ 6 - 96 * M * Q ^ 2 / (x 1) ^ 7 + 56 * Q ^ 4 / (x 1) ^ 8 := by
  have hr : x 1 ≠ 0 := hx.1.ne'
  rw [rn_eq,
      staticSpherical_kretschmann (contDiffOn_rnF M Q 2) hx,
      deriv_rnF M Q hr, deriv_deriv_rnF M Q hx.1]
  unfold rnF
  field_simp [hr]
  ring

end Kretschmann

end PseudoRiemannian
