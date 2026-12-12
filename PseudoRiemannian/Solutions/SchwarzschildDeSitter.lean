import PseudoRiemannian.Solutions.StaticSpherical
import PseudoRiemannian.Solutions.Schwarzschild

/-!
# The 4D Schwarzschild–de Sitter (Kottler) Solution

This file formalizes the 4-dimensional Schwarzschild–de Sitter (Kottler) spacetime in static
spherical coordinates `(t, r, θ, φ) = (x 0, x 1, x 2, x 3)` with mass parameter `M : ℝ` and
cosmological constant `Λ : ℝ`:

`f(r) = 1 - 2 M / r - Λ r² / 3`
`ds² = -f(r) dt² + f(r)⁻¹ dr² + r² dθ² + r² sin²(θ) dφ²`

defined on the unified open coordinate domain
`sdsDomain M Λ = {x : Fin 4 → ℝ | 0 < x 1 ∧ sdsF M Λ (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0}`,
by specializing the general static spherically symmetric framework in `StaticSpherical.lean`.

## Main results

* `sdsF`, `sdsDomain`, `sdsDiag`, `schwarzschildDeSitter`: lapse function, unified open domain,
  diagonal metric, and `MetricField 4`
* `sds_isSmooth_of`, `sds_isSmooth`: smoothness of all orders on `sdsDomain M Λ`
* Explicit formulas for all 13 nonzero Christoffel symbols and vanishing of the remaining 51
* Explicit formulas for all 12 nonzero sectional Riemann components and vanishing of the rest
* `sds_ricci`: `R_{μν} = Λ g_{μν}` (Einstein manifold with cosmological constant `Λ`)
* `sds_scalarCurvature`: `R = 4 Λ`
* `sds_einstein`: `G_{μν} + Λ g_{μν} = 0`
* `sds_kretschmann`: `K = 48 M² / r⁶ + (8 / 3) Λ²`
* `sds_zero_lambda_eq_schwarzschild`: reduction to Schwarzschild at `Λ = 0`
-/

namespace PseudoRiemannian

open scoped ContDiff

section DomainAndMetric

/-- The Schwarzschild–de Sitter metric lapse function `f(r) = 1 - 2 M / r - Λ r² / 3`. -/
noncomputable def sdsF (M Λ r : ℝ) : ℝ :=
  1 - 2 * M / r - Λ * r ^ 2 / 3

/-- The unified open Schwarzschild–de Sitter coordinate domain in `(t, r, θ, φ)` coordinates:
`r > 0`, `f(r) ≠ 0`, and `sin θ ≠ 0`, covering all static and dynamic regions. -/
def sdsDomain (M Λ : ℝ) : Set (Fin 4 → ℝ) :=
  {x | 0 < x 1 ∧ sdsF M Λ (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0}

private theorem contDiffOn_sdsF (M Λ : ℝ) (k : WithTop ℕ∞) :
    ContDiffOn ℝ k (sdsF M Λ) {r | 0 < r} := by
  unfold sdsF
  exact (contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id fun (r : ℝ) (hr : 0 < r) => hr.ne')).sub
    ((contDiffOn_const.mul (contDiffOn_id.pow 2)).div contDiffOn_const fun _ _ => by norm_num)

/-- The Schwarzschild–de Sitter coordinate domain is open in `Fin 4 → ℝ`. -/
theorem isOpen_sdsDomain (M Λ : ℝ) : IsOpen (sdsDomain M Λ) :=
  isOpen_staticSphericalDomain (contDiffOn_sdsF M Λ 2).continuousOn

/-- The 4D Schwarzschild–de Sitter metric as a `DiagonalMetric 4` on `sdsDomain M Λ`. -/
noncomputable def sdsDiag (M Λ : ℝ) : DiagonalMetric 4 :=
  staticSphericalDiag (sdsF M Λ) (contDiffOn_sdsF M Λ 2).continuousOn

/-- The 4D Schwarzschild–de Sitter metric as a `MetricField 4` on `sdsDomain M Λ`. -/
noncomputable def schwarzschildDeSitter (M Λ : ℝ) : MetricField 4 :=
  (sdsDiag M Λ).toMetricField

private theorem sds_eq (M Λ : ℝ) :
    schwarzschildDeSitter M Λ =
      staticSpherical (sdsF M Λ) (contDiffOn_sdsF M Λ 2).continuousOn := rfl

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

/-- The Schwarzschild–de Sitter metric is `C^k` on `sdsDomain M Λ` for every smoothness order `k`. -/
theorem sds_isSmooth_of (M Λ : ℝ) (k : WithTop ℕ∞) :
    (schwarzschildDeSitter M Λ).IsSmooth k :=
  staticSpherical_isSmooth_of (contDiffOn_sdsF M Λ k)

/-- The Schwarzschild–de Sitter metric is `C^2` smooth on `sdsDomain M Λ`. -/
theorem sds_isSmooth (M Λ : ℝ) :
    (schwarzschildDeSitter M Λ).IsSmooth 2 :=
  sds_isSmooth_of M Λ 2

end DomainAndMetric

section DerivHelpers

private theorem hasDerivAt_sdsF (M Λ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (sdsF M Λ) (2 * M / r ^ 2 - 2 * Λ * r / 3) r := by
  unfold sdsF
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

private theorem deriv_sdsF (M Λ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (sdsF M Λ) r = 2 * M / r ^ 2 - 2 * Λ * r / 3 :=
  (hasDerivAt_sdsF M Λ hr).deriv

private theorem deriv_deriv_sdsF (M Λ : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (sdsF M Λ)) r = -4 * M / r ^ 3 - 2 * Λ / 3 := by
  have hopen : IsOpen {u : ℝ | 0 < u} := isOpen_lt continuous_const continuous_id
  have heq : deriv (sdsF M Λ) =ᶠ[nhds r] fun u : ℝ => 2 * M / u ^ 2 - 2 * Λ * u / 3 :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hr) fun _ hu => deriv_sdsF M Λ hu.ne'
  have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h1 : HasDerivAt (fun u : ℝ => 2 * M / u ^ 2) (-4 * M / r ^ 3) r := by
    have h := (hasDerivAt_const r (2 * M)).fun_div hsq (pow_ne_zero 2 hr.ne')
    convert h using 1
    field_simp [hr.ne']
    ring
  have h2 : HasDerivAt (fun u : ℝ => 2 * Λ * u / 3) (2 * Λ / 3) r := by
    have h := ((hasDerivAt_id' r).const_mul (2 * Λ)).div_const 3
    convert h using 1
    ring
  exact ((h1.fun_sub h2).congr_of_eventuallyEq heq).deriv

end DerivHelpers

section ChristoffelSymbols

variable {M Λ : ℝ} {x : Fin 4 → ℝ}

/-- Nonzero Christoffel symbol `Γ^0_{01} = (M / r² - Λ r / 3) / f(r)`. -/
theorem sds_christoffel_0_0_1 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 0 0 1 x =
      (M / (x 1) ^ 2 - Λ * x 1 / 3) / sdsF M Λ (x 1) := by
  rw [sds_eq,
      staticSpherical_christoffel_0_0_1 hx (hasDerivAt_sdsF M Λ hx.1.ne').differentiableAt,
      deriv_sdsF M Λ hx.1.ne']
  have hf : sdsF M Λ (x 1) ≠ 0 := hx.2.1
  field_simp [hf]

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
  rw [sds_eq,
      staticSpherical_christoffel_1_0_0 hx (hasDerivAt_sdsF M Λ hx.1.ne').differentiableAt,
      deriv_sdsF M Λ hx.1.ne']
  ring

/-- Nonzero Christoffel symbol `Γ^1_{11} = -(M / r² - Λ r / 3) / f(r)`. -/
theorem sds_christoffel_1_1_1 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 1 1 1 x =
      -((M / (x 1) ^ 2 - Λ * x 1 / 3) / sdsF M Λ (x 1)) := by
  rw [sds_eq,
      staticSpherical_christoffel_1_1_1 hx (hasDerivAt_sdsF M Λ hx.1.ne').differentiableAt,
      deriv_sdsF M Λ hx.1.ne']
  have hf : sdsF M Λ (x 1) ≠ 0 := hx.2.1
  field_simp [hf]

/-- Nonzero Christoffel symbol `Γ^1_{22} = -r f(r)`. -/
theorem sds_christoffel_1_2_2 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 1 2 2 x = -(x 1 * sdsF M Λ (x 1)) :=
  staticSpherical_christoffel_1_2_2 hx

/-- Nonzero Christoffel symbol `Γ^1_{33} = -r f(r) sin² θ`. -/
theorem sds_christoffel_1_3_3 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 1 3 3 x =
      -(x 1 * sdsF M Λ (x 1) * Real.sin (x 2) ^ 2) :=
  staticSpherical_christoffel_1_3_3 hx

/-- Nonzero Christoffel symbol `Γ^2_{12} = 1 / r`. -/
theorem sds_christoffel_2_1_2 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 2 1 2 x = (x 1)⁻¹ :=
  staticSpherical_christoffel_2_1_2 hx

/-- Nonzero Christoffel symbol `Γ^2_{21} = 1 / r`. -/
theorem sds_christoffel_2_2_1 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 2 2 1 x = (x 1)⁻¹ :=
  staticSpherical_christoffel_2_2_1 hx

/-- Nonzero Christoffel symbol `Γ^2_{33} = -sin θ cos θ`. -/
theorem sds_christoffel_2_3_3 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 2 3 3 x = -(Real.sin (x 2) * Real.cos (x 2)) :=
  staticSpherical_christoffel_2_3_3 hx

/-- Nonzero Christoffel symbol `Γ^3_{13} = 1 / r`. -/
theorem sds_christoffel_3_1_3 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 3 1 3 x = (x 1)⁻¹ :=
  staticSpherical_christoffel_3_1_3 hx

/-- Nonzero Christoffel symbol `Γ^3_{31} = 1 / r`. -/
theorem sds_christoffel_3_3_1 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 3 3 1 x = (x 1)⁻¹ :=
  staticSpherical_christoffel_3_3_1 hx

/-- Nonzero Christoffel symbol `Γ^3_{23} = cos θ / sin θ`. -/
theorem sds_christoffel_3_2_3 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 3 2 3 x = Real.cos (x 2) / Real.sin (x 2) :=
  staticSpherical_christoffel_3_2_3 hx

/-- Nonzero Christoffel symbol `Γ^3_{32} = cos θ / sin θ`. -/
theorem sds_christoffel_3_3_2 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).christoffel 3 3 2 x = Real.cos (x 2) / Real.sin (x 2) :=
  staticSpherical_christoffel_3_3_2 hx

/-- Predicate identifying the 13 index triples `(i, j, k)` where the Schwarzschild–de Sitter
Christoffel symbol `Γ^i_{jk}` is generically nonzero. -/
def sdsChristoffelSupport (i j k : Fin 4) : Prop :=
  staticSphericalChristoffelSupport i j k

/-- All Schwarzschild–de Sitter Christoffel symbols outside `sdsChristoffelSupport` vanish on
`sdsDomain M Λ`. -/
theorem sds_christoffel_eq_zero (hx : x ∈ sdsDomain M Λ)
    {i j k : Fin 4} (h : ¬sdsChristoffelSupport i j k) :
    (schwarzschildDeSitter M Λ).christoffel i j k x = 0 :=
  staticSpherical_christoffel_eq_zero hx (hasDerivAt_sdsF M Λ hx.1.ne').differentiableAt h

end ChristoffelSymbols

section RiemannTensor

variable {M Λ : ℝ} {x : Fin 4 → ℝ}

/-- Nonzero Riemann component `R^0_{101} = (2 M / r³ + Λ / 3) / f(r)`. -/
theorem sds_riemann_0_1_0_1 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).riemann 0 1 0 1 x =
      (2 * M / (x 1) ^ 3 + Λ / 3) / sdsF M Λ (x 1) := by
  rw [sds_eq,
      staticSpherical_riemann_0_1_0_1 (contDiffOn_sdsF M Λ 2) hx,
      deriv_deriv_sdsF M Λ hx.1]
  have hf : sdsF M Λ (x 1) ≠ 0 := hx.2.1
  field_simp [hf]
  ring

/-- Nonzero Riemann component `R^0_{202} = -M / r + Λ r² / 3`. -/
theorem sds_riemann_0_2_0_2 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).riemann 0 2 0 2 x =
      -M / x 1 + Λ * (x 1) ^ 2 / 3 := by
  rw [sds_eq,
      staticSpherical_riemann_0_2_0_2 (contDiffOn_sdsF M Λ 2) hx,
      deriv_sdsF M Λ hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]
  ring

/-- Nonzero Riemann component `R^0_{303} = (-M / r + Λ r² / 3) sin² θ`. -/
theorem sds_riemann_0_3_0_3 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).riemann 0 3 0 3 x =
      (-M / x 1 + Λ * (x 1) ^ 2 / 3) * Real.sin (x 2) ^ 2 := by
  rw [sds_eq,
      staticSpherical_riemann_0_3_0_3 (contDiffOn_sdsF M Λ 2) hx,
      deriv_sdsF M Λ hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]
  ring

/-- Nonzero Riemann component `R^1_{212} = -M / r + Λ r² / 3`. -/
theorem sds_riemann_1_2_1_2 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).riemann 1 2 1 2 x =
      -M / x 1 + Λ * (x 1) ^ 2 / 3 := by
  rw [sds_eq,
      staticSpherical_riemann_1_2_1_2 (contDiffOn_sdsF M Λ 2) hx,
      deriv_sdsF M Λ hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]
  ring

/-- Nonzero Riemann component `R^1_{313} = (-M / r + Λ r² / 3) sin² θ`. -/
theorem sds_riemann_1_3_1_3 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).riemann 1 3 1 3 x =
      (-M / x 1 + Λ * (x 1) ^ 2 / 3) * Real.sin (x 2) ^ 2 := by
  rw [sds_eq,
      staticSpherical_riemann_1_3_1_3 (contDiffOn_sdsF M Λ 2) hx,
      deriv_sdsF M Λ hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]
  ring

/-- Nonzero Riemann component `R^2_{323} = (2 M / r + Λ r² / 3) sin² θ`. -/
theorem sds_riemann_2_3_2_3 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).riemann 2 3 2 3 x =
      (2 * M / x 1 + Λ * (x 1) ^ 2 / 3) * Real.sin (x 2) ^ 2 := by
  rw [sds_eq,
      staticSpherical_riemann_2_3_2_3 (contDiffOn_sdsF M Λ 2) hx]
  unfold sdsF
  ring

/-- Nonzero Riemann component `R^1_{010} = -f(r) (2 M / r³ + Λ / 3)`. -/
theorem sds_riemann_1_0_1_0 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).riemann 1 0 1 0 x =
      -sdsF M Λ (x 1) * (2 * M / (x 1) ^ 3 + Λ / 3) := by
  rw [sds_eq,
      staticSpherical_riemann_1_0_1_0 (contDiffOn_sdsF M Λ 2) hx,
      deriv_deriv_sdsF M Λ hx.1]
  ring

/-- Nonzero Riemann component `R^2_{020} = f(r) (M / r³ - Λ / 3)`. -/
theorem sds_riemann_2_0_2_0 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).riemann 2 0 2 0 x =
      sdsF M Λ (x 1) * (M / (x 1) ^ 3 - Λ / 3) := by
  rw [sds_eq,
      staticSpherical_riemann_2_0_2_0 (contDiffOn_sdsF M Λ 2) hx,
      deriv_sdsF M Λ hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]

/-- Nonzero Riemann component `R^3_{030} = f(r) (M / r³ - Λ / 3)`. -/
theorem sds_riemann_3_0_3_0 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).riemann 3 0 3 0 x =
      sdsF M Λ (x 1) * (M / (x 1) ^ 3 - Λ / 3) := by
  rw [sds_eq,
      staticSpherical_riemann_3_0_3_0 (contDiffOn_sdsF M Λ 2) hx,
      deriv_sdsF M Λ hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]

/-- Nonzero Riemann component `R^2_{121} = (-M / r³ + Λ / 3) / f(r)`. -/
theorem sds_riemann_2_1_2_1 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).riemann 2 1 2 1 x =
      (-M / (x 1) ^ 3 + Λ / 3) / sdsF M Λ (x 1) := by
  rw [sds_eq,
      staticSpherical_riemann_2_1_2_1 (contDiffOn_sdsF M Λ 2) hx,
      deriv_sdsF M Λ hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : sdsF M Λ (x 1) ≠ 0 := hx.2.1
  field_simp [hr, hf]
  ring

/-- Nonzero Riemann component `R^3_{131} = (-M / r³ + Λ / 3) / f(r)`. -/
theorem sds_riemann_3_1_3_1 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).riemann 3 1 3 1 x =
      (-M / (x 1) ^ 3 + Λ / 3) / sdsF M Λ (x 1) := by
  rw [sds_eq,
      staticSpherical_riemann_3_1_3_1 (contDiffOn_sdsF M Λ 2) hx,
      deriv_sdsF M Λ hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : sdsF M Λ (x 1) ≠ 0 := hx.2.1
  field_simp [hr, hf]
  ring

/-- Nonzero Riemann component `R^3_{232} = 2 M / r + Λ r² / 3`. -/
theorem sds_riemann_3_2_3_2 (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).riemann 3 2 3 2 x =
      2 * M / x 1 + Λ * (x 1) ^ 2 / 3 := by
  rw [sds_eq,
      staticSpherical_riemann_3_2_3_2 (contDiffOn_sdsF M Λ 2) hx]
  unfold sdsF
  ring

/-- Every Riemann tensor component `R^ρ_{σμν}` vanishes on `sdsDomain M Λ` unless
`ρ ≠ σ` and `{ρ, σ} = {μ, ν}` (i.e. `(ρ = μ ∧ σ = ν) ∨ (ρ = ν ∧ σ = μ)`). -/
theorem sds_riemann_eq_zero (hx : x ∈ sdsDomain M Λ)
    {ρ σ μ ν : Fin 4}
    (h : ρ = σ ∨ μ = ν ∨ (¬(ρ = μ ∧ σ = ν) ∧ ¬(ρ = ν ∧ σ = μ))) :
    (schwarzschildDeSitter M Λ).riemann ρ σ μ ν x = 0 :=
  staticSpherical_riemann_eq_zero (contDiffOn_sdsF M Λ 2) hx h

end RiemannTensor

section EinsteinEquations

variable {M Λ : ℝ} {x : Fin 4 → ℝ}

/-- Schwarzschild–de Sitter spacetime is an Einstein manifold with cosmological constant `Λ`:
`R_{μν} = Λ g_{μν}` everywhere on `sdsDomain M Λ`. -/
theorem sds_ricci (hx : x ∈ sdsDomain M Λ) (μ ν : Fin 4) :
    (schwarzschildDeSitter M Λ).ricci μ ν x = Λ * (schwarzschildDeSitter M Λ).val x μ ν := by
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : sdsF M Λ (x 1) ≠ 0 := hx.2.1
  by_cases hμν : μ = ν
  · subst hμν
    rw [schwarzschildDeSitter, DiagonalMetric.toMetricField_val_diag, ← schwarzschildDeSitter]
    match μ with
    | 0 =>
      rw [sds_eq,
          staticSpherical_ricci_0_0 (contDiffOn_sdsF M Λ 2) hx,
          deriv_sdsF M Λ hr, deriv_deriv_sdsF M Λ hx.1, sdsDiag_diag_0]
      field_simp [hr]
      ring
    | 1 =>
      rw [sds_eq,
          staticSpherical_ricci_1_1 (contDiffOn_sdsF M Λ 2) hx,
          deriv_sdsF M Λ hr, deriv_deriv_sdsF M Λ hx.1, sdsDiag_diag_1]
      field_simp [hr, hf]
      ring
    | 2 =>
      rw [sds_eq,
          staticSpherical_ricci_2_2 (contDiffOn_sdsF M Λ 2) hx,
          deriv_sdsF M Λ hr, sdsDiag_diag_2]
      unfold sdsF
      field_simp [hr]
      ring
    | 3 =>
      rw [sds_eq,
          staticSpherical_ricci_3_3 (contDiffOn_sdsF M Λ 2) hx,
          deriv_sdsF M Λ hr, sdsDiag_diag_3]
      unfold sdsF
      field_simp [hr]
      ring
  · rw [schwarzschildDeSitter, DiagonalMetric.toMetricField_val_offDiag _ x hμν, mul_zero]
    exact staticSpherical_ricci_offDiag (contDiffOn_sdsF M Λ 2) hx hμν

/-- The Ricci scalar curvature of Schwarzschild–de Sitter spacetime is `R = 4 Λ` on
`sdsDomain M Λ`. -/
theorem sds_scalarCurvature (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).scalarCurvature x = 4 * Λ := by
  have hr : x 1 ≠ 0 := hx.1.ne'
  rw [sds_eq,
      staticSpherical_scalarCurvature (contDiffOn_sdsF M Λ 2) hx,
      deriv_sdsF M Λ hr, deriv_deriv_sdsF M Λ hx.1]
  unfold sdsF
  field_simp [hr]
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

/-- The Kretschmann scalar curvature invariant of the 4D Schwarzschild–de Sitter metric is
`K = 48 M² / r⁶ + (8 / 3) Λ²` everywhere on `sdsDomain M Λ`. -/
theorem sds_kretschmann (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).kretschmann x =
      48 * M ^ 2 / (x 1) ^ 6 + 8 / 3 * Λ ^ 2 := by
  have hr : x 1 ≠ 0 := hx.1.ne'
  rw [sds_eq,
      staticSpherical_kretschmann (contDiffOn_sdsF M Λ 2) hx,
      deriv_sdsF M Λ hr, deriv_deriv_sdsF M Λ hx.1]
  unfold sdsF
  field_simp [hr]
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
