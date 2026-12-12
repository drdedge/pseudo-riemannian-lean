import PseudoRiemannian.Solutions.StaticSpherical

/-!
# The 4D Schwarzschild Vacuum Solution

This file formalizes the 4-dimensional Schwarzschild metric in Schwarzschild coordinates
`(t, r, θ, φ) = (x 0, x 1, x 2, x 3)` with mass parameter `M : ℝ`:

`ds² = -(1 - 2M/r) dt² + (1 - 2M/r)⁻¹ dr² + r² dθ² + r² sin²(θ) dφ²`

defined on the unified open domain
`schwarzschildDomain M = {x : Fin 4 → ℝ | 0 < x 1 ∧ 1 - 2 * M / x 1 ≠ 0 ∧ Real.sin (x 2) ≠ 0}`,
which covers both the exterior region (`r > 2M`) and the black-hole interior (`0 < r < 2M`),
by specializing the general static spherically symmetric framework in `StaticSpherical.lean`.

## Main results

* `schwarzschildDiag`, `schwarzschild`: the diagonal metric and `MetricField 4`
* `schwarzschild_isSmooth`: smoothness of all orders on `schwarzschildDomain M`
* Explicit formulas for all 13 nonzero Christoffel symbols and vanishing of the remaining components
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

private theorem contDiffOn_schwarzschildF (M : ℝ) (k : WithTop ℕ∞) :
    ContDiffOn ℝ k (fun r : ℝ => 1 - 2 * M / r) {r | 0 < r} :=
  contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id fun _ hr => hr.ne')

/-- The Schwarzschild coordinate domain is open in `Fin 4 → ℝ`. -/
theorem isOpen_schwarzschildDomain (M : ℝ) : IsOpen (schwarzschildDomain M) :=
  isOpen_staticSphericalDomain (contDiffOn_schwarzschildF M 2).continuousOn

/-- The 4D Schwarzschild metric as a `DiagonalMetric 4` on `schwarzschildDomain M`. -/
noncomputable def schwarzschildDiag (M : ℝ) : DiagonalMetric 4 :=
  staticSphericalDiag (fun r => 1 - 2 * M / r) (contDiffOn_schwarzschildF M 2).continuousOn

/-- The 4D Schwarzschild metric as a `MetricField 4` on `schwarzschildDomain M`. -/
noncomputable def schwarzschild (M : ℝ) : MetricField 4 :=
  (schwarzschildDiag M).toMetricField

private theorem schwarzschild_eq (M : ℝ) :
    schwarzschild M =
      staticSpherical (fun r => 1 - 2 * M / r) (contDiffOn_schwarzschildF M 2).continuousOn := rfl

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

/-- The Schwarzschild metric is `C^k` on `schwarzschildDomain M` for every smoothness order `k`. -/
theorem schwarzschild_isSmooth (M : ℝ) (k : WithTop ℕ∞) :
    (schwarzschild M).IsSmooth k :=
  staticSpherical_isSmooth_of (contDiffOn_schwarzschildF M k)

end DomainAndMetric

section DerivHelpers

private theorem hasDerivAt_schwarzschildF (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun u : ℝ => 1 - 2 * M / u) (2 * M / r ^ 2) r := by
  have hdiv : HasDerivAt (fun u : ℝ => 2 * M / u) (-(2 * M / r ^ 2)) r := by
    simpa [div_eq_mul_inv, mul_neg] using (hasDerivAt_inv hr).const_mul (2 * M)
  simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub hdiv

private theorem deriv_schwarzschildF (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (fun u : ℝ => 1 - 2 * M / u) r = 2 * M / r ^ 2 :=
  (hasDerivAt_schwarzschildF M hr).deriv

private theorem deriv_deriv_schwarzschildF (M : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (fun u : ℝ => 1 - 2 * M / u)) r = -4 * M / r ^ 3 := by
  have hopen : IsOpen {u : ℝ | 0 < u} := isOpen_lt continuous_const continuous_id
  have heq : deriv (fun u : ℝ => 1 - 2 * M / u) =ᶠ[nhds r] fun u : ℝ => 2 * M / u ^ 2 :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hr) fun _ hu => deriv_schwarzschildF M hu.ne'
  have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hdiv : HasDerivAt (fun u : ℝ => 2 * M / u ^ 2) (-4 * M / r ^ 3) r := by
    have h := (hasDerivAt_const r (2 * M)).fun_div hsq (pow_ne_zero 2 hr.ne')
    convert h using 1
    field_simp [hr.ne']
    ring
  exact (hdiv.congr_of_eventuallyEq heq).deriv

end DerivHelpers

section ChristoffelSymbols

variable {M : ℝ} {x : Fin 4 → ℝ}

/-- Nonzero Christoffel symbol `Γ^0_{01} = M / (r² f)`. -/
theorem schwarzschild_christoffel_0_0_1 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 0 0 1 x = M / ((x 1) ^ 2 * (1 - 2 * M / x 1)) := by
  rw [schwarzschild_eq,
      staticSpherical_christoffel_0_0_1 hx (hasDerivAt_schwarzschildF M hx.1.ne').differentiableAt,
      deriv_schwarzschildF M hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : 1 - 2 * M / x 1 ≠ 0 := hx.2.1
  field_simp [hr, hf]

/-- Nonzero Christoffel symbol `Γ^0_{10} = M / (r² f)`. -/
theorem schwarzschild_christoffel_0_1_0 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 0 1 0 x = M / ((x 1) ^ 2 * (1 - 2 * M / x 1)) := by
  rw [(schwarzschild M).christoffel_symm hx 0 1 0]
  exact schwarzschild_christoffel_0_0_1 hx

/-- Nonzero Christoffel symbol `Γ^1_{00} = M f / r²`. -/
theorem schwarzschild_christoffel_1_0_0 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 1 0 0 x = M * (1 - 2 * M / x 1) / (x 1) ^ 2 := by
  rw [schwarzschild_eq,
      staticSpherical_christoffel_1_0_0 hx (hasDerivAt_schwarzschildF M hx.1.ne').differentiableAt,
      deriv_schwarzschildF M hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]

/-- Nonzero Christoffel symbol `Γ^1_{11} = -M / (r² f)`. -/
theorem schwarzschild_christoffel_1_1_1 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 1 1 1 x = -M / ((x 1) ^ 2 * (1 - 2 * M / x 1)) := by
  rw [schwarzschild_eq,
      staticSpherical_christoffel_1_1_1 hx (hasDerivAt_schwarzschildF M hx.1.ne').differentiableAt,
      deriv_schwarzschildF M hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : 1 - 2 * M / x 1 ≠ 0 := hx.2.1
  field_simp [hr, hf]

/-- Nonzero Christoffel symbol `Γ^1_{22} = -r f`. -/
theorem schwarzschild_christoffel_1_2_2 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 1 2 2 x = -(x 1 * (1 - 2 * M / x 1)) :=
  staticSpherical_christoffel_1_2_2 hx

/-- Nonzero Christoffel symbol `Γ^1_{33} = -r f sin² θ`. -/
theorem schwarzschild_christoffel_1_3_3 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 1 3 3 x =
      -(x 1 * (1 - 2 * M / x 1) * Real.sin (x 2) ^ 2) :=
  staticSpherical_christoffel_1_3_3 hx

/-- Nonzero Christoffel symbol `Γ^2_{12} = 1 / r`. -/
theorem schwarzschild_christoffel_2_1_2 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 2 1 2 x = (x 1)⁻¹ :=
  staticSpherical_christoffel_2_1_2 hx

/-- Nonzero Christoffel symbol `Γ^2_{21} = 1 / r`. -/
theorem schwarzschild_christoffel_2_2_1 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 2 2 1 x = (x 1)⁻¹ :=
  staticSpherical_christoffel_2_2_1 hx

/-- Nonzero Christoffel symbol `Γ^2_{33} = -sin θ cos θ`. -/
theorem schwarzschild_christoffel_2_3_3 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 2 3 3 x = -(Real.sin (x 2) * Real.cos (x 2)) :=
  staticSpherical_christoffel_2_3_3 hx

/-- Nonzero Christoffel symbol `Γ^3_{13} = 1 / r`. -/
theorem schwarzschild_christoffel_3_1_3 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 3 1 3 x = (x 1)⁻¹ :=
  staticSpherical_christoffel_3_1_3 hx

/-- Nonzero Christoffel symbol `Γ^3_{31} = 1 / r`. -/
theorem schwarzschild_christoffel_3_3_1 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 3 3 1 x = (x 1)⁻¹ :=
  staticSpherical_christoffel_3_3_1 hx

/-- Nonzero Christoffel symbol `Γ^3_{23} = cos θ / sin θ`. -/
theorem schwarzschild_christoffel_3_2_3 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 3 2 3 x = Real.cos (x 2) / Real.sin (x 2) :=
  staticSpherical_christoffel_3_2_3 hx

/-- Nonzero Christoffel symbol `Γ^3_{32} = cos θ / sin θ`. -/
theorem schwarzschild_christoffel_3_3_2 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).christoffel 3 3 2 x = Real.cos (x 2) / Real.sin (x 2) :=
  staticSpherical_christoffel_3_3_2 hx

/-- Predicate identifying the 13 index triples `(i, j, k)` where the Schwarzschild Christoffel
symbol `Γ^i_{jk}` is generically nonzero. -/
def schwarzschildChristoffelSupport (i j k : Fin 4) : Prop :=
  staticSphericalChristoffelSupport i j k

/-- All Schwarzschild Christoffel symbols outside `schwarzschildChristoffelSupport` vanish on
`schwarzschildDomain M`. -/
theorem schwarzschild_christoffel_eq_zero (hx : x ∈ schwarzschildDomain M)
    {i j k : Fin 4} (h : ¬schwarzschildChristoffelSupport i j k) :
    (schwarzschild M).christoffel i j k x = 0 :=
  staticSpherical_christoffel_eq_zero hx (hasDerivAt_schwarzschildF M hx.1.ne').differentiableAt h

end ChristoffelSymbols

section RiemannTensor

variable {M : ℝ} {x : Fin 4 → ℝ}

/-- Nonzero Riemann component `R^0_{101} = 2 M / (r³ f)`. -/
theorem schwarzschild_riemann_0_1_0_1 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).riemann 0 1 0 1 x = 2 * M / ((x 1) ^ 3 * (1 - 2 * M / x 1)) := by
  rw [schwarzschild_eq,
      staticSpherical_riemann_0_1_0_1 (contDiffOn_schwarzschildF M 2) hx,
      deriv_deriv_schwarzschildF M hx.1]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : 1 - 2 * M / x 1 ≠ 0 := hx.2.1
  field_simp [hr, hf]
  ring

/-- Nonzero Riemann component `R^0_{202} = -M / r`. -/
theorem schwarzschild_riemann_0_2_0_2 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).riemann 0 2 0 2 x = -M / x 1 := by
  rw [schwarzschild_eq,
      staticSpherical_riemann_0_2_0_2 (contDiffOn_schwarzschildF M 2) hx,
      deriv_schwarzschildF M hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]

/-- Nonzero Riemann component `R^0_{303} = -(M / r) sin² θ`. -/
theorem schwarzschild_riemann_0_3_0_3 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).riemann 0 3 0 3 x = -(M / x 1 * Real.sin (x 2) ^ 2) := by
  rw [schwarzschild_eq,
      staticSpherical_riemann_0_3_0_3 (contDiffOn_schwarzschildF M 2) hx,
      deriv_schwarzschildF M hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]

/-- Nonzero Riemann component `R^1_{212} = -M / r`. -/
theorem schwarzschild_riemann_1_2_1_2 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).riemann 1 2 1 2 x = -M / x 1 := by
  rw [schwarzschild_eq,
      staticSpherical_riemann_1_2_1_2 (contDiffOn_schwarzschildF M 2) hx,
      deriv_schwarzschildF M hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]

/-- Nonzero Riemann component `R^1_{313} = -(M / r) sin² θ`. -/
theorem schwarzschild_riemann_1_3_1_3 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).riemann 1 3 1 3 x = -(M / x 1 * Real.sin (x 2) ^ 2) := by
  rw [schwarzschild_eq,
      staticSpherical_riemann_1_3_1_3 (contDiffOn_schwarzschildF M 2) hx,
      deriv_schwarzschildF M hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]

/-- Nonzero Riemann component `R^2_{323} = (2 M / r) sin² θ`. -/
theorem schwarzschild_riemann_2_3_2_3 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).riemann 2 3 2 3 x = 2 * M / x 1 * Real.sin (x 2) ^ 2 := by
  rw [schwarzschild_eq,
      staticSpherical_riemann_2_3_2_3 (contDiffOn_schwarzschildF M 2) hx]
  ring

/-- Nonzero Riemann component `R^1_{010} = -2 M f / r³`. -/
theorem schwarzschild_riemann_1_0_1_0 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).riemann 1 0 1 0 x = -2 * M * (1 - 2 * M / x 1) / (x 1) ^ 3 := by
  rw [schwarzschild_eq,
      staticSpherical_riemann_1_0_1_0 (contDiffOn_schwarzschildF M 2) hx,
      deriv_deriv_schwarzschildF M hx.1]
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]
  ring

/-- Nonzero Riemann component `R^2_{020} = M f / r³`. -/
theorem schwarzschild_riemann_2_0_2_0 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).riemann 2 0 2 0 x = M * (1 - 2 * M / x 1) / (x 1) ^ 3 := by
  rw [schwarzschild_eq,
      staticSpherical_riemann_2_0_2_0 (contDiffOn_schwarzschildF M 2) hx,
      deriv_schwarzschildF M hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]

/-- Nonzero Riemann component `R^3_{030} = M f / r³`. -/
theorem schwarzschild_riemann_3_0_3_0 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).riemann 3 0 3 0 x = M * (1 - 2 * M / x 1) / (x 1) ^ 3 := by
  rw [schwarzschild_eq,
      staticSpherical_riemann_3_0_3_0 (contDiffOn_schwarzschildF M 2) hx,
      deriv_schwarzschildF M hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  field_simp [hr]

/-- Nonzero Riemann component `R^2_{121} = -M / (r³ f)`. -/
theorem schwarzschild_riemann_2_1_2_1 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).riemann 2 1 2 1 x = -M / ((x 1) ^ 3 * (1 - 2 * M / x 1)) := by
  rw [schwarzschild_eq,
      staticSpherical_riemann_2_1_2_1 (contDiffOn_schwarzschildF M 2) hx,
      deriv_schwarzschildF M hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : 1 - 2 * M / x 1 ≠ 0 := hx.2.1
  field_simp [hr, hf]

/-- Nonzero Riemann component `R^3_{131} = -M / (r³ f)`. -/
theorem schwarzschild_riemann_3_1_3_1 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).riemann 3 1 3 1 x = -M / ((x 1) ^ 3 * (1 - 2 * M / x 1)) := by
  rw [schwarzschild_eq,
      staticSpherical_riemann_3_1_3_1 (contDiffOn_schwarzschildF M 2) hx,
      deriv_schwarzschildF M hx.1.ne']
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : 1 - 2 * M / x 1 ≠ 0 := hx.2.1
  field_simp [hr, hf]

/-- Nonzero Riemann component `R^3_{232} = 2 M / r`. -/
theorem schwarzschild_riemann_3_2_3_2 (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).riemann 3 2 3 2 x = 2 * M / x 1 := by
  rw [schwarzschild_eq,
      staticSpherical_riemann_3_2_3_2 (contDiffOn_schwarzschildF M 2) hx]
  ring

/-- Every Riemann tensor component `R^ρ_{σμν}` vanishes on `schwarzschildDomain M` unless
`ρ ≠ σ` and `{ρ, σ} = {μ, ν}` (i.e. `(ρ = μ ∧ σ = ν) ∨ (ρ = ν ∧ σ = μ)`). -/
theorem schwarzschild_riemann_eq_zero (hx : x ∈ schwarzschildDomain M)
    {ρ σ μ ν : Fin 4}
    (h : ρ = σ ∨ μ = ν ∨ (¬(ρ = μ ∧ σ = ν) ∧ ¬(ρ = ν ∧ σ = μ))) :
    (schwarzschild M).riemann ρ σ μ ν x = 0 :=
  staticSpherical_riemann_eq_zero (contDiffOn_schwarzschildF M 2) hx h

end RiemannTensor

section VacuumEquations

variable {M : ℝ} {x : Fin 4 → ℝ}

/-- The Schwarzschild metric is Ricci-flat (`R_{μν} = 0`) everywhere on `schwarzschildDomain M`. -/
theorem schwarzschild_ricci_zero (hx : x ∈ schwarzschildDomain M) (μ ν : Fin 4) :
    (schwarzschild M).ricci μ ν x = 0 := by
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : 1 - 2 * M / x 1 ≠ 0 := hx.2.1
  by_cases hμν : μ = ν
  · subst hμν
    match μ with
    | 0 =>
      rw [schwarzschild_eq,
          staticSpherical_ricci_0_0 (contDiffOn_schwarzschildF M 2) hx,
          deriv_schwarzschildF M hr, deriv_deriv_schwarzschildF M hx.1]
      field_simp [hr]
      ring
    | 1 =>
      rw [schwarzschild_eq,
          staticSpherical_ricci_1_1 (contDiffOn_schwarzschildF M 2) hx,
          deriv_schwarzschildF M hr, deriv_deriv_schwarzschildF M hx.1]
      field_simp [hr, hf]
      ring
    | 2 =>
      rw [schwarzschild_eq,
          staticSpherical_ricci_2_2 (contDiffOn_schwarzschildF M 2) hx,
          deriv_schwarzschildF M hr]
      field_simp [hr]
      ring
    | 3 =>
      rw [schwarzschild_eq,
          staticSpherical_ricci_3_3 (contDiffOn_schwarzschildF M 2) hx,
          deriv_schwarzschildF M hr]
      field_simp [hr]
      ring
  · exact staticSpherical_ricci_offDiag (contDiffOn_schwarzschildF M 2) hx hμν

/-- The Schwarzschild metric has vanishing Ricci scalar curvature (`R = 0`) on
`schwarzschildDomain M`. -/
theorem schwarzschild_scalarCurvature_zero (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).scalarCurvature x = 0 := by
  have hr : x 1 ≠ 0 := hx.1.ne'
  rw [schwarzschild_eq,
      staticSpherical_scalarCurvature (contDiffOn_schwarzschildF M 2) hx,
      deriv_schwarzschildF M hr, deriv_deriv_schwarzschildF M hx.1]
  field_simp [hr]
  ring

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

/-- The Kretschmann scalar curvature invariant of the 4D Schwarzschild metric is
`K = 48 M² / r⁶` everywhere on `schwarzschildDomain M`. -/
theorem schwarzschild_kretschmann (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).kretschmann x = 48 * M ^ 2 / (x 1) ^ 6 := by
  have hr : x 1 ≠ 0 := hx.1.ne'
  rw [schwarzschild_eq,
      staticSpherical_kretschmann (contDiffOn_schwarzschildF M 2) hx,
      deriv_schwarzschildF M hr, deriv_deriv_schwarzschildF M hx.1]
  field_simp [hr]
  ring

end Kretschmann

end PseudoRiemannian
