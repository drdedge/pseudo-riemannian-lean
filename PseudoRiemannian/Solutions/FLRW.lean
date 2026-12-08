import PseudoRiemannian.Diagonal.Curvature
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Friedmann–Lemaître–Robertson–Walker (FLRW) spacetime

This file defines the 4-dimensional spatially homogeneous and isotropic FLRW cosmological metric
in spherical comoving coordinates `(t, r, θ, φ) = (x 0, x 1, x 2, x 3)` with scale factor
`a : ℝ → ℝ` (`ContDiff ℝ 2 a`) and spatial curvature parameter `k : ℝ`:

`g = diag(-1, a(t)² / (1 - k r²), a(t)² r², a(t)² r² sin² θ)`

on the open coordinate chart
`flrwDomain a k = {x | a (x 0) ≠ 0 ∧ 1 - k * (x 1)² > 0 ∧ 0 < x 1 ∧ Real.sin (x 2) ≠ 0}`.

We prove:
* `flrw_isSmooth`: `g` is `C^2` on `flrwDomain a k`.
* Explicit formulas for all 64 Christoffel symbols (19 nonzero + vanishing characterization).
* Explicit formulas for all 256 components of the `(1, 3)` Riemann tensor (nonzero sectional
  components + vanishing of all other components).
* Ricci tensor: `R_{00} = -3 a'' / a`, `R_{ii} = (a''/a + 2 (a')²/a² + 2 k/a²) g_{ii}` (`i ≠ 0`),
  `R_{μν} = 0` (`μ ≠ ν`).
* Scalar curvature: `R = 6 (a''/a + (a')²/a² + k/a²)`.
* Einstein tensor: `G_{00} = 3 ((a')² + k) / a²`,
  `G_{ii} = -(2 a''/a + ((a')² + k)/a²) g_{ii}` (`i ≠ 0`), `G_{μν} = 0` (`μ ≠ ν`).
* Kretschmann scalar: `K = 12 ((a''/a)² + ((a')² + k)² / a⁴)`.
* Friedmann equations (`flrw_friedmann_iff`): equivalence between the Einstein field equations
  `G_{μν} + Λ g_{μν} = 8 π T_{μν}` for a comoving perfect fluid and the two Friedmann equations.
-/

namespace PseudoRiemannian

open scoped ContDiff

section Definition

/-- The open coordinate domain for the 4D FLRW chart `(t, r, θ, φ)`:
`a(t) ≠ 0`, `1 - k r² > 0`, `r > 0`, and `sin θ ≠ 0`. -/
def flrwDomain (a : ℝ → ℝ) (k : ℝ) : Set (Fin 4 → ℝ) :=
  {x | a (x 0) ≠ 0 ∧ 1 - k * (x 1) ^ 2 > 0 ∧ 0 < x 1 ∧ Real.sin (x 2) ≠ 0}

/-- `flrwDomain a k` is open whenever the scale factor `a` is continuous. -/
theorem isOpen_flrwDomain {a : ℝ → ℝ} (ha : Continuous a) (k : ℝ) :
    IsOpen (flrwDomain a k) := by
  have h1 : IsOpen {x : Fin 4 → ℝ | a (x 0) ≠ 0} :=
    isOpen_ne_fun (ha.comp (continuous_apply 0)) continuous_const
  have h2 : IsOpen {x : Fin 4 → ℝ | 1 - k * (x 1) ^ 2 > 0} :=
    isOpen_lt continuous_const
      (continuous_const.sub (continuous_const.mul ((continuous_apply 1).pow 2)))
  have h3 : IsOpen {x : Fin 4 → ℝ | 0 < x 1} :=
    isOpen_lt continuous_const (continuous_apply 1)
  have h4 : IsOpen {x : Fin 4 → ℝ | Real.sin (x 2) ≠ 0} :=
    isOpen_ne_fun (Real.continuous_sin.comp (continuous_apply 2)) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

/-- The 4D FLRW metric `diag(-1, a(t)² / (1 - k r²), a(t)² r², a(t)² r² sin² θ)`
packaged as a `DiagonalMetric 4`. -/
noncomputable def flrwDiag (a : ℝ → ℝ) (k : ℝ) (ha : ContDiff ℝ 2 a) : DiagonalMetric 4 where
  domain := flrwDomain a k
  isOpen_domain := isOpen_flrwDomain ha.continuous k
  diag := fun i x =>
    match i with
    | ⟨0, _⟩ => -1
    | ⟨1, _⟩ => a (x 0) ^ 2 / (1 - k * (x 1) ^ 2)
    | ⟨2, _⟩ => a (x 0) ^ 2 * (x 1) ^ 2
    | ⟨3, _⟩ => a (x 0) ^ 2 * (x 1) ^ 2 * Real.sin (x 2) ^ 2
  diag_ne_zero x hx i := by
    rcases hx with ⟨ha0, hkr, hr, hsin⟩
    have hkr_ne : 1 - k * (x 1) ^ 2 ≠ 0 := ne_of_gt hkr
    have hr_ne : x 1 ≠ 0 := ne_of_gt hr
    fin_cases i
    · norm_num
    · exact div_ne_zero (pow_ne_zero 2 ha0) hkr_ne
    · exact mul_ne_zero (pow_ne_zero 2 ha0) (pow_ne_zero 2 hr_ne)
    · exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha0) (pow_ne_zero 2 hr_ne))
        (pow_ne_zero 2 hsin)

/-- The 4D FLRW spacetime metric as a `MetricField 4`. -/
noncomputable def flrw (a : ℝ → ℝ) (k : ℝ) (ha : ContDiff ℝ 2 a) : MetricField 4 :=
  (flrwDiag a k ha).toMetricField

/-- The domain of `flrw a k ha` is `flrwDomain a k`. -/
@[simp]
theorem flrw_domain (a : ℝ → ℝ) (k : ℝ) (ha : ContDiff ℝ 2 a) :
    (flrw a k ha).domain = flrwDomain a k := rfl

/-- The `00` diagonal entry of `flrwDiag` is `-1`. -/
@[simp]
theorem flrwDiag_diag_0 (a : ℝ → ℝ) (k : ℝ) (ha : ContDiff ℝ 2 a) (x : Fin 4 → ℝ) :
    (flrwDiag a k ha).diag 0 x = -1 := rfl

/-- The `11` diagonal entry of `flrwDiag` is `a(t)² / (1 - k r²)`. -/
@[simp]
theorem flrwDiag_diag_1 (a : ℝ → ℝ) (k : ℝ) (ha : ContDiff ℝ 2 a) (x : Fin 4 → ℝ) :
    (flrwDiag a k ha).diag 1 x = a (x 0) ^ 2 / (1 - k * (x 1) ^ 2) := rfl

/-- The `22` diagonal entry of `flrwDiag` is `a(t)² r²`. -/
@[simp]
theorem flrwDiag_diag_2 (a : ℝ → ℝ) (k : ℝ) (ha : ContDiff ℝ 2 a) (x : Fin 4 → ℝ) :
    (flrwDiag a k ha).diag 2 x = a (x 0) ^ 2 * (x 1) ^ 2 := rfl

/-- The `33` diagonal entry of `flrwDiag` is `a(t)² r² sin² θ`. -/
@[simp]
theorem flrwDiag_diag_3 (a : ℝ → ℝ) (k : ℝ) (ha : ContDiff ℝ 2 a) (x : Fin 4 → ℝ) :
    (flrwDiag a k ha).diag 3 x = a (x 0) ^ 2 * (x 1) ^ 2 * Real.sin (x 2) ^ 2 := rfl

end Definition

section Smoothness

variable {a : ℝ → ℝ} {k : ℝ} (ha : ContDiff ℝ 2 a)

/-- The 4D FLRW metric is `C^2` on `flrwDomain a k` whenever `a` is `C^2`. -/
theorem flrw_isSmooth : (flrw a k ha).IsSmooth 2 := by
  rw [flrw, DiagonalMetric.toMetricField_isSmooth]
  have hproj : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => x μ) (flrwDomain a k) := fun μ =>
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) μ).contDiffOn
  have ha0 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => a (x 0)) (flrwDomain a k) :=
    ha.contDiffOn.comp (hproj 0) (fun _ _ => Set.mem_univ _)
  have ha2 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => a (x 0) ^ 2) (flrwDomain a k) := ha0.pow 2
  have hr2 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => (x 1) ^ 2) (flrwDomain a k) := (hproj 1).pow 2
  have hsin2 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => Real.sin (x 2) ^ 2) (flrwDomain a k) :=
    ((Real.contDiff_sin.of_le (le_top)).contDiffOn.comp (hproj 2) (fun _ _ => Set.mem_univ _)).pow 2
  intro i
  fin_cases i
  · exact contDiffOn_const
  · exact ha2.div (contDiffOn_const.sub (contDiffOn_const.mul hr2))
      (fun x hx => ne_of_gt hx.2.1)
  · exact ha2.mul hr2
  · exact (ha2.mul hr2).mul hsin2

end Smoothness

section PartialDerivs

variable {a : ℝ → ℝ} {k : ℝ} {ha : ContDiff ℝ 2 a}

private lemma flrw_diff_a (ha : ContDiff ℝ 2 a) (t : ℝ) : DifferentiableAt ℝ a t :=
  (ha.differentiable (by norm_num)).differentiableAt

private lemma flrw_diff_deriv_a (ha : ContDiff ℝ 2 a) (t : ℝ) :
    DifferentiableAt ℝ (deriv a) t := by
  have h1 : ContDiff ℝ 1 (deriv a) := (contDiff_succ_iff_deriv.mp ha).2.2
  exact (h1.differentiable one_ne_zero).differentiableAt

private lemma flrw_hasDerivAt_inv_sub (k r : ℝ) (hkr : 1 - k * r ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ => (1 - k * s ^ 2)⁻¹)
      (2 * k * r / (1 - k * r ^ 2) ^ 2) r := by
  have hinner : HasDerivAt (fun s : ℝ => 1 - k * s ^ 2) (-(2 * k * r)) r := by
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r ^ (2 - 1)) r := hasDerivAt_pow 2 r
    have hmul := (hasDerivAt_const r (1 : ℝ)).sub (hsq.const_mul k)
    convert hmul using 1
    ring
  have hinv := hinner.inv hkr
  convert hinv using 1
  field_simp [hkr]

private lemma flrw_partialDeriv_a_sq (ha : ContDiff ℝ 2 a) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y : Fin 4 → ℝ => a (y 0) ^ 2) x =
      if (0 : Fin 4) = μ then 2 * a (x 0) * deriv a (x 0) else 0 := by
  have hφ : HasDerivAt (fun t : ℝ => a t ^ 2) (2 * a (x 0) * deriv a (x 0)) (x 0) := by
    have h := ((flrw_diff_a ha (x 0)).hasDerivAt).pow 2
    convert h using 1
    ring
  rw [partialDeriv_comp_coord (φ := fun t => a t ^ 2) μ 0 hφ.differentiableAt, hφ.deriv]

private lemma flrw_partialDeriv_r_sq (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y : Fin 4 → ℝ => (y 1) ^ 2) x =
      if (1 : Fin 4) = μ then 2 * x 1 else 0 := by
  have hφ : HasDerivAt (fun r : ℝ => r ^ 2) (2 * x 1) (x 1) := by
    have h := hasDerivAt_pow 2 (x 1)
    convert h using 1
    ring
  rw [partialDeriv_comp_coord (φ := fun r => r ^ 2) μ 1 hφ.differentiableAt, hφ.deriv]

private lemma flrw_partialDeriv_sin_sq (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x =
      if (2 : Fin 4) = μ then 2 * Real.sin (x 2) * Real.cos (x 2) else 0 := by
  have hφ : HasDerivAt (fun θ : ℝ => Real.sin θ ^ 2)
      (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
    have h := (Real.hasDerivAt_sin (x 2)).pow 2
    convert h using 1
    ring
  rw [partialDeriv_comp_coord (φ := fun θ => Real.sin θ ^ 2) μ 2 hφ.differentiableAt, hφ.deriv]

private lemma flrw_diffAt_a_sq (ha : ContDiff ℝ 2 a) (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ => a (y 0) ^ 2) x :=
  ((flrw_diff_a ha (x 0)).comp x (differentiableAt_apply 0 x)).pow 2

private lemma flrw_diffAt_r_sq (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (y 1) ^ 2) x :=
  (differentiableAt_apply 1 x).pow 2

private lemma flrw_diffAt_sin_sq (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x :=
  ((Real.differentiableAt_sin).comp x (differentiableAt_apply 2 x)).pow 2

private lemma flrw_partialDeriv_diag_0 (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ ((flrwDiag a k ha).diag 0) x = 0 :=
  partialDeriv_const μ (-1) x

private lemma flrw_partialDeriv_diag_1 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) (μ : Fin 4) :
    partialDeriv μ ((flrwDiag a k ha).diag 1) x =
      (if (0 : Fin 4) = μ then 2 * a (x 0) * deriv a (x 0) / (1 - k * (x 1) ^ 2) else 0) +
      (if (1 : Fin 4) = μ then 2 * k * x 1 * a (x 0) ^ 2 / (1 - k * (x 1) ^ 2) ^ 2 else 0) := by
  have hkr : 1 - k * (x 1) ^ 2 ≠ 0 := ne_of_gt hx.2.1
  have hinv_d : HasDerivAt (fun r : ℝ => (1 - k * r ^ 2)⁻¹)
      (2 * k * x 1 / (1 - k * (x 1) ^ 2) ^ 2) (x 1) :=
    flrw_hasDerivAt_inv_sub k (x 1) hkr
  have hinv_diff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (1 - k * (y 1) ^ 2)⁻¹) x :=
    ((differentiableAt_const (1 : ℝ)).fun_sub
      ((differentiableAt_const k).fun_mul (flrw_diffAt_r_sq x))).inv hkr
  have heq : (flrwDiag a k ha).diag 1 =
      fun y : Fin 4 → ℝ => a (y 0) ^ 2 * (1 - k * (y 1) ^ 2)⁻¹ := by
    ext y; simp [div_eq_mul_inv]
  rw [heq, partialDeriv_mul μ (flrw_diffAt_a_sq ha x) hinv_diff,
      flrw_partialDeriv_a_sq ha μ x,
      partialDeriv_comp_coord (φ := fun r => (1 - k * r ^ 2)⁻¹) μ 1 hinv_d.differentiableAt,
      hinv_d.deriv]
  split_ifs <;> ring

private lemma flrw_partialDeriv_diag_2 (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ ((flrwDiag a k ha).diag 2) x =
      (if (0 : Fin 4) = μ then 2 * a (x 0) * deriv a (x 0) * (x 1) ^ 2 else 0) +
      (if (1 : Fin 4) = μ then 2 * a (x 0) ^ 2 * x 1 else 0) := by
  have heq : (flrwDiag a k ha).diag 2 = fun y : Fin 4 → ℝ => a (y 0) ^ 2 * (y 1) ^ 2 := rfl
  rw [heq, partialDeriv_mul μ (flrw_diffAt_a_sq ha x) (flrw_diffAt_r_sq x),
      flrw_partialDeriv_a_sq ha μ x, flrw_partialDeriv_r_sq μ x]
  split_ifs <;> ring

private lemma flrw_partialDeriv_diag_3 (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ ((flrwDiag a k ha).diag 3) x =
      (if (0 : Fin 4) = μ then 2 * a (x 0) * deriv a (x 0) * (x 1) ^ 2 * Real.sin (x 2) ^ 2 else 0) +
      (if (1 : Fin 4) = μ then 2 * a (x 0) ^ 2 * x 1 * Real.sin (x 2) ^ 2 else 0) +
      (if (2 : Fin 4) = μ then 2 * a (x 0) ^ 2 * (x 1) ^ 2 * Real.sin (x 2) * Real.cos (x 2) else 0) := by
  have heq : (flrwDiag a k ha).diag 3 =
      fun y : Fin 4 → ℝ => (a (y 0) ^ 2 * (y 1) ^ 2) * Real.sin (y 2) ^ 2 := rfl
  rw [heq, partialDeriv_mul μ ((flrw_diffAt_a_sq ha x).fun_mul (flrw_diffAt_r_sq x))
      (flrw_diffAt_sin_sq x),
      partialDeriv_mul μ (flrw_diffAt_a_sq ha x) (flrw_diffAt_r_sq x),
      flrw_partialDeriv_a_sq ha μ x, flrw_partialDeriv_r_sq μ x, flrw_partialDeriv_sin_sq μ x]
  split_ifs <;> ring

end PartialDerivs

section Christoffel

variable {a : ℝ → ℝ} {k : ℝ} {ha : ContDiff ℝ 2 a}

/-- `Γ^0_{11} = a a' / (1 - k r²)` for FLRW spacetime. -/
theorem flrw_christoffel_011 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).christoffel 0 1 1 x = a (x 0) * deriv a (x 0) / (1 - k * (x 1) ^ 2) := by
  rw [flrw, DiagonalMetric.christoffel_diag_lower_eq _ hx (by decide : (0 : Fin 4) ≠ 1)]
  rw [flrwDiag_diag_0, flrw_partialDeriv_diag_1 hx]
  have hkr : 1 - k * (x 1) ^ 2 ≠ 0 := ne_of_gt hx.2.1
  simp only [↓reduceIte, show (1 : Fin 4) ≠ 0 by decide]
  field_simp [hkr]
  ring

/-- `Γ^0_{22} = a a' r²` for FLRW spacetime. -/
theorem flrw_christoffel_022 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).christoffel 0 2 2 x = a (x 0) * deriv a (x 0) * (x 1) ^ 2 := by
  rw [flrw, DiagonalMetric.christoffel_diag_lower_eq _ hx (by decide : (0 : Fin 4) ≠ 2)]
  rw [flrwDiag_diag_0, flrw_partialDeriv_diag_2]
  simp only [↓reduceIte, show (1 : Fin 4) ≠ 0 by decide]
  ring

/-- `Γ^0_{33} = a a' r² sin² θ` for FLRW spacetime. -/
theorem flrw_christoffel_033 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).christoffel 0 3 3 x =
      a (x 0) * deriv a (x 0) * (x 1) ^ 2 * Real.sin (x 2) ^ 2 := by
  rw [flrw, DiagonalMetric.christoffel_diag_lower_eq _ hx (by decide : (0 : Fin 4) ≠ 3)]
  rw [flrwDiag_diag_0, flrw_partialDeriv_diag_3]
  simp only [↓reduceIte, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide]
  ring

/-- `Γ^1_{01} = a' / a` for FLRW spacetime. -/
theorem flrw_christoffel_101 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).christoffel 1 0 1 x = deriv a (x 0) / a (x 0) := by
  rw [flrw, DiagonalMetric.christoffel_diag_second_eq _ hx (by decide : (1 : Fin 4) ≠ 0)]
  rw [flrwDiag_diag_1, flrw_partialDeriv_diag_1 hx]
  have ha0 : a (x 0) ≠ 0 := hx.1
  have hkr : 1 - k * (x 1) ^ 2 ≠ 0 := ne_of_gt hx.2.1
  simp only [↓reduceIte, show (1 : Fin 4) ≠ 0 by decide]
  field_simp [ha0, hkr]
  ring

/-- `Γ^1_{10} = a' / a` for FLRW spacetime. -/
theorem flrw_christoffel_110 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).christoffel 1 1 0 x = deriv a (x 0) / a (x 0) := by
  rw [(flrw a k ha).christoffel_symm hx, flrw_christoffel_101 hx]

/-- `Γ^1_{11} = k r / (1 - k r²)` for FLRW spacetime. -/
theorem flrw_christoffel_111 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).christoffel 1 1 1 x = k * x 1 / (1 - k * (x 1) ^ 2) := by
  rw [flrw, DiagonalMetric.christoffel_diag_eq _ hx 1]
  rw [flrwDiag_diag_1, flrw_partialDeriv_diag_1 hx]
  have ha0 : a (x 0) ≠ 0 := hx.1
  have hkr : 1 - k * (x 1) ^ 2 ≠ 0 := ne_of_gt hx.2.1
  simp only [show (0 : Fin 4) ≠ 1 by decide, ↓reduceIte]
  field_simp [ha0, hkr]
  ring

/-- `Γ^1_{22} = -r (1 - k r²)` for FLRW spacetime. -/
theorem flrw_christoffel_122 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).christoffel 1 2 2 x = -(x 1 * (1 - k * (x 1) ^ 2)) := by
  rw [flrw, DiagonalMetric.christoffel_diag_lower_eq _ hx (by decide : (1 : Fin 4) ≠ 2)]
  rw [flrwDiag_diag_1, flrw_partialDeriv_diag_2]
  have ha0 : a (x 0) ≠ 0 := hx.1
  have hkr : 1 - k * (x 1) ^ 2 ≠ 0 := ne_of_gt hx.2.1
  simp only [show (0 : Fin 4) ≠ 1 by decide, ↓reduceIte]
  field_simp [ha0, hkr]
  ring

/-- `Γ^1_{33} = -r (1 - k r²) sin² θ` for FLRW spacetime. -/
theorem flrw_christoffel_133 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).christoffel 1 3 3 x =
      -(x 1 * (1 - k * (x 1) ^ 2) * Real.sin (x 2) ^ 2) := by
  rw [flrw, DiagonalMetric.christoffel_diag_lower_eq _ hx (by decide : (1 : Fin 4) ≠ 3)]
  rw [flrwDiag_diag_1, flrw_partialDeriv_diag_3]
  have ha0 : a (x 0) ≠ 0 := hx.1
  have hkr : 1 - k * (x 1) ^ 2 ≠ 0 := ne_of_gt hx.2.1
  simp only [show (0 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 1 by decide, ↓reduceIte]
  field_simp [ha0, hkr]
  ring

/-- `Γ^2_{02} = a' / a` for FLRW spacetime. -/
theorem flrw_christoffel_202 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).christoffel 2 0 2 x = deriv a (x 0) / a (x 0) := by
  rw [flrw, DiagonalMetric.christoffel_diag_second_eq _ hx (by decide : (2 : Fin 4) ≠ 0)]
  rw [flrwDiag_diag_2, flrw_partialDeriv_diag_2]
  have ha0 : a (x 0) ≠ 0 := hx.1
  have hr : x 1 ≠ 0 := ne_of_gt hx.2.2.1
  simp only [↓reduceIte, show (1 : Fin 4) ≠ 0 by decide]
  field_simp [ha0, hr]
  ring

/-- `Γ^2_{20} = a' / a` for FLRW spacetime. -/
theorem flrw_christoffel_220 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).christoffel 2 2 0 x = deriv a (x 0) / a (x 0) := by
  rw [(flrw a k ha).christoffel_symm hx, flrw_christoffel_202 hx]

/-- `Γ^2_{12} = 1 / r` for FLRW spacetime. -/
theorem flrw_christoffel_212 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).christoffel 2 1 2 x = 1 / x 1 := by
  rw [flrw, DiagonalMetric.christoffel_diag_second_eq _ hx (by decide : (2 : Fin 4) ≠ 1)]
  rw [flrwDiag_diag_2, flrw_partialDeriv_diag_2]
  have ha0 : a (x 0) ≠ 0 := hx.1
  have hr : x 1 ≠ 0 := ne_of_gt hx.2.2.1
  simp only [show (0 : Fin 4) ≠ 1 by decide, ↓reduceIte]
  field_simp [ha0, hr]
  ring

/-- `Γ^2_{21} = 1 / r` for FLRW spacetime. -/
theorem flrw_christoffel_221 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).christoffel 2 2 1 x = 1 / x 1 := by
  rw [(flrw a k ha).christoffel_symm hx, flrw_christoffel_212 hx]

/-- `Γ^2_{33} = -sin θ cos θ` for FLRW spacetime. -/
theorem flrw_christoffel_233 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).christoffel 2 3 3 x = -(Real.sin (x 2) * Real.cos (x 2)) := by
  rw [flrw, DiagonalMetric.christoffel_diag_lower_eq _ hx (by decide : (2 : Fin 4) ≠ 3)]
  rw [flrwDiag_diag_2, flrw_partialDeriv_diag_3]
  have ha0 : a (x 0) ≠ 0 := hx.1
  have hr : x 1 ≠ 0 := ne_of_gt hx.2.2.1
  simp only [show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide, ↓reduceIte]
  field_simp [ha0, hr]
  ring

/-- `Γ^3_{03} = a' / a` for FLRW spacetime. -/
theorem flrw_christoffel_303 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).christoffel 3 0 3 x = deriv a (x 0) / a (x 0) := by
  rw [flrw, DiagonalMetric.christoffel_diag_second_eq _ hx (by decide : (3 : Fin 4) ≠ 0)]
  rw [flrwDiag_diag_3, flrw_partialDeriv_diag_3]
  have ha0 : a (x 0) ≠ 0 := hx.1
  have hr : x 1 ≠ 0 := ne_of_gt hx.2.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2.2
  simp only [↓reduceIte, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide]
  field_simp [ha0, hr, hsin]
  ring

/-- `Γ^3_{30} = a' / a` for FLRW spacetime. -/
theorem flrw_christoffel_330 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).christoffel 3 3 0 x = deriv a (x 0) / a (x 0) := by
  rw [(flrw a k ha).christoffel_symm hx, flrw_christoffel_303 hx]

/-- `Γ^3_{13} = 1 / r` for FLRW spacetime. -/
theorem flrw_christoffel_313 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).christoffel 3 1 3 x = 1 / x 1 := by
  rw [flrw, DiagonalMetric.christoffel_diag_second_eq _ hx (by decide : (3 : Fin 4) ≠ 1)]
  rw [flrwDiag_diag_3, flrw_partialDeriv_diag_3]
  have ha0 : a (x 0) ≠ 0 := hx.1
  have hr : x 1 ≠ 0 := ne_of_gt hx.2.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2.2
  simp only [show (0 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 1 by decide, ↓reduceIte]
  field_simp [ha0, hr, hsin]
  ring

/-- `Γ^3_{31} = 1 / r` for FLRW spacetime. -/
theorem flrw_christoffel_331 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).christoffel 3 3 1 x = 1 / x 1 := by
  rw [(flrw a k ha).christoffel_symm hx, flrw_christoffel_313 hx]

/-- `Γ^3_{23} = cos θ / sin θ` for FLRW spacetime. -/
theorem flrw_christoffel_323 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).christoffel 3 2 3 x = Real.cos (x 2) / Real.sin (x 2) := by
  rw [flrw, DiagonalMetric.christoffel_diag_second_eq _ hx (by decide : (3 : Fin 4) ≠ 2)]
  rw [flrwDiag_diag_3, flrw_partialDeriv_diag_3]
  have ha0 : a (x 0) ≠ 0 := hx.1
  have hr : x 1 ≠ 0 := ne_of_gt hx.2.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2.2
  simp only [show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide, ↓reduceIte]
  field_simp [ha0, hr, hsin]
  ring

/-- `Γ^3_{32} = cos θ / sin θ` for FLRW spacetime. -/
theorem flrw_christoffel_332 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).christoffel 3 3 2 x = Real.cos (x 2) / Real.sin (x 2) := by
  rw [(flrw a k ha).christoffel_symm hx, flrw_christoffel_323 hx]

/-- Vanishing Christoffel symbols of FLRW spacetime: `Γ^0_{0μ} = 0` for all `μ`. -/
theorem flrw_christoffel_00_eq_zero {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) (μ : Fin 4) :
    (flrw a k ha).christoffel 0 0 μ x = 0 := by
  by_cases hμ : μ = 0
  · subst hμ
    rw [flrw, DiagonalMetric.christoffel_diag_eq _ hx 0, flrw_partialDeriv_diag_0]
    ring
  · rw [flrw, DiagonalMetric.christoffel_diag_first_eq _ hx (Ne.symm hμ), flrw_partialDeriv_diag_0]
    ring

/-- Vanishing Christoffel symbols of FLRW spacetime: `Γ^0_{μ0} = 0` for all `μ`. -/
theorem flrw_christoffel_0_0_eq_zero {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) (μ : Fin 4) :
    (flrw a k ha).christoffel 0 μ 0 x = 0 := by
  rw [(flrw a k ha).christoffel_symm hx, flrw_christoffel_00_eq_zero hx]

/-- Vanishing Christoffel symbols of FLRW spacetime: `Γ^i_{00} = 0` for all `i`. -/
theorem flrw_christoffel_i00_eq_zero {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) (i : Fin 4) :
    (flrw a k ha).christoffel i 0 0 x = 0 := by
  by_cases hi : i = 0
  · subst hi; exact flrw_christoffel_00_eq_zero hx 0
  · rw [flrw, DiagonalMetric.christoffel_diag_lower_eq _ hx hi, flrw_partialDeriv_diag_0]
    ring

/-- Vanishing Christoffel symbols of FLRW spacetime: `Γ^i_{ij} = 0` whenever `i < j`. -/
theorem flrw_christoffel_iij_eq_zero_of_lt {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k)
    {i j : Fin 4} (hij : i < j) :
    (flrw a k ha).christoffel i i j x = 0 := by
  rw [flrw, DiagonalMetric.christoffel_diag_first_eq _ hx (ne_of_lt hij)]
  fin_cases i <;> fin_cases j <;> simp_all [flrw_partialDeriv_diag_0, flrw_partialDeriv_diag_1 hx,
    flrw_partialDeriv_diag_2]

/-- Vanishing Christoffel symbols of FLRW spacetime: `Γ^i_{ji} = 0` whenever `i < j`. -/
theorem flrw_christoffel_iji_eq_zero_of_lt {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k)
    {i j : Fin 4} (hij : i < j) :
    (flrw a k ha).christoffel i j i x = 0 := by
  rw [(flrw a k ha).christoffel_symm hx, flrw_christoffel_iij_eq_zero_of_lt hx hij]

/-- Vanishing Christoffel symbols of FLRW spacetime: `Γ^i_{jj} = 0` whenever `j < i`. -/
theorem flrw_christoffel_ijj_eq_zero_of_gt {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k)
    {i j : Fin 4} (hji : j < i) :
    (flrw a k ha).christoffel i j j x = 0 := by
  rw [flrw, DiagonalMetric.christoffel_diag_lower_eq _ hx (ne_of_gt hji)]
  fin_cases i <;> fin_cases j <;> simp_all [flrw_partialDeriv_diag_0, flrw_partialDeriv_diag_1 hx,
    flrw_partialDeriv_diag_2]

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

/-- Vanishing diagonal Christoffel symbols `Γ^i_{ii} = 0` for `i ∈ {0, 2, 3}`. -/
theorem flrw_christoffel_iii_eq_zero {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k)
    {i : Fin 4} (hi : i ≠ 1) :
    (flrw a k ha).christoffel i i i x = 0 := by
  rw [flrw, DiagonalMetric.christoffel_diag_eq _ hx i]
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · rw [flrw_partialDeriv_diag_0]; ring
  · exact absurd rfl hi
  · rw [flrw_partialDeriv_diag_2]; simp
  · rw [flrw_partialDeriv_diag_3]; simp

/-- Vanishing of all pairwise-distinct Christoffel symbols `Γ^i_{jk} = 0` for FLRW spacetime. -/
theorem flrw_christoffel_all_ne {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) {i j l : Fin 4}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    (flrw a k ha).christoffel i j l x = 0 :=
  (flrwDiag a k ha).christoffel_diag_all_ne hx hij hil hjl

end Christoffel

section Riemann

variable {a : ℝ → ℝ} {k : ℝ} {ha : ContDiff ℝ 2 a}

private lemma flrw_hasDerivAt_a_mul_deriv_a (ha : ContDiff ℝ 2 a) (t : ℝ) :
    HasDerivAt (fun s => a s * deriv a s)
      (deriv a t ^ 2 + a t * deriv (deriv a) t) t := by
  have h := ((flrw_diff_a ha t).hasDerivAt).mul ((flrw_diff_deriv_a ha t).hasDerivAt)
  convert h using 1
  ring

private lemma flrw_diffAt_a_mul_deriv_a (ha : ContDiff ℝ 2 a) (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ => a (y 0) * deriv a (y 0)) x := by
  have h1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => a (y 0)) x :=
    (flrw_diff_a ha (x 0)).comp x (differentiableAt_apply 0 x)
  have h2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => deriv a (y 0)) x := by
    change DifferentiableAt ℝ (deriv a ∘ fun y : Fin 4 → ℝ => y 0) x
    exact (flrw_diff_deriv_a ha (x 0)).comp x (differentiableAt_apply 0 x)
  exact h1.fun_mul h2

private lemma flrw_partialDeriv_0_a_mul_deriv_a (ha : ContDiff ℝ 2 a) (x : Fin 4 → ℝ) :
    partialDeriv 0 (fun y : Fin 4 → ℝ => a (y 0) * deriv a (y 0)) x =
      deriv a (x 0) ^ 2 + a (x 0) * deriv (deriv a) (x 0) := by
  have h := flrw_hasDerivAt_a_mul_deriv_a ha (x 0)
  rw [partialDeriv_comp_coord (φ := fun s => a s * deriv a s) 0 0 h.differentiableAt, h.deriv]
  simp

private lemma flrw_hasDerivAt_neg_r_sub (k r : ℝ) :
    HasDerivAt (fun s : ℝ => -(s * (1 - k * s ^ 2))) (-1 + 3 * k * r ^ 2) r := by
  have h1 : HasDerivAt (fun s : ℝ => s) 1 r := hasDerivAt_id r
  have h2 : HasDerivAt (fun s : ℝ => 1 - k * s ^ 2) (-(2 * k * r)) r := by
    have hsq := hasDerivAt_pow 2 r
    convert (hasDerivAt_const r (1 : ℝ)).sub (hsq.const_mul k) using 1
    ring
  convert (h1.mul h2).neg using 1
  ring

/-- `R^0_{101} = a a'' / (1 - k r²)` for FLRW spacetime. -/
theorem flrw_riemann_0101 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).riemann 0 1 0 1 x =
      a (x 0) * deriv (deriv a) (x 0) / (1 - k * (x 1) ^ 2) := by
  have ha0 : a (x 0) ≠ 0 := hx.1
  have hkr : 1 - k * (x 1) ^ 2 ≠ 0 := ne_of_gt hx.2.1
  rw [flrw, DiagonalMetric.riemann_diag_pair _ hx (by decide : (0 : Fin 4) ≠ 1)]
  have hd1 : partialDeriv 0 ((flrw a k ha).christoffel 0 1 1) x =
      (deriv a (x 0) ^ 2 + a (x 0) * deriv (deriv a) (x 0)) / (1 - k * (x 1) ^ 2) := by
    rw [partialDeriv_congr_on 0 (flrwDiag a k ha).isOpen_domain hx
      (fun y hy => flrw_christoffel_011 hy)]
    have heq : (fun y : Fin 4 → ℝ => a (y 0) * deriv a (y 0) / (1 - k * (y 1) ^ 2)) =
        fun y => (a (y 0) * deriv a (y 0)) * (1 - k * (y 1) ^ 2)⁻¹ := by
      ext y; rw [div_eq_mul_inv]
    rw [heq]
    have hdiff1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => a (y 0) * deriv a (y 0)) x :=
      flrw_diffAt_a_mul_deriv_a ha x
    have hdiff2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (1 - k * (y 1) ^ 2)⁻¹) x :=
      ((differentiableAt_const (1 : ℝ)).fun_sub
        ((differentiableAt_const k).fun_mul (flrw_diffAt_r_sq x))).inv hkr
    rw [partialDeriv_mul 0 hdiff1 hdiff2, flrw_partialDeriv_0_a_mul_deriv_a ha x,
        partialDeriv_comp_coord (φ := fun r => (1 - k * r ^ 2)⁻¹) 0 1
          (flrw_hasDerivAt_inv_sub k (x 1) hkr).differentiableAt]
    simp only [show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]
    field_simp [hkr]
    ring
  have hd2 : partialDeriv 1 ((flrw a k ha).christoffel 0 0 1) x = 0 := by
    rw [partialDeriv_congr_on 1 (flrwDiag a k ha).isOpen_domain hx
      (fun y hy => flrw_christoffel_00_eq_zero hy 1)]
    exact partialDeriv_const 1 0 x
  have hsum : ∑ lam : Fin 4,
      (flrw a k ha).christoffel 0 0 lam x * (flrw a k ha).christoffel lam 1 1 x = 0 := by
    refine Finset.sum_eq_zero fun lam _ => ?_
    rw [flrw_christoffel_00_eq_zero hx lam, zero_mul]
  change partialDeriv 0 ((flrw a k ha).christoffel 0 1 1) x -
      partialDeriv 1 ((flrw a k ha).christoffel 0 0 1) x +
      (∑ lam : Fin 4,
        (flrw a k ha).christoffel 0 0 lam x * (flrw a k ha).christoffel lam 1 1 x) -
      ((flrw a k ha).christoffel 0 0 1 x ^ 2 +
       (flrw a k ha).christoffel 0 1 1 x * (flrw a k ha).christoffel 1 0 1 x) = _
  rw [hd1, hd2, hsum, flrw_christoffel_00_eq_zero hx 1, flrw_christoffel_011 hx,
      flrw_christoffel_101 hx]
  field_simp [ha0, hkr]
  ring

/-- `R^0_{202} = a a'' r²` for FLRW spacetime. -/
theorem flrw_riemann_0202 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).riemann 0 2 0 2 x =
      a (x 0) * deriv (deriv a) (x 0) * (x 1) ^ 2 := by
  have ha0 : a (x 0) ≠ 0 := hx.1
  rw [flrw, DiagonalMetric.riemann_diag_pair _ hx (by decide : (0 : Fin 4) ≠ 2)]
  have hd1 : partialDeriv 0 ((flrw a k ha).christoffel 0 2 2) x =
      (deriv a (x 0) ^ 2 + a (x 0) * deriv (deriv a) (x 0)) * (x 1) ^ 2 := by
    rw [partialDeriv_congr_on 0 (flrwDiag a k ha).isOpen_domain hx
      (fun y hy => flrw_christoffel_022 hy)]
    have hdiff1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => a (y 0) * deriv a (y 0)) x :=
      flrw_diffAt_a_mul_deriv_a ha x
    rw [partialDeriv_mul 0 hdiff1 (flrw_diffAt_r_sq x), flrw_partialDeriv_0_a_mul_deriv_a ha x,
        flrw_partialDeriv_r_sq 0 x]
    simp only [show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]
    ring
  have hd2 : partialDeriv 2 ((flrw a k ha).christoffel 0 0 2) x = 0 := by
    rw [partialDeriv_congr_on 2 (flrwDiag a k ha).isOpen_domain hx
      (fun y hy => flrw_christoffel_00_eq_zero hy 2)]
    exact partialDeriv_const 2 0 x
  have hsum : ∑ lam : Fin 4,
      (flrw a k ha).christoffel 0 0 lam x * (flrw a k ha).christoffel lam 2 2 x = 0 := by
    refine Finset.sum_eq_zero fun lam _ => ?_
    rw [flrw_christoffel_00_eq_zero hx lam, zero_mul]
  change partialDeriv 0 ((flrw a k ha).christoffel 0 2 2) x -
      partialDeriv 2 ((flrw a k ha).christoffel 0 0 2) x +
      (∑ lam : Fin 4,
        (flrw a k ha).christoffel 0 0 lam x * (flrw a k ha).christoffel lam 2 2 x) -
      ((flrw a k ha).christoffel 0 0 2 x ^ 2 +
       (flrw a k ha).christoffel 0 2 2 x * (flrw a k ha).christoffel 2 0 2 x) = _
  rw [hd1, hd2, hsum, flrw_christoffel_00_eq_zero hx 2, flrw_christoffel_022 hx,
      flrw_christoffel_202 hx]
  field_simp [ha0]
  ring

/-- `R^0_{303} = a a'' r² sin² θ` for FLRW spacetime. -/
theorem flrw_riemann_0303 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).riemann 0 3 0 3 x =
      a (x 0) * deriv (deriv a) (x 0) * (x 1) ^ 2 * Real.sin (x 2) ^ 2 := by
  have ha0 : a (x 0) ≠ 0 := hx.1
  rw [flrw, DiagonalMetric.riemann_diag_pair _ hx (by decide : (0 : Fin 4) ≠ 3)]
  have hd1 : partialDeriv 0 ((flrw a k ha).christoffel 0 3 3) x =
      (deriv a (x 0) ^ 2 + a (x 0) * deriv (deriv a) (x 0)) * (x 1) ^ 2 * Real.sin (x 2) ^ 2 := by
    rw [partialDeriv_congr_on 0 (flrwDiag a k ha).isOpen_domain hx
      (fun y hy => flrw_christoffel_033 hy)]
    have hdiff1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => a (y 0) * deriv a (y 0)) x :=
      flrw_diffAt_a_mul_deriv_a ha x
    rw [partialDeriv_mul 0 (hdiff1.fun_mul (flrw_diffAt_r_sq x)) (flrw_diffAt_sin_sq x),
        partialDeriv_mul 0 hdiff1 (flrw_diffAt_r_sq x),
        flrw_partialDeriv_0_a_mul_deriv_a ha x, flrw_partialDeriv_r_sq 0 x,
        flrw_partialDeriv_sin_sq 0 x]
    simp only [show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte]
    ring
  have hd2 : partialDeriv 3 ((flrw a k ha).christoffel 0 0 3) x = 0 := by
    rw [partialDeriv_congr_on 3 (flrwDiag a k ha).isOpen_domain hx
      (fun y hy => flrw_christoffel_00_eq_zero hy 3)]
    exact partialDeriv_const 3 0 x
  have hsum : ∑ lam : Fin 4,
      (flrw a k ha).christoffel 0 0 lam x * (flrw a k ha).christoffel lam 3 3 x = 0 := by
    refine Finset.sum_eq_zero fun lam _ => ?_
    rw [flrw_christoffel_00_eq_zero hx lam, zero_mul]
  change partialDeriv 0 ((flrw a k ha).christoffel 0 3 3) x -
      partialDeriv 3 ((flrw a k ha).christoffel 0 0 3) x +
      (∑ lam : Fin 4,
        (flrw a k ha).christoffel 0 0 lam x * (flrw a k ha).christoffel lam 3 3 x) -
      ((flrw a k ha).christoffel 0 0 3 x ^ 2 +
       (flrw a k ha).christoffel 0 3 3 x * (flrw a k ha).christoffel 3 0 3 x) = _
  rw [hd1, hd2, hsum, flrw_christoffel_00_eq_zero hx 3, flrw_christoffel_033 hx,
      flrw_christoffel_303 hx]
  field_simp [ha0]
  ring

/-- `R^1_{212} = ((a')² + k) r²` for FLRW spacetime. -/
theorem flrw_riemann_1212 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).riemann 1 2 1 2 x = (deriv a (x 0) ^ 2 + k) * (x 1) ^ 2 := by
  have ha0 : a (x 0) ≠ 0 := hx.1
  have hkr : 1 - k * (x 1) ^ 2 ≠ 0 := ne_of_gt hx.2.1
  have hr : x 1 ≠ 0 := ne_of_gt hx.2.2.1
  rw [flrw, DiagonalMetric.riemann_diag_pair _ hx (by decide : (1 : Fin 4) ≠ 2)]
  have hd1 : partialDeriv 1 ((flrw a k ha).christoffel 1 2 2) x = -1 + 3 * k * (x 1) ^ 2 := by
    rw [partialDeriv_congr_on 1 (flrwDiag a k ha).isOpen_domain hx
      (fun y hy => flrw_christoffel_122 hy)]
    have h := flrw_hasDerivAt_neg_r_sub k (x 1)
    rw [partialDeriv_comp_coord (φ := fun s => -(s * (1 - k * s ^ 2))) 1 1 h.differentiableAt,
        h.deriv]
    simp
  have hd2 : partialDeriv 2 ((flrw a k ha).christoffel 1 1 2) x = 0 := by
    rw [partialDeriv_congr_on 2 (flrwDiag a k ha).isOpen_domain hx
      (fun y hy => flrw_christoffel_iij_eq_zero_of_lt hy (by decide : (1 : Fin 4) < 2))]
    exact partialDeriv_const 2 0 x
  change partialDeriv 1 ((flrw a k ha).christoffel 1 2 2) x -
      partialDeriv 2 ((flrw a k ha).christoffel 1 1 2) x +
      (∑ lam : Fin 4,
        (flrw a k ha).christoffel 1 1 lam x * (flrw a k ha).christoffel lam 2 2 x) -
      ((flrw a k ha).christoffel 1 1 2 x ^ 2 +
       (flrw a k ha).christoffel 1 2 2 x * (flrw a k ha).christoffel 2 1 2 x) = _
  rw [hd1, hd2, Fin.sum_univ_four,
      flrw_christoffel_110 hx, flrw_christoffel_022 hx,
      flrw_christoffel_111 hx, flrw_christoffel_122 hx,
      flrw_christoffel_iij_eq_zero_of_lt hx (by decide : (1 : Fin 4) < 2),
      flrw_christoffel_iij_eq_zero_of_lt hx (by decide : (1 : Fin 4) < 3),
      flrw_christoffel_212 hx]
  field_simp [ha0, hkr, hr]
  ring

/-- `R^1_{313} = ((a')² + k) r² sin² θ` for FLRW spacetime. -/
theorem flrw_riemann_1313 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).riemann 1 3 1 3 x =
      (deriv a (x 0) ^ 2 + k) * (x 1) ^ 2 * Real.sin (x 2) ^ 2 := by
  have ha0 : a (x 0) ≠ 0 := hx.1
  have hkr : 1 - k * (x 1) ^ 2 ≠ 0 := ne_of_gt hx.2.1
  have hr : x 1 ≠ 0 := ne_of_gt hx.2.2.1
  rw [flrw, DiagonalMetric.riemann_diag_pair _ hx (by decide : (1 : Fin 4) ≠ 3)]
  have hd1 : partialDeriv 1 ((flrw a k ha).christoffel 1 3 3) x =
      (-1 + 3 * k * (x 1) ^ 2) * Real.sin (x 2) ^ 2 := by
    rw [partialDeriv_congr_on 1 (flrwDiag a k ha).isOpen_domain hx
      (fun y hy => flrw_christoffel_133 hy)]
    have heq : (fun y : Fin 4 → ℝ => -(y 1 * (1 - k * (y 1) ^ 2) * Real.sin (y 2) ^ 2)) =
        fun y => (-(y 1 * (1 - k * (y 1) ^ 2))) * Real.sin (y 2) ^ 2 := by
      ext y; ring
    rw [heq]
    have h := flrw_hasDerivAt_neg_r_sub k (x 1)
    have hdiff1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => -(y 1 * (1 - k * (y 1) ^ 2))) x :=
      ((differentiableAt_apply 1 x).fun_mul
        ((differentiableAt_const (1 : ℝ)).fun_sub
          ((differentiableAt_const k).fun_mul (flrw_diffAt_r_sq x)))).fun_neg
    rw [partialDeriv_mul 1 hdiff1 (flrw_diffAt_sin_sq x),
        partialDeriv_comp_coord (φ := fun s => -(s * (1 - k * s ^ 2))) 1 1 h.differentiableAt,
        h.deriv, flrw_partialDeriv_sin_sq 1 x]
    simp only [↓reduceIte, show (2 : Fin 4) ≠ 1 by decide]
    ring
  have hd2 : partialDeriv 3 ((flrw a k ha).christoffel 1 1 3) x = 0 := by
    rw [partialDeriv_congr_on 3 (flrwDiag a k ha).isOpen_domain hx
      (fun y hy => flrw_christoffel_iij_eq_zero_of_lt hy (by decide : (1 : Fin 4) < 3))]
    exact partialDeriv_const 3 0 x
  change partialDeriv 1 ((flrw a k ha).christoffel 1 3 3) x -
      partialDeriv 3 ((flrw a k ha).christoffel 1 1 3) x +
      (∑ lam : Fin 4,
        (flrw a k ha).christoffel 1 1 lam x * (flrw a k ha).christoffel lam 3 3 x) -
      ((flrw a k ha).christoffel 1 1 3 x ^ 2 +
       (flrw a k ha).christoffel 1 3 3 x * (flrw a k ha).christoffel 3 1 3 x) = _
  rw [hd1, hd2, Fin.sum_univ_four,
      flrw_christoffel_110 hx, flrw_christoffel_033 hx,
      flrw_christoffel_111 hx, flrw_christoffel_133 hx,
      flrw_christoffel_iij_eq_zero_of_lt hx (by decide : (1 : Fin 4) < 2),
      flrw_christoffel_iij_eq_zero_of_lt hx (by decide : (1 : Fin 4) < 3),
      flrw_christoffel_313 hx]
  field_simp [ha0, hkr, hr]
  ring

/-- `R^2_{323} = ((a')² + k) r² sin² θ` for FLRW spacetime. -/
theorem flrw_riemann_2323 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).riemann 2 3 2 3 x =
      (deriv a (x 0) ^ 2 + k) * (x 1) ^ 2 * Real.sin (x 2) ^ 2 := by
  have ha0 : a (x 0) ≠ 0 := hx.1
  have hr : x 1 ≠ 0 := ne_of_gt hx.2.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2.2
  rw [flrw, DiagonalMetric.riemann_diag_pair _ hx (by decide : (2 : Fin 4) ≠ 3)]
  have hd1 : partialDeriv 2 ((flrw a k ha).christoffel 2 3 3) x =
      Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2 := by
    rw [partialDeriv_congr_on 2 (flrwDiag a k ha).isOpen_domain hx
      (fun y hy => flrw_christoffel_233 hy)]
    have h : HasDerivAt (fun θ => -(Real.sin θ * Real.cos θ))
        (Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2) (x 2) := by
      convert ((Real.hasDerivAt_sin (x 2)).mul (Real.hasDerivAt_cos (x 2))).neg using 1
      ring
    rw [partialDeriv_comp_coord (φ := fun θ => -(Real.sin θ * Real.cos θ)) 2 2 h.differentiableAt,
        h.deriv]
    simp
  have hd2 : partialDeriv 3 ((flrw a k ha).christoffel 2 2 3) x = 0 := by
    rw [partialDeriv_congr_on 3 (flrwDiag a k ha).isOpen_domain hx
      (fun y hy => flrw_christoffel_iij_eq_zero_of_lt hy (by decide : (2 : Fin 4) < 3))]
    exact partialDeriv_const 3 0 x
  change partialDeriv 2 ((flrw a k ha).christoffel 2 3 3) x -
      partialDeriv 3 ((flrw a k ha).christoffel 2 2 3) x +
      (∑ lam : Fin 4,
        (flrw a k ha).christoffel 2 2 lam x * (flrw a k ha).christoffel lam 3 3 x) -
      ((flrw a k ha).christoffel 2 2 3 x ^ 2 +
       (flrw a k ha).christoffel 2 3 3 x * (flrw a k ha).christoffel 3 2 3 x) = _
  rw [hd1, hd2, Fin.sum_univ_four,
      flrw_christoffel_220 hx, flrw_christoffel_033 hx,
      flrw_christoffel_221 hx, flrw_christoffel_133 hx,
      flrw_christoffel_iii_eq_zero hx (by decide : (2 : Fin 4) ≠ 1),
      flrw_christoffel_iij_eq_zero_of_lt hx (by decide : (2 : Fin 4) < 3),
      flrw_christoffel_233 hx, flrw_christoffel_323 hx]
  field_simp [ha0, hr, hsin]
  ring

/-- Unified time-space sectional curvature formula `R^0_{j0j} = (a'' / a) g_{jj}` for `j ≠ 0`. -/
theorem flrw_riemann_0j0j {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) {j : Fin 4} (hj : j ≠ 0) :
    (flrw a k ha).riemann 0 j 0 j x =
      (deriv (deriv a) (x 0) / a (x 0)) * (flrwDiag a k ha).diag j x := by
  have ha0 : a (x 0) ≠ 0 := hx.1
  have hkr : 1 - k * (x 1) ^ 2 ≠ 0 := ne_of_gt hx.2.1
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · exact absurd rfl hj
  · rw [flrw_riemann_0101 hx, flrwDiag_diag_1]; field_simp [ha0, hkr]
  · rw [flrw_riemann_0202 hx, flrwDiag_diag_2]; field_simp [ha0]
  · rw [flrw_riemann_0303 hx, flrwDiag_diag_3]; field_simp [ha0]

/-- Unified space-time sectional curvature formula `R^j_{0j0} = -a'' / a` for `j ≠ 0`. -/
theorem flrw_riemann_j0j0 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) {j : Fin 4} (hj : j ≠ 0) :
    (flrw a k ha).riemann j 0 j 0 x = -(deriv (deriv a) (x 0) / a (x 0)) := by
  have hdj : (flrwDiag a k ha).diag j x ≠ 0 := (flrwDiag a k ha).diag_ne_zero x hx j
  rw [(flrw a k ha).riemann_antisymm_last j 0 j 0 x,
      flrw, DiagonalMetric.riemann_diag_swap_first _ hx (flrw_isSmooth ha) 0 j 0 j,
      ← flrw, flrwDiag_diag_0, flrw_riemann_0j0j hx hj]
  field_simp [hdj]

/-- Unified space-space sectional curvature formula
`R^i_{jij} = (((a')² + k) / a²) g_{jj}` for distinct spatial indices `i, j ∈ {1, 2, 3}`. -/
theorem flrw_riemann_ijij {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k)
    {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    (flrw a k ha).riemann i j i j x =
      ((deriv a (x 0) ^ 2 + k) / a (x 0) ^ 2) * (flrwDiag a k ha).diag j x := by
  have ha0 : a (x 0) ≠ 0 := hx.1
  have swap_pair : ∀ {p q : Fin 4},
      (flrw a k ha).riemann p q p q x =
        ((deriv a (x 0) ^ 2 + k) / a (x 0) ^ 2) * (flrwDiag a k ha).diag q x →
      (flrw a k ha).riemann q p q p x =
        ((deriv a (x 0) ^ 2 + k) / a (x 0) ^ 2) * (flrwDiag a k ha).diag p x := by
    intro p q hpq
    have hdp : (flrwDiag a k ha).diag p x ≠ 0 := (flrwDiag a k ha).diag_ne_zero x hx p
    have hdq : (flrwDiag a k ha).diag q x ≠ 0 := (flrwDiag a k ha).diag_ne_zero x hx q
    rw [(flrw a k ha).riemann_antisymm_last q p q p x,
        flrw, DiagonalMetric.riemann_diag_swap_first _ hx (flrw_isSmooth ha) p q p q,
        ← flrw, hpq]
    field_simp [hdp, hdq]
  have h12 : (flrw a k ha).riemann 1 2 1 2 x =
      ((deriv a (x 0) ^ 2 + k) / a (x 0) ^ 2) * (flrwDiag a k ha).diag 2 x := by
    rw [flrw_riemann_1212 hx, flrwDiag_diag_2]; field_simp [ha0]
  have h13 : (flrw a k ha).riemann 1 3 1 3 x =
      ((deriv a (x 0) ^ 2 + k) / a (x 0) ^ 2) * (flrwDiag a k ha).diag 3 x := by
    rw [flrw_riemann_1313 hx, flrwDiag_diag_3]; field_simp [ha0]
  have h23 : (flrw a k ha).riemann 2 3 2 3 x =
      ((deriv a (x 0) ^ 2 + k) / a (x 0) ^ 2) * (flrwDiag a k ha).diag 3 x := by
    rw [flrw_riemann_2323 hx, flrwDiag_diag_3]; field_simp [ha0]
  fin_cases i <;> fin_cases j <;> dsimp only
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact absurd rfl hj
  · exact absurd rfl hij
  · exact h12
  · exact h13
  · exact absurd rfl hj
  · exact swap_pair h12
  · exact absurd rfl hij
  · exact h23
  · exact absurd rfl hj
  · exact swap_pair h13
  · exact swap_pair h23
  · exact absurd rfl hij

/-- Helper: for any diagonal metric and pairwise distinct indices `i, j, l`,
`R^i_{jil} = -∂_l Γ^i_{ij} + Γ^i_{il} Γ^l_{lj} + Γ^i_{ij} Γ^j_{lj} - Γ^i_{il} Γ^i_{ij}`. -/
private lemma riemann_diag_three_distinct {n : ℕ} (d : DiagonalMetric n) {x : Fin n → ℝ}
    (hx : x ∈ d.domain) {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    d.toMetricField.riemann i j i l x =
      -partialDeriv l (d.toMetricField.christoffel i i j) x +
      d.toMetricField.christoffel i i l x * d.toMetricField.christoffel l l j x +
      d.toMetricField.christoffel i i j x * d.toMetricField.christoffel j l j x -
      d.toMetricField.christoffel i i l x * d.toMetricField.christoffel i i j x := by
  unfold MetricField.riemann
  have hd1 : partialDeriv i (d.toMetricField.christoffel i l j) x = 0 := by
    rw [partialDeriv_congr_on i d.isOpen_domain hx
      (fun y hy => d.christoffel_diag_all_ne hy hil hij hjl.symm)]
    exact partialDeriv_const i 0 x
  have hs1 : ∑ lam : Fin n,
      d.toMetricField.christoffel i i lam x * d.toMetricField.christoffel lam l j x =
      d.toMetricField.christoffel i i l x * d.toMetricField.christoffel l l j x +
      d.toMetricField.christoffel i i j x * d.toMetricField.christoffel j l j x := by
    have hl : l ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ l
    have hj : j ∈ (Finset.univ : Finset (Fin n)).erase l :=
      Finset.mem_erase.mpr ⟨hjl, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hl, ← Finset.add_sum_erase _ _ hj]
    have hrest : ∑ lam ∈ ((Finset.univ : Finset (Fin n)).erase l).erase j,
        d.toMetricField.christoffel i i lam x * d.toMetricField.christoffel lam l j x = 0 := by
      refine Finset.sum_eq_zero fun lam hlam => ?_
      have hlj : lam ≠ j := (Finset.mem_erase.mp hlam).1
      have hll : lam ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hlam).2).1
      rw [d.christoffel_diag_all_ne hx hll hlj hjl.symm, mul_zero]
    rw [hrest, add_zero]
  have hs2 : ∑ lam : Fin n,
      d.toMetricField.christoffel i l lam x * d.toMetricField.christoffel lam i j x =
      d.toMetricField.christoffel i i l x * d.toMetricField.christoffel i i j x := by
    have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
    rw [← Finset.add_sum_erase _ _ hi]
    have hrest : ∑ lam ∈ (Finset.univ : Finset (Fin n)).erase i,
        d.toMetricField.christoffel i l lam x * d.toMetricField.christoffel lam i j x = 0 := by
      refine Finset.sum_eq_zero fun lam hlam => ?_
      have hli : lam ≠ i := (Finset.mem_erase.mp hlam).1
      by_cases hll : lam = l
      · subst hll
        rw [d.christoffel_diag_all_ne hx hil.symm hjl.symm hij, mul_zero]
      · rw [d.christoffel_diag_all_ne hx hil hli.symm (Ne.symm hll), zero_mul]
    rw [hrest, add_zero, d.toMetricField.christoffel_symm hx i l i]
  rw [hd1, hs1, hs2]
  ring

private lemma flrw_partialDeriv_christoffel_iij_eq_zero {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k)
    {i j l : Fin 4} (hij : i ≠ j) (hjl : j ≠ l) :
    partialDeriv l ((flrw a k ha).christoffel i i j) x = 0 := by
  by_cases hlt : i < j
  · rw [partialDeriv_congr_on l (flrwDiag a k ha).isOpen_domain hx
      (fun y hy => flrw_christoffel_iij_eq_zero_of_lt hy hlt)]
    exact partialDeriv_const l 0 x
  · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) hij.symm
    have hdiff_a'a : DifferentiableAt ℝ (fun t => deriv a t / a t) (x 0) :=
      (flrw_diff_deriv_a ha (x 0)).div (flrw_diff_a ha (x 0)) hx.1
    have hdiff_inv_r : DifferentiableAt ℝ (fun r : ℝ => 1 / r) (x 1) :=
      (differentiableAt_const (1 : ℝ)).div differentiableAt_id (ne_of_gt hx.2.2.1)
    have hdiff_cot : DifferentiableAt ℝ (fun θ => Real.cos θ / Real.sin θ) (x 2) :=
      Real.differentiableAt_cos.div Real.differentiableAt_sin hx.2.2.2
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl
    all_goals try exact absurd hgt (by decide)
    · rw [partialDeriv_congr_on l (flrwDiag a k ha).isOpen_domain hx
        (fun y hy => flrw_christoffel_110 hy),
        partialDeriv_comp_coord (φ := fun t => deriv a t / a t) l 0 hdiff_a'a]
      simp [hjl]
    · rw [partialDeriv_congr_on l (flrwDiag a k ha).isOpen_domain hx
        (fun y hy => flrw_christoffel_220 hy),
        partialDeriv_comp_coord (φ := fun t => deriv a t / a t) l 0 hdiff_a'a]
      simp [hjl]
    · rw [partialDeriv_congr_on l (flrwDiag a k ha).isOpen_domain hx
        (fun y hy => flrw_christoffel_221 hy),
        partialDeriv_comp_coord (φ := fun r => 1 / r) l 1 hdiff_inv_r]
      simp [hjl]
    · rw [partialDeriv_congr_on l (flrwDiag a k ha).isOpen_domain hx
        (fun y hy => flrw_christoffel_330 hy),
        partialDeriv_comp_coord (φ := fun t => deriv a t / a t) l 0 hdiff_a'a]
      simp [hjl]
    · rw [partialDeriv_congr_on l (flrwDiag a k ha).isOpen_domain hx
        (fun y hy => flrw_christoffel_331 hy),
        partialDeriv_comp_coord (φ := fun r => 1 / r) l 1 hdiff_inv_r]
      simp [hjl]
    · rw [partialDeriv_congr_on l (flrwDiag a k ha).isOpen_domain hx
        (fun y hy => flrw_christoffel_332 hy),
        partialDeriv_comp_coord (φ := fun θ => Real.cos θ / Real.sin θ) l 2 hdiff_cot]
      simp [hjl]

/-- All three-distinct-index Riemann components `R^i_{jil}` vanish in FLRW spacetime. -/
theorem flrw_riemann_three_distinct {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k)
    {i j l : Fin 4} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    (flrw a k ha).riemann i j i l x = 0 := by
  rw [flrw, riemann_diag_three_distinct (flrwDiag a k ha) hx hij hil hjl]
  change -partialDeriv l ((flrw a k ha).christoffel i i j) x +
    (flrw a k ha).christoffel i i l x * (flrw a k ha).christoffel l l j x +
    (flrw a k ha).christoffel i i j x * (flrw a k ha).christoffel j l j x -
    (flrw a k ha).christoffel i i l x * (flrw a k ha).christoffel i i j x = 0
  rw [flrw_partialDeriv_christoffel_iij_eq_zero hx hij hjl, neg_zero, zero_add]
  have hchr : ∀ {p q : Fin 4}, q < p →
      (flrw a k ha).christoffel p p q x =
        match q with
        | ⟨0, _⟩ => deriv a (x 0) / a (x 0)
        | ⟨1, _⟩ => 1 / x 1
        | ⟨2, _⟩ => Real.cos (x 2) / Real.sin (x 2)
        | ⟨3, _⟩ => 0 := by
    intro p q hqp
    fin_cases p <;> fin_cases q <;> dsimp only
    all_goals try exact absurd hqp (by decide)
    · exact flrw_christoffel_110 hx
    · exact flrw_christoffel_220 hx
    · exact flrw_christoffel_221 hx
    · exact flrw_christoffel_330 hx
    · exact flrw_christoffel_331 hx
    · exact flrw_christoffel_332 hx
  by_cases hli : l < i
  · by_cases hjl_lt : j < l
    · have hji : j < i := lt_trans hjl_lt hli
      rw [hchr hjl_lt, hchr hji, flrw_christoffel_iji_eq_zero_of_lt hx hjl_lt]
      ring
    · have hlj : l < j := lt_of_le_of_ne (not_lt.mp hjl_lt) hjl.symm
      rw [flrw_christoffel_iij_eq_zero_of_lt hx hlj]
      by_cases hji : j < i
      · rw [(flrw a k ha).christoffel_symm hx j l j, hchr hlj, hchr hli]
        ring
      · have hij_lt : i < j := lt_of_le_of_ne (not_lt.mp hji) hij
        rw [flrw_christoffel_iij_eq_zero_of_lt hx hij_lt]
        ring
  · have hil_lt : i < l := lt_of_le_of_ne (not_lt.mp hli) hil
    rw [flrw_christoffel_iij_eq_zero_of_lt hx hil_lt]
    by_cases hji : j < i
    · have hjl_lt : j < l := lt_trans hji hil_lt
      rw [flrw_christoffel_iji_eq_zero_of_lt hx hjl_lt]
      ring
    · have hij_lt : i < j := lt_of_le_of_ne (not_lt.mp hji) hij
      rw [flrw_christoffel_iij_eq_zero_of_lt hx hij_lt]
      ring

/-- Master vanishing theorem for the FLRW Riemann tensor: `R^ρ_{σμν} = 0` unless
`ρ ≠ σ` and `{ρ, σ} = {μ, ν}`. -/
theorem flrw_riemann_eq_zero_of_ne {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k)
    {ρ σ μ ν : Fin 4}
    (h : ¬((ρ ≠ σ) ∧ ((ρ = μ ∧ σ = ν) ∨ (ρ = ν ∧ σ = μ)))) :
    (flrw a k ha).riemann ρ σ μ ν x = 0 := by
  by_cases hρσ : ρ = σ
  · subst hρσ
    exact (flrwDiag a k ha).riemann_diag_first_eq_zero hx (flrw_isSmooth ha) ρ μ ν
  · by_cases hμν : μ = ν
    · subst hμν
      exact (flrwDiag a k ha).riemann_diag_self_zero ρ σ μ x
    · by_cases hρμ : ρ = μ
      · subst hρμ
        have hσν : σ ≠ ν := fun h' => h ⟨hρσ, Or.inl ⟨rfl, h'⟩⟩
        exact flrw_riemann_three_distinct hx hρσ hμν hσν
      · by_cases hρν : ρ = ν
        · subst hρν
          have hσμ : σ ≠ μ := fun h' => h ⟨hρσ, Or.inr ⟨rfl, h'⟩⟩
          rw [(flrw a k ha).riemann_antisymm_last ρ σ μ ρ x,
              flrw_riemann_three_distinct hx hρσ (Ne.symm hμν) hσμ, neg_zero]
        · by_cases hσμ : σ = μ
          · subst hσμ
            rw [flrw, DiagonalMetric.riemann_diag_swap_first _ hx (flrw_isSmooth ha) σ ρ σ ν,
                ← flrw, flrw_riemann_three_distinct hx (Ne.symm hρσ) hμν hρν, mul_zero]
          · by_cases hσν : σ = ν
            · subst hσν
              rw [flrw, DiagonalMetric.riemann_diag_swap_first _ hx (flrw_isSmooth ha) σ ρ μ σ,
                  ← flrw, (flrw a k ha).riemann_antisymm_last σ ρ μ σ x,
                  flrw_riemann_three_distinct hx (Ne.symm hρσ) (Ne.symm hμν) hρμ, neg_zero, mul_zero]
            · exact (flrwDiag a k ha).riemann_diag_all_ne hx hρσ hρμ hρν hσμ hσν hμν

end Riemann

section RicciScalarEinstein

variable {a : ℝ → ℝ} {k : ℝ} {ha : ContDiff ℝ 2 a}

/-- Time-time component of the FLRW Ricci tensor: `R_{00} = -3 a'' / a`. -/
theorem flrw_ricci_00 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).ricci 0 0 x = -3 * deriv (deriv a) (x 0) / a (x 0) := by
  have h00 : (flrw a k ha).riemann 0 0 0 0 x = 0 :=
    (flrwDiag a k ha).riemann_diag_self_zero 0 0 0 x
  rw [MetricField.ricci, Fin.sum_univ_four, h00,
      flrw_riemann_j0j0 hx (by decide : (1 : Fin 4) ≠ 0),
      flrw_riemann_j0j0 hx (by decide : (2 : Fin 4) ≠ 0),
      flrw_riemann_j0j0 hx (by decide : (3 : Fin 4) ≠ 0)]
  ring

/-- Spatial diagonal components of the FLRW Ricci tensor (`i ∈ {1, 2, 3}`):
`R_{ii} = (a''/a + 2 (a')²/a² + 2 k/a²) g_{ii}`. -/
theorem flrw_ricci_spatial {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k)
    {i : Fin 4} (hi : i ≠ 0) :
    (flrw a k ha).ricci i i x =
      (deriv (deriv a) (x 0) / a (x 0) +
       2 * deriv a (x 0) ^ 2 / a (x 0) ^ 2 +
       2 * k / a (x 0) ^ 2) * (flrw a k ha).val x i i := by
  have hself : ∀ j : Fin 4, (flrw a k ha).riemann j j j j x = 0 := fun j =>
    (flrwDiag a k ha).riemann_diag_self_zero j j j x
  rw [MetricField.ricci, Fin.sum_univ_four, flrw, DiagonalMetric.toMetricField_val_diag, ← flrw]
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · exact absurd rfl hi
  · rw [flrw_riemann_0j0j hx (by decide : (1 : Fin 4) ≠ 0),
        hself 1,
        flrw_riemann_ijij hx (by decide : (2 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 0)
          (by decide : (2 : Fin 4) ≠ 1),
        flrw_riemann_ijij hx (by decide : (3 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 0)
          (by decide : (3 : Fin 4) ≠ 1)]
    ring
  · rw [flrw_riemann_0j0j hx (by decide : (2 : Fin 4) ≠ 0),
        flrw_riemann_ijij hx (by decide : (1 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 0)
          (by decide : (1 : Fin 4) ≠ 2),
        hself 2,
        flrw_riemann_ijij hx (by decide : (3 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 0)
          (by decide : (3 : Fin 4) ≠ 2)]
    ring
  · rw [flrw_riemann_0j0j hx (by decide : (3 : Fin 4) ≠ 0),
        flrw_riemann_ijij hx (by decide : (1 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 0)
          (by decide : (1 : Fin 4) ≠ 3),
        flrw_riemann_ijij hx (by decide : (2 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 0)
          (by decide : (2 : Fin 4) ≠ 3),
        hself 3]
    ring

/-- Off-diagonal components of the FLRW Ricci tensor vanish: `R_{μν} = 0` for `μ ≠ ν`. -/
theorem flrw_ricci_offDiag {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k)
    {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (flrw a k ha).ricci μ ν x = 0 := by
  rw [MetricField.ricci]
  refine Finset.sum_eq_zero fun ρ _ => ?_
  apply flrw_riemann_eq_zero_of_ne hx
  rintro ⟨hρμ, ⟨_, h2⟩ | ⟨_, h2⟩⟩
  · exact hμν h2
  · exact hρμ h2.symm

/-- The Ricci scalar curvature of FLRW spacetime:
`R = 6 (a''/a + (a')²/a² + k/a²)`. -/
theorem flrw_scalarCurvature {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).scalarCurvature x =
      6 * (deriv (deriv a) (x 0) / a (x 0) +
           deriv a (x 0) ^ 2 / a (x 0) ^ 2 +
           k / a (x 0) ^ 2) := by
  have hd1 : (flrwDiag a k ha).diag 1 x ≠ 0 := (flrwDiag a k ha).diag_ne_zero x hx 1
  have hd2 : (flrwDiag a k ha).diag 2 x ≠ 0 := (flrwDiag a k ha).diag_ne_zero x hx 2
  have hd3 : (flrwDiag a k ha).diag 3 x ≠ 0 := (flrwDiag a k ha).diag_ne_zero x hx 3
  rw [flrw, DiagonalMetric.scalarCurvature_diag _ hx, Fin.sum_univ_four]
  simp only [show (flrwDiag a k ha).toMetricField = flrw a k ha from rfl, flrwDiag_diag_0,
    flrw_ricci_00 hx,
    flrw_ricci_spatial hx (by decide : (1 : Fin 4) ≠ 0),
    flrw_ricci_spatial hx (by decide : (2 : Fin 4) ≠ 0),
    flrw_ricci_spatial hx (by decide : (3 : Fin 4) ≠ 0)]
  simp only [flrw, DiagonalMetric.toMetricField_val_diag]
  field_simp [hd1, hd2, hd3]
  ring

/-- Time-time component of the FLRW Einstein tensor:
`G_{00} = 3 ((a')² + k) / a²`. -/
theorem flrw_einstein_00 {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).einstein 0 0 x =
      3 * (deriv a (x 0) ^ 2 + k) / a (x 0) ^ 2 := by
  have ha0 : a (x 0) ≠ 0 := hx.1
  rw [flrw, DiagonalMetric.einstein_diag_self, ← flrw,
      flrw_ricci_00 hx, flrw_scalarCurvature hx, flrwDiag_diag_0]
  field_simp [ha0]
  ring

/-- Spatial diagonal components of the FLRW Einstein tensor (`i ∈ {1, 2, 3}`):
`G_{ii} = -(2 a''/a + ((a')² + k)/a²) g_{ii}`. -/
theorem flrw_einstein_spatial {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k)
    {i : Fin 4} (hi : i ≠ 0) :
    (flrw a k ha).einstein i i x =
      -(2 * deriv (deriv a) (x 0) / a (x 0) +
        (deriv a (x 0) ^ 2 + k) / a (x 0) ^ 2) * (flrw a k ha).val x i i := by
  have ha0 : a (x 0) ≠ 0 := hx.1
  rw [flrw, DiagonalMetric.einstein_diag_self, DiagonalMetric.toMetricField_val_diag, ← flrw,
      flrw_ricci_spatial hx hi, flrw_scalarCurvature hx,
      flrw, DiagonalMetric.toMetricField_val_diag]
  field_simp [ha0]
  ring

/-- Off-diagonal components of the FLRW Einstein tensor vanish: `G_{μν} = 0` for `μ ≠ ν`. -/
theorem flrw_einstein_offDiag {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k)
    {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (flrw a k ha).einstein μ ν x = 0 := by
  rw [flrw, DiagonalMetric.einstein_diag_offDiag _ hμν, ← flrw, flrw_ricci_offDiag hx hμν]

end RicciScalarEinstein

section Kretschmann

variable {a : ℝ → ℝ} {k : ℝ} {ha : ContDiff ℝ 2 a}

/-- The Kretschmann scalar invariant of FLRW spacetime:
`K = 12 ((a''/a)² + ((a')² + k)² / a⁴)`. -/
theorem flrw_kretschmann {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).kretschmann x =
      12 * ((deriv (deriv a) (x 0) / a (x 0)) ^ 2 +
            (deriv a (x 0) ^ 2 + k) ^ 2 / a (x 0) ^ 4) := by
  have ha0 : a (x 0) ≠ 0 := hx.1
  have hinner : ∀ ρ σ : Fin 4,
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        (flrwDiag a k ha).diag ρ x * ((flrwDiag a k ha).diag σ x)⁻¹ *
        ((flrwDiag a k ha).diag μ x)⁻¹ * ((flrwDiag a k ha).diag ν x)⁻¹ *
        (flrw a k ha).riemann ρ σ μ ν x ^ 2) =
      if ρ = σ then 0
      else 2 * (((flrwDiag a k ha).diag σ x)⁻¹ * (flrw a k ha).riemann ρ σ ρ σ x) ^ 2 := by
    intro ρ σ
    by_cases hρσ : ρ = σ
    · subst hρσ
      simp only [↓reduceIte]
      refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
      have h0 : (flrw a k ha).riemann ρ ρ μ ν x = 0 :=
        (flrwDiag a k ha).riemann_diag_first_eq_zero hx (flrw_isSmooth ha) ρ μ ν
      rw [h0]
      ring
    · simp only [hρσ, ↓reduceIte]
      have hdρ : (flrwDiag a k ha).diag ρ x ≠ 0 := (flrwDiag a k ha).diag_ne_zero x hx ρ
      have hdσ : (flrwDiag a k ha).diag σ x ≠ 0 := (flrwDiag a k ha).diag_ne_zero x hx σ
      have hμ : ∀ μ : Fin 4,
          (∑ ν : Fin 4,
            (flrwDiag a k ha).diag ρ x * ((flrwDiag a k ha).diag σ x)⁻¹ *
            ((flrwDiag a k ha).diag μ x)⁻¹ * ((flrwDiag a k ha).diag ν x)⁻¹ *
            (flrw a k ha).riemann ρ σ μ ν x ^ 2) =
          if μ = ρ then
            (((flrwDiag a k ha).diag σ x)⁻¹ * (flrw a k ha).riemann ρ σ ρ σ x) ^ 2
          else if μ = σ then
            (((flrwDiag a k ha).diag σ x)⁻¹ * (flrw a k ha).riemann ρ σ ρ σ x) ^ 2
          else 0 := by
        intro μ
        by_cases hμρ : μ = ρ
        · subst μ
          simp only [↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ)]
          have hrest : ∑ ν ∈ (Finset.univ : Finset (Fin 4)).erase σ,
              (flrwDiag a k ha).diag ρ x * ((flrwDiag a k ha).diag σ x)⁻¹ *
              ((flrwDiag a k ha).diag ρ x)⁻¹ * ((flrwDiag a k ha).diag ν x)⁻¹ *
              (flrw a k ha).riemann ρ σ ρ ν x ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun ν hν => ?_
            have hνσ : ν ≠ σ := (Finset.mem_erase.mp hν).1
            have h0 : (flrw a k ha).riemann ρ σ ρ ν x = 0 := by
              apply flrw_riemann_eq_zero_of_ne hx
              rintro ⟨_, ⟨_, h'⟩ | ⟨_, h'⟩⟩
              · exact hνσ h'.symm
              · exact hρσ h'.symm
            rw [h0]; ring
          rw [hrest, add_zero]
          field_simp [hdρ, hdσ]
        · simp only [hμρ, ↓reduceIte]
          by_cases hμσ : μ = σ
          · subst μ
            simp only [↓reduceIte]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ρ)]
            have hrest : ∑ ν ∈ (Finset.univ : Finset (Fin 4)).erase ρ,
                (flrwDiag a k ha).diag ρ x * ((flrwDiag a k ha).diag σ x)⁻¹ *
                ((flrwDiag a k ha).diag σ x)⁻¹ * ((flrwDiag a k ha).diag ν x)⁻¹ *
                (flrw a k ha).riemann ρ σ σ ν x ^ 2 = 0 := by
              refine Finset.sum_eq_zero fun ν hν => ?_
              have hνρ : ν ≠ ρ := (Finset.mem_erase.mp hν).1
              have h0 : (flrw a k ha).riemann ρ σ σ ν x = 0 := by
                apply flrw_riemann_eq_zero_of_ne hx
                rintro ⟨_, ⟨h', _⟩ | ⟨h', _⟩⟩
                · exact hρσ h'
                · exact hνρ h'.symm
              rw [h0]; ring
            rw [hrest, add_zero, (flrw a k ha).riemann_antisymm_last ρ σ σ ρ x]
            field_simp [hdρ, hdσ]
          · simp only [hμσ, ↓reduceIte]
            refine Finset.sum_eq_zero fun ν _ => ?_
            have h0 : (flrw a k ha).riemann ρ σ μ ν x = 0 := by
              apply flrw_riemann_eq_zero_of_ne hx
              rintro ⟨_, ⟨h', _⟩ | ⟨_, h'⟩⟩
              · exact hμρ h'.symm
              · exact hμσ h'.symm
            rw [h0]; ring
      simp_rw [hμ]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ρ),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hρσ, Finset.mem_univ σ⟩)]
      have hrest : ∑ μ ∈ ((Finset.univ : Finset (Fin 4)).erase ρ).erase σ,
          (if μ = ρ then
            (((flrwDiag a k ha).diag σ x)⁻¹ * (flrw a k ha).riemann ρ σ ρ σ x) ^ 2
          else if μ = σ then
            (((flrwDiag a k ha).diag σ x)⁻¹ * (flrw a k ha).riemann ρ σ ρ σ x) ^ 2
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun μ hμ => ?_
        have h1 : μ ≠ σ := (Finset.mem_erase.mp hμ).1
        have h2 : μ ≠ ρ := (Finset.mem_erase.mp (Finset.mem_erase.mp hμ).2).1
        simp [h1, h2]
      rw [hrest, add_zero]
      simp only [Ne.symm hρσ, ↓reduceIte]
      ring
  have hterm : ∀ ρ σ : Fin 4, ρ ≠ σ →
      (((flrwDiag a k ha).diag σ x)⁻¹ * (flrw a k ha).riemann ρ σ ρ σ x) ^ 2 =
        if ρ = 0 ∨ σ = 0 then (deriv (deriv a) (x 0) / a (x 0)) ^ 2
        else ((deriv a (x 0) ^ 2 + k) / a (x 0) ^ 2) ^ 2 := by
    intro ρ σ hρσ
    have hdσ : (flrwDiag a k ha).diag σ x ≠ 0 := (flrwDiag a k ha).diag_ne_zero x hx σ
    by_cases hρ0 : ρ = 0
    · subst hρ0
      simp only [true_or, ↓reduceIte]
      rw [flrw_riemann_0j0j hx (Ne.symm hρσ)]
      field_simp [hdσ]
    · by_cases hσ0 : σ = 0
      · subst hσ0
        simp only [or_true, ↓reduceIte]
        rw [flrwDiag_diag_0, flrw_riemann_j0j0 hx hρ0]
        ring
      · simp only [hρ0, hσ0, or_self, ↓reduceIte]
        rw [flrw_riemann_ijij hx hρ0 hσ0 hρσ]
        field_simp [hdσ]
  rw [flrw, DiagonalMetric.kretschmann_diag _ hx]
  simp only [show (flrwDiag a k ha).toMetricField = flrw a k ha from rfl, hinner]
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, ↓reduceIte,
    show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
    show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
    show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
    hterm 0 1 (by decide), hterm 0 2 (by decide), hterm 0 3 (by decide),
    hterm 1 0 (by decide), hterm 1 2 (by decide), hterm 1 3 (by decide),
    hterm 2 0 (by decide), hterm 2 1 (by decide), hterm 2 3 (by decide),
    hterm 3 0 (by decide), hterm 3 1 (by decide), hterm 3 2 (by decide),
    or_self, or_true, true_or]
  field_simp [ha0]
  ring

end Kretschmann

section Friedmann

variable {a : ℝ → ℝ} {k : ℝ} {ha : ContDiff ℝ 2 a}

/-- The Friedmann equations for a 4D FLRW universe with a comoving perfect fluid
(`T_{00} = ρ`, `T_{ii} = p g_{ii}` for `i ∈ {1, 2, 3}`, `T_{μν} = 0` for `μ ≠ ν`) and
cosmological constant `Λ`: the Einstein field equations
`G_{μν} + Λ g_{μν} = 8 π T_{μν}` hold for all `μ, ν` if and only if the two Friedmann equations
`3 ((a')² + k) / a² - Λ = 8 π ρ` and `-(2 a'' / a + ((a')² + k) / a²) + Λ = 8 π p` hold. -/
theorem flrw_friedmann_iff {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k)
    (ρ p Λ : ℝ) (T : Fin 4 → Fin 4 → ℝ)
    (hT00 : T 0 0 = ρ)
    (hTii : ∀ i : Fin 4, i ≠ 0 → T i i = p * (flrw a k ha).val x i i)
    (hToff : ∀ μ ν : Fin 4, μ ≠ ν → T μ ν = 0) :
    (∀ μ ν : Fin 4,
      (flrw a k ha).einstein μ ν x + Λ * (flrw a k ha).val x μ ν = 8 * Real.pi * T μ ν) ↔
    (3 * (deriv a (x 0) ^ 2 + k) / a (x 0) ^ 2 - Λ = 8 * Real.pi * ρ ∧
     -(2 * deriv (deriv a) (x 0) / a (x 0) + (deriv a (x 0) ^ 2 + k) / a (x 0) ^ 2) + Λ =
       8 * Real.pi * p) := by
  constructor
  · intro hEFE
    constructor
    · have h0 := hEFE 0 0
      rw [flrw_einstein_00 hx, flrw, DiagonalMetric.toMetricField_val_diag, flrwDiag_diag_0,
          hT00] at h0
      linarith
    · have h1 := hEFE 1 1
      have h10 : (1 : Fin 4) ≠ 0 := by decide
      have hd1 : (flrwDiag a k ha).diag 1 x ≠ 0 := (flrwDiag a k ha).diag_ne_zero x hx 1
      rw [flrw_einstein_spatial hx h10, hTii 1 h10, flrw, DiagonalMetric.toMetricField_val_diag] at h1
      have hmul :
          (-(2 * deriv (deriv a) (x 0) / a (x 0) + (deriv a (x 0) ^ 2 + k) / a (x 0) ^ 2) + Λ) *
            (flrwDiag a k ha).diag 1 x =
          (8 * Real.pi * p) * (flrwDiag a k ha).diag 1 x := by
        linarith
      exact mul_right_cancel₀ hd1 hmul
  · rintro ⟨hF1, hF2⟩ μ ν
    by_cases hμν : μ = ν
    · subst hμν
      by_cases hμ0 : μ = 0
      · subst hμ0
        rw [flrw_einstein_00 hx, flrw, DiagonalMetric.toMetricField_val_diag, flrwDiag_diag_0, hT00]
        linarith
      · rw [flrw_einstein_spatial hx hμ0, hTii μ hμ0]
        calc
          -(2 * deriv (deriv a) (x 0) / a (x 0) + (deriv a (x 0) ^ 2 + k) / a (x 0) ^ 2) *
              (flrw a k ha).val x μ μ + Λ * (flrw a k ha).val x μ μ
            = (-(2 * deriv (deriv a) (x 0) / a (x 0) + (deriv a (x 0) ^ 2 + k) / a (x 0) ^ 2) + Λ) *
                (flrw a k ha).val x μ μ := by ring
          _ = (8 * Real.pi * p) * (flrw a k ha).val x μ μ := by rw [hF2]
          _ = 8 * Real.pi * (p * (flrw a k ha).val x μ μ) := by ring
    · rw [flrw_einstein_offDiag hx hμν, hToff μ ν hμν,
          flrw, DiagonalMetric.toMetricField_val_offDiag _ x hμν]
      ring

end Friedmann

section ErgonomicAPI

/-- Explicit-smoothness variant of `flrw_ricci_00`. -/
theorem flrw_ricci_00' {a : ℝ → ℝ} {k : ℝ} (ha : ContDiff ℝ 2 a) {x : Fin 4 → ℝ}
    (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).ricci 0 0 x = -3 * deriv (deriv a) (x 0) / a (x 0) :=
  flrw_ricci_00 hx

/-- Explicit-smoothness variant of `flrw_scalarCurvature`. -/
theorem flrw_scalarCurvature' {a : ℝ → ℝ} {k : ℝ} (ha : ContDiff ℝ 2 a) {x : Fin 4 → ℝ}
    (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).scalarCurvature x =
      6 * (deriv (deriv a) (x 0) / a (x 0) + deriv a (x 0) ^ 2 / a (x 0) ^ 2 + k / a (x 0) ^ 2) :=
  flrw_scalarCurvature hx

/-- Explicit-smoothness variant of `flrw_einstein_00`. -/
theorem flrw_einstein_00' {a : ℝ → ℝ} {k : ℝ} (ha : ContDiff ℝ 2 a) {x : Fin 4 → ℝ}
    (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).einstein 0 0 x = 3 * (deriv a (x 0) ^ 2 + k) / a (x 0) ^ 2 :=
  flrw_einstein_00 hx

/-- Explicit-smoothness variant of `flrw_einstein_spatial`. -/
theorem flrw_einstein_spatial' {a : ℝ → ℝ} {k : ℝ} (ha : ContDiff ℝ 2 a) {x : Fin 4 → ℝ}
    (hx : x ∈ flrwDomain a k) {i : Fin 4} (hi : i ≠ 0) :
    (flrw a k ha).einstein i i x =
      -(2 * deriv (deriv a) (x 0) / a (x 0) + (deriv a (x 0) ^ 2 + k) / a (x 0) ^ 2) *
        (flrw a k ha).val x i i :=
  flrw_einstein_spatial hx hi

/-- Explicit-smoothness variant of `flrw_kretschmann`. -/
theorem flrw_kretschmann' {a : ℝ → ℝ} {k : ℝ} (ha : ContDiff ℝ 2 a) {x : Fin 4 → ℝ}
    (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).kretschmann x =
      12 * ((deriv (deriv a) (x 0) / a (x 0)) ^ 2 + (deriv a (x 0) ^ 2 + k) ^ 2 / a (x 0) ^ 4) :=
  flrw_kretschmann hx

/-- Friedmann equations for a 4D FLRW universe with an explicit smoothness argument `ha` and a
free gravitational coupling constant `κ` (`G_{μν} + Λ g_{μν} = κ² T_{μν}`). -/
theorem flrw_friedmann_kappa_iff {a : ℝ → ℝ} {k : ℝ} (ha : ContDiff ℝ 2 a) {x : Fin 4 → ℝ}
    (hx : x ∈ flrwDomain a k) (ρ p Λ κ : ℝ) (T : Fin 4 → Fin 4 → ℝ)
    (hT00 : T 0 0 = ρ)
    (hTii : ∀ i : Fin 4, i ≠ 0 → T i i = p * (flrw a k ha).val x i i)
    (hToff : ∀ μ ν : Fin 4, μ ≠ ν → T μ ν = 0) :
    (∀ μ ν : Fin 4,
      (flrw a k ha).einstein μ ν x + Λ * (flrw a k ha).val x μ ν = κ ^ 2 * T μ ν) ↔
    (3 * (deriv a (x 0) ^ 2 + k) / a (x 0) ^ 2 - Λ = κ ^ 2 * ρ ∧
     -(2 * deriv (deriv a) (x 0) / a (x 0) + (deriv a (x 0) ^ 2 + k) / a (x 0) ^ 2) + Λ =
       κ ^ 2 * p) := by
  constructor
  · intro hEFE
    constructor
    · have h0 := hEFE 0 0
      rw [flrw_einstein_00 hx, flrw, DiagonalMetric.toMetricField_val_diag, flrwDiag_diag_0,
          hT00] at h0
      linarith
    · have h1 := hEFE 1 1
      have h10 : (1 : Fin 4) ≠ 0 := by decide
      have hd1 : (flrwDiag a k ha).diag 1 x ≠ 0 := (flrwDiag a k ha).diag_ne_zero x hx 1
      rw [flrw_einstein_spatial hx h10, hTii 1 h10, flrw, DiagonalMetric.toMetricField_val_diag] at h1
      have hmul :
          (-(2 * deriv (deriv a) (x 0) / a (x 0) + (deriv a (x 0) ^ 2 + k) / a (x 0) ^ 2) + Λ) *
            (flrwDiag a k ha).diag 1 x =
          (κ ^ 2 * p) * (flrwDiag a k ha).diag 1 x := by
        linarith
      exact mul_right_cancel₀ hd1 hmul
  · rintro ⟨hF1, hF2⟩ μ ν
    by_cases hμν : μ = ν
    · subst hμν
      by_cases hμ0 : μ = 0
      · subst hμ0
        rw [flrw_einstein_00 hx, flrw, DiagonalMetric.toMetricField_val_diag, flrwDiag_diag_0, hT00]
        linarith
      · rw [flrw_einstein_spatial hx hμ0, hTii μ hμ0]
        calc
          -(2 * deriv (deriv a) (x 0) / a (x 0) + (deriv a (x 0) ^ 2 + k) / a (x 0) ^ 2) *
              (flrw a k ha).val x μ μ + Λ * (flrw a k ha).val x μ μ
            = (-(2 * deriv (deriv a) (x 0) / a (x 0) + (deriv a (x 0) ^ 2 + k) / a (x 0) ^ 2) + Λ) *
                (flrw a k ha).val x μ μ := by ring
          _ = (κ ^ 2 * p) * (flrw a k ha).val x μ μ := by rw [hF2]
          _ = κ ^ 2 * (p * (flrw a k ha).val x μ μ) := by ring
    · rw [flrw_einstein_offDiag hx hμν, hToff μ ν hμν,
          flrw, DiagonalMetric.toMetricField_val_offDiag _ x hμν]
      ring

/-- At every time `t` with `a t ≠ 0`, there exists a chart point `x ∈ flrwDomain a k` with
`x 0 = t`, for every real curvature parameter `k`. -/
theorem flrwDomain_exists_point (a : ℝ → ℝ) (k t : ℝ) (ht : a t ≠ 0) :
    ∃ x ∈ flrwDomain a k, x 0 = t := by
  let r : ℝ := 1 / (|k| + 1)
  refine ⟨![t, r, Real.pi / 2, 0], ?_, rfl⟩
  have hden : 0 < |k| + 1 := by positivity
  have hr : 0 < r := div_pos zero_lt_one hden
  have hkr : 0 < 1 - k * r ^ 2 := by
    have h1 : k ≤ |k| := le_abs_self k
    have h2 : |k| < (|k| + 1) ^ 2 := by nlinarith [abs_nonneg k]
    have h3 : k < (|k| + 1) ^ 2 := lt_of_le_of_lt h1 h2
    have hsq : 0 < (|k| + 1) ^ 2 := sq_pos_of_pos hden
    have hdiv : k * r ^ 2 = k / (|k| + 1) ^ 2 := by simp [r, div_eq_mul_inv]
    rw [hdiv, sub_pos, div_lt_one hsq]
    exact h3
  refine ⟨ht, hkr, hr, ?_⟩
  simp [Real.sin_pi_div_two]

end ErgonomicAPI

end PseudoRiemannian
