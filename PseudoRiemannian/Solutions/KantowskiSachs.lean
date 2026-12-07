import PseudoRiemannian.Diagonal.Curvature
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The 4D Kantowski–Sachs Anisotropic Cosmological Spacetime

This file formalizes the 4-dimensional spatially homogeneous, anisotropic Kantowski–Sachs
metric in coordinates `(t, r, θ, φ) = (x 0, x 1, x 2, x 3)` for `C^2` scale factors
`A B : ℝ → ℝ`:

`ds² = -dt² + A(t)² dr² + B(t)² dθ² + B(t)² sin²(θ) dφ²`

on the open coordinate chart
`ksDomain A B = {x : Fin 4 → ℝ | A (x 0) ≠ 0 ∧ B (x 0) ≠ 0 ∧ Real.sin (x 2) ≠ 0}`.

## Main results

* `ksDomain`, `ksDiag`, `kantowskiSachs`: open domain, diagonal metric, and `MetricField 4`
* `ks_isSmooth`: `C^2` smoothness on `ksDomain A B`
* Explicit formulas for all 12 nonzero Christoffel symbols and vanishing of the remaining 52
* Explicit formulas for all 12 nonzero sectional Riemann components and vanishing of the rest
* Ricci tensor: `R_{00}`, `R_{11}`, `R_{22}`, `R_{33}`, and `R_{μν} = 0` (`μ ≠ ν`)
* Scalar curvature: `R = 2 A'' / A + 4 B'' / B + 4 A' B' / (A B) + 2 (1 + B'²) / B²`
* Einstein tensor: `G_{00}`, `G_{11}`, `G_{22}`, `G_{33}`, and `G_{μν} = 0` (`μ ≠ ν`)
* Kretschmann scalar:
  `K = 4 ((A'' / A)² + 2 (B'' / B)² + 2 (A' B' / (A B))² + ((1 + B'²) / B²)²)`
* `ks_vacuum_iff`: equivalence between the vacuum Einstein equations `G_{μν} = 0` and the
  Kantowski–Sachs vacuum ODE system.
-/

namespace PseudoRiemannian

open scoped ContDiff

section DomainAndMetric

/-- The open coordinate domain for the 4D Kantowski–Sachs chart `(t, r, θ, φ)`:
`A(t) ≠ 0`, `B(t) ≠ 0`, and `sin θ ≠ 0`. -/
def ksDomain (A B : ℝ → ℝ) : Set (Fin 4 → ℝ) :=
  {x | A (x 0) ≠ 0 ∧ B (x 0) ≠ 0 ∧ Real.sin (x 2) ≠ 0}

/-- `ksDomain A B` is open whenever the scale factors `A` and `B` are continuous. -/
theorem isOpen_ksDomain {A B : ℝ → ℝ} (hA : Continuous A) (hB : Continuous B) :
    IsOpen (ksDomain A B) := by
  have h1 : IsOpen {x : Fin 4 → ℝ | A (x 0) ≠ 0} :=
    isOpen_ne_fun (hA.comp (continuous_apply 0)) continuous_const
  have h2 : IsOpen {x : Fin 4 → ℝ | B (x 0) ≠ 0} :=
    isOpen_ne_fun (hB.comp (continuous_apply 0)) continuous_const
  have h3 : IsOpen {x : Fin 4 → ℝ | Real.sin (x 2) ≠ 0} :=
    isOpen_ne_fun (Real.continuous_sin.comp (continuous_apply 2)) continuous_const
  exact h1.inter (h2.inter h3)

/-- The 4D Kantowski–Sachs metric `diag(-1, A(t)², B(t)², B(t)² sin² θ)`
packaged as a `DiagonalMetric 4`. -/
noncomputable def ksDiag (A B : ℝ → ℝ) (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) :
    DiagonalMetric 4 where
  domain := ksDomain A B
  isOpen_domain := isOpen_ksDomain hA.continuous hB.continuous
  diag i x :=
    match i with
    | 0 => -1
    | 1 => A (x 0) ^ 2
    | 2 => B (x 0) ^ 2
    | 3 => B (x 0) ^ 2 * Real.sin (x 2) ^ 2
  diag_ne_zero x hx i := by
    rcases hx with ⟨hA0, hB0, hsin⟩
    fin_cases i
    · norm_num
    · exact pow_ne_zero 2 hA0
    · exact pow_ne_zero 2 hB0
    · exact mul_ne_zero (pow_ne_zero 2 hB0) (pow_ne_zero 2 hsin)

/-- The 4D Kantowski–Sachs spacetime metric as a `MetricField 4`. -/
noncomputable def kantowskiSachs (A B : ℝ → ℝ) (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) :
    MetricField 4 :=
  (ksDiag A B hA hB).toMetricField

/-- The domain of `ksDiag A B hA hB` is `ksDomain A B`. -/
@[simp]
theorem ksDiag_domain (A B : ℝ → ℝ) (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) :
    (ksDiag A B hA hB).domain = ksDomain A B := rfl

/-- The domain of `kantowskiSachs A B hA hB` is `ksDomain A B`. -/
@[simp]
theorem ks_domain (A B : ℝ → ℝ) (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) :
    (kantowskiSachs A B hA hB).domain = ksDomain A B := rfl

/-- The `0`-th diagonal entry of `ksDiag` is `-1`. -/
@[simp]
theorem ksDiag_diag_0 (A B : ℝ → ℝ) (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) (x : Fin 4 → ℝ) :
    (ksDiag A B hA hB).diag 0 x = -1 := rfl

/-- The `1`-st diagonal entry of `ksDiag` is `A(t)²`. -/
@[simp]
theorem ksDiag_diag_1 (A B : ℝ → ℝ) (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) (x : Fin 4 → ℝ) :
    (ksDiag A B hA hB).diag 1 x = A (x 0) ^ 2 := rfl

/-- The `2`-nd diagonal entry of `ksDiag` is `B(t)²`. -/
@[simp]
theorem ksDiag_diag_2 (A B : ℝ → ℝ) (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) (x : Fin 4 → ℝ) :
    (ksDiag A B hA hB).diag 2 x = B (x 0) ^ 2 := rfl

/-- The `3`-rd diagonal entry of `ksDiag` is `B(t)² sin² θ`. -/
@[simp]
theorem ksDiag_diag_3 (A B : ℝ → ℝ) (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) (x : Fin 4 → ℝ) :
    (ksDiag A B hA hB).diag 3 x = B (x 0) ^ 2 * Real.sin (x 2) ^ 2 := rfl

/-- The 4D Kantowski–Sachs metric is `C^2` on `ksDomain A B` whenever `A` and `B` are `C^2`. -/
theorem ks_isSmooth {A B : ℝ → ℝ} (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) :
    (kantowskiSachs A B hA hB).IsSmooth 2 := by
  rw [kantowskiSachs, DiagonalMetric.toMetricField_isSmooth]
  have hproj : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => x μ) (ksDomain A B) := fun μ =>
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) μ).contDiffOn
  have hA0 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => A (x 0)) (ksDomain A B) :=
    hA.contDiffOn.comp (hproj 0) (fun _ _ => Set.mem_univ _)
  have hB0 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => B (x 0)) (ksDomain A B) :=
    hB.contDiffOn.comp (hproj 0) (fun _ _ => Set.mem_univ _)
  have hsin2 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => Real.sin (x 2) ^ 2) (ksDomain A B) :=
    ((Real.contDiff_sin.of_le le_top).contDiffOn.comp (hproj 2) (fun _ _ => Set.mem_univ _)).pow 2
  intro i
  fin_cases i
  · exact contDiffOn_const
  · exact hA0.pow 2
  · exact hB0.pow 2
  · exact (hB0.pow 2).mul hsin2

end DomainAndMetric

section PartialDerivs

variable {A B : ℝ → ℝ} {hA : ContDiff ℝ 2 A} {hB : ContDiff ℝ 2 B}

private lemma ks_diff_fn {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) : DifferentiableAt ℝ f t :=
  (hf.differentiable (by norm_num)).differentiableAt

private lemma ks_diff_deriv_fn {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    DifferentiableAt ℝ (deriv f) t := by
  have h1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  exact (h1.differentiable one_ne_zero).differentiableAt

private lemma ks_partialDeriv_fn_sq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y : Fin 4 → ℝ => f (y 0) ^ 2) x =
      if (0 : Fin 4) = μ then 2 * f (x 0) * deriv f (x 0) else 0 := by
  have hφ : HasDerivAt (fun t : ℝ => f t ^ 2) (2 * f (x 0) * deriv f (x 0)) (x 0) := by
    have h := ((ks_diff_fn hf (x 0)).hasDerivAt).pow 2
    convert h using 1
    ring
  rw [partialDeriv_comp_coord (φ := fun t => f t ^ 2) μ 0 hφ.differentiableAt, hφ.deriv]

private lemma ks_partialDeriv_sin_sq (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x =
      if (2 : Fin 4) = μ then 2 * Real.sin (x 2) * Real.cos (x 2) else 0 := by
  have hφ : HasDerivAt (fun θ : ℝ => Real.sin θ ^ 2)
      (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
    have h := (Real.hasDerivAt_sin (x 2)).pow 2
    convert h using 1
    ring
  rw [partialDeriv_comp_coord (φ := fun θ => Real.sin θ ^ 2) μ 2 hφ.differentiableAt, hφ.deriv]

private lemma ks_diffAt_fn_sq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ => f (y 0) ^ 2) x :=
  ((ks_diff_fn hf (x 0)).comp x (differentiableAt_apply 0 x)).pow 2

private lemma ks_diffAt_sin_sq (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x :=
  ((Real.differentiableAt_sin).comp x (differentiableAt_apply 2 x)).pow 2

private lemma ks_partialDeriv_diag_0 (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ ((ksDiag A B hA hB).diag 0) x = 0 :=
  partialDeriv_const μ (-1) x

private lemma ks_partialDeriv_diag_1 (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ ((ksDiag A B hA hB).diag 1) x =
      if (0 : Fin 4) = μ then 2 * A (x 0) * deriv A (x 0) else 0 :=
  ks_partialDeriv_fn_sq hA μ x

private lemma ks_partialDeriv_diag_2 (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ ((ksDiag A B hA hB).diag 2) x =
      if (0 : Fin 4) = μ then 2 * B (x 0) * deriv B (x 0) else 0 :=
  ks_partialDeriv_fn_sq hB μ x

private lemma ks_partialDeriv_diag_3 (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ ((ksDiag A B hA hB).diag 3) x =
      (if (0 : Fin 4) = μ then 2 * B (x 0) * deriv B (x 0) * Real.sin (x 2) ^ 2 else 0) +
      (if (2 : Fin 4) = μ then 2 * B (x 0) ^ 2 * Real.sin (x 2) * Real.cos (x 2) else 0) := by
  have heq : (ksDiag A B hA hB).diag 3 =
      fun y : Fin 4 → ℝ => B (y 0) ^ 2 * Real.sin (y 2) ^ 2 := rfl
  rw [heq, partialDeriv_mul μ (ks_diffAt_fn_sq hB x) (ks_diffAt_sin_sq x),
      ks_partialDeriv_fn_sq hB μ x, ks_partialDeriv_sin_sq μ x]
  split_ifs <;> ring

private lemma ks_hasDerivAt_fn_mul_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    HasDerivAt (fun s => f s * deriv f s)
      (deriv f t ^ 2 + f t * deriv (deriv f) t) t := by
  have h := ((ks_diff_fn hf t).hasDerivAt).mul ((ks_diff_deriv_fn hf t).hasDerivAt)
  convert h using 1
  ring

private lemma ks_diffAt_fn_mul_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ => f (y 0) * deriv f (y 0)) x := by
  have h1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => f (y 0)) x :=
    (ks_diff_fn hf (x 0)).comp x (differentiableAt_apply 0 x)
  have h2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => deriv f (y 0)) x := by
    change DifferentiableAt ℝ (deriv f ∘ fun y : Fin 4 → ℝ => y 0) x
    exact (ks_diff_deriv_fn hf (x 0)).comp x (differentiableAt_apply 0 x)
  exact h1.fun_mul h2

private lemma ks_partialDeriv_0_fn_mul_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : Fin 4 → ℝ) :
    partialDeriv 0 (fun y : Fin 4 → ℝ => f (y 0) * deriv f (y 0)) x =
      deriv f (x 0) ^ 2 + f (x 0) * deriv (deriv f) (x 0) := by
  have h := ks_hasDerivAt_fn_mul_deriv hf (x 0)
  rw [partialDeriv_comp_coord (φ := fun s => f s * deriv f s) 0 0 h.differentiableAt, h.deriv]
  simp

end PartialDerivs

section ChristoffelSymbols

variable {A B : ℝ → ℝ} {hA : ContDiff ℝ 2 A} {hB : ContDiff ℝ 2 B} {x : Fin 4 → ℝ}

/-- Nonzero Christoffel symbol `Γ^0_{11} = A A'`. -/
theorem ks_christoffel_0_1_1 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).christoffel 0 1 1 x = A (x 0) * deriv A (x 0) := by
  rw [kantowskiSachs, (ksDiag A B hA hB).christoffel_diag_lower_eq hx (by decide),
      ksDiag_diag_0, ks_partialDeriv_diag_1]
  simp only [↓reduceIte]
  ring

/-- Nonzero Christoffel symbol `Γ^0_{22} = B B'`. -/
theorem ks_christoffel_0_2_2 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).christoffel 0 2 2 x = B (x 0) * deriv B (x 0) := by
  rw [kantowskiSachs, (ksDiag A B hA hB).christoffel_diag_lower_eq hx (by decide),
      ksDiag_diag_0, ks_partialDeriv_diag_2]
  simp only [↓reduceIte]
  ring

/-- Nonzero Christoffel symbol `Γ^0_{33} = B B' sin² θ`. -/
theorem ks_christoffel_0_3_3 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).christoffel 0 3 3 x =
      B (x 0) * deriv B (x 0) * Real.sin (x 2) ^ 2 := by
  rw [kantowskiSachs, (ksDiag A B hA hB).christoffel_diag_lower_eq hx (by decide),
      ksDiag_diag_0, ks_partialDeriv_diag_3]
  simp only [↓reduceIte, show ((2 : Fin 4) = 0) = False by decide]
  ring

/-- Nonzero Christoffel symbol `Γ^1_{01} = A' / A`. -/
theorem ks_christoffel_1_0_1 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).christoffel 1 0 1 x = deriv A (x 0) / A (x 0) := by
  rw [kantowskiSachs, (ksDiag A B hA hB).christoffel_diag_second_eq hx (by decide),
      ksDiag_diag_1, ks_partialDeriv_diag_1]
  have hA0 : A (x 0) ≠ 0 := hx.1
  simp only [↓reduceIte]
  field_simp [hA0]

/-- Nonzero Christoffel symbol `Γ^1_{10} = A' / A`. -/
theorem ks_christoffel_1_1_0 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).christoffel 1 1 0 x = deriv A (x 0) / A (x 0) := by
  rw [(kantowskiSachs A B hA hB).christoffel_symm hx, ks_christoffel_1_0_1 hx]

/-- Nonzero Christoffel symbol `Γ^2_{02} = B' / B`. -/
theorem ks_christoffel_2_0_2 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).christoffel 2 0 2 x = deriv B (x 0) / B (x 0) := by
  rw [kantowskiSachs, (ksDiag A B hA hB).christoffel_diag_second_eq hx (by decide),
      ksDiag_diag_2, ks_partialDeriv_diag_2]
  have hB0 : B (x 0) ≠ 0 := hx.2.1
  simp only [↓reduceIte]
  field_simp [hB0]

/-- Nonzero Christoffel symbol `Γ^2_{20} = B' / B`. -/
theorem ks_christoffel_2_2_0 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).christoffel 2 2 0 x = deriv B (x 0) / B (x 0) := by
  rw [(kantowskiSachs A B hA hB).christoffel_symm hx, ks_christoffel_2_0_2 hx]

/-- Nonzero Christoffel symbol `Γ^2_{33} = -sin θ cos θ`. -/
theorem ks_christoffel_2_3_3 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).christoffel 2 3 3 x = -(Real.sin (x 2) * Real.cos (x 2)) := by
  rw [kantowskiSachs, (ksDiag A B hA hB).christoffel_diag_lower_eq hx (by decide),
      ksDiag_diag_2, ks_partialDeriv_diag_3]
  have hB0 : B (x 0) ≠ 0 := hx.2.1
  simp only [show ((0 : Fin 4) = 2) = False by decide, ↓reduceIte, zero_add]
  field_simp [hB0]

/-- Nonzero Christoffel symbol `Γ^3_{03} = B' / B`. -/
theorem ks_christoffel_3_0_3 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).christoffel 3 0 3 x = deriv B (x 0) / B (x 0) := by
  rw [kantowskiSachs, (ksDiag A B hA hB).christoffel_diag_second_eq hx (by decide),
      ksDiag_diag_3, ks_partialDeriv_diag_3]
  have hB0 : B (x 0) ≠ 0 := hx.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  simp only [↓reduceIte, show ((2 : Fin 4) = 0) = False by decide, add_zero]
  field_simp [hB0, hsin]

/-- Nonzero Christoffel symbol `Γ^3_{30} = B' / B`. -/
theorem ks_christoffel_3_3_0 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).christoffel 3 3 0 x = deriv B (x 0) / B (x 0) := by
  rw [(kantowskiSachs A B hA hB).christoffel_symm hx, ks_christoffel_3_0_3 hx]

/-- Nonzero Christoffel symbol `Γ^3_{23} = cos θ / sin θ`. -/
theorem ks_christoffel_3_2_3 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).christoffel 3 2 3 x = Real.cos (x 2) / Real.sin (x 2) := by
  rw [kantowskiSachs, (ksDiag A B hA hB).christoffel_diag_second_eq hx (by decide),
      ksDiag_diag_3, ks_partialDeriv_diag_3]
  have hB0 : B (x 0) ≠ 0 := hx.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  simp only [show ((0 : Fin 4) = 2) = False by decide, ↓reduceIte, zero_add]
  field_simp [hB0, hsin]

/-- Nonzero Christoffel symbol `Γ^3_{32} = cos θ / sin θ`. -/
theorem ks_christoffel_3_3_2 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).christoffel 3 3 2 x = Real.cos (x 2) / Real.sin (x 2) := by
  rw [(kantowskiSachs A B hA hB).christoffel_symm hx, ks_christoffel_3_2_3 hx]

/-- Predicate identifying the 12 index triples `(i, j, k)` where the Kantowski–Sachs Christoffel
symbol `Γ^i_{jk}` is generically nonzero. -/
def ksChristoffelSupport (i j k : Fin 4) : Prop :=
  (i = 0 ∧ ((j = 1 ∧ k = 1) ∨ (j = 2 ∧ k = 2) ∨ (j = 3 ∧ k = 3))) ∨
  (i = 1 ∧ ((j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0))) ∨
  (i = 2 ∧ ((j = 0 ∧ k = 2) ∨ (j = 2 ∧ k = 0) ∨ (j = 3 ∧ k = 3))) ∨
  (i = 3 ∧ ((j = 0 ∧ k = 3) ∨ (j = 3 ∧ k = 0) ∨ (j = 2 ∧ k = 3) ∨ (j = 3 ∧ k = 2)))

/-- All Kantowski–Sachs Christoffel symbols outside `ksChristoffelSupport` vanish on
`ksDomain A B`. -/
theorem ks_christoffel_eq_zero (hx : x ∈ ksDomain A B)
    {i j k : Fin 4} (h : ¬ksChristoffelSupport i j k) :
    (kantowskiSachs A B hA hB).christoffel i j k x = 0 := by
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik
      rw [kantowskiSachs, (ksDiag A B hA hB).christoffel_diag_eq hx i]
      fin_cases i <;> simp [ks_partialDeriv_diag_0, ks_partialDeriv_diag_1,
        ks_partialDeriv_diag_2, ks_partialDeriv_diag_3]
    · rw [kantowskiSachs, (ksDiag A B hA hB).christoffel_diag_first_eq hx hik]
      fin_cases i <;> fin_cases k <;>
        simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at h hik ⊢ <;>
        first
        | exact absurd trivial hik
        | (exfalso; simp [ksChristoffelSupport] at h; done)
        | simp [ks_partialDeriv_diag_0, ks_partialDeriv_diag_1,
            ks_partialDeriv_diag_2, ks_partialDeriv_diag_3]
  · by_cases hik : i = k
    · subst hik
      rw [kantowskiSachs, (ksDiag A B hA hB).christoffel_diag_second_eq hx hij]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at h hij ⊢ <;>
        first
        | exact absurd trivial hij
        | (exfalso; simp [ksChristoffelSupport] at h; done)
        | simp [ks_partialDeriv_diag_0, ks_partialDeriv_diag_1,
            ks_partialDeriv_diag_2, ks_partialDeriv_diag_3]
    · by_cases hjk : j = k
      · subst hjk
        rw [kantowskiSachs, (ksDiag A B hA hB).christoffel_diag_lower_eq hx hij]
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at h hij ⊢ <;>
          first
          | exact absurd trivial hij
          | (exfalso; simp [ksChristoffelSupport] at h; done)
          | simp [ks_partialDeriv_diag_0, ks_partialDeriv_diag_1,
              ks_partialDeriv_diag_2, ks_partialDeriv_diag_3]
      · exact (ksDiag A B hA hB).christoffel_diag_all_ne hx hij hik hjk

end ChristoffelSymbols

section RiemannTensor

variable {A B : ℝ → ℝ} {hA : ContDiff ℝ 2 A} {hB : ContDiff ℝ 2 B} {x : Fin 4 → ℝ}

private theorem ks_partialDeriv_christoffel_zero (hx : x ∈ ksDomain A B)
    (μ : Fin 4) {i j k : Fin 4} (h : ¬ksChristoffelSupport i j k) :
    partialDeriv μ ((kantowskiSachs A B hA hB).christoffel i j k) x = 0 := by
  rw [partialDeriv_congr_on μ (isOpen_ksDomain hA.continuous hB.continuous) hx
    (fun _ hy => ks_christoffel_eq_zero hy h)]
  exact partialDeriv_const μ 0 x

private theorem ks_riemann_pair (hx : x ∈ ksDomain A B)
    {i j : Fin 4} (hij : i ≠ j) :
    (kantowskiSachs A B hA hB).riemann i j i j x =
      partialDeriv i ((kantowskiSachs A B hA hB).christoffel i j j) x -
      partialDeriv j ((kantowskiSachs A B hA hB).christoffel i i j) x +
      (∑ lam : Fin 4,
        (kantowskiSachs A B hA hB).christoffel i i lam x *
          (kantowskiSachs A B hA hB).christoffel lam j j x) -
      ((kantowskiSachs A B hA hB).christoffel i i j x ^ 2 +
       (kantowskiSachs A B hA hB).christoffel i j j x *
         (kantowskiSachs A B hA hB).christoffel j i j x) :=
  (ksDiag A B hA hB).riemann_diag_pair hx hij

/-- Nonzero Riemann component `R^0_{101} = A A''`. -/
theorem ks_riemann_0_1_0_1 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).riemann 0 1 0 1 x = A (x 0) * deriv (deriv A) (x 0) := by
  have hA0 : A (x 0) ≠ 0 := hx.1
  rw [ks_riemann_pair hx (by decide), Fin.sum_univ_four]
  rw [partialDeriv_congr_on 0 (isOpen_ksDomain hA.continuous hB.continuous) hx
    (fun _ hy => ks_christoffel_0_1_1 hy),
      ks_partialDeriv_0_fn_mul_deriv hA x,
      ks_partialDeriv_christoffel_zero hx 1 (by simp [ksChristoffelSupport])]
  rw [ks_christoffel_eq_zero hx (i := 0) (j := 0) (k := 0) (by simp [ksChristoffelSupport]),
      ks_christoffel_eq_zero hx (i := 0) (j := 0) (k := 1) (by simp [ksChristoffelSupport]),
      ks_christoffel_eq_zero hx (i := 0) (j := 0) (k := 2) (by simp [ksChristoffelSupport]),
      ks_christoffel_eq_zero hx (i := 0) (j := 0) (k := 3) (by simp [ksChristoffelSupport]),
      ks_christoffel_0_1_1 hx, ks_christoffel_1_0_1 hx]
  field_simp [hA0]
  ring

/-- Nonzero Riemann component `R^0_{202} = B B''`. -/
theorem ks_riemann_0_2_0_2 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).riemann 0 2 0 2 x = B (x 0) * deriv (deriv B) (x 0) := by
  have hB0 : B (x 0) ≠ 0 := hx.2.1
  rw [ks_riemann_pair hx (by decide), Fin.sum_univ_four]
  rw [partialDeriv_congr_on 0 (isOpen_ksDomain hA.continuous hB.continuous) hx
    (fun _ hy => ks_christoffel_0_2_2 hy),
      ks_partialDeriv_0_fn_mul_deriv hB x,
      ks_partialDeriv_christoffel_zero hx 2 (by simp [ksChristoffelSupport])]
  rw [ks_christoffel_eq_zero hx (i := 0) (j := 0) (k := 0) (by simp [ksChristoffelSupport]),
      ks_christoffel_eq_zero hx (i := 0) (j := 0) (k := 1) (by simp [ksChristoffelSupport]),
      ks_christoffel_eq_zero hx (i := 0) (j := 0) (k := 2) (by simp [ksChristoffelSupport]),
      ks_christoffel_eq_zero hx (i := 0) (j := 0) (k := 3) (by simp [ksChristoffelSupport]),
      ks_christoffel_0_2_2 hx, ks_christoffel_2_0_2 hx]
  field_simp [hB0]
  ring

/-- Nonzero Riemann component `R^0_{303} = B B'' sin² θ`. -/
theorem ks_riemann_0_3_0_3 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).riemann 0 3 0 3 x =
      B (x 0) * deriv (deriv B) (x 0) * Real.sin (x 2) ^ 2 := by
  have hB0 : B (x 0) ≠ 0 := hx.2.1
  rw [ks_riemann_pair hx (by decide), Fin.sum_univ_four]
  have hd1 : partialDeriv 0 ((kantowskiSachs A B hA hB).christoffel 0 3 3) x =
      (deriv B (x 0) ^ 2 + B (x 0) * deriv (deriv B) (x 0)) * Real.sin (x 2) ^ 2 := by
    rw [partialDeriv_congr_on 0 (isOpen_ksDomain hA.continuous hB.continuous) hx
      (fun _ hy => ks_christoffel_0_3_3 hy)]
    rw [partialDeriv_mul 0 (ks_diffAt_fn_mul_deriv hB x) (ks_diffAt_sin_sq x),
        ks_partialDeriv_0_fn_mul_deriv hB x, ks_partialDeriv_sin_sq 0 x]
    simp only [show ((2 : Fin 4) = 0) = False by decide, ↓reduceIte]
    ring
  rw [hd1, ks_partialDeriv_christoffel_zero hx 3 (by simp [ksChristoffelSupport])]
  rw [ks_christoffel_eq_zero hx (i := 0) (j := 0) (k := 0) (by simp [ksChristoffelSupport]),
      ks_christoffel_eq_zero hx (i := 0) (j := 0) (k := 1) (by simp [ksChristoffelSupport]),
      ks_christoffel_eq_zero hx (i := 0) (j := 0) (k := 2) (by simp [ksChristoffelSupport]),
      ks_christoffel_eq_zero hx (i := 0) (j := 0) (k := 3) (by simp [ksChristoffelSupport]),
      ks_christoffel_0_3_3 hx, ks_christoffel_3_0_3 hx]
  field_simp [hB0]
  ring

/-- Nonzero Riemann component `R^1_{212} = A' B B' / A`. -/
theorem ks_riemann_1_2_1_2 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).riemann 1 2 1 2 x =
      deriv A (x 0) * B (x 0) * deriv B (x 0) / A (x 0) := by
  have hA0 : A (x 0) ≠ 0 := hx.1
  rw [ks_riemann_pair hx (by decide), Fin.sum_univ_four]
  rw [ks_partialDeriv_christoffel_zero hx 1 (by simp [ksChristoffelSupport]),
      ks_partialDeriv_christoffel_zero hx 2 (by simp [ksChristoffelSupport])]
  rw [ks_christoffel_1_1_0 hx, ks_christoffel_0_2_2 hx,
      ks_christoffel_eq_zero hx (i := 1) (j := 1) (k := 1) (by simp [ksChristoffelSupport]),
      ks_christoffel_eq_zero hx (i := 1) (j := 1) (k := 2) (by simp [ksChristoffelSupport]),
      ks_christoffel_eq_zero hx (i := 1) (j := 1) (k := 3) (by simp [ksChristoffelSupport]),
      ks_christoffel_eq_zero hx (i := 1) (j := 2) (k := 2) (by simp [ksChristoffelSupport])]
  field_simp [hA0]
  ring

/-- Nonzero Riemann component `R^1_{313} = A' B B' sin² θ / A`. -/
theorem ks_riemann_1_3_1_3 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).riemann 1 3 1 3 x =
      deriv A (x 0) * B (x 0) * deriv B (x 0) * Real.sin (x 2) ^ 2 / A (x 0) := by
  have hA0 : A (x 0) ≠ 0 := hx.1
  rw [ks_riemann_pair hx (by decide), Fin.sum_univ_four]
  rw [ks_partialDeriv_christoffel_zero hx 1 (by simp [ksChristoffelSupport]),
      ks_partialDeriv_christoffel_zero hx 3 (by simp [ksChristoffelSupport])]
  rw [ks_christoffel_1_1_0 hx, ks_christoffel_0_3_3 hx,
      ks_christoffel_eq_zero hx (i := 1) (j := 1) (k := 1) (by simp [ksChristoffelSupport]),
      ks_christoffel_eq_zero hx (i := 1) (j := 1) (k := 2) (by simp [ksChristoffelSupport]),
      ks_christoffel_eq_zero hx (i := 1) (j := 1) (k := 3) (by simp [ksChristoffelSupport]),
      ks_christoffel_eq_zero hx (i := 1) (j := 3) (k := 3) (by simp [ksChristoffelSupport])]
  field_simp [hA0]
  ring

/-- Nonzero Riemann component `R^2_{323} = (1 + B'²) sin² θ`. -/
theorem ks_riemann_2_3_2_3 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).riemann 2 3 2 3 x =
      (1 + deriv B (x 0) ^ 2) * Real.sin (x 2) ^ 2 := by
  have hB0 : B (x 0) ≠ 0 := hx.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  rw [ks_riemann_pair hx (by decide), Fin.sum_univ_four]
  have hd1 : partialDeriv 2 ((kantowskiSachs A B hA hB).christoffel 2 3 3) x =
      Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2 := by
    rw [partialDeriv_congr_on 2 (isOpen_ksDomain hA.continuous hB.continuous) hx
      (fun _ hy => ks_christoffel_2_3_3 hy)]
    have h : HasDerivAt (fun θ => -(Real.sin θ * Real.cos θ))
        (Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2) (x 2) := by
      convert ((Real.hasDerivAt_sin (x 2)).mul (Real.hasDerivAt_cos (x 2))).neg using 1
      ring
    rw [partialDeriv_comp_coord (φ := fun θ => -(Real.sin θ * Real.cos θ)) 2 2 h.differentiableAt,
        h.deriv]
    simp
  rw [hd1, ks_partialDeriv_christoffel_zero hx 3 (by simp [ksChristoffelSupport])]
  rw [ks_christoffel_2_2_0 hx, ks_christoffel_0_3_3 hx,
      ks_christoffel_eq_zero hx (i := 2) (j := 2) (k := 1) (by simp [ksChristoffelSupport]),
      ks_christoffel_eq_zero hx (i := 2) (j := 2) (k := 2) (by simp [ksChristoffelSupport]),
      ks_christoffel_eq_zero hx (i := 2) (j := 2) (k := 3) (by simp [ksChristoffelSupport]),
      ks_christoffel_2_3_3 hx, ks_christoffel_3_2_3 hx]
  field_simp [hB0, hsin]
  ring

private theorem ks_riemann_swap_first (hx : x ∈ ksDomain A B) (α σ μ ν : Fin 4) :
    (kantowskiSachs A B hA hB).riemann σ α μ ν x =
      -((ksDiag A B hA hB).diag α x * ((ksDiag A B hA hB).diag σ x)⁻¹) *
        (kantowskiSachs A B hA hB).riemann α σ μ ν x :=
  (ksDiag A B hA hB).riemann_diag_swap_first hx (ks_isSmooth hA hB) α σ μ ν

private theorem ks_riemann_swap_pair (hx : x ∈ ksDomain A B) (i j : Fin 4) :
    (kantowskiSachs A B hA hB).riemann j i j i x =
      (ksDiag A B hA hB).diag i x * ((ksDiag A B hA hB).diag j x)⁻¹ *
        (kantowskiSachs A B hA hB).riemann i j i j x := by
  rw [(kantowskiSachs A B hA hB).riemann_antisymm_last j i j i x,
      ks_riemann_swap_first hx i j i j]
  ring

/-- Nonzero Riemann component `R^1_{010} = -A'' / A`. -/
theorem ks_riemann_1_0_1_0 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).riemann 1 0 1 0 x = -deriv (deriv A) (x 0) / A (x 0) := by
  rw [ks_riemann_swap_pair hx 0 1, ks_riemann_0_1_0_1 hx]
  simp only [ksDiag_diag_0, ksDiag_diag_1]
  have hA0 : A (x 0) ≠ 0 := hx.1
  field_simp [hA0]

/-- Nonzero Riemann component `R^2_{020} = -B'' / B`. -/
theorem ks_riemann_2_0_2_0 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).riemann 2 0 2 0 x = -deriv (deriv B) (x 0) / B (x 0) := by
  rw [ks_riemann_swap_pair hx 0 2, ks_riemann_0_2_0_2 hx]
  simp only [ksDiag_diag_0, ksDiag_diag_2]
  have hB0 : B (x 0) ≠ 0 := hx.2.1
  field_simp [hB0]

/-- Nonzero Riemann component `R^3_{030} = -B'' / B`. -/
theorem ks_riemann_3_0_3_0 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).riemann 3 0 3 0 x = -deriv (deriv B) (x 0) / B (x 0) := by
  rw [ks_riemann_swap_pair hx 0 3, ks_riemann_0_3_0_3 hx]
  simp only [ksDiag_diag_0, ksDiag_diag_3]
  have hB0 : B (x 0) ≠ 0 := hx.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  field_simp [hB0, hsin]

/-- Nonzero Riemann component `R^2_{121} = A A' B' / B`. -/
theorem ks_riemann_2_1_2_1 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).riemann 2 1 2 1 x =
      A (x 0) * deriv A (x 0) * deriv B (x 0) / B (x 0) := by
  rw [ks_riemann_swap_pair hx 1 2, ks_riemann_1_2_1_2 hx]
  simp only [ksDiag_diag_1, ksDiag_diag_2]
  have hA0 : A (x 0) ≠ 0 := hx.1
  have hB0 : B (x 0) ≠ 0 := hx.2.1
  field_simp [hA0, hB0]

/-- Nonzero Riemann component `R^3_{131} = A A' B' / B`. -/
theorem ks_riemann_3_1_3_1 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).riemann 3 1 3 1 x =
      A (x 0) * deriv A (x 0) * deriv B (x 0) / B (x 0) := by
  rw [ks_riemann_swap_pair hx 1 3, ks_riemann_1_3_1_3 hx]
  simp only [ksDiag_diag_1, ksDiag_diag_3]
  have hA0 : A (x 0) ≠ 0 := hx.1
  have hB0 : B (x 0) ≠ 0 := hx.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  field_simp [hA0, hB0, hsin]

/-- Nonzero Riemann component `R^3_{232} = 1 + B'²`. -/
theorem ks_riemann_3_2_3_2 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).riemann 3 2 3 2 x = 1 + deriv B (x 0) ^ 2 := by
  rw [ks_riemann_swap_pair hx 2 3, ks_riemann_2_3_2_3 hx]
  simp only [ksDiag_diag_2, ksDiag_diag_3]
  have hB0 : B (x 0) ≠ 0 := hx.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  field_simp [hB0, hsin]

private theorem ks_riemann_triple_zero (hx : x ∈ ksDomain A B)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (kantowskiSachs A B hA hB).riemann i j i k x = 0 := by
  unfold MetricField.riemann
  have h1 : partialDeriv i ((kantowskiSachs A B hA hB).christoffel i k j) x = 0 := by
    have hall : ∀ y ∈ ksDomain A B, (kantowskiSachs A B hA hB).christoffel i k j y = 0 :=
      fun _ hy => (ksDiag A B hA hB).christoffel_diag_all_ne hy hik hij hjk.symm
    rw [partialDeriv_congr_on i (isOpen_ksDomain hA.continuous hB.continuous) hx hall]
    exact partialDeriv_const i 0 x
  have h2 : partialDeriv k ((kantowskiSachs A B hA hB).christoffel i i j) x = 0 := by
    have hdiff_A'A : DifferentiableAt ℝ (fun t => deriv A t / A t) (x 0) :=
      (ks_diff_deriv_fn hA (x 0)).div (ks_diff_fn hA (x 0)) hx.1
    have hdiff_B'B : DifferentiableAt ℝ (fun t => deriv B t / B t) (x 0) :=
      (ks_diff_deriv_fn hB (x 0)).div (ks_diff_fn hB (x 0)) hx.2.1
    have hdiff_cot : DifferentiableAt ℝ (fun θ => Real.cos θ / Real.sin θ) (x 2) :=
      Real.differentiableAt_cos.div Real.differentiableAt_sin hx.2.2
    by_cases hsup : ksChristoffelSupport i i j
    · rcases hsup with ⟨rfl, ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩⟩ |
        ⟨rfl, ⟨h1, _⟩ | ⟨_, rfl⟩⟩ |
        ⟨rfl, ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h3, _⟩⟩ |
        ⟨rfl, ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h3, _⟩ | ⟨_, rfl⟩⟩
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)
      · exact absurd h3 (by decide)
      · exact absurd h1 (by decide)
      · rw [partialDeriv_congr_on k (isOpen_ksDomain hA.continuous hB.continuous) hx
          (fun _ hy => ks_christoffel_1_1_0 hy),
          partialDeriv_comp_coord (φ := fun t => deriv A t / A t) k 0 hdiff_A'A]
        simp [hjk]
      · exact absurd h1 (by decide)
      · rw [partialDeriv_congr_on k (isOpen_ksDomain hA.continuous hB.continuous) hx
          (fun _ hy => ks_christoffel_2_2_0 hy),
          partialDeriv_comp_coord (φ := fun t => deriv B t / B t) k 0 hdiff_B'B]
        simp [hjk]
      · exact absurd h3 (by decide)
      · exact absurd h1 (by decide)
      · rw [partialDeriv_congr_on k (isOpen_ksDomain hA.continuous hB.continuous) hx
          (fun _ hy => ks_christoffel_3_3_0 hy),
          partialDeriv_comp_coord (φ := fun t => deriv B t / B t) k 0 hdiff_B'B]
        simp [hjk]
      · exact absurd h3 (by decide)
      · rw [partialDeriv_congr_on k (isOpen_ksDomain hA.continuous hB.continuous) hx
          (fun _ hy => ks_christoffel_3_3_2 hy),
          partialDeriv_comp_coord (φ := fun θ => Real.cos θ / Real.sin θ) k 2 hdiff_cot]
        simp [hjk]
    · exact ks_partialDeriv_christoffel_zero hx k hsup
  have hsum :
      ∑ lam : Fin 4,
        (kantowskiSachs A B hA hB).christoffel i i lam x *
          (kantowskiSachs A B hA hB).christoffel lam k j x -
      ∑ lam : Fin 4,
        (kantowskiSachs A B hA hB).christoffel i k lam x *
          (kantowskiSachs A B hA hB).christoffel lam i j x = 0 := by
    have hkill1 : ∀ lam : Fin 4,
        (kantowskiSachs A B hA hB).christoffel i i lam x *
          (kantowskiSachs A B hA hB).christoffel lam k j x =
          if lam = j then
            (kantowskiSachs A B hA hB).christoffel i i j x *
              (kantowskiSachs A B hA hB).christoffel j k j x
          else if lam = k then
            (kantowskiSachs A B hA hB).christoffel i i k x *
              (kantowskiSachs A B hA hB).christoffel k k j x
          else 0 := by
      intro lam
      split_ifs with hlj hlk
      · rw [hlj]
      · rw [hlk]
      · have h0 : (kantowskiSachs A B hA hB).christoffel lam k j x = 0 :=
          (ksDiag A B hA hB).christoffel_diag_all_ne hx hlk hlj hjk.symm
        rw [h0, mul_zero]
    have hkill2 : ∀ lam : Fin 4,
        (kantowskiSachs A B hA hB).christoffel i k lam x *
          (kantowskiSachs A B hA hB).christoffel lam i j x =
          if lam = i then
            (kantowskiSachs A B hA hB).christoffel i k i x *
              (kantowskiSachs A B hA hB).christoffel i i j x
          else 0 := by
      intro lam
      split_ifs with hli
      · rw [hli]
      · by_cases hlk : lam = k
        · rw [hlk]
          have h0 : (kantowskiSachs A B hA hB).christoffel k i j x = 0 :=
            (ksDiag A B hA hB).christoffel_diag_all_ne hx hik.symm hjk.symm hij
          rw [h0, mul_zero]
        · have h0 : (kantowskiSachs A B hA hB).christoffel i k lam x = 0 :=
            (ksDiag A B hA hB).christoffel_diag_all_ne hx hik (Ne.symm hli) (Ne.symm hlk)
          rw [h0, zero_mul]
    rw [Finset.sum_congr rfl (fun lam _ => hkill1 lam),
        Finset.sum_congr rfl (fun lam _ => hkill2 lam)]
    have hsum1 :
        ∑ lam : Fin 4,
          (if lam = j then
            (kantowskiSachs A B hA hB).christoffel i i j x *
              (kantowskiSachs A B hA hB).christoffel j k j x
           else if lam = k then
            (kantowskiSachs A B hA hB).christoffel i i k x *
              (kantowskiSachs A B hA hB).christoffel k k j x
           else 0) =
        (kantowskiSachs A B hA hB).christoffel i i j x *
          (kantowskiSachs A B hA hB).christoffel j k j x +
        (kantowskiSachs A B hA hB).christoffel i i k x *
          (kantowskiSachs A B hA hB).christoffel k k j x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      have hk_mem : k ∈ (Finset.univ : Finset (Fin 4)).erase j :=
        Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
      rw [← Finset.add_sum_erase _ _ hk_mem]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hjk.symm),
          ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      have hrest : ∑ lam ∈ ((Finset.univ : Finset (Fin 4)).erase j).erase k,
          (if lam = j then
            (kantowskiSachs A B hA hB).christoffel i i j x *
              (kantowskiSachs A B hA hB).christoffel j k j x
           else if lam = k then
            (kantowskiSachs A B hA hB).christoffel i i k x *
              (kantowskiSachs A B hA hB).christoffel k k j x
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
            (kantowskiSachs A B hA hB).christoffel i k i x *
              (kantowskiSachs A B hA hB).christoffel i i j x
           else 0) =
        (kantowskiSachs A B hA hB).christoffel i k i x *
          (kantowskiSachs A B hA hB).christoffel i i j x := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum1, hsum2, (kantowskiSachs A B hA hB).christoffel_symm hx i k i,
        (kantowskiSachs A B hA hB).christoffel_symm hx j k j]
    clear h1 h2 hkill1 hkill2 hsum1 hsum2
    have h0_zero : ∀ b : Fin 4, (kantowskiSachs A B hA hB).christoffel 0 0 b x = 0 := by
      intro b
      refine ks_christoffel_eq_zero hx ?_
      fin_cases b <;> simp [ksChristoffelSupport]
    have h1_zero : ∀ b : Fin 4, b ≠ 0 → (kantowskiSachs A B hA hB).christoffel 1 1 b x = 0 := by
      intro b hb
      refine ks_christoffel_eq_zero hx ?_
      fin_cases b
      · exact absurd rfl hb
      · simp [ksChristoffelSupport]
      · simp [ksChristoffelSupport]
      · simp [ksChristoffelSupport]
    have h2_zero : ∀ b : Fin 4, b ≠ 0 → (kantowskiSachs A B hA hB).christoffel 2 2 b x = 0 := by
      intro b hb
      refine ks_christoffel_eq_zero hx ?_
      fin_cases b
      · exact absurd rfl hb
      · simp [ksChristoffelSupport]
      · simp [ksChristoffelSupport]
      · simp [ksChristoffelSupport]
    have h3_zero : (kantowskiSachs A B hA hB).christoffel 3 3 1 x = 0 :=
      ks_christoffel_eq_zero hx (by simp [ksChristoffelSupport])
    match i with
    | 0 => rw [h0_zero j, h0_zero k]; ring
    | 1 =>
      by_cases hj0 : j = 0
      · subst hj0; rw [h1_zero k hjk.symm, h0_zero k]; ring
      · by_cases hk0 : k = 0
        · subst hk0; rw [h1_zero j hj0, h0_zero j]; ring
        · rw [h1_zero j hj0, h1_zero k hk0]; ring
    | 2 =>
      by_cases hj0 : j = 0
      · subst hj0; rw [h2_zero k hjk.symm, h0_zero k]; ring
      · by_cases hk0 : k = 0
        · subst hk0; rw [h2_zero j hj0, h0_zero j]; ring
        · rw [h2_zero j hj0, h2_zero k hk0]; ring
    | 3 =>
      match j with
      | 0 =>
        match k with
        | 0 => exact absurd rfl hjk
        | 1 => rw [h3_zero, h0_zero 1]; ring
        | 2 =>
          rw [ks_christoffel_3_3_0 hx, ks_christoffel_3_3_2 hx,
              ks_christoffel_2_2_0 hx, h0_zero 2]
          ring
        | 3 => exact absurd rfl hik
      | 1 =>
        match k with
        | 0 => rw [h3_zero, h0_zero 1]; ring
        | 1 => exact absurd rfl hjk
        | 2 => rw [h3_zero, h2_zero 1 (by decide)]; ring
        | 3 => exact absurd rfl hik
      | 2 =>
        match k with
        | 0 =>
          rw [ks_christoffel_3_3_0 hx, ks_christoffel_3_3_2 hx,
              ks_christoffel_2_2_0 hx, h0_zero 2]
          ring
        | 1 => rw [h3_zero, h2_zero 1 (by decide)]; ring
        | 2 => exact absurd rfl hjk
        | 3 => exact absurd rfl hik
      | 3 => exact absurd rfl hij
  rw [h1, h2]
  linarith

/-- Every Riemann tensor component `R^ρ_{σμν}` vanishes on `ksDomain A B` unless
`ρ ≠ σ` and `{ρ, σ} = {μ, ν}` (i.e. `(ρ = μ ∧ σ = ν) ∨ (ρ = ν ∧ σ = μ)`). -/
theorem ks_riemann_eq_zero (hx : x ∈ ksDomain A B)
    {ρ σ μ ν : Fin 4}
    (h : ρ = σ ∨ μ = ν ∨ (¬(ρ = μ ∧ σ = ν) ∧ ¬(ρ = ν ∧ σ = μ))) :
    (kantowskiSachs A B hA hB).riemann ρ σ μ ν x = 0 := by
  rcases h with rfl | rfl | ⟨h1, h2⟩
  · exact (ksDiag A B hA hB).riemann_diag_first_eq_zero hx (ks_isSmooth hA hB) ρ μ ν
  · exact (ksDiag A B hA hB).riemann_diag_self_zero ρ σ μ x
  · by_cases hρσ : ρ = σ
    · subst hρσ
      exact (ksDiag A B hA hB).riemann_diag_first_eq_zero hx (ks_isSmooth hA hB) ρ μ ν
    · by_cases hμν : μ = ν
      · subst hμν
        exact (ksDiag A B hA hB).riemann_diag_self_zero ρ σ μ x
      · by_cases hρμ : ρ = μ
        · subst hρμ
          have hσν : σ ≠ ν := fun h' => h1 ⟨rfl, h'⟩
          exact ks_riemann_triple_zero hx hρσ hμν hσν
        · by_cases hρν : ρ = ν
          · subst hρν
            have hσμ : σ ≠ μ := fun h' => h2 ⟨rfl, h'⟩
            rw [(kantowskiSachs A B hA hB).riemann_antisymm_last ρ σ μ ρ x,
                ks_riemann_triple_zero hx hρσ (Ne.symm hμν) hσμ, neg_zero]
          · by_cases hσμ : σ = μ
            · subst hσμ
              rw [ks_riemann_swap_first hx σ ρ σ ν,
                  ks_riemann_triple_zero hx (Ne.symm hρσ) hμν hρν, mul_zero]
            · by_cases hσν : σ = ν
              · subst hσν
                rw [(kantowskiSachs A B hA hB).riemann_antisymm_last ρ σ μ σ x,
                    ks_riemann_swap_first hx σ ρ σ μ,
                    ks_riemann_triple_zero hx (Ne.symm hρσ) (Ne.symm hμν) hρμ,
                    mul_zero, neg_zero]
              · exact (ksDiag A B hA hB).riemann_diag_all_ne hx hρσ hρμ hρν hσμ hσν hμν

end RiemannTensor

section RicciScalarEinstein

variable {A B : ℝ → ℝ} {hA : ContDiff ℝ 2 A} {hB : ContDiff ℝ 2 B} {x : Fin 4 → ℝ}

/-- Time-time component of the Kantowski–Sachs Ricci tensor:
`R_{00} = -A'' / A - 2 B'' / B`. -/
theorem ks_ricci_0_0 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).ricci 0 0 x =
      -deriv (deriv A) (x 0) / A (x 0) - 2 * deriv (deriv B) (x 0) / B (x 0) := by
  have h00 : (kantowskiSachs A B hA hB).riemann 0 0 0 0 x = 0 :=
    (ksDiag A B hA hB).riemann_diag_self_zero 0 0 0 x
  change ∑ ρ : Fin 4, (kantowskiSachs A B hA hB).riemann ρ 0 ρ 0 x = _
  rw [Fin.sum_univ_four, h00,
      ks_riemann_1_0_1_0 hx, ks_riemann_2_0_2_0 hx, ks_riemann_3_0_3_0 hx]
  ring

/-- Radial component of the Kantowski–Sachs Ricci tensor:
`R_{11} = A A'' + 2 A A' B' / B`. -/
theorem ks_ricci_1_1 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).ricci 1 1 x =
      A (x 0) * deriv (deriv A) (x 0) +
        2 * A (x 0) * deriv A (x 0) * deriv B (x 0) / B (x 0) := by
  have h11 : (kantowskiSachs A B hA hB).riemann 1 1 1 1 x = 0 :=
    (ksDiag A B hA hB).riemann_diag_self_zero 1 1 1 x
  change ∑ ρ : Fin 4, (kantowskiSachs A B hA hB).riemann ρ 1 ρ 1 x = _
  rw [Fin.sum_univ_four, ks_riemann_0_1_0_1 hx, h11,
      ks_riemann_2_1_2_1 hx, ks_riemann_3_1_3_1 hx]
  ring

/-- Polar component of the Kantowski–Sachs Ricci tensor:
`R_{22} = B B'' + A' B B' / A + 1 + B'²`. -/
theorem ks_ricci_2_2 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).ricci 2 2 x =
      B (x 0) * deriv (deriv B) (x 0) +
        deriv A (x 0) * B (x 0) * deriv B (x 0) / A (x 0) +
        1 + deriv B (x 0) ^ 2 := by
  have h22 : (kantowskiSachs A B hA hB).riemann 2 2 2 2 x = 0 :=
    (ksDiag A B hA hB).riemann_diag_self_zero 2 2 2 x
  change ∑ ρ : Fin 4, (kantowskiSachs A B hA hB).riemann ρ 2 ρ 2 x = _
  rw [Fin.sum_univ_four, ks_riemann_0_2_0_2 hx, ks_riemann_1_2_1_2 hx,
      h22, ks_riemann_3_2_3_2 hx]
  ring

/-- Azimuthal component of the Kantowski–Sachs Ricci tensor:
`R_{33} = (B B'' + A' B B' / A + 1 + B'²) sin² θ`. -/
theorem ks_ricci_3_3 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).ricci 3 3 x =
      (B (x 0) * deriv (deriv B) (x 0) +
        deriv A (x 0) * B (x 0) * deriv B (x 0) / A (x 0) +
        1 + deriv B (x 0) ^ 2) * Real.sin (x 2) ^ 2 := by
  have h33 : (kantowskiSachs A B hA hB).riemann 3 3 3 3 x = 0 :=
    (ksDiag A B hA hB).riemann_diag_self_zero 3 3 3 x
  change ∑ ρ : Fin 4, (kantowskiSachs A B hA hB).riemann ρ 3 ρ 3 x = _
  rw [Fin.sum_univ_four, ks_riemann_0_3_0_3 hx, ks_riemann_1_3_1_3 hx,
      ks_riemann_2_3_2_3 hx, h33]
  ring

/-- Off-diagonal components of the Kantowski–Sachs Ricci tensor vanish:
`R_{μν} = 0` for `μ ≠ ν`. -/
theorem ks_ricci_offDiag (hx : x ∈ ksDomain A B) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (kantowskiSachs A B hA hB).ricci μ ν x = 0 := by
  change ∑ ρ : Fin 4, (kantowskiSachs A B hA hB).riemann ρ μ ρ ν x = 0
  refine Finset.sum_eq_zero fun ρ _ => ?_
  refine ks_riemann_eq_zero hx (Or.inr (Or.inr ⟨?_, ?_⟩))
  · intro h; exact hμν h.2
  · intro h; exact hμν (h.2.trans h.1)

/-- The Ricci scalar curvature of Kantowski–Sachs spacetime:
`R = 2 A'' / A + 4 B'' / B + 4 A' B' / (A B) + 2 (1 + B'²) / B²`. -/
theorem ks_scalarCurvature (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).scalarCurvature x =
      2 * deriv (deriv A) (x 0) / A (x 0) +
      4 * deriv (deriv B) (x 0) / B (x 0) +
      4 * deriv A (x 0) * deriv B (x 0) / (A (x 0) * B (x 0)) +
      2 * (1 + deriv B (x 0) ^ 2) / B (x 0) ^ 2 := by
  have hA0 : A (x 0) ≠ 0 := hx.1
  have hB0 : B (x 0) ≠ 0 := hx.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  have h := (ksDiag A B hA hB).scalarCurvature_diag hx
  change (kantowskiSachs A B hA hB).scalarCurvature x =
    ∑ i : Fin 4, ((ksDiag A B hA hB).diag i x)⁻¹ * (kantowskiSachs A B hA hB).ricci i i x at h
  rw [h, Fin.sum_univ_four, ks_ricci_0_0 hx, ks_ricci_1_1 hx, ks_ricci_2_2 hx, ks_ricci_3_3 hx]
  simp only [ksDiag_diag_0, ksDiag_diag_1, ksDiag_diag_2, ksDiag_diag_3]
  field_simp [hA0, hB0, hsin]
  ring

/-- Time-time component of the Kantowski–Sachs Einstein tensor:
`G_{00} = 2 A' B' / (A B) + (1 + B'²) / B²`. -/
theorem ks_einstein_0_0 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).einstein 0 0 x =
      2 * deriv A (x 0) * deriv B (x 0) / (A (x 0) * B (x 0)) +
      (1 + deriv B (x 0) ^ 2) / B (x 0) ^ 2 := by
  have hA0 : A (x 0) ≠ 0 := hx.1
  have hB0 : B (x 0) ≠ 0 := hx.2.1
  rw [kantowskiSachs, DiagonalMetric.einstein_diag_self, ← kantowskiSachs,
      ks_ricci_0_0 hx, ks_scalarCurvature hx, ksDiag_diag_0]
  field_simp [hA0, hB0]
  ring

/-- Radial component of the Kantowski–Sachs Einstein tensor:
`G_{11} = -A² (2 B'' / B + (1 + B'²) / B²)`. -/
theorem ks_einstein_1_1 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).einstein 1 1 x =
      -A (x 0) ^ 2 *
        (2 * deriv (deriv B) (x 0) / B (x 0) + (1 + deriv B (x 0) ^ 2) / B (x 0) ^ 2) := by
  have hA0 : A (x 0) ≠ 0 := hx.1
  have hB0 : B (x 0) ≠ 0 := hx.2.1
  rw [kantowskiSachs, DiagonalMetric.einstein_diag_self, ← kantowskiSachs,
      ks_ricci_1_1 hx, ks_scalarCurvature hx, ksDiag_diag_1]
  field_simp [hA0, hB0]
  ring

/-- Polar component of the Kantowski–Sachs Einstein tensor:
`G_{22} = -B² (A'' / A + B'' / B + A' B' / (A B))`. -/
theorem ks_einstein_2_2 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).einstein 2 2 x =
      -B (x 0) ^ 2 *
        (deriv (deriv A) (x 0) / A (x 0) + deriv (deriv B) (x 0) / B (x 0) +
          deriv A (x 0) * deriv B (x 0) / (A (x 0) * B (x 0))) := by
  have hA0 : A (x 0) ≠ 0 := hx.1
  have hB0 : B (x 0) ≠ 0 := hx.2.1
  rw [kantowskiSachs, DiagonalMetric.einstein_diag_self, ← kantowskiSachs,
      ks_ricci_2_2 hx, ks_scalarCurvature hx, ksDiag_diag_2]
  field_simp [hA0, hB0]
  ring

/-- Azimuthal component of the Kantowski–Sachs Einstein tensor:
`G_{33} = -B² (A'' / A + B'' / B + A' B' / (A B)) sin² θ`. -/
theorem ks_einstein_3_3 (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).einstein 3 3 x =
      -B (x 0) ^ 2 *
        (deriv (deriv A) (x 0) / A (x 0) + deriv (deriv B) (x 0) / B (x 0) +
          deriv A (x 0) * deriv B (x 0) / (A (x 0) * B (x 0))) *
        Real.sin (x 2) ^ 2 := by
  have hA0 : A (x 0) ≠ 0 := hx.1
  have hB0 : B (x 0) ≠ 0 := hx.2.1
  rw [kantowskiSachs, DiagonalMetric.einstein_diag_self, ← kantowskiSachs,
      ks_ricci_3_3 hx, ks_scalarCurvature hx, ksDiag_diag_3]
  field_simp [hA0, hB0]
  ring

/-- Off-diagonal components of the Kantowski–Sachs Einstein tensor vanish:
`G_{μν} = 0` for `μ ≠ ν`. -/
theorem ks_einstein_offDiag (hx : x ∈ ksDomain A B) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (kantowskiSachs A B hA hB).einstein μ ν x = 0 := by
  rw [kantowskiSachs, DiagonalMetric.einstein_diag_offDiag _ hμν, ← kantowskiSachs,
      ks_ricci_offDiag hx hμν]

end RicciScalarEinstein

section Kretschmann

variable {A B : ℝ → ℝ} {hA : ContDiff ℝ 2 A} {hB : ContDiff ℝ 2 B} {x : Fin 4 → ℝ}

private theorem ks_kretschmann_inner_sum (hx : x ∈ ksDomain A B) (ρ σ : Fin 4) :
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      (ksDiag A B hA hB).diag ρ x * ((ksDiag A B hA hB).diag σ x)⁻¹ *
        ((ksDiag A B hA hB).diag μ x)⁻¹ * ((ksDiag A B hA hB).diag ν x)⁻¹ *
        (kantowskiSachs A B hA hB).riemann ρ σ μ ν x ^ 2 =
      if ρ = σ then 0
      else 2 * ((ksDiag A B hA hB).diag σ x)⁻¹ ^ 2 *
        (kantowskiSachs A B hA hB).riemann ρ σ ρ σ x ^ 2 := by
  by_cases hρσ : ρ = σ
  · subst hρσ
    simp only [↓reduceIte]
    refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
    have h0 : (kantowskiSachs A B hA hB).riemann ρ ρ μ ν x = 0 :=
      (ksDiag A B hA hB).riemann_diag_first_eq_zero hx (ks_isSmooth hA hB) ρ μ ν
    rw [h0]
    ring
  · simp only [hρσ, ↓reduceIte]
    have hρ_ne : (ksDiag A B hA hB).diag ρ x ≠ 0 :=
      (ksDiag A B hA hB).diag_ne_zero x hx ρ
    have hterm : ∀ μ ν : Fin 4,
        (ksDiag A B hA hB).diag ρ x * ((ksDiag A B hA hB).diag σ x)⁻¹ *
          ((ksDiag A B hA hB).diag μ x)⁻¹ * ((ksDiag A B hA hB).diag ν x)⁻¹ *
          (kantowskiSachs A B hA hB).riemann ρ σ μ ν x ^ 2 =
        if (μ = ρ ∧ ν = σ) ∨ (μ = σ ∧ ν = ρ) then
          ((ksDiag A B hA hB).diag σ x)⁻¹ ^ 2 * (kantowskiSachs A B hA hB).riemann ρ σ ρ σ x ^ 2
        else 0 := by
      intro μ ν
      split_ifs with h
      · rcases h with ⟨hμ, hν⟩ | ⟨hμ, hν⟩
        · rw [hμ, hν]
          have hcancel : (ksDiag A B hA hB).diag ρ x * ((ksDiag A B hA hB).diag ρ x)⁻¹ = 1 :=
            mul_inv_cancel₀ hρ_ne
          calc
            (ksDiag A B hA hB).diag ρ x * ((ksDiag A B hA hB).diag σ x)⁻¹ *
                ((ksDiag A B hA hB).diag ρ x)⁻¹ * ((ksDiag A B hA hB).diag σ x)⁻¹ *
                (kantowskiSachs A B hA hB).riemann ρ σ ρ σ x ^ 2
              = ((ksDiag A B hA hB).diag ρ x * ((ksDiag A B hA hB).diag ρ x)⁻¹) *
                  (((ksDiag A B hA hB).diag σ x)⁻¹ ^ 2 *
                    (kantowskiSachs A B hA hB).riemann ρ σ ρ σ x ^ 2) := by ring
            _ = ((ksDiag A B hA hB).diag σ x)⁻¹ ^ 2 *
                  (kantowskiSachs A B hA hB).riemann ρ σ ρ σ x ^ 2 := by rw [hcancel, one_mul]
        · rw [hμ, hν, (kantowskiSachs A B hA hB).riemann_antisymm_last ρ σ σ ρ x, neg_sq]
          have hcancel : (ksDiag A B hA hB).diag ρ x * ((ksDiag A B hA hB).diag ρ x)⁻¹ = 1 :=
            mul_inv_cancel₀ hρ_ne
          calc
            (ksDiag A B hA hB).diag ρ x * ((ksDiag A B hA hB).diag σ x)⁻¹ *
                ((ksDiag A B hA hB).diag σ x)⁻¹ * ((ksDiag A B hA hB).diag ρ x)⁻¹ *
                (kantowskiSachs A B hA hB).riemann ρ σ ρ σ x ^ 2
              = ((ksDiag A B hA hB).diag ρ x * ((ksDiag A B hA hB).diag ρ x)⁻¹) *
                  (((ksDiag A B hA hB).diag σ x)⁻¹ ^ 2 *
                    (kantowskiSachs A B hA hB).riemann ρ σ ρ σ x ^ 2) := by ring
            _ = ((ksDiag A B hA hB).diag σ x)⁻¹ ^ 2 *
                  (kantowskiSachs A B hA hB).riemann ρ σ ρ σ x ^ 2 := by rw [hcancel, one_mul]
      · push Not at h
        have hzero : (kantowskiSachs A B hA hB).riemann ρ σ μ ν x = 0 := by
          refine ks_riemann_eq_zero hx (Or.inr (Or.inr ⟨?_, ?_⟩))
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
            ((ksDiag A B hA hB).diag σ x)⁻¹ ^ 2 * (kantowskiSachs A B hA hB).riemann ρ σ ρ σ x ^ 2
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun μ hμ => Finset.sum_eq_zero fun ν _ => ?_
      have hμσ : μ ≠ σ := (Finset.mem_erase.mp hμ).1
      have hμρ : μ ≠ ρ := (Finset.mem_erase.mp (Finset.mem_erase.mp hμ).2).1
      simp [hμρ, hμσ]
    have hρ_sum : ∑ ν : Fin 4,
        (if (ρ = ρ ∧ ν = σ) ∨ (ρ = σ ∧ ν = ρ) then
          ((ksDiag A B hA hB).diag σ x)⁻¹ ^ 2 * (kantowskiSachs A B hA hB).riemann ρ σ ρ σ x ^ 2
        else 0) =
        ((ksDiag A B hA hB).diag σ x)⁻¹ ^ 2 * (kantowskiSachs A B hA hB).riemann ρ σ ρ σ x ^ 2 := by
      simp [hρσ]
    have hσ_sum : ∑ ν : Fin 4,
        (if (σ = ρ ∧ ν = σ) ∨ (σ = σ ∧ ν = ρ) then
          ((ksDiag A B hA hB).diag σ x)⁻¹ ^ 2 * (kantowskiSachs A B hA hB).riemann ρ σ ρ σ x ^ 2
        else 0) =
        ((ksDiag A B hA hB).diag σ x)⁻¹ ^ 2 * (kantowskiSachs A B hA hB).riemann ρ σ ρ σ x ^ 2 := by
      simp [Ne.symm hρσ]
    rw [hrest, hρ_sum, hσ_sum]
    ring

/-- The Kretschmann scalar curvature invariant of the 4D Kantowski–Sachs spacetime:
`K = 4 ((A'' / A)² + 2 (B'' / B)² + 2 (A' B' / (A B))² + ((1 + B'²) / B²)²)`. -/
theorem ks_kretschmann (hx : x ∈ ksDomain A B) :
    (kantowskiSachs A B hA hB).kretschmann x =
      4 * ((deriv (deriv A) (x 0) / A (x 0)) ^ 2 +
           2 * (deriv (deriv B) (x 0) / B (x 0)) ^ 2 +
           2 * (deriv A (x 0) * deriv B (x 0) / (A (x 0) * B (x 0))) ^ 2 +
           ((1 + deriv B (x 0) ^ 2) / B (x 0) ^ 2) ^ 2) := by
  have hk := (ksDiag A B hA hB).kretschmann_diag hx
  change (kantowskiSachs A B hA hB).kretschmann x =
    ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      (ksDiag A B hA hB).diag ρ x * ((ksDiag A B hA hB).diag σ x)⁻¹ *
        ((ksDiag A B hA hB).diag μ x)⁻¹ * ((ksDiag A B hA hB).diag ν x)⁻¹ *
        (kantowskiSachs A B hA hB).riemann ρ σ μ ν x ^ 2 at hk
  rw [hk]
  simp_rw [ks_kretschmann_inner_sum hx]
  simp only [Fin.sum_univ_four]
  simp only [↓reduceIte, show ((0 : Fin 4) = 1) = False by decide,
    show ((0 : Fin 4) = 2) = False by decide, show ((0 : Fin 4) = 3) = False by decide,
    show ((1 : Fin 4) = 0) = False by decide, show ((1 : Fin 4) = 2) = False by decide,
    show ((1 : Fin 4) = 3) = False by decide, show ((2 : Fin 4) = 0) = False by decide,
    show ((2 : Fin 4) = 1) = False by decide, show ((2 : Fin 4) = 3) = False by decide,
    show ((3 : Fin 4) = 0) = False by decide, show ((3 : Fin 4) = 1) = False by decide,
    show ((3 : Fin 4) = 2) = False by decide]
  rw [ks_riemann_0_1_0_1 hx, ks_riemann_0_2_0_2 hx, ks_riemann_0_3_0_3 hx,
      ks_riemann_1_0_1_0 hx, ks_riemann_1_2_1_2 hx, ks_riemann_1_3_1_3 hx,
      ks_riemann_2_0_2_0 hx, ks_riemann_2_1_2_1 hx, ks_riemann_2_3_2_3 hx,
      ks_riemann_3_0_3_0 hx, ks_riemann_3_1_3_1 hx, ks_riemann_3_2_3_2 hx]
  simp only [ksDiag_diag_0, ksDiag_diag_1, ksDiag_diag_2, ksDiag_diag_3]
  have hA0 : A (x 0) ≠ 0 := hx.1
  have hB0 : B (x 0) ≠ 0 := hx.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  field_simp [hA0, hB0, hsin]
  ring

end Kretschmann

section VacuumEquations

variable {A B : ℝ → ℝ} {hA : ContDiff ℝ 2 A} {hB : ContDiff ℝ 2 B} {x : Fin 4 → ℝ}

/-- The Kantowski–Sachs vacuum field equations: `G_{μν}(x) = 0` for all `μ, ν` if and only if
the three coupled ODEs
1. `2 A' B' / (A B) + (1 + B'²) / B² = 0` (Hamiltonian constraint `G_{00} = 0`),
2. `2 B'' / B + (1 + B'²) / B² = 0` (`G_{11} = 0`),
3. `A'' / A + B'' / B + A' B' / (A B) = 0` (`G_{22} = G_{33} = 0`)
hold at `t = x 0`. -/
theorem ks_vacuum_iff (hx : x ∈ ksDomain A B) :
    (∀ μ ν : Fin 4, (kantowskiSachs A B hA hB).einstein μ ν x = 0) ↔
      (2 * deriv A (x 0) * deriv B (x 0) / (A (x 0) * B (x 0)) +
          (1 + deriv B (x 0) ^ 2) / B (x 0) ^ 2 = 0 ∧
       2 * deriv (deriv B) (x 0) / B (x 0) +
          (1 + deriv B (x 0) ^ 2) / B (x 0) ^ 2 = 0 ∧
       deriv (deriv A) (x 0) / A (x 0) + deriv (deriv B) (x 0) / B (x 0) +
          deriv A (x 0) * deriv B (x 0) / (A (x 0) * B (x 0)) = 0) := by
  have hA0 : A (x 0) ≠ 0 := hx.1
  have hB0 : B (x 0) ≠ 0 := hx.2.1
  constructor
  · intro hG
    refine ⟨?_, ?_, ?_⟩
    · simpa [ks_einstein_0_0 hx] using hG 0 0
    · have h1 := hG 1 1
      rw [ks_einstein_1_1 hx] at h1
      exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hA0))
    · have h2 := hG 2 2
      rw [ks_einstein_2_2 hx] at h2
      exact (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hB0))
  · rintro ⟨h0, h1, h2⟩ μ ν
    by_cases hμν : μ = ν
    · subst hμν
      match μ with
      | 0 => rw [ks_einstein_0_0 hx]; exact h0
      | 1 => rw [ks_einstein_1_1 hx, h1, mul_zero]
      | 2 => rw [ks_einstein_2_2 hx, h2, mul_zero]
      | 3 => rw [ks_einstein_3_3 hx, h2]; ring
    · exact ks_einstein_offDiag hx hμν

end VacuumEquations

end PseudoRiemannian
