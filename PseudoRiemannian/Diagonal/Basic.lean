import PseudoRiemannian.Basic.CurvatureDefs

/-!
# Diagonal pseudo-Riemannian metrics

This file defines `DiagonalMetric n`, a diagonal non-degenerate metric field
`g(x) = diag(d_0(x), ..., d_{n-1}(x))` on an open chart `domain ⊆ (Fin n → ℝ)`,
its coercion `DiagonalMetric.toMetricField : MetricField n`, its exact diagonal inverse,
its smoothness characterization, and the five explicit diagonal Christoffel symbol formulas:

* `Γ^i_{ii} = (1 / 2) * d_i⁻¹ * ∂_i d_i`
* `Γ^i_{ij} = (1 / 2) * d_i⁻¹ * ∂_j d_i` (`i ≠ j`)
* `Γ^i_{ji} = (1 / 2) * d_i⁻¹ * ∂_j d_i` (`i ≠ j`)
* `Γ^i_{jj} = -(1 / 2) * d_i⁻¹ * ∂_i d_j` (`i ≠ j`)
* `Γ^i_{jk} = 0` (`i, j, k` pairwise distinct)
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-- A diagonal pseudo-Riemannian metric field in a coordinate chart `domain ⊆ (Fin n → ℝ)`,
specified by `n` nowhere-vanishing diagonal entries `diag i : (Fin n → ℝ) → ℝ`. -/
structure DiagonalMetric (n : ℕ) where
  /-- The open coordinate domain on which the diagonal metric is defined and non-degenerate. -/
  domain : Set (Fin n → ℝ)
  /-- Openness of the coordinate domain. -/
  isOpen_domain : IsOpen domain
  /-- The `i`-th diagonal component `g_{ii}(x)`. -/
  diag : Fin n → (Fin n → ℝ) → ℝ
  /-- Non-vanishing of every diagonal entry on `domain`. -/
  diag_ne_zero : ∀ x ∈ domain, ∀ i, diag i x ≠ 0

namespace DiagonalMetric

variable {n : ℕ} (d : DiagonalMetric n)

/-- View a `DiagonalMetric n` as a general `MetricField n` via `Matrix.diagonal`. -/
def toMetricField : MetricField n where
  domain := d.domain
  isOpen_domain := d.isOpen_domain
  val x := Matrix.diagonal (fun i => d.diag i x)
  symm _ _ := by simp [Matrix.IsSymm]
  det_ne_zero x hx := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => d.diag_ne_zero x hx i

/-- The domain of `d.toMetricField` is `d.domain`. -/
@[simp]
theorem toMetricField_domain : d.toMetricField.domain = d.domain := rfl

/-- The matrix value of `d.toMetricField` at `x` is `Matrix.diagonal (fun i => d.diag i x)`. -/
@[simp]
theorem toMetricField_val (x : Fin n → ℝ) :
    d.toMetricField.val x = Matrix.diagonal (fun i => d.diag i x) := rfl

/-- Componentwise formula for `d.toMetricField.val x i j`. -/
theorem toMetricField_val_apply (x : Fin n → ℝ) (i j : Fin n) :
    d.toMetricField.val x i j = if i = j then d.diag i x else 0 := by
  simp [toMetricField, Matrix.diagonal_apply]

/-- Diagonal entries of `d.toMetricField.val x`. -/
@[simp]
theorem toMetricField_val_diag (x : Fin n → ℝ) (i : Fin n) :
    d.toMetricField.val x i i = d.diag i x := by
  simp [toMetricField_val_apply]

/-- Off-diagonal entries of `d.toMetricField.val x` vanish. -/
theorem toMetricField_val_offDiag (x : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    d.toMetricField.val x i j = 0 := by
  simp [toMetricField_val_apply, hij]

/-- A diagonal metric is `C^k` as a `MetricField` if and only if each diagonal entry is `C^k`. -/
theorem toMetricField_isSmooth {k : WithTop ℕ∞} :
    d.toMetricField.IsSmooth k ↔ ∀ i, ContDiffOn ℝ k (d.diag i) d.domain := by
  constructor
  · intro h i
    simpa [toMetricField_val_diag] using h i i
  · intro h i j
    by_cases hij : i = j
    · subst hij
      simpa [toMetricField_val_diag] using h i
    · have hzero : (fun x => d.toMetricField.val x i j) = fun _ => (0 : ℝ) := by
        ext x
        exact d.toMetricField_val_offDiag x hij
      rw [hzero]
      exact contDiffOn_const

/-- On `d.domain`, the inverse of `d.toMetricField` is `Matrix.diagonal (fun i => (d.diag i x)⁻¹)`. -/
theorem toMetricField_inv {x : Fin n → ℝ} (hx : x ∈ d.domain) :
    d.toMetricField.inv x = Matrix.diagonal (fun i => (d.diag i x)⁻¹) := by
  have hmul : d.toMetricField.val x * Matrix.diagonal (fun i => (d.diag i x)⁻¹) = 1 := by
    rw [toMetricField_val, Matrix.diagonal_mul_diagonal]
    have hfun : (fun i => d.diag i x * (d.diag i x)⁻¹) = fun _ => (1 : ℝ) := by
      ext i
      exact mul_inv_cancel₀ (d.diag_ne_zero x hx i)
    rw [hfun]
    exact Matrix.diagonal_one
  calc
    d.toMetricField.inv x
      = d.toMetricField.inv x * 1 := (Matrix.mul_one _).symm
    _ = d.toMetricField.inv x *
          (d.toMetricField.val x * Matrix.diagonal (fun i => (d.diag i x)⁻¹)) := by
        rw [hmul]
    _ = (d.toMetricField.inv x * d.toMetricField.val x) *
          Matrix.diagonal (fun i => (d.diag i x)⁻¹) := by
        rw [Matrix.mul_assoc]
    _ = 1 * Matrix.diagonal (fun i => (d.diag i x)⁻¹) := by
        rw [d.toMetricField.inv_mul hx]
    _ = Matrix.diagonal (fun i => (d.diag i x)⁻¹) := Matrix.one_mul _

/-- Componentwise formula for the inverse metric `d.toMetricField.inv x i j` on `d.domain`. -/
theorem toMetricField_inv_apply {x : Fin n → ℝ} (hx : x ∈ d.domain) (i j : Fin n) :
    d.toMetricField.inv x i j = if i = j then (d.diag i x)⁻¹ else 0 := by
  rw [d.toMetricField_inv hx, Matrix.diagonal_apply]

/-- Diagonal entries of the inverse metric on `d.domain`. -/
theorem toMetricField_inv_diag {x : Fin n → ℝ} (hx : x ∈ d.domain) (i : Fin n) :
    d.toMetricField.inv x i i = (d.diag i x)⁻¹ := by
  simp [d.toMetricField_inv_apply hx]

/-- Off-diagonal entries of the inverse metric vanish on `d.domain`. -/
theorem toMetricField_inv_offDiag {x : Fin n → ℝ} (hx : x ∈ d.domain) {i j : Fin n} (hij : i ≠ j) :
    d.toMetricField.inv x i j = 0 := by
  simp [d.toMetricField_inv_apply hx, hij]

/-- Partial derivative of a diagonal entry of `d.toMetricField`. -/
theorem partialDeriv_toMetricField_val_diag (μ i : Fin n) (x : Fin n → ℝ) :
    partialDeriv μ (fun y => d.toMetricField.val y i i) x = partialDeriv μ (d.diag i) x := by
  simp [toMetricField_val_diag]

/-- Partial derivative of an off-diagonal entry of `d.toMetricField` is zero. -/
theorem partialDeriv_toMetricField_val_offDiag (μ : Fin n) {i j : Fin n} (hij : i ≠ j)
    (x : Fin n → ℝ) :
    partialDeriv μ (fun y => d.toMetricField.val y i j) x = 0 := by
  have hzero : (fun y => d.toMetricField.val y i j) = fun _ => (0 : ℝ) := by
    ext y
    exact d.toMetricField_val_offDiag y hij
  rw [hzero]
  exact partialDeriv_const μ 0 x

/-- For a diagonal metric, `Γ^i_{jk} = d_i⁻¹ * Γ_{i, jk}` on `d.domain`. -/
theorem christoffel_diag_eq_inv_mul_lower {x : Fin n → ℝ} (hx : x ∈ d.domain)
    (i j k : Fin n) :
    d.toMetricField.christoffel i j k x =
      (d.diag i x)⁻¹ * d.toMetricField.christoffelLower i j k x := by
  unfold MetricField.christoffel
  simp [d.toMetricField_inv_apply hx]

/-- Diagonal Christoffel symbol with all three indices equal:
`Γ^i_{ii} = (1 / 2) * d_i⁻¹ * ∂_i d_i`. -/
theorem christoffel_diag_eq {x : Fin n → ℝ} (hx : x ∈ d.domain) (i : Fin n) :
    d.toMetricField.christoffel i i i x =
      (1 / 2 : ℝ) * (d.diag i x)⁻¹ * partialDeriv i (d.diag i) x := by
  rw [d.christoffel_diag_eq_inv_mul_lower hx, MetricField.christoffelLower,
      d.partialDeriv_toMetricField_val_diag]
  ring

/-- Diagonal Christoffel symbol `Γ^i_{ij}` for `i ≠ j`:
`Γ^i_{ij} = (1 / 2) * d_i⁻¹ * ∂_j d_i`. -/
theorem christoffel_diag_first_eq {x : Fin n → ℝ} (hx : x ∈ d.domain) {i j : Fin n} (hij : i ≠ j) :
    d.toMetricField.christoffel i i j x =
      (1 / 2 : ℝ) * (d.diag i x)⁻¹ * partialDeriv j (d.diag i) x := by
  rw [d.christoffel_diag_eq_inv_mul_lower hx, MetricField.christoffelLower,
      d.partialDeriv_toMetricField_val_offDiag i hij.symm,
      d.partialDeriv_toMetricField_val_diag,
      d.partialDeriv_toMetricField_val_offDiag i hij]
  ring

/-- Diagonal Christoffel symbol `Γ^i_{ji}` for `i ≠ j`:
`Γ^i_{ji} = (1 / 2) * d_i⁻¹ * ∂_j d_i`. -/
theorem christoffel_diag_second_eq {x : Fin n → ℝ} (hx : x ∈ d.domain) {i j : Fin n} (hij : i ≠ j) :
    d.toMetricField.christoffel i j i x =
      (1 / 2 : ℝ) * (d.diag i x)⁻¹ * partialDeriv j (d.diag i) x := by
  rw [d.toMetricField.christoffel_symm hx i j i]
  exact d.christoffel_diag_first_eq hx hij

/-- Diagonal Christoffel symbol `Γ^i_{jj}` for `i ≠ j`:
`Γ^i_{jj} = -(1 / 2) * d_i⁻¹ * ∂_i d_j`. -/
theorem christoffel_diag_lower_eq {x : Fin n → ℝ} (hx : x ∈ d.domain) {i j : Fin n} (hij : i ≠ j) :
    d.toMetricField.christoffel i j j x =
      -(1 / 2 : ℝ) * (d.diag i x)⁻¹ * partialDeriv i (d.diag j) x := by
  rw [d.christoffel_diag_eq_inv_mul_lower hx, MetricField.christoffelLower,
      d.partialDeriv_toMetricField_val_offDiag j hij.symm,
      d.partialDeriv_toMetricField_val_diag]
  ring

/-- Diagonal Christoffel symbol `Γ^i_{jk}` vanishes when `i, j, k` are pairwise distinct. -/
theorem christoffel_diag_all_ne {x : Fin n → ℝ} (hx : x ∈ d.domain) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    d.toMetricField.christoffel i j k x = 0 := by
  rw [d.christoffel_diag_eq_inv_mul_lower hx, MetricField.christoffelLower,
      d.partialDeriv_toMetricField_val_offDiag j hik.symm,
      d.partialDeriv_toMetricField_val_offDiag k hij.symm,
      d.partialDeriv_toMetricField_val_offDiag i hjk]
  ring

end DiagonalMetric

end PseudoRiemannian
