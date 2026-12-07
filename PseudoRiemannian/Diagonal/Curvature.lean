import PseudoRiemannian.Diagonal.Basic

/-!
# Curvature reduction lemmas for diagonal pseudo-Riemannian metrics

This file establishes diagonal simplifications for the Riemann, Ricci, scalar, Einstein, and
Kretschmann curvature tensors of `d.toMetricField`:

* `riemannLower_diag`: `R_{ασμν} = d_α R^α_{σμν}`
* `riemannUpper_diag`: `R^{ρσμν} = d_σ⁻¹ d_μ⁻¹ d_ν⁻¹ R^ρ_{σμν}`
* `riemann_diag_self_zero`: `R^ρ_{σμμ} = 0`
* `riemann_diag_first_eq_zero`: `R^ρ_{ρμν} = 0` (for `C^2` diagonal metrics)
* `riemann_diag_swap_first`: `R^σ_{αμν} = -(d_α d_σ⁻¹) R^α_{σμν}` (for `C^2` diagonal metrics)
* `riemann_diag_all_ne`: `R^ρ_{σμν} = 0` when `ρ, σ, μ, ν` are pairwise distinct
* `riemann_diag_pair`: simplified formula for `R^i_{jij}` (`i ≠ j`)
* `ricci_diag`, `ricci_diag_eq_sum_ne`: Ricci tensor reductions
* `scalarCurvature_diag`: `R = ∑ i, d_i⁻¹ R_{ii}`
* `einstein_diag_self`, `einstein_diag_offDiag`: diagonal and off-diagonal Einstein tensor
* `kretschmann_diag`: `K = ∑ ρ σ μ ν, d_ρ d_σ⁻¹ d_μ⁻¹ d_ν⁻¹ (R^ρ_{σμν})²`
-/

namespace PseudoRiemannian

open scoped ContDiff

namespace DiagonalMetric

variable {n : ℕ} (d : DiagonalMetric n)

/-- For a diagonal metric, lowering the first index of `R^α_{σμν}` multiplies by `d_α`. -/
theorem riemannLower_diag (α σ μ ν : Fin n) (x : Fin n → ℝ) :
    d.toMetricField.riemannLower α σ μ ν x =
      d.diag α x * d.toMetricField.riemann α σ μ ν x := by
  unfold MetricField.riemannLower
  simp [d.toMetricField_val_apply]

/-- For a diagonal metric, the fully contravariant Riemann tensor on `d.domain` satisfies
`R^{ρσμν} = d_σ⁻¹ d_μ⁻¹ d_ν⁻¹ R^ρ_{σμν}`. -/
theorem riemannUpper_diag {x : Fin n → ℝ} (hx : x ∈ d.domain) (ρ σ μ ν : Fin n) :
    d.toMetricField.riemannUpper ρ σ μ ν x =
      (d.diag σ x)⁻¹ * (d.diag μ x)⁻¹ * (d.diag ν x)⁻¹ *
        d.toMetricField.riemann ρ σ μ ν x := by
  unfold MetricField.riemannUpper
  simp [d.toMetricField_inv_apply hx, d.riemannLower_diag]
  have hρ : (d.diag ρ x)⁻¹ * d.diag ρ x = 1 := inv_mul_cancel₀ (d.diag_ne_zero x hx ρ)
  calc
    (d.diag ρ x)⁻¹ * (d.diag σ x)⁻¹ * (d.diag μ x)⁻¹ * (d.diag ν x)⁻¹ *
        (d.diag ρ x * d.toMetricField.riemann ρ σ μ ν x)
      = ((d.diag ρ x)⁻¹ * d.diag ρ x) *
          ((d.diag σ x)⁻¹ * (d.diag μ x)⁻¹ * (d.diag ν x)⁻¹ *
            d.toMetricField.riemann ρ σ μ ν x) := by ring
    _ = (d.diag σ x)⁻¹ * (d.diag μ x)⁻¹ * (d.diag ν x)⁻¹ *
          d.toMetricField.riemann ρ σ μ ν x := by rw [hρ, one_mul]

/-- The Riemann tensor vanishes when its last two indices coincide: `R^ρ_{σμμ} = 0`. -/
@[simp]
theorem riemann_diag_self_zero (ρ σ μ : Fin n) (x : Fin n → ℝ) :
    d.toMetricField.riemann ρ σ μ μ x = 0 := by
  have h := d.toMetricField.riemann_antisymm_last ρ σ μ μ x
  linarith

/-- For a `C^2` diagonal metric, `R^ρ_{ρμν} = 0` on `d.domain`. -/
theorem riemann_diag_first_eq_zero {x : Fin n → ℝ} (hx : x ∈ d.domain)
    (hd : d.toMetricField.IsSmooth 2) (ρ μ ν : Fin n) :
    d.toMetricField.riemann ρ ρ μ ν x = 0 := by
  have hanti := d.toMetricField.riemannLower_antisymm_first hx hd ρ ρ μ ν
  rw [d.riemannLower_diag] at hanti
  have hmul : d.diag ρ x * d.toMetricField.riemann ρ ρ μ ν x = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left (d.diag_ne_zero x hx ρ)

/-- For a `C^2` diagonal metric, swapping the first two indices of `R^α_{σμν}` satisfies
`R^σ_{αμν} = -(d_α * d_σ⁻¹) * R^α_{σμν}` on `d.domain`. -/
theorem riemann_diag_swap_first {x : Fin n → ℝ} (hx : x ∈ d.domain)
    (hd : d.toMetricField.IsSmooth 2) (α σ μ ν : Fin n) :
    d.toMetricField.riemann σ α μ ν x =
      -(d.diag α x * (d.diag σ x)⁻¹) * d.toMetricField.riemann α σ μ ν x := by
  have hanti := d.toMetricField.riemannLower_antisymm_first hx hd σ α μ ν
  rw [d.riemannLower_diag, d.riemannLower_diag] at hanti
  have hσ : (d.diag σ x)⁻¹ * d.diag σ x = 1 := inv_mul_cancel₀ (d.diag_ne_zero x hx σ)
  calc
    d.toMetricField.riemann σ α μ ν x
      = (d.diag σ x)⁻¹ * (d.diag σ x * d.toMetricField.riemann σ α μ ν x) := by
        rw [← mul_assoc, hσ, one_mul]
    _ = (d.diag σ x)⁻¹ * -(d.diag α x * d.toMetricField.riemann α σ μ ν x) := by
        rw [hanti]
    _ = -(d.diag α x * (d.diag σ x)⁻¹) * d.toMetricField.riemann α σ μ ν x := by ring

/-- For any diagonal metric, `R^ρ_{σμν} = 0` on `d.domain` whenever `ρ, σ, μ, ν` are
pairwise distinct. -/
theorem riemann_diag_all_ne {x : Fin n → ℝ} (hx : x ∈ d.domain) {ρ σ μ ν : Fin n}
    (hρσ : ρ ≠ σ) (hρμ : ρ ≠ μ) (hρν : ρ ≠ ν)
    (hσμ : σ ≠ μ) (hσν : σ ≠ ν) (hμν : μ ≠ ν) :
    d.toMetricField.riemann ρ σ μ ν x = 0 := by
  unfold MetricField.riemann
  have hd1 : partialDeriv μ (d.toMetricField.christoffel ρ ν σ) x = 0 := by
    rw [partialDeriv_congr_on μ d.isOpen_domain hx
      (fun y hy => d.christoffel_diag_all_ne hy hρν hρσ hσν.symm)]
    exact partialDeriv_const μ 0 x
  have hd2 : partialDeriv ν (d.toMetricField.christoffel ρ μ σ) x = 0 := by
    rw [partialDeriv_congr_on ν d.isOpen_domain hx
      (fun y hy => d.christoffel_diag_all_ne hy hρμ hρσ hσμ.symm)]
    exact partialDeriv_const ν 0 x
  have hs1 : ∑ lam : Fin n,
      d.toMetricField.christoffel ρ μ lam x * d.toMetricField.christoffel lam ν σ x = 0 := by
    refine Finset.sum_eq_zero fun lam _ => ?_
    by_cases h1 : lam = ρ
    · subst h1
      rw [d.christoffel_diag_all_ne hx hρν hρσ hσν.symm, mul_zero]
    · by_cases h2 : lam = μ
      · subst h2
        rw [d.christoffel_diag_all_ne hx hμν hσμ.symm hσν.symm, mul_zero]
      · rw [d.christoffel_diag_all_ne hx hρμ (Ne.symm h1) (Ne.symm h2), zero_mul]
  have hs2 : ∑ lam : Fin n,
      d.toMetricField.christoffel ρ ν lam x * d.toMetricField.christoffel lam μ σ x = 0 := by
    refine Finset.sum_eq_zero fun lam _ => ?_
    by_cases h1 : lam = ρ
    · subst h1
      rw [d.christoffel_diag_all_ne hx hρμ hρσ hσμ.symm, mul_zero]
    · by_cases h2 : lam = ν
      · subst h2
        rw [d.christoffel_diag_all_ne hx hμν.symm hσν.symm hσμ.symm, mul_zero]
      · rw [d.christoffel_diag_all_ne hx hρν (Ne.symm h1) (Ne.symm h2), zero_mul]
  rw [hd1, hd2, hs1, hs2]
  ring

/-- Simplified formula for the sectional-curvature component `R^i_{jij}` (`i ≠ j`) of a diagonal
metric on `d.domain`, collapsing the second quadratic Christoffel sum to two terms. -/
theorem riemann_diag_pair {x : Fin n → ℝ} (hx : x ∈ d.domain) {i j : Fin n} (hij : i ≠ j) :
    d.toMetricField.riemann i j i j x =
      partialDeriv i (d.toMetricField.christoffel i j j) x -
      partialDeriv j (d.toMetricField.christoffel i i j) x +
      (∑ lam : Fin n,
        d.toMetricField.christoffel i i lam x * d.toMetricField.christoffel lam j j x) -
      (d.toMetricField.christoffel i i j x ^ 2 +
       d.toMetricField.christoffel i j j x * d.toMetricField.christoffel j i j x) := by
  unfold MetricField.riemann
  have hsum :
      ∑ lam : Fin n,
        d.toMetricField.christoffel i j lam x * d.toMetricField.christoffel lam i j x =
      d.toMetricField.christoffel i i j x ^ 2 +
      d.toMetricField.christoffel i j j x * d.toMetricField.christoffel j i j x := by
    have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
    have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj]
    have hrest :
        ∑ lam ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j,
          d.toMetricField.christoffel i j lam x * d.toMetricField.christoffel lam i j x = 0 := by
      refine Finset.sum_eq_zero fun lam hlam => ?_
      have hlj : lam ≠ j := (Finset.mem_erase.mp hlam).1
      have hli : lam ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hlam).2).1
      rw [d.christoffel_diag_all_ne hx hij hli.symm hlj.symm, zero_mul]
    rw [hrest, add_zero, d.toMetricField.christoffel_symm hx i j i]
    ring
  rw [hsum]

/-- The Ricci tensor of a diagonal metric: `R_{σν} = ∑ ρ, R^ρ_{σρν}`. -/
theorem ricci_diag (σ ν : Fin n) (x : Fin n → ℝ) :
    d.toMetricField.ricci σ ν x = ∑ ρ : Fin n, d.toMetricField.riemann ρ σ ρ ν x := rfl

/-- The Ricci tensor of a diagonal metric with the vanishing `ρ = ν` term omitted:
`R_{σν} = ∑ ρ ∈ Finset.univ.erase ν, R^ρ_{σρν}`. -/
theorem ricci_diag_eq_sum_ne (σ ν : Fin n) (x : Fin n → ℝ) :
    d.toMetricField.ricci σ ν x =
      ∑ ρ ∈ (Finset.univ : Finset (Fin n)).erase ν, d.toMetricField.riemann ρ σ ρ ν x := by
  rw [ricci_diag, ← Finset.add_sum_erase _ _ (Finset.mem_univ ν),
      d.riemann_diag_self_zero, zero_add]

/-- The Ricci scalar curvature of a diagonal metric on `d.domain`:
`R = ∑ i, d_i⁻¹ R_{ii}`. -/
theorem scalarCurvature_diag {x : Fin n → ℝ} (hx : x ∈ d.domain) :
    d.toMetricField.scalarCurvature x =
      ∑ i : Fin n, (d.diag i x)⁻¹ * d.toMetricField.ricci i i x := by
  unfold MetricField.scalarCurvature
  simp [d.toMetricField_inv_apply hx]

/-- Diagonal component of the Einstein tensor: `G_{ii} = R_{ii} - (1 / 2) R d_i`. -/
theorem einstein_diag_self (i : Fin n) (x : Fin n → ℝ) :
    d.toMetricField.einstein i i x =
      d.toMetricField.ricci i i x - (1 / 2 : ℝ) * d.toMetricField.scalarCurvature x * d.diag i x := by
  simp [MetricField.einstein]

/-- Off-diagonal component of the Einstein tensor (`i ≠ j`): `G_{ij} = R_{ij}`. -/
theorem einstein_diag_offDiag {i j : Fin n} (hij : i ≠ j) (x : Fin n → ℝ) :
    d.toMetricField.einstein i j x = d.toMetricField.ricci i j x := by
  simp [MetricField.einstein, d.toMetricField_val_offDiag x hij]

/-- The Kretschmann scalar curvature invariant of a diagonal metric on `d.domain`:
`K = ∑ ρ σ μ ν, d_ρ d_σ⁻¹ d_μ⁻¹ d_ν⁻¹ (R^ρ_{σμν})²`. -/
theorem kretschmann_diag {x : Fin n → ℝ} (hx : x ∈ d.domain) :
    d.toMetricField.kretschmann x =
      ∑ ρ : Fin n, ∑ σ : Fin n, ∑ μ : Fin n, ∑ ν : Fin n,
        d.diag ρ x * (d.diag σ x)⁻¹ * (d.diag μ x)⁻¹ * (d.diag ν x)⁻¹ *
          d.toMetricField.riemann ρ σ μ ν x ^ 2 := by
  unfold MetricField.kretschmann
  refine Finset.sum_congr rfl fun ρ _ =>
    Finset.sum_congr rfl fun σ _ =>
      Finset.sum_congr rfl fun μ _ =>
        Finset.sum_congr rfl fun ν _ => ?_
  rw [d.riemannUpper_diag hx, d.riemannLower_diag]
  ring

end DiagonalMetric

end PseudoRiemannian
