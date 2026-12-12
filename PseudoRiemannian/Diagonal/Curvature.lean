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
* `riemann_diag_swap_pair`: `R^j_{iji} = (d_i d_j⁻¹) R^i_{jij}` (for `C^2` diagonal metrics)
* `riemann_diag_all_ne`: `R^ρ_{σμν} = 0` when `ρ, σ, μ, ν` are pairwise distinct
* `riemann_diag_three_distinct`: simplified formula for `R^i_{jil}` (`i, j, l` pairwise distinct)
* `riemann_diag_pair`: simplified formula for `R^i_{jij}` (`i ≠ j`)
* `ricci_diag`, `ricci_diag_eq_sum_ne`: Ricci tensor reductions
* `scalarCurvature_diag`: `R = ∑ i, d_i⁻¹ R_{ii}`
* `einstein_diag_self`, `einstein_diag_offDiag`: diagonal and off-diagonal Einstein tensor
* `kretschmann_diag`: `K = ∑ ρ σ μ ν, d_ρ d_σ⁻¹ d_μ⁻¹ d_ν⁻¹ (R^ρ_{σμν})²`
* `kretschmann_diag_of_pair_only`, `kretschmann_diag_of_pair_only_four`: Kretschmann reductions
  when only sectional-curvature pairs `R^ρ_{σρσ}` / `R^ρ_{σσρ}` are nonzero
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

/-- For a `C^2` diagonal metric, swapping the index pair of `R^i_{jij}` satisfies
`R^j_{iji} = (d_i * d_j⁻¹) * R^i_{jij}` on `d.domain`. -/
theorem riemann_diag_swap_pair {x : Fin n → ℝ} (hx : x ∈ d.domain)
    (hd : d.toMetricField.IsSmooth 2) (i j : Fin n) :
    d.toMetricField.riemann j i j i x =
      d.diag i x * (d.diag j x)⁻¹ * d.toMetricField.riemann i j i j x := by
  rw [d.toMetricField.riemann_antisymm_last j i j i x,
      d.riemann_diag_swap_first hx hd i j i j]
  ring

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

/-- For any diagonal metric and pairwise distinct indices `i, j, l`,
`R^i_{jil} = -∂_l Γ^i_{ij} + Γ^i_{il} Γ^l_{lj} + Γ^i_{ij} Γ^j_{lj} - Γ^i_{il} Γ^i_{ij}`
on `d.domain`. -/
theorem riemann_diag_three_distinct {x : Fin n → ℝ} (hx : x ∈ d.domain)
    {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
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

/-- For a `C^2` diagonal metric whose only nonvanishing Riemann components at `x ∈ d.domain` are
the sectional-curvature pairs `R^ρ_{σρσ}` and `R^ρ_{σσρ}` (`ρ ≠ σ`), the Kretschmann scalar
reduces to
`K = 2 * ∑ ρ, ∑ σ, if ρ = σ then 0 else (R^ρ_{σρσ} / d_σ)²`. -/
theorem kretschmann_diag_of_pair_only {x : Fin n → ℝ} (hx : x ∈ d.domain)
    (hd : d.toMetricField.IsSmooth 2)
    (hzero : ∀ ρ σ μ ν : Fin n, ρ ≠ σ → μ ≠ ν →
      ¬(ρ = μ ∧ σ = ν) → ¬(ρ = ν ∧ σ = μ) → d.toMetricField.riemann ρ σ μ ν x = 0) :
    d.toMetricField.kretschmann x =
      2 * ∑ ρ : Fin n, ∑ σ : Fin n,
        if ρ = σ then 0 else (d.toMetricField.riemann ρ σ ρ σ x / d.diag σ x) ^ 2 := by
  rw [d.kretschmann_diag hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hρσ : ρ = σ
  · subst hρσ
    simp only [↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
    rw [d.riemann_diag_first_eq_zero hx hd ρ μ ν]
    ring
  · simp only [hρσ, ↓reduceIte]
    have hdρ : d.diag ρ x ≠ 0 := d.diag_ne_zero x hx ρ
    have hdσ : d.diag σ x ≠ 0 := d.diag_ne_zero x hx σ
    have hterm : ∀ μ ν : Fin n,
        d.diag ρ x * (d.diag σ x)⁻¹ * (d.diag μ x)⁻¹ * (d.diag ν x)⁻¹ *
          d.toMetricField.riemann ρ σ μ ν x ^ 2 =
        if (μ = ρ ∧ ν = σ) ∨ (μ = σ ∧ ν = ρ) then
          (d.toMetricField.riemann ρ σ ρ σ x / d.diag σ x) ^ 2
        else 0 := by
      intro μ ν
      split_ifs with h
      · rcases h with ⟨hμ, hν⟩ | ⟨hμ, hν⟩
        · rw [hμ, hν]
          field_simp [hdρ, hdσ]
        · rw [hμ, hν, d.toMetricField.riemann_antisymm_last ρ σ σ ρ x]
          field_simp [hdρ, hdσ]
      · by_cases hμν : μ = ν
        · subst hμν
          rw [d.riemann_diag_self_zero]
          ring
        · rw [hzero ρ σ μ ν hρσ hμν
            (fun h' => h (Or.inl ⟨h'.1.symm, h'.2.symm⟩))
            (fun h' => h (Or.inr ⟨h'.2.symm, h'.1.symm⟩))]
          ring
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ρ)]
    have hσ_mem : σ ∈ (Finset.univ : Finset (Fin n)).erase ρ :=
      Finset.mem_erase.mpr ⟨Ne.symm hρσ, Finset.mem_univ σ⟩
    rw [← Finset.add_sum_erase _ _ hσ_mem]
    have hrest : ∑ μ ∈ ((Finset.univ : Finset (Fin n)).erase ρ).erase σ,
        ∑ ν : Fin n,
          (if (μ = ρ ∧ ν = σ) ∨ (μ = σ ∧ ν = ρ) then
            (d.toMetricField.riemann ρ σ ρ σ x / d.diag σ x) ^ 2
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun μ hμ => Finset.sum_eq_zero fun ν _ => ?_
      have hμσ : μ ≠ σ := (Finset.mem_erase.mp hμ).1
      have hμρ : μ ≠ ρ := (Finset.mem_erase.mp (Finset.mem_erase.mp hμ).2).1
      simp [hμρ, hμσ]
    have hρ_sum : ∑ ν : Fin n,
        (if (ρ = ρ ∧ ν = σ) ∨ (ρ = σ ∧ ν = ρ) then
          (d.toMetricField.riemann ρ σ ρ σ x / d.diag σ x) ^ 2
        else 0) = (d.toMetricField.riemann ρ σ ρ σ x / d.diag σ x) ^ 2 := by
      simp [hρσ]
    have hσ_sum : ∑ ν : Fin n,
        (if (σ = ρ ∧ ν = σ) ∨ (σ = σ ∧ ν = ρ) then
          (d.toMetricField.riemann ρ σ ρ σ x / d.diag σ x) ^ 2
        else 0) = (d.toMetricField.riemann ρ σ ρ σ x / d.diag σ x) ^ 2 := by
      simp [Ne.symm hρσ]
    rw [hrest, hρ_sum, hσ_sum]
    ring

/-- For a 4D `C^2` diagonal metric whose only nonvanishing Riemann components at `x ∈ d.domain`
are the sectional-curvature pairs `R^ρ_{σρσ}` and `R^ρ_{σσρ}` (`ρ ≠ σ`), the Kretschmann scalar
collapses to the 6-term sum over unordered coordinate pairs `{i, j}` (`i < j`):
`K = 4 * ((R^0_{101}/d_1)² + (R^0_{202}/d_2)² + (R^0_{303}/d_3)² + (R^1_{212}/d_2)² + (R^1_{313}/d_3)² + (R^2_{323}/d_3)²)`. -/
theorem kretschmann_diag_of_pair_only_four (d : DiagonalMetric 4) {x : Fin 4 → ℝ}
    (hx : x ∈ d.domain) (hd : d.toMetricField.IsSmooth 2)
    (hzero : ∀ ρ σ μ ν : Fin 4, ρ ≠ σ → μ ≠ ν →
      ¬(ρ = μ ∧ σ = ν) → ¬(ρ = ν ∧ σ = μ) → d.toMetricField.riemann ρ σ μ ν x = 0) :
    d.toMetricField.kretschmann x =
      4 * ((d.toMetricField.riemann 0 1 0 1 x / d.diag 1 x) ^ 2 +
           (d.toMetricField.riemann 0 2 0 2 x / d.diag 2 x) ^ 2 +
           (d.toMetricField.riemann 0 3 0 3 x / d.diag 3 x) ^ 2 +
           (d.toMetricField.riemann 1 2 1 2 x / d.diag 2 x) ^ 2 +
           (d.toMetricField.riemann 1 3 1 3 x / d.diag 3 x) ^ 2 +
           (d.toMetricField.riemann 2 3 2 3 x / d.diag 3 x) ^ 2) := by
  have hswap : ∀ i j : Fin 4,
      d.toMetricField.riemann j i j i x / d.diag i x =
        d.toMetricField.riemann i j i j x / d.diag j x := by
    intro i j
    rw [d.riemann_diag_swap_pair hx hd i j]
    have hi : d.diag i x ≠ 0 := d.diag_ne_zero x hx i
    have hj : d.diag j x ≠ 0 := d.diag_ne_zero x hx j
    field_simp [hi, hj]
  rw [d.kretschmann_diag_of_pair_only hx hd hzero]
  simp only [Fin.sum_univ_four, ↓reduceIte,
    show ((0 : Fin 4) = 1) = False by decide, show ((0 : Fin 4) = 2) = False by decide,
    show ((0 : Fin 4) = 3) = False by decide, show ((1 : Fin 4) = 0) = False by decide,
    show ((1 : Fin 4) = 2) = False by decide, show ((1 : Fin 4) = 3) = False by decide,
    show ((2 : Fin 4) = 0) = False by decide, show ((2 : Fin 4) = 1) = False by decide,
    show ((2 : Fin 4) = 3) = False by decide, show ((3 : Fin 4) = 0) = False by decide,
    show ((3 : Fin 4) = 1) = False by decide, show ((3 : Fin 4) = 2) = False by decide]
  rw [hswap 0 1, hswap 0 2, hswap 0 3, hswap 1 2, hswap 1 3, hswap 2 3]
  ring

end DiagonalMetric

end PseudoRiemannian
