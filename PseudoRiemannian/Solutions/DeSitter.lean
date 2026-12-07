import PseudoRiemannian.Diagonal.Curvature
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# de Sitter and anti-de Sitter spacetimes

This file defines 4-dimensional de Sitter spacetime (`deSitter H`) in flat slicing and
4-dimensional anti-de Sitter spacetime (`antiDeSitter L hL`) in the Poincaré patch, and proves
that both are maximally symmetric constant-curvature vacuum solutions of the Einstein field
equations with cosmological constant:

## de Sitter spacetime (`deSitterDiag H`, `deSitter H`)
On `Set.univ`, with Hubble parameter `H : ℝ`:
`g = diag(-1, exp(2 H t), exp(2 H t), exp(2 H t))` (`t = x 0`).
* `deSitter_isSmooth`: `C^k` for every smoothness order `k : WithTop ℕ∞`.
* Christoffel symbols: `Γ^0_{ii} = H exp(2 H t)`, `Γ^i_{0i} = Γ^i_{i0} = H` (`i ≠ 0`), all
  others zero.
* `deSitter_riemannLower`: `R_{αβμν} = H² (g_{αμ} g_{βν} - g_{αν} g_{βμ})`.
* `deSitter_ricci`: `R_{μν} = 3 H² g_{μν}`.
* `deSitter_scalarCurvature`: `R = 12 H²`.
* `deSitter_einstein`: `G_{μν} + 3 H² g_{μν} = 0` (`Λ = 3 H²`).
* `deSitter_kretschmann`: `K = 24 H⁴`.

## anti-de Sitter spacetime (`antiDeSitterDiag L hL`, `antiDeSitter L hL`)
On `antiDeSitterDomain = {x : Fin 4 → ℝ | 0 < x 3}`, with AdS radius `L ≠ 0`:
`g = diag(-(L/z)², (L/z)², (L/z)², (L/z)²)` (`z = x 3`).
* `antiDeSitter_isSmooth`: `C^k` for every smoothness order `k : WithTop ℕ∞`.
* Christoffel symbols: `Γ^3_{33} = -1/z`, `Γ^i_{i3} = Γ^i_{3i} = -1/z` (`i ≠ 3`),
  `Γ^3_{00} = -1/z`, `Γ^3_{11} = Γ^3_{22} = 1/z`, all others zero.
* `antiDeSitter_riemannLower`: `R_{αβμν} = -(1 / L²) (g_{αμ} g_{βν} - g_{αν} g_{βμ})`.
* `antiDeSitter_ricci`: `R_{μν} = -(3 / L²) g_{μν}`.
* `antiDeSitter_scalarCurvature`: `R = -12 / L²`.
* `antiDeSitter_einstein`: `G_{μν} + (-(3 / L²)) g_{μν} = 0` (`Λ = -3 / L²`).
* `antiDeSitter_kretschmann`: `K = 24 / L⁴`.
-/

namespace PseudoRiemannian

open scoped ContDiff

/-! ### Constant-curvature diagonal metric helpers -/

section ConstantCurvatureHelpers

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

private lemma constCurv_riemannLower_of_diag (d : DiagonalMetric 4) {x : Fin 4 → ℝ}
    (hx : x ∈ d.domain) (hd : d.toMetricField.IsSmooth 2) (C : ℝ)
    (hpair : ∀ {i j : Fin 4}, i ≠ j → d.toMetricField.riemann i j i j x = C * d.diag j x)
    (hthree : ∀ {i j l : Fin 4}, i ≠ j → i ≠ l → j ≠ l →
      d.toMetricField.riemann i j i l x = 0)
    (α β μ ν : Fin 4) :
    d.toMetricField.riemannLower α β μ ν x =
      C * (d.toMetricField.val x α μ * d.toMetricField.val x β ν -
           d.toMetricField.val x α ν * d.toMetricField.val x β μ) := by
  rw [d.riemannLower_diag,
      d.toMetricField_val_apply x α μ, d.toMetricField_val_apply x β ν,
      d.toMetricField_val_apply x α ν, d.toMetricField_val_apply x β μ]
  by_cases hαβ : α = β
  · subst hαβ
    rw [d.riemann_diag_first_eq_zero hx hd α μ ν, mul_zero]
    split_ifs <;> ring
  · by_cases hμν : μ = ν
    · subst hμν
      rw [d.riemann_diag_self_zero, mul_zero]
      split_ifs <;> ring
    · by_cases hαμ : α = μ
      · subst hαμ
        by_cases hβν : β = ν
        · subst hβν
          rw [hpair hαβ]
          simp only [↓reduceIte, hαβ, Ne.symm hαβ]
          ring
        · rw [hthree hαβ hμν hβν, mul_zero]
          simp only [↓reduceIte, hβν, hμν]
          ring
      · by_cases hαν : α = ν
        · subst hαν
          by_cases hβμ : β = μ
          · subst hβμ
            rw [d.toMetricField.riemann_antisymm_last α β β α x, hpair hαβ]
            simp only [↓reduceIte, hαβ, Ne.symm hαβ]
            ring
          · rw [d.toMetricField.riemann_antisymm_last α β μ α x,
                hthree hαβ (Ne.symm hμν) hβμ, neg_zero, mul_zero]
            simp only [↓reduceIte, hαμ, hβμ]
            ring
        · by_cases hβμ : β = μ
          · subst hβμ
            rw [d.riemann_diag_swap_first hx hd β α β ν,
                hthree (Ne.symm hαβ) hμν hαν, mul_zero, mul_zero]
            simp only [hαμ, hαν, ↓reduceIte]
            ring
          · by_cases hβν : β = ν
            · subst hβν
              rw [d.riemann_diag_swap_first hx hd β α μ β,
                  d.toMetricField.riemann_antisymm_last β α μ β x,
                  hthree (Ne.symm hαβ) (Ne.symm hμν) hαμ, neg_zero, mul_zero, mul_zero]
              simp only [hαμ, hαν, ↓reduceIte]
              ring
            · rw [d.riemann_diag_all_ne hx hαβ hαμ hαν hβμ hβν hμν, mul_zero]
              simp only [hαμ, hαν, ↓reduceIte]
              ring

private lemma constCurv_riemann (d : DiagonalMetric 4) {x : Fin 4 → ℝ} (hx : x ∈ d.domain)
    (C : ℝ)
    (hR : ∀ α β μ ν : Fin 4,
      d.toMetricField.riemannLower α β μ ν x =
        C * (d.toMetricField.val x α μ * d.toMetricField.val x β ν -
             d.toMetricField.val x α ν * d.toMetricField.val x β μ))
    (ρ σ μ ν : Fin 4) :
    d.toMetricField.riemann ρ σ μ ν x =
      C * ((if ρ = μ then (1 : ℝ) else 0) * d.toMetricField.val x σ ν -
           (if ρ = ν then (1 : ℝ) else 0) * d.toMetricField.val x σ μ) := by
  have hρ : d.diag ρ x ≠ 0 := d.diag_ne_zero x hx ρ
  have h := hR ρ σ μ ν
  rw [d.riemannLower_diag, d.toMetricField_val_apply x ρ μ, d.toMetricField_val_apply x ρ ν] at h
  apply mul_left_cancel₀ hρ
  rw [h]
  split_ifs <;> ring

private lemma constCurv_ricci (d : DiagonalMetric 4) {x : Fin 4 → ℝ} (hx : x ∈ d.domain)
    (C : ℝ)
    (hR : ∀ α β μ ν : Fin 4,
      d.toMetricField.riemannLower α β μ ν x =
        C * (d.toMetricField.val x α μ * d.toMetricField.val x β ν -
             d.toMetricField.val x α ν * d.toMetricField.val x β μ))
    (σ ν : Fin 4) :
    d.toMetricField.ricci σ ν x = 3 * C * d.toMetricField.val x σ ν := by
  unfold MetricField.ricci
  simp only [constCurv_riemann d hx C hR, ↓reduceIte, one_mul]
  rw [Fin.sum_univ_four]
  fin_cases ν <;> simp <;> ring

private lemma constCurv_scalarCurvature (d : DiagonalMetric 4) {x : Fin 4 → ℝ}
    (hx : x ∈ d.domain) (C : ℝ)
    (hR : ∀ α β μ ν : Fin 4,
      d.toMetricField.riemannLower α β μ ν x =
        C * (d.toMetricField.val x α μ * d.toMetricField.val x β ν -
             d.toMetricField.val x α ν * d.toMetricField.val x β μ)) :
    d.toMetricField.scalarCurvature x = 12 * C := by
  rw [d.scalarCurvature_diag hx]
  have hterm : ∀ i : Fin 4, (d.diag i x)⁻¹ * d.toMetricField.ricci i i x = 3 * C := by
    intro i
    rw [constCurv_ricci d hx C hR, d.toMetricField_val_diag]
    have hi : d.diag i x ≠ 0 := d.diag_ne_zero x hx i
    field_simp [hi]
  simp_rw [hterm]
  rw [Fin.sum_univ_four]
  ring

private lemma constCurv_einstein (d : DiagonalMetric 4) {x : Fin 4 → ℝ} (hx : x ∈ d.domain)
    (C : ℝ)
    (hR : ∀ α β μ ν : Fin 4,
      d.toMetricField.riemannLower α β μ ν x =
        C * (d.toMetricField.val x α μ * d.toMetricField.val x β ν -
             d.toMetricField.val x α ν * d.toMetricField.val x β μ))
    (μ ν : Fin 4) :
    d.toMetricField.einstein μ ν x + 3 * C * d.toMetricField.val x μ ν = 0 := by
  unfold MetricField.einstein
  rw [constCurv_ricci d hx C hR, constCurv_scalarCurvature d hx C hR]
  ring

private lemma constCurv_kretschmann (d : DiagonalMetric 4) {x : Fin 4 → ℝ} (hx : x ∈ d.domain)
    (C : ℝ)
    (hR : ∀ α β μ ν : Fin 4,
      d.toMetricField.riemannLower α β μ ν x =
        C * (d.toMetricField.val x α μ * d.toMetricField.val x β ν -
             d.toMetricField.val x α ν * d.toMetricField.val x β μ)) :
    d.toMetricField.kretschmann x = 24 * C ^ 2 := by
  rw [d.kretschmann_diag hx]
  have hinner : ∀ ρ σ : Fin 4,
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        d.diag ρ x * (d.diag σ x)⁻¹ * (d.diag μ x)⁻¹ * (d.diag ν x)⁻¹ *
          d.toMetricField.riemann ρ σ μ ν x ^ 2) =
      if ρ = σ then 0 else 2 * C ^ 2 := by
    intro ρ σ
    have hdρ : d.diag ρ x ≠ 0 := d.diag_ne_zero x hx ρ
    have hdσ : d.diag σ x ≠ 0 := d.diag_ne_zero x hx σ
    by_cases hρσ : ρ = σ
    · subst hρσ
      simp only [↓reduceIte]
      refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
      rw [constCurv_riemann d hx C hR, d.toMetricField_val_apply, d.toMetricField_val_apply]
      split_ifs <;> ring
    · simp only [hρσ, ↓reduceIte]
      have hμ : ∀ μ : Fin 4,
          (∑ ν : Fin 4,
            d.diag ρ x * (d.diag σ x)⁻¹ * (d.diag μ x)⁻¹ * (d.diag ν x)⁻¹ *
              d.toMetricField.riemann ρ σ μ ν x ^ 2) =
          if μ = ρ then C ^ 2 else if μ = σ then C ^ 2 else 0 := by
        intro μ
        by_cases hμρ : μ = ρ
        · subst μ
          simp only [↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ)]
          have hrest : ∑ ν ∈ (Finset.univ : Finset (Fin 4)).erase σ,
              d.diag ρ x * (d.diag σ x)⁻¹ * (d.diag ρ x)⁻¹ * (d.diag ν x)⁻¹ *
                d.toMetricField.riemann ρ σ ρ ν x ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun ν hν => ?_
            have hνσ : ν ≠ σ := (Finset.mem_erase.mp hν).1
            rw [constCurv_riemann d hx C hR, d.toMetricField_val_apply, d.toMetricField_val_apply]
            simp only [↓reduceIte, Ne.symm hνσ, Ne.symm hρσ]
            split_ifs <;> ring
          rw [hrest, add_zero, constCurv_riemann d hx C hR,
              d.toMetricField_val_apply, d.toMetricField_val_apply]
          simp only [↓reduceIte, hρσ, Ne.symm hρσ]
          field_simp [hdρ, hdσ]
          ring
        · simp only [hμρ, ↓reduceIte]
          by_cases hμσ : μ = σ
          · subst μ
            simp only [↓reduceIte]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ρ)]
            have hrest : ∑ ν ∈ (Finset.univ : Finset (Fin 4)).erase ρ,
                d.diag ρ x * (d.diag σ x)⁻¹ * (d.diag σ x)⁻¹ * (d.diag ν x)⁻¹ *
                  d.toMetricField.riemann ρ σ σ ν x ^ 2 = 0 := by
              refine Finset.sum_eq_zero fun ν hν => ?_
              have hνρ : ν ≠ ρ := (Finset.mem_erase.mp hν).1
              rw [constCurv_riemann d hx C hR, d.toMetricField_val_apply, d.toMetricField_val_apply]
              simp only [hρσ, Ne.symm hνρ, ↓reduceIte]
              ring
            rw [hrest, add_zero, constCurv_riemann d hx C hR,
                d.toMetricField_val_apply, d.toMetricField_val_apply]
            simp only [hρσ, Ne.symm hρσ, ↓reduceIte]
            field_simp [hdρ, hdσ]
            ring
          · simp only [hμσ, ↓reduceIte]
            refine Finset.sum_eq_zero fun ν _ => ?_
            rw [constCurv_riemann d hx C hR, d.toMetricField_val_apply, d.toMetricField_val_apply]
            simp only [Ne.symm hμρ, Ne.symm hμσ, ↓reduceIte]
            split_ifs <;> ring
      simp_rw [hμ]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ρ),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hρσ, Finset.mem_univ σ⟩)]
      have hrest : ∑ μ ∈ ((Finset.univ : Finset (Fin 4)).erase ρ).erase σ,
          (if μ = ρ then C ^ 2 else if μ = σ then C ^ 2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun μ hμ => ?_
        have h1 : μ ≠ σ := (Finset.mem_erase.mp hμ).1
        have h2 : μ ≠ ρ := (Finset.mem_erase.mp (Finset.mem_erase.mp hμ).2).1
        simp [h1, h2]
      rw [hrest, add_zero]
      simp only [Ne.symm hρσ, ↓reduceIte]
      ring
  simp_rw [hinner]
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, ↓reduceIte,
    show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
    show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
    show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide]
  ring

end ConstantCurvatureHelpers

/-! ## de Sitter spacetime -/

section DeSitter

/-- The 4D de Sitter metric in flat slicing `g = diag(-1, exp(2 H t), exp(2 H t), exp(2 H t))`
on `Set.univ`, packaged as a `DiagonalMetric 4`. -/
noncomputable def deSitterDiag (H : ℝ) : DiagonalMetric 4 where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  diag := fun i x => if i = 0 then -1 else Real.exp (2 * H * x 0)
  diag_ne_zero x _ i := by
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi, Real.exp_ne_zero]

/-- The 4D de Sitter spacetime metric in flat slicing as a `MetricField 4`. -/
noncomputable def deSitter (H : ℝ) : MetricField 4 :=
  (deSitterDiag H).toMetricField

/-- The domain of `deSitter H` is `Set.univ`. -/
@[simp]
theorem deSitter_domain (H : ℝ) : (deSitter H).domain = Set.univ := rfl

/-- The time-time diagonal entry of `deSitterDiag H` is `-1`. -/
@[simp]
theorem deSitterDiag_diag_zero (H : ℝ) (x : Fin 4 → ℝ) :
    (deSitterDiag H).diag 0 x = -1 := rfl

/-- The spatial diagonal entries of `deSitterDiag H` (`i ≠ 0`) are `exp(2 H t)`. -/
@[simp]
theorem deSitterDiag_diag_spatial (H : ℝ) {i : Fin 4} (hi : i ≠ 0) (x : Fin 4 → ℝ) :
    (deSitterDiag H).diag i x = Real.exp (2 * H * x 0) := by
  simp [deSitterDiag, hi]

/-- de Sitter spacetime is `C^k` for every smoothness order `k : WithTop ℕ∞`. -/
theorem deSitter_isSmooth (H : ℝ) (k : WithTop ℕ∞) : (deSitter H).IsSmooth k := by
  rw [deSitter, DiagonalMetric.toMetricField_isSmooth]
  intro i
  by_cases hi : i = 0
  · subst hi
    exact contDiffOn_const
  · have heq : (deSitterDiag H).diag i = fun x : Fin 4 → ℝ => Real.exp (2 * H * x 0) := by
      ext x
      exact deSitterDiag_diag_spatial H hi x
    rw [heq]
    exact Real.contDiff_exp.contDiffOn.comp
      (contDiffOn_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).contDiffOn)
      (fun _ _ => Set.mem_univ _)

private lemma deSitter_hasDerivAt_exp (H t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (2 * H * s)) (2 * H * Real.exp (2 * H * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * H * s) (2 * H) t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul (2 * H)
  convert h1.exp using 1
  ring

private lemma deSitter_partialDeriv_diag_zero (H : ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ ((deSitterDiag H).diag 0) x = 0 :=
  partialDeriv_const μ (-1) x

private lemma deSitter_partialDeriv_diag_spatial (H : ℝ) {i : Fin 4} (hi : i ≠ 0) (μ : Fin 4)
    (x : Fin 4 → ℝ) :
    partialDeriv μ ((deSitterDiag H).diag i) x =
      if (0 : Fin 4) = μ then 2 * H * Real.exp (2 * H * x 0) else 0 := by
  have heq : (deSitterDiag H).diag i = fun y : Fin 4 → ℝ => Real.exp (2 * H * y 0) := by
    ext y
    exact deSitterDiag_diag_spatial H hi y
  have hφ := deSitter_hasDerivAt_exp H (x 0)
  rw [heq, partialDeriv_comp_coord (φ := fun s => Real.exp (2 * H * s)) μ 0 hφ.differentiableAt,
      hφ.deriv]

/-- Nonzero Christoffel symbols `Γ^0_{ii} = H exp(2 H t)` (`i ≠ 0`) of de Sitter spacetime. -/
theorem deSitter_christoffel_0ii (H : ℝ) {i : Fin 4} (hi : i ≠ 0) (x : Fin 4 → ℝ) :
    (deSitter H).christoffel 0 i i x = H * Real.exp (2 * H * x 0) := by
  rw [deSitter, DiagonalMetric.christoffel_diag_lower_eq _ (Set.mem_univ x) (Ne.symm hi),
      deSitterDiag_diag_zero, deSitter_partialDeriv_diag_spatial H hi]
  simp only [↓reduceIte]
  ring

/-- Nonzero Christoffel symbols `Γ^i_{0i} = H` (`i ≠ 0`) of de Sitter spacetime. -/
theorem deSitter_christoffel_i0i (H : ℝ) {i : Fin 4} (hi : i ≠ 0) (x : Fin 4 → ℝ) :
    (deSitter H).christoffel i 0 i x = H := by
  rw [deSitter, DiagonalMetric.christoffel_diag_second_eq _ (Set.mem_univ x) hi,
      deSitterDiag_diag_spatial H hi, deSitter_partialDeriv_diag_spatial H hi]
  simp only [↓reduceIte]
  have hexp : Real.exp (2 * H * x 0) ≠ 0 := Real.exp_ne_zero _
  field_simp [hexp]

/-- Nonzero Christoffel symbols `Γ^i_{i0} = H` (`i ≠ 0`) of de Sitter spacetime. -/
theorem deSitter_christoffel_ii0 (H : ℝ) {i : Fin 4} (hi : i ≠ 0) (x : Fin 4 → ℝ) :
    (deSitter H).christoffel i i 0 x = H := by
  rw [(deSitter H).christoffel_symm (Set.mem_univ x), deSitter_christoffel_i0i H hi]

/-- Vanishing Christoffel symbols `Γ^0_{0μ} = 0` of de Sitter spacetime. -/
theorem deSitter_christoffel_00_eq_zero (H : ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    (deSitter H).christoffel 0 0 μ x = 0 := by
  by_cases hμ : μ = 0
  · subst hμ
    rw [deSitter, DiagonalMetric.christoffel_diag_eq _ (Set.mem_univ x) 0,
        deSitter_partialDeriv_diag_zero]
    ring
  · rw [deSitter, DiagonalMetric.christoffel_diag_first_eq _ (Set.mem_univ x) (Ne.symm hμ),
        deSitter_partialDeriv_diag_zero]
    ring

/-- Vanishing Christoffel symbols `Γ^i_{ij} = 0` for `j ≠ 0` of de Sitter spacetime. -/
theorem deSitter_christoffel_iij_eq_zero (H : ℝ) (i : Fin 4) {j : Fin 4} (hj : j ≠ 0)
    (x : Fin 4 → ℝ) :
    (deSitter H).christoffel i i j x = 0 := by
  by_cases hi0 : i = 0
  · subst hi0; exact deSitter_christoffel_00_eq_zero H j x
  · by_cases hij : i = j
    · subst hij
      rw [deSitter, DiagonalMetric.christoffel_diag_eq _ (Set.mem_univ x) i,
          deSitter_partialDeriv_diag_spatial H hi0]
      simp only [Ne.symm hi0, ↓reduceIte]
      ring
    · rw [deSitter, DiagonalMetric.christoffel_diag_first_eq _ (Set.mem_univ x) hij,
          deSitter_partialDeriv_diag_spatial H hi0]
      simp only [Ne.symm hj, ↓reduceIte]
      ring

/-- Vanishing Christoffel symbols `Γ^i_{jj} = 0` for `i ≠ 0` of de Sitter spacetime. -/
theorem deSitter_christoffel_ijj_eq_zero (H : ℝ) {i : Fin 4} (hi : i ≠ 0) (j : Fin 4)
    (x : Fin 4 → ℝ) :
    (deSitter H).christoffel i j j x = 0 := by
  by_cases hij : i = j
  · subst hij; exact deSitter_christoffel_iij_eq_zero H i hi x
  · rw [deSitter, DiagonalMetric.christoffel_diag_lower_eq _ (Set.mem_univ x) hij]
    by_cases hj0 : j = 0
    · subst hj0
      rw [deSitter_partialDeriv_diag_zero]
      ring
    · rw [deSitter_partialDeriv_diag_spatial H hj0]
      simp only [Ne.symm hi, ↓reduceIte]
      ring

/-- Vanishing of all pairwise-distinct Christoffel symbols `Γ^i_{jk} = 0` of de Sitter spacetime. -/
theorem deSitter_christoffel_all_ne (H : ℝ) {i j k : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : Fin 4 → ℝ) :
    (deSitter H).christoffel i j k x = 0 :=
  (deSitterDiag H).christoffel_diag_all_ne (Set.mem_univ x) hij hik hjk

private lemma deSitter_riemann_pair (H : ℝ) {i j : Fin 4} (hij : i ≠ j) (x : Fin 4 → ℝ) :
    (deSitter H).riemann i j i j x = H ^ 2 * (deSitterDiag H).diag j x := by
  rw [deSitter, DiagonalMetric.riemann_diag_pair _ (Set.mem_univ x) hij]
  change partialDeriv i ((deSitter H).christoffel i j j) x -
      partialDeriv j ((deSitter H).christoffel i i j) x +
      (∑ lam : Fin 4,
        (deSitter H).christoffel i i lam x * (deSitter H).christoffel lam j j x) -
      ((deSitter H).christoffel i i j x ^ 2 +
       (deSitter H).christoffel i j j x * (deSitter H).christoffel j i j x) = _
  by_cases hi0 : i = 0
  · subst hi0
    have hj0 : j ≠ 0 := Ne.symm hij
    have hd1 : partialDeriv 0 ((deSitter H).christoffel 0 j j) x =
        2 * H ^ 2 * Real.exp (2 * H * x 0) := by
      have hfun : (deSitter H).christoffel 0 j j = fun y : Fin 4 → ℝ =>
          H * Real.exp (2 * H * y 0) := by
        ext y; exact deSitter_christoffel_0ii H hj0 y
      have hφ : HasDerivAt (fun s : ℝ => H * Real.exp (2 * H * s))
          (2 * H ^ 2 * Real.exp (2 * H * x 0)) (x 0) := by
        convert (deSitter_hasDerivAt_exp H (x 0)).const_mul H using 1
        ring
      rw [hfun, partialDeriv_comp_coord (φ := fun s => H * Real.exp (2 * H * s)) 0 0
            hφ.differentiableAt, hφ.deriv]
      simp
    have hd2 : partialDeriv j ((deSitter H).christoffel 0 0 j) x = 0 := by
      have hfun : (deSitter H).christoffel 0 0 j = fun _ => (0 : ℝ) := by
        ext y; exact deSitter_christoffel_00_eq_zero H j y
      rw [hfun]; exact partialDeriv_const j 0 x
    have hsum : ∑ lam : Fin 4,
        (deSitter H).christoffel 0 0 lam x * (deSitter H).christoffel lam j j x = 0 := by
      refine Finset.sum_eq_zero fun lam _ => ?_
      rw [deSitter_christoffel_00_eq_zero, zero_mul]
    rw [hd1, hd2, hsum, deSitter_christoffel_00_eq_zero, deSitter_christoffel_0ii H hj0,
        deSitter_christoffel_i0i H hj0, deSitterDiag_diag_spatial H hj0]
    ring
  · have hd1 : partialDeriv i ((deSitter H).christoffel i j j) x = 0 := by
      have hfun : (deSitter H).christoffel i j j = fun _ => (0 : ℝ) := by
        ext y; exact deSitter_christoffel_ijj_eq_zero H hi0 j y
      rw [hfun]; exact partialDeriv_const i 0 x
    by_cases hj0 : j = 0
    · subst hj0
      have hd2 : partialDeriv 0 ((deSitter H).christoffel i i 0) x = 0 := by
        have hfun : (deSitter H).christoffel i i 0 = fun _ => H := by
          ext y; exact deSitter_christoffel_ii0 H hi0 y
        rw [hfun]; exact partialDeriv_const 0 H x
      have hsum : ∑ lam : Fin 4,
          (deSitter H).christoffel i i lam x * (deSitter H).christoffel lam 0 0 x = 0 := by
        refine Finset.sum_eq_zero fun lam _ => ?_
        by_cases hlam : lam = 0
        · subst hlam; rw [deSitter_christoffel_00_eq_zero, mul_zero]
        · rw [deSitter_christoffel_ijj_eq_zero H hlam 0, mul_zero]
      rw [hd1, hd2, hsum, deSitter_christoffel_ii0 H hi0, deSitter_christoffel_ijj_eq_zero H hi0 0,
          deSitterDiag_diag_zero]
      ring
    · have hd2 : partialDeriv j ((deSitter H).christoffel i i j) x = 0 := by
        have hfun : (deSitter H).christoffel i i j = fun _ => (0 : ℝ) := by
          ext y; exact deSitter_christoffel_iij_eq_zero H i hj0 y
        rw [hfun]; exact partialDeriv_const j 0 x
      have hsum : ∑ lam : Fin 4,
          (deSitter H).christoffel i i lam x * (deSitter H).christoffel lam j j x =
          H ^ 2 * Real.exp (2 * H * x 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 4))]
        have hrest : ∑ lam ∈ (Finset.univ : Finset (Fin 4)).erase 0,
            (deSitter H).christoffel i i lam x * (deSitter H).christoffel lam j j x = 0 := by
          refine Finset.sum_eq_zero fun lam hlam => ?_
          have hlam0 : lam ≠ 0 := (Finset.mem_erase.mp hlam).1
          rw [deSitter_christoffel_iij_eq_zero H i hlam0, zero_mul]
        rw [hrest, add_zero, deSitter_christoffel_ii0 H hi0, deSitter_christoffel_0ii H hj0]
        ring
      rw [hd1, hd2, hsum, deSitter_christoffel_iij_eq_zero H i hj0,
          deSitter_christoffel_ijj_eq_zero H hi0 j, deSitterDiag_diag_spatial H hj0]
      ring

private lemma deSitter_riemann_three_distinct (H : ℝ) {i j l : Fin 4}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (x : Fin 4 → ℝ) :
    (deSitter H).riemann i j i l x = 0 := by
  rw [deSitter, riemann_diag_three_distinct (deSitterDiag H) (Set.mem_univ x) hij hil hjl]
  change -partialDeriv l ((deSitter H).christoffel i i j) x +
    (deSitter H).christoffel i i l x * (deSitter H).christoffel l l j x +
    (deSitter H).christoffel i i j x * (deSitter H).christoffel j l j x -
    (deSitter H).christoffel i i l x * (deSitter H).christoffel i i j x = 0
  have hd : partialDeriv l ((deSitter H).christoffel i i j) x = 0 := by
    by_cases hj0 : j = 0
    · subst hj0
      have hfun : (deSitter H).christoffel i i 0 = fun _ => H := by
        ext y; exact deSitter_christoffel_ii0 H hij y
      rw [hfun]; exact partialDeriv_const l H x
    · have hfun : (deSitter H).christoffel i i j = fun _ => (0 : ℝ) := by
        ext y; exact deSitter_christoffel_iij_eq_zero H i hj0 y
      rw [hfun]; exact partialDeriv_const l 0 x
  rw [hd, neg_zero, zero_add]
  by_cases hj0 : j = 0
  · subst hj0
    rw [deSitter_christoffel_iij_eq_zero H i (Ne.symm hjl),
        (deSitter H).christoffel_symm (Set.mem_univ x) 0 l 0,
        deSitter_christoffel_00_eq_zero]
    ring
  · by_cases hl0 : l = 0
    · subst hl0
      rw [deSitter_christoffel_00_eq_zero, deSitter_christoffel_iij_eq_zero H i hj0]
      ring
    · rw [deSitter_christoffel_iij_eq_zero H i hl0, deSitter_christoffel_iij_eq_zero H i hj0]
      ring

/-- Constant-curvature Riemann identity for de Sitter spacetime:
`R_{αβμν} = H² (g_{αμ} g_{βν} - g_{αν} g_{βμ})`. -/
theorem deSitter_riemannLower (H : ℝ) (α β μ ν : Fin 4) (x : Fin 4 → ℝ) :
    (deSitter H).riemannLower α β μ ν x =
      H ^ 2 * ((deSitter H).val x α μ * (deSitter H).val x β ν -
               (deSitter H).val x α ν * (deSitter H).val x β μ) :=
  constCurv_riemannLower_of_diag (deSitterDiag H) (Set.mem_univ x) (deSitter_isSmooth H 2) (H ^ 2)
    (fun h => deSitter_riemann_pair H h x)
    (fun h1 h2 h3 => deSitter_riemann_three_distinct H h1 h2 h3 x)
    α β μ ν

/-- The Ricci tensor of de Sitter spacetime: `R_{μν} = 3 H² g_{μν}`. -/
theorem deSitter_ricci (H : ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    (deSitter H).ricci μ ν x = 3 * H ^ 2 * (deSitter H).val x μ ν :=
  constCurv_ricci (deSitterDiag H) (Set.mem_univ x) (H ^ 2)
    (fun α β γ δ => deSitter_riemannLower H α β γ δ x) μ ν

/-- The Ricci scalar curvature of de Sitter spacetime: `R = 12 H²`. -/
theorem deSitter_scalarCurvature (H : ℝ) (x : Fin 4 → ℝ) :
    (deSitter H).scalarCurvature x = 12 * H ^ 2 :=
  constCurv_scalarCurvature (deSitterDiag H) (Set.mem_univ x) (H ^ 2)
    (fun α β γ δ => deSitter_riemannLower H α β γ δ x)

/-- Vacuum Einstein field equations with cosmological constant `Λ = 3 H²` for de Sitter spacetime:
`G_{μν} + 3 H² g_{μν} = 0`. -/
theorem deSitter_einstein (H : ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    (deSitter H).einstein μ ν x + 3 * H ^ 2 * (deSitter H).val x μ ν = 0 :=
  constCurv_einstein (deSitterDiag H) (Set.mem_univ x) (H ^ 2)
    (fun α β γ δ => deSitter_riemannLower H α β γ δ x) μ ν

/-- The Kretschmann scalar invariant of de Sitter spacetime: `K = 24 H⁴`. -/
theorem deSitter_kretschmann (H : ℝ) (x : Fin 4 → ℝ) :
    (deSitter H).kretschmann x = 24 * H ^ 4 := by
  have h := constCurv_kretschmann (deSitterDiag H) (Set.mem_univ x) (H ^ 2)
    (fun α β γ δ => deSitter_riemannLower H α β γ δ x)
  rw [show (deSitter H).kretschmann x = (deSitterDiag H).toMetricField.kretschmann x from rfl, h]
  ring

end DeSitter

/-! ## anti-de Sitter spacetime -/

section AntiDeSitter

/-- The open Poincaré-patch coordinate domain `{x : Fin 4 → ℝ | 0 < x 3}` for anti-de Sitter
spacetime. -/
def antiDeSitterDomain : Set (Fin 4 → ℝ) :=
  {x : Fin 4 → ℝ | 0 < x 3}

/-- `antiDeSitterDomain` is open in `Fin 4 → ℝ`. -/
theorem isOpen_antiDeSitterDomain : IsOpen antiDeSitterDomain :=
  isOpen_lt continuous_const (continuous_apply 3)

/-- The 4D anti-de Sitter metric in the Poincaré patch
`g = diag(-(L/z)², (L/z)², (L/z)², (L/z)²)` (`z = x 3 > 0`), packaged as a `DiagonalMetric 4`. -/
noncomputable def antiDeSitterDiag (L : ℝ) (hL : L ≠ 0) : DiagonalMetric 4 where
  domain := antiDeSitterDomain
  isOpen_domain := isOpen_antiDeSitterDomain
  diag := fun i x => if i = 0 then -((L / x 3) ^ 2) else (L / x 3) ^ 2
  diag_ne_zero x hx i := by
    have hz : x 3 ≠ 0 := ne_of_gt hx
    have hsq : (L / x 3) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero hL hz)
    by_cases hi : i = 0
    · simp [hi, hsq]
    · simp [hi, hsq]

/-- The 4D anti-de Sitter spacetime metric in the Poincaré patch as a `MetricField 4`. -/
noncomputable def antiDeSitter (L : ℝ) (hL : L ≠ 0) : MetricField 4 :=
  (antiDeSitterDiag L hL).toMetricField

/-- The domain of `antiDeSitter L hL` is `antiDeSitterDomain`. -/
@[simp]
theorem antiDeSitter_domain (L : ℝ) (hL : L ≠ 0) :
    (antiDeSitter L hL).domain = antiDeSitterDomain := rfl

/-- The time-time diagonal entry of `antiDeSitterDiag L hL` is `-(L / z)²`. -/
@[simp]
theorem antiDeSitterDiag_diag_zero (L : ℝ) (hL : L ≠ 0) (x : Fin 4 → ℝ) :
    (antiDeSitterDiag L hL).diag 0 x = -((L / x 3) ^ 2) := rfl

/-- The spatial diagonal entries of `antiDeSitterDiag L hL` (`i ≠ 0`) are `(L / z)²`. -/
@[simp]
theorem antiDeSitterDiag_diag_spatial (L : ℝ) (hL : L ≠ 0) {i : Fin 4} (hi : i ≠ 0)
    (x : Fin 4 → ℝ) :
    (antiDeSitterDiag L hL).diag i x = (L / x 3) ^ 2 := by
  simp [antiDeSitterDiag, hi]

/-- anti-de Sitter spacetime is `C^k` on `antiDeSitterDomain` for every smoothness order
`k : WithTop ℕ∞`. -/
theorem antiDeSitter_isSmooth (L : ℝ) (hL : L ≠ 0) (k : WithTop ℕ∞) :
    (antiDeSitter L hL).IsSmooth k := by
  rw [antiDeSitter, DiagonalMetric.toMetricField_isSmooth]
  have hz : ContDiffOn ℝ k (fun x : Fin 4 → ℝ => x 3) antiDeSitterDomain :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 3).contDiffOn
  have hsq : ContDiffOn ℝ k (fun x : Fin 4 → ℝ => (L / x 3) ^ 2) antiDeSitterDomain :=
    (contDiffOn_const.div hz (fun x hx => ne_of_gt hx)).pow 2
  intro i
  by_cases hi : i = 0
  · subst hi
    exact hsq.neg
  · have heq : (antiDeSitterDiag L hL).diag i = fun x : Fin 4 → ℝ => (L / x 3) ^ 2 := by
      ext x
      exact antiDeSitterDiag_diag_spatial L hL hi x
    rw [heq]
    exact hsq

private lemma antiDeSitter_hasDerivAt_inv (c z : ℝ) (hz : z ≠ 0) :
    HasDerivAt (fun s : ℝ => c / s) (-c / z ^ 2) z := by
  have hid : HasDerivAt (fun s : ℝ => s) 1 z := hasDerivAt_id z
  have h : HasDerivAt (fun s : ℝ => c * s⁻¹) (c * (-1 / z ^ 2)) z :=
    (hid.inv hz).const_mul c
  have heq : (fun s : ℝ => c / s) = fun s => c * s⁻¹ := by
    ext s; rw [div_eq_mul_inv]
  rw [heq]
  convert h using 1
  ring

private lemma antiDeSitter_hasDerivAt_sq (L z : ℝ) (hz : z ≠ 0) :
    HasDerivAt (fun s : ℝ => (L / s) ^ 2) (-(2 / z) * (L / z) ^ 2) z := by
  have h1 := antiDeSitter_hasDerivAt_inv L z hz
  have h2 := h1.pow 2
  convert h2 using 1
  norm_num
  field_simp [hz]

private lemma antiDeSitter_partialDeriv_diag (L : ℝ) (hL : L ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ antiDeSitterDomain) (i μ : Fin 4) :
    partialDeriv μ ((antiDeSitterDiag L hL).diag i) x =
      if (3 : Fin 4) = μ then -(2 / x 3) * (antiDeSitterDiag L hL).diag i x else 0 := by
  have hz : x 3 ≠ 0 := ne_of_gt hx
  have hφ := antiDeSitter_hasDerivAt_sq L (x 3) hz
  by_cases hi : i = 0
  · subst hi
    have hφneg : HasDerivAt (fun s : ℝ => -((L / s) ^ 2))
        (-(2 / x 3) * -((L / x 3) ^ 2)) (x 3) := by
      convert hφ.neg using 1
      ring
    have heq : (antiDeSitterDiag L hL).diag 0 = fun y : Fin 4 → ℝ => -((L / y 3) ^ 2) := rfl
    rw [heq, partialDeriv_comp_coord (φ := fun s => -((L / s) ^ 2)) μ 3 hφneg.differentiableAt,
        hφneg.deriv]
  · have heq : (antiDeSitterDiag L hL).diag i = fun y : Fin 4 → ℝ => (L / y 3) ^ 2 := by
      ext y
      exact antiDeSitterDiag_diag_spatial L hL hi y
    rw [heq, partialDeriv_comp_coord (φ := fun s => (L / s) ^ 2) μ 3 hφ.differentiableAt,
        hφ.deriv]

/-- Christoffel symbol `Γ^3_{33} = -1 / z` of anti-de Sitter spacetime. -/
theorem antiDeSitter_christoffel_333 (L : ℝ) (hL : L ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ antiDeSitterDomain) :
    (antiDeSitter L hL).christoffel 3 3 3 x = -(1 / x 3) := by
  rw [antiDeSitter, DiagonalMetric.christoffel_diag_eq _ hx 3,
      antiDeSitter_partialDeriv_diag L hL hx]
  have hd3 : (antiDeSitterDiag L hL).diag 3 x ≠ 0 := (antiDeSitterDiag L hL).diag_ne_zero x hx 3
  simp only [↓reduceIte]
  field_simp [hd3]

/-- Christoffel symbols `Γ^i_{i3} = -1 / z` (`i ≠ 3`) of anti-de Sitter spacetime. -/
theorem antiDeSitter_christoffel_ii3 (L : ℝ) (hL : L ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ antiDeSitterDomain) {i : Fin 4} (hi : i ≠ 3) :
    (antiDeSitter L hL).christoffel i i 3 x = -(1 / x 3) := by
  rw [antiDeSitter, DiagonalMetric.christoffel_diag_first_eq _ hx hi,
      antiDeSitter_partialDeriv_diag L hL hx]
  have hdi : (antiDeSitterDiag L hL).diag i x ≠ 0 := (antiDeSitterDiag L hL).diag_ne_zero x hx i
  simp only [↓reduceIte]
  field_simp [hdi]

/-- Christoffel symbols `Γ^i_{3i} = -1 / z` (`i ≠ 3`) of anti-de Sitter spacetime. -/
theorem antiDeSitter_christoffel_i3i (L : ℝ) (hL : L ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ antiDeSitterDomain) {i : Fin 4} (hi : i ≠ 3) :
    (antiDeSitter L hL).christoffel i 3 i x = -(1 / x 3) := by
  rw [(antiDeSitter L hL).christoffel_symm hx, antiDeSitter_christoffel_ii3 L hL hx hi]

/-- Christoffel symbol `Γ^3_{00} = -1 / z` of anti-de Sitter spacetime. -/
theorem antiDeSitter_christoffel_300 (L : ℝ) (hL : L ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ antiDeSitterDomain) :
    (antiDeSitter L hL).christoffel 3 0 0 x = -(1 / x 3) := by
  rw [antiDeSitter, DiagonalMetric.christoffel_diag_lower_eq _ hx (by decide : (3 : Fin 4) ≠ 0),
      antiDeSitter_partialDeriv_diag L hL hx,
      antiDeSitterDiag_diag_zero, antiDeSitterDiag_diag_spatial L hL (by decide : (3 : Fin 4) ≠ 0)]
  have hz : x 3 ≠ 0 := ne_of_gt hx
  have hsq : (L / x 3) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero hL hz)
  simp only [↓reduceIte]
  field_simp [hsq, hz]

/-- Christoffel symbols `Γ^3_{ii} = 1 / z` (`i ∈ {1, 2}`) of anti-de Sitter spacetime. -/
theorem antiDeSitter_christoffel_3ii (L : ℝ) (hL : L ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ antiDeSitterDomain) {i : Fin 4} (hi0 : i ≠ 0) (hi3 : i ≠ 3) :
    (antiDeSitter L hL).christoffel 3 i i x = 1 / x 3 := by
  rw [antiDeSitter, DiagonalMetric.christoffel_diag_lower_eq _ hx (Ne.symm hi3),
      antiDeSitter_partialDeriv_diag L hL hx,
      antiDeSitterDiag_diag_spatial L hL hi0,
      antiDeSitterDiag_diag_spatial L hL (by decide : (3 : Fin 4) ≠ 0)]
  have hz : x 3 ≠ 0 := ne_of_gt hx
  have hsq : (L / x 3) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero hL hz)
  simp only [↓reduceIte]
  field_simp [hsq, hz]

/-- Vanishing Christoffel symbols `Γ^i_{ij} = 0` for `j ≠ 3` of anti-de Sitter spacetime. -/
theorem antiDeSitter_christoffel_iij_eq_zero (L : ℝ) (hL : L ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ antiDeSitterDomain) (i : Fin 4) {j : Fin 4} (hj : j ≠ 3) :
    (antiDeSitter L hL).christoffel i i j x = 0 := by
  by_cases hij : i = j
  · subst hij
    rw [antiDeSitter, DiagonalMetric.christoffel_diag_eq _ hx i,
        antiDeSitter_partialDeriv_diag L hL hx]
    simp only [Ne.symm hj, ↓reduceIte]
    ring
  · rw [antiDeSitter, DiagonalMetric.christoffel_diag_first_eq _ hx hij,
        antiDeSitter_partialDeriv_diag L hL hx]
    simp only [Ne.symm hj, ↓reduceIte]
    ring

/-- Vanishing Christoffel symbols `Γ^i_{jj} = 0` for `i ≠ 3` of anti-de Sitter spacetime. -/
theorem antiDeSitter_christoffel_ijj_eq_zero (L : ℝ) (hL : L ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ antiDeSitterDomain) {i : Fin 4} (hi : i ≠ 3) (j : Fin 4) :
    (antiDeSitter L hL).christoffel i j j x = 0 := by
  by_cases hij : i = j
  · subst hij; exact antiDeSitter_christoffel_iij_eq_zero L hL hx i hi
  · rw [antiDeSitter, DiagonalMetric.christoffel_diag_lower_eq _ hx hij,
        antiDeSitter_partialDeriv_diag L hL hx]
    simp only [Ne.symm hi, ↓reduceIte]
    ring

/-- Vanishing of all pairwise-distinct Christoffel symbols `Γ^i_{jk} = 0` of anti-de Sitter
spacetime. -/
theorem antiDeSitter_christoffel_all_ne (L : ℝ) (hL : L ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ antiDeSitterDomain) {i j k : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (antiDeSitter L hL).christoffel i j k x = 0 :=
  (antiDeSitterDiag L hL).christoffel_diag_all_ne hx hij hik hjk

private lemma antiDeSitter_riemann_pair (L : ℝ) (hL : L ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ antiDeSitterDomain) {i j : Fin 4} (hij : i ≠ j) :
    (antiDeSitter L hL).riemann i j i j x = -(1 / L ^ 2) * (antiDeSitterDiag L hL).diag j x := by
  have hz : x 3 ≠ 0 := ne_of_gt hx
  rw [antiDeSitter, DiagonalMetric.riemann_diag_pair _ hx hij]
  change partialDeriv i ((antiDeSitter L hL).christoffel i j j) x -
      partialDeriv j ((antiDeSitter L hL).christoffel i i j) x +
      (∑ lam : Fin 4,
        (antiDeSitter L hL).christoffel i i lam x * (antiDeSitter L hL).christoffel lam j j x) -
      ((antiDeSitter L hL).christoffel i i j x ^ 2 +
       (antiDeSitter L hL).christoffel i j j x * (antiDeSitter L hL).christoffel j i j x) = _
  by_cases hi3 : i = 3
  · subst hi3
    have hj3 : j ≠ 3 := Ne.symm hij
    have hd2 : partialDeriv j ((antiDeSitter L hL).christoffel 3 3 j) x = 0 := by
      rw [partialDeriv_congr_on j isOpen_antiDeSitterDomain hx
        (fun y hy => antiDeSitter_christoffel_iij_eq_zero L hL hy 3 hj3)]
      exact partialDeriv_const j 0 x
    have hsum : ∑ lam : Fin 4,
        (antiDeSitter L hL).christoffel 3 3 lam x * (antiDeSitter L hL).christoffel lam j j x =
        -(1 / x 3) * (antiDeSitter L hL).christoffel 3 j j x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (3 : Fin 4))]
      have hrest : ∑ lam ∈ (Finset.univ : Finset (Fin 4)).erase 3,
          (antiDeSitter L hL).christoffel 3 3 lam x * (antiDeSitter L hL).christoffel lam j j x =
          0 := by
        refine Finset.sum_eq_zero fun lam hlam => ?_
        have hlam3 : lam ≠ 3 := (Finset.mem_erase.mp hlam).1
        rw [antiDeSitter_christoffel_iij_eq_zero L hL hx 3 hlam3, zero_mul]
      rw [hrest, add_zero, antiDeSitter_christoffel_333 L hL hx]
    by_cases hj0 : j = 0
    · subst hj0
      have hd1 : partialDeriv 3 ((antiDeSitter L hL).christoffel 3 0 0) x = 1 / (x 3) ^ 2 := by
        rw [partialDeriv_congr_on 3 isOpen_antiDeSitterDomain hx
          (fun y hy => antiDeSitter_christoffel_300 L hL hy)]
        have hφ := antiDeSitter_hasDerivAt_inv (-1) (x 3) hz
        have hfun : (fun y : Fin 4 → ℝ => -(1 / y 3)) = fun y => (-1 : ℝ) / y 3 := by
          ext y; ring
        rw [hfun, partialDeriv_comp_coord (φ := fun s => (-1 : ℝ) / s) 3 3 hφ.differentiableAt,
            hφ.deriv]
        simp [neg_neg]
      rw [hd1, hd2, hsum, antiDeSitter_christoffel_iij_eq_zero L hL hx 3 hj3,
          antiDeSitter_christoffel_300 L hL hx, antiDeSitter_christoffel_i3i L hL hx hj3,
          antiDeSitterDiag_diag_zero]
      field_simp [hL, hz]
      ring
    · have hd1 : partialDeriv 3 ((antiDeSitter L hL).christoffel 3 j j) x = -(1 / (x 3) ^ 2) := by
        rw [partialDeriv_congr_on 3 isOpen_antiDeSitterDomain hx
          (fun y hy => antiDeSitter_christoffel_3ii L hL hy hj0 hj3)]
        have hφ := antiDeSitter_hasDerivAt_inv 1 (x 3) hz
        rw [partialDeriv_comp_coord (φ := fun s => (1 : ℝ) / s) 3 3 hφ.differentiableAt, hφ.deriv]
        simp [neg_div]
      rw [hd1, hd2, hsum, antiDeSitter_christoffel_iij_eq_zero L hL hx 3 hj3,
          antiDeSitter_christoffel_3ii L hL hx hj0 hj3, antiDeSitter_christoffel_i3i L hL hx hj3,
          antiDeSitterDiag_diag_spatial L hL hj0]
      field_simp [hL, hz]
      ring
  · have hd1 : partialDeriv i ((antiDeSitter L hL).christoffel i j j) x = 0 := by
      rw [partialDeriv_congr_on i isOpen_antiDeSitterDomain hx
        (fun y hy => antiDeSitter_christoffel_ijj_eq_zero L hL hy hi3 j)]
      exact partialDeriv_const i 0 x
    by_cases hj3 : j = 3
    · subst hj3
      have hd2 : partialDeriv 3 ((antiDeSitter L hL).christoffel i i 3) x = 1 / (x 3) ^ 2 := by
        rw [partialDeriv_congr_on 3 isOpen_antiDeSitterDomain hx
          (fun y hy => antiDeSitter_christoffel_ii3 L hL hy hi3)]
        have hφ := antiDeSitter_hasDerivAt_inv (-1) (x 3) hz
        have hfun : (fun y : Fin 4 → ℝ => -(1 / y 3)) = fun y => (-1 : ℝ) / y 3 := by
          ext y; ring
        rw [hfun, partialDeriv_comp_coord (φ := fun s => (-1 : ℝ) / s) 3 3 hφ.differentiableAt,
            hφ.deriv]
        simp [neg_neg]
      have hsum : ∑ lam : Fin 4,
          (antiDeSitter L hL).christoffel i i lam x * (antiDeSitter L hL).christoffel lam 3 3 x =
          1 / (x 3) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (3 : Fin 4))]
        have hrest : ∑ lam ∈ (Finset.univ : Finset (Fin 4)).erase 3,
            (antiDeSitter L hL).christoffel i i lam x * (antiDeSitter L hL).christoffel lam 3 3 x =
            0 := by
          refine Finset.sum_eq_zero fun lam hlam => ?_
          have hlam3 : lam ≠ 3 := (Finset.mem_erase.mp hlam).1
          rw [antiDeSitter_christoffel_iij_eq_zero L hL hx i hlam3, zero_mul]
        rw [hrest, add_zero, antiDeSitter_christoffel_ii3 L hL hx hi3,
            antiDeSitter_christoffel_333 L hL hx]
        ring
      rw [hd1, hd2, hsum, antiDeSitter_christoffel_ii3 L hL hx hi3,
          antiDeSitter_christoffel_ijj_eq_zero L hL hx hi3 3,
          antiDeSitterDiag_diag_spatial L hL (by decide : (3 : Fin 4) ≠ 0)]
      field_simp [hL, hz]
      ring
    · have hd2 : partialDeriv j ((antiDeSitter L hL).christoffel i i j) x = 0 := by
        rw [partialDeriv_congr_on j isOpen_antiDeSitterDomain hx
          (fun y hy => antiDeSitter_christoffel_iij_eq_zero L hL hy i hj3)]
        exact partialDeriv_const j 0 x
      have hsum : ∑ lam : Fin 4,
          (antiDeSitter L hL).christoffel i i lam x * (antiDeSitter L hL).christoffel lam j j x =
          -(1 / x 3) * (antiDeSitter L hL).christoffel 3 j j x := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (3 : Fin 4))]
        have hrest : ∑ lam ∈ (Finset.univ : Finset (Fin 4)).erase 3,
            (antiDeSitter L hL).christoffel i i lam x * (antiDeSitter L hL).christoffel lam j j x =
            0 := by
          refine Finset.sum_eq_zero fun lam hlam => ?_
          have hlam3 : lam ≠ 3 := (Finset.mem_erase.mp hlam).1
          rw [antiDeSitter_christoffel_iij_eq_zero L hL hx i hlam3, zero_mul]
        rw [hrest, add_zero, antiDeSitter_christoffel_ii3 L hL hx hi3]
      rw [hd1, hd2, hsum, antiDeSitter_christoffel_iij_eq_zero L hL hx i hj3,
          antiDeSitter_christoffel_ijj_eq_zero L hL hx hi3 j]
      by_cases hj0 : j = 0
      · subst hj0
        rw [antiDeSitter_christoffel_300 L hL hx, antiDeSitterDiag_diag_zero]
        field_simp [hL, hz]
        ring
      · rw [antiDeSitter_christoffel_3ii L hL hx hj0 hj3, antiDeSitterDiag_diag_spatial L hL hj0]
        field_simp [hL, hz]
        ring

private lemma antiDeSitter_riemann_three_distinct (L : ℝ) (hL : L ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ antiDeSitterDomain) {i j l : Fin 4}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    (antiDeSitter L hL).riemann i j i l x = 0 := by
  have hz : x 3 ≠ 0 := ne_of_gt hx
  rw [antiDeSitter, riemann_diag_three_distinct (antiDeSitterDiag L hL) hx hij hil hjl]
  change -partialDeriv l ((antiDeSitter L hL).christoffel i i j) x +
    (antiDeSitter L hL).christoffel i i l x * (antiDeSitter L hL).christoffel l l j x +
    (antiDeSitter L hL).christoffel i i j x * (antiDeSitter L hL).christoffel j l j x -
    (antiDeSitter L hL).christoffel i i l x * (antiDeSitter L hL).christoffel i i j x = 0
  have hd : partialDeriv l ((antiDeSitter L hL).christoffel i i j) x = 0 := by
    by_cases hj3 : j = 3
    · subst hj3
      rw [partialDeriv_congr_on l isOpen_antiDeSitterDomain hx
        (fun y hy => antiDeSitter_christoffel_ii3 L hL hy hij)]
      have hφ := antiDeSitter_hasDerivAt_inv (-1) (x 3) hz
      have hfun : (fun y : Fin 4 → ℝ => -(1 / y 3)) = fun y => (-1 : ℝ) / y 3 := by
        ext y; ring
      rw [hfun, partialDeriv_comp_coord (φ := fun s => (-1 : ℝ) / s) l 3 hφ.differentiableAt]
      simp [hjl]
    · rw [partialDeriv_congr_on l isOpen_antiDeSitterDomain hx
        (fun y hy => antiDeSitter_christoffel_iij_eq_zero L hL hy i hj3)]
      exact partialDeriv_const l 0 x
  rw [hd, neg_zero, zero_add]
  by_cases hj3 : j = 3
  · subst hj3
    rw [antiDeSitter_christoffel_iij_eq_zero L hL hx i (Ne.symm hjl),
        (antiDeSitter L hL).christoffel_symm hx 3 l 3,
        antiDeSitter_christoffel_iij_eq_zero L hL hx 3 (Ne.symm hjl)]
    ring
  · by_cases hl3 : l = 3
    · subst hl3
      rw [antiDeSitter_christoffel_iij_eq_zero L hL hx 3 hj3,
          antiDeSitter_christoffel_iij_eq_zero L hL hx i hj3]
      ring
    · rw [antiDeSitter_christoffel_iij_eq_zero L hL hx i hl3,
          antiDeSitter_christoffel_iij_eq_zero L hL hx i hj3]
      ring

/-- Constant-curvature Riemann identity for anti-de Sitter spacetime:
`R_{αβμν} = -(1 / L²) (g_{αμ} g_{βν} - g_{αν} g_{βμ})`. -/
theorem antiDeSitter_riemannLower (L : ℝ) (hL : L ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ antiDeSitterDomain) (α β μ ν : Fin 4) :
    (antiDeSitter L hL).riemannLower α β μ ν x =
      -(1 / L ^ 2) * ((antiDeSitter L hL).val x α μ * (antiDeSitter L hL).val x β ν -
                      (antiDeSitter L hL).val x α ν * (antiDeSitter L hL).val x β μ) :=
  constCurv_riemannLower_of_diag (antiDeSitterDiag L hL) hx (antiDeSitter_isSmooth L hL 2)
    (-(1 / L ^ 2))
    (fun h => antiDeSitter_riemann_pair L hL hx h)
    (fun h1 h2 h3 => antiDeSitter_riemann_three_distinct L hL hx h1 h2 h3)
    α β μ ν

/-- The Ricci tensor of anti-de Sitter spacetime: `R_{μν} = -(3 / L²) g_{μν}`. -/
theorem antiDeSitter_ricci (L : ℝ) (hL : L ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ antiDeSitterDomain) (μ ν : Fin 4) :
    (antiDeSitter L hL).ricci μ ν x = -(3 / L ^ 2) * (antiDeSitter L hL).val x μ ν := by
  have h := constCurv_ricci (antiDeSitterDiag L hL) hx (-(1 / L ^ 2))
    (fun α β γ δ => antiDeSitter_riemannLower L hL hx α β γ δ) μ ν
  change (antiDeSitterDiag L hL).toMetricField.ricci μ ν x =
    -(3 / L ^ 2) * (antiDeSitterDiag L hL).toMetricField.val x μ ν
  rw [h]
  ring

/-- The Ricci scalar curvature of anti-de Sitter spacetime: `R = -12 / L²`. -/
theorem antiDeSitter_scalarCurvature (L : ℝ) (hL : L ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ antiDeSitterDomain) :
    (antiDeSitter L hL).scalarCurvature x = -12 / L ^ 2 := by
  have h := constCurv_scalarCurvature (antiDeSitterDiag L hL) hx (-(1 / L ^ 2))
    (fun α β γ δ => antiDeSitter_riemannLower L hL hx α β γ δ)
  change (antiDeSitterDiag L hL).toMetricField.scalarCurvature x = -12 / L ^ 2
  rw [h]
  ring

/-- Vacuum Einstein field equations with cosmological constant `Λ = -3 / L²` for anti-de Sitter
spacetime: `G_{μν} + (-(3 / L²)) g_{μν} = 0`. -/
theorem antiDeSitter_einstein (L : ℝ) (hL : L ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ antiDeSitterDomain) (μ ν : Fin 4) :
    (antiDeSitter L hL).einstein μ ν x + (-(3 / L ^ 2)) * (antiDeSitter L hL).val x μ ν = 0 := by
  have h := constCurv_einstein (antiDeSitterDiag L hL) hx (-(1 / L ^ 2))
    (fun α β γ δ => antiDeSitter_riemannLower L hL hx α β γ δ) μ ν
  change (antiDeSitterDiag L hL).toMetricField.einstein μ ν x +
    (-(3 / L ^ 2)) * (antiDeSitterDiag L hL).toMetricField.val x μ ν = 0
  have heq : 3 * -(1 / L ^ 2) = -(3 / L ^ 2) := by ring
  simpa only [heq] using h

/-- The Kretschmann scalar invariant of anti-de Sitter spacetime: `K = 24 / L⁴`. -/
theorem antiDeSitter_kretschmann (L : ℝ) (hL : L ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ antiDeSitterDomain) :
    (antiDeSitter L hL).kretschmann x = 24 / L ^ 4 := by
  have h := constCurv_kretschmann (antiDeSitterDiag L hL) hx (-(1 / L ^ 2))
    (fun α β γ δ => antiDeSitter_riemannLower L hL hx α β γ δ)
  change (antiDeSitterDiag L hL).toMetricField.kretschmann x = 24 / L ^ 4
  rw [h]
  ring

end AntiDeSitter

end PseudoRiemannian
