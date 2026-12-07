import PseudoRiemannian.Diagonal.Curvature
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Bianchi I and Kasner spacetimes

This file defines 4-dimensional Bianchi I anisotropic cosmological spacetimes (`bianchiI`) and
their vacuum power-law specialization, Kasner spacetime (`kasner`), and proves their curvature
formulas:

## Bianchi I spacetime (`bianchiIDiag`, `bianchiI`)
For `C^2` scale factors `a₁ a₂ a₃ : ℝ → ℝ` on
`bianchiIDomain a₁ a₂ a₃ = {x : Fin 4 → ℝ | a₁ (x 0) ≠ 0 ∧ a₂ (x 0) ≠ 0 ∧ a₃ (x 0) ≠ 0}`:
`g = diag(-1, a₁(t)², a₂(t)², a₃(t)²)`.
With directional Hubble rates `H_i = a_i' / a_i`:
* `bianchiI_isSmooth`: `g` is `C^2` on `bianchiIDomain a₁ a₂ a₃`.
* Christoffel symbols: `Γ^0_{ii} = a_i a_i'`, `Γ^i_{0i} = Γ^i_{i0} = a_i' / a_i` (`i ∈ {1, 2, 3}`),
  all others zero.
* Riemann tensor: `R^0_{i0i} = a_i a_i''`, `R^i_{0i0} = -a_i'' / a_i`,
  `R^i_{jij} = (a_i' / a_i) (a_j' / a_j) a_j²` (`i, j ∈ {1, 2, 3}`, `i ≠ j`), all others zero.
* Ricci tensor: `R_{00} = -(a₁''/a₁ + a₂''/a₂ + a₃''/a₃)`,
  `R_{ii} = (a_i''/a_i + H_i (H_j + H_k)) a_i²`, off-diagonal `0`.
* Scalar curvature: `R = 2 (a₁''/a₁ + a₂''/a₂ + a₃''/a₃ + H₁ H₂ + H₁ H₃ + H₂ H₃)`.
* Einstein tensor: `G_{00} = H₁ H₂ + H₁ H₃ + H₂ H₃`,
  `G_{ii} = -(a_j''/a_j + a_k''/a_k + H_j H_k) a_i²`, off-diagonal `0`.
* Kretschmann scalar:
  `K = 4 ((a₁''/a₁)² + (a₂''/a₂)² + (a₃''/a₃)² + (H₁ H₂)² + (H₁ H₃)² + (H₂ H₃)²)`.

## Kasner spacetime (`kasnerDiag`, `kasner`)
For Kasner exponents `p₁ p₂ p₃ : ℝ` on `kasnerDomain = {x : Fin 4 → ℝ | 0 < x 0}`:
`g = diag(-1, t^(2 p₁), t^(2 p₂), t^(2 p₃))` represented via `a_i(t) = t ^ p_i` (`Real.rpow`).
Under the Kasner conditions `p₁ + p₂ + p₃ = 1` and `p₁² + p₂² + p₃² = 1`:
* `kasner_isSmooth`: `g` is `C^k` for every smoothness order `k : WithTop ℕ∞`.
* `kasner_ricci_zero`: `R_{μν} = 0`.
* `kasner_scalarCurvature_zero`: `R = 0`.
* `kasner_einstein_zero`: `G_{μν} = 0`.
* `kasner_kretschmann`: `K = -16 * p₁ * p₂ * p₃ / (x 0) ^ 4`.
-/

namespace PseudoRiemannian

open scoped ContDiff

/-! ### Shared Bianchi-I-type diagonal metric core -/

section BianchiCore

private def bianchiScale (a₁ a₂ a₃ : ℝ → ℝ) : Fin 4 → ℝ → ℝ
  | ⟨0, _⟩ => fun _ => 1
  | ⟨1, _⟩ => a₁
  | ⟨2, _⟩ => a₂
  | ⟨3, _⟩ => a₃

private def bianchiCoreDiag (U : Set ℝ) (hU : IsOpen U) (a : Fin 4 → ℝ → ℝ)
    (ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0) : DiagonalMetric 4 where
  domain := {x : Fin 4 → ℝ | x 0 ∈ U}
  isOpen_domain := hU.preimage (continuous_apply 0)
  diag := fun i x => if i = 0 then -1 else a i (x 0) ^ 2
  diag_ne_zero x hx i := by
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi, pow_ne_zero 2 (ha_ne (x 0) hx i hi)]

private lemma bianchiCore_isSmooth {U : Set ℝ} {hU : IsOpen U} {a : Fin 4 → ℝ → ℝ}
    {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0}
    {k : WithTop ℕ∞} (ha_sm : ∀ i : Fin 4, i ≠ 0 → ContDiffOn ℝ k (a i) U) :
    (bianchiCoreDiag U hU a ha_ne).toMetricField.IsSmooth k := by
  rw [DiagonalMetric.toMetricField_isSmooth]
  intro i
  by_cases hi : i = 0
  · subst hi
    exact contDiffOn_const
  · have heq : (bianchiCoreDiag U hU a ha_ne).diag i = fun x : Fin 4 → ℝ => a i (x 0) ^ 2 := by
      ext x; simp [bianchiCoreDiag, hi]
    rw [heq]
    have hproj : ContDiffOn ℝ k (fun x : Fin 4 → ℝ => x 0) {x : Fin 4 → ℝ | x 0 ∈ U} :=
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).contDiffOn
    exact ((ha_sm i hi).comp hproj (fun _ hx => hx)).pow 2

private lemma bianchiCore_diff_a {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f U) {t : ℝ} (ht : t ∈ U) : DifferentiableAt ℝ f t :=
  ((hf.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds ht))

private lemma bianchiCore_diff_deriv_a {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f U) {t : ℝ} (ht : t ∈ U) : DifferentiableAt ℝ (deriv f) t := by
  have h1 : ContDiffOn ℝ 1 (deriv f) U := (contDiffOn_succ_iff_deriv_of_isOpen hU).mp hf |>.2.2
  exact (h1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds ht)

private lemma bianchiCore_partialDeriv_diag_0 {U : Set ℝ} {hU : IsOpen U} {a : Fin 4 → ℝ → ℝ}
    {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0} (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ ((bianchiCoreDiag U hU a ha_ne).diag 0) x = 0 :=
  partialDeriv_const μ (-1) x

private lemma bianchiCore_partialDeriv_diag_spatial {U : Set ℝ} {hU : IsOpen U}
    {a : Fin 4 → ℝ → ℝ} {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0}
    (ha_sm : ∀ i : Fin 4, i ≠ 0 → ContDiffOn ℝ 2 (a i) U)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiCoreDiag U hU a ha_ne).domain)
    {i : Fin 4} (hi : i ≠ 0) (μ : Fin 4) :
    partialDeriv μ ((bianchiCoreDiag U hU a ha_ne).diag i) x =
      if (0 : Fin 4) = μ then 2 * a i (x 0) * deriv (a i) (x 0) else 0 := by
  have heq : (bianchiCoreDiag U hU a ha_ne).diag i = fun y : Fin 4 → ℝ => a i (y 0) ^ 2 := by
    ext y; simp [bianchiCoreDiag, hi]
  have hφ : HasDerivAt (fun s : ℝ => a i s ^ 2) (2 * a i (x 0) * deriv (a i) (x 0)) (x 0) := by
    have h := ((bianchiCore_diff_a hU (ha_sm i hi) hx).hasDerivAt).pow 2
    convert h using 1
    ring
  rw [heq, partialDeriv_comp_coord (φ := fun s => a i s ^ 2) μ 0 hφ.differentiableAt, hφ.deriv]

private lemma bianchiCore_christoffel_0ii {U : Set ℝ} {hU : IsOpen U}
    {a : Fin 4 → ℝ → ℝ} {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0}
    (ha_sm : ∀ i : Fin 4, i ≠ 0 → ContDiffOn ℝ 2 (a i) U)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiCoreDiag U hU a ha_ne).domain)
    {i : Fin 4} (hi : i ≠ 0) :
    (bianchiCoreDiag U hU a ha_ne).toMetricField.christoffel 0 i i x =
      a i (x 0) * deriv (a i) (x 0) := by
  rw [DiagonalMetric.christoffel_diag_lower_eq _ hx (Ne.symm hi),
      bianchiCore_partialDeriv_diag_spatial ha_sm hx hi]
  simp only [bianchiCoreDiag, ↓reduceIte]
  ring

private lemma bianchiCore_christoffel_i0i {U : Set ℝ} {hU : IsOpen U}
    {a : Fin 4 → ℝ → ℝ} {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0}
    (ha_sm : ∀ i : Fin 4, i ≠ 0 → ContDiffOn ℝ 2 (a i) U)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiCoreDiag U hU a ha_ne).domain)
    {i : Fin 4} (hi : i ≠ 0) :
    (bianchiCoreDiag U hU a ha_ne).toMetricField.christoffel i 0 i x =
      deriv (a i) (x 0) / a i (x 0) := by
  rw [DiagonalMetric.christoffel_diag_second_eq _ hx hi,
      bianchiCore_partialDeriv_diag_spatial ha_sm hx hi]
  have hai : a i (x 0) ≠ 0 := ha_ne (x 0) hx i hi
  simp only [bianchiCoreDiag, hi, ↓reduceIte]
  field_simp [hai]

private lemma bianchiCore_christoffel_ii0 {U : Set ℝ} {hU : IsOpen U}
    {a : Fin 4 → ℝ → ℝ} {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0}
    (ha_sm : ∀ i : Fin 4, i ≠ 0 → ContDiffOn ℝ 2 (a i) U)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiCoreDiag U hU a ha_ne).domain)
    {i : Fin 4} (hi : i ≠ 0) :
    (bianchiCoreDiag U hU a ha_ne).toMetricField.christoffel i i 0 x =
      deriv (a i) (x 0) / a i (x 0) := by
  rw [(bianchiCoreDiag U hU a ha_ne).toMetricField.christoffel_symm hx,
      bianchiCore_christoffel_i0i ha_sm hx hi]

private lemma bianchiCore_christoffel_00_eq_zero {U : Set ℝ} {hU : IsOpen U}
    {a : Fin 4 → ℝ → ℝ} {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0}
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiCoreDiag U hU a ha_ne).domain) (μ : Fin 4) :
    (bianchiCoreDiag U hU a ha_ne).toMetricField.christoffel 0 0 μ x = 0 := by
  by_cases hμ : μ = 0
  · subst hμ
    rw [DiagonalMetric.christoffel_diag_eq _ hx 0, bianchiCore_partialDeriv_diag_0]
    ring
  · rw [DiagonalMetric.christoffel_diag_first_eq _ hx (Ne.symm hμ), bianchiCore_partialDeriv_diag_0]
    ring

private lemma bianchiCore_christoffel_iij_eq_zero {U : Set ℝ} {hU : IsOpen U}
    {a : Fin 4 → ℝ → ℝ} {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0}
    (ha_sm : ∀ i : Fin 4, i ≠ 0 → ContDiffOn ℝ 2 (a i) U)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiCoreDiag U hU a ha_ne).domain)
    (i : Fin 4) {j : Fin 4} (hj : j ≠ 0) :
    (bianchiCoreDiag U hU a ha_ne).toMetricField.christoffel i i j x = 0 := by
  by_cases hi0 : i = 0
  · subst hi0; exact bianchiCore_christoffel_00_eq_zero hx j
  · by_cases hij : i = j
    · subst hij
      rw [DiagonalMetric.christoffel_diag_eq _ hx i,
          bianchiCore_partialDeriv_diag_spatial ha_sm hx hi0]
      simp only [Ne.symm hi0, ↓reduceIte]
      ring
    · rw [DiagonalMetric.christoffel_diag_first_eq _ hx hij,
          bianchiCore_partialDeriv_diag_spatial ha_sm hx hi0]
      simp only [Ne.symm hj, ↓reduceIte]
      ring

private lemma bianchiCore_christoffel_ijj_eq_zero {U : Set ℝ} {hU : IsOpen U}
    {a : Fin 4 → ℝ → ℝ} {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0}
    (ha_sm : ∀ i : Fin 4, i ≠ 0 → ContDiffOn ℝ 2 (a i) U)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiCoreDiag U hU a ha_ne).domain)
    {i : Fin 4} (hi : i ≠ 0) (j : Fin 4) :
    (bianchiCoreDiag U hU a ha_ne).toMetricField.christoffel i j j x = 0 := by
  by_cases hij : i = j
  · subst hij; exact bianchiCore_christoffel_iij_eq_zero ha_sm hx i hi
  · rw [DiagonalMetric.christoffel_diag_lower_eq _ hx hij]
    by_cases hj0 : j = 0
    · subst hj0
      rw [bianchiCore_partialDeriv_diag_0]
      ring
    · rw [bianchiCore_partialDeriv_diag_spatial ha_sm hx hj0]
      simp only [Ne.symm hi, ↓reduceIte]
      ring

private lemma bianchiCore_riemann_0j0j {U : Set ℝ} {hU : IsOpen U}
    {a : Fin 4 → ℝ → ℝ} {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0}
    (ha_sm : ∀ i : Fin 4, i ≠ 0 → ContDiffOn ℝ 2 (a i) U)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiCoreDiag U hU a ha_ne).domain)
    {j : Fin 4} (hj : j ≠ 0) :
    (bianchiCoreDiag U hU a ha_ne).toMetricField.riemann 0 j 0 j x =
      a j (x 0) * deriv (deriv (a j)) (x 0) := by
  have haj : a j (x 0) ≠ 0 := ha_ne (x 0) hx j hj
  rw [DiagonalMetric.riemann_diag_pair _ hx (Ne.symm hj)]
  have hd1 : partialDeriv 0 ((bianchiCoreDiag U hU a ha_ne).toMetricField.christoffel 0 j j) x =
      deriv (a j) (x 0) ^ 2 + a j (x 0) * deriv (deriv (a j)) (x 0) := by
    rw [partialDeriv_congr_on 0 (bianchiCoreDiag U hU a ha_ne).isOpen_domain hx
      (fun y hy => bianchiCore_christoffel_0ii ha_sm hy hj)]
    have hφ : HasDerivAt (fun s => a j s * deriv (a j) s)
        (deriv (a j) (x 0) ^ 2 + a j (x 0) * deriv (deriv (a j)) (x 0)) (x 0) := by
      have h := ((bianchiCore_diff_a hU (ha_sm j hj) hx).hasDerivAt).mul
        ((bianchiCore_diff_deriv_a hU (ha_sm j hj) hx).hasDerivAt)
      convert h using 1
      ring
    rw [partialDeriv_comp_coord (φ := fun s => a j s * deriv (a j) s) 0 0 hφ.differentiableAt,
        hφ.deriv]
    simp
  have hd2 : partialDeriv j ((bianchiCoreDiag U hU a ha_ne).toMetricField.christoffel 0 0 j) x =
      0 := by
    rw [partialDeriv_congr_on j (bianchiCoreDiag U hU a ha_ne).isOpen_domain hx
      (fun y hy => bianchiCore_christoffel_00_eq_zero hy j)]
    exact partialDeriv_const j 0 x
  have hsum : ∑ lam : Fin 4,
      (bianchiCoreDiag U hU a ha_ne).toMetricField.christoffel 0 0 lam x *
      (bianchiCoreDiag U hU a ha_ne).toMetricField.christoffel lam j j x = 0 := by
    refine Finset.sum_eq_zero fun lam _ => ?_
    rw [bianchiCore_christoffel_00_eq_zero hx, zero_mul]
  rw [hd1, hd2, hsum, bianchiCore_christoffel_00_eq_zero hx,
      bianchiCore_christoffel_0ii ha_sm hx hj, bianchiCore_christoffel_i0i ha_sm hx hj]
  field_simp [haj]
  ring

private lemma bianchiCore_riemann_j0j0 {U : Set ℝ} {hU : IsOpen U}
    {a : Fin 4 → ℝ → ℝ} {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0}
    (ha_sm : ∀ i : Fin 4, i ≠ 0 → ContDiffOn ℝ 2 (a i) U)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiCoreDiag U hU a ha_ne).domain)
    {j : Fin 4} (hj : j ≠ 0) :
    (bianchiCoreDiag U hU a ha_ne).toMetricField.riemann j 0 j 0 x =
      -(deriv (deriv (a j)) (x 0) / a j (x 0)) := by
  have haj : a j (x 0) ≠ 0 := ha_ne (x 0) hx j hj
  rw [(bianchiCoreDiag U hU a ha_ne).toMetricField.riemann_antisymm_last j 0 j 0 x,
      DiagonalMetric.riemann_diag_swap_first _ hx (bianchiCore_isSmooth ha_sm) 0 j 0 j,
      bianchiCore_riemann_0j0j ha_sm hx hj]
  simp only [bianchiCoreDiag, hj, ↓reduceIte]
  field_simp [haj]

private lemma bianchiCore_riemann_ijij {U : Set ℝ} {hU : IsOpen U}
    {a : Fin 4 → ℝ → ℝ} {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0}
    (ha_sm : ∀ i : Fin 4, i ≠ 0 → ContDiffOn ℝ 2 (a i) U)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiCoreDiag U hU a ha_ne).domain)
    {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    (bianchiCoreDiag U hU a ha_ne).toMetricField.riemann i j i j x =
      (deriv (a i) (x 0) / a i (x 0)) * (deriv (a j) (x 0) / a j (x 0)) * a j (x 0) ^ 2 := by
  have haj : a j (x 0) ≠ 0 := ha_ne (x 0) hx j hj
  rw [DiagonalMetric.riemann_diag_pair _ hx hij]
  have hd1 : partialDeriv i ((bianchiCoreDiag U hU a ha_ne).toMetricField.christoffel i j j) x =
      0 := by
    rw [partialDeriv_congr_on i (bianchiCoreDiag U hU a ha_ne).isOpen_domain hx
      (fun y hy => bianchiCore_christoffel_ijj_eq_zero ha_sm hy hi j)]
    exact partialDeriv_const i 0 x
  have hd2 : partialDeriv j ((bianchiCoreDiag U hU a ha_ne).toMetricField.christoffel i i j) x =
      0 := by
    rw [partialDeriv_congr_on j (bianchiCoreDiag U hU a ha_ne).isOpen_domain hx
      (fun y hy => bianchiCore_christoffel_iij_eq_zero ha_sm hy i hj)]
    exact partialDeriv_const j 0 x
  have hsum : ∑ lam : Fin 4,
      (bianchiCoreDiag U hU a ha_ne).toMetricField.christoffel i i lam x *
      (bianchiCoreDiag U hU a ha_ne).toMetricField.christoffel lam j j x =
      (deriv (a i) (x 0) / a i (x 0)) * (a j (x 0) * deriv (a j) (x 0)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 4))]
    have hrest : ∑ lam ∈ (Finset.univ : Finset (Fin 4)).erase 0,
        (bianchiCoreDiag U hU a ha_ne).toMetricField.christoffel i i lam x *
        (bianchiCoreDiag U hU a ha_ne).toMetricField.christoffel lam j j x = 0 := by
      refine Finset.sum_eq_zero fun lam hlam => ?_
      have hlam0 : lam ≠ 0 := (Finset.mem_erase.mp hlam).1
      rw [bianchiCore_christoffel_iij_eq_zero ha_sm hx i hlam0, zero_mul]
    rw [hrest, add_zero, bianchiCore_christoffel_ii0 ha_sm hx hi,
        bianchiCore_christoffel_0ii ha_sm hx hj]
  rw [hd1, hd2, hsum, bianchiCore_christoffel_iij_eq_zero ha_sm hx i hj,
      bianchiCore_christoffel_ijj_eq_zero ha_sm hx hi j]
  field_simp [haj]
  ring

private lemma riemann_diag_three_distinct_bk {n : ℕ} (d : DiagonalMetric n) {x : Fin n → ℝ}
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

private lemma bianchiCore_riemann_three_distinct {U : Set ℝ} {hU : IsOpen U}
    {a : Fin 4 → ℝ → ℝ} {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0}
    (ha_sm : ∀ i : Fin 4, i ≠ 0 → ContDiffOn ℝ 2 (a i) U)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiCoreDiag U hU a ha_ne).domain)
    {i j l : Fin 4} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    (bianchiCoreDiag U hU a ha_ne).toMetricField.riemann i j i l x = 0 := by
  rw [riemann_diag_three_distinct_bk (bianchiCoreDiag U hU a ha_ne) hx hij hil hjl]
  have hd : partialDeriv l ((bianchiCoreDiag U hU a ha_ne).toMetricField.christoffel i i j) x =
      0 := by
    by_cases hj0 : j = 0
    · subst hj0
      rw [partialDeriv_congr_on l (bianchiCoreDiag U hU a ha_ne).isOpen_domain hx
        (fun y hy => bianchiCore_christoffel_ii0 ha_sm hy hij)]
      have hdiff : DifferentiableAt ℝ (fun t => deriv (a i) t / a i t) (x 0) :=
        (bianchiCore_diff_deriv_a hU (ha_sm i hij) hx).div
          (bianchiCore_diff_a hU (ha_sm i hij) hx) (ha_ne (x 0) hx i hij)
      rw [partialDeriv_comp_coord (φ := fun t => deriv (a i) t / a i t) l 0 hdiff]
      simp [hjl]
    · rw [partialDeriv_congr_on l (bianchiCoreDiag U hU a ha_ne).isOpen_domain hx
        (fun y hy => bianchiCore_christoffel_iij_eq_zero ha_sm hy i hj0)]
      exact partialDeriv_const l 0 x
  rw [hd, neg_zero, zero_add]
  by_cases hj0 : j = 0
  · subst hj0
    rw [bianchiCore_christoffel_iij_eq_zero ha_sm hx i (Ne.symm hjl),
        (bianchiCoreDiag U hU a ha_ne).toMetricField.christoffel_symm hx 0 l 0,
        bianchiCore_christoffel_00_eq_zero hx]
    ring
  · by_cases hl0 : l = 0
    · subst hl0
      rw [bianchiCore_christoffel_00_eq_zero hx,
          bianchiCore_christoffel_iij_eq_zero ha_sm hx i hj0]
      ring
    · rw [bianchiCore_christoffel_iij_eq_zero ha_sm hx i hl0,
          bianchiCore_christoffel_iij_eq_zero ha_sm hx i hj0]
      ring

private lemma bianchiCore_riemann_eq_zero_of_ne {U : Set ℝ} {hU : IsOpen U}
    {a : Fin 4 → ℝ → ℝ} {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0}
    (ha_sm : ∀ i : Fin 4, i ≠ 0 → ContDiffOn ℝ 2 (a i) U)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiCoreDiag U hU a ha_ne).domain)
    {ρ σ μ ν : Fin 4}
    (h : ¬((ρ ≠ σ) ∧ ((ρ = μ ∧ σ = ν) ∨ (ρ = ν ∧ σ = μ)))) :
    (bianchiCoreDiag U hU a ha_ne).toMetricField.riemann ρ σ μ ν x = 0 := by
  by_cases hρσ : ρ = σ
  · subst hρσ
    exact (bianchiCoreDiag U hU a ha_ne).riemann_diag_first_eq_zero hx
      (bianchiCore_isSmooth ha_sm) ρ μ ν
  · by_cases hμν : μ = ν
    · subst hμν
      exact (bianchiCoreDiag U hU a ha_ne).riemann_diag_self_zero ρ σ μ x
    · by_cases hρμ : ρ = μ
      · subst hρμ
        have hσν : σ ≠ ν := fun h' => h ⟨hρσ, Or.inl ⟨rfl, h'⟩⟩
        exact bianchiCore_riemann_three_distinct ha_sm hx hρσ hμν hσν
      · by_cases hρν : ρ = ν
        · subst hρν
          have hσμ : σ ≠ μ := fun h' => h ⟨hρσ, Or.inr ⟨rfl, h'⟩⟩
          rw [(bianchiCoreDiag U hU a ha_ne).toMetricField.riemann_antisymm_last ρ σ μ ρ x,
              bianchiCore_riemann_three_distinct ha_sm hx hρσ (Ne.symm hμν) hσμ, neg_zero]
        · by_cases hσμ : σ = μ
          · subst hσμ
            rw [DiagonalMetric.riemann_diag_swap_first _ hx (bianchiCore_isSmooth ha_sm) σ ρ σ ν,
                bianchiCore_riemann_three_distinct ha_sm hx (Ne.symm hρσ) hμν hρν, mul_zero]
          · by_cases hσν : σ = ν
            · subst hσν
              rw [DiagonalMetric.riemann_diag_swap_first _ hx (bianchiCore_isSmooth ha_sm) σ ρ μ σ,
                  (bianchiCoreDiag U hU a ha_ne).toMetricField.riemann_antisymm_last σ ρ μ σ x,
                  bianchiCore_riemann_three_distinct ha_sm hx (Ne.symm hρσ) (Ne.symm hμν) hρμ,
                  neg_zero, mul_zero]
            · exact (bianchiCoreDiag U hU a ha_ne).riemann_diag_all_ne hx hρσ hρμ hρν hσμ hσν hμν

private lemma bianchiCore_ricci_00 {U : Set ℝ} {hU : IsOpen U}
    {a : Fin 4 → ℝ → ℝ} {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0}
    (ha_sm : ∀ i : Fin 4, i ≠ 0 → ContDiffOn ℝ 2 (a i) U)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiCoreDiag U hU a ha_ne).domain) :
    (bianchiCoreDiag U hU a ha_ne).toMetricField.ricci 0 0 x =
      -(deriv (deriv (a 1)) (x 0) / a 1 (x 0) +
        deriv (deriv (a 2)) (x 0) / a 2 (x 0) +
        deriv (deriv (a 3)) (x 0) / a 3 (x 0)) := by
  have h00 : (bianchiCoreDiag U hU a ha_ne).toMetricField.riemann 0 0 0 0 x = 0 :=
    (bianchiCoreDiag U hU a ha_ne).riemann_diag_self_zero 0 0 0 x
  rw [MetricField.ricci, Fin.sum_univ_four, h00,
      bianchiCore_riemann_j0j0 ha_sm hx (by decide : (1 : Fin 4) ≠ 0),
      bianchiCore_riemann_j0j0 ha_sm hx (by decide : (2 : Fin 4) ≠ 0),
      bianchiCore_riemann_j0j0 ha_sm hx (by decide : (3 : Fin 4) ≠ 0)]
  ring

private lemma bianchiCore_ricci_11 {U : Set ℝ} {hU : IsOpen U}
    {a : Fin 4 → ℝ → ℝ} {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0}
    (ha_sm : ∀ i : Fin 4, i ≠ 0 → ContDiffOn ℝ 2 (a i) U)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiCoreDiag U hU a ha_ne).domain) :
    (bianchiCoreDiag U hU a ha_ne).toMetricField.ricci 1 1 x =
      (deriv (deriv (a 1)) (x 0) / a 1 (x 0) +
       (deriv (a 1) (x 0) / a 1 (x 0)) *
         (deriv (a 2) (x 0) / a 2 (x 0) + deriv (a 3) (x 0) / a 3 (x 0))) *
      a 1 (x 0) ^ 2 := by
  have ha1 : a 1 (x 0) ≠ 0 := ha_ne (x 0) hx 1 (by decide)
  have h11 : (bianchiCoreDiag U hU a ha_ne).toMetricField.riemann 1 1 1 1 x = 0 :=
    (bianchiCoreDiag U hU a ha_ne).riemann_diag_self_zero 1 1 1 x
  rw [MetricField.ricci, Fin.sum_univ_four,
      bianchiCore_riemann_0j0j ha_sm hx (by decide : (1 : Fin 4) ≠ 0),
      h11,
      bianchiCore_riemann_ijij ha_sm hx (by decide : (2 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 0)
        (by decide : (2 : Fin 4) ≠ 1),
      bianchiCore_riemann_ijij ha_sm hx (by decide : (3 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 0)
        (by decide : (3 : Fin 4) ≠ 1)]
  field_simp [ha1]
  ring

private lemma bianchiCore_ricci_22 {U : Set ℝ} {hU : IsOpen U}
    {a : Fin 4 → ℝ → ℝ} {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0}
    (ha_sm : ∀ i : Fin 4, i ≠ 0 → ContDiffOn ℝ 2 (a i) U)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiCoreDiag U hU a ha_ne).domain) :
    (bianchiCoreDiag U hU a ha_ne).toMetricField.ricci 2 2 x =
      (deriv (deriv (a 2)) (x 0) / a 2 (x 0) +
       (deriv (a 2) (x 0) / a 2 (x 0)) *
         (deriv (a 1) (x 0) / a 1 (x 0) + deriv (a 3) (x 0) / a 3 (x 0))) *
      a 2 (x 0) ^ 2 := by
  have ha2 : a 2 (x 0) ≠ 0 := ha_ne (x 0) hx 2 (by decide)
  have h22 : (bianchiCoreDiag U hU a ha_ne).toMetricField.riemann 2 2 2 2 x = 0 :=
    (bianchiCoreDiag U hU a ha_ne).riemann_diag_self_zero 2 2 2 x
  rw [MetricField.ricci, Fin.sum_univ_four,
      bianchiCore_riemann_0j0j ha_sm hx (by decide : (2 : Fin 4) ≠ 0),
      bianchiCore_riemann_ijij ha_sm hx (by decide : (1 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 0)
        (by decide : (1 : Fin 4) ≠ 2),
      h22,
      bianchiCore_riemann_ijij ha_sm hx (by decide : (3 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 0)
        (by decide : (3 : Fin 4) ≠ 2)]
  field_simp [ha2]
  ring

private lemma bianchiCore_ricci_33 {U : Set ℝ} {hU : IsOpen U}
    {a : Fin 4 → ℝ → ℝ} {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0}
    (ha_sm : ∀ i : Fin 4, i ≠ 0 → ContDiffOn ℝ 2 (a i) U)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiCoreDiag U hU a ha_ne).domain) :
    (bianchiCoreDiag U hU a ha_ne).toMetricField.ricci 3 3 x =
      (deriv (deriv (a 3)) (x 0) / a 3 (x 0) +
       (deriv (a 3) (x 0) / a 3 (x 0)) *
         (deriv (a 1) (x 0) / a 1 (x 0) + deriv (a 2) (x 0) / a 2 (x 0))) *
      a 3 (x 0) ^ 2 := by
  have ha3 : a 3 (x 0) ≠ 0 := ha_ne (x 0) hx 3 (by decide)
  have h33 : (bianchiCoreDiag U hU a ha_ne).toMetricField.riemann 3 3 3 3 x = 0 :=
    (bianchiCoreDiag U hU a ha_ne).riemann_diag_self_zero 3 3 3 x
  rw [MetricField.ricci, Fin.sum_univ_four,
      bianchiCore_riemann_0j0j ha_sm hx (by decide : (3 : Fin 4) ≠ 0),
      bianchiCore_riemann_ijij ha_sm hx (by decide : (1 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 0)
        (by decide : (1 : Fin 4) ≠ 3),
      bianchiCore_riemann_ijij ha_sm hx (by decide : (2 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 0)
        (by decide : (2 : Fin 4) ≠ 3),
      h33]
  field_simp [ha3]
  ring

private lemma bianchiCore_ricci_offDiag {U : Set ℝ} {hU : IsOpen U}
    {a : Fin 4 → ℝ → ℝ} {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0}
    (ha_sm : ∀ i : Fin 4, i ≠ 0 → ContDiffOn ℝ 2 (a i) U)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiCoreDiag U hU a ha_ne).domain)
    {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (bianchiCoreDiag U hU a ha_ne).toMetricField.ricci μ ν x = 0 := by
  rw [MetricField.ricci]
  refine Finset.sum_eq_zero fun ρ _ => ?_
  apply bianchiCore_riemann_eq_zero_of_ne ha_sm hx
  rintro ⟨hρμ, ⟨_, h2⟩ | ⟨_, h2⟩⟩
  · exact hμν h2
  · exact hρμ h2.symm

private lemma bianchiCore_scalarCurvature {U : Set ℝ} {hU : IsOpen U}
    {a : Fin 4 → ℝ → ℝ} {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0}
    (ha_sm : ∀ i : Fin 4, i ≠ 0 → ContDiffOn ℝ 2 (a i) U)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiCoreDiag U hU a ha_ne).domain) :
    (bianchiCoreDiag U hU a ha_ne).toMetricField.scalarCurvature x =
      2 * (deriv (deriv (a 1)) (x 0) / a 1 (x 0) +
           deriv (deriv (a 2)) (x 0) / a 2 (x 0) +
           deriv (deriv (a 3)) (x 0) / a 3 (x 0) +
           (deriv (a 1) (x 0) / a 1 (x 0)) * (deriv (a 2) (x 0) / a 2 (x 0)) +
           (deriv (a 1) (x 0) / a 1 (x 0)) * (deriv (a 3) (x 0) / a 3 (x 0)) +
           (deriv (a 2) (x 0) / a 2 (x 0)) * (deriv (a 3) (x 0) / a 3 (x 0))) := by
  have ha1 : a 1 (x 0) ≠ 0 := ha_ne (x 0) hx 1 (by decide)
  have ha2 : a 2 (x 0) ≠ 0 := ha_ne (x 0) hx 2 (by decide)
  have ha3 : a 3 (x 0) ≠ 0 := ha_ne (x 0) hx 3 (by decide)
  rw [DiagonalMetric.scalarCurvature_diag _ hx, Fin.sum_univ_four,
      bianchiCore_ricci_00 ha_sm hx, bianchiCore_ricci_11 ha_sm hx,
      bianchiCore_ricci_22 ha_sm hx, bianchiCore_ricci_33 ha_sm hx]
  simp only [bianchiCoreDiag, ↓reduceIte,
    show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide]
  field_simp [ha1, ha2, ha3]
  ring

private lemma bianchiCore_einstein_00 {U : Set ℝ} {hU : IsOpen U}
    {a : Fin 4 → ℝ → ℝ} {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0}
    (ha_sm : ∀ i : Fin 4, i ≠ 0 → ContDiffOn ℝ 2 (a i) U)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiCoreDiag U hU a ha_ne).domain) :
    (bianchiCoreDiag U hU a ha_ne).toMetricField.einstein 0 0 x =
      (deriv (a 1) (x 0) / a 1 (x 0)) * (deriv (a 2) (x 0) / a 2 (x 0)) +
      (deriv (a 1) (x 0) / a 1 (x 0)) * (deriv (a 3) (x 0) / a 3 (x 0)) +
      (deriv (a 2) (x 0) / a 2 (x 0)) * (deriv (a 3) (x 0) / a 3 (x 0)) := by
  rw [DiagonalMetric.einstein_diag_self, bianchiCore_ricci_00 ha_sm hx,
      bianchiCore_scalarCurvature ha_sm hx]
  simp only [bianchiCoreDiag, ↓reduceIte]
  ring

private lemma bianchiCore_einstein_11 {U : Set ℝ} {hU : IsOpen U}
    {a : Fin 4 → ℝ → ℝ} {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0}
    (ha_sm : ∀ i : Fin 4, i ≠ 0 → ContDiffOn ℝ 2 (a i) U)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiCoreDiag U hU a ha_ne).domain) :
    (bianchiCoreDiag U hU a ha_ne).toMetricField.einstein 1 1 x =
      -(deriv (deriv (a 2)) (x 0) / a 2 (x 0) +
        deriv (deriv (a 3)) (x 0) / a 3 (x 0) +
        (deriv (a 2) (x 0) / a 2 (x 0)) * (deriv (a 3) (x 0) / a 3 (x 0))) *
      a 1 (x 0) ^ 2 := by
  rw [DiagonalMetric.einstein_diag_self, bianchiCore_ricci_11 ha_sm hx,
      bianchiCore_scalarCurvature ha_sm hx]
  simp only [bianchiCoreDiag, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]
  ring

private lemma bianchiCore_einstein_22 {U : Set ℝ} {hU : IsOpen U}
    {a : Fin 4 → ℝ → ℝ} {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0}
    (ha_sm : ∀ i : Fin 4, i ≠ 0 → ContDiffOn ℝ 2 (a i) U)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiCoreDiag U hU a ha_ne).domain) :
    (bianchiCoreDiag U hU a ha_ne).toMetricField.einstein 2 2 x =
      -(deriv (deriv (a 1)) (x 0) / a 1 (x 0) +
        deriv (deriv (a 3)) (x 0) / a 3 (x 0) +
        (deriv (a 1) (x 0) / a 1 (x 0)) * (deriv (a 3) (x 0) / a 3 (x 0))) *
      a 2 (x 0) ^ 2 := by
  rw [DiagonalMetric.einstein_diag_self, bianchiCore_ricci_22 ha_sm hx,
      bianchiCore_scalarCurvature ha_sm hx]
  simp only [bianchiCoreDiag, show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte]
  ring

private lemma bianchiCore_einstein_33 {U : Set ℝ} {hU : IsOpen U}
    {a : Fin 4 → ℝ → ℝ} {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0}
    (ha_sm : ∀ i : Fin 4, i ≠ 0 → ContDiffOn ℝ 2 (a i) U)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiCoreDiag U hU a ha_ne).domain) :
    (bianchiCoreDiag U hU a ha_ne).toMetricField.einstein 3 3 x =
      -(deriv (deriv (a 1)) (x 0) / a 1 (x 0) +
        deriv (deriv (a 2)) (x 0) / a 2 (x 0) +
        (deriv (a 1) (x 0) / a 1 (x 0)) * (deriv (a 2) (x 0) / a 2 (x 0))) *
      a 3 (x 0) ^ 2 := by
  rw [DiagonalMetric.einstein_diag_self, bianchiCore_ricci_33 ha_sm hx,
      bianchiCore_scalarCurvature ha_sm hx]
  simp only [bianchiCoreDiag, show (3 : Fin 4) ≠ 0 by decide, ↓reduceIte]
  ring

private lemma bianchiCore_einstein_offDiag {U : Set ℝ} {hU : IsOpen U}
    {a : Fin 4 → ℝ → ℝ} {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0}
    (ha_sm : ∀ i : Fin 4, i ≠ 0 → ContDiffOn ℝ 2 (a i) U)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiCoreDiag U hU a ha_ne).domain)
    {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (bianchiCoreDiag U hU a ha_ne).toMetricField.einstein μ ν x = 0 := by
  rw [DiagonalMetric.einstein_diag_offDiag _ hμν, bianchiCore_ricci_offDiag ha_sm hx hμν]

private lemma bianchiCore_kretschmann {U : Set ℝ} {hU : IsOpen U}
    {a : Fin 4 → ℝ → ℝ} {ha_ne : ∀ t ∈ U, ∀ i : Fin 4, i ≠ 0 → a i t ≠ 0}
    (ha_sm : ∀ i : Fin 4, i ≠ 0 → ContDiffOn ℝ 2 (a i) U)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiCoreDiag U hU a ha_ne).domain) :
    (bianchiCoreDiag U hU a ha_ne).toMetricField.kretschmann x =
      4 * ((deriv (deriv (a 1)) (x 0) / a 1 (x 0)) ^ 2 +
           (deriv (deriv (a 2)) (x 0) / a 2 (x 0)) ^ 2 +
           (deriv (deriv (a 3)) (x 0) / a 3 (x 0)) ^ 2 +
           ((deriv (a 1) (x 0) / a 1 (x 0)) * (deriv (a 2) (x 0) / a 2 (x 0))) ^ 2 +
           ((deriv (a 1) (x 0) / a 1 (x 0)) * (deriv (a 3) (x 0) / a 3 (x 0))) ^ 2 +
           ((deriv (a 2) (x 0) / a 2 (x 0)) * (deriv (a 3) (x 0) / a 3 (x 0))) ^ 2) := by
  let d := bianchiCoreDiag U hU a ha_ne
  have hinner : ∀ ρ σ : Fin 4,
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        d.diag ρ x * (d.diag σ x)⁻¹ * (d.diag μ x)⁻¹ * (d.diag ν x)⁻¹ *
          d.toMetricField.riemann ρ σ μ ν x ^ 2) =
      if ρ = σ then 0
      else 2 * ((d.diag σ x)⁻¹ * d.toMetricField.riemann ρ σ ρ σ x) ^ 2 := by
    intro ρ σ
    by_cases hρσ : ρ = σ
    · subst hρσ
      simp only [↓reduceIte]
      refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
      have h0 : d.toMetricField.riemann ρ ρ μ ν x = 0 :=
        d.riemann_diag_first_eq_zero hx (bianchiCore_isSmooth ha_sm) ρ μ ν
      rw [h0]; ring
    · simp only [hρσ, ↓reduceIte]
      have hdρ : d.diag ρ x ≠ 0 := d.diag_ne_zero x hx ρ
      have hdσ : d.diag σ x ≠ 0 := d.diag_ne_zero x hx σ
      have hμ : ∀ μ : Fin 4,
          (∑ ν : Fin 4,
            d.diag ρ x * (d.diag σ x)⁻¹ * (d.diag μ x)⁻¹ * (d.diag ν x)⁻¹ *
              d.toMetricField.riemann ρ σ μ ν x ^ 2) =
          if μ = ρ then ((d.diag σ x)⁻¹ * d.toMetricField.riemann ρ σ ρ σ x) ^ 2
          else if μ = σ then ((d.diag σ x)⁻¹ * d.toMetricField.riemann ρ σ ρ σ x) ^ 2
          else 0 := by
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
            have h0 : d.toMetricField.riemann ρ σ ρ ν x = 0 := by
              apply bianchiCore_riemann_eq_zero_of_ne ha_sm hx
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
                d.diag ρ x * (d.diag σ x)⁻¹ * (d.diag σ x)⁻¹ * (d.diag ν x)⁻¹ *
                  d.toMetricField.riemann ρ σ σ ν x ^ 2 = 0 := by
              refine Finset.sum_eq_zero fun ν hν => ?_
              have hνρ : ν ≠ ρ := (Finset.mem_erase.mp hν).1
              have h0 : d.toMetricField.riemann ρ σ σ ν x = 0 := by
                apply bianchiCore_riemann_eq_zero_of_ne ha_sm hx
                rintro ⟨_, ⟨h', _⟩ | ⟨h', _⟩⟩
                · exact hρσ h'
                · exact hνρ h'.symm
              rw [h0]; ring
            rw [hrest, add_zero, d.toMetricField.riemann_antisymm_last ρ σ σ ρ x]
            field_simp [hdρ, hdσ]
          · simp only [hμσ, ↓reduceIte]
            refine Finset.sum_eq_zero fun ν _ => ?_
            have h0 : d.toMetricField.riemann ρ σ μ ν x = 0 := by
              apply bianchiCore_riemann_eq_zero_of_ne ha_sm hx
              rintro ⟨_, ⟨h', _⟩ | ⟨_, h'⟩⟩
              · exact hμρ h'.symm
              · exact hμσ h'.symm
            rw [h0]; ring
      simp_rw [hμ]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ρ),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hρσ, Finset.mem_univ σ⟩)]
      have hrest : ∑ μ ∈ ((Finset.univ : Finset (Fin 4)).erase ρ).erase σ,
          (if μ = ρ then ((d.diag σ x)⁻¹ * d.toMetricField.riemann ρ σ ρ σ x) ^ 2
           else if μ = σ then ((d.diag σ x)⁻¹ * d.toMetricField.riemann ρ σ ρ σ x) ^ 2
           else 0) = 0 := by
        refine Finset.sum_eq_zero fun μ hμ => ?_
        have h1 : μ ≠ σ := (Finset.mem_erase.mp hμ).1
        have h2 : μ ≠ ρ := (Finset.mem_erase.mp (Finset.mem_erase.mp hμ).2).1
        simp [h1, h2]
      rw [hrest, add_zero]
      simp only [Ne.symm hρσ, ↓reduceIte]
      ring
  have hterm0 : ∀ j : Fin 4, j ≠ 0 →
      ((d.diag j x)⁻¹ * d.toMetricField.riemann 0 j 0 j x) ^ 2 =
        (deriv (deriv (a j)) (x 0) / a j (x 0)) ^ 2 := by
    intro j hj
    have haj : a j (x 0) ≠ 0 := ha_ne (x 0) hx j hj
    rw [bianchiCore_riemann_0j0j ha_sm hx hj]
    simp only [d, bianchiCoreDiag, hj, ↓reduceIte]
    field_simp [haj]
  have htermj0 : ∀ j : Fin 4, j ≠ 0 →
      ((d.diag 0 x)⁻¹ * d.toMetricField.riemann j 0 j 0 x) ^ 2 =
        (deriv (deriv (a j)) (x 0) / a j (x 0)) ^ 2 := by
    intro j hj
    rw [bianchiCore_riemann_j0j0 ha_sm hx hj]
    simp only [d, bianchiCoreDiag, ↓reduceIte]
    ring
  have htermij : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
      ((d.diag j x)⁻¹ * d.toMetricField.riemann i j i j x) ^ 2 =
        ((deriv (a i) (x 0) / a i (x 0)) * (deriv (a j) (x 0) / a j (x 0))) ^ 2 := by
    intro i j hi hj hij
    have haj : a j (x 0) ≠ 0 := ha_ne (x 0) hx j hj
    rw [bianchiCore_riemann_ijij ha_sm hx hi hj hij]
    simp only [d, bianchiCoreDiag, hj, ↓reduceIte]
    field_simp [haj]
  change d.toMetricField.kretschmann x = _
  rw [d.kretschmann_diag hx]
  simp_rw [hinner]
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, ↓reduceIte,
    show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
    show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
    show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
    hterm0 1 (by decide), hterm0 2 (by decide), hterm0 3 (by decide),
    htermj0 1 (by decide), htermj0 2 (by decide), htermj0 3 (by decide),
    htermij 1 2 (by decide) (by decide) (by decide),
    htermij 1 3 (by decide) (by decide) (by decide),
    htermij 2 1 (by decide) (by decide) (by decide),
    htermij 2 3 (by decide) (by decide) (by decide),
    htermij 3 1 (by decide) (by decide) (by decide),
    htermij 3 2 (by decide) (by decide) (by decide)]
  ring

end BianchiCore

/-! ## Bianchi I spacetime -/

section BianchiI

/-- The open coordinate domain `{x : Fin 4 → ℝ | a₁ (x 0) ≠ 0 ∧ a₂ (x 0) ≠ 0 ∧ a₃ (x 0) ≠ 0}`
for 4D Bianchi I spacetime. -/
def bianchiIDomain (a₁ a₂ a₃ : ℝ → ℝ) : Set (Fin 4 → ℝ) :=
  {x : Fin 4 → ℝ | a₁ (x 0) ≠ 0 ∧ a₂ (x 0) ≠ 0 ∧ a₃ (x 0) ≠ 0}

private lemma isOpen_bianchiITimeSet {a₁ a₂ a₃ : ℝ → ℝ}
    (h1 : Continuous a₁) (h2 : Continuous a₂) (h3 : Continuous a₃) :
    IsOpen {t : ℝ | a₁ t ≠ 0 ∧ a₂ t ≠ 0 ∧ a₃ t ≠ 0} :=
  (isOpen_ne_fun h1 continuous_const).inter
    ((isOpen_ne_fun h2 continuous_const).inter (isOpen_ne_fun h3 continuous_const))

/-- `bianchiIDomain a₁ a₂ a₃` is open whenever `a₁, a₂, a₃` are continuous. -/
theorem isOpen_bianchiIDomain {a₁ a₂ a₃ : ℝ → ℝ}
    (h1 : Continuous a₁) (h2 : Continuous a₂) (h3 : Continuous a₃) :
    IsOpen (bianchiIDomain a₁ a₂ a₃) := by
  change IsOpen ((fun x : Fin 4 → ℝ => x 0) ⁻¹' {t : ℝ | a₁ t ≠ 0 ∧ a₂ t ≠ 0 ∧ a₃ t ≠ 0})
  exact (isOpen_bianchiITimeSet h1 h2 h3).preimage (continuous_apply 0)

/-- The 4D Bianchi I metric `g = diag(-1, a₁(t)², a₂(t)², a₃(t)²)` on `bianchiIDomain a₁ a₂ a₃`,
packaged as a `DiagonalMetric 4`. -/
noncomputable def bianchiIDiag (a₁ a₂ a₃ : ℝ → ℝ)
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃) :
    DiagonalMetric 4 :=
  bianchiCoreDiag
    {t : ℝ | a₁ t ≠ 0 ∧ a₂ t ≠ 0 ∧ a₃ t ≠ 0}
    (isOpen_bianchiITimeSet ha₁.continuous ha₂.continuous ha₃.continuous)
    (bianchiScale a₁ a₂ a₃)
    (fun t ht i hi => by
      fin_cases i
      · exact absurd rfl hi
      · exact ht.1
      · exact ht.2.1
      · exact ht.2.2)

/-- The 4D Bianchi I spacetime metric as a `MetricField 4`. -/
noncomputable def bianchiI (a₁ a₂ a₃ : ℝ → ℝ)
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃) :
    MetricField 4 :=
  (bianchiIDiag a₁ a₂ a₃ ha₁ ha₂ ha₃).toMetricField

/-- The domain of `bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃` is `bianchiIDomain a₁ a₂ a₃`. -/
@[simp]
theorem bianchiI_domain (a₁ a₂ a₃ : ℝ → ℝ)
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).domain = bianchiIDomain a₁ a₂ a₃ := rfl

private lemma bianchiI_scale_contDiffOn {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃) :
    ∀ i : Fin 4, i ≠ 0 →
      ContDiffOn ℝ 2 (bianchiScale a₁ a₂ a₃ i) {t : ℝ | a₁ t ≠ 0 ∧ a₂ t ≠ 0 ∧ a₃ t ≠ 0} := by
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · exact ha₁.contDiffOn
  · exact ha₂.contDiffOn
  · exact ha₃.contDiffOn

variable {a₁ a₂ a₃ : ℝ → ℝ}
  {ha₁ : ContDiff ℝ 2 a₁} {ha₂ : ContDiff ℝ 2 a₂} {ha₃ : ContDiff ℝ 2 a₃}

/-- Bianchi I spacetime is `C^2` on `bianchiIDomain a₁ a₂ a₃`. -/
theorem bianchiI_isSmooth : (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).IsSmooth 2 :=
  bianchiCore_isSmooth (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃)

/-- `Γ^0_{11} = a₁ a₁'` for Bianchi I spacetime. -/
theorem bianchiI_christoffel_011 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).christoffel 0 1 1 x = a₁ (x 0) * deriv a₁ (x 0) :=
  bianchiCore_christoffel_0ii (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx (by decide)

/-- `Γ^0_{22} = a₂ a₂'` for Bianchi I spacetime. -/
theorem bianchiI_christoffel_022 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).christoffel 0 2 2 x = a₂ (x 0) * deriv a₂ (x 0) :=
  bianchiCore_christoffel_0ii (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx (by decide)

/-- `Γ^0_{33} = a₃ a₃'` for Bianchi I spacetime. -/
theorem bianchiI_christoffel_033 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).christoffel 0 3 3 x = a₃ (x 0) * deriv a₃ (x 0) :=
  bianchiCore_christoffel_0ii (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx (by decide)

/-- `Γ^1_{01} = a₁' / a₁` for Bianchi I spacetime. -/
theorem bianchiI_christoffel_101 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).christoffel 1 0 1 x = deriv a₁ (x 0) / a₁ (x 0) :=
  bianchiCore_christoffel_i0i (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx (by decide)

/-- `Γ^1_{10} = a₁' / a₁` for Bianchi I spacetime. -/
theorem bianchiI_christoffel_110 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).christoffel 1 1 0 x = deriv a₁ (x 0) / a₁ (x 0) :=
  bianchiCore_christoffel_ii0 (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx (by decide)

/-- `Γ^2_{02} = a₂' / a₂` for Bianchi I spacetime. -/
theorem bianchiI_christoffel_202 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).christoffel 2 0 2 x = deriv a₂ (x 0) / a₂ (x 0) :=
  bianchiCore_christoffel_i0i (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx (by decide)

/-- `Γ^2_{20} = a₂' / a₂` for Bianchi I spacetime. -/
theorem bianchiI_christoffel_220 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).christoffel 2 2 0 x = deriv a₂ (x 0) / a₂ (x 0) :=
  bianchiCore_christoffel_ii0 (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx (by decide)

/-- `Γ^3_{03} = a₃' / a₃` for Bianchi I spacetime. -/
theorem bianchiI_christoffel_303 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).christoffel 3 0 3 x = deriv a₃ (x 0) / a₃ (x 0) :=
  bianchiCore_christoffel_i0i (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx (by decide)

/-- `Γ^3_{30} = a₃' / a₃` for Bianchi I spacetime. -/
theorem bianchiI_christoffel_330 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).christoffel 3 3 0 x = deriv a₃ (x 0) / a₃ (x 0) :=
  bianchiCore_christoffel_ii0 (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx (by decide)

/-- Vanishing Christoffel symbols `Γ^0_{0μ} = 0` for Bianchi I spacetime. -/
theorem bianchiI_christoffel_00_eq_zero {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃)
    (μ : Fin 4) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).christoffel 0 0 μ x = 0 :=
  bianchiCore_christoffel_00_eq_zero hx μ

/-- Vanishing Christoffel symbols `Γ^i_{ij} = 0` for `j ≠ 0` in Bianchi I spacetime. -/
theorem bianchiI_christoffel_iij_eq_zero {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃)
    (i : Fin 4) {j : Fin 4} (hj : j ≠ 0) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).christoffel i i j x = 0 :=
  bianchiCore_christoffel_iij_eq_zero (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx i hj

/-- Vanishing Christoffel symbols `Γ^i_{jj} = 0` for `i ≠ 0` in Bianchi I spacetime. -/
theorem bianchiI_christoffel_ijj_eq_zero {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃)
    {i : Fin 4} (hi : i ≠ 0) (j : Fin 4) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).christoffel i j j x = 0 :=
  bianchiCore_christoffel_ijj_eq_zero (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx hi j

/-- Vanishing of all pairwise-distinct Christoffel symbols `Γ^i_{jk} = 0` for Bianchi I
spacetime. -/
theorem bianchiI_christoffel_all_ne {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).christoffel i j k x = 0 :=
  (bianchiIDiag a₁ a₂ a₃ ha₁ ha₂ ha₃).christoffel_diag_all_ne hx hij hik hjk

/-- `R^0_{101} = a₁ a₁''` for Bianchi I spacetime. -/
theorem bianchiI_riemann_0101 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).riemann 0 1 0 1 x = a₁ (x 0) * deriv (deriv a₁) (x 0) :=
  bianchiCore_riemann_0j0j (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx (by decide)

/-- `R^0_{202} = a₂ a₂''` for Bianchi I spacetime. -/
theorem bianchiI_riemann_0202 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).riemann 0 2 0 2 x = a₂ (x 0) * deriv (deriv a₂) (x 0) :=
  bianchiCore_riemann_0j0j (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx (by decide)

/-- `R^0_{303} = a₃ a₃''` for Bianchi I spacetime. -/
theorem bianchiI_riemann_0303 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).riemann 0 3 0 3 x = a₃ (x 0) * deriv (deriv a₃) (x 0) :=
  bianchiCore_riemann_0j0j (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx (by decide)

/-- `R^1_{010} = -a₁'' / a₁` for Bianchi I spacetime. -/
theorem bianchiI_riemann_1010 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).riemann 1 0 1 0 x = -(deriv (deriv a₁) (x 0) / a₁ (x 0)) :=
  bianchiCore_riemann_j0j0 (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx (by decide)

/-- `R^2_{020} = -a₂'' / a₂` for Bianchi I spacetime. -/
theorem bianchiI_riemann_2020 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).riemann 2 0 2 0 x = -(deriv (deriv a₂) (x 0) / a₂ (x 0)) :=
  bianchiCore_riemann_j0j0 (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx (by decide)

/-- `R^3_{030} = -a₃'' / a₃` for Bianchi I spacetime. -/
theorem bianchiI_riemann_3030 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).riemann 3 0 3 0 x = -(deriv (deriv a₃) (x 0) / a₃ (x 0)) :=
  bianchiCore_riemann_j0j0 (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx (by decide)

/-- `R^1_{212} = (a₁'/a₁)(a₂'/a₂) a₂²` for Bianchi I spacetime. -/
theorem bianchiI_riemann_1212 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).riemann 1 2 1 2 x =
      (deriv a₁ (x 0) / a₁ (x 0)) * (deriv a₂ (x 0) / a₂ (x 0)) * a₂ (x 0) ^ 2 :=
  bianchiCore_riemann_ijij (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx
    (by decide) (by decide) (by decide)

/-- `R^1_{313} = (a₁'/a₁)(a₃'/a₃) a₃²` for Bianchi I spacetime. -/
theorem bianchiI_riemann_1313 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).riemann 1 3 1 3 x =
      (deriv a₁ (x 0) / a₁ (x 0)) * (deriv a₃ (x 0) / a₃ (x 0)) * a₃ (x 0) ^ 2 :=
  bianchiCore_riemann_ijij (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx
    (by decide) (by decide) (by decide)

/-- `R^2_{323} = (a₂'/a₂)(a₃'/a₃) a₃²` for Bianchi I spacetime. -/
theorem bianchiI_riemann_2323 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).riemann 2 3 2 3 x =
      (deriv a₂ (x 0) / a₂ (x 0)) * (deriv a₃ (x 0) / a₃ (x 0)) * a₃ (x 0) ^ 2 :=
  bianchiCore_riemann_ijij (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx
    (by decide) (by decide) (by decide)

/-- Master vanishing theorem for the Bianchi I Riemann tensor: `R^ρ_{σμν} = 0` unless `ρ ≠ σ`
and `{ρ, σ} = {μ, ν}`. -/
theorem bianchiI_riemann_eq_zero_of_ne {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃)
    {ρ σ μ ν : Fin 4}
    (h : ¬((ρ ≠ σ) ∧ ((ρ = μ ∧ σ = ν) ∨ (ρ = ν ∧ σ = μ)))) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).riemann ρ σ μ ν x = 0 :=
  bianchiCore_riemann_eq_zero_of_ne (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx h

/-- Time-time Ricci component for Bianchi I spacetime:
`R_{00} = -(a₁''/a₁ + a₂''/a₂ + a₃''/a₃)`. -/
theorem bianchiI_ricci_00 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).ricci 0 0 x =
      -(deriv (deriv a₁) (x 0) / a₁ (x 0) +
        deriv (deriv a₂) (x 0) / a₂ (x 0) +
        deriv (deriv a₃) (x 0) / a₃ (x 0)) :=
  bianchiCore_ricci_00 (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx

/-- `R_{11} = (a₁''/a₁ + H₁ (H₂ + H₃)) a₁²` for Bianchi I spacetime. -/
theorem bianchiI_ricci_11 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).ricci 1 1 x =
      (deriv (deriv a₁) (x 0) / a₁ (x 0) +
       (deriv a₁ (x 0) / a₁ (x 0)) *
         (deriv a₂ (x 0) / a₂ (x 0) + deriv a₃ (x 0) / a₃ (x 0))) *
      a₁ (x 0) ^ 2 :=
  bianchiCore_ricci_11 (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx

/-- `R_{22} = (a₂''/a₂ + H₂ (H₁ + H₃)) a₂²` for Bianchi I spacetime. -/
theorem bianchiI_ricci_22 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).ricci 2 2 x =
      (deriv (deriv a₂) (x 0) / a₂ (x 0) +
       (deriv a₂ (x 0) / a₂ (x 0)) *
         (deriv a₁ (x 0) / a₁ (x 0) + deriv a₃ (x 0) / a₃ (x 0))) *
      a₂ (x 0) ^ 2 :=
  bianchiCore_ricci_22 (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx

/-- `R_{33} = (a₃''/a₃ + H₃ (H₁ + H₂)) a₃²` for Bianchi I spacetime. -/
theorem bianchiI_ricci_33 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).ricci 3 3 x =
      (deriv (deriv a₃) (x 0) / a₃ (x 0) +
       (deriv a₃ (x 0) / a₃ (x 0)) *
         (deriv a₁ (x 0) / a₁ (x 0) + deriv a₂ (x 0) / a₂ (x 0))) *
      a₃ (x 0) ^ 2 :=
  bianchiCore_ricci_33 (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx

/-- Off-diagonal components of the Bianchi I Ricci tensor vanish: `R_{μν} = 0` for `μ ≠ ν`. -/
theorem bianchiI_ricci_offDiag {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃)
    {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).ricci μ ν x = 0 :=
  bianchiCore_ricci_offDiag (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx hμν

/-- The Ricci scalar curvature of Bianchi I spacetime:
`R = 2 (a₁''/a₁ + a₂''/a₂ + a₃''/a₃ + H₁ H₂ + H₁ H₃ + H₂ H₃)`. -/
theorem bianchiI_scalarCurvature {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).scalarCurvature x =
      2 * (deriv (deriv a₁) (x 0) / a₁ (x 0) +
           deriv (deriv a₂) (x 0) / a₂ (x 0) +
           deriv (deriv a₃) (x 0) / a₃ (x 0) +
           (deriv a₁ (x 0) / a₁ (x 0)) * (deriv a₂ (x 0) / a₂ (x 0)) +
           (deriv a₁ (x 0) / a₁ (x 0)) * (deriv a₃ (x 0) / a₃ (x 0)) +
           (deriv a₂ (x 0) / a₂ (x 0)) * (deriv a₃ (x 0) / a₃ (x 0))) :=
  bianchiCore_scalarCurvature (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx

/-- Time-time Einstein component for Bianchi I spacetime:
`G_{00} = H₁ H₂ + H₁ H₃ + H₂ H₃`. -/
theorem bianchiI_einstein_00 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).einstein 0 0 x =
      (deriv a₁ (x 0) / a₁ (x 0)) * (deriv a₂ (x 0) / a₂ (x 0)) +
      (deriv a₁ (x 0) / a₁ (x 0)) * (deriv a₃ (x 0) / a₃ (x 0)) +
      (deriv a₂ (x 0) / a₂ (x 0)) * (deriv a₃ (x 0) / a₃ (x 0)) :=
  bianchiCore_einstein_00 (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx

/-- `G_{11} = -(a₂''/a₂ + a₃''/a₃ + H₂ H₃) a₁²` for Bianchi I spacetime. -/
theorem bianchiI_einstein_11 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).einstein 1 1 x =
      -(deriv (deriv a₂) (x 0) / a₂ (x 0) +
        deriv (deriv a₃) (x 0) / a₃ (x 0) +
        (deriv a₂ (x 0) / a₂ (x 0)) * (deriv a₃ (x 0) / a₃ (x 0))) *
      a₁ (x 0) ^ 2 :=
  bianchiCore_einstein_11 (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx

/-- `G_{22} = -(a₁''/a₁ + a₃''/a₃ + H₁ H₃) a₂²` for Bianchi I spacetime. -/
theorem bianchiI_einstein_22 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).einstein 2 2 x =
      -(deriv (deriv a₁) (x 0) / a₁ (x 0) +
        deriv (deriv a₃) (x 0) / a₃ (x 0) +
        (deriv a₁ (x 0) / a₁ (x 0)) * (deriv a₃ (x 0) / a₃ (x 0))) *
      a₂ (x 0) ^ 2 :=
  bianchiCore_einstein_22 (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx

/-- `G_{33} = -(a₁''/a₁ + a₂''/a₂ + H₁ H₂) a₃²` for Bianchi I spacetime. -/
theorem bianchiI_einstein_33 {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).einstein 3 3 x =
      -(deriv (deriv a₁) (x 0) / a₁ (x 0) +
        deriv (deriv a₂) (x 0) / a₂ (x 0) +
        (deriv a₁ (x 0) / a₁ (x 0)) * (deriv a₂ (x 0) / a₂ (x 0))) *
      a₃ (x 0) ^ 2 :=
  bianchiCore_einstein_33 (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx

/-- Off-diagonal components of the Bianchi I Einstein tensor vanish: `G_{μν} = 0` for `μ ≠ ν`. -/
theorem bianchiI_einstein_offDiag {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃)
    {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).einstein μ ν x = 0 :=
  bianchiCore_einstein_offDiag (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx hμν

/-- The Kretschmann scalar invariant of Bianchi I spacetime:
`K = 4 ((a₁''/a₁)² + (a₂''/a₂)² + (a₃''/a₃)² + (H₁ H₂)² + (H₁ H₃)² + (H₂ H₃)²)`. -/
theorem bianchiI_kretschmann {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).kretschmann x =
      4 * ((deriv (deriv a₁) (x 0) / a₁ (x 0)) ^ 2 +
           (deriv (deriv a₂) (x 0) / a₂ (x 0)) ^ 2 +
           (deriv (deriv a₃) (x 0) / a₃ (x 0)) ^ 2 +
           ((deriv a₁ (x 0) / a₁ (x 0)) * (deriv a₂ (x 0) / a₂ (x 0))) ^ 2 +
           ((deriv a₁ (x 0) / a₁ (x 0)) * (deriv a₃ (x 0) / a₃ (x 0))) ^ 2 +
           ((deriv a₂ (x 0) / a₂ (x 0)) * (deriv a₃ (x 0) / a₃ (x 0))) ^ 2) :=
  bianchiCore_kretschmann (bianchiI_scale_contDiffOn ha₁ ha₂ ha₃) hx

end BianchiI

/-! ## Kasner spacetime -/

section Kasner

/-- The open coordinate domain `{x : Fin 4 → ℝ | 0 < x 0}` for 4D Kasner spacetime. -/
def kasnerDomain : Set (Fin 4 → ℝ) :=
  {x : Fin 4 → ℝ | 0 < x 0}

/-- `kasnerDomain` is open in `Fin 4 → ℝ`. -/
theorem isOpen_kasnerDomain : IsOpen kasnerDomain :=
  isOpen_lt continuous_const (continuous_apply 0)

/-- The 4D Kasner metric `g = diag(-1, (t ^ p₁)², (t ^ p₂)², (t ^ p₃)²)` on `kasnerDomain`,
packaged as a `DiagonalMetric 4`. -/
noncomputable def kasnerDiag (p₁ p₂ p₃ : ℝ) : DiagonalMetric 4 :=
  bianchiCoreDiag
    (Set.Ioi (0 : ℝ))
    isOpen_Ioi
    (bianchiScale (fun t => t ^ p₁) (fun t => t ^ p₂) (fun t => t ^ p₃))
    (fun t ht i hi => by
      fin_cases i
      · exact absurd rfl hi
      · exact ne_of_gt (Real.rpow_pos_of_pos ht p₁)
      · exact ne_of_gt (Real.rpow_pos_of_pos ht p₂)
      · exact ne_of_gt (Real.rpow_pos_of_pos ht p₃))

/-- The 4D Kasner spacetime metric as a `MetricField 4`. -/
noncomputable def kasner (p₁ p₂ p₃ : ℝ) : MetricField 4 :=
  (kasnerDiag p₁ p₂ p₃).toMetricField

/-- The domain of `kasner p₁ p₂ p₃` is `kasnerDomain`. -/
@[simp]
theorem kasner_domain (p₁ p₂ p₃ : ℝ) :
    (kasner p₁ p₂ p₃).domain = kasnerDomain := rfl

private lemma kasner_rpow_contDiffOn (p : ℝ) (k : WithTop ℕ∞) :
    ContDiffOn ℝ k (fun t : ℝ => t ^ p) (Set.Ioi (0 : ℝ)) := by
  intro t ht
  exact (Real.contDiffAt_rpow_const_of_ne (p := p) (x := t) (ne_of_gt ht)).contDiffWithinAt

private lemma kasner_scale_contDiffOn (p₁ p₂ p₃ : ℝ) (k : WithTop ℕ∞) :
    ∀ i : Fin 4, i ≠ 0 →
      ContDiffOn ℝ k (bianchiScale (fun t => t ^ p₁) (fun t => t ^ p₂) (fun t => t ^ p₃) i)
        (Set.Ioi (0 : ℝ)) := by
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · exact kasner_rpow_contDiffOn p₁ k
  · exact kasner_rpow_contDiffOn p₂ k
  · exact kasner_rpow_contDiffOn p₃ k

/-- Kasner spacetime is `C^k` on `kasnerDomain` for every smoothness order `k : WithTop ℕ∞`. -/
theorem kasner_isSmooth (p₁ p₂ p₃ : ℝ) (k : WithTop ℕ∞) :
    (kasner p₁ p₂ p₃).IsSmooth k :=
  bianchiCore_isSmooth (kasner_scale_contDiffOn p₁ p₂ p₃ k)

private lemma kasner_deriv_rpow_div (p : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ => s ^ p) t / t ^ p = p / t := by
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have h1 : HasDerivAt (fun s : ℝ => s ^ p) (p * t ^ (p - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht_ne)
  rw [h1.deriv]
  have hpow : t ^ p = t ^ (p - 1) * t := by
    rw [← Real.rpow_add_one ht_ne]
    ring_nf
  have hne : t ^ (p - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ht (p - 1))
  rw [hpow]
  field_simp [ht_ne, hne]

private lemma kasner_deriv2_rpow_div (p : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (fun s : ℝ => s ^ p)) t / t ^ p = p * (p - 1) / t ^ 2 := by
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have heq : deriv (fun s : ℝ => s ^ p) =ᶠ[nhds t] fun s : ℝ => p * s ^ (p - 1) := by
    filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds ht] with s hs
    exact (Real.hasDerivAt_rpow_const (p := p) (x := s) (Or.inl (ne_of_gt hs))).deriv
  have h2 : HasDerivAt (fun s : ℝ => p * s ^ (p - 1)) (p * ((p - 1) * t ^ (p - 1 - 1))) t :=
    (Real.hasDerivAt_rpow_const (p := p - 1) (x := t) (Or.inl ht_ne)).const_mul p
  rw [heq.deriv_eq, h2.deriv]
  have hpow : t ^ p = t ^ (p - 1 - 1) * t ^ 2 := by
    calc
      t ^ p = t ^ ((p - 1 - 1) + (2 : ℝ)) := by ring_nf
      _ = t ^ (p - 1 - 1) * t ^ (2 : ℝ) := Real.rpow_add ht (p - 1 - 1) 2
      _ = t ^ (p - 1 - 1) * t ^ 2 := by rw [Real.rpow_two]
  have hne : t ^ (p - 1 - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ht (p - 1 - 1))
  rw [hpow]
  field_simp [ht_ne, hne]

private lemma fin4_cases_bk (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

/-- Under the Kasner conditions `p₁ + p₂ + p₃ = 1` and `p₁² + p₂² + p₃² = 1`, all components
of the Kasner Ricci tensor vanish: `R_{μν} = 0`. -/
theorem kasner_ricci_zero {p₁ p₂ p₃ : ℝ}
    (h1 : p₁ + p₂ + p₃ = 1) (h2 : p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 = 1)
    {x : Fin 4 → ℝ} (hx : x ∈ kasnerDomain) (μ ν : Fin 4) :
    (kasner p₁ p₂ p₃).ricci μ ν x = 0 := by
  have ht : 0 < x 0 := hx
  have ht_ne : x 0 ≠ 0 := ne_of_gt ht
  have hsm := kasner_scale_contDiffOn p₁ p₂ p₃ 2
  by_cases hμν : μ = ν
  · subst hμν
    rcases fin4_cases_bk μ with rfl | rfl | rfl | rfl
    · rw [kasner, kasnerDiag, bianchiCore_ricci_00 hsm hx]
      simp only [bianchiScale, kasner_deriv2_rpow_div _ ht]
      have hsum : p₁ * (p₁ - 1) + p₂ * (p₂ - 1) + p₃ * (p₃ - 1) = 0 := by linarith
      field_simp [ht_ne]
      linarith
    · rw [kasner, kasnerDiag, bianchiCore_ricci_11 hsm hx]
      simp only [bianchiScale, kasner_deriv_rpow_div _ ht, kasner_deriv2_rpow_div _ ht]
      field_simp [ht_ne]
      linear_combination p₁ * (x 0 ^ p₁) ^ 2 * h1
    · rw [kasner, kasnerDiag, bianchiCore_ricci_22 hsm hx]
      simp only [bianchiScale, kasner_deriv_rpow_div _ ht, kasner_deriv2_rpow_div _ ht]
      field_simp [ht_ne]
      linear_combination p₂ * (x 0 ^ p₂) ^ 2 * h1
    · rw [kasner, kasnerDiag, bianchiCore_ricci_33 hsm hx]
      simp only [bianchiScale, kasner_deriv_rpow_div _ ht, kasner_deriv2_rpow_div _ ht]
      field_simp [ht_ne]
      linear_combination p₃ * (x 0 ^ p₃) ^ 2 * h1
  · exact bianchiCore_ricci_offDiag hsm hx hμν

/-- Under the Kasner conditions `p₁ + p₂ + p₃ = 1` and `p₁² + p₂² + p₃² = 1`, the Kasner Ricci
scalar curvature vanishes: `R = 0`. -/
theorem kasner_scalarCurvature_zero {p₁ p₂ p₃ : ℝ}
    (h1 : p₁ + p₂ + p₃ = 1) (h2 : p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 = 1)
    {x : Fin 4 → ℝ} (hx : x ∈ kasnerDomain) :
    (kasner p₁ p₂ p₃).scalarCurvature x = 0 := by
  rw [kasner, DiagonalMetric.scalarCurvature_diag _ hx]
  simp only [show (kasnerDiag p₁ p₂ p₃).toMetricField = kasner p₁ p₂ p₃ from rfl,
    kasner_ricci_zero h1 h2 hx, mul_zero, Finset.sum_const_zero]

/-- Under the Kasner conditions `p₁ + p₂ + p₃ = 1` and `p₁² + p₂² + p₃² = 1`, Kasner spacetime
is a vacuum solution of the Einstein field equations: `G_{μν} = 0`. -/
theorem kasner_einstein_zero {p₁ p₂ p₃ : ℝ}
    (h1 : p₁ + p₂ + p₃ = 1) (h2 : p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 = 1)
    {x : Fin 4 → ℝ} (hx : x ∈ kasnerDomain) (μ ν : Fin 4) :
    (kasner p₁ p₂ p₃).einstein μ ν x = 0 := by
  unfold MetricField.einstein
  rw [kasner_ricci_zero h1 h2 hx, kasner_scalarCurvature_zero h1 h2 hx]
  ring

/-- Under the Kasner conditions `p₁ + p₂ + p₃ = 1` and `p₁² + p₂² + p₃² = 1`, the Kretschmann
scalar invariant of Kasner spacetime is `K = -16 * p₁ * p₂ * p₃ / (x 0) ^ 4`. -/
theorem kasner_kretschmann {p₁ p₂ p₃ : ℝ}
    (h1 : p₁ + p₂ + p₃ = 1) (h2 : p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 = 1)
    {x : Fin 4 → ℝ} (hx : x ∈ kasnerDomain) :
    (kasner p₁ p₂ p₃).kretschmann x = -16 * p₁ * p₂ * p₃ / (x 0) ^ 4 := by
  have ht : 0 < x 0 := hx
  have ht_ne : x 0 ≠ 0 := ne_of_gt ht
  have hsm := kasner_scale_contDiffOn p₁ p₂ p₃ 2
  rw [kasner, kasnerDiag, bianchiCore_kretschmann hsm hx]
  simp only [bianchiScale, kasner_deriv_rpow_div _ ht, kasner_deriv2_rpow_div _ ht]
  have he2 : p₁ * p₂ + p₁ * p₃ + p₂ * p₃ = 0 := by nlinarith
  have hp1 : p₁ * (p₁ - 1) = p₂ * p₃ := by linear_combination p₁ * h1 - he2
  have hp2 : p₂ * (p₂ - 1) = p₁ * p₃ := by linear_combination p₂ * h1 - he2
  have hp3 : p₃ * (p₃ - 1) = p₁ * p₂ := by linear_combination p₃ * h1 - he2
  have hsq : (p₁ * p₂) ^ 2 + (p₁ * p₃) ^ 2 + (p₂ * p₃) ^ 2 = -2 * p₁ * p₂ * p₃ := by
    linear_combination (p₁ * p₂ + p₁ * p₃ + p₂ * p₃) * he2 - 2 * p₁ * p₂ * p₃ * h1
  rw [hp1, hp2, hp3]
  field_simp [ht_ne]
  linarith

end Kasner

end PseudoRiemannian
