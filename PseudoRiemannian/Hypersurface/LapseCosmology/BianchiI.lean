import PseudoRiemannian.Hypersurface.LapseCosmology.Helpers

/-!
# Bianchi I Spacetime with a General Lapse Function `N(t)`

This file specializes `LapseMetric 3 (-1)` to 4-dimensional Bianchi I spacetime with a general
positive lapse function `N : ℝ → ℝ`:
`ds² = -N(t)² dt² + a₁(t)² dx² + a₂(t)² dy² + a₃(t)² dz²`.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

section BianchiILapse

/-- The open coordinate domain for 4D Bianchi I spacetime with lapse `N(t)`:
`0 < N(t)`, `a₁(t) ≠ 0`, `a₂(t) ≠ 0`, and `a₃(t) ≠ 0`. -/
def bianchiILapseDomain (a₁ a₂ a₃ N : ℝ → ℝ) : Set (Fin 4 → ℝ) :=
  {x | 0 < N (x 0) ∧ a₁ (x 0) ≠ 0 ∧ a₂ (x 0) ≠ 0 ∧ a₃ (x 0) ≠ 0}

/-- `bianchiILapseDomain a₁ a₂ a₃ N` is open whenever `a₁`, `a₂`, `a₃`, and `N` are continuous. -/
theorem isOpen_bianchiILapseDomain {a₁ a₂ a₃ N : ℝ → ℝ}
    (h1 : Continuous a₁) (h2 : Continuous a₂) (h3 : Continuous a₃) (hN : Continuous N) :
    IsOpen (bianchiILapseDomain a₁ a₂ a₃ N) := by
  have h0 : IsOpen {x : Fin 4 → ℝ | 0 < N (x 0)} :=
    isOpen_lt continuous_const (hN.comp (continuous_apply 0))
  have ha1 : IsOpen {x : Fin 4 → ℝ | a₁ (x 0) ≠ 0} :=
    isOpen_ne_fun (h1.comp (continuous_apply 0)) continuous_const
  have ha2 : IsOpen {x : Fin 4 → ℝ | a₂ (x 0) ≠ 0} :=
    isOpen_ne_fun (h2.comp (continuous_apply 0)) continuous_const
  have ha3 : IsOpen {x : Fin 4 → ℝ | a₃ (x 0) ≠ 0} :=
    isOpen_ne_fun (h3.comp (continuous_apply 0)) continuous_const
  exact h0.inter (ha1.inter (ha2.inter ha3))

/-- The 4D Bianchi I metric with lapse `N(t)`, packaged as a `DiagonalMetric 4`:
`diag(-N(t)², a₁(t)², a₂(t)², a₃(t)²)`. -/
noncomputable def bianchiILapseDiag (a₁ a₂ a₃ N : ℝ → ℝ)
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    (hN : ContDiff ℝ 2 N) : DiagonalMetric 4 where
  domain := bianchiILapseDomain a₁ a₂ a₃ N
  isOpen_domain := isOpen_bianchiILapseDomain ha₁.continuous ha₂.continuous ha₃.continuous
    hN.continuous
  diag i x :=
    match i with
    | ⟨0, _⟩ => -(N (x 0) ^ 2)
    | ⟨1, _⟩ => a₁ (x 0) ^ 2
    | ⟨2, _⟩ => a₂ (x 0) ^ 2
    | ⟨3, _⟩ => a₃ (x 0) ^ 2
  diag_ne_zero x hx i := by
    rcases hx with ⟨hNpos, h1, h2, h3⟩
    fin_cases i
    · exact neg_ne_zero.mpr (pow_ne_zero 2 (ne_of_gt hNpos))
    · exact pow_ne_zero 2 h1
    · exact pow_ne_zero 2 h2
    · exact pow_ne_zero 2 h3

/-- The 4D Bianchi I metric with lapse `N(t)`, packaged as a `LapseMetric 3 (-1)`. -/
noncomputable def bianchiILapseMetric (a₁ a₂ a₃ N : ℝ → ℝ)
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    (hN : ContDiff ℝ 2 N) : LapseMetric 3 (-1) :=
  diagToLapseMetric (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN) N (fun _ hx => hx.1)

/-- `bianchiILapseMetric` and `bianchiILapseDiag` define the same ambient `MetricField 4`. -/
theorem bianchiILapseMetric_toMetricField (a₁ a₂ a₃ N : ℝ → ℝ)
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    (hN : ContDiff ℝ 2 N) :
    (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField =
      (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField :=
  diagToLapseMetric_toMetricField (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN) N
    (fun _ hx => hx.1) (fun _ => rfl)

/-- The 4D Bianchi I metric with lapse `N(t)` is `C^2` on its domain. -/
theorem bianchiILapse_isSmooth {a₁ a₂ a₃ N : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    (hN : ContDiff ℝ 2 N) :
    (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.IsSmooth 2 := by
  rw [DiagonalMetric.toMetricField_isSmooth]
  have hproj0 : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => x 0) (bianchiILapseDomain a₁ a₂ a₃ N) :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).contDiffOn
  intro i
  fin_cases i
  · exact ((hN.contDiffOn.comp hproj0 (fun _ _ => Set.mem_univ _)).pow 2).neg
  · exact (ha₁.contDiffOn.comp hproj0 (fun _ _ => Set.mem_univ _)).pow 2
  · exact (ha₂.contDiffOn.comp hproj0 (fun _ _ => Set.mem_univ _)).pow 2
  · exact (ha₃.contDiffOn.comp hproj0 (fun _ _ => Set.mem_univ _)).pow 2

section BianchiILapseCurvature

variable {a₁ a₂ a₃ N : ℝ → ℝ}
  {ha₁ : ContDiff ℝ 2 a₁} {ha₂ : ContDiff ℝ 2 a₂} {ha₃ : ContDiff ℝ 2 a₃}
  {hN : ContDiff ℝ 2 N}

private def bianchiILapseScale (a₁ a₂ a₃ : ℝ → ℝ) : Fin 4 → ℝ → ℝ
  | ⟨0, _⟩ => fun _ => 1
  | ⟨1, _⟩ => a₁
  | ⟨2, _⟩ => a₂
  | ⟨3, _⟩ => a₃

private lemma bianchiILapse_scale_contDiff
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    (i : Fin 4) (hi : i ≠ 0) :
    ContDiff ℝ 2 (bianchiILapseScale a₁ a₂ a₃ i) := by
  fin_cases i
  · exact absurd rfl hi
  · exact ha₁
  · exact ha₂
  · exact ha₃

private lemma bianchiILapse_scale_ne_zero {x : Fin 4 → ℝ} (hx : x ∈ bianchiILapseDomain a₁ a₂ a₃ N)
    {i : Fin 4} (hi : i ≠ 0) : bianchiILapseScale a₁ a₂ a₃ i (x 0) ≠ 0 := by
  fin_cases i
  · exact absurd rfl hi
  · exact hx.2.1
  · exact hx.2.2.1
  · exact hx.2.2.2

private lemma bianchiILapse_diag_spatial {i : Fin 4} (hi : i ≠ 0) (x : Fin 4 → ℝ) :
    (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).diag i x =
      bianchiILapseScale a₁ a₂ a₃ i (x 0) ^ 2 := by
  fin_cases i
  · exact absurd rfl hi
  · rfl
  · rfl
  · rfl

private lemma bianchiILapse_riemann_0j0j_scaled {x : Fin 4 → ℝ}
    (hx : x ∈ bianchiILapseDomain a₁ a₂ a₃ N) {j : Fin 4} (hj : j ≠ 0) :
    ((bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).diag j x)⁻¹ *
      (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.riemann 0 j 0 j x =
      deriv (deriv (bianchiILapseScale a₁ a₂ a₃ j)) (x 0) /
          (bianchiILapseScale a₁ a₂ a₃ j (x 0) * N (x 0) ^ 2) -
        deriv (bianchiILapseScale a₁ a₂ a₃ j) (x 0) * deriv N (x 0) /
          (bianchiILapseScale a₁ a₂ a₃ j (x 0) * N (x 0) ^ 3) := by
  refine diag4_lapse_riemann_0j0j (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN) hN
    (bianchiILapse_scale_contDiff (ha₁ := ha₁) (ha₂ := ha₂) (ha₃ := ha₃) j hj)
    (fun y hy => ne_of_gt hy.1) (fun _ => rfl) hj
    (c := fun _ => (1 : ℝ))
    (fun y _ => by rw [bianchiILapse_diag_spatial hj y, mul_one])
    (fun _ _ => differentiableAt_const _)
    (fun y _ => partialDeriv_const 0 1 y)
    hx (bianchiILapse_scale_ne_zero hx hj) one_ne_zero

private lemma bianchiILapse_chr_0jj {x : Fin 4 → ℝ} (hx : x ∈ bianchiILapseDomain a₁ a₂ a₃ N)
    {j : Fin 4} (hj : j ≠ 0) :
    (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.christoffel 0 j j x =
      bianchiILapseScale a₁ a₂ a₃ j (x 0) *
        deriv (bianchiILapseScale a₁ a₂ a₃ j) (x 0) / N (x 0) ^ 2 := by
  have h := diag4_lapse_christoffel_0jj (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN)
    (bianchiILapse_scale_contDiff (ha₁ := ha₁) (ha₂ := ha₂) (ha₃ := ha₃) j hj)
    (fun _ => rfl) hj (c := fun _ => (1 : ℝ))
    (fun y _ => by rw [bianchiILapse_diag_spatial hj y, mul_one])
    (fun _ _ => differentiableAt_const _)
    (fun y _ => partialDeriv_const 0 1 y)
    hx (ne_of_gt hx.1)
  simpa using h

private lemma bianchiILapse_chr_ii0 {x : Fin 4 → ℝ} (hx : x ∈ bianchiILapseDomain a₁ a₂ a₃ N)
    {i : Fin 4} (hi : i ≠ 0) :
    (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.christoffel i i 0 x =
      deriv (bianchiILapseScale a₁ a₂ a₃ i) (x 0) / bianchiILapseScale a₁ a₂ a₃ i (x 0) := by
  rw [(bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.christoffel_symm hx]
  exact diag4_lapse_christoffel_j0j (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN)
    (bianchiILapse_scale_contDiff (ha₁ := ha₁) (ha₂ := ha₂) (ha₃ := ha₃) i hi)
    hi (c := fun _ => (1 : ℝ))
    (fun y _ => by rw [bianchiILapse_diag_spatial hi y, mul_one])
    (fun _ _ => differentiableAt_const _)
    (fun y _ => partialDeriv_const 0 1 y)
    hx (bianchiILapse_scale_ne_zero hx hi) one_ne_zero

private lemma bianchiILapse_chr_iij_spatial {x : Fin 4 → ℝ}
    (hx : x ∈ bianchiILapseDomain a₁ a₂ a₃ N) {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) :
    (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.christoffel i i j x = 0 := by
  have heq : (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).diag i =
      fun y : Fin 4 → ℝ => bianchiILapseScale a₁ a₂ a₃ i (y 0) ^ 2 :=
    funext (bianchiILapse_diag_spatial hi)
  have hfi := bianchiILapse_scale_contDiff (ha₁ := ha₁) (ha₂ := ha₂) (ha₃ := ha₃) i hi
  by_cases hij : i = j
  · subst hij
    rw [DiagonalMetric.christoffel_diag_eq _ hx i, heq, partialDeriv_fn_sq hfi i x]
    simp [Ne.symm hi]
  · rw [DiagonalMetric.christoffel_diag_first_eq _ hx hij, heq, partialDeriv_fn_sq hfi j x]
    simp [Ne.symm hj]

private lemma bianchiILapse_chr_ijj_spatial {x : Fin 4 → ℝ}
    (hx : x ∈ bianchiILapseDomain a₁ a₂ a₃ N) {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) :
    (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.christoffel i j j x = 0 := by
  by_cases hij : i = j
  · subst hij; exact bianchiILapse_chr_iij_spatial hx hi hi
  · have heq : (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).diag j =
        fun y : Fin 4 → ℝ => bianchiILapseScale a₁ a₂ a₃ j (y 0) ^ 2 :=
      funext (bianchiILapse_diag_spatial hj)
    have hfj := bianchiILapse_scale_contDiff (ha₁ := ha₁) (ha₂ := ha₂) (ha₃ := ha₃) j hj
    rw [DiagonalMetric.christoffel_diag_lower_eq _ hx hij, heq, partialDeriv_fn_sq hfj i x]
    simp [Ne.symm hi]

private lemma bianchiILapse_riemann_ijij_scaled {x : Fin 4 → ℝ}
    (hx : x ∈ bianchiILapseDomain a₁ a₂ a₃ N) {i j : Fin 4}
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    ((bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).diag j x)⁻¹ *
      (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.riemann i j i j x =
      deriv (bianchiILapseScale a₁ a₂ a₃ i) (x 0) *
        deriv (bianchiILapseScale a₁ a₂ a₃ j) (x 0) /
        (bianchiILapseScale a₁ a₂ a₃ i (x 0) * bianchiILapseScale a₁ a₂ a₃ j (x 0) *
          N (x 0) ^ 2) := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have hai : bianchiILapseScale a₁ a₂ a₃ i (x 0) ≠ 0 := bianchiILapse_scale_ne_zero hx hi
  have haj : bianchiILapseScale a₁ a₂ a₃ j (x 0) ≠ 0 := bianchiILapse_scale_ne_zero hx hj
  rw [DiagonalMetric.riemann_diag_pair _ hx hij]
  have hd1 : partialDeriv i
      ((bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.christoffel i j j) x = 0 := by
    rw [partialDeriv_congr_on i (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).isOpen_domain hx
      (fun _ hy => bianchiILapse_chr_ijj_spatial hy hi hj)]
    exact partialDeriv_const i 0 x
  have hd2 : partialDeriv j
      ((bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.christoffel i i j) x = 0 := by
    rw [partialDeriv_congr_on j (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).isOpen_domain hx
      (fun _ hy => bianchiILapse_chr_iij_spatial hy hi hj)]
    exact partialDeriv_const j 0 x
  have hsum : ∑ lam : Fin 4,
      (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.christoffel i i lam x *
      (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.christoffel lam j j x =
      (deriv (bianchiILapseScale a₁ a₂ a₃ i) (x 0) / bianchiILapseScale a₁ a₂ a₃ i (x 0)) *
      (bianchiILapseScale a₁ a₂ a₃ j (x 0) *
        deriv (bianchiILapseScale a₁ a₂ a₃ j) (x 0) / N (x 0) ^ 2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 4))]
    have hrest : ∑ lam ∈ (Finset.univ : Finset (Fin 4)).erase 0,
        (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.christoffel i i lam x *
        (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.christoffel lam j j x = 0 := by
      refine Finset.sum_eq_zero fun lam hlam => ?_
      have hlam0 : lam ≠ 0 := (Finset.mem_erase.mp hlam).1
      rw [bianchiILapse_chr_iij_spatial hx hi hlam0, zero_mul]
    rw [hrest, add_zero, bianchiILapse_chr_ii0 hx hi, bianchiILapse_chr_0jj hx hj]
  rw [hd1, hd2, hsum, bianchiILapse_chr_iij_spatial hx hi hj,
      bianchiILapse_chr_ijj_spatial hx hi hj, bianchiILapse_diag_spatial hj x]
  field_simp [hN0, hai, haj]
  ring

/-- Exact scalar curvature of 4D Bianchi I spacetime with lapse `N(t)`. -/
theorem bianchiILapse_scalarCurvature {x : Fin 4 → ℝ}
    (hx : x ∈ (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).domain) :
    (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.scalarCurvature x =
      2 * (deriv (deriv a₁) (x 0) / (a₁ (x 0) * N (x 0) ^ 2) -
           deriv a₁ (x 0) * deriv N (x 0) / (a₁ (x 0) * N (x 0) ^ 3) +
           deriv (deriv a₂) (x 0) / (a₂ (x 0) * N (x 0) ^ 2) -
           deriv a₂ (x 0) * deriv N (x 0) / (a₂ (x 0) * N (x 0) ^ 3) +
           deriv (deriv a₃) (x 0) / (a₃ (x 0) * N (x 0) ^ 2) -
           deriv a₃ (x 0) * deriv N (x 0) / (a₃ (x 0) * N (x 0) ^ 3) +
           deriv a₁ (x 0) * deriv a₂ (x 0) / (a₁ (x 0) * a₂ (x 0) * N (x 0) ^ 2) +
           deriv a₂ (x 0) * deriv a₃ (x 0) / (a₂ (x 0) * a₃ (x 0) * N (x 0) ^ 2) +
           deriv a₃ (x 0) * deriv a₁ (x 0) / (a₃ (x 0) * a₁ (x 0) * N (x 0) ^ 2)) := by
  rw [bianchiILapseMetric_toMetricField,
      diag4_scalarCurvature (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN) hx
        (bianchiILapse_isSmooth ha₁ ha₂ ha₃ hN),
      bianchiILapse_riemann_0j0j_scaled hx (by decide : (1 : Fin 4) ≠ 0),
      bianchiILapse_riemann_0j0j_scaled hx (by decide : (2 : Fin 4) ≠ 0),
      bianchiILapse_riemann_0j0j_scaled hx (by decide : (3 : Fin 4) ≠ 0),
      bianchiILapse_riemann_ijij_scaled hx (by decide : (1 : Fin 4) ≠ 0)
        (by decide : (2 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2),
      bianchiILapse_riemann_ijij_scaled hx (by decide : (1 : Fin 4) ≠ 0)
        (by decide : (3 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 3),
      bianchiILapse_riemann_ijij_scaled hx (by decide : (2 : Fin 4) ≠ 0)
        (by decide : (3 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 3)]
  simp only [bianchiILapseScale]
  ring

/-- Minisuperspace Einstein–Hilbert density identity for 4D Bianchi I spacetime with
lapse `N(t)`. -/
theorem bianchiILapse_density_identity {x : Fin 4 → ℝ}
    (hx : x ∈ (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).domain) :
    N (x 0) * (a₁ (x 0) * a₂ (x 0) * a₃ (x 0)) *
        (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.scalarCurvature x =
      2 * deriv (fun t => deriv (fun s => a₁ s * a₂ s * a₃ s) t / N t) (x 0) -
        2 * (deriv a₁ (x 0) * deriv a₂ (x 0) * a₃ (x 0) +
             deriv a₂ (x 0) * deriv a₃ (x 0) * a₁ (x 0) +
             deriv a₃ (x 0) * deriv a₁ (x 0) * a₂ (x 0)) / N (x 0) := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have h1 : a₁ (x 0) ≠ 0 := hx.2.1
  have h2 : a₂ (x 0) ≠ 0 := hx.2.2.1
  have h3 : a₃ (x 0) ≠ 0 := hx.2.2.2
  have hV' : ∀ t : ℝ, deriv (fun s => a₁ s * a₂ s * a₃ s) t =
      deriv a₁ t * a₂ t * a₃ t + a₁ t * deriv a₂ t * a₃ t + a₁ t * a₂ t * deriv a₃ t := by
    intro t
    have hd1 := (diffAt_of_contDiff2 ha₁ t).hasDerivAt
    have hd2 := (diffAt_of_contDiff2 ha₂ t).hasDerivAt
    have hd3 := (diffAt_of_contDiff2 ha₃ t).hasDerivAt
    have hmul := (hd1.mul hd2).mul hd3
    have hmul' : HasDerivAt (fun s => a₁ s * a₂ s * a₃ s)
        (deriv a₁ t * a₂ t * a₃ t + a₁ t * deriv a₂ t * a₃ t + a₁ t * a₂ t * deriv a₃ t) t := by
      convert hmul using 1
      simp only [Pi.mul_apply]
      ring
    exact hmul'.deriv
  have hd1 := (diffAt_of_contDiff2 ha₁ (x 0)).hasDerivAt
  have hd1' := (diffAt_deriv_of_contDiff2 ha₁ (x 0)).hasDerivAt
  have hd2 := (diffAt_of_contDiff2 ha₂ (x 0)).hasDerivAt
  have hd2' := (diffAt_deriv_of_contDiff2 ha₂ (x 0)).hasDerivAt
  have hd3 := (diffAt_of_contDiff2 ha₃ (x 0)).hasDerivAt
  have hd3' := (diffAt_deriv_of_contDiff2 ha₃ (x 0)).hasDerivAt
  have hdN := (diffAt_of_contDiff2 hN (x 0)).hasDerivAt
  have hV'' : HasDerivAt (fun t => deriv (fun s => a₁ s * a₂ s * a₃ s) t)
      (deriv (deriv a₁) (x 0) * a₂ (x 0) * a₃ (x 0) +
       a₁ (x 0) * deriv (deriv a₂) (x 0) * a₃ (x 0) +
       a₁ (x 0) * a₂ (x 0) * deriv (deriv a₃) (x 0) +
       2 * (deriv a₁ (x 0) * deriv a₂ (x 0) * a₃ (x 0) +
            deriv a₂ (x 0) * deriv a₃ (x 0) * a₁ (x 0) +
            deriv a₃ (x 0) * deriv a₁ (x 0) * a₂ (x 0))) (x 0) := by
    have heq : (fun t => deriv (fun s => a₁ s * a₂ s * a₃ s) t) =
        fun t => deriv a₁ t * a₂ t * a₃ t + a₁ t * deriv a₂ t * a₃ t + a₁ t * a₂ t * deriv a₃ t :=
      funext hV'
    rw [heq]
    have ht1 := (hd1'.mul hd2).mul hd3
    have ht2 := (hd1.mul hd2').mul hd3
    have ht3 := (hd1.mul hd2).mul hd3'
    convert (ht1.add ht2).add ht3 using 1
    simp only [Pi.mul_apply]
    ring
  have hdiv : HasDerivAt (fun t => deriv (fun s => a₁ s * a₂ s * a₃ s) t / N t)
      (((deriv (deriv a₁) (x 0) * a₂ (x 0) * a₃ (x 0) +
         a₁ (x 0) * deriv (deriv a₂) (x 0) * a₃ (x 0) +
         a₁ (x 0) * a₂ (x 0) * deriv (deriv a₃) (x 0) +
         2 * (deriv a₁ (x 0) * deriv a₂ (x 0) * a₃ (x 0) +
              deriv a₂ (x 0) * deriv a₃ (x 0) * a₁ (x 0) +
              deriv a₃ (x 0) * deriv a₁ (x 0) * a₂ (x 0))) * N (x 0) -
        deriv (fun s => a₁ s * a₂ s * a₃ s) (x 0) * deriv N (x 0)) / N (x 0) ^ 2) (x 0) :=
    hV''.div hdN hN0
  rw [bianchiILapse_scalarCurvature hx, hdiv.deriv, hV' (x 0)]
  field_simp [hN0, h1, h2, h3]
  ring

/-- The `00` Einstein tensor component (Hamiltonian constraint) of 4D Bianchi I spacetime
with lapse `N(t)`. -/
theorem bianchiILapse_einstein_00 {x : Fin 4 → ℝ}
    (hx : x ∈ (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).domain) :
    (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.einstein 0 0 x =
      deriv a₁ (x 0) * deriv a₂ (x 0) / (a₁ (x 0) * a₂ (x 0)) +
        deriv a₂ (x 0) * deriv a₃ (x 0) / (a₂ (x 0) * a₃ (x 0)) +
        deriv a₃ (x 0) * deriv a₁ (x 0) / (a₃ (x 0) * a₁ (x 0)) := by
  rw [bianchiILapseMetric_toMetricField,
      diag4_einstein_00 (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN) hx
        (bianchiILapse_isSmooth ha₁ ha₂ ha₃ hN),
      bianchiILapse_riemann_ijij_scaled hx (by decide : (1 : Fin 4) ≠ 0)
        (by decide : (2 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2),
      bianchiILapse_riemann_ijij_scaled hx (by decide : (1 : Fin 4) ≠ 0)
        (by decide : (3 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 3),
      bianchiILapse_riemann_ijij_scaled hx (by decide : (2 : Fin 4) ≠ 0)
        (by decide : (3 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 3)]
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have h1 : a₁ (x 0) ≠ 0 := hx.2.1
  have h2 : a₂ (x 0) ≠ 0 := hx.2.2.1
  have h3 : a₃ (x 0) ≠ 0 := hx.2.2.2
  simp only [bianchiILapseDiag, bianchiILapseScale]
  field_simp [hN0, h1, h2, h3]
  ring

/-- Every time slice `t` with `0 < N t` and `a₁ t, a₂ t, a₃ t ≠ 0` contains a point in the
Bianchi I lapse chart. -/
theorem bianchiILapse_exists_point {t : ℝ}
    (hNt : 0 < N t) (h1 : a₁ t ≠ 0) (h2 : a₂ t ≠ 0) (h3 : a₃ t ≠ 0) :
    ∃ x ∈ (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).domain, x 0 = t :=
  ⟨fun _ => t, ⟨hNt, h1, h2, h3⟩, rfl⟩

end BianchiILapseCurvature

end BianchiILapse

end PseudoRiemannian
