import PseudoRiemannian.Basic.RicciEinstein
import PseudoRiemannian.Basic.WeylKretschmann
import PseudoRiemannian.Integral.ChernGaussBonnet.LeviCivita4

/-!
# 4D pp-Wave (Brinkmann) Spacetime and Vacuum Gravitational Plane Waves

This file formalizes 4-dimensional pp-wave spacetimes in Brinkmann coordinates
`p = (u, v, x, y)` (`p 0 = u`, `p 1 = v`, `p 2 = x`, `p 3 = y`) on `domain = Set.univ`,
parameterized by an arbitrary profile function `H : ℝ → ℝ → ℝ → ℝ` of `(u, x, y)`:

`ds² = H(u, x, y) du² + 2 du dv + dx² + dy²`.

## Main definitions

* `ppWaveProfile H`: coordinate profile `p ↦ H (p 0) (p 2) (p 3)`.
* `ppWaveMatrix H`, `ppWaveInvMatrix H`: explicit Brinkmann metric matrix (`det = -1`) and its
  pointwise inverse.
* `ppWave H`: the `MetricField 4` on `Set.univ`.
* `planeWaveProfile A`, `planeWave A`: specialization to the plus-polarized gravitational plane
  wave `H(u, x, y) = A(u) (x² - y²)`.

## Main theorems

* `ppWave_christoffel`: exact evaluation of all 64 Christoffel symbols (only 5 nonzero up to
  symmetry: `Γ¹₀₀`, `Γ¹₀₂ = Γ¹₂₀`, `Γ¹₀₃ = Γ¹₃₀`, `Γ²₀₀`, `Γ³₀₀`).
* `ppWave_riemann`: exact evaluation of all 256 components of the `(1, 3)` Riemann tensor for
  any `C²` profile `H`.
* `ppWave_ricci`: `R₀₀ = -½ (∂ₓ² H + ∂ᵧ² H)` and all other components vanish.
* `ppWave_scalarCurvature_zero`: `R = 0` identically for any `C²` profile `H`.
* `ppWave_einstein`, `ppWave_vacuum_iff`: `G_{μν} = R_{μν}`, so `ppWave H` is Ricci-flat /
  vacuum at `p` iff the 2D transverse Laplace equation `∂₂² H + ∂₃² H = 0` holds at `p`.
* `ppWave_kretschmann_zero`, `ppWave_gaussBonnetDensity_zero`: all polynomial curvature
  invariants `K = 0` and `𝒢 = 0` vanish identically for any `C²` profile `H`.
* `planeWave_einstein_zero`, `planeWave_riemann_nonzero`: for any `C²` waveform `A(u)`,
  `planeWave A` is an exact vacuum spacetime that is non-flat wherever `A(u) ≠ 0`
  (`R¹₂₀₂ = -A(u) ≠ 0`), while `K = 0` and `𝒢 = 0`.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-! ## Brinkmann Metric Matrix, Determinant, and Inverse -/

/-- The coordinate profile function `(u, v, x, y) ↦ H(u, x, y)` on `Fin 4 → ℝ`. -/
def ppWaveProfile (H : ℝ → ℝ → ℝ → ℝ) (p : Fin 4 → ℝ) : ℝ :=
  H (p 0) (p 2) (p 3)

/-- The Brinkmann metric matrix `g_{μν}(p)` for `ds² = H(u, x, y) du² + 2 du dv + dx² + dy²`. -/
def ppWaveMatrix (H : ℝ → ℝ → ℝ → ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν =>
    match μ, ν with
    | 0, 0 => ppWaveProfile H p
    | 0, 1 => 1
    | 1, 0 => 1
    | 2, 2 => 1
    | 3, 3 => 1
    | _, _ => 0

/-- The explicit inverse Brinkmann metric matrix `g^{μν}(p)`. -/
def ppWaveInvMatrix (H : ℝ → ℝ → ℝ → ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν =>
    match μ, ν with
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => -ppWaveProfile H p
    | 2, 2 => 1
    | 3, 3 => 1
    | _, _ => 0

/-- Symmetry of the Brinkmann metric matrix. -/
theorem ppWaveMatrix_isSymm (H : ℝ → ℝ → ℝ → ℝ) (p : Fin 4 → ℝ) :
    (ppWaveMatrix H p).IsSymm := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> rfl

/-- The determinant of the Brinkmann metric matrix is identically `-1`. -/
theorem ppWaveMatrix_det (H : ℝ → ℝ → ℝ → ℝ) (p : Fin 4 → ℝ) :
    (ppWaveMatrix H p).det = -1 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove, ppWaveMatrix]

/-- `ppWaveMatrix H p * ppWaveInvMatrix H p = 1`. -/
theorem ppWaveMatrix_mul_inv (H : ℝ → ℝ → ℝ → ℝ) (p : Fin 4 → ℝ) :
    ppWaveMatrix H p * ppWaveInvMatrix H p = 1 := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, ppWaveMatrix, ppWaveInvMatrix]

/-- The 4D pp-wave (Brinkmann) spacetime `MetricField 4` on `Set.univ`, parameterized by an
arbitrary profile function `H : ℝ → ℝ → ℝ → ℝ` of `(u, x, y)`. -/
def ppWave (H : ℝ → ℝ → ℝ → ℝ) : MetricField 4 where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  val := ppWaveMatrix H
  symm := fun p _ => ppWaveMatrix_isSymm H p
  det_ne_zero := fun p _ => by
    rw [ppWaveMatrix_det]
    norm_num

/-- Metric value of `ppWave H`. -/
theorem ppWave_val (H : ℝ → ℝ → ℝ → ℝ) (p : Fin 4 → ℝ) :
    (ppWave H).val p = ppWaveMatrix H p := rfl

/-- The pointwise inverse of `ppWave H` is `ppWaveInvMatrix H`. -/
theorem ppWave_inv (H : ℝ → ℝ → ℝ → ℝ) (p : Fin 4 → ℝ) :
    (ppWave H).inv p = ppWaveInvMatrix H p :=
  Matrix.inv_eq_right_inv (ppWaveMatrix_mul_inv H p)

/-- Smoothness of `ppWave H` follows directly from smoothness of `ppWaveProfile H`. -/
theorem ppWave_isSmooth {H : ℝ → ℝ → ℝ → ℝ} {k : WithTop ℕ∞}
    (hH : ContDiff ℝ k (ppWaveProfile H)) : (ppWave H).IsSmooth k := by
  intro μ ν
  fin_cases μ <;> fin_cases ν
  · simpa [ppWave, ppWaveMatrix] using hH.contDiffOn
  all_goals
    simp only [ppWave, ppWaveMatrix, Matrix.of_apply]
    exact contDiffOn_const

/-! ## Partial Derivatives of the Profile and Metric -/

/-- The Brinkmann profile `H(u, x, y)` is independent of `v = p 1`, so `∂₁ H = 0` everywhere. -/
theorem partialDeriv_one_ppWaveProfile (H : ℝ → ℝ → ℝ → ℝ) (p : Fin 4 → ℝ) :
    partialDeriv 1 (ppWaveProfile H) p = 0 := by
  by_cases hd : DifferentiableAt ℝ (ppWaveProfile H) p
  · have h1 := hasDerivAt_line_partialDeriv 1 hd
    have hconst : (fun t : ℝ => ppWaveProfile H (p + t • (Pi.single 1 (1 : ℝ) : Fin 4 → ℝ))) =
        fun _ => ppWaveProfile H p := by
      ext t
      simp [ppWaveProfile]
    rw [hconst] at h1
    exact h1.unique (hasDerivAt_const (0 : ℝ) (ppWaveProfile H p))
  · simp [partialDeriv, fderiv_zero_of_not_differentiableAt hd]

/-- For a `C²` profile `H`, `∂₁ (∂_μ H) = 0` everywhere. -/
theorem partialDeriv_one_partialDeriv_ppWaveProfile {H : ℝ → ℝ → ℝ → ℝ}
    (hH : ContDiff ℝ 2 (ppWaveProfile H)) (μ : Fin 4) (p : Fin 4 → ℝ) :
    partialDeriv 1 (partialDeriv μ (ppWaveProfile H)) p = 0 := by
  rw [partialDeriv_comm 1 μ isOpen_univ (Set.mem_univ p) hH.contDiffOn]
  have hzero : partialDeriv 1 (ppWaveProfile H) = fun _ => 0 :=
    funext (partialDeriv_one_ppWaveProfile H)
  rw [hzero]
  exact partialDeriv_const μ 0 p

/-- Partial derivative of the Brinkmann metric entries `g_{μν}`. -/
theorem partialDeriv_ppWave_val (H : ℝ → ℝ → ℝ → ℝ) (lam μ ν : Fin 4) (p : Fin 4 → ℝ) :
    partialDeriv lam (fun y => (ppWave H).val y μ ν) p =
      if μ = 0 ∧ ν = 0 then partialDeriv lam (ppWaveProfile H) p else 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [ppWave, ppWaveMatrix]

/-! ## Exact Christoffel Symbols -/

/-- Closed-form expression for all 64 Christoffel symbols `(ppWave H).christoffel ρ μ ν p`.
Only 5 components (up to symmetry in `μ, ν`) are nonzero:
`Γ¹₀₀ = ½ ∂₀ H`, `Γ¹₀₂ = Γ¹₂₀ = ½ ∂₂ H`, `Γ¹₀₃ = Γ¹₃₀ = ½ ∂₃ H`,
`Γ²₀₀ = -½ ∂₂ H`, `Γ³₀₀ = -½ ∂₃ H`. -/
theorem ppWave_christoffel (H : ℝ → ℝ → ℝ → ℝ) (ρ μ ν : Fin 4) (p : Fin 4 → ℝ) :
    (ppWave H).christoffel ρ μ ν p =
      match ρ, μ, ν with
      | 1, 0, 0 => (1 / 2 : ℝ) * partialDeriv 0 (ppWaveProfile H) p
      | 1, 0, 2 => (1 / 2 : ℝ) * partialDeriv 2 (ppWaveProfile H) p
      | 1, 2, 0 => (1 / 2 : ℝ) * partialDeriv 2 (ppWaveProfile H) p
      | 1, 0, 3 => (1 / 2 : ℝ) * partialDeriv 3 (ppWaveProfile H) p
      | 1, 3, 0 => (1 / 2 : ℝ) * partialDeriv 3 (ppWaveProfile H) p
      | 2, 0, 0 => -(1 / 2 : ℝ) * partialDeriv 2 (ppWaveProfile H) p
      | 3, 0, 0 => -(1 / 2 : ℝ) * partialDeriv 3 (ppWaveProfile H) p
      | _, _, _ => 0 := by
  unfold MetricField.christoffel MetricField.christoffelLower
  rw [ppWave_inv]
  simp only [Fin.sum_univ_four, partialDeriv_ppWave_val, ppWaveInvMatrix, Matrix.of_apply]
  fin_cases ρ <;> fin_cases μ <;> fin_cases ν <;>
    simp [partialDeriv_one_ppWaveProfile]

/-- `Γ¹₀₀ = ½ ∂_u H`. -/
theorem ppWave_christoffel_100 (H : ℝ → ℝ → ℝ → ℝ) (p : Fin 4 → ℝ) :
    (ppWave H).christoffel 1 0 0 p = (1 / 2 : ℝ) * partialDeriv 0 (ppWaveProfile H) p :=
  ppWave_christoffel H 1 0 0 p

/-- `Γ¹₀₂ = ½ ∂_x H`. -/
theorem ppWave_christoffel_102 (H : ℝ → ℝ → ℝ → ℝ) (p : Fin 4 → ℝ) :
    (ppWave H).christoffel 1 0 2 p = (1 / 2 : ℝ) * partialDeriv 2 (ppWaveProfile H) p :=
  ppWave_christoffel H 1 0 2 p

/-- `Γ¹₂₀ = ½ ∂_x H`. -/
theorem ppWave_christoffel_120 (H : ℝ → ℝ → ℝ → ℝ) (p : Fin 4 → ℝ) :
    (ppWave H).christoffel 1 2 0 p = (1 / 2 : ℝ) * partialDeriv 2 (ppWaveProfile H) p :=
  ppWave_christoffel H 1 2 0 p

/-- `Γ¹₀₃ = ½ ∂_y H`. -/
theorem ppWave_christoffel_103 (H : ℝ → ℝ → ℝ → ℝ) (p : Fin 4 → ℝ) :
    (ppWave H).christoffel 1 0 3 p = (1 / 2 : ℝ) * partialDeriv 3 (ppWaveProfile H) p :=
  ppWave_christoffel H 1 0 3 p

/-- `Γ¹₃₀ = ½ ∂_y H`. -/
theorem ppWave_christoffel_130 (H : ℝ → ℝ → ℝ → ℝ) (p : Fin 4 → ℝ) :
    (ppWave H).christoffel 1 3 0 p = (1 / 2 : ℝ) * partialDeriv 3 (ppWaveProfile H) p :=
  ppWave_christoffel H 1 3 0 p

/-- `Γ²₀₀ = -½ ∂_x H`. -/
theorem ppWave_christoffel_200 (H : ℝ → ℝ → ℝ → ℝ) (p : Fin 4 → ℝ) :
    (ppWave H).christoffel 2 0 0 p = -(1 / 2 : ℝ) * partialDeriv 2 (ppWaveProfile H) p :=
  ppWave_christoffel H 2 0 0 p

/-- `Γ³₀₀ = -½ ∂_y H`. -/
theorem ppWave_christoffel_300 (H : ℝ → ℝ → ℝ → ℝ) (p : Fin 4 → ℝ) :
    (ppWave H).christoffel 3 0 0 p = -(1 / 2 : ℝ) * partialDeriv 3 (ppWaveProfile H) p :=
  ppWave_christoffel H 3 0 0 p

/-! ## Exact Riemann Tensor -/

private theorem ppWave_christoffel_0 (H : ℝ → ℝ → ℝ → ℝ) (μ ν : Fin 4) (p : Fin 4 → ℝ) :
    (ppWave H).christoffel 0 μ ν p = 0 := by
  fin_cases μ <;> fin_cases ν <;> simp [ppWave_christoffel]

private theorem ppWave_christoffel_right_1 (H : ℝ → ℝ → ℝ → ℝ) (ρ μ : Fin 4) (p : Fin 4 → ℝ) :
    (ppWave H).christoffel ρ μ 1 p = 0 := by
  fin_cases ρ <;> fin_cases μ <;> simp [ppWave_christoffel]

private theorem ppWave_christoffel_2_eq_zero (H : ℝ → ℝ → ℝ → ℝ) {μ ν : Fin 4}
    (h : μ ≠ 0 ∨ ν ≠ 0) (p : Fin 4 → ℝ) :
    (ppWave H).christoffel 2 μ ν p = 0 := by
  fin_cases μ <;> fin_cases ν <;> simp_all [ppWave_christoffel]

private theorem ppWave_christoffel_3_eq_zero (H : ℝ → ℝ → ℝ → ℝ) {μ ν : Fin 4}
    (h : μ ≠ 0 ∨ ν ≠ 0) (p : Fin 4 → ℝ) :
    (ppWave H).christoffel 3 μ ν p = 0 := by
  fin_cases μ <;> fin_cases ν <;> simp_all [ppWave_christoffel]

private theorem ppWave_christoffel_right_2_eq_zero (H : ℝ → ℝ → ℝ → ℝ) {ρ μ : Fin 4}
    (hμ : μ ≠ 0) (p : Fin 4 → ℝ) :
    (ppWave H).christoffel ρ μ 2 p = 0 := by
  fin_cases ρ <;> fin_cases μ <;> simp_all [ppWave_christoffel]

private theorem ppWave_christoffel_right_3_eq_zero (H : ℝ → ℝ → ℝ → ℝ) {ρ μ : Fin 4}
    (hμ : μ ≠ 0) (p : Fin 4 → ℝ) :
    (ppWave H).christoffel ρ μ 3 p = 0 := by
  fin_cases ρ <;> fin_cases μ <;> simp_all [ppWave_christoffel]

/-- All quadratic Christoffel terms in the Brinkmann Riemann tensor cancel identically. -/
private theorem ppWave_christoffel_quad_cancel (H : ℝ → ℝ → ℝ → ℝ) (ρ σ μ ν : Fin 4)
    (p : Fin 4 → ℝ) :
    (∑ lam : Fin 4, (ppWave H).christoffel ρ μ lam p * (ppWave H).christoffel lam ν σ p) -
      (∑ lam : Fin 4, (ppWave H).christoffel ρ ν lam p * (ppWave H).christoffel lam μ σ p) = 0 := by
  by_cases hμν : μ = ν
  · subst hμν
    ring
  · have hsum : ∀ a b : Fin 4, a ≠ b →
        ∑ lam : Fin 4, (ppWave H).christoffel ρ a lam p * (ppWave H).christoffel lam b σ p = 0 := by
      intro a b hab
      rw [Fin.sum_univ_four]
      rw [ppWave_christoffel_0, ppWave_christoffel_right_1]
      have h2 : (ppWave H).christoffel ρ a 2 p * (ppWave H).christoffel 2 b σ p = 0 := by
        by_cases ha : a = 0
        · have hb : b ≠ 0 := fun hb => hab (ha.trans hb.symm)
          rw [ppWave_christoffel_2_eq_zero H (Or.inl hb), mul_zero]
        · rw [ppWave_christoffel_right_2_eq_zero H ha, zero_mul]
      have h3 : (ppWave H).christoffel ρ a 3 p * (ppWave H).christoffel 3 b σ p = 0 := by
        by_cases ha : a = 0
        · have hb : b ≠ 0 := fun hb => hab (ha.trans hb.symm)
          rw [ppWave_christoffel_3_eq_zero H (Or.inl hb), mul_zero]
        · rw [ppWave_christoffel_right_3_eq_zero H ha, zero_mul]
      rw [h2, h3]
      ring
    rw [hsum μ ν hμν, hsum ν μ (Ne.symm hμν), sub_self]

/-- Helper: partial derivative of a Christoffel symbol of `ppWave H` for `C²` profile `H`. -/
private theorem partialDeriv_ppWave_christoffel {H : ℝ → ℝ → ℝ → ℝ}
    (hH : ContDiff ℝ 2 (ppWaveProfile H)) (lam ρ μ ν : Fin 4) (p : Fin 4 → ℝ) :
    partialDeriv lam ((ppWave H).christoffel ρ μ ν) p =
      match ρ, μ, ν with
      | 1, 0, 0 => (1 / 2 : ℝ) * partialDeriv lam (partialDeriv 0 (ppWaveProfile H)) p
      | 1, 0, 2 => (1 / 2 : ℝ) * partialDeriv lam (partialDeriv 2 (ppWaveProfile H)) p
      | 1, 2, 0 => (1 / 2 : ℝ) * partialDeriv lam (partialDeriv 2 (ppWaveProfile H)) p
      | 1, 0, 3 => (1 / 2 : ℝ) * partialDeriv lam (partialDeriv 3 (ppWaveProfile H)) p
      | 1, 3, 0 => (1 / 2 : ℝ) * partialDeriv lam (partialDeriv 3 (ppWaveProfile H)) p
      | 2, 0, 0 => -(1 / 2 : ℝ) * partialDeriv lam (partialDeriv 2 (ppWaveProfile H)) p
      | 3, 0, 0 => -(1 / 2 : ℝ) * partialDeriv lam (partialDeriv 3 (ppWaveProfile H)) p
      | _, _, _ => 0 := by
  have hd : ∀ α : Fin 4, DifferentiableAt ℝ (partialDeriv α (ppWaveProfile H)) p :=
    fun α => differentiableAt_partialDeriv α isOpen_univ (Set.mem_univ p) le_rfl hH.contDiffOn
  have hfun : (ppWave H).christoffel ρ μ ν = fun y =>
      match ρ, μ, ν with
      | 1, 0, 0 => (1 / 2 : ℝ) * partialDeriv 0 (ppWaveProfile H) y
      | 1, 0, 2 => (1 / 2 : ℝ) * partialDeriv 2 (ppWaveProfile H) y
      | 1, 2, 0 => (1 / 2 : ℝ) * partialDeriv 2 (ppWaveProfile H) y
      | 1, 0, 3 => (1 / 2 : ℝ) * partialDeriv 3 (ppWaveProfile H) y
      | 1, 3, 0 => (1 / 2 : ℝ) * partialDeriv 3 (ppWaveProfile H) y
      | 2, 0, 0 => -(1 / 2 : ℝ) * partialDeriv 2 (ppWaveProfile H) y
      | 3, 0, 0 => -(1 / 2 : ℝ) * partialDeriv 3 (ppWaveProfile H) y
      | _, _, _ => 0 := funext (ppWave_christoffel H ρ μ ν)
  rw [hfun]
  fin_cases ρ <;> fin_cases μ <;> fin_cases ν <;>
    simp [partialDeriv_const_mul, partialDeriv_neg, hd]

/-- Closed-form expression for all 256 components of the `(1, 3)` Riemann tensor of `ppWave H`.
The only nonzero components are `R¹_{i 0 j} = -½ ∂_i ∂_j H` and `R^i_{0 j 0} = -½ ∂_i ∂_j H`
for `i, j ∈ {2, 3}`, together with their antisymmetric partners in the last two indices. -/
theorem ppWave_riemann {H : ℝ → ℝ → ℝ → ℝ} (hH : ContDiff ℝ 2 (ppWaveProfile H))
    (ρ σ μ ν : Fin 4) (p : Fin 4 → ℝ) :
    (ppWave H).riemann ρ σ μ ν p =
      if ρ = 1 ∧ (σ = 2 ∨ σ = 3) ∧ μ = 0 ∧ (ν = 2 ∨ ν = 3) then
        -(1 / 2 : ℝ) * partialDeriv σ (partialDeriv ν (ppWaveProfile H)) p
      else if ρ = 1 ∧ (σ = 2 ∨ σ = 3) ∧ (μ = 2 ∨ μ = 3) ∧ ν = 0 then
        (1 / 2 : ℝ) * partialDeriv σ (partialDeriv μ (ppWaveProfile H)) p
      else if (ρ = 2 ∨ ρ = 3) ∧ σ = 0 ∧ (μ = 2 ∨ μ = 3) ∧ ν = 0 then
        -(1 / 2 : ℝ) * partialDeriv ρ (partialDeriv μ (ppWaveProfile H)) p
      else if (ρ = 2 ∨ ρ = 3) ∧ σ = 0 ∧ μ = 0 ∧ (ν = 2 ∨ ν = 3) then
        (1 / 2 : ℝ) * partialDeriv ρ (partialDeriv ν (ppWaveProfile H)) p
      else 0 := by
  have hlin : (ppWave H).riemann ρ σ μ ν p =
      partialDeriv μ ((ppWave H).christoffel ρ ν σ) p -
        partialDeriv ν ((ppWave H).christoffel ρ μ σ) p := by
    unfold MetricField.riemann
    have hq := ppWave_christoffel_quad_cancel H ρ σ μ ν p
    linarith
  have hcomm : ∀ a b : Fin 4,
      partialDeriv a (partialDeriv b (ppWaveProfile H)) p =
        partialDeriv b (partialDeriv a (ppWaveProfile H)) p :=
    fun a b => partialDeriv_comm a b isOpen_univ (Set.mem_univ p) hH.contDiffOn
  have h1 : ∀ a : Fin 4, partialDeriv 1 (partialDeriv a (ppWaveProfile H)) p = 0 :=
    fun a => partialDeriv_one_partialDeriv_ppWaveProfile hH a p
  rw [hlin]
  have hρ : ρ = 0 ∨ ρ = 1 ∨ ρ = 2 ∨ ρ = 3 := by fin_cases ρ <;> simp
  have hσ : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by fin_cases σ <;> simp
  rcases hρ with rfl | rfl | rfl | rfl
  · -- ρ = 0
    have h0 : ∀ a b c : Fin 4, partialDeriv a ((ppWave H).christoffel 0 b c) p = 0 := by
      intro a b c
      rw [show (ppWave H).christoffel 0 b c = fun _ => 0 from funext (ppWave_christoffel_0 H b c)]
      exact partialDeriv_const a 0 p
    rw [h0, h0, sub_self]
    simp
  · -- ρ = 1
    rcases hσ with rfl | rfl | rfl | rfl
    · -- σ = 0
      have h10 : ∀ a b : Fin 4,
          partialDeriv a ((ppWave H).christoffel 1 b 0) p =
            (1 / 2 : ℝ) * partialDeriv a (partialDeriv b (ppWaveProfile H)) p := by
        intro a b
        rw [partialDeriv_ppWave_christoffel hH]
        fin_cases b
        · rfl
        · change (0 : ℝ) = (1 / 2 : ℝ) * partialDeriv a (partialDeriv 1 (ppWaveProfile H)) p
          rw [hcomm a 1, h1 a, mul_zero]
        · rfl
        · rfl
      rw [h10 μ ν, h10 ν μ, hcomm μ ν, sub_self]
      simp
    · -- σ = 1
      have h11 : ∀ a b : Fin 4, partialDeriv a ((ppWave H).christoffel 1 b 1) p = 0 := by
        intro a b
        rw [show (ppWave H).christoffel 1 b 1 = fun _ => 0 from
          funext (ppWave_christoffel_right_1 H 1 b)]
        exact partialDeriv_const a 0 p
      rw [h11, h11, sub_self]
      simp
    · -- σ = 2
      fin_cases μ <;> fin_cases ν <;>
        simp [partialDeriv_ppWave_christoffel hH, h1, hcomm 3 2]
    · -- σ = 3
      fin_cases μ <;> fin_cases ν <;>
        simp [partialDeriv_ppWave_christoffel hH, h1, hcomm 2 3]
  · -- ρ = 2
    rcases hσ with rfl | rfl | rfl | rfl
    · -- σ = 0
      fin_cases μ <;> fin_cases ν <;>
        simp [partialDeriv_ppWave_christoffel hH, h1, hcomm 3 2]
    · -- σ = 1
      have h21 : ∀ a b : Fin 4, partialDeriv a ((ppWave H).christoffel 2 b 1) p = 0 := by
        intro a b
        rw [show (ppWave H).christoffel 2 b 1 = fun _ => 0 from
          funext (ppWave_christoffel_2_eq_zero H (Or.inr (by decide)))]
        exact partialDeriv_const a 0 p
      rw [h21, h21, sub_self]; simp
    · -- σ = 2
      have h22 : ∀ a b : Fin 4, partialDeriv a ((ppWave H).christoffel 2 b 2) p = 0 := by
        intro a b
        rw [show (ppWave H).christoffel 2 b 2 = fun _ => 0 from
          funext (ppWave_christoffel_2_eq_zero H (Or.inr (by decide)))]
        exact partialDeriv_const a 0 p
      rw [h22, h22, sub_self]; simp
    · -- σ = 3
      have h23 : ∀ a b : Fin 4, partialDeriv a ((ppWave H).christoffel 2 b 3) p = 0 := by
        intro a b
        rw [show (ppWave H).christoffel 2 b 3 = fun _ => 0 from
          funext (ppWave_christoffel_2_eq_zero H (Or.inr (by decide)))]
        exact partialDeriv_const a 0 p
      rw [h23, h23, sub_self]; simp
  · -- ρ = 3
    rcases hσ with rfl | rfl | rfl | rfl
    · -- σ = 0
      fin_cases μ <;> fin_cases ν <;>
        simp [partialDeriv_ppWave_christoffel hH, h1, hcomm 2 3]
    · -- σ = 1
      have h31 : ∀ a b : Fin 4, partialDeriv a ((ppWave H).christoffel 3 b 1) p = 0 := by
        intro a b
        rw [show (ppWave H).christoffel 3 b 1 = fun _ => 0 from
          funext (ppWave_christoffel_3_eq_zero H (Or.inr (by decide)))]
        exact partialDeriv_const a 0 p
      rw [h31, h31, sub_self]; simp
    · -- σ = 2
      have h32 : ∀ a b : Fin 4, partialDeriv a ((ppWave H).christoffel 3 b 2) p = 0 := by
        intro a b
        rw [show (ppWave H).christoffel 3 b 2 = fun _ => 0 from
          funext (ppWave_christoffel_3_eq_zero H (Or.inr (by decide)))]
        exact partialDeriv_const a 0 p
      rw [h32, h32, sub_self]; simp
    · -- σ = 3
      have h33 : ∀ a b : Fin 4, partialDeriv a ((ppWave H).christoffel 3 b 3) p = 0 := by
        intro a b
        rw [show (ppWave H).christoffel 3 b 3 = fun _ => 0 from
          funext (ppWave_christoffel_3_eq_zero H (Or.inr (by decide)))]
        exact partialDeriv_const a 0 p
      rw [h33, h33, sub_self]; simp

/-! ## Ricci Tensor, Scalar Curvature, and Einstein Tensor -/

/-- Exact Ricci tensor of `ppWave H`:
`R₀₀ = -½ (∂₂² H + ∂₃² H)`, and all other components `R_{μν} = 0`. -/
theorem ppWave_ricci {H : ℝ → ℝ → ℝ → ℝ} (hH : ContDiff ℝ 2 (ppWaveProfile H))
    (μ ν : Fin 4) (p : Fin 4 → ℝ) :
    (ppWave H).ricci μ ν p =
      if μ = 0 ∧ ν = 0 then
        -(1 / 2 : ℝ) * (partialDeriv 2 (partialDeriv 2 (ppWaveProfile H)) p +
          partialDeriv 3 (partialDeriv 3 (ppWaveProfile H)) p)
      else 0 := by
  unfold MetricField.ricci
  rw [Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;> simp [ppWave_riemann hH]
  ring

/-- The scalar curvature of `ppWave H` vanishes identically for any `C²` profile `H`. -/
theorem ppWave_scalarCurvature_zero {H : ℝ → ℝ → ℝ → ℝ} (hH : ContDiff ℝ 2 (ppWaveProfile H))
    (p : Fin 4 → ℝ) :
    (ppWave H).scalarCurvature p = 0 := by
  unfold MetricField.scalarCurvature
  rw [ppWave_inv]
  simp only [Fin.sum_univ_four, ppWave_ricci hH, ppWaveInvMatrix, Matrix.of_apply]
  norm_num

/-- The Einstein tensor of `ppWave H` coincides with its Ricci tensor: `G_{μν} = R_{μν}`. -/
theorem ppWave_einstein {H : ℝ → ℝ → ℝ → ℝ} (hH : ContDiff ℝ 2 (ppWaveProfile H))
    (μ ν : Fin 4) (p : Fin 4 → ℝ) :
    (ppWave H).einstein μ ν p = (ppWave H).ricci μ ν p := by
  unfold MetricField.einstein
  rw [ppWave_scalarCurvature_zero hH]
  ring

/-- Vacuum characterization for pp-waves: `(ppWave H).einstein μ ν p = 0` for all `μ, ν` if and
only if the 2D transverse Laplace equation `∂₂² H + ∂₃² H = 0` holds at `p`. -/
theorem ppWave_vacuum_iff {H : ℝ → ℝ → ℝ → ℝ} (hH : ContDiff ℝ 2 (ppWaveProfile H))
    (p : Fin 4 → ℝ) :
    (∀ μ ν : Fin 4, (ppWave H).einstein μ ν p = 0) ↔
      partialDeriv 2 (partialDeriv 2 (ppWaveProfile H)) p +
        partialDeriv 3 (partialDeriv 3 (ppWaveProfile H)) p = 0 := by
  constructor
  · intro hvac
    have h00 := hvac 0 0
    rw [ppWave_einstein hH, ppWave_ricci hH] at h00
    simp only [and_self, ↓reduceIte] at h00
    linarith
  · intro hlap μ ν
    rw [ppWave_einstein hH, ppWave_ricci hH]
    split_ifs
    · rw [hlap, mul_zero]
    · rfl

/-! ## Vanishing of Curvature Invariants (`K = 0` and `𝒢 = 0`) -/

/-- Any lowered Riemann component of `ppWave H` with index `1` in either of the first two slots
vanishes. -/
private theorem ppWave_riemannLower_zero_of_one_first {H : ℝ → ℝ → ℝ → ℝ}
    (hH : ContDiff ℝ 2 (ppWaveProfile H)) {α β μ ν : Fin 4} (h : α = 1 ∨ β = 1)
    (p : Fin 4 → ℝ) :
    (ppWave H).riemannLower α β μ ν p = 0 := by
  unfold MetricField.riemannLower
  rw [Fin.sum_univ_four]
  simp only [ppWave_val, ppWave_riemann hH, ppWaveMatrix, Matrix.of_apply]
  rcases h with rfl | rfl
  · simp
  · fin_cases α <;> simp

/-- Any lowered Riemann component of `ppWave H` with neither of the first two indices equal to `0`
vanishes. -/
private theorem ppWave_riemannLower_zero_of_ne_zero_first {H : ℝ → ℝ → ℝ → ℝ}
    (hH : ContDiff ℝ 2 (ppWaveProfile H)) {α β μ ν : Fin 4} (hα : α ≠ 0) (hβ : β ≠ 0)
    (p : Fin 4 → ℝ) :
    (ppWave H).riemannLower α β μ ν p = 0 := by
  unfold MetricField.riemannLower
  rw [Fin.sum_univ_four]
  simp only [ppWave_val, ppWave_riemann hH, ppWaveMatrix, Matrix.of_apply]
  fin_cases α <;> fin_cases β <;> simp_all

/-- Any raised Riemann component `R^{αβμν}` of `ppWave H` with `α ≠ 1` and `β ≠ 1` vanishes. -/
private theorem ppWave_riemannUpper_zero_of_ne_one_first {H : ℝ → ℝ → ℝ → ℝ}
    (hH : ContDiff ℝ 2 (ppWaveProfile H)) {α β μ ν : Fin 4} (hα : α ≠ 1) (hβ : β ≠ 1)
    (p : Fin 4 → ℝ) :
    (ppWave H).riemannUpper α β μ ν p = 0 := by
  unfold MetricField.riemannUpper
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
  by_cases ha : a = 0
  · subst ha
    have hinv : (ppWave H).inv p α 0 = 0 := by
      rw [ppWave_inv]
      fin_cases α <;> simp_all [ppWaveInvMatrix]
    rw [hinv]
    ring
  · by_cases hb : b = 0
    · subst hb
      have hinv : (ppWave H).inv p β 0 = 0 := by
        rw [ppWave_inv]
        fin_cases β <;> simp_all [ppWaveInvMatrix]
      rw [hinv]
      ring
    · rw [ppWave_riemannLower_zero_of_ne_zero_first hH ha hb p, mul_zero]

/-- The Kretschmann scalar `K = R^{αβμν} R_{αβμν}` of `ppWave H` vanishes identically for any
`C²` profile `H`. -/
theorem ppWave_kretschmann_zero {H : ℝ → ℝ → ℝ → ℝ} (hH : ContDiff ℝ 2 (ppWaveProfile H))
    (p : Fin 4 → ℝ) :
    (ppWave H).kretschmann p = 0 := by
  unfold MetricField.kretschmann
  refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ =>
    Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
  by_cases hα : α = 1
  · rw [ppWave_riemannLower_zero_of_one_first hH (Or.inl hα) p, mul_zero]
  · by_cases hβ : β = 1
    · rw [ppWave_riemannLower_zero_of_one_first hH (Or.inr hβ) p, mul_zero]
    · rw [ppWave_riemannUpper_zero_of_ne_one_first hH hα hβ p, zero_mul]

/-- The 4D Gauss–Bonnet scalar density `𝒢 = K - 4 R_{μν} R^{μν} + R²` of `ppWave H` vanishes
identically for any `C²` profile `H`. -/
theorem ppWave_gaussBonnetDensity_zero {H : ℝ → ℝ → ℝ → ℝ} (hH : ContDiff ℝ 2 (ppWaveProfile H))
    (p : Fin 4 → ℝ) :
    (ppWave H).gaussBonnetDensity p = 0 := by
  unfold MetricField.gaussBonnetDensity
  rw [ppWave_kretschmann_zero hH, ppWave_scalarCurvature_zero hH]
  have hric2 : ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      (ppWave H).inv p μ α * (ppWave H).inv p ν β *
        (ppWave H).ricci μ ν p * (ppWave H).ricci α β p = 0 := by
    refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ =>
      Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
    by_cases h0 : μ = 0 ∧ ν = 0 ∧ α = 0 ∧ β = 0
    · rcases h0 with ⟨rfl, rfl, rfl, rfl⟩
      rw [ppWave_inv]
      simp [ppWaveInvMatrix]
    · have hzero : (ppWave H).ricci μ ν p = 0 ∨ (ppWave H).ricci α β p = 0 := by
        rw [ppWave_ricci hH μ ν p, ppWave_ricci hH α β p]
        by_cases h1 : μ = 0 ∧ ν = 0
        · right
          have h2 : ¬(α = 0 ∧ β = 0) := fun h2 => h0 ⟨h1.1, h1.2, h2.1, h2.2⟩
          simp [h2]
        · left
          simp [h1]
      rcases hzero with h1 | h2
      · rw [h1]; ring
      · rw [h2]; ring
  rw [hric2]
  ring

/-! ## Non-Flat Vacuum Gravitational Plane Wave -/

/-- Plus-polarized gravitational plane wave profile `H(u, x, y) = A(u) (x² - y²)`. -/
def planeWaveProfile (A : ℝ → ℝ) (u x y : ℝ) : ℝ :=
  A u * (x ^ 2 - y ^ 2)

/-- The 4D plus-polarized gravitational plane wave spacetime with arbitrary waveform `A(u)`. -/
def planeWave (A : ℝ → ℝ) : MetricField 4 :=
  ppWave (planeWaveProfile A)

/-- If `A : ℝ → ℝ` is `C²`, then `ppWaveProfile (planeWaveProfile A)` is `C²`. -/
theorem planeWaveProfile_contDiff {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A) :
    ContDiff ℝ 2 (ppWaveProfile (planeWaveProfile A)) := by
  have hproj : ∀ μ : Fin 4, ContDiff ℝ 2 (fun p : Fin 4 → ℝ => p μ) := fun μ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff
  have hA0 : ContDiff ℝ 2 (fun p : Fin 4 → ℝ => A (p 0)) := hA.comp (hproj 0)
  have h2 : ContDiff ℝ 2 (fun p : Fin 4 → ℝ => (p 2) ^ 2) := (hproj 2).pow 2
  have h3 : ContDiff ℝ 2 (fun p : Fin 4 → ℝ => (p 3) ^ 2) := (hproj 3).pow 2
  exact hA0.mul (h2.sub h3)

/-- Smoothness (`C²`) of `planeWave A` when `A` is `C²`. -/
theorem planeWave_isSmooth {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A) :
    (planeWave A).IsSmooth 2 :=
  ppWave_isSmooth (planeWaveProfile_contDiff hA)

private theorem partialDeriv_2_planeWaveProfile {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A)
    (p : Fin 4 → ℝ) :
    partialDeriv 2 (ppWaveProfile (planeWaveProfile A)) p = 2 * A (p 0) * p 2 := by
  have hproj : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y μ) p := fun μ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).differentiableAt
  have hdA : DifferentiableAt ℝ A (p 0) := (hA.differentiable (by norm_num)).differentiableAt
  have hdA0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => A (y 0)) p := hdA.comp p (hproj 0)
  have hd2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (y 2) ^ 2) p := (hproj 2).pow 2
  have hd3 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (y 3) ^ 2) p := (hproj 3).pow 2
  have hpA : partialDeriv 2 (fun y : Fin 4 → ℝ => A (y 0)) p = 0 := by
    rw [partialDeriv_comp_coord 2 0 hdA]
    simp
  have hp2 : partialDeriv 2 (fun y : Fin 4 → ℝ => (y 2) ^ 2) p = 2 * p 2 := by
    have h : HasDerivAt (fun t : ℝ => t ^ 2) (2 * p 2) (p 2) := by
      simpa using hasDerivAt_pow 2 (p 2)
    rw [partialDeriv_comp_coord_of_hasDerivAt 2 2 h]
    simp
  have hp3 : partialDeriv 2 (fun y : Fin 4 → ℝ => (y 3) ^ 2) p = 0 := by
    have h : HasDerivAt (fun t : ℝ => t ^ 2) (2 * p 3) (p 3) := by
      simpa using hasDerivAt_pow 2 (p 3)
    rw [partialDeriv_comp_coord_of_hasDerivAt 2 3 h]
    simp
  change partialDeriv 2 (fun y : Fin 4 → ℝ => A (y 0) * ((y 2) ^ 2 - (y 3) ^ 2)) p = _
  rw [partialDeriv_mul 2 hdA0 (hd2.fun_sub hd3), partialDeriv_sub 2 hd2 hd3, hpA, hp2, hp3]
  ring

private theorem partialDeriv_3_planeWaveProfile {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A)
    (p : Fin 4 → ℝ) :
    partialDeriv 3 (ppWaveProfile (planeWaveProfile A)) p = -2 * A (p 0) * p 3 := by
  have hproj : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y μ) p := fun μ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).differentiableAt
  have hdA : DifferentiableAt ℝ A (p 0) := (hA.differentiable (by norm_num)).differentiableAt
  have hdA0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => A (y 0)) p := hdA.comp p (hproj 0)
  have hd2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (y 2) ^ 2) p := (hproj 2).pow 2
  have hd3 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (y 3) ^ 2) p := (hproj 3).pow 2
  have hpA : partialDeriv 3 (fun y : Fin 4 → ℝ => A (y 0)) p = 0 := by
    rw [partialDeriv_comp_coord 3 0 hdA]
    simp
  have hp2 : partialDeriv 3 (fun y : Fin 4 → ℝ => (y 2) ^ 2) p = 0 := by
    have h : HasDerivAt (fun t : ℝ => t ^ 2) (2 * p 2) (p 2) := by
      simpa using hasDerivAt_pow 2 (p 2)
    rw [partialDeriv_comp_coord_of_hasDerivAt 3 2 h]
    simp
  have hp3 : partialDeriv 3 (fun y : Fin 4 → ℝ => (y 3) ^ 2) p = 2 * p 3 := by
    have h : HasDerivAt (fun t : ℝ => t ^ 2) (2 * p 3) (p 3) := by
      simpa using hasDerivAt_pow 2 (p 3)
    rw [partialDeriv_comp_coord_of_hasDerivAt 3 3 h]
    simp
  change partialDeriv 3 (fun y : Fin 4 → ℝ => A (y 0) * ((y 2) ^ 2 - (y 3) ^ 2)) p = _
  rw [partialDeriv_mul 3 hdA0 (hd2.fun_sub hd3), partialDeriv_sub 3 hd2 hd3, hpA, hp2, hp3]
  ring

private theorem partialDeriv_22_planeWaveProfile {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A)
    (p : Fin 4 → ℝ) :
    partialDeriv 2 (partialDeriv 2 (ppWaveProfile (planeWaveProfile A))) p = 2 * A (p 0) := by
  have hfun : partialDeriv 2 (ppWaveProfile (planeWaveProfile A)) =
      fun y : Fin 4 → ℝ => (2 * A (y 0)) * y 2 :=
    funext fun y => by rw [partialDeriv_2_planeWaveProfile hA y]
  rw [hfun]
  have hproj : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y μ) p := fun μ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).differentiableAt
  have hdA : DifferentiableAt ℝ A (p 0) := (hA.differentiable (by norm_num)).differentiableAt
  have hdA0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => A (y 0)) p := hdA.comp p (hproj 0)
  have hpA : partialDeriv 2 (fun y : Fin 4 → ℝ => 2 * A (y 0)) p = 0 := by
    rw [partialDeriv_const_mul 2 2 hdA0, partialDeriv_comp_coord 2 0 hdA]
    simp
  rw [partialDeriv_mul 2 (hdA0.const_mul 2) (hproj 2), hpA, partialDeriv_coord]
  simp

private theorem partialDeriv_33_planeWaveProfile {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A)
    (p : Fin 4 → ℝ) :
    partialDeriv 3 (partialDeriv 3 (ppWaveProfile (planeWaveProfile A))) p = -2 * A (p 0) := by
  have hfun : partialDeriv 3 (ppWaveProfile (planeWaveProfile A)) =
      fun y : Fin 4 → ℝ => (-2 * A (y 0)) * y 3 :=
    funext fun y => by rw [partialDeriv_3_planeWaveProfile hA y]
  rw [hfun]
  have hproj : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y μ) p := fun μ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).differentiableAt
  have hdA : DifferentiableAt ℝ A (p 0) := (hA.differentiable (by norm_num)).differentiableAt
  have hdA0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => A (y 0)) p := hdA.comp p (hproj 0)
  have hpA : partialDeriv 3 (fun y : Fin 4 → ℝ => -2 * A (y 0)) p = 0 := by
    rw [partialDeriv_const_mul 3 (-2) hdA0, partialDeriv_comp_coord 3 0 hdA]
    simp
  rw [partialDeriv_mul 3 (hdA0.const_mul (-2)) (hproj 3), hpA, partialDeriv_coord]
  simp

/-- The plus-polarized gravitational plane wave `planeWave A` is an exact vacuum solution of the
Einstein field equations (`G_{μν} = 0`) for any `C²` waveform `A(u)`. -/
theorem planeWave_einstein_zero {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A)
    (μ ν : Fin 4) (p : Fin 4 → ℝ) :
    (planeWave A).einstein μ ν p = 0 := by
  refine (ppWave_vacuum_iff (planeWaveProfile_contDiff hA) p).mpr ?_ μ ν
  rw [partialDeriv_22_planeWaveProfile hA p, partialDeriv_33_planeWaveProfile hA p]
  ring

/-- The plus-polarized gravitational plane wave `planeWave A` is Ricci-flat (`R_{μν} = 0`). -/
theorem planeWave_ricci_zero {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A)
    (μ ν : Fin 4) (p : Fin 4 → ℝ) :
    (planeWave A).ricci μ ν p = 0 := by
  unfold planeWave
  rw [← ppWave_einstein (planeWaveProfile_contDiff hA)]
  exact planeWave_einstein_zero hA μ ν p

/-- Exact Riemann component `R¹₂₀₂ = -A(u)` for the plus-polarized plane wave. -/
theorem planeWave_riemann_1202 {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A) (p : Fin 4 → ℝ) :
    (planeWave A).riemann 1 2 0 2 p = -A (p 0) := by
  rw [planeWave, ppWave_riemann (planeWaveProfile_contDiff hA)]
  simp only [true_or, and_self, ↓reduceIte, partialDeriv_22_planeWaveProfile hA p]
  ring

/-- Wherever `A(u) ≠ 0`, `planeWave A` has non-vanishing Riemann curvature `R¹₂₀₂ = -A(u) ≠ 0`
(so it is a genuinely curved, non-flat vacuum spacetime despite `K = 0` and `𝒢 = 0`). -/
theorem planeWave_riemann_nonzero {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A) {p : Fin 4 → ℝ}
    (hAp : A (p 0) ≠ 0) :
    (planeWave A).riemann 1 2 0 2 p ≠ 0 := by
  rw [planeWave_riemann_1202 hA p]
  exact neg_ne_zero.mpr hAp

/-- The Kretschmann scalar of `planeWave A` vanishes identically (`K = 0`). -/
theorem planeWave_kretschmann_zero {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A) (p : Fin 4 → ℝ) :
    (planeWave A).kretschmann p = 0 :=
  ppWave_kretschmann_zero (planeWaveProfile_contDiff hA) p

/-- The 4D Gauss–Bonnet scalar density of `planeWave A` vanishes identically (`𝒢 = 0`). -/
theorem planeWave_gaussBonnetDensity_zero {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A) (p : Fin 4 → ℝ) :
    (planeWave A).gaussBonnetDensity p = 0 :=
  ppWave_gaussBonnetDensity_zero (planeWaveProfile_contDiff hA) p

end PseudoRiemannian
