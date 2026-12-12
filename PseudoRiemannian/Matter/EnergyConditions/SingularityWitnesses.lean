import PseudoRiemannian.Matter.EnergyConditions.Singularity
import PseudoRiemannian.Solutions.Schwarzschild
import PseudoRiemannian.Solutions.FLRW

/-!
# Concrete Witnesses for the Chart-Level Congruence-Breakdown Theorems

This file instantiates the chart-level congruence-breakdown framework from `Singularity.lean`
(the file name is historical) on two exact solutions of General Relativity. These are witnesses
for the local focusing/caustic statements, NOT proofs of spacetime singularities or geodesic
incompleteness. The renamed `schwarzschild_interior_trapped_null_pair`,
`flrw_caustic_bound`, `flrw_caustic_bound_of_sec` were formerly
`schwarzschild_interior_trapped_surface`, `flrw_hawking_caustic_bound`,
`flrw_hawking_caustic_bound_of_sec`; the old names are kept as deprecated aliases.

1. **Schwarzschild interior (`0 < r < 2M`) trapped null pair**:
   * `schwarzschildNullPlus`, `schwarzschildNullMinus`, `schwarzschildNull`:
     explicit radial affine null congruences `k_± = (∓ f(r)⁻¹, -1, 0, 0)`.
   * `schwarzschildNull_isTwistFreeAffineNull`: both congruences are `C^2`, null, nonvanishing,
     closed-`k♭` (stronger than hypersurface orthogonal), and affinely parameterized null
     geodesics on `schwarzschildDomain M`.
   * `schwarzschildNull_expansion`, `schwarzschildNullPlus_expansion`,
     `schwarzschildNullMinus_expansion`: exact optical expansion `θ_± = -2 / r < 0`.
   * `schwarzschild_interior_both_future_directed`: on `schwarzschildInterior M`, `-∂_r` is
     timelike and BOTH `k_+` and `k_-` have strictly negative inner product with `-∂_r`
     (future-directed only for the black-hole time orientation, which is not encoded).
   * `schwarzschildNull_integral_curve_bound`: every integral curve on `[0, T]` has
     `γ t 1 = γ 0 1 - t` and satisfies `T < γ 0 1 = -2 / θ_±(γ 0)`.
   * `schwarzschild_interior_trapped_null_pair`: `IsTrappedNullPair` on the open interior region
     `schwarzschildInterior M` (not a sphere, not a closed trapped surface) + failure of
     future-completeness (chart-level) of both radial null fields.

2. **Contracting FLRW caustic-bound witness**:
   * `flrwComoving`, `flrwComoving_smooth`, `flrwComoving_unitTimelike`, `flrwComoving_geodesic`,
     `flrwComoving_expansion`: the comoving observer congruence `u = ∂_t` has exact expansion
     `θ = 3 a'(t) / a(t) = 3 H(t)`.
   * `flrw_accel_nonpos_of_sec`: Friedmann (`Λ = 0`) + 4D SEC (`0 ≤ ρ + 3 p`) implies `a'' ≤ 0`.
   * `flrw_caustic_bound` and `flrw_caustic_bound_of_sec`: no smooth `a > 0` contracting solution
     with `a'' ≤ 0` on `[t₀, t₀ + T]` can extend to `T ≥ -a(t₀) / a'(t₀) = -3 / θ(x₀)`
     (`= -1 / H₀`), with the Friedmann equations and `ρ + 3 p ≥ 0` taken as hypotheses.
   * `flrw_no_global_future_extension`: ODE statement that no such scale factor exists on
     `[t₀, ∞)`.
-/

namespace PseudoRiemannian

open scoped ContDiff

/-! ### 1. Schwarzschild interior (`0 < r < 2M`) trapped null pair -/

section SchwarzschildTrappedSurface

/-- Outgoing radial affine null vector field in Schwarzschild coordinates `(t, r, θ, φ)`:
`k_+ = (-(1 - 2M/r)⁻¹, -1, 0, 0) = ((-f)⁻¹, -1, 0, 0)`.
Inside the horizon (`0 < r < 2M`, where `f < 0`), `k_+` points toward decreasing `r`
(`k^r = -1`; future-directed in the black-hole time orientation, not encoded) with expansion
`θ_+ = -2 / r < 0`. -/
noncomputable def schwarzschildNullPlus (M : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-(1 - 2 * M / x 1)⁻¹, -1, 0, 0]

/-- Incoming radial affine null vector field in Schwarzschild coordinates `(t, r, θ, φ)`:
`k_- = ((1 - 2M/r)⁻¹, -1, 0, 0) = (-(-f)⁻¹, -1, 0, 0)`.
Inside the horizon (`0 < r < 2M`, where `f < 0`), `k_-` also points toward decreasing `r`
(`k^r = -1`; future-directed in the black-hole time orientation, not encoded) with expansion
`θ_- = -2 / r < 0`. -/
noncomputable def schwarzschildNullMinus (M : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(1 - 2 * M / x 1)⁻¹, -1, 0, 0]

/-- Unified signed radial null vector field `k_s = (s * (1 - 2M/r)⁻¹, -1, 0, 0)` for `s ∈ {-1, 1}`. -/
noncomputable def schwarzschildNull (M s : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![s * (1 - 2 * M / x 1)⁻¹, -1, 0, 0]

private theorem schwarzschildNullPlus_eq (M : ℝ) :
    schwarzschildNullPlus M = schwarzschildNull M (-1) := by
  ext x μ
  fin_cases μ <;> simp [schwarzschildNullPlus, schwarzschildNull]

private theorem schwarzschildNullMinus_eq (M : ℝ) :
    schwarzschildNullMinus M = schwarzschildNull M 1 := by
  ext x μ
  fin_cases μ <;> simp [schwarzschildNullMinus, schwarzschildNull]

/-- `schwarzschildNull M s` is `C^2` on `schwarzschildDomain M`. -/
private theorem schwarzschildNull_smooth (M s : ℝ) (α : Fin 4) :
    ContDiffOn ℝ 2 (fun y => schwarzschildNull M s y α) (schwarzschildDomain M) := by
  fin_cases α
  · have hr : ContDiffOn ℝ 2 (fun y : Fin 4 → ℝ => y 1) (schwarzschildDomain M) :=
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1).contDiffOn
    have hf : ContDiffOn ℝ 2 (fun y : Fin 4 → ℝ => 1 - 2 * M / y 1) (schwarzschildDomain M) :=
      contDiffOn_const.sub (contDiffOn_const.div hr fun _ hy => hy.1.ne')
    simpa [schwarzschildNull] using contDiffOn_const.mul (hf.inv fun _ hy => hy.2.1)
  · simpa [schwarzschildNull] using
      (contDiffOn_const : ContDiffOn ℝ 2 (fun _ : Fin 4 → ℝ => (-1 : ℝ)) (schwarzschildDomain M))
  · simpa [schwarzschildNull] using
      (contDiffOn_const : ContDiffOn ℝ 2 (fun _ : Fin 4 → ℝ => (0 : ℝ)) (schwarzschildDomain M))
  · simpa [schwarzschildNull] using
      (contDiffOn_const : ContDiffOn ℝ 2 (fun _ : Fin 4 → ℝ => (0 : ℝ)) (schwarzschildDomain M))

/-- `schwarzschildNull M s` is null on `schwarzschildDomain M` whenever `s ^ 2 = 1`. -/
private theorem schwarzschildNull_isNull {M s : ℝ} (hs : s ^ 2 = 1) {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).IsNull x (schwarzschildNull M s x) := by
  have hf : 1 - 2 * M / x 1 ≠ 0 := hx.2.1
  unfold MetricField.IsNull MetricField.inner
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, schwarzschild, DiagonalMetric.toMetricField_val,
    Matrix.diagonal_apply, schwarzschildDiag_diag_0, schwarzschildDiag_diag_1,
    schwarzschildNull, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add]
  have h1 : -(1 - 2 * M / x 1) * (s * (1 - 2 * M / x 1)⁻¹) * (s * (1 - 2 * M / x 1)⁻¹) +
      (1 - 2 * M / x 1)⁻¹ * (-1) * (-1) = (1 - s ^ 2) * (1 - 2 * M / x 1)⁻¹ := by
    field_simp [hf]
    ring
  rw [h1, hs]
  ring

/-- `schwarzschildNull M s` is nonvanishing everywhere. -/
private theorem schwarzschildNull_ne_zero (M s : ℝ) (x : Fin 4 → ℝ) :
    schwarzschildNull M s x ≠ 0 := by
  intro h0
  have h1 := congrFun h0 1
  simp [schwarzschildNull] at h1

/-- Lowered 1-form of `schwarzschildNull M s` on `schwarzschildDomain M`:
`(k_s)_0 = -s`, `(k_s)_1 = -(1 - 2M/r)⁻¹`, `(k_s)_2 = 0`, `(k_s)_3 = 0`. -/
private theorem schwarzschildNull_lowerVec {M s : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain M) (α : Fin 4) :
    (schwarzschild M).lowerVec (schwarzschildNull M s) α x =
      match α with
      | ⟨0, _⟩ => -s
      | ⟨1, _⟩ => -(1 - 2 * M / x 1)⁻¹
      | ⟨2, _⟩ => 0
      | ⟨3, _⟩ => 0 := by
  have hf : 1 - 2 * M / x 1 ≠ 0 := hx.2.1
  unfold MetricField.lowerVec
  rw [Fin.sum_univ_four]
  have hcases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := fun i => by fin_cases i <;> simp
  rcases hcases α with rfl | rfl | rfl | rfl
  · simp only [schwarzschild, DiagonalMetric.toMetricField_val, Matrix.diagonal_apply,
      schwarzschildDiag_diag_0, schwarzschildNull, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero]
    field_simp [hf]
  · simp only [schwarzschild, DiagonalMetric.toMetricField_val, Matrix.diagonal_apply,
      schwarzschildDiag_diag_1, schwarzschildNull, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_mul, mul_zero, add_zero,
      zero_add]
    ring
  · simp [schwarzschild, DiagonalMetric.toMetricField_val, schwarzschildNull]
  · simp [schwarzschild, DiagonalMetric.toMetricField_val, schwarzschildNull]

/-- The lowered 1-form of `schwarzschildNull M s` is closed (`∂_β k_α = ∂_α k_β`) on
`schwarzschildDomain M` (it is the exact gradient of the Eddington–Finkelstein null coordinate). -/
private theorem schwarzschildNull_closed (M s : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain M) (α β : Fin 4) :
    partialDeriv β ((schwarzschild M).lowerVec (schwarzschildNull M s) α) x =
      partialDeriv α ((schwarzschild M).lowerVec (schwarzschildNull M s) β) x := by
  have h0 : ∀ γ : Fin 4,
      partialDeriv γ ((schwarzschild M).lowerVec (schwarzschildNull M s) 0) x = 0 := by
    intro γ
    rw [partialDeriv_congr_on γ (isOpen_schwarzschildDomain M) hx
      (fun y hy => schwarzschildNull_lowerVec hy 0)]
    exact partialDeriv_const γ (-s) x
  have h2 : ∀ γ : Fin 4,
      partialDeriv γ ((schwarzschild M).lowerVec (schwarzschildNull M s) 2) x = 0 := by
    intro γ
    rw [partialDeriv_congr_on γ (isOpen_schwarzschildDomain M) hx
      (fun y hy => schwarzschildNull_lowerVec hy 2)]
    exact partialDeriv_const γ 0 x
  have h3 : ∀ γ : Fin 4,
      partialDeriv γ ((schwarzschild M).lowerVec (schwarzschildNull M s) 3) x = 0 := by
    intro γ
    rw [partialDeriv_congr_on γ (isOpen_schwarzschildDomain M) hx
      (fun y hy => schwarzschildNull_lowerVec hy 3)]
    exact partialDeriv_const γ 0 x
  have h1 : ∀ γ : Fin 4, γ ≠ 1 →
      partialDeriv γ ((schwarzschild M).lowerVec (schwarzschildNull M s) 1) x = 0 := by
    intro γ hγ
    rw [partialDeriv_congr_on γ (isOpen_schwarzschildDomain M) hx
      (fun y hy => schwarzschildNull_lowerVec hy 1)]
    have hdiff_f : DifferentiableAt ℝ (fun r : ℝ => 1 - 2 * M / r) (x 1) :=
      (differentiableAt_const (1 : ℝ)).fun_sub
        ((differentiableAt_const (2 * M)).fun_div differentiableAt_id hx.1.ne')
    have hdiff : DifferentiableAt ℝ (fun r : ℝ => -(1 - 2 * M / r)⁻¹) (x 1) :=
      (hdiff_f.inv hx.2.1).neg
    rw [partialDeriv_comp_coord (φ := fun r : ℝ => -(1 - 2 * M / r)⁻¹) γ 1 hdiff]
    simp [hγ.symm]
  by_cases hαβ : α = β
  · subst hαβ; rfl
  · have hcases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := fun i => by fin_cases i <;> simp
    rcases hcases α with rfl | rfl | rfl | rfl <;>
      rcases hcases β with rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl hαβ
        | simp [h0, h1, h2, h3]

/-- Exact optical expansion of `schwarzschildNull M s` on `schwarzschildDomain M`:
`θ = ∇_μ k_s^μ = -2 / r`. -/
theorem schwarzschildNull_expansion (M s : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).nullExpansion (schwarzschildNull M s) x = -2 / x 1 := by
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : 1 - 2 * M / x 1 ≠ 0 := hx.2.1
  have hp0 : partialDeriv 0 (fun y => schwarzschildNull M s y 0) x = 0 := by
    have hdiff_f : DifferentiableAt ℝ (fun r : ℝ => 1 - 2 * M / r) (x 1) :=
      (differentiableAt_const (1 : ℝ)).fun_sub
        ((differentiableAt_const (2 * M)).fun_div differentiableAt_id hr)
    have hdiff : DifferentiableAt ℝ (fun r : ℝ => s * (1 - 2 * M / r)⁻¹) (x 1) :=
      (differentiableAt_const s).fun_mul (hdiff_f.inv hf)
    change partialDeriv 0 (fun y : Fin 4 → ℝ => s * (1 - 2 * M / y 1)⁻¹) x = 0
    rw [partialDeriv_comp_coord (φ := fun r : ℝ => s * (1 - 2 * M / r)⁻¹) 0 1 hdiff]
    simp
  have hp1 : partialDeriv 1 (fun y => schwarzschildNull M s y 1) x = 0 :=
    partialDeriv_const 1 (-1) x
  have hp2 : partialDeriv 2 (fun y => schwarzschildNull M s y 2) x = 0 :=
    partialDeriv_const 2 0 x
  have hp3 : partialDeriv 3 (fun y => schwarzschildNull M s y 3) x = 0 :=
    partialDeriv_const 3 0 x
  have hΓ000 : (schwarzschild M).christoffel 0 0 0 x = 0 :=
    schwarzschild_christoffel_eq_zero hx (by
      simp [schwarzschildChristoffelSupport, staticSphericalChristoffelSupport])
  have hΓ110 : (schwarzschild M).christoffel 1 1 0 x = 0 :=
    schwarzschild_christoffel_eq_zero hx (by
      simp [schwarzschildChristoffelSupport, staticSphericalChristoffelSupport])
  have hΓ220 : (schwarzschild M).christoffel 2 2 0 x = 0 :=
    schwarzschild_christoffel_eq_zero hx (by
      simp [schwarzschildChristoffelSupport, staticSphericalChristoffelSupport])
  have hΓ330 : (schwarzschild M).christoffel 3 3 0 x = 0 :=
    schwarzschild_christoffel_eq_zero hx (by
      simp [schwarzschildChristoffelSupport, staticSphericalChristoffelSupport])
  unfold MetricField.nullExpansion MetricField.covDerivVector
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, hp0, hp1, hp2, hp3, hΓ000, hΓ110, hΓ220, hΓ330,
    schwarzschild_christoffel_0_0_1 hx, schwarzschild_christoffel_1_1_1 hx,
    schwarzschild_christoffel_2_2_1 hx, schwarzschild_christoffel_3_3_1 hx]
  simp only [schwarzschildNull, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, mul_zero, zero_mul, add_zero, zero_add]
  field_simp [hr, hf]
  ring

/-- `schwarzschildNull M s` (`s^2 = 1`) is a `C^2` closed-`k♭` ("twist-free" in the strong sense
of `IsTwistFreeAffineNullCongruence`) nonvanishing affinely parameterized null geodesic
congruence on `schwarzschildDomain M`. -/
theorem schwarzschildNull_isTwistFreeAffineNull {M s : ℝ} (hs : s ^ 2 = 1) :
    (schwarzschild M).IsTwistFreeAffineNullCongruence (schwarzschildNull M s) := by
  have hpair := (schwarzschild M).twistFree_and_geodesic_of_closed_null
    (schwarzschild_isSmooth M 1)
    (fun α => (schwarzschildNull_smooth M s α).of_le (by norm_num))
    (fun _ hy => schwarzschildNull_isNull hs hy)
    (fun _ hy α β => schwarzschildNull_closed M s hy α β)
  exact
    { smooth := schwarzschildNull_smooth M s
      null := fun _ hy => schwarzschildNull_isNull hs hy
      nonvanishing := fun y _ => schwarzschildNull_ne_zero M s y
      geodesic := hpair.2
      twist_free := hpair.1 }

/-- Exact optical expansion of `schwarzschildNullPlus`: `θ_+ = -2 / r`. -/
theorem schwarzschildNullPlus_expansion (M : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).nullExpansion (schwarzschildNullPlus M) x = -2 / x 1 := by
  rw [schwarzschildNullPlus_eq]
  exact schwarzschildNull_expansion M (-1) hx

/-- Exact optical expansion of `schwarzschildNullMinus`: `θ_- = -2 / r`. -/
theorem schwarzschildNullMinus_expansion (M : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).nullExpansion (schwarzschildNullMinus M) x = -2 / x 1 := by
  rw [schwarzschildNullMinus_eq]
  exact schwarzschildNull_expansion M 1 hx

/-- Inside the Schwarzschild horizon (`0 < r < 2M`), the inward radial vector `-∂_r` is timelike
and BOTH `k_+` and `k_-` have strictly negative inner product with `-∂_r` (so both lie in the same
half of the light cone as `-∂_r`; they are future-directed if `-∂_r` is taken as future-pointing,
i.e. for the black-hole time orientation, which is a convention here, not encoded). -/
theorem schwarzschild_interior_both_future_directed {M : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildInterior M) :
    (schwarzschild M).IsTimelike x ![0, -1, 0, 0] ∧
    (schwarzschild M).inner x ![0, -1, 0, 0] (schwarzschildNullPlus M x) < 0 ∧
    (schwarzschild M).inner x ![0, -1, 0, 0] (schwarzschildNullMinus M x) < 0 := by
  have hf_neg : 1 - 2 * M / x 1 < 0 := by
    have hgt : 1 < 2 * M / x 1 := (one_lt_div hx.1).mpr hx.2.1
    linarith
  have hinv_neg : (1 - 2 * M / x 1)⁻¹ < 0 := inv_lt_zero.mpr hf_neg
  have h1 : (schwarzschild M).inner x ![0, -1, 0, 0] ![0, -1, 0, 0] = (1 - 2 * M / x 1)⁻¹ := by
    unfold MetricField.inner
    rw [Fin.sum_univ_four]
    simp [Fin.sum_univ_four, schwarzschild, DiagonalMetric.toMetricField_val,
      schwarzschildDiag_diag_1]
  have h2 : (schwarzschild M).inner x ![0, -1, 0, 0] (schwarzschildNullPlus M x) =
      (1 - 2 * M / x 1)⁻¹ := by
    unfold MetricField.inner
    rw [Fin.sum_univ_four]
    simp [Fin.sum_univ_four, schwarzschild, DiagonalMetric.toMetricField_val,
      schwarzschildDiag_diag_1, schwarzschildNullPlus]
  have h3 : (schwarzschild M).inner x ![0, -1, 0, 0] (schwarzschildNullMinus M x) =
      (1 - 2 * M / x 1)⁻¹ := by
    unfold MetricField.inner
    rw [Fin.sum_univ_four]
    simp [Fin.sum_univ_four, schwarzschild, DiagonalMetric.toMetricField_val,
      schwarzschildDiag_diag_1, schwarzschildNullMinus]
  exact ⟨by unfold MetricField.IsTimelike; linarith, by linarith, by linarith⟩

/-- Any integral curve `γ` of `schwarzschildNull M s` on `[0, T]` (`0 ≤ T`) staying in
`schwarzschildDomain M` has radial coordinate `γ t 1 = γ 0 1 - t` and must satisfy
`T < γ 0 1 = -2 / θ(γ 0)` (the 4D null caustic bound `T < -2 / θ₀` is saturated as an equality
for `γ 0 1`). -/
theorem schwarzschildNull_integral_curve_bound {M s T : ℝ} (hT : 0 ≤ T)
    {γ : ℝ → Fin 4 → ℝ}
    (hγ : ∀ t ∈ Set.Icc 0 T,
      γ t ∈ schwarzschildDomain M ∧ HasDerivAt γ (schwarzschildNull M s (γ t)) t) :
    (∀ t ∈ Set.Icc 0 T, γ t 1 = γ 0 1 - t) ∧
    T < γ 0 1 ∧
    γ 0 1 = -2 / (schwarzschild M).nullExpansion (schwarzschildNull M s) (γ 0) := by
  have hφ_has : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun r => γ r 1 + r) 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun r => γ r 1) (schwarzschildNull M s (γ t) 1) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt.comp_hasDerivAt t
        (hγ t ht).2
    have hval : schwarzschildNull M s (γ t) 1 = -1 := by simp [schwarzschildNull]
    rw [hval] at h1
    simpa using h1.fun_add (hasDerivAt_id t)
  have hconst : ∀ t ∈ Set.Icc 0 T, γ t 1 + t = γ 0 1 := by
    intro t ht
    have hcont : ContinuousOn (fun r => γ r 1 + r) (Set.Icc 0 T) :=
      fun r hr => (hφ_has r hr).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (fun r => γ r 1 + r) (interior (Set.Icc 0 T)) :=
      fun r hr => (hφ_has r (interior_subset hr)).differentiableAt.differentiableWithinAt
    have hzero : ∀ r ∈ interior (Set.Icc 0 T), deriv (fun s => γ s 1 + s) r = 0 :=
      fun r hr => (hφ_has r (interior_subset hr)).deriv
    have hmono : MonotoneOn (fun r => γ r 1 + r) (Set.Icc 0 T) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hcont hdiff
        (fun r hr => le_of_eq (hzero r hr).symm)
    have hanti : AntitoneOn (fun r => γ r 1 + r) (Set.Icc 0 T) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont hdiff
        (fun r hr => le_of_eq (hzero r hr))
    have hle1 : γ 0 1 + 0 ≤ γ t 1 + t := hmono (Set.left_mem_Icc.mpr hT) ht ht.1
    have hle2 : γ t 1 + t ≤ γ 0 1 + 0 := hanti (Set.left_mem_Icc.mpr hT) ht ht.1
    linarith
  have hradial : ∀ t ∈ Set.Icc 0 T, γ t 1 = γ 0 1 - t := fun t ht => by
    linarith [hconst t ht]
  have hT_pos : 0 < γ T 1 := (hγ T (Set.right_mem_Icc.mpr hT)).1.1
  have hT_lt : T < γ 0 1 := by linarith [hradial T (Set.right_mem_Icc.mpr hT)]
  have h0_mem : γ 0 ∈ schwarzschildDomain M := (hγ 0 (Set.left_mem_Icc.mpr hT)).1
  have hθ0 := schwarzschildNull_expansion M s h0_mem
  have hr0 : γ 0 1 ≠ 0 := h0_mem.1.ne'
  have hsat : γ 0 1 = -2 / (schwarzschild M).nullExpansion (schwarzschildNull M s) (γ 0) := by
    rw [hθ0]
    field_simp [hr0]
  exact ⟨hradial, hT_lt, hsat⟩

/-- **Schwarzschild interior trapped null pair witness**:
the open interior region `S = schwarzschildInterior M` (`0 < r < 2M`, `sin θ ≠ 0`; not a sphere
and not a closed trapped surface) carries the radial affine null fields
`schwarzschildNullPlus M`, `schwarzschildNullMinus M` (`k^r = -1`; future-directed only if the
interior is time-oriented as the black-hole region, which the library does not encode) forming an
`IsTrappedNullPair` with `θ_+ = θ_- = -2 / r < 0`, and neither field admits a future-complete
integral curve in `schwarzschildDomain M` (chart-level breakdown, not a singularity theorem). -/
theorem schwarzschild_interior_trapped_null_pair (M : ℝ) :
    (schwarzschild M).IsTrappedNullPair (schwarzschildInterior M)
      (schwarzschildNullPlus M) (schwarzschildNullMinus M) ∧
    (∀ x ∈ schwarzschildInterior M,
      (schwarzschild M).nullExpansion (schwarzschildNullPlus M) x = -2 / x 1 ∧
      (schwarzschild M).nullExpansion (schwarzschildNullMinus M) x = -2 / x 1) ∧
    (∀ γ : ℝ → Fin 4 → ℝ, γ 0 ∈ schwarzschildInterior M →
      ¬ (schwarzschild M).IsFutureCompleteCongruence (schwarzschildNullPlus M) γ ∧
      ¬ (schwarzschild M).IsFutureCompleteCongruence (schwarzschildNullMinus M) γ) := by
  have hpair : (schwarzschild M).IsTrappedNullPair (schwarzschildInterior M)
      (schwarzschildNullPlus M) (schwarzschildNullMinus M) :=
    { kPlus_cong := by
        rw [schwarzschildNullPlus_eq]
        exact schwarzschildNull_isTwistFreeAffineNull (by norm_num)
      kMinus_cong := by
        rw [schwarzschildNullMinus_eq]
        exact schwarzschildNull_isTwistFreeAffineNull (by norm_num)
      transverse := fun x hx => by
        have hr : 0 < x 1 := hx.1
        have hf : 1 - 2 * M / x 1 < 0 := by
          have : 2 * M / x 1 > 1 := by
            rw [gt_iff_lt, one_lt_div hr]
            exact hx.2.1
          linarith
        have hinner : (schwarzschild M).inner x
            (schwarzschildNullPlus M x) (schwarzschildNullMinus M x) =
            2 / (1 - 2 * M / x 1) := by
          simp [MetricField.inner, schwarzschild, schwarzschildDiag, staticSphericalDiag,
            DiagonalMetric.toMetricField, schwarzschildNullPlus, schwarzschildNullMinus,
            Fin.sum_univ_four]
          have hfne : 1 - 2 * M / x 1 ≠ 0 := hf.ne
          have hsub : 2 * M / x 1 - 1 = -(1 - 2 * M / x 1) := by ring
          rw [hsub]
          generalize (1 - 2 * M / x 1) = f at hfne ⊢
          field_simp [hfne]
          ring
        rw [hinner]
        exact div_neg_of_pos_of_neg (by norm_num) hf
      thetaPlus_neg := fun x hx => by
        rw [schwarzschildNullPlus_expansion M (mem_schwarzschildDomain_of_interior hx)]
        exact div_neg_of_neg_of_pos (by norm_num) hx.1
      thetaMinus_neg := fun x hx => by
        rw [schwarzschildNullMinus_expansion M (mem_schwarzschildDomain_of_interior hx)]
        exact div_neg_of_neg_of_pos (by norm_num) hx.1 }
  refine ⟨hpair, fun x hx =>
    ⟨schwarzschildNullPlus_expansion M (mem_schwarzschildDomain_of_interior hx),
     schwarzschildNullMinus_expansion M (mem_schwarzschildDomain_of_interior hx)⟩,
    fun γ hγ0 => ⟨?_, ?_⟩⟩
  · intro hcomp
    have hT : 0 ≤ γ 0 1 := hγ0.1.le
    have hbound := schwarzschildNull_integral_curve_bound (M := M) (s := -1) hT
      (fun t ht => by
        rw [← schwarzschildNullPlus_eq]
        exact hcomp t ht.1)
    exact lt_irrefl (γ 0 1) hbound.2.1
  · intro hcomp
    have hT : 0 ≤ γ 0 1 := hγ0.1.le
    have hbound := schwarzschildNull_integral_curve_bound (M := M) (s := 1) hT
      (fun t ht => by
        rw [← schwarzschildNullMinus_eq]
        exact hcomp t ht.1)
    exact lt_irrefl (γ 0 1) hbound.2.1

@[deprecated (since := "2026-12-08")]
alias schwarzschild_interior_trapped_surface := schwarzschild_interior_trapped_null_pair

end SchwarzschildTrappedSurface

/-! ### 2. Contracting FLRW caustic-bound witness (scale-factor ODE and comoving congruence) -/

section FLRWCausticWitness

/-- The comoving observer congruence `u = ∂_t = (1, 0, 0, 0)` on 4D FLRW spacetime. -/
def flrwComoving (_ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![1, 0, 0, 0]

/-- The comoving congruence `flrwComoving` is `C^2` on `flrwDomain a k`. -/
theorem flrwComoving_smooth (a : ℝ → ℝ) (k : ℝ) (α : Fin 4) :
    ContDiffOn ℝ 2 (fun y => flrwComoving y α) (flrwDomain a k) :=
  contDiffOn_const

/-- The comoving congruence `flrwComoving` is unit timelike (`g(u, u) = -1`) on `flrwDomain a k`. -/
theorem flrwComoving_unitTimelike {a : ℝ → ℝ} {k : ℝ} (ha : ContDiff ℝ 2 a)
    {x : Fin 4 → ℝ} :
    (flrw a k ha).IsUnitTimelike flrwComoving x := by
  unfold MetricField.IsUnitTimelike
  rw [Fin.sum_univ_four]
  simp [Fin.sum_univ_four, flrw, DiagonalMetric.toMetricField_val, flrwDiag_diag_0, flrwComoving]

/-- The comoving congruence `flrwComoving` is geodesic (`a^α = u^ν ∇_ν u^α = 0`) on
`flrwDomain a k`. -/
theorem flrwComoving_geodesic {a : ℝ → ℝ} {k : ℝ} (ha : ContDiff ℝ 2 a)
    {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) (α : Fin 4) :
    (flrw a k ha).congruenceAccel flrwComoving α x = 0 := by
  unfold MetricField.congruenceAccel MetricField.velGrad MetricField.covDerivVector
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, flrwComoving, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue, partialDeriv_const, flrw_christoffel_i00_eq_zero hx,
    mul_zero, zero_mul, add_zero, zero_add]

/-- The expansion of the FLRW comoving congruence is `θ = 3 a'(t) / a(t) = 3 H(t)`. -/
theorem flrwComoving_expansion {a : ℝ → ℝ} {k : ℝ} (ha : ContDiff ℝ 2 a)
    {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).congruenceExpansion flrwComoving x = 3 * deriv a (x 0) / a (x 0) := by
  unfold MetricField.congruenceExpansion MetricField.velGrad MetricField.covDerivVector
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, flrwComoving, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue, partialDeriv_const,
    flrw_christoffel_00_eq_zero hx 0, flrw_christoffel_110 hx,
    flrw_christoffel_220 hx, flrw_christoffel_330 hx,
    mul_zero, add_zero, zero_add, mul_one]
  ring

/-- **Friedmann deceleration from SEC**: for a 4D FLRW perfect fluid solving the Friedmann equations
with `Λ = 0` (`3 ((a')² + k) / a² = κ² ρ` and `-(2 a'' / a + ((a')² + k) / a²) = κ² p`),
`a(t) > 0` and the 4D SEC inequality `0 ≤ ρ + 3 p` imply `a''(t) ≤ 0`. -/
theorem flrw_accel_nonpos_of_sec {a : ℝ → ℝ} {k t ρ p κ : ℝ}
    (ha_pos : 0 < a t)
    (hF1 : 3 * (deriv a t ^ 2 + k) / a t ^ 2 = κ ^ 2 * ρ)
    (hF2 : -(2 * deriv (deriv a) t / a t + (deriv a t ^ 2 + k) / a t ^ 2) = κ ^ 2 * p)
    (hsec : 0 ≤ ρ + 3 * p) :
    deriv (deriv a) t ≤ 0 := by
  have hcomb : -6 * deriv (deriv a) t / a t = κ ^ 2 * (ρ + 3 * p) := by
    calc
      -6 * deriv (deriv a) t / a t
        = 3 * (deriv a t ^ 2 + k) / a t ^ 2 +
            3 * (-(2 * deriv (deriv a) t / a t + (deriv a t ^ 2 + k) / a t ^ 2)) := by ring
      _ = κ ^ 2 * ρ + 3 * (κ ^ 2 * p) := by rw [hF1, hF2]
      _ = κ ^ 2 * (ρ + 3 * p) := by ring
  have hnonneg : 0 ≤ -6 * deriv (deriv a) t / a t := by
    rw [hcomb]
    exact mul_nonneg (sq_nonneg κ) hsec
  have hmul : 0 ≤ -6 * deriv (deriv a) t := by
    have := mul_nonneg hnonneg ha_pos.le
    rwa [div_mul_cancel₀ _ ha_pos.ne'] at this
  linarith

/-- **Contracting FLRW caustic bound**:
for any `C^2` scale factor `a : ℝ → ℝ` with `a t > 0` and `a'' t ≤ 0` on `[t₀, t₀ + T]` (`0 ≤ T`)
and initial contraction `a'(t₀) < 0`, the positive scale-factor solution cannot extend past the
Hubble time `-a(t₀) / a'(t₀) = -1 / H(t₀)`: necessarily `T < -a t₀ / deriv a t₀`. This is an ODE
statement about the scale factor (equivalently, the comoving congruence), not about spacetime
singularities. -/
theorem flrw_caustic_bound {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a)
    {t₀ T : ℝ} (hT : 0 ≤ T)
    (ha_pos : ∀ t ∈ Set.Icc t₀ (t₀ + T), 0 < a t)
    (ha'_neg : deriv a t₀ < 0)
    (ha''_nonpos : ∀ t ∈ Set.Icc t₀ (t₀ + T), deriv (deriv a) t ≤ 0) :
    T < -a t₀ / deriv a t₀ := by
  have ha_diff : ∀ t : ℝ, DifferentiableAt ℝ a t :=
    fun t => (ha.differentiable (by norm_num)).differentiableAt
  have ha'_diff : ∀ t : ℝ, DifferentiableAt ℝ (deriv a) t := by
    have h1 : ContDiff ℝ 1 (deriv a) := (contDiff_succ_iff_deriv.mp ha).2.2
    exact fun t => (h1.differentiable one_ne_zero).differentiableAt
  have hanti_a' : AntitoneOn (deriv a) (Set.Icc t₀ (t₀ + T)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₀ (t₀ + T))
      (fun t _ => (ha'_diff t).continuousAt.continuousWithinAt)
      (fun t _ => (ha'_diff t).differentiableWithinAt)
      (fun t ht => ha''_nonpos t (interior_subset ht))
  let φ : ℝ → ℝ := fun t => a t - deriv a t₀ * (t - t₀)
  have hφ_has : ∀ t : ℝ, HasDerivAt φ (deriv a t - deriv a t₀) t := by
    intro t
    have hlin : HasDerivAt (fun s => deriv a t₀ * (s - t₀)) (deriv a t₀) t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (deriv a t₀)
    exact (ha_diff t).hasDerivAt.sub hlin
  have hanti_φ : AntitoneOn φ (Set.Icc t₀ (t₀ + T)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₀ (t₀ + T))
      (fun t _ => (hφ_has t).continuousAt.continuousWithinAt)
      (fun t _ => (hφ_has t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hφ_has t).deriv]
        have hle : deriv a t ≤ deriv a t₀ :=
          hanti_a' (Set.left_mem_Icc.mpr (by linarith)) (interior_subset ht) (interior_subset ht).1
        linarith)
  have hφ_le : φ (t₀ + T) ≤ φ t₀ :=
    hanti_φ (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith)) (by linarith)
  dsimp [φ] at hφ_le
  have haT_pos : 0 < a (t₀ + T) := ha_pos (t₀ + T) (Set.right_mem_Icc.mpr (by linarith))
  have hlin_lt : 0 < a t₀ + deriv a t₀ * T := by linarith
  have hneg_pos : 0 < -deriv a t₀ := by linarith
  have hmul : (-deriv a t₀) * T < a t₀ := by linarith
  have hdiv : T < a t₀ / (-deriv a t₀) := (lt_div_iff₀' hneg_pos).mpr hmul
  rwa [div_neg, ← neg_div] at hdiv

@[deprecated (since := "2026-12-08")]
alias flrw_hawking_caustic_bound := flrw_caustic_bound

/-- **Contracting FLRW caustic bound from Friedmann + SEC**:
combining `flrwComoving_expansion`, `flrw_accel_nonpos_of_sec`, and `flrw_caustic_bound`,
with the Friedmann equations (`Λ = 0`) and SEC (`0 ≤ ρ + 3 p`) as hypotheses on `[t₀, t₀ + T]`,
a contracting 4D FLRW scale factor satisfies `T < -a t₀ / a' t₀ = -3 / θ(x₀) = -1 / H₀` for the
comoving congruence. Statement about the scale-factor ODE and congruence only. -/
theorem flrw_caustic_bound_of_sec {a : ℝ → ℝ} {k : ℝ} (ha : ContDiff ℝ 2 a)
    {t₀ T κ : ℝ} (hT : 0 ≤ T) {ρ p : ℝ → ℝ}
    (ha_pos : ∀ t ∈ Set.Icc t₀ (t₀ + T), 0 < a t)
    (ha'_neg : deriv a t₀ < 0)
    (hF1 : ∀ t ∈ Set.Icc t₀ (t₀ + T), 3 * (deriv a t ^ 2 + k) / a t ^ 2 = κ ^ 2 * ρ t)
    (hF2 : ∀ t ∈ Set.Icc t₀ (t₀ + T),
      -(2 * deriv (deriv a) t / a t + (deriv a t ^ 2 + k) / a t ^ 2) = κ ^ 2 * p t)
    (hsec : ∀ t ∈ Set.Icc t₀ (t₀ + T), 0 ≤ ρ t + 3 * p t)
    {x₀ : Fin 4 → ℝ} (hx₀ : x₀ ∈ flrwDomain a k) (hx₀_t : x₀ 0 = t₀) :
    T < -3 / (flrw a k ha).congruenceExpansion flrwComoving x₀ := by
  have ha'' : ∀ t ∈ Set.Icc t₀ (t₀ + T), deriv (deriv a) t ≤ 0 :=
    fun t ht => flrw_accel_nonpos_of_sec (ha_pos t ht) (hF1 t ht) (hF2 t ht) (hsec t ht)
  have hbound : T < -a t₀ / deriv a t₀ :=
    flrw_caustic_bound ha hT ha_pos ha'_neg ha''
  rw [flrwComoving_expansion ha hx₀, hx₀_t]
  have ha0 : a t₀ ≠ 0 := (ha_pos t₀ (Set.left_mem_Icc.mpr (by linarith))).ne'
  have ha'0 : deriv a t₀ ≠ 0 := ha'_neg.ne
  have heq : -3 / (3 * deriv a t₀ / a t₀) = -a t₀ / deriv a t₀ := by
    field_simp [ha0, ha'0]
  rwa [heq]

@[deprecated (since := "2026-12-08")]
alias flrw_hawking_caustic_bound_of_sec := flrw_caustic_bound_of_sec

/-- ODE statement: no `C^2` scale factor with `a t > 0` and `a'' t ≤ 0` for all `t ≥ t₀` and
`a'(t₀) < 0` exists on `[t₀, ∞)`, i.e. the contracting scale-factor ODE solution (and hence the
comoving congruence) does not extend to all `t ≥ t₀`. This says nothing about spacetime
singularities or inextendibility of the metric. -/
theorem flrw_no_global_future_extension {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) {t₀ : ℝ}
    (ha_pos : ∀ t : ℝ, t₀ ≤ t → 0 < a t)
    (ha'_neg : deriv a t₀ < 0)
    (ha''_nonpos : ∀ t : ℝ, t₀ ≤ t → deriv (deriv a) t ≤ 0) :
    False := by
  let T : ℝ := -a t₀ / deriv a t₀
  have hT : 0 ≤ T := by
    dsimp [T]
    rw [neg_div]
    exact neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos (ha_pos t₀ le_rfl).le ha'_neg.le)
  have hlt : T < -a t₀ / deriv a t₀ :=
    flrw_caustic_bound ha hT
      (fun t ht => ha_pos t ht.1) ha'_neg (fun t ht => ha''_nonpos t ht.1)
  exact lt_irrefl T hlt

end FLRWCausticWitness

end PseudoRiemannian
