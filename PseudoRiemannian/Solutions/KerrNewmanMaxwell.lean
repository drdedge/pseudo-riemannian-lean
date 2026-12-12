import PseudoRiemannian.Solutions.KerrNewman
import PseudoRiemannian.Solutions.ReissnerNordstromMaxwell
import PseudoRiemannian.Maxwell.Frame

/-!
# Kerr–Newman as a full Einstein–Maxwell solution

The field is derived from the potential `A = -(Q r / Σ)(dt - a sin²θ dφ)` (`knPotential`), and
both halves of the Einstein–Maxwell system are proved on `knDomain M a Q`:

* `contDiffOn_knPotential`: the potential is smooth on the chart;
* `faraday_knPotential`, `faraday_knPotential_frame`: `F = dA` has explicit coordinate components,
  and in the Carter coframe `F = X e⁰ ∧ e¹ + Y e² ∧ e³` with `X = -Q (r² - a² cos²θ)/Σ²`,
  `Y = 2 Q a r cos θ / Σ²`, `X² + Y² = Q²/Σ²`;
* `kn_emStress_eq`, `kn_einstein_eq_emStress`: `G_{μν} = 8π T_{μν}[dA]`;
* `kn_volDensity`: `√|det g| = Σ |sin θ|`; `knCoframe_frame`: the explicit dual frame;
* `kn_maxwellDiv_eq_zero`: `∇_μ F^{μν} = 0` via the Voss–Weyl form, with
  `√|g| F^{μν} = ±(knFluxDensity)` on the open sets `± sin θ > 0`;
* `kn_faraday_bianchi`: `dF = 0`;
* `kn_isEinsteinMaxwell`: the packaged statement `IsEinsteinMaxwell`;
* `knPotential_charge_zero`, `knPotential_zero_spin`: the `Q = 0` and `a = 0` limits.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-! ## The potential -/

/-- The Kerr–Newman potential `A = -(Q r / Σ) (dt - a sin²θ dφ)` in Boyer–Lindquist
coordinates `(t, r, θ, φ)`. -/
noncomputable def knPotential (a Q : ℝ) (y : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  if μ = 0 then -Q * y 1 / kerrSigma a (y 1) (y 2)
  else if μ = 3 then Q * a * y 1 * Real.sin (y 2) ^ 2 / kerrSigma a (y 1) (y 2) else 0

/-- The potential components as functions of `(r, θ)`. -/
private noncomputable def knPot (a Q : ℝ) (μ : Fin 4) (r θ : ℝ) : ℝ :=
  if μ = 0 then -Q * r / kerrSigma a r θ
  else if μ = 3 then Q * a * r * Real.sin θ ^ 2 / kerrSigma a r θ else 0

private theorem knPotential_eq_knPot (a Q : ℝ) (μ : Fin 4) :
    (fun y : Fin 4 → ℝ => knPotential a Q y μ) = fun y => knPot a Q μ (y 1) (y 2) := rfl

private theorem contDiff_coord4 {k : WithTop ℕ∞} (i : Fin 4) :
    ContDiff ℝ k (fun y : Fin 4 → ℝ => y i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff

private theorem contDiff_kerrSigma4 (a : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun y : Fin 4 → ℝ => kerrSigma a (y 1) (y 2)) := by
  unfold kerrSigma
  exact ((contDiff_coord4 1).pow 2).add
    (contDiff_const.mul ((Real.contDiff_cos.comp (contDiff_coord4 2)).pow 2))

/-- The Kerr–Newman potential is smooth wherever `Σ ≠ 0`. -/
theorem contDiffOn_knPotential_of_sigma (a Q : ℝ) (k : WithTop ℕ∞) (ν : Fin 4) :
    ContDiffOn ℝ k (fun y => knPotential a Q y ν)
      {y : Fin 4 → ℝ | kerrSigma a (y 1) (y 2) ≠ 0} := by
  have hS := (contDiff_kerrSigma4 a (k := k)).contDiffOn
    (s := {y : Fin 4 → ℝ | kerrSigma a (y 1) (y 2) ≠ 0})
  have h1 := (contDiff_coord4 (k := k) 1).contDiffOn
    (s := {y : Fin 4 → ℝ | kerrSigma a (y 1) (y 2) ≠ 0})
  have hsin := (Real.contDiff_sin.comp (contDiff_coord4 (k := k) 2)).contDiffOn
    (s := {y : Fin 4 → ℝ | kerrSigma a (y 1) (y 2) ≠ 0})
  by_cases h0 : ν = 0
  · subst h0
    have : (fun y => knPotential a Q y 0) =
        fun y => -Q * y 1 / kerrSigma a (y 1) (y 2) := by
      funext y; simp [knPotential]
    rw [this]
    exact (contDiffOn_const.mul h1).div hS fun y hy => hy
  · by_cases h3 : ν = 3
    · subst h3
      have : (fun y => knPotential a Q y 3) =
          fun y => Q * a * y 1 * Real.sin (y 2) ^ 2 / kerrSigma a (y 1) (y 2) := by
        funext y; simp [knPotential]
      rw [this]
      exact ((contDiffOn_const.mul h1).mul (hsin.pow 2)).div hS fun y hy => hy
    · have : (fun y => knPotential a Q y ν) = fun _ => (0 : ℝ) := by
        funext y; simp [knPotential, h0, h3]
      rw [this]
      exact contDiffOn_const

/-- The Kerr–Newman potential is smooth on the Boyer–Lindquist chart `knDomain M a Q`. -/
theorem contDiffOn_knPotential (M a Q : ℝ) (k : WithTop ℕ∞) (ν : Fin 4) :
    ContDiffOn ℝ k (fun y => knPotential a Q y ν) (knDomain M a Q) :=
  (contDiffOn_knPotential_of_sigma a Q k ν).mono fun _ hy => hy.1.ne'

/-! ## The field strength -/

/-- A function of `(r, θ) = (y 1, y 2)` has vanishing `t`- and `φ`-derivatives (no
differentiability needed). -/
theorem partialDeriv_r_th_of_ne {F : ℝ → ℝ → ℝ} {μ : Fin 4} (h1 : μ ≠ 1) (h2 : μ ≠ 2)
    (x : Fin 4 → ℝ) : partialDeriv μ (fun y : Fin 4 → ℝ => F (y 1) (y 2)) x = 0 := by
  by_cases hd : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => F (y 1) (y 2)) x
  · have h := hasDerivAt_line_partialDeriv μ hd
    have hconst : (fun t : ℝ => F ((x + t • (Pi.single μ (1 : ℝ) : Fin 4 → ℝ)) 1)
        ((x + t • (Pi.single μ (1 : ℝ) : Fin 4 → ℝ)) 2)) = fun _ => F (x 1) (x 2) := by
      ext t
      simp [Ne.symm h1, Ne.symm h2]
    rw [hconst] at h
    exact h.unique (hasDerivAt_const (0 : ℝ) (F (x 1) (x 2)))
  · simp [partialDeriv, fderiv_zero_of_not_differentiableAt hd]

/-- The coordinate components `F_{μν}` of `dA` as an antisymmetric matrix in `(r, θ)`:
`F_{tr} = -Q (r² - a² cos²θ)/Σ²`, `F_{tθ} = 2 Q a² r cos θ sin θ / Σ²`,
`F_{rφ} = Q a sin²θ (a² cos²θ - r²)/Σ²`, `F_{θφ} = 2 Q a r sin θ cos θ (r² + a²)/Σ²`. -/
noncomputable def knFaraday (a Q r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  antisymm6 (-(Q * (r ^ 2 - a ^ 2 * Real.cos θ ^ 2) / kerrSigma a r θ ^ 2))
    (2 * Q * a ^ 2 * r * Real.cos θ * Real.sin θ / kerrSigma a r θ ^ 2) 0 0
    (Q * a * Real.sin θ ^ 2 * (a ^ 2 * Real.cos θ ^ 2 - r ^ 2) / kerrSigma a r θ ^ 2)
    (2 * Q * a * r * Real.sin θ * Real.cos θ * (r ^ 2 + a ^ 2) / kerrSigma a r θ ^ 2)

private theorem knPot_differentiableAt (a Q : ℝ) (ν : Fin 4) {x : Fin 4 → ℝ}
    (hx : 0 < kerrSigma a (x 1) (x 2)) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ => knPot a Q ν (y 1) (y 2)) x := by
  have hU : IsOpen {y : Fin 4 → ℝ | 0 < kerrSigma a (y 1) (y 2)} :=
    isOpen_lt continuous_const (contDiff_kerrSigma4 a (k := 0)).continuous
  exact differentiableAt_of_contDiffOn hU hx le_rfl
    ((contDiffOn_knPotential_of_sigma a Q 1 ν).mono fun _ hy => ne_of_gt hy)

private theorem pd_A0_r (a Q : ℝ) {x : Fin 4 → ℝ} (hx : 0 < kerrSigma a (x 1) (x 2)) :
    partialDeriv 1 (fun y : Fin 4 → ℝ => knPot a Q 0 (y 1) (y 2)) x =
      Q * (x 1 ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2) / kerrSigma a (x 1) (x 2) ^ 2 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := hx.ne'
  refine partialDeriv_r_th_one (knPot_differentiableAt a Q 0 hx) ?_
  have hd := ((hasDerivAt_id' (x 1)).const_mul (-Q)).fun_div
    (hasDerivAt_kerrSigma_r a (x 1) (x 2)) hS
  show HasDerivAt (fun r => -Q * r / kerrSigma a r (x 2)) _ _
  convert hd using 1
  field_simp
  unfold kerrSigma
  ring

private theorem pd_A0_th (a Q : ℝ) {x : Fin 4 → ℝ} (hx : 0 < kerrSigma a (x 1) (x 2)) :
    partialDeriv 2 (fun y : Fin 4 → ℝ => knPot a Q 0 (y 1) (y 2)) x =
      -(2 * Q * a ^ 2 * x 1 * Real.cos (x 2) * Real.sin (x 2)) /
        kerrSigma a (x 1) (x 2) ^ 2 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := hx.ne'
  refine partialDeriv_r_th_two (knPot_differentiableAt a Q 0 hx) ?_
  have hd := (hasDerivAt_const (x 2) (-Q * x 1)).fun_div
    (hasDerivAt_kerrSigma_th a (x 1) (x 2)) hS
  show HasDerivAt (fun θ => -Q * x 1 / kerrSigma a (x 1) θ) _ _
  convert hd using 1
  field_simp
  ring

private theorem pd_A3_r (a Q : ℝ) {x : Fin 4 → ℝ} (hx : 0 < kerrSigma a (x 1) (x 2)) :
    partialDeriv 1 (fun y : Fin 4 → ℝ => knPot a Q 3 (y 1) (y 2)) x =
      Q * a * Real.sin (x 2) ^ 2 * (a ^ 2 * Real.cos (x 2) ^ 2 - x 1 ^ 2) /
        kerrSigma a (x 1) (x 2) ^ 2 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := hx.ne'
  refine partialDeriv_r_th_one (knPot_differentiableAt a Q 3 hx) ?_
  have hd := (((hasDerivAt_id' (x 1)).const_mul (Q * a)).mul_const
    (Real.sin (x 2) ^ 2)).fun_div (hasDerivAt_kerrSigma_r a (x 1) (x 2)) hS
  show HasDerivAt (fun r => Q * a * r * Real.sin (x 2) ^ 2 / kerrSigma a r (x 2)) _ _
  convert hd using 1
  field_simp
  unfold kerrSigma
  ring

private theorem pd_A3_th (a Q : ℝ) {x : Fin 4 → ℝ} (hx : 0 < kerrSigma a (x 1) (x 2)) :
    partialDeriv 2 (fun y : Fin 4 → ℝ => knPot a Q 3 (y 1) (y 2)) x =
      2 * Q * a * x 1 * Real.sin (x 2) * Real.cos (x 2) * (x 1 ^ 2 + a ^ 2) /
        kerrSigma a (x 1) (x 2) ^ 2 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := hx.ne'
  refine partialDeriv_r_th_two (knPot_differentiableAt a Q 3 hx) ?_
  have hd := (((Real.hasDerivAt_sin (x 2)).fun_pow 2).const_mul (Q * a * x 1)).fun_div
    (hasDerivAt_kerrSigma_th a (x 1) (x 2)) hS
  show HasDerivAt (fun θ => Q * a * x 1 * Real.sin θ ^ 2 / kerrSigma a (x 1) θ) _ _
  convert hd using 1
  rw [div_left_inj₀ (pow_ne_zero 2 hS)]
  unfold kerrSigma
  linear_combination (-2 * Q * a ^ 3 * x 1 * Real.sin (x 2) * Real.cos (x 2)) *
    Real.sin_sq_add_cos_sq (x 2)

private theorem pd_knPotential (a Q : ℝ) {x : Fin 4 → ℝ} (hx : 0 < kerrSigma a (x 1) (x 2))
    (μ ν : Fin 4) :
    partialDeriv μ (fun y => knPotential a Q y ν) x =
      if μ = 1 ∧ ν = 0 then
        Q * (x 1 ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2) / kerrSigma a (x 1) (x 2) ^ 2
      else if μ = 2 ∧ ν = 0 then
        -(2 * Q * a ^ 2 * x 1 * Real.cos (x 2) * Real.sin (x 2)) / kerrSigma a (x 1) (x 2) ^ 2
      else if μ = 1 ∧ ν = 3 then
        Q * a * Real.sin (x 2) ^ 2 * (a ^ 2 * Real.cos (x 2) ^ 2 - x 1 ^ 2) /
          kerrSigma a (x 1) (x 2) ^ 2
      else if μ = 2 ∧ ν = 3 then
        2 * Q * a * x 1 * Real.sin (x 2) * Real.cos (x 2) * (x 1 ^ 2 + a ^ 2) /
          kerrSigma a (x 1) (x 2) ^ 2
      else 0 := by
  rw [knPotential_eq_knPot]
  fin_cases μ
  · rw [partialDeriv_r_th_of_ne (by decide) (by decide)]; simp
  · fin_cases ν
    · simpa using pd_A0_r a Q hx
    · simp [knPot]
    · simp [knPot]
    · simpa using pd_A3_r a Q hx
  · fin_cases ν
    · simpa using pd_A0_th a Q hx
    · simp [knPot]
    · simp [knPot]
    · simpa using pd_A3_th a Q hx
  · rw [partialDeriv_r_th_of_ne (by decide) (by decide)]; simp

/-- **The Kerr–Newman field strength**: `F = dA` has the coordinate components `knFaraday`
wherever `Σ > 0`. -/
theorem faraday_knPotential (a Q : ℝ) {x : Fin 4 → ℝ} (hx : 0 < kerrSigma a (x 1) (x 2))
    (μ ν : Fin 4) :
    faraday (knPotential a Q) x μ ν = knFaraday a Q (x 1) (x 2) μ ν := by
  unfold faraday
  rw [pd_knPotential a Q hx, pd_knPotential a Q hx]
  fin_cases μ <;> fin_cases ν <;> simp [knFaraday, antisymm6] <;> ring

/-! ## Frame form of the field -/

/-- The radial electric field `X = -Q (r² - a² cos²θ) / Σ²` in the Carter frame
(`F = X e⁰ ∧ e¹ + Y e² ∧ e³`). -/
noncomputable def knFieldX (a Q r θ : ℝ) : ℝ :=
  -Q * (r ^ 2 - a ^ 2 * Real.cos θ ^ 2) / kerrSigma a r θ ^ 2

/-- The magnetic field `Y = 2 Q a r cos θ / Σ²` in the Carter frame. -/
noncomputable def knFieldY (a Q r θ : ℝ) : ℝ :=
  2 * Q * a * r * Real.cos θ / kerrSigma a r θ ^ 2

/-- `X² + Y² = Q² / Σ²`, since `(r² - a² cos²θ)² + 4 a² r² cos²θ = Σ²`. -/
theorem knFieldX_sq_add_knFieldY_sq (a Q r θ : ℝ) (h : 0 < kerrSigma a r θ) :
    knFieldX a Q r θ ^ 2 + knFieldY a Q r θ ^ 2 = Q ^ 2 / kerrSigma a r θ ^ 2 := by
  have hS : kerrSigma a r θ ≠ 0 := h.ne'
  unfold knFieldX knFieldY
  field_simp
  unfold kerrSigma
  ring

/-- `knFaraday` in terms of the frame fields `X`, `Y`. -/
theorem knFaraday_eq (a Q r θ : ℝ) :
    knFaraday a Q r θ =
      antisymm6 (knFieldX a Q r θ) (knFieldY a Q r θ * a * Real.sin θ) 0 0
        (knFieldX a Q r θ * a * Real.sin θ ^ 2)
        (knFieldY a Q r θ * Real.sin θ * (r ^ 2 + a ^ 2)) := by
  unfold knFaraday knFieldX knFieldY
  congr 1 <;> ring

/-- Entries of `cᵀ (X e⁰∧e¹ + Y e²∧e³) c` for an arbitrary matrix `c`. -/
theorem transpose_mul_antisymm6_mul_apply (c : Matrix (Fin 4) (Fin 4) ℝ) (X Y : ℝ)
    (μ ν : Fin 4) :
    (cᵀ * antisymm6 X 0 0 0 0 Y * c) μ ν =
      X * (c 0 μ * c 1 ν - c 1 μ * c 0 ν) + Y * (c 2 μ * c 3 ν - c 3 μ * c 2 ν) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, antisymm6,
    Matrix.of_apply]
  ring

/-- **Frame decomposition of the Kerr–Newman field**: in the Carter coframe `e`,
`F = X e⁰ ∧ e¹ + Y e² ∧ e³`, i.e. `F = eᵀ F̂ e` with `F̂ = antisymm6 X 0 0 0 0 Y`. -/
theorem faraday_knPotential_frame (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    Matrix.of (fun μ ν => faraday (knPotential a Q) x μ ν) =
      (knCoframeMatrix M a Q x)ᵀ *
        antisymm6 (knFieldX a Q (x 1) (x 2)) 0 0 0 0 (knFieldY a Q (x 1) (x 2)) *
        knCoframeMatrix M a Q x := by
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := (Real.sqrt_pos.mpr hx.1).ne'
  have hsD : Real.sqrt (knDelta M a Q (x 1)) ≠ 0 := (Real.sqrt_pos.mpr hx.2.1).ne'
  ext μ ν
  rw [Matrix.of_apply, faraday_knPotential a Q hx.1, transpose_mul_antisymm6_mul_apply,
    knFaraday_eq]
  generalize knFieldX a Q (x 1) (x 2) = X
  generalize knFieldY a Q (x 1) (x 2) = Y
  fin_cases μ <;> fin_cases ν <;>
    simp [antisymm6, knCoframeMatrix] <;>
    field_simp

/-! ## Stress tensor and Einstein equations -/

variable {M a Q : ℝ} {x : Fin 4 → ℝ}

/-- **Kerr–Newman stress tensor** of `F = dA` in the Carter coframe `e`:
`T_{μν} = Q² / (8π Σ²) (e⁰_μ e⁰_ν - e¹_μ e¹_ν + e²_μ e²_ν + e³_μ e³_ν)`. -/
theorem kn_emStress_eq (hx : x ∈ knDomain M a Q) (μ ν : Fin 4) :
    (knMetric M a Q).emStress (faraday (knPotential a Q)) μ ν x =
      Q ^ 2 / (8 * Real.pi * kerrSigma a (x 1) (x 2) ^ 2) *
        (knCoframeMatrix M a Q x 0 μ * knCoframeMatrix M a Q x 0 ν -
          knCoframeMatrix M a Q x 1 μ * knCoframeMatrix M a Q x 1 ν +
          knCoframeMatrix M a Q x 2 μ * knCoframeMatrix M a Q x 2 ν +
          knCoframeMatrix M a Q x 3 μ * knCoframeMatrix M a Q x 3 ν) := by
  rw [(knCoframe M a Q).emStress_eq_frame hx (faraday_knPotential_frame M a Q hx) μ ν]
  rw [show (knCoframe M a Q).coframe x = knCoframeMatrix M a Q x from rfl]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  simp only [frameStress_electrovac, knFieldX_sq_add_knFieldY_sq a Q (x 1) (x 2) hx.1]
  simp
  field_simp
  ring

/-- **Einstein equations for Kerr–Newman with the field derived from the potential**:
`G_{μν} = 8π T_{μν}[dA]` on `knDomain M a Q`. -/
theorem kn_einstein_eq_emStress (hx : x ∈ knDomain M a Q) (μ ν : Fin 4) :
    (knMetric M a Q).einstein μ ν x =
      8 * Real.pi * (knMetric M a Q).emStress (faraday (knPotential a Q)) μ ν x := by
  rw [kn_einstein_eq_ricci M a Q hx, kn_ricci_eq M a Q hx, kn_emStress_eq hx]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := hx.1.ne'
  field_simp

/-! ## The dual frame, volume density and raised field -/

/-- The dual Carter frame `E = e⁻¹` (row `μ` coordinate, column `c` frame index):
`E₀ = ((r² + a²) ∂_t + a ∂_φ)/(√Σ √Δ)`, `E₁ = (√Δ/√Σ) ∂_r`, `E₂ = ∂_θ/√Σ`,
`E₃ = (a sin²θ ∂_t + ∂_φ)/(√Σ sin θ)`. -/
noncomputable def knFrameMatrix (M a Q : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let θ := x 2
  let sS := Real.sqrt (kerrSigma a r θ)
  let sD := Real.sqrt (knDelta M a Q r)
  Matrix.of fun μ c =>
    match μ, c with
    | 0, 0 => (r ^ 2 + a ^ 2) / (sS * sD)
    | 0, 3 => a * Real.sin θ / sS
    | 1, 1 => sD / sS
    | 2, 2 => 1 / sS
    | 3, 0 => a / (sS * sD)
    | 3, 3 => 1 / (sS * Real.sin θ)
    | _, _ => 0

theorem knCoframeMatrix_mul_knFrameMatrix (hx : x ∈ knDomain M a Q) :
    knCoframeMatrix M a Q x * knFrameMatrix M a Q x = 1 := by
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := (Real.sqrt_pos.mpr hx.1).ne'
  have hsD : Real.sqrt (knDelta M a Q (x 1)) ≠ 0 := (Real.sqrt_pos.mpr hx.2.1).ne'
  have hs : Real.sin (x 2) ≠ 0 := hx.2.2
  have hu : Real.sqrt (kerrSigma a (x 1) (x 2)) ^ 2 = x 1 ^ 2 + a ^ 2 * Real.cos (x 2) ^ 2 :=
    Real.sq_sqrt hx.1.le
  have hsc := Real.sin_sq_add_cos_sq (x 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, knCoframeMatrix, knFrameMatrix] <;>
    field_simp
  all_goals first | ring1 | linear_combination (-1 : ℝ) * hu - a ^ 2 * hsc

/-- The abstract dual frame of `knCoframe` is the explicit `knFrameMatrix`. -/
theorem knCoframe_frame (hx : x ∈ knDomain M a Q) :
    (knCoframe M a Q).frame x = knFrameMatrix M a Q x :=
  Matrix.inv_eq_right_inv (knCoframeMatrix_mul_knFrameMatrix hx)

/-- The Kerr–Newman volume density: `√|det g| = Σ |sin θ|`. -/
theorem kn_volDensity (hx : x ∈ knDomain M a Q) :
    (knMetric M a Q).volDensity x = kerrSigma a (x 1) (x 2) * |Real.sin (x 2)| := by
  have hη : (etaMatrix 3 (-1)).det = -1 := by
    simp [etaMatrix, Matrix.det_diagonal, Fin.prod_univ_succ, sigDiag]
  have hdet : ((knMetric M a Q).val x).det =
      -(kerrSigma a (x 1) (x 2) * Real.sin (x 2)) ^ 2 := by
    rw [(knCoframe M a Q).metric_matrix_eq hx, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, show (knCoframe M a Q).coframe x = knCoframeMatrix M a Q x from rfl,
      knCoframeMatrix_det M a Q hx, hη]
    ring
  unfold MetricField.volDensity
  rw [hdet, abs_neg, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_mul,
    abs_of_pos hx.1]

/-- **Raised field from frame components**: if `F = eᵀ F̂ e` at `x`, then
`F^{μν} = (E (η F̂ η) Eᵀ)^{μν}` with `E` the dual frame. -/
theorem OrthonormalCoframe.faradayUp_eq_frame {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain)
    {F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {Fh : Matrix (Fin 4) (Fin 4) ℝ}
    (hF : Matrix.of (fun μ ν => F x μ ν) = (e.coframe x)ᵀ * Fh * e.coframe x) (μ ν : Fin 4) :
    g.faradayUp F x μ ν =
      (e.frame x * (etaMatrix 3 s * Fh * etaMatrix 3 s) * (e.frame x)ᵀ) μ ν := by
  have h1 : g.faradayUp F x μ ν =
      (g.inv x * Matrix.of (fun μ ν => F x μ ν) * (g.inv x)ᵀ) μ ν := by
    unfold MetricField.faradayUp
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_four]
    ring
  have hηT : (etaMatrix 3 s)ᵀ = etaMatrix 3 s := (etaMatrix_isSymm 3 s).eq
  rw [h1, hF, e.inv_metric_matrix_eq hx]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hηT, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (e.coframe x) (e.frame x), e.coframe_mul_frame hx, Matrix.one_mul,
    ← Matrix.mul_assoc (e.frame x)ᵀ (e.coframe x)ᵀ, ← Matrix.transpose_mul,
    e.coframe_mul_frame hx, Matrix.transpose_one, Matrix.one_mul]

/-- Conjugating the Carter frame field by `η = diag(-1, 1, 1, 1)`. -/
theorem etaL_mul_antisymm6_mul_etaL (X Y : ℝ) :
    etaMatrix 3 (-1) * antisymm6 X 0 0 0 0 Y * etaMatrix 3 (-1) = antisymm6 (-X) 0 0 0 0 Y := by
  have hs0 : sigDiag 3 (-1) 0 = -1 := rfl
  have hs1 : sigDiag 3 (-1) 1 = 1 := rfl
  have hs2 : sigDiag 3 (-1) 2 = 1 := rfl
  have hs3 : sigDiag 3 (-1) 3 = 1 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, etaMatrix, Matrix.diagonal_apply, antisymm6,
      hs0, hs1, hs2, hs3]

/-- The densitised raised field `√|g| F^{μν}` (for `sin θ > 0`) as an antisymmetric matrix:
`D^{tr} = -X (r² + a²) sin θ`, `D^{tθ} = -Y a sin²θ`, `D^{rφ} = X a sin θ`, `D^{θφ} = Y`. -/
noncomputable def knFluxDensity (a Q r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  antisymm6 (-(knFieldX a Q r θ * (r ^ 2 + a ^ 2) * Real.sin θ))
    (-(knFieldY a Q r θ * a * Real.sin θ ^ 2)) 0 0 (knFieldX a Q r θ * a * Real.sin θ)
    (knFieldY a Q r θ)

/-- `√|g| F^{μν} = ε D^{μν}(r, θ)` where `|sin θ| = ε sin θ`. -/
theorem kn_volDensity_mul_faradayUp {ε : ℝ} {y : Fin 4 → ℝ} (hy : y ∈ knDomain M a Q)
    (hε : |Real.sin (y 2)| = ε * Real.sin (y 2)) (μ ν : Fin 4) :
    (knMetric M a Q).volDensity y *
        (knMetric M a Q).faradayUp (faraday (knPotential a Q)) y μ ν =
      ε * knFluxDensity a Q (y 1) (y 2) μ ν := by
  rw [kn_volDensity hy, hε,
    (knCoframe M a Q).faradayUp_eq_frame hy (faraday_knPotential_frame M a Q hy) μ ν,
    knCoframe_frame hy, etaL_mul_antisymm6_mul_etaL]
  have hS : kerrSigma a (y 1) (y 2) = Real.sqrt (kerrSigma a (y 1) (y 2)) ^ 2 :=
    (Real.sq_sqrt hy.1.le).symm
  have hsS : Real.sqrt (kerrSigma a (y 1) (y 2)) ≠ 0 := (Real.sqrt_pos.mpr hy.1).ne'
  have hsD : Real.sqrt (knDelta M a Q (y 1)) ≠ 0 := (Real.sqrt_pos.mpr hy.2.1).ne'
  have hs : Real.sin (y 2) ≠ 0 := hy.2.2
  have key := transpose_mul_antisymm6_mul_apply (knFrameMatrix M a Q y)ᵀ
    (-knFieldX a Q (y 1) (y 2)) (knFieldY a Q (y 1) (y 2)) μ ν
  rw [Matrix.transpose_transpose] at key
  rw [key]
  unfold knFluxDensity
  generalize knFieldX a Q (y 1) (y 2) = X
  generalize knFieldY a Q (y 1) (y 2) = Y
  rw [hS]
  fin_cases μ <;> fin_cases ν <;>
    simp [antisymm6, knFrameMatrix] <;>
    field_simp

/-! ## Derivatives of the frame fields -/

private theorem hasDerivAt_knFieldX_r (a Q r θ : ℝ) (h : kerrSigma a r θ ≠ 0) :
    HasDerivAt (fun r => knFieldX a Q r θ)
      (2 * Q * r * (r ^ 2 - 3 * a ^ 2 * Real.cos θ ^ 2) / kerrSigma a r θ ^ 3) r := by
  have hd := (((hasDerivAt_pow 2 r).sub_const (a ^ 2 * Real.cos θ ^ 2)).const_mul (-Q)).fun_div
    ((hasDerivAt_kerrSigma_r a r θ).fun_pow 2) (pow_ne_zero 2 h)
  unfold knFieldX
  convert hd using 1
  field_simp
  unfold kerrSigma
  ring

private theorem hasDerivAt_knFieldX_th (a Q r θ : ℝ) (h : kerrSigma a r θ ≠ 0) :
    HasDerivAt (fun θ => knFieldX a Q r θ)
      (-2 * Q * a ^ 2 * Real.cos θ * Real.sin θ * (3 * r ^ 2 - a ^ 2 * Real.cos θ ^ 2) /
        kerrSigma a r θ ^ 3) θ := by
  have hd := ((hasDerivAt_const θ (r ^ 2)).fun_sub
    (((Real.hasDerivAt_cos θ).fun_pow 2).const_mul (a ^ 2))).const_mul (-Q) |>.fun_div
    ((hasDerivAt_kerrSigma_th a r θ).fun_pow 2) (pow_ne_zero 2 h)
  unfold knFieldX
  convert hd using 1
  field_simp
  unfold kerrSigma
  ring

private theorem hasDerivAt_knFieldY_r (a Q r θ : ℝ) (h : kerrSigma a r θ ≠ 0) :
    HasDerivAt (fun r => knFieldY a Q r θ)
      (2 * Q * a * Real.cos θ * (a ^ 2 * Real.cos θ ^ 2 - 3 * r ^ 2) / kerrSigma a r θ ^ 3) r := by
  have hd := (((hasDerivAt_id' r).const_mul (2 * Q * a)).mul_const (Real.cos θ)).fun_div
    ((hasDerivAt_kerrSigma_r a r θ).fun_pow 2) (pow_ne_zero 2 h)
  unfold knFieldY
  convert hd using 1
  field_simp
  unfold kerrSigma
  ring

private theorem hasDerivAt_knFieldY_th (a Q r θ : ℝ) (h : kerrSigma a r θ ≠ 0) :
    HasDerivAt (fun θ => knFieldY a Q r θ)
      (2 * Q * a * r * Real.sin θ * (3 * a ^ 2 * Real.cos θ ^ 2 - r ^ 2) /
        kerrSigma a r θ ^ 3) θ := by
  have hd := ((Real.hasDerivAt_cos θ).const_mul (2 * Q * a * r)).fun_div
    ((hasDerivAt_kerrSigma_th a r θ).fun_pow 2) (pow_ne_zero 2 h)
  unfold knFieldY
  convert hd using 1
  field_simp
  unfold kerrSigma
  ring

private theorem differentiableAt_knFieldX (a Q : ℝ) {x : Fin 4 → ℝ}
    (h : kerrSigma a (x 1) (x 2) ≠ 0) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ => knFieldX a Q (y 1) (y 2)) x := by
  have hnum : ContDiff ℝ 1 (fun y : Fin 4 → ℝ =>
      -Q * ((y 1) ^ 2 - a ^ 2 * Real.cos (y 2) ^ 2)) :=
    contDiff_const.mul (((contDiff_coord4 1).pow 2).sub
      (contDiff_const.mul ((Real.contDiff_cos.comp (contDiff_coord4 2)).pow 2)))
  have hden : ContDiff ℝ 1 (fun y : Fin 4 → ℝ => kerrSigma a (y 1) (y 2) ^ 2) :=
    (contDiff_kerrSigma4 a).pow 2
  exact (hnum.contDiffAt.div hden.contDiffAt (pow_ne_zero 2 h)).differentiableAt one_ne_zero

private theorem differentiableAt_knFieldY (a Q : ℝ) {x : Fin 4 → ℝ}
    (h : kerrSigma a (x 1) (x 2) ≠ 0) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ => knFieldY a Q (y 1) (y 2)) x := by
  have hnum : ContDiff ℝ 1 (fun y : Fin 4 → ℝ => 2 * Q * a * y 1 * Real.cos (y 2)) :=
    (contDiff_const.mul (contDiff_coord4 1)).mul (Real.contDiff_cos.comp (contDiff_coord4 2))
  have hden : ContDiff ℝ 1 (fun y : Fin 4 → ℝ => kerrSigma a (y 1) (y 2) ^ 2) :=
    (contDiff_kerrSigma4 a).pow 2
  exact (hnum.contDiffAt.div hden.contDiffAt (pow_ne_zero 2 h)).differentiableAt one_ne_zero

/-! ## Divergence of the flux density -/

/-- The `t`-component of the source-free Maxwell equations in Voss–Weyl form:
`∂_r D^{rt} + ∂_θ D^{θt} = 0`. -/
private theorem kn_flux_div_t (a Q ε : ℝ) {x : Fin 4 → ℝ} (hx : 0 < kerrSigma a (x 1) (x 2)) :
    partialDeriv 1 (fun y : Fin 4 → ℝ =>
        ε * (knFieldX a Q (y 1) (y 2) * ((y 1) ^ 2 + a ^ 2) * Real.sin (y 2))) x +
      partialDeriv 2 (fun y : Fin 4 → ℝ =>
        ε * (knFieldY a Q (y 1) (y 2) * a * Real.sin (y 2) ^ 2)) x = 0 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := hx.ne'
  have hX := differentiableAt_knFieldX a Q hS
  have hY := differentiableAt_knFieldY a Q hS
  have h1 := partialDeriv_r_th_one
    (F := fun r θ => ε * (knFieldX a Q r θ * (r ^ 2 + a ^ 2) * Real.sin θ)) (by fun_prop)
    ((((hasDerivAt_knFieldX_r a Q (x 1) (x 2) hS).mul
      ((hasDerivAt_pow 2 (x 1)).add_const (a ^ 2))).mul_const (Real.sin (x 2))).const_mul ε)
  have h2 := partialDeriv_r_th_two
    (F := fun r θ => ε * (knFieldY a Q r θ * a * Real.sin θ ^ 2)) (by fun_prop)
    ((((hasDerivAt_knFieldY_th a Q (x 1) (x 2) hS).mul_const a).mul
      ((Real.hasDerivAt_sin (x 2)).fun_pow 2)).const_mul ε)
  rw [h1, h2]
  have hsc : Real.cos (x 2) ^ 2 + Real.sin (x 2) ^ 2 - 1 = 0 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  refine (?_ : _ = ε * 2 * Q * x 1 * Real.sin (x 2) *
      ((Real.cos (x 2) ^ 2 + Real.sin (x 2) ^ 2 - 1) *
        (3 * a ^ 4 * Real.cos (x 2) ^ 2 - a ^ 2 * x 1 ^ 2)) /
      kerrSigma a (x 1) (x 2) ^ 3).trans (by rw [hsc]; ring)
  unfold knFieldX knFieldY
  field_simp
  unfold kerrSigma
  ring

/-- The `φ`-component of the source-free Maxwell equations in Voss–Weyl form:
`∂_r D^{rφ} + ∂_θ D^{θφ} = 0`. -/
private theorem kn_flux_div_phi (a Q ε : ℝ) {x : Fin 4 → ℝ}
    (hx : 0 < kerrSigma a (x 1) (x 2)) :
    partialDeriv 1 (fun y : Fin 4 → ℝ =>
        ε * (knFieldX a Q (y 1) (y 2) * a * Real.sin (y 2))) x +
      partialDeriv 2 (fun y : Fin 4 → ℝ => ε * knFieldY a Q (y 1) (y 2)) x = 0 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := hx.ne'
  have hX := differentiableAt_knFieldX a Q hS
  have hY := differentiableAt_knFieldY a Q hS
  have h1 := partialDeriv_r_th_one
    (F := fun r θ => ε * (knFieldX a Q r θ * a * Real.sin θ)) (by fun_prop)
    ((((hasDerivAt_knFieldX_r a Q (x 1) (x 2) hS).mul_const a).mul_const
      (Real.sin (x 2))).const_mul ε)
  have h2 := partialDeriv_r_th_two
    (F := fun r θ => ε * knFieldY a Q r θ) (by fun_prop)
    ((hasDerivAt_knFieldY_th a Q (x 1) (x 2) hS).const_mul ε)
  rw [h1, h2]
  field_simp
  ring

/-- Voss–Weyl divergence of the flux density: `∑ μ, ∂_μ (ε D^{μν}) = 0` for every `ν`. -/
private theorem kn_flux_div (a Q ε : ℝ) {x : Fin 4 → ℝ} (hx : 0 < kerrSigma a (x 1) (x 2))
    (ν : Fin 4) :
    ∑ μ : Fin 4, partialDeriv μ (fun y : Fin 4 → ℝ => ε * knFluxDensity a Q (y 1) (y 2) μ ν) x =
      0 := by
  have h0 : partialDeriv 0 (fun y : Fin 4 → ℝ => ε * knFluxDensity a Q (y 1) (y 2) 0 ν) x = 0 :=
    partialDeriv_r_th_of_ne (F := fun r θ => ε * knFluxDensity a Q r θ 0 ν) (by decide)
      (by decide) x
  have h3 : partialDeriv 3 (fun y : Fin 4 → ℝ => ε * knFluxDensity a Q (y 1) (y 2) 3 ν) x = 0 :=
    partialDeriv_r_th_of_ne (F := fun r θ => ε * knFluxDensity a Q r θ 3 ν) (by decide)
      (by decide) x
  rw [Fin.sum_univ_four, h0, h3, zero_add, add_zero]
  have ht : partialDeriv 1 (fun y : Fin 4 → ℝ => ε * knFluxDensity a Q (y 1) (y 2) 1 0) x +
      partialDeriv 2 (fun y : Fin 4 → ℝ => ε * knFluxDensity a Q (y 1) (y 2) 2 0) x = 0 := by
    have e1 : (fun y : Fin 4 → ℝ => ε * knFluxDensity a Q (y 1) (y 2) 1 0) =
        fun y => ε * (knFieldX a Q (y 1) (y 2) * ((y 1) ^ 2 + a ^ 2) * Real.sin (y 2)) := by
      funext y; simp [knFluxDensity, antisymm6]
    have e2 : (fun y : Fin 4 → ℝ => ε * knFluxDensity a Q (y 1) (y 2) 2 0) =
        fun y => ε * (knFieldY a Q (y 1) (y 2) * a * Real.sin (y 2) ^ 2) := by
      funext y; simp [knFluxDensity, antisymm6]
    rw [e1, e2]
    exact kn_flux_div_t a Q ε hx
  have hφ : partialDeriv 1 (fun y : Fin 4 → ℝ => ε * knFluxDensity a Q (y 1) (y 2) 1 3) x +
      partialDeriv 2 (fun y : Fin 4 → ℝ => ε * knFluxDensity a Q (y 1) (y 2) 2 3) x = 0 := by
    have e1 : (fun y : Fin 4 → ℝ => ε * knFluxDensity a Q (y 1) (y 2) 1 3) =
        fun y => ε * (knFieldX a Q (y 1) (y 2) * a * Real.sin (y 2)) := by
      funext y; simp [knFluxDensity, antisymm6]
    have e2 : (fun y : Fin 4 → ℝ => ε * knFluxDensity a Q (y 1) (y 2) 2 3) =
        fun y => ε * knFieldY a Q (y 1) (y 2) := by
      funext y; simp [knFluxDensity, antisymm6]
    rw [e1, e2]
    exact kn_flux_div_phi a Q ε hx
  have hr : partialDeriv 1 (fun y : Fin 4 → ℝ => ε * knFluxDensity a Q (y 1) (y 2) 1 1) x +
      partialDeriv 2 (fun y : Fin 4 → ℝ => ε * knFluxDensity a Q (y 1) (y 2) 2 1) x = 0 := by
    simp [knFluxDensity, antisymm6]
  have hθ : partialDeriv 1 (fun y : Fin 4 → ℝ => ε * knFluxDensity a Q (y 1) (y 2) 1 2) x +
      partialDeriv 2 (fun y : Fin 4 → ℝ => ε * knFluxDensity a Q (y 1) (y 2) 2 2) x = 0 := by
    simp [knFluxDensity, antisymm6]
  fin_cases ν
  exacts [ht, hr, hθ, hφ]

/-! ## Maxwell equations and the Einstein–Maxwell system -/

/-- **Source-free Maxwell equations** on Kerr–Newman: `∇_μ F^{μν} = 0` for `F = dA`,
`A = -(Q r / Σ)(dt - a sin²θ dφ)`, everywhere on `knDomain M a Q`, via the Voss–Weyl form
`∂_μ (√|g| F^{μν}) = 0`. -/
theorem kn_maxwellDiv_eq_zero (hx : x ∈ knDomain M a Q) (ν : Fin 4) :
    (knMetric M a Q).maxwellDiv (faraday (knPotential a Q)) ν x = 0 := by
  set g := knMetric M a Q with hgdef
  have hg : g.IsSmooth 1 :=
    (knCoframe M a Q).metric_isSmooth ((knCoframe_isSmooth M a Q).of_le (by norm_num))
  have hA : ∀ b : Fin 4, ContDiffOn ℝ 2 (fun y => knPotential a Q y b) g.domain :=
    fun b => contDiffOn_knPotential M a Q 2 b
  have hFd : ∀ i j : Fin 4, DifferentiableAt ℝ (fun y => faraday (knPotential a Q) y i j) x := by
    intro i j
    unfold faraday
    exact (differentiableAt_partialDeriv i g.isOpen_domain hx le_rfl (hA j)).fun_sub
      (differentiableAt_partialDeriv j g.isOpen_domain hx le_rfl (hA i))
  have hVW := g.volDensity_mul_maxwellDiv hx hg hFd
    (fun i j => faraday_antisymm (knPotential a Q) x i j) ν
  -- the sign of `sin θ` is locally constant
  set ε : ℝ := if 0 < Real.sin (x 2) then 1 else -1 with hε
  have hεabs : ∀ y : Fin 4 → ℝ, 0 < ε * Real.sin (y 2) →
      |Real.sin (y 2)| = ε * Real.sin (y 2) := by
    intro y hy
    by_cases h : 0 < Real.sin (x 2)
    · simp only [hε, h, ite_true, one_mul] at hy ⊢
      exact abs_of_pos hy
    · simp only [hε, h, ite_false] at hy ⊢
      rw [abs_of_neg (by linarith)]
      ring
  have hxU : 0 < ε * Real.sin (x 2) := by
    by_cases h : 0 < Real.sin (x 2)
    · simp [hε, h]
    · have hneg : Real.sin (x 2) < 0 := lt_of_le_of_ne (not_lt.mp h) hx.2.2
      simp only [hε, h, ite_false]
      linarith
  have hU : IsOpen (knDomain M a Q ∩ {y : Fin 4 → ℝ | 0 < ε * Real.sin (y 2)}) :=
    (isOpen_knDomain M a Q).inter (isOpen_lt continuous_const
      (continuous_const.mul (Real.continuous_sin.comp (continuous_apply 2))))
  have hterm : ∀ μ : Fin 4,
      partialDeriv μ (fun y => g.volDensity y * g.faradayUp (faraday (knPotential a Q)) y μ ν) x =
        partialDeriv μ (fun y : Fin 4 → ℝ => ε * knFluxDensity a Q (y 1) (y 2) μ ν) x :=
    fun μ => partialDeriv_congr_on μ hU ⟨hx, hxU⟩
      (fun y hy => kn_volDensity_mul_faradayUp hy.1 (hεabs y hy.2) μ ν)
  rw [Finset.sum_congr rfl fun μ _ => hterm μ] at hVW
  rw [kn_flux_div a Q ε hx.1 ν] at hVW
  rcases mul_eq_zero.mp hVW with h | h
  · exact absurd h (g.volDensity_ne_zero hx)
  · exact h

/-- **Homogeneous Maxwell equation** `dF = 0` on Kerr–Newman. -/
theorem kn_faraday_bianchi (hx : x ∈ knDomain M a Q) (l μ ν : Fin 4) :
    partialDeriv l (fun y => faraday (knPotential a Q) y μ ν) x +
      partialDeriv μ (fun y => faraday (knPotential a Q) y ν l) x +
      partialDeriv ν (fun y => faraday (knPotential a Q) y l μ) x = 0 :=
  faraday_bianchi (knMetric M a Q).isOpen_domain hx
    (fun b => contDiffOn_knPotential M a Q 2 b) l μ ν

/-- **Kerr–Newman is a source-free Einstein–Maxwell solution** with the potential
`A = -(Q r / Σ)(dt - a sin²θ dφ)`, for all `M a Q : ℝ`, on `knDomain M a Q` = `{Σ > 0, Δ > 0, sin θ ≠ 0}`
(this includes `r < 0` and excludes the region between the horizons and the axis). -/
theorem kn_isEinsteinMaxwell (M a Q : ℝ) :
    (knMetric M a Q).IsEinsteinMaxwell (knPotential a Q) :=
  ⟨(knCoframe M a Q).metric_isSmooth (knCoframe_isSmooth M a Q),
    fun b => contDiffOn_knPotential M a Q 2 b,
    fun _ hx => ⟨kn_einstein_eq_emStress hx, kn_maxwellDiv_eq_zero hx⟩⟩

/-- **Energy–momentum conservation** of the Kerr–Newman field: `∇^μ T_{μν} = 0`. -/
theorem kn_divTensor02_emStress (hx : x ∈ knDomain M a Q) (ν : Fin 4) :
    (knMetric M a Q).divTensor02
        (fun y a' b => (knMetric M a Q).emStress (faraday (knPotential a Q)) a' b y) ν x = 0 :=
  (kn_isEinsteinMaxwell M a Q).divTensor02_emStress hx ν

/-! ## Field limits -/

/-- At `Q = 0` the Kerr–Newman potential vanishes identically. -/
theorem knPotential_charge_zero (a : ℝ) : knPotential a 0 = fun _ _ => 0 := by
  funext y μ
  simp [knPotential]

/-- At `a = 0` the Kerr–Newman potential is the Coulomb potential `-(Q / r) dt` of
Reissner–Nordström (everywhere, including `r = 0` where both are `0` in Lean). -/
theorem knPotential_zero_spin (Q : ℝ) : knPotential 0 Q = rnPotential Q := by
  funext y μ
  unfold knPotential rnPotential kerrSigma
  by_cases h0 : μ = 0
  · simp only [h0, ite_true]
    by_cases hr : y 1 = 0
    · simp [hr]
    · field_simp
      ring
  · simp [h0]

end PseudoRiemannian