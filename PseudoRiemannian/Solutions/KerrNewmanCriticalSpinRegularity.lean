import PseudoRiemannian.Solutions.KerrNewmanThresholdMonotone
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Analyticity and smoothness of the Kerr–Newman critical spin in the charge

Conventions as in `KerrNewmanThresholdMonotone.lean`. Fix `σ ≥ 0` and write
`s = √(M² - χ² - Q²)`, `r₊ = knOuterHorizon M χ Q = M + s`, `A = M r₊ - Q² - 2 χ²`,
`B = χ (2 r₊ - M)`, `φ = A² - B² - 2 σ A B`, so that the pole value is
`H(χ, Q) = knHorizonPoleH σ M χ Q r₊ = 6 φ - Q⁴`. Here `χ` is the spin parameter in the same
units as `M` and `Q` (`χ² + Q² ≤ M²`), and derivatives are with respect to `Q` at fixed `M`; at
`M = 1` these are the dimensionless spin and charge.

## Main results

* `knPoleSpinDeriv`, `knPoleChargeDeriv`: explicit formulas for `∂_χ H` and `∂_Q H`, justified
  by `hasDerivAt_knPole_spin` and `hasDerivAt_knPole_charge` (for `χ² + Q² < M²`);
  `knPoleChargeDeriv_charge_zero`: `∂_Q H = 0` at `Q = 0`.
* `knPoleSpinDeriv_neg`: `∂_χ H < 0` for `σ ≥ 0`, `M > 0`, `χ > 0`, `χ² + Q² < M²`, `A > 0`,
  `φ ≥ 0`.
* `knHorizonPoleH_abs_criticalSpin`: the `|β|` pole value vanishes at `χ = χ_c(Q)`, and
  `knPoleSpinDeriv_criticalSpin_neg`: its spin derivative is negative there.
* Below the Reissner–Nordström threshold `25 Q² < (18 + 2√6) M²`, for every `β`:
  - `continuousAt_knCriticalSpin`: `χ_c` is continuous at `Q`;
  - `analyticAt_knCriticalSpin` (from `contDiffAt_omega_knCriticalSpin`): `χ_c` is
    real-analytic at `Q`; `contDiffAt_knCriticalSpin`: `C^∞` at `Q`;
  - `hasDerivAt_knCriticalSpin`: `χ_c'(Q) = -∂_Q H / ∂_χ H` at `(χ_c(Q), Q)`, `σ = |β|`
    (two-sided, either sign of `Q`; `0` at `Q = 0`).
* On `(-q_RN M, q_RN M)`, `q_RN = √((18 + 2√6)/25)`: `analyticOnNhd_knCriticalSpin`
  (real-analytic), `contDiffOn_knCriticalSpin` (`C^∞`) and
  `continuousOn_deriv_knCriticalSpin_Ioo`. On `[0, q_RN M)`: `contDiffOn_one_knCriticalSpin`
  (`C¹`) and `continuousOn_deriv_knCriticalSpin`, restrictions of the open-interval results.

## Method

* Sign: with `s² = M² - χ² - Q²` one has the identity
  `A s ∂_χ H = -12 χ (M + 4 s) φ - 12 P (B + σ A)`,
  `P = s² (M + 2 s)(M + s) + χ² (M² + 3 M s + 4 s²) + 2 χ⁴ > 0`.
* At `χ_c`: `A > 0`, `B ≥ 0`, and the `-σ` pole value is the `σ` one plus `24 σ A B`, so for
  `σ = |β|` the `σ` pole value is `min h₊ h₋ = 0` (`knCriticalSpin_poleH_min_eq_zero`);
  moreover `φ = Q⁴/6 ≥ 0`.
* Continuity: `H(·, Q₀)` changes sign at `χ₀ = χ_c(Q₀)` with negative derivative, so
  `H(c, Q₀) < 0` for `c` slightly above `χ₀` and `> 0` slightly below; by continuity in `Q`
  this persists for `Q` near `Q₀`. A negative pole value gives exterior negativity, hence
  `χ_c(Q) < c`; a positive `|β|` pole value with `A, B ≥ 0` makes both pole values positive,
  hence `c ≤ χ_c(Q)`.
* Analyticity: the implicit function theorem (`ContDiffAt.implicitFunction`) at order `ω` for
  `(Q, χ) ↦ H(χ, Q)` at `(Q₀, χ₀)` (`H` is `C^ω` there: polynomial in `χ`, `Q` and
  `√(M² - χ² - Q²)` with positive radicand), with `∂_χ H ≠ 0`; continuity of `χ_c` identifies
  it with the implicit function near `Q₀`; then `ContDiffAt.analyticAt`.
* Derivative: differentiate `Q ↦ H(χ_c(Q), Q) ≡ 0` by the chain rule.
-/

namespace PseudoRiemannian

open Real Filter
open scoped Topology ContDiff

/-- The spin derivative `∂_χ H = 12 (A A_χ - B B_χ) - 12 σ (A_χ B + A B_χ)` of the pole value
`H(χ, Q) = knHorizonPoleH σ M χ Q (knOuterHorizon M χ Q)`, with `s = √(M² - χ² - Q²)`,
`r₊ = M + s`, `A = M r₊ - Q² - 2 χ²`, `B = χ (2 r₊ - M)`, `A_χ = M (-χ/s) - 4 χ`,
`B_χ = 2 r₊ - M + 2 χ (-χ/s)`. See `hasDerivAt_knPole_spin`. -/
noncomputable def knPoleSpinDeriv (σ M χ Q : ℝ) : ℝ :=
  12 * ((M * knOuterHorizon M χ Q - Q ^ 2 - 2 * χ ^ 2) *
        (M * (-χ / √(M ^ 2 - χ ^ 2 - Q ^ 2)) - 4 * χ) -
      χ * (2 * knOuterHorizon M χ Q - M) *
        (2 * knOuterHorizon M χ Q - M + 2 * χ * (-χ / √(M ^ 2 - χ ^ 2 - Q ^ 2)))) -
    12 * σ * ((M * (-χ / √(M ^ 2 - χ ^ 2 - Q ^ 2)) - 4 * χ) *
        (χ * (2 * knOuterHorizon M χ Q - M)) +
      (M * knOuterHorizon M χ Q - Q ^ 2 - 2 * χ ^ 2) *
        (2 * knOuterHorizon M χ Q - M + 2 * χ * (-χ / √(M ^ 2 - χ ^ 2 - Q ^ 2))))

/-- The charge derivative `∂_Q H = 12 (A A_Q - B B_Q) - 12 σ (A_Q B + A B_Q) - 4 Q³` of the pole
value, with the notation of `knPoleSpinDeriv`, `A_Q = M (-Q/s) - 2 Q`, `B_Q = 2 χ (-Q/s)`.
See `hasDerivAt_knPole_charge`. -/
noncomputable def knPoleChargeDeriv (σ M χ Q : ℝ) : ℝ :=
  12 * ((M * knOuterHorizon M χ Q - Q ^ 2 - 2 * χ ^ 2) *
        (M * (-Q / √(M ^ 2 - χ ^ 2 - Q ^ 2)) - 2 * Q) -
      χ * (2 * knOuterHorizon M χ Q - M) * (2 * χ * (-Q / √(M ^ 2 - χ ^ 2 - Q ^ 2)))) -
    12 * σ * ((M * (-Q / √(M ^ 2 - χ ^ 2 - Q ^ 2)) - 2 * Q) *
        (χ * (2 * knOuterHorizon M χ Q - M)) +
      (M * knOuterHorizon M χ Q - Q ^ 2 - 2 * χ ^ 2) *
        (2 * χ * (-Q / √(M ^ 2 - χ ^ 2 - Q ^ 2)))) - 4 * Q ^ 3

/-- For `χ² + Q² < M²` the pole value has spin derivative `knPoleSpinDeriv σ M χ Q`. -/
theorem hasDerivAt_knPole_spin (σ M : ℝ) {χ Q : ℝ} (h : χ ^ 2 + Q ^ 2 < M ^ 2) :
    HasDerivAt (fun c => knHorizonPoleH σ M c Q (knOuterHorizon M c Q))
      (knPoleSpinDeriv σ M χ Q) χ := by
  have hu : M ^ 2 - χ ^ 2 - Q ^ 2 ≠ 0 := by linarith
  have hU : HasDerivAt (fun c : ℝ => M ^ 2 - c ^ 2 - Q ^ 2) (-(2 * χ)) χ := by
    have := ((hasDerivAt_pow 2 χ).const_sub (M ^ 2)).sub_const (Q ^ 2)
    convert this using 1
    norm_num
  have hR : HasDerivAt (fun c => knOuterHorizon M c Q) (-χ / √(M ^ 2 - χ ^ 2 - Q ^ 2)) χ := by
    have := (hU.sqrt hu).const_add M
    rw [neg_div, mul_div_mul_left _ _ two_ne_zero, ← neg_div] at this
    exact this
  have hA : HasDerivAt (fun c => M * knOuterHorizon M c Q - Q ^ 2 - 2 * c ^ 2)
      (M * (-χ / √(M ^ 2 - χ ^ 2 - Q ^ 2)) - 4 * χ) χ := by
    have := ((hR.const_mul M).sub_const (Q ^ 2)).sub ((hasDerivAt_pow 2 χ).const_mul 2)
    convert this using 1
    norm_num
    ring
  have hB : HasDerivAt (fun c => c * (2 * knOuterHorizon M c Q - M))
      (2 * knOuterHorizon M χ Q - M + 2 * χ * (-χ / √(M ^ 2 - χ ^ 2 - Q ^ 2))) χ := by
    have := (hasDerivAt_id' χ).mul ((hR.const_mul 2).sub_const M)
    convert this using 1
    ring
  have h' := ((((hA.pow 2).sub (hB.pow 2)).const_mul 6).sub
    ((hA.mul hB).const_mul (12 * σ))).sub_const (Q ^ 4)
  unfold knPoleSpinDeriv
  convert h' using 1
  · funext c
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    unfold knHorizonPoleH
    ring
  · norm_num
    ring

/-- For `χ² + Q² < M²` the pole value has charge derivative `knPoleChargeDeriv σ M χ Q`. -/
theorem hasDerivAt_knPole_charge (σ M : ℝ) {χ Q : ℝ} (h : χ ^ 2 + Q ^ 2 < M ^ 2) :
    HasDerivAt (fun q => knHorizonPoleH σ M χ q (knOuterHorizon M χ q))
      (knPoleChargeDeriv σ M χ Q) Q := by
  have hu : M ^ 2 - χ ^ 2 - Q ^ 2 ≠ 0 := by linarith
  have hU : HasDerivAt (fun q : ℝ => M ^ 2 - χ ^ 2 - q ^ 2) (-(2 * Q)) Q := by
    have := (hasDerivAt_pow 2 Q).const_sub (M ^ 2 - χ ^ 2)
    convert this using 1
    norm_num
  have hR : HasDerivAt (fun q => knOuterHorizon M χ q) (-Q / √(M ^ 2 - χ ^ 2 - Q ^ 2)) Q := by
    have := (hU.sqrt hu).const_add M
    rw [neg_div, mul_div_mul_left _ _ two_ne_zero, ← neg_div] at this
    exact this
  have hA : HasDerivAt (fun q => M * knOuterHorizon M χ q - q ^ 2 - 2 * χ ^ 2)
      (M * (-Q / √(M ^ 2 - χ ^ 2 - Q ^ 2)) - 2 * Q) Q := by
    have := ((hR.const_mul M).sub (hasDerivAt_pow 2 Q)).sub_const (2 * χ ^ 2)
    convert this using 1
    norm_num
  have hB : HasDerivAt (fun q => χ * (2 * knOuterHorizon M χ q - M))
      (2 * χ * (-Q / √(M ^ 2 - χ ^ 2 - Q ^ 2))) Q := by
    have := ((hR.const_mul 2).sub_const M).const_mul χ
    convert this using 1
    ring
  have h' := ((((hA.pow 2).sub (hB.pow 2)).const_mul 6).sub
    ((hA.mul hB).const_mul (12 * σ))).sub (hasDerivAt_pow 4 Q)
  unfold knPoleChargeDeriv
  convert h' using 1
  · funext q
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    unfold knHorizonPoleH
    ring
  · norm_num
    ring

/-- `∂_Q H = 0` at `Q = 0`. -/
theorem knPoleChargeDeriv_charge_zero (σ M χ : ℝ) : knPoleChargeDeriv σ M χ 0 = 0 := by
  unfold knPoleChargeDeriv
  simp

/-- **Sign of the spin derivative.** For `σ ≥ 0`, `0 < M`, `0 < χ`, `χ² + Q² < M²`,
`A = M r₊ - Q² - 2 χ² > 0` and `φ = (H + Q⁴)/6 ≥ 0`: `∂_χ H < 0`. -/
theorem knPoleSpinDeriv_neg {σ M χ Q : ℝ} (hσ : 0 ≤ σ) (hM : 0 < M) (hχ : 0 < χ)
    (h : χ ^ 2 + Q ^ 2 < M ^ 2) (hA : 0 < M * knOuterHorizon M χ Q - Q ^ 2 - 2 * χ ^ 2)
    (hφ : 0 ≤ knHorizonPoleH σ M χ Q (knOuterHorizon M χ Q) + Q ^ 4) :
    knPoleSpinDeriv σ M χ Q < 0 := by
  have hpos : 0 < M ^ 2 - χ ^ 2 - Q ^ 2 := by linarith
  have hs := Real.sqrt_pos.2 hpos
  have hs2 := Real.sq_sqrt hpos.le
  unfold knPoleSpinDeriv
  unfold knHorizonPoleH at hφ
  unfold knOuterHorizon at hA hφ ⊢
  generalize √(M ^ 2 - χ ^ 2 - Q ^ 2) = s at hs hs2 hA hφ ⊢
  have hQ2 : Q ^ 2 = M ^ 2 - χ ^ 2 - s ^ 2 := by linarith
  have hφ' : 0 ≤ (M * (M + s) - Q ^ 2 - 2 * χ ^ 2) ^ 2 - (χ * (2 * (M + s) - M)) ^ 2 -
      2 * σ * (M * (M + s) - Q ^ 2 - 2 * χ ^ 2) * (χ * (2 * (M + s) - M)) := by linarith
  rw [hQ2] at hA hφ'
  rw [hQ2]
  set A := M * (M + s) - (M ^ 2 - χ ^ 2 - s ^ 2) - 2 * χ ^ 2 with hA_def
  set B := χ * (2 * (M + s) - M) with hB_def
  set P := s ^ 2 * (M + 2 * s) * (M + s) + χ ^ 2 * (M ^ 2 + 3 * M * s + 4 * s ^ 2) +
    2 * χ ^ 4 with hP_def
  have hP : 0 < P := by positivity
  have hB : 0 < B := mul_pos hχ (by linarith)
  refine neg_of_mul_neg_right (a := A * s) ?_ (mul_pos hA hs).le
  have t1 : 0 ≤ χ * (M + 4 * s) * (A ^ 2 - B ^ 2 - 2 * σ * A * B) :=
    mul_nonneg (mul_nonneg hχ.le (by linarith)) hφ'
  have t2 : 0 < P * (B + σ * A) := mul_pos hP (by nlinarith [mul_nonneg hσ hA.le])
  calc _ = -12 * (χ * (M + 4 * s) * (A ^ 2 - B ^ 2 - 2 * σ * A * B)) -
        12 * (P * (B + σ * A)) := by
        rw [hA_def, hB_def, hP_def]
        field_simp
        ring
    _ < 0 := by linarith

/-! ### Pole values at the critical spin -/

/-- Copy of the private `pole_algebra'` of `KerrNewmanThresholdMonotone.lean`. -/
private theorem pole_algebra' {β M a Q rp : ℝ} (hM : 0 < M) (ha : 0 ≤ a) (haM : a ≤ M)
    (hrp : M ≤ rp) (hΔ : rp ^ 2 + a ^ 2 = 2 * M * rp - Q ^ 2) (hβ : 0 ≤ β)
    (hex : ¬(Q = 0 ∧ a ^ 2 = M ^ 2 ∧ β = 0))
    (hp : 0 ≤ knHorizonPoleH β M a Q rp) (hm : 0 ≤ knHorizonPoleH (-β) M a Q rp) :
    0 < M * rp - Q ^ 2 ∧ 0 ≤ M * rp - Q ^ 2 - 2 * a ^ 2 ∧
      0 ≤ (M * rp - Q ^ 2 - 2 * a ^ 2) ^ 2 - (a * (2 * rp - M)) ^ 2 ∧
      0 ≤ (M * rp - Q ^ 2 - 2 * a ^ 2) ^ 2 - (a * (2 * rp - M)) ^ 2 -
        2 * β * (M * rp - Q ^ 2 - 2 * a ^ 2) * (a * (2 * rp - M)) := by
  have hrp0 : 0 < rp := by linarith
  have hQ4 : 0 ≤ Q ^ 4 := by positivity
  have ep : knHorizonPoleH β M a Q rp =
      6 * ((M * rp - Q ^ 2 - 2 * a ^ 2) ^ 2 - (a * (2 * rp - M)) ^ 2 -
        2 * β * (M * rp - Q ^ 2 - 2 * a ^ 2) * (a * (2 * rp - M))) - Q ^ 4 := by
    unfold knHorizonPoleH; ring
  have em : knHorizonPoleH (-β) M a Q rp =
      6 * ((M * rp - Q ^ 2 - 2 * a ^ 2) ^ 2 - (a * (2 * rp - M)) ^ 2 +
        2 * β * (M * rp - Q ^ 2 - 2 * a ^ 2) * (a * (2 * rp - M))) - Q ^ 4 := by
    unfold knHorizonPoleH; ring
  have hP : 0 ≤ (M * rp - Q ^ 2 - 2 * a ^ 2) ^ 2 - (a * (2 * rp - M)) ^ 2 -
      2 * β * (M * rp - Q ^ 2 - 2 * a ^ 2) * (a * (2 * rp - M)) := by linarith
  have hAB : 0 ≤ (M * rp - Q ^ 2 - 2 * a ^ 2) ^ 2 - (a * (2 * rp - M)) ^ 2 := by linarith
  have hB : 0 ≤ a * (2 * rp - M) := mul_nonneg ha (by linarith)
  have hu : 0 < M * rp - Q ^ 2 := by
    by_contra hc
    rw [not_lt] at hc
    have h1 : 0 ≤ rp * (rp - M) := mul_nonneg hrp0.le (by linarith)
    have ha2 : a ^ 2 ≤ 0 := by nlinarith
    have ha0 : a = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm ha2 (sq_nonneg a))
    have hA0 : M * rp - Q ^ 2 = 0 := le_antisymm hc (by nlinarith)
    have hQ2 : Q ^ 2 = M * rp := by linarith
    have hQ4' : 0 < Q ^ 4 := by
      rw [show Q ^ 4 = (Q ^ 2) ^ 2 by ring, hQ2]
      positivity
    have hA0sq : (M * rp - Q ^ 2) ^ 2 = 0 := by rw [hA0]; ring
    rw [ep, ha0] at hp
    nlinarith
  have hA : 0 ≤ M * rp - Q ^ 2 - 2 * a ^ 2 := by
    by_contra hc
    rw [not_le] at hc
    have hsum : (M * rp - Q ^ 2 - 2 * a ^ 2) + a * (2 * rp - M) =
        (rp - M) * rp + a * (rp - a) + a * (rp - M) := by
      linear_combination (-1 : ℝ) * hΔ
    have t1 : 0 ≤ (rp - M) * rp := mul_nonneg (by linarith) hrp0.le
    have t2 : 0 ≤ a * (rp - a) := mul_nonneg ha (by linarith)
    have t3 : 0 ≤ a * (rp - M) := mul_nonneg ha (by linarith)
    have hle : (M * rp - Q ^ 2 - 2 * a ^ 2) + a * (2 * rp - M) ≤ 0 := by nlinarith
    have hrpM : rp = M := le_antisymm (by nlinarith) hrp
    have hapos : 0 < a := by
      rcases ha.lt_or_eq with h | h
      · exact h
      · exfalso
        have : a * (2 * rp - M) = 0 := by rw [← h]; ring
        linarith
    have haM' : a = M := le_antisymm haM (by rw [hrpM] at t2; nlinarith)
    have hQ : Q = 0 := by
      have : Q ^ 2 = 0 := by rw [hrpM, haM'] at hΔ; linarith
      exact (pow_eq_zero_iff two_ne_zero).1 this
    have hβ0 : β = 0 := by
      rw [em, hrpM, haM', hQ] at hm
      exact le_antisymm (by nlinarith [pow_pos hM 4]) hβ
    exact hex ⟨hQ, by rw [haM'], hβ0⟩
  exact ⟨hu, hA, hAB, hP⟩

/-- Copy of the private `pole_A_pos` of `KerrNewmanThresholdMonotone.lean`. -/
private theorem pole_A_pos {β M a Q rp : ℝ} (hM : 0 < M) (ha : 0 ≤ a) (hrp : M ≤ rp)
    (hu : 0 < M * rp - Q ^ 2)
    (hP : 0 ≤ (M * rp - Q ^ 2 - 2 * a ^ 2) ^ 2 - (a * (2 * rp - M)) ^ 2 -
        2 * β * (M * rp - Q ^ 2 - 2 * a ^ 2) * (a * (2 * rp - M)))
    (hA : 0 ≤ M * rp - Q ^ 2 - 2 * a ^ 2) :
    0 < M * rp - Q ^ 2 - 2 * a ^ 2 := by
  rcases hA.lt_or_eq with h | h
  · exact h
  · exfalso
    rw [← h] at hP
    have hB0 : a * (2 * rp - M) = 0 := by nlinarith [sq_nonneg (a * (2 * rp - M))]
    have ha0 : a = 0 := by
      rcases mul_eq_zero.1 hB0 with h' | h'
      · exact h'
      · linarith
    rw [ha0] at h
    linarith

/-- Copy of the private `poles_of_not_neg` of `KerrNewmanThresholdMonotone.lean`. -/
private theorem poles_of_not_neg {β M a Q : ℝ} (hM : 0 < M) (h : a ^ 2 + Q ^ 2 ≤ M ^ 2)
    (hno : ¬ ∃ x ∈ knDomain M a Q, knOuterHorizon M a Q < x 1 ∧ knMixedInvariant β M a Q x < 0) :
    0 ≤ knHorizonPoleH β M a Q (knOuterHorizon M a Q) ∧
      0 ≤ knHorizonPoleH (-β) M a Q (knOuterHorizon M a Q) := by
  constructor
  · by_contra hc
    exact hno (exists_knMixedInvariant_neg_of_north hM h (not_le.1 hc))
  · by_contra hc
    rw [← knHorizonPoleH_neg_spin] at hc
    exact hno (exists_knMixedInvariant_neg_of_south hM h (not_le.1 hc))

/-- Copy of the private `not_neg_of_poles` of `KerrNewmanThresholdMonotone.lean`. -/
private theorem not_neg_of_poles {β M a Q : ℝ} (hM : 0 < M) (h : a ^ 2 + Q ^ 2 ≤ M ^ 2)
    (hex : ¬(Q = 0 ∧ a ^ 2 = M ^ 2 ∧ β = 0))
    (hp : 0 ≤ knHorizonPoleH β M a Q (knOuterHorizon M a Q))
    (hm : 0 ≤ knHorizonPoleH (-β) M a Q (knOuterHorizon M a Q)) :
    ¬ ∃ x ∈ knDomain M a Q, knOuterHorizon M a Q < x 1 ∧ knMixedInvariant β M a Q x < 0 := by
  rintro ⟨x, hx, hr, hneg⟩
  have := knMixedInvariant_nonneg_of_horizon_poles hM h hex hp hm hx hr.le
  linarith

/-- The `-σ` pole value is the `σ` pole value plus `24 σ A B`. -/
private theorem knHorizonPoleH_neg_eq (σ M χ Q r : ℝ) :
    knHorizonPoleH (-σ) M χ Q r = knHorizonPoleH σ M χ Q r +
      24 * σ * (M * r - Q ^ 2 - 2 * χ ^ 2) * (χ * (2 * r - M)) := by
  unfold knHorizonPoleH; ring

/-- The `|β|` and `-|β|` pole values are the `β` and `-β` ones, in some order. -/
private theorem pole_abs_cases (β M χ Q r : ℝ) :
    (knHorizonPoleH |β| M χ Q r = knHorizonPoleH β M χ Q r ∧
        knHorizonPoleH (-|β|) M χ Q r = knHorizonPoleH (-β) M χ Q r) ∨
      (knHorizonPoleH |β| M χ Q r = knHorizonPoleH (-β) M χ Q r ∧
        knHorizonPoleH (-|β|) M χ Q r = knHorizonPoleH β M χ Q r) := by
  rcases le_total 0 β with hβ | hβ
  · left
    rw [abs_of_nonneg hβ]
    exact ⟨rfl, rfl⟩
  · right
    rw [abs_of_nonpos hβ, neg_neg]
    exact ⟨rfl, rfl⟩

/-- At the critical spin: `χ_c > 0`, `χ_c² + Q² < M²`, `A > 0`, and the `|β|` pole value
vanishes. -/
private theorem crit_facts (β : ℝ) {M Q : ℝ} (hM : 0 < M)
    (hQ : 25 * Q ^ 2 < (18 + 2 * √6) * M ^ 2) :
    0 < knCriticalSpin β M Q ∧ knCriticalSpin β M Q ^ 2 + Q ^ 2 < M ^ 2 ∧
      0 < M * knOuterHorizon M (knCriticalSpin β M Q) Q - Q ^ 2 -
        2 * knCriticalSpin β M Q ^ 2 ∧
      knHorizonPoleH |β| M (knCriticalSpin β M Q) Q
        (knOuterHorizon M (knCriticalSpin β M Q) Q) = 0 := by
  have hc0 := knCriticalSpin_pos β hM hQ
  have hsq := knCriticalSpin_sq_lt (β := β) hM hQ
  have hmin := knCriticalSpin_poleH_min_eq_zero (β := β) hM hQ
  set χ := knCriticalSpin β M Q
  have hroom : χ ^ 2 + Q ^ 2 < M ^ 2 := by nlinarith [sq_nonneg χ]
  obtain ⟨hp, hm⟩ := le_min_iff.1 hmin.ge
  have hΔ := knOuterHorizon_sq_add_sq hroom.le
  have hrM := le_knOuterHorizon M χ Q
  have haM : χ ≤ M := by nlinarith [sq_nonneg Q]
  set r := knOuterHorizon M χ Q
  have hpa : 0 ≤ knHorizonPoleH |β| M χ Q r ∧ 0 ≤ knHorizonPoleH (-|β|) M χ Q r := by
    rcases pole_abs_cases β M χ Q r with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; exact ⟨hp, hm⟩
    · rw [e1, e2]; exact ⟨hm, hp⟩
  have hex : ¬(Q = 0 ∧ χ ^ 2 = M ^ 2 ∧ |β| = 0) := fun h' => by
    nlinarith [h'.2.1, sq_nonneg Q]
  obtain ⟨hu, hA, -, hP⟩ := pole_algebra' hM hc0.le haM hrM hΔ (abs_nonneg β) hex hpa.1 hpa.2
  have hApos := pole_A_pos hM hc0.le hrM hu hP hA
  refine ⟨hc0, hroom, hApos, le_antisymm ?_ hpa.1⟩
  have hB : 0 ≤ χ * (2 * r - M) := mul_nonneg hc0.le (by linarith)
  have hle : knHorizonPoleH |β| M χ Q r ≤ knHorizonPoleH (-|β|) M χ Q r := by
    rw [knHorizonPoleH_neg_eq]
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 24) (abs_nonneg β))
      hApos.le) hB
    linarith
  rcases pole_abs_cases β M χ Q r with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2] at hle
    rw [e1, ← hmin]
    exact le_min le_rfl hle
  · rw [e1, e2] at hle
    rw [e1, ← hmin]
    exact le_min hle le_rfl

/-- At the critical spin the `|β|` pole value vanishes. -/
theorem knHorizonPoleH_abs_criticalSpin (β : ℝ) {M Q : ℝ} (hM : 0 < M)
    (hQ : 25 * Q ^ 2 < (18 + 2 * √6) * M ^ 2) :
    knHorizonPoleH |β| M (knCriticalSpin β M Q) Q
      (knOuterHorizon M (knCriticalSpin β M Q) Q) = 0 :=
  (crit_facts β hM hQ).2.2.2

/-- The spin derivative of the `|β|` pole value is negative at the critical spin. -/
theorem knPoleSpinDeriv_criticalSpin_neg (β : ℝ) {M Q : ℝ} (hM : 0 < M)
    (hQ : 25 * Q ^ 2 < (18 + 2 * √6) * M ^ 2) :
    knPoleSpinDeriv |β| M (knCriticalSpin β M Q) Q < 0 := by
  obtain ⟨hc0, hroom, hA, hH⟩ := crit_facts β hM hQ
  exact knPoleSpinDeriv_neg (abs_nonneg β) hM hc0 hroom hA (by rw [hH]; positivity)

/-! ### Continuity -/

/-- The pole value is continuous in the charge at fixed spin. -/
private theorem continuous_pole_charge (σ M c : ℝ) :
    Continuous fun Q => knHorizonPoleH σ M c Q (knOuterHorizon M c Q) := by
  unfold knHorizonPoleH knOuterHorizon
  fun_prop

/-- **Continuity of the critical spin** below the Reissner–Nordström threshold. -/
theorem continuousAt_knCriticalSpin (β : ℝ) {M Q₀ : ℝ} (hM : 0 < M)
    (hQ₀ : 25 * Q₀ ^ 2 < (18 + 2 * √6) * M ^ 2) :
    ContinuousAt (knCriticalSpin β M) Q₀ := by
  obtain ⟨hχ0, hroom, hA0, hH0⟩ := crit_facts β hM hQ₀
  set χ₀ := knCriticalSpin β M Q₀ with hχ₀_def
  have hneg : knPoleSpinDeriv |β| M χ₀ Q₀ < 0 := knPoleSpinDeriv_criticalSpin_neg β hM hQ₀
  have hd := hasDerivAt_knPole_spin |β| M hroom
  have hslope := hd.tendsto_slope.eventually (gt_mem_nhds hneg)
  have hcA : Continuous fun c => M * knOuterHorizon M c Q₀ - Q₀ ^ 2 - 2 * c ^ 2 := by
    unfold knOuterHorizon; fun_prop
  have hcR : Continuous fun c : ℝ => c ^ 2 + Q₀ ^ 2 := by fun_prop
  have hnear : ∀ᶠ c in 𝓝 χ₀, 0 < c ∧ c ^ 2 + Q₀ ^ 2 < M ^ 2 ∧
      0 < M * knOuterHorizon M c Q₀ - Q₀ ^ 2 - 2 * c ^ 2 :=
    (lt_mem_nhds hχ0).and (((hcR.tendsto χ₀).eventually (gt_mem_nhds hroom)).and
      ((hcA.tendsto χ₀).eventually (lt_mem_nhds hA0)))
  have hthr : ∀ᶠ Q in 𝓝 Q₀, 25 * Q ^ 2 < (18 + 2 * √6) * M ^ 2 := by
    have : Continuous fun Q : ℝ => 25 * Q ^ 2 := by fun_prop
    exact (this.tendsto Q₀).eventually (gt_mem_nhds hQ₀)
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    have hev : ∀ᶠ c in 𝓝[<] χ₀, ((0 < c ∧ c ^ 2 + Q₀ ^ 2 < M ^ 2 ∧
        0 < M * knOuterHorizon M c Q₀ - Q₀ ^ 2 - 2 * c ^ 2) ∧
        slope (fun c => knHorizonPoleH |β| M c Q₀ (knOuterHorizon M c Q₀)) χ₀ c < 0) ∧
        c ∈ Set.Ioo a χ₀ := by
      refine ((hnear.filter_mono nhdsWithin_le_nhds).and ?_).and (Ioo_mem_nhdsLT ha)
      exact hslope.filter_mono (nhdsWithin_mono χ₀
        (show Set.Iio χ₀ ⊆ {χ₀}ᶜ from fun x hx => ne_of_lt hx))
    obtain ⟨c, ⟨⟨hc0, hcroom, hcA⟩, hcs⟩, hca, hcχ⟩ := hev.exists
    have hgc : 0 < knHorizonPoleH |β| M c Q₀ (knOuterHorizon M c Q₀) := by
      rw [slope_def_field, hH0, sub_zero] at hcs
      rcases div_neg_iff.1 hcs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact h1 | (exfalso; linarith)
    have hcA' : Continuous fun Q => M * knOuterHorizon M c Q - Q ^ 2 - 2 * c ^ 2 := by
      unfold knOuterHorizon; fun_prop
    have hcR' : Continuous fun Q : ℝ => c ^ 2 + Q ^ 2 := by fun_prop
    filter_upwards [hthr, (hcR'.tendsto Q₀).eventually (gt_mem_nhds hcroom),
      (hcA'.tendsto Q₀).eventually (lt_mem_nhds hcA),
      ((continuous_pole_charge |β| M c).tendsto Q₀).eventually (lt_mem_nhds hgc)]
      with Q hQ hQroom hQA hQg
    have hB : 0 ≤ c * (2 * knOuterHorizon M c Q - M) :=
      mul_nonneg hc0.le (by linarith [le_knOuterHorizon M c Q])
    have hgm : 0 < knHorizonPoleH (-|β|) M c Q (knOuterHorizon M c Q) := by
      rw [knHorizonPoleH_neg_eq]
      have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 24) (abs_nonneg β))
        hQA.le) hB
      linarith
    have hpm : 0 < knHorizonPoleH β M c Q (knOuterHorizon M c Q) ∧
        0 < knHorizonPoleH (-β) M c Q (knOuterHorizon M c Q) := by
      rcases pole_abs_cases β M c Q (knOuterHorizon M c Q) with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1] at hQg; rw [e2] at hgm; exact ⟨hQg, hgm⟩
      · rw [e1] at hQg; rw [e2] at hgm; exact ⟨hgm, hQg⟩
    have hmem : c ∈ knNonnegSpinSet β M Q := by
      refine ⟨hc0.le, hQroom.le, not_neg_of_poles hM hQroom.le ?_ hpm.1.le hpm.2.le⟩
      rintro ⟨-, h2, -⟩
      nlinarith [sq_nonneg Q]
    exact hca.trans_le (le_csSup (knNonnegSpinSet_bddAbove β hM.le Q) hmem)
  · intro b hb
    have hev : ∀ᶠ c in 𝓝[>] χ₀, ((0 < c ∧ c ^ 2 + Q₀ ^ 2 < M ^ 2 ∧
        0 < M * knOuterHorizon M c Q₀ - Q₀ ^ 2 - 2 * c ^ 2) ∧
        slope (fun c => knHorizonPoleH |β| M c Q₀ (knOuterHorizon M c Q₀)) χ₀ c < 0) ∧
        c ∈ Set.Ioo χ₀ b := by
      refine ((hnear.filter_mono nhdsWithin_le_nhds).and ?_).and (Ioo_mem_nhdsGT hb)
      exact hslope.filter_mono (nhdsWithin_mono χ₀
        (show Set.Ioi χ₀ ⊆ {χ₀}ᶜ from fun x hx => ne_of_gt hx))
    obtain ⟨c, ⟨⟨hc0, hcroom, -⟩, hcs⟩, hcχ, hcb⟩ := hev.exists
    have hgc : knHorizonPoleH |β| M c Q₀ (knOuterHorizon M c Q₀) < 0 := by
      rw [slope_def_field, hH0, sub_zero] at hcs
      rcases div_neg_iff.1 hcs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact h1 | (exfalso; linarith)
    have hcR' : Continuous fun Q : ℝ => c ^ 2 + Q ^ 2 := by fun_prop
    filter_upwards [hthr, (hcR'.tendsto Q₀).eventually (gt_mem_nhds hcroom),
      ((continuous_pole_charge |β| M c).tendsto Q₀).eventually (gt_mem_nhds hgc)]
      with Q hQ hQroom hQg
    have hneg_ex : ∃ x ∈ knDomain M c Q, knOuterHorizon M c Q < x 1 ∧
        knMixedInvariant β M c Q x < 0 := by
      by_contra hno
      obtain ⟨hp, hm⟩ := poles_of_not_neg hM hQroom.le hno
      rcases pole_abs_cases β M c Q (knOuterHorizon M c Q) with ⟨e1, -⟩ | ⟨e1, -⟩
      · rw [e1] at hQg; linarith
      · rw [e1] at hQg; linarith
    exact ((kn_exterior_neg_iff_criticalSpin_lt hM hQ hc0.le hQroom.le).1 hneg_ex).trans hcb

/-! ### Analyticity via the implicit function theorem -/

/-- The pole value as a function of `(Q, χ)`. -/
private noncomputable def poleF (σ M : ℝ) (p : ℝ × ℝ) : ℝ :=
  knHorizonPoleH σ M p.2 p.1 (knOuterHorizon M p.2 p.1)

/-- `poleF` is `C^n` where `χ² + Q² < M²`. -/
private theorem contDiffAt_poleF (σ M : ℝ) {u : ℝ × ℝ} (h : u.2 ^ 2 + u.1 ^ 2 < M ^ 2)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (poleF σ M) u := by
  have hs : ContDiffAt ℝ n (fun p : ℝ × ℝ => √(M ^ 2 - p.2 ^ 2 - p.1 ^ 2)) u :=
    ContDiffAt.sqrt (by fun_prop) (sub_pos.2 (by linarith)).ne'
  unfold poleF knHorizonPoleH knOuterHorizon
  fun_prop

/-- The `χ`-partial derivative of `poleF` is `knPoleSpinDeriv`. -/
private theorem fderiv_poleF_inr (σ M : ℝ) {u : ℝ × ℝ} (h : u.2 ^ 2 + u.1 ^ 2 < M ^ 2) :
    (fderiv ℝ (poleF σ M) u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 =
      knPoleSpinDeriv σ M u.2 u.1 := by
  have hdiff : DifferentiableAt ℝ (poleF σ M) u :=
    (contDiffAt_poleF σ M h (n := 1)).differentiableAt one_ne_zero
  have h1 := (hdiff.hasFDerivAt.comp u.2 (hasFDerivAt_prodMk_right u.1 u.2)).hasDerivAt
  exact h1.unique (hasDerivAt_knPole_spin σ M h)

/-- The `Q`-partial derivative of `poleF` is `knPoleChargeDeriv`. -/
private theorem fderiv_poleF_inl (σ M : ℝ) {u : ℝ × ℝ} (h : u.2 ^ 2 + u.1 ^ 2 < M ^ 2) :
    (fderiv ℝ (poleF σ M) u ∘L ContinuousLinearMap.inl ℝ ℝ ℝ) 1 =
      knPoleChargeDeriv σ M u.2 u.1 := by
  have hdiff : DifferentiableAt ℝ (poleF σ M) u :=
    (contDiffAt_poleF σ M h (n := 1)).differentiableAt one_ne_zero
  have h1 := (hdiff.hasFDerivAt.comp u.1 (hasFDerivAt_prodMk_left u.1 u.2)).hasDerivAt
  exact h1.unique (hasDerivAt_knPole_charge σ M h)

/-- The `χ`-partial derivative of `poleF` is invertible where it is nonzero. -/
private theorem isInvertible_poleF (σ M : ℝ) {u : ℝ × ℝ} (h : u.2 ^ 2 + u.1 ^ 2 < M ^ 2)
    (hne : knPoleSpinDeriv σ M u.2 u.1 ≠ 0) :
    (fderiv ℝ (poleF σ M) u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne), ?_⟩
  apply ContinuousLinearMap.ext_ring
  rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquivAut_apply,
    fderiv_poleF_inr σ M h, Units.val_mk0, one_mul]

/-- **The critical spin is analytic in the charge** below the Reissner–Nordström threshold,
in the `ContDiffAt ℝ ω` form: for `0 < M` and `25 Q² < (18 + 2√6) M²`, `knCriticalSpin β M`
is `C^ω` at `Q`. -/
theorem contDiffAt_omega_knCriticalSpin (β : ℝ) {M Q₀ : ℝ} (hM : 0 < M)
    (hQ₀ : 25 * Q₀ ^ 2 < (18 + 2 * √6) * M ^ 2) :
    ContDiffAt ℝ ω (knCriticalSpin β M) Q₀ := by
  obtain ⟨-, hroom, -, hH0⟩ := crit_facts β hM hQ₀
  have hneg := knPoleSpinDeriv_criticalSpin_neg β hM hQ₀
  set χ₀ := knCriticalSpin β M Q₀ with hχ₀_def
  have cdf : ContDiffAt ℝ ω (poleF |β| M) (Q₀, χ₀) := contDiffAt_poleF |β| M hroom
  have hinv := isInvertible_poleF |β| M (u := (Q₀, χ₀)) hroom hneg.ne
  have pn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hev := cdf.eventually_apply_eq_iff_implicitFunction pn hinv
  have htend : Tendsto (fun Q => (Q, knCriticalSpin β M Q)) (𝓝 Q₀) (𝓝 (Q₀, χ₀)) :=
    continuousAt_id.prodMk (continuousAt_knCriticalSpin β hM hQ₀)
  have hthr : ∀ᶠ Q in 𝓝 Q₀, 25 * Q ^ 2 < (18 + 2 * √6) * M ^ 2 := by
    have : Continuous fun Q : ℝ => 25 * Q ^ 2 := by fun_prop
    exact (this.tendsto Q₀).eventually (gt_mem_nhds hQ₀)
  have heq : knCriticalSpin β M =ᶠ[𝓝 Q₀] cdf.implicitFunction pn hinv := by
    filter_upwards [htend.eventually hev, hthr] with Q h1 hQ
    refine (h1.1 ?_).symm
    change knHorizonPoleH |β| M (knCriticalSpin β M Q) Q
      (knOuterHorizon M (knCriticalSpin β M Q) Q) = knHorizonPoleH |β| M χ₀ Q₀
      (knOuterHorizon M χ₀ Q₀)
    rw [knHorizonPoleH_abs_criticalSpin β hM hQ, hH0]
  exact (cdf.contDiffAt_implicitFunction pn hinv).congr_of_eventuallyEq heq

/-- **The critical spin is real-analytic in the charge** below the Reissner–Nordström
threshold: for `0 < M` and `25 Q² < (18 + 2√6) M²`, `knCriticalSpin β M` is analytic at `Q`
(in `Q`, at fixed `M` and `β`). -/
theorem analyticAt_knCriticalSpin (β : ℝ) {M Q₀ : ℝ} (hM : 0 < M)
    (hQ₀ : 25 * Q₀ ^ 2 < (18 + 2 * √6) * M ^ 2) :
    AnalyticAt ℝ (knCriticalSpin β M) Q₀ :=
  (contDiffAt_omega_knCriticalSpin β hM hQ₀).analyticAt

/-- **The critical spin is smooth in the charge** below the Reissner–Nordström threshold:
for `0 < M` and `25 Q² < (18 + 2√6) M²`, `knCriticalSpin β M` is `C^∞` at `Q`. -/
theorem contDiffAt_knCriticalSpin (β : ℝ) {M Q₀ : ℝ} (hM : 0 < M)
    (hQ₀ : 25 * Q₀ ^ 2 < (18 + 2 * √6) * M ^ 2) :
    ContDiffAt ℝ ∞ (knCriticalSpin β M) Q₀ :=
  (contDiffAt_omega_knCriticalSpin β hM hQ₀).of_le le_top

/-- **Charge derivative of the critical spin.** For `0 < M` and `25 Q² < (18 + 2√6) M²`
(either sign of `Q`), with `χ_c = knCriticalSpin β M Q`, the function `Q ↦ knCriticalSpin β M Q`
has (two-sided) derivative `-∂_Q H / ∂_χ H` evaluated at `(χ_c, Q)` with `σ = |β|`. The
denominator is negative (`knPoleSpinDeriv_criticalSpin_neg`); the numerator vanishes at `Q = 0`
(`knPoleChargeDeriv_charge_zero`). -/
theorem hasDerivAt_knCriticalSpin (β : ℝ) {M Q : ℝ} (hM : 0 < M)
    (hQ : 25 * Q ^ 2 < (18 + 2 * √6) * M ^ 2) :
    HasDerivAt (knCriticalSpin β M)
      (-knPoleChargeDeriv |β| M (knCriticalSpin β M Q) Q /
        knPoleSpinDeriv |β| M (knCriticalSpin β M Q) Q) Q := by
  have hcd := contDiffAt_knCriticalSpin β hM hQ
  have hχ : HasDerivAt (knCriticalSpin β M) (deriv (knCriticalSpin β M) Q) Q :=
    (hcd.differentiableAt (by simp)).hasDerivAt
  obtain ⟨-, hroom, -, -⟩ := crit_facts β hM hQ
  have hneg := knPoleSpinDeriv_criticalSpin_neg β hM hQ
  set χ₀ := knCriticalSpin β M Q with hχ₀_def
  set d := deriv (knCriticalSpin β M) Q with hd_def
  have hfd : HasFDerivAt (poleF |β| M) (fderiv ℝ (poleF |β| M) (Q, χ₀)) (Q, χ₀) :=
    ((contDiffAt_poleF |β| M (u := (Q, χ₀)) hroom (n := 1)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hpath : HasDerivAt (fun q => (q, knCriticalSpin β M q)) ((1 : ℝ), d) Q :=
    (hasDerivAt_id' Q).prodMk hχ
  have hg := hfd.comp_hasDerivAt Q hpath
  have hthr : ∀ᶠ q in 𝓝 Q, 25 * q ^ 2 < (18 + 2 * √6) * M ^ 2 := by
    have : Continuous fun q : ℝ => 25 * q ^ 2 := by fun_prop
    exact (this.tendsto Q).eventually (gt_mem_nhds hQ)
  have hg0 : HasDerivAt (poleF |β| M ∘ fun q => (q, knCriticalSpin β M q)) 0 Q := by
    apply (hasDerivAt_const Q (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hthr] with q hq
    exact knHorizonPoleH_abs_criticalSpin β hM hq
  have hL := hg.unique hg0
  have e1 := fderiv_poleF_inl |β| M (u := (Q, χ₀)) hroom
  have e2 := fderiv_poleF_inr |β| M (u := (Q, χ₀)) hroom
  rw [ContinuousLinearMap.comp_apply] at e1 e2
  have hsplit : ((1 : ℝ), d) = ContinuousLinearMap.inl ℝ ℝ ℝ 1 +
      d • ContinuousLinearMap.inr ℝ ℝ ℝ 1 := by simp
  rw [hsplit, map_add, map_smul, e1, e2, smul_eq_mul] at hL
  have hd : d = -knPoleChargeDeriv |β| M χ₀ Q / knPoleSpinDeriv |β| M χ₀ Q := by
    dsimp only at hL
    rw [eq_div_iff hneg.ne]
    linarith
  rw [← hd]
  exact hχ

/-- `|Q| < q_RN M` is the threshold condition. -/
private theorem sq_lt_of_abs_lt {M Q : ℝ} (h : |Q| < √((18 + 2 * √6) / 25) * M) :
    25 * Q ^ 2 < (18 + 2 * √6) * M ^ 2 := by
  have hc : 0 ≤ (18 + 2 * √6) / 25 := by positivity
  have := pow_lt_pow_left₀ h (abs_nonneg Q) two_ne_zero
  rw [sq_abs, mul_pow, Real.sq_sqrt hc] at this
  linarith

/-- `χ_c` is `C^∞` on `(-q_RN M, q_RN M)`, `q_RN = √((18 + 2√6)/25)`. -/
theorem contDiffOn_knCriticalSpin (β : ℝ) {M : ℝ} (hM : 0 < M) :
    ContDiffOn ℝ ∞ (knCriticalSpin β M)
      (Set.Ioo (-(√((18 + 2 * √6) / 25) * M)) (√((18 + 2 * √6) / 25) * M)) := by
  intro Q hQ
  exact (contDiffAt_knCriticalSpin β hM (sq_lt_of_abs_lt (abs_lt.2 hQ))).contDiffWithinAt

/-- `χ_c` is real-analytic on `(-q_RN M, q_RN M)`, `q_RN = √((18 + 2√6)/25)` (analytic at every
point of the open interval; no statement at the endpoints). -/
theorem analyticOnNhd_knCriticalSpin (β : ℝ) {M : ℝ} (hM : 0 < M) :
    AnalyticOnNhd ℝ (knCriticalSpin β M)
      (Set.Ioo (-(√((18 + 2 * √6) / 25) * M)) (√((18 + 2 * √6) / 25) * M)) := fun _ hQ =>
  analyticAt_knCriticalSpin β hM (sq_lt_of_abs_lt (abs_lt.2 hQ))

/-- `χ_c` is `C¹` on `[0, q_RN M)`, `q_RN = √((18 + 2√6)/25)`. This is the restriction of
`contDiffOn_knCriticalSpin`: `χ_c` is differentiable (two-sided) at every point of the
interval, including `0`, so `derivWithin` on `[0, q_RN M)` agrees with `deriv` there. -/
theorem contDiffOn_one_knCriticalSpin (β : ℝ) {M : ℝ} (hM : 0 < M) :
    ContDiffOn ℝ 1 (knCriticalSpin β M) (Set.Ico 0 (√((18 + 2 * √6) / 25) * M)) := by
  have hq : 0 < √((18 + 2 * √6) / 25) * M := mul_pos (Real.sqrt_pos.2 (by positivity)) hM
  refine ((contDiffOn_knCriticalSpin β hM).of_le (by exact_mod_cast le_top)).mono ?_
  rintro Q ⟨h0, h1⟩
  exact ⟨by linarith, h1⟩

/-- The (two-sided) derivative `χ_c'` is continuous on `(-q_RN M, q_RN M)`,
`q_RN = √((18 + 2√6)/25)`; its value is given by `hasDerivAt_knCriticalSpin`. -/
theorem continuousOn_deriv_knCriticalSpin_Ioo (β : ℝ) {M : ℝ} (hM : 0 < M) :
    ContinuousOn (deriv (knCriticalSpin β M))
      (Set.Ioo (-(√((18 + 2 * √6) / 25) * M)) (√((18 + 2 * √6) / 25) * M)) :=
  (contDiffOn_knCriticalSpin β hM).continuousOn_deriv_of_isOpen isOpen_Ioo
    (by exact_mod_cast le_top)

/-- The (two-sided) derivative `χ_c'` is continuous on `[0, q_RN M)`,
`q_RN = √((18 + 2√6)/25)`; its value is given by `hasDerivAt_knCriticalSpin`, and it is `0`
at `Q = 0`. Restriction of `continuousOn_deriv_knCriticalSpin_Ioo`. -/
theorem continuousOn_deriv_knCriticalSpin (β : ℝ) {M : ℝ} (hM : 0 < M) :
    ContinuousOn (deriv (knCriticalSpin β M)) (Set.Ico 0 (√((18 + 2 * √6) / 25) * M)) := by
  have hq : 0 < √((18 + 2 * √6) / 25) * M := mul_pos (Real.sqrt_pos.2 (by positivity)) hM
  refine (continuousOn_deriv_knCriticalSpin_Ioo β hM).mono ?_
  rintro Q ⟨h0, h1⟩
  exact ⟨by linarith, h1⟩

/-- `deriv` form of `hasDerivAt_knCriticalSpin`. -/
theorem deriv_knCriticalSpin (β : ℝ) {M Q : ℝ} (hM : 0 < M)
    (hQ : 25 * Q ^ 2 < (18 + 2 * √6) * M ^ 2) :
    deriv (knCriticalSpin β M) Q =
      -knPoleChargeDeriv |β| M (knCriticalSpin β M Q) Q /
        knPoleSpinDeriv |β| M (knCriticalSpin β M Q) Q :=
  (hasDerivAt_knCriticalSpin β hM hQ).deriv

end PseudoRiemannian
