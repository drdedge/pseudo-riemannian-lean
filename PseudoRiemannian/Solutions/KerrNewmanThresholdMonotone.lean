import PseudoRiemannian.Solutions.KerrNewmanThresholdConverse

/-!
# Exterior negativity of `G + β P` on Kerr–Newman: monotonicity and the critical spin

Conventions as in `KerrNewmanThreshold.lean` and `KerrNewmanThresholdConverse.lean`. With
`r₊ = knOuterHorizon M a Q`, `A = M r₊ - Q² - 2 a²`, `B = a (2 r₊ - M)`, the horizon-pole values
are `h₊ = knHorizonPoleH β M a Q r₊ = 6 (A² - B²) - 12 β A B - Q⁴` and
`h₋ = knHorizonPoleH (-β) M a Q r₊`. By `knMixedInvariant_exterior_neg_iff`, exterior
negativity of `G + β P` is `min h₊ h₋ < 0` (extremal Kerr with `β = 0` excluded).

## Main results

* `knHorizonPoleH_pos_of_charge_lt`: if `h₊, h₋ ≥ 0` at `(a, Q₁)` with `a² + Q₁² ≤ M²`, then
  `h₊, h₋ > 0` at `(a, Q₀)` for every `Q₀² < Q₁²`. Consequently
  `kn_exterior_neg_mono_charge`: exterior negativity at `(a, Q₀)` implies it at `(a, Q₁)`.
* `knHorizonPoleH_nonneg_of_spin_le`: at fixed `Q ≠ 0`, `h₊, h₋ ≥ 0` at spin `a` implies the
  same at every spin `a' ∈ [0, a]`.
* `knCriticalSpin β M Q = sSup (knNonnegSpinSet β M Q)`, the supremum of the spins `χ ≥ 0`,
  `χ² + Q² ≤ M²`, at which `G + β P` is nowhere negative outside `r₊`. Below the
  Reissner–Nordström threshold `25 Q² < (18 + 2√6) M²`:
  - `knCriticalSpin_mem` (`Q ≠ 0`): the supremum is attained;
  - `knCriticalSpin_strictAntiOn`, `knCriticalSpin_lt_of_abs_lt`: strictly decreasing in `|Q|`
    on `[0, q_RN M)`, `q_RN = √((18 + 2√6)/25)`;
  - `kn_exterior_neg_iff_criticalSpin_lt`: for `0 ≤ χ`, `χ² + Q² ≤ M²`, exterior negativity
    iff `χ_c < χ`; `kn_exterior_neg_iff_criticalSpin_lt_abs`: the same with `|a|` for either
    sign of `a` (`kn_exterior_neg_neg_spin`: negativity is even in the spin);
  - `knCriticalSpin_pos`: `0 < χ_c`;
  - `knCriticalSpin_sq_lt`: `2 χ_c² < M² - Q²`;
  - `knCriticalSpin_charge_zero`: `χ_c(β, M, 0) = M sin (π/6 - arctan |β| / 3)`
    (`M * kerrMixedThreshold β`);
  - `tendsto_knCriticalSpin_rnThreshold`: `χ_c → 0` as `Q ↑ q_RN M`;
  - `knCriticalSpin_poleH_min_eq_zero`: `min h₊ h₋ = 0` at `χ = χ_c`, so a horizon pole is a
    zero of `knMixedPoly` there (`exists_knMixedPoly_eq_zero_at_criticalSpin`);
  - `hasDerivAt_knCriticalSpin_zero`: `∂_Q χ_c = 0` at `Q = 0` (two-sided), from
    `χ_c(0) - C Q² ≤ χ_c(Q) ≤ χ_c(0)` for small `|Q|` (`knCriticalSpin_charge_zero_sub_le`).

## Method

No implicit-function theorem is used. Put `φ(A, B) = A² - B² - 2 β A B` (so
`h₊ = 6 φ - Q⁴`). `phi_mono`: for `β ≥ 0`, `0 < A ≤ A'`, `B, B' ≥ 0`, `A B' ≤ A' B` and
`φ(A, B) ≥ 0`, one has `φ(A, B) ≤ φ(A', B')`, from
`A² φ(A', B') - A'² φ(A, B) = (A' B - A B') (A' B + A B') + 2 β A A' (A' B - A B') ≥ 0`.

* Charge: at fixed `a`, `Q₀² < Q₁²` gives `r₁ < r₀`; on the horizon `A = r² - M r - a²`, so
  `A₀ - A₁ = (r₀ - r₁)(r₀ + r₁ - M) ≥ 0` and
  `A₀ B₁ - A₁ B₀ = a (r₀ - r₁) ((2r₀ - M)(2r₁ - M) + M² + 4a²) / 2 ≥ 0`. With `Q₀⁴ < Q₁⁴`
  this gives `h₊(Q₀) > h₊(Q₁) ≥ 0`, and `h₋ = h₊ + 24 β A B ≥ h₊`.
* Spin: at fixed `Q`, `0 ≤ a' ≤ a` gives `r ≤ r'`; with `A = r (r - M) - a²` the cross term
  `A' B - A B'` is a sum of products of `a r' - a' r ≥ 0`, `a (r' - M) - a' (r - M) ≥ 0` and
  nonnegative factors.
* `χ_c` strictly decreasing: for `Q₁ ≠ 0` the set is closed (pole form, continuous in `χ`),
  so `χ₁ = χ_c(Q₁)` is attained; the charge step makes both pole values strictly positive at
  `(χ₁, Q₀)`, and continuity gives a larger admissible spin at `Q₀`.
* `Q = 0` reduces to Kerr (`kerr_mixedInvariant_exterior_neg_iff_threshold`).
* Derivative at `Q = 0`: along `χ = χ_c(0) - C s`, `s = Q²`, each pole value is either positive
  at `s = 0` or has positive `s`-derivative there for large `C`; so the path stays in the set for
  small `s > 0`, which is the lower bound. The upper bound is the strict decrease.
* Limit: `h₊ + h₋ ≥ 0` gives `2 χ_c² ≤ M (M + √(M² - Q²)) - Q² - Q²/√6`, which vanishes at
  `Q = q_RN M`.
-/

namespace PseudoRiemannian

open Real Filter
open scoped Topology

/-- `φ(A, B) = A² - B² - 2 β A B` increases under `A ↦ A' ≥ A`, `B/A ↦ B'/A' ≤ B/A`. -/
private theorem phi_mono {β A B A' B' : ℝ} (hβ : 0 ≤ β) (hA : 0 < A) (hAA : A ≤ A')
    (hB : 0 ≤ B) (hB' : 0 ≤ B') (hcross : A * B' ≤ A' * B)
    (hφ : 0 ≤ A ^ 2 - B ^ 2 - 2 * β * A * B) :
    A ^ 2 - B ^ 2 - 2 * β * A * B ≤ A' ^ 2 - B' ^ 2 - 2 * β * A' * B' := by
  have hA' : 0 < A' := hA.trans_le hAA
  have hd : 0 ≤ A' * B - A * B' := by linarith
  have h1 : A' ^ 2 * (A ^ 2 - B ^ 2 - 2 * β * A * B) ≤
      A ^ 2 * (A' ^ 2 - B' ^ 2 - 2 * β * A' * B') := by
    have e : A ^ 2 * (A' ^ 2 - B' ^ 2 - 2 * β * A' * B') -
        A' ^ 2 * (A ^ 2 - B ^ 2 - 2 * β * A * B) =
        (A' * B - A * B') * (A' * B + A * B') + 2 * β * (A * A') * (A' * B - A * B') := by ring
    have := mul_nonneg hd (add_nonneg (mul_nonneg hA'.le hB) (mul_nonneg hA.le hB'))
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hβ)
      (mul_nonneg hA.le hA'.le)) hd
    linarith
  have h2 : A ^ 2 * (A ^ 2 - B ^ 2 - 2 * β * A * B) ≤
      A' ^ 2 * (A ^ 2 - B ^ 2 - 2 * β * A * B) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA.le hAA 2) hφ
  exact le_of_mul_le_mul_left (h2.trans h1) (by positivity)

/-- Copy of the private `pole_algebra` of `KerrNewmanThresholdConverse.lean`. -/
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

/-- Under the pole conditions (`a ≥ 0`, `β ≥ 0`, not the excluded point) `A > 0`. -/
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

/-! ### Charge monotonicity of the pole values -/

/-- Core of the charge monotonicity, for `a ≥ 0` and `β ≥ 0`. -/
private theorem charge_core {β M a Q₀ Q₁ : ℝ} (hM : 0 < M) (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (hQ : Q₀ ^ 2 < Q₁ ^ 2) (h : a ^ 2 + Q₁ ^ 2 ≤ M ^ 2)
    (hp : 0 ≤ knHorizonPoleH β M a Q₁ (knOuterHorizon M a Q₁))
    (hm : 0 ≤ knHorizonPoleH (-β) M a Q₁ (knOuterHorizon M a Q₁)) :
    0 < knHorizonPoleH β M a Q₀ (knOuterHorizon M a Q₀) ∧
      0 < knHorizonPoleH (-β) M a Q₀ (knOuterHorizon M a Q₀) := by
  have hQ0 : 0 ≤ Q₀ ^ 2 := sq_nonneg Q₀
  have h0 : a ^ 2 + Q₀ ^ 2 ≤ M ^ 2 := by linarith
  have hΔ₁ := knOuterHorizon_sq_add_sq h
  have hΔ₀ := knOuterHorizon_sq_add_sq h0
  have hr₁M := le_knOuterHorizon M a Q₁
  have hr : knOuterHorizon M a Q₁ < knOuterHorizon M a Q₀ := by
    unfold knOuterHorizon
    have := Real.sqrt_lt_sqrt (show 0 ≤ M ^ 2 - a ^ 2 - Q₁ ^ 2 by linarith)
      (show M ^ 2 - a ^ 2 - Q₁ ^ 2 < M ^ 2 - a ^ 2 - Q₀ ^ 2 by linarith)
    linarith
  have haM : a ≤ M := by nlinarith [sq_nonneg Q₁]
  have hQ1 : Q₁ ≠ 0 := by
    rintro rfl
    norm_num at hQ
    nlinarith
  have hex : ¬(Q₁ = 0 ∧ a ^ 2 = M ^ 2 ∧ β = 0) := fun h' => hQ1 h'.1
  obtain ⟨hu, hA, -, hP⟩ := pole_algebra' hM ha haM hr₁M hΔ₁ hβ hex hp hm
  have hApos := pole_A_pos hM ha hr₁M hu hP hA
  set r₁ := knOuterHorizon M a Q₁ with hr₁
  set r₀ := knOuterHorizon M a Q₀ with hr₀
  have hA₁ : M * r₁ - Q₁ ^ 2 - 2 * a ^ 2 = r₁ ^ 2 - M * r₁ - a ^ 2 := by
    linear_combination (-1 : ℝ) * hΔ₁
  have hA₀ : M * r₀ - Q₀ ^ 2 - 2 * a ^ 2 = r₀ ^ 2 - M * r₀ - a ^ 2 := by
    linear_combination (-1 : ℝ) * hΔ₀
  have hAA : M * r₁ - Q₁ ^ 2 - 2 * a ^ 2 ≤ M * r₀ - Q₀ ^ 2 - 2 * a ^ 2 := by
    rw [hA₁, hA₀]
    nlinarith
  have hB₁ : 0 ≤ a * (2 * r₁ - M) := mul_nonneg ha (by linarith)
  have hB₀ : 0 ≤ a * (2 * r₀ - M) := mul_nonneg ha (by linarith)
  have hcross : (M * r₁ - Q₁ ^ 2 - 2 * a ^ 2) * (a * (2 * r₀ - M)) ≤
      (M * r₀ - Q₀ ^ 2 - 2 * a ^ 2) * (a * (2 * r₁ - M)) := by
    rw [hA₁, hA₀]
    have e : (r₀ ^ 2 - M * r₀ - a ^ 2) * (a * (2 * r₁ - M)) -
        (r₁ ^ 2 - M * r₁ - a ^ 2) * (a * (2 * r₀ - M)) =
        a * (r₀ - r₁) * ((2 * r₀ - M) * (2 * r₁ - M) + M ^ 2 + 4 * a ^ 2) / 2 := by ring
    have : 0 ≤ a * (r₀ - r₁) * ((2 * r₀ - M) * (2 * r₁ - M) + M ^ 2 + 4 * a ^ 2) / 2 := by
      apply div_nonneg _ (by norm_num)
      apply mul_nonneg (mul_nonneg ha (by linarith))
      nlinarith
    linarith
  have hφ := phi_mono hβ hApos hAA hB₁ hB₀ hcross hP
  have hQ4 : Q₀ ^ 4 < Q₁ ^ 4 := by
    rw [show Q₀ ^ 4 = (Q₀ ^ 2) ^ 2 by ring, show Q₁ ^ 4 = (Q₁ ^ 2) ^ 2 by ring]
    exact pow_lt_pow_left₀ hQ hQ0 two_ne_zero
  have ep : ∀ Q r, knHorizonPoleH β M a Q r =
      6 * ((M * r - Q ^ 2 - 2 * a ^ 2) ^ 2 - (a * (2 * r - M)) ^ 2 -
        2 * β * (M * r - Q ^ 2 - 2 * a ^ 2) * (a * (2 * r - M))) - Q ^ 4 := by
    intro Q r; unfold knHorizonPoleH; ring
  have em : ∀ Q r, knHorizonPoleH (-β) M a Q r = knHorizonPoleH β M a Q r +
      24 * β * (M * r - Q ^ 2 - 2 * a ^ 2) * (a * (2 * r - M)) := by
    intro Q r; unfold knHorizonPoleH; ring
  have hpos : 0 < knHorizonPoleH β M a Q₀ r₀ := by
    rw [ep] at hp ⊢
    linarith
  refine ⟨hpos, ?_⟩
  rw [em]
  have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 24) hβ)
    (hApos.le.trans hAA)) hB₀
  linarith

/-- Charge monotonicity for `a ≥ 0` and any `β`. -/
private theorem charge_core_spin {β M a Q₀ Q₁ : ℝ} (hM : 0 < M) (ha : 0 ≤ a)
    (hQ : Q₀ ^ 2 < Q₁ ^ 2) (h : a ^ 2 + Q₁ ^ 2 ≤ M ^ 2)
    (hp : 0 ≤ knHorizonPoleH β M a Q₁ (knOuterHorizon M a Q₁))
    (hm : 0 ≤ knHorizonPoleH (-β) M a Q₁ (knOuterHorizon M a Q₁)) :
    0 < knHorizonPoleH β M a Q₀ (knOuterHorizon M a Q₀) ∧
      0 < knHorizonPoleH (-β) M a Q₀ (knOuterHorizon M a Q₀) := by
  rcases le_total 0 β with hβ | hβ
  · exact charge_core hM ha hβ hQ h hp hm
  · have := charge_core (β := -β) hM ha (neg_nonneg.2 hβ) hQ h hm (by rwa [neg_neg])
    rw [neg_neg] at this
    exact ⟨this.2, this.1⟩

/-- **Charge monotonicity of the horizon-pole values (strict).** Let `0 < M`,
`Q₀² < Q₁²` and `a² + Q₁² ≤ M²`. If both pole values `h₊`, `h₋` are `≥ 0` at `(a, Q₁)`, then
both are `> 0` at `(a, Q₀)`. -/
theorem knHorizonPoleH_pos_of_charge_lt {β M a Q₀ Q₁ : ℝ} (hM : 0 < M)
    (hQ : Q₀ ^ 2 < Q₁ ^ 2) (h : a ^ 2 + Q₁ ^ 2 ≤ M ^ 2)
    (hp : 0 ≤ knHorizonPoleH β M a Q₁ (knOuterHorizon M a Q₁))
    (hm : 0 ≤ knHorizonPoleH (-β) M a Q₁ (knOuterHorizon M a Q₁)) :
    0 < knHorizonPoleH β M a Q₀ (knOuterHorizon M a Q₀) ∧
      0 < knHorizonPoleH (-β) M a Q₀ (knOuterHorizon M a Q₀) := by
  rcases le_total 0 a with ha | ha
  · exact charge_core_spin hM ha hQ h hp hm
  · have hrp : ∀ Q, knOuterHorizon M (-a) Q = knOuterHorizon M a Q := by
      intro Q; unfold knOuterHorizon; rw [neg_sq]
    have := charge_core_spin (β := β) (a := -a) hM (neg_nonneg.2 ha) hQ (by rwa [neg_sq])
      (by rw [hrp, knHorizonPoleH_neg_spin]; exact hm)
      (by rw [hrp, knHorizonPoleH_neg_spin, neg_neg]; exact hp)
    simp only [hrp, knHorizonPoleH_neg_spin, neg_neg] at this
    exact ⟨this.2, this.1⟩

/-- Not exterior-negative implies both pole values are `≥ 0` (no exclusion needed). -/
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

/-- Both pole values `≥ 0` (away from the excluded point) imply no exterior negativity. -/
private theorem not_neg_of_poles {β M a Q : ℝ} (hM : 0 < M) (h : a ^ 2 + Q ^ 2 ≤ M ^ 2)
    (hex : ¬(Q = 0 ∧ a ^ 2 = M ^ 2 ∧ β = 0))
    (hp : 0 ≤ knHorizonPoleH β M a Q (knOuterHorizon M a Q))
    (hm : 0 ≤ knHorizonPoleH (-β) M a Q (knOuterHorizon M a Q)) :
    ¬ ∃ x ∈ knDomain M a Q, knOuterHorizon M a Q < x 1 ∧ knMixedInvariant β M a Q x < 0 := by
  rintro ⟨x, hx, hr, hneg⟩
  have := knMixedInvariant_nonneg_of_horizon_poles hM h hex hp hm hx hr.le
  linarith

/-- **Charge monotonicity of exterior negativity.** For `0 < M`, `Q₀² < Q₁²` and
`a² + Q₁² ≤ M²`: if `G + β P < 0` somewhere outside the horizon at `(a, Q₀)`, then also at
`(a, Q₁)`. -/
theorem kn_exterior_neg_mono_charge {β M a Q₀ Q₁ : ℝ} (hM : 0 < M) (hQ : Q₀ ^ 2 < Q₁ ^ 2)
    (h : a ^ 2 + Q₁ ^ 2 ≤ M ^ 2)
    (hneg : ∃ x ∈ knDomain M a Q₀, knOuterHorizon M a Q₀ < x 1 ∧
      knMixedInvariant β M a Q₀ x < 0) :
    ∃ x ∈ knDomain M a Q₁, knOuterHorizon M a Q₁ < x 1 ∧ knMixedInvariant β M a Q₁ x < 0 := by
  by_contra hno
  obtain ⟨hp, hm⟩ := poles_of_not_neg hM h hno
  obtain ⟨hp0, hm0⟩ := knHorizonPoleH_pos_of_charge_lt hM hQ h hp hm
  have hQ0 := sq_nonneg Q₀
  have h0 : a ^ 2 + Q₀ ^ 2 ≤ M ^ 2 := by linarith
  have hex : ¬(Q₀ = 0 ∧ a ^ 2 = M ^ 2 ∧ β = 0) := by
    rintro ⟨-, ha, -⟩
    linarith
  exact not_neg_of_poles hM h0 hex hp0.le hm0.le hneg

/-- `kn_exterior_neg_mono_charge` written with `G + β P`. -/
theorem kn_gaussBonnet_add_pontryagin_exterior_neg_mono_charge {β M a Q₀ Q₁ : ℝ} (hM : 0 < M)
    (hQ : Q₀ ^ 2 < Q₁ ^ 2) (h : a ^ 2 + Q₁ ^ 2 ≤ M ^ 2)
    (hneg : ∃ x ∈ knDomain M a Q₀, knOuterHorizon M a Q₀ < x 1 ∧
      (knMetric M a Q₀).gaussBonnetDensity x + β * knPontryagin M a Q₀ x < 0) :
    ∃ x ∈ knDomain M a Q₁, knOuterHorizon M a Q₁ < x 1 ∧
      (knMetric M a Q₁).gaussBonnetDensity x + β * knPontryagin M a Q₁ x < 0 := by
  simp_rw [← knMixedInvariant_def] at hneg ⊢
  exact kn_exterior_neg_mono_charge hM hQ h hneg

/-! ### Spin monotonicity at fixed charge -/

/-- Core of the spin monotonicity (`β ≥ 0`, `0 ≤ a' ≤ a`, `Q ≠ 0`). -/
private theorem spin_core {β M a a' Q : ℝ} (hM : 0 < M) (hβ : 0 ≤ β) (ha' : 0 ≤ a')
    (haa : a' ≤ a) (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (hQ : Q ≠ 0)
    (hp : 0 ≤ knHorizonPoleH β M a Q (knOuterHorizon M a Q))
    (hm : 0 ≤ knHorizonPoleH (-β) M a Q (knOuterHorizon M a Q)) :
    0 ≤ knHorizonPoleH β M a' Q (knOuterHorizon M a' Q) ∧
      0 ≤ knHorizonPoleH (-β) M a' Q (knOuterHorizon M a' Q) := by
  have ha : 0 ≤ a := ha'.trans haa
  have haa2 : a' ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ ha' haa 2
  have h' : a' ^ 2 + Q ^ 2 ≤ M ^ 2 := by linarith
  have hΔ := knOuterHorizon_sq_add_sq h
  have hΔ' := knOuterHorizon_sq_add_sq h'
  have hrM := le_knOuterHorizon M a Q
  have hr : knOuterHorizon M a Q ≤ knOuterHorizon M a' Q := by
    unfold knOuterHorizon
    have := Real.sqrt_le_sqrt (show M ^ 2 - a ^ 2 - Q ^ 2 ≤ M ^ 2 - a' ^ 2 - Q ^ 2 by linarith)
    linarith
  have haM : a ≤ M := by nlinarith [sq_nonneg Q]
  have hex : ¬(Q = 0 ∧ a ^ 2 = M ^ 2 ∧ β = 0) := fun h' => hQ h'.1
  obtain ⟨hu, hA, -, hP⟩ := pole_algebra' hM ha haM hrM hΔ hβ hex hp hm
  have hApos := pole_A_pos hM ha hrM hu hP hA
  set r := knOuterHorizon M a Q with hr_def
  set r' := knOuterHorizon M a' Q with hr'_def
  have hAA : M * r - Q ^ 2 - 2 * a ^ 2 ≤ M * r' - Q ^ 2 - 2 * a' ^ 2 := by
    have := mul_le_mul_of_nonneg_left hr hM.le
    linarith
  have hB : 0 ≤ a * (2 * r - M) := mul_nonneg ha (by linarith)
  have hB' : 0 ≤ a' * (2 * r' - M) := mul_nonneg ha' (by linarith)
  have hcross : (M * r - Q ^ 2 - 2 * a ^ 2) * (a' * (2 * r' - M)) ≤
      (M * r' - Q ^ 2 - 2 * a' ^ 2) * (a * (2 * r - M)) := by
    have hA1 : M * r - Q ^ 2 - 2 * a ^ 2 = r * (r - M) - a ^ 2 := by
      linear_combination (-1 : ℝ) * hΔ
    have hA2 : M * r' - Q ^ 2 - 2 * a' ^ 2 = r' * (r' - M) - a' ^ 2 := by
      linear_combination (-1 : ℝ) * hΔ'
    rw [hA1, hA2]
    have e : (r' * (r' - M) - a' ^ 2) * (a * (2 * r - M)) -
        (r * (r - M) - a ^ 2) * (a' * (2 * r' - M)) =
        (a * r' - a' * r) * ((r - M) * (r' - M)) + (a * (r' - M) - a' * (r - M)) * (r * r') +
        a * a' * (a * (r' - M) - a' * (r - M)) + a * a' * (a * r' - a' * r) := by ring
    have t1 : 0 ≤ a * r' - a' * r := by
      nlinarith [mul_nonneg ha (sub_nonneg.2 hr),
        mul_nonneg (sub_nonneg.2 haa) (by linarith : (0:ℝ) ≤ r)]
    have t2 : 0 ≤ a * (r' - M) - a' * (r - M) := by
      nlinarith [mul_nonneg ha (sub_nonneg.2 hr),
        mul_nonneg (sub_nonneg.2 haa) (by linarith : (0:ℝ) ≤ r - M)]
    have := mul_nonneg t1 (mul_nonneg (by linarith : (0:ℝ) ≤ r - M) (by linarith : (0:ℝ) ≤ r' - M))
    have := mul_nonneg t2 (mul_nonneg (by linarith : (0:ℝ) ≤ r) (by linarith : (0:ℝ) ≤ r'))
    have := mul_nonneg (mul_nonneg ha ha') t2
    have := mul_nonneg (mul_nonneg ha ha') t1
    linarith
  have hφ := phi_mono hβ hApos hAA hB hB' hcross hP
  have ep : ∀ b r, knHorizonPoleH β M b Q r =
      6 * ((M * r - Q ^ 2 - 2 * b ^ 2) ^ 2 - (b * (2 * r - M)) ^ 2 -
        2 * β * (M * r - Q ^ 2 - 2 * b ^ 2) * (b * (2 * r - M))) - Q ^ 4 := by
    intro b r; unfold knHorizonPoleH; ring
  have em : ∀ b r, knHorizonPoleH (-β) M b Q r = knHorizonPoleH β M b Q r +
      24 * β * (M * r - Q ^ 2 - 2 * b ^ 2) * (b * (2 * r - M)) := by
    intro b r; unfold knHorizonPoleH; ring
  have hpos : 0 ≤ knHorizonPoleH β M a' Q r' := by
    rw [ep] at hp ⊢
    linarith
  refine ⟨hpos, ?_⟩
  rw [em]
  have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 24) hβ)
    (hApos.le.trans hAA)) hB'
  linarith

/-- **Spin monotonicity of the pole values at fixed charge** (`Q ≠ 0`, `0 ≤ a' ≤ a`,
`a² + Q² ≤ M²`): if both pole values are `≥ 0` at `(a, Q)`, they are `≥ 0` at `(a', Q)`.
The hypothesis `Q ≠ 0` cannot be dropped: at `Q = 0`, `β = 0`, `a = M` both pole values are `0`,
and they are negative for `a' ∈ (M/2, M)`. -/
theorem knHorizonPoleH_nonneg_of_spin_le {β M a a' Q : ℝ} (hM : 0 < M) (ha' : 0 ≤ a')
    (haa : a' ≤ a) (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (hQ : Q ≠ 0)
    (hp : 0 ≤ knHorizonPoleH β M a Q (knOuterHorizon M a Q))
    (hm : 0 ≤ knHorizonPoleH (-β) M a Q (knOuterHorizon M a Q)) :
    0 ≤ knHorizonPoleH β M a' Q (knOuterHorizon M a' Q) ∧
      0 ≤ knHorizonPoleH (-β) M a' Q (knOuterHorizon M a' Q) := by
  rcases le_total 0 β with hβ | hβ
  · exact spin_core hM hβ ha' haa h hQ hp hm
  · have := spin_core (β := -β) hM (neg_nonneg.2 hβ) ha' haa h hQ hm (by rwa [neg_neg])
    rw [neg_neg] at this
    exact ⟨this.2, this.1⟩

/-- `pole_algebra'` for any sign of `β` (the `β`-free conclusions only). -/
private theorem pole_algebra_any {β M a Q rp : ℝ} (hM : 0 < M) (ha : 0 ≤ a) (haM : a ≤ M)
    (hrp : M ≤ rp) (hΔ : rp ^ 2 + a ^ 2 = 2 * M * rp - Q ^ 2)
    (hex : ¬(Q = 0 ∧ a ^ 2 = M ^ 2 ∧ β = 0))
    (hp : 0 ≤ knHorizonPoleH β M a Q rp) (hm : 0 ≤ knHorizonPoleH (-β) M a Q rp) :
    0 < M * rp - Q ^ 2 ∧ 0 ≤ M * rp - Q ^ 2 - 2 * a ^ 2 ∧
      0 ≤ (M * rp - Q ^ 2 - 2 * a ^ 2) ^ 2 - (a * (2 * rp - M)) ^ 2 := by
  rcases le_total 0 β with hβ | hβ
  · obtain ⟨h1, h2, h3, -⟩ := pole_algebra' hM ha haM hrp hΔ hβ hex hp hm
    exact ⟨h1, h2, h3⟩
  · have hex' : ¬(Q = 0 ∧ a ^ 2 = M ^ 2 ∧ -β = 0) := fun h' =>
      hex ⟨h'.1, h'.2.1, neg_eq_zero.1 h'.2.2⟩
    obtain ⟨h1, h2, h3, -⟩ :=
      pole_algebra' hM ha haM hrp hΔ (neg_nonneg.2 hβ) hex' hm (by rwa [neg_neg])
    exact ⟨h1, h2, h3⟩

/-! ### The critical spin -/

/-- The spins `χ ≥ 0` with `χ² + Q² ≤ M²` for which `G + β P` is nowhere negative on the
exterior chart (`r > r₊`). -/
def knNonnegSpinSet (β M Q : ℝ) : Set ℝ :=
  {χ | 0 ≤ χ ∧ χ ^ 2 + Q ^ 2 ≤ M ^ 2 ∧
    ¬ ∃ x ∈ knDomain M χ Q, knOuterHorizon M χ Q < x 1 ∧ knMixedInvariant β M χ Q x < 0}

/-- The critical spin `χ_c(β, M, Q) = sup knNonnegSpinSet β M Q`. For `0 < M` and
`25 Q² < (18 + 2√6) M²` the set contains `0` and is bounded above by `M`, so this is a genuine
supremum. Nothing is stated for `25 Q² ≥ (18 + 2√6) M²`; where the set is empty the value is
the default `sSup ∅ = 0`. -/
noncomputable def knCriticalSpin (β M Q : ℝ) : ℝ :=
  sSup (knNonnegSpinSet β M Q)

/-- The set is bounded above by `M` (for `0 ≤ M`). -/
theorem knNonnegSpinSet_bddAbove (β : ℝ) {M : ℝ} (hM : 0 ≤ M) (Q : ℝ) :
    BddAbove (knNonnegSpinSet β M Q) := by
  refine ⟨M, fun χ hχ => ?_⟩
  obtain ⟨h0, h1, -⟩ := hχ
  nlinarith [sq_nonneg Q]

private theorem rn_bound {M Q : ℝ} (hM : 0 < M) (hQ : 25 * Q ^ 2 < (18 + 2 * √6) * M ^ 2) :
    Q ^ 2 < M ^ 2 := by
  have h6 : √6 < 7 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have : (18 + 2 * √6) * M ^ 2 < 25 * M ^ 2 :=
    mul_lt_mul_of_pos_right (by linarith) (by positivity)
  linarith

/-- Below the Reissner–Nordström threshold, `χ = 0` is in the set. -/
theorem zero_mem_knNonnegSpinSet (β : ℝ) {M Q : ℝ} (hM : 0 < M)
    (hQ : 25 * Q ^ 2 < (18 + 2 * √6) * M ^ 2) : (0 : ℝ) ∈ knNonnegSpinSet β M Q := by
  have hQM := rn_bound hM hQ
  refine ⟨le_rfl, by rw [zero_pow two_ne_zero, zero_add]; exact hQM.le, ?_⟩
  rw [knMixedInvariant_spin_zero_exterior_neg_iff' hM hQM.le]
  linarith

/-- `χ_c ≥ 0` below the Reissner–Nordström threshold. -/
theorem knCriticalSpin_nonneg (β : ℝ) {M Q : ℝ} (hM : 0 < M)
    (hQ : 25 * Q ^ 2 < (18 + 2 * √6) * M ^ 2) : 0 ≤ knCriticalSpin β M Q :=
  le_csSup (knNonnegSpinSet_bddAbove β hM.le Q) (zero_mem_knNonnegSpinSet β hM hQ)

/-- For `Q ≠ 0` the set is the pole-form set. -/
private theorem knNonnegSpinSet_eq {β M Q : ℝ} (hM : 0 < M) (hQ : Q ≠ 0) :
    knNonnegSpinSet β M Q = {χ | 0 ≤ χ ∧ χ ^ 2 + Q ^ 2 ≤ M ^ 2 ∧
      0 ≤ knHorizonPoleH β M χ Q (knOuterHorizon M χ Q) ∧
      0 ≤ knHorizonPoleH (-β) M χ Q (knOuterHorizon M χ Q)} := by
  ext χ
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, h1, poles_of_not_neg hM h1 h2⟩
  · rintro ⟨h0, h1, hp, hm⟩
    exact ⟨h0, h1, not_neg_of_poles hM h1 (fun h' => hQ h'.1) hp hm⟩

private theorem continuous_pole (β M Q : ℝ) :
    Continuous fun χ => knHorizonPoleH β M χ Q (knOuterHorizon M χ Q) := by
  unfold knHorizonPoleH knOuterHorizon
  fun_prop

private theorem isCompact_knNonnegSpinSet {β M Q : ℝ} (hM : 0 < M) (hQ : Q ≠ 0) :
    IsCompact (knNonnegSpinSet β M Q) := by
  rw [knNonnegSpinSet_eq hM hQ]
  apply Metric.isCompact_of_isClosed_isBounded
  · exact (isClosed_le continuous_const continuous_id).inter
      ((isClosed_le (f := fun χ : ℝ => χ ^ 2 + Q ^ 2) (by fun_prop) continuous_const).inter
        ((isClosed_le continuous_const (continuous_pole _ _ _)).inter
          (isClosed_le continuous_const (continuous_pole _ _ _))))
  · refine (Metric.isBounded_Icc 0 M).subset ?_
    rintro χ ⟨h0, h1, -⟩
    exact ⟨h0, by nlinarith [sq_nonneg Q]⟩

/-- **Attainment.** For `Q ≠ 0` below the Reissner–Nordström threshold the supremum is a
maximum. -/
theorem knCriticalSpin_mem {β M Q : ℝ} (hM : 0 < M) (hQ0 : Q ≠ 0)
    (hQ : 25 * Q ^ 2 < (18 + 2 * √6) * M ^ 2) :
    knCriticalSpin β M Q ∈ knNonnegSpinSet β M Q :=
  (isCompact_knNonnegSpinSet hM hQ0).sSup_mem ⟨0, zero_mem_knNonnegSpinSet β hM hQ⟩

private theorem sq_lt_of_mem_Ico {M q : ℝ}
    (hq : q ∈ Set.Ico 0 (√((18 + 2 * √6) / 25) * M)) :
    25 * q ^ 2 < (18 + 2 * √6) * M ^ 2 := by
  obtain ⟨h0, h1⟩ := hq
  have hc : 0 ≤ (18 + 2 * √6) / 25 := by positivity
  have := pow_lt_pow_left₀ h1 h0 two_ne_zero
  rw [mul_pow, Real.sq_sqrt hc] at this
  have e : 25 * ((18 + 2 * √6) / 25 * M ^ 2) = (18 + 2 * √6) * M ^ 2 := by ring
  linarith

/-- **The critical spin is strictly decreasing in the charge** on `0 ≤ Q < q_RN M`, with
`q_RN = √((18 + 2√6)/25)` the Reissner–Nordström threshold. -/
theorem knCriticalSpin_strictAntiOn (β : ℝ) {M : ℝ} (hM : 0 < M) :
    StrictAntiOn (knCriticalSpin β M) (Set.Ico 0 (√((18 + 2 * √6) / 25) * M)) := by
  intro Q₀ hQ₀ Q₁ hQ₁ hlt
  have hQ₁' := sq_lt_of_mem_Ico hQ₁
  have hQ₁0 : Q₁ ≠ 0 := (hQ₀.1.trans_lt hlt).ne'
  have hQQ : Q₀ ^ 2 < Q₁ ^ 2 := pow_lt_pow_left₀ hlt hQ₀.1 two_ne_zero
  obtain ⟨hχ0, hχM, hno⟩ := knCriticalSpin_mem (β := β) hM hQ₁0 hQ₁'
  obtain ⟨hp, hm⟩ := poles_of_not_neg hM hχM hno
  obtain ⟨hp0, hm0⟩ := knHorizonPoleH_pos_of_charge_lt hM hQQ hχM hp hm
  set χ₁ := knCriticalSpin β M Q₁
  have hroom : χ₁ ^ 2 + Q₀ ^ 2 < M ^ 2 := by linarith
  have hc1 := continuous_pole β M Q₀
  have hc2 := continuous_pole (-β) M Q₀
  have hc3 : Continuous fun χ : ℝ => χ ^ 2 + Q₀ ^ 2 := by fun_prop
  have hev : ∀ᶠ χ in 𝓝[>] χ₁,
      ((0 < knHorizonPoleH β M χ Q₀ (knOuterHorizon M χ Q₀) ∧
        0 < knHorizonPoleH (-β) M χ Q₀ (knOuterHorizon M χ Q₀)) ∧
        χ ^ 2 + Q₀ ^ 2 < M ^ 2) ∧ χ ∈ Set.Ioi χ₁ :=
    (((((hc1.tendsto χ₁).eventually (lt_mem_nhds hp0)).and
      ((hc2.tendsto χ₁).eventually (lt_mem_nhds hm0))).and
      ((hc3.tendsto χ₁).eventually (gt_mem_nhds hroom))).filter_mono nhdsWithin_le_nhds).and
      eventually_mem_nhdsWithin
  obtain ⟨χ, ⟨⟨hpχ, hmχ⟩, hχroom⟩, hχgt⟩ := hev.exists
  have hχgt' : χ₁ < χ := hχgt
  have hmem : χ ∈ knNonnegSpinSet β M Q₀ := by
    refine ⟨hχ0.trans hχgt'.le, hχroom.le, not_neg_of_poles hM hχroom.le ?_ hpχ.le hmχ.le⟩
    rintro ⟨-, h2, -⟩
    nlinarith [sq_nonneg Q₀]
  exact lt_of_lt_of_le hχgt' (le_csSup (knNonnegSpinSet_bddAbove β hM.le Q₀) hmem)

/-! ### `Q = 0`: the Kerr value -/

private theorem kn_neg_charge_zero_iff {β M a : ℝ} :
    (∃ x ∈ knDomain M a 0, knOuterHorizon M a 0 < x 1 ∧ knMixedInvariant β M a 0 x < 0) ↔
      (∃ x ∈ kerrDomain M a, kerrOuterHorizon M a < x 1 ∧ kerrMixedInvariant β M a x < 0) := by
  rw [knDomain_charge_zero, knOuterHorizon_charge_zero]
  have e : ∀ x ∈ kerrDomain M a, knMixedInvariant β M a 0 x = kerrMixedInvariant β M a x := by
    intro x hx
    have hx' : x ∈ knDomain M a 0 := by rwa [knDomain_charge_zero]
    rw [knMixedInvariant_eq_poly β M a 0 hx', kerrMixedInvariant_eq β M a hx,
      knMixedPoly_charge_zero]
  constructor
  · rintro ⟨x, hx, hr, hneg⟩
    exact ⟨x, hx, hr, by rw [← e x hx]; exact hneg⟩
  · rintro ⟨x, hx, hr, hneg⟩
    exact ⟨x, hx, hr, by rw [e x hx]; exact hneg⟩

/-- **At zero charge the critical spin is the Kerr value**
`χ_c(β, M, 0) = M sin (π/6 - arctan |β| / 3)`. -/
theorem knCriticalSpin_charge_zero (β : ℝ) {M : ℝ} (hM : 0 < M) :
    knCriticalSpin β M 0 = M * kerrMixedThreshold β := by
  have hthr0 := kerrMixedThreshold_pos β
  have hthr1 := kerrMixedThreshold_le_half β
  have hMt : M * kerrMixedThreshold β ≤ M / 2 := by nlinarith
  have hset : knNonnegSpinSet β M 0 = Set.Icc 0 (M * kerrMixedThreshold β) := by
    ext χ
    simp only [knNonnegSpinSet, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨h0, h1, hno⟩
      refine ⟨h0, ?_⟩
      have hχM : |χ| ≤ M := by rw [abs_of_nonneg h0]; nlinarith
      rw [kn_neg_charge_zero_iff, kerr_mixedInvariant_exterior_neg_iff_threshold hM hχM,
        not_lt, abs_of_nonneg h0, div_le_iff₀ hM] at hno
      linarith
    · rintro ⟨h0, h1⟩
      have hχM : χ ≤ M := by linarith
      refine ⟨h0, by nlinarith, ?_⟩
      rw [kn_neg_charge_zero_iff,
        kerr_mixedInvariant_exterior_neg_iff_threshold hM (by rwa [abs_of_nonneg h0]),
        not_lt, abs_of_nonneg h0, div_le_iff₀ hM]
      linarith
  rw [knCriticalSpin, hset, csSup_Icc (by positivity)]

/-! ### Negativity exactly above the critical spin -/

/-- **Exterior negativity iff `χ > χ_c`.** For `0 < M`, `Q` below the Reissner–Nordström
threshold (`25 Q² < (18 + 2√6) M²`), `0 ≤ χ` and `χ² + Q² ≤ M²`:
`G + β P < 0` somewhere outside the horizon iff `knCriticalSpin β M Q < χ`. -/
theorem kn_exterior_neg_iff_criticalSpin_lt {β M Q χ : ℝ} (hM : 0 < M)
    (hQ : 25 * Q ^ 2 < (18 + 2 * √6) * M ^ 2) (hχ : 0 ≤ χ) (h : χ ^ 2 + Q ^ 2 ≤ M ^ 2) :
    (∃ x ∈ knDomain M χ Q, knOuterHorizon M χ Q < x 1 ∧ knMixedInvariant β M χ Q x < 0) ↔
      knCriticalSpin β M Q < χ := by
  rcases eq_or_ne Q 0 with rfl | hQ0
  · have hχM : |χ| ≤ M := by rw [abs_of_nonneg hχ]; nlinarith
    rw [knCriticalSpin_charge_zero β hM, kn_neg_charge_zero_iff,
      kerr_mixedInvariant_exterior_neg_iff_threshold hM hχM, abs_of_nonneg hχ, lt_div_iff₀ hM]
    constructor <;> intro h' <;> linarith
  constructor
  · intro hneg
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨-, hcM, hno⟩ := knCriticalSpin_mem (β := β) hM hQ0 hQ
    obtain ⟨hp, hm⟩ := poles_of_not_neg hM hcM hno
    obtain ⟨hp', hm'⟩ := knHorizonPoleH_nonneg_of_spin_le hM hχ hle hcM hQ0 hp hm
    exact not_neg_of_poles hM h (fun h' => hQ0 h'.1) hp' hm' hneg
  · intro hlt
    by_contra hno
    exact absurd (le_csSup (knNonnegSpinSet_bddAbove β hM.le Q) ⟨hχ, h, hno⟩) (not_le.2 hlt)

/-- `kn_exterior_neg_iff_criticalSpin_lt` written with `G + β P`. -/
theorem kn_gaussBonnet_add_pontryagin_exterior_neg_iff_criticalSpin_lt {β M Q χ : ℝ}
    (hM : 0 < M) (hQ : 25 * Q ^ 2 < (18 + 2 * √6) * M ^ 2) (hχ : 0 ≤ χ)
    (h : χ ^ 2 + Q ^ 2 ≤ M ^ 2) :
    (∃ x ∈ knDomain M χ Q, knOuterHorizon M χ Q < x 1 ∧
        (knMetric M χ Q).gaussBonnetDensity x + β * knPontryagin M χ Q x < 0) ↔
      knCriticalSpin β M Q < χ := by
  simp_rw [← knMixedInvariant_def]
  exact kn_exterior_neg_iff_criticalSpin_lt hM hQ hχ h

/-- **`χ_c² < (M² - Q²)/2`** below the Reissner–Nordström threshold. -/
theorem knCriticalSpin_sq_lt {β M Q : ℝ} (hM : 0 < M)
    (hQ : 25 * Q ^ 2 < (18 + 2 * √6) * M ^ 2) :
    2 * knCriticalSpin β M Q ^ 2 < M ^ 2 - Q ^ 2 := by
  have hQM := rn_bound hM hQ
  rcases eq_or_ne Q 0 with rfl | hQ0
  · rw [knCriticalSpin_charge_zero β hM]
    have := kerrMixedThreshold_le_half β
    have := kerrMixedThreshold_pos β
    have h1 : M * kerrMixedThreshold β ≤ M / 2 := by nlinarith
    have h2 : 0 ≤ M * kerrMixedThreshold β := by positivity
    nlinarith [pow_pos hM 2]
  obtain ⟨hc0, hcM, hno⟩ := knCriticalSpin_mem (β := β) hM hQ0 hQ
  set χ := knCriticalSpin β M Q
  rcases hc0.lt_or_eq with hpos | hzero
  · obtain ⟨hp, hm⟩ := poles_of_not_neg hM hcM hno
    have hΔ := knOuterHorizon_sq_add_sq hcM
    have hrM := le_knOuterHorizon M χ Q
    have haM : χ ≤ M := by nlinarith [sq_nonneg Q]
    obtain ⟨-, hA, hAB⟩ :=
      pole_algebra_any hM hc0 haM hrM hΔ (fun h' => hQ0 h'.1) hp hm
    set r := knOuterHorizon M χ Q with hr_def
    have hB : 0 ≤ χ * (2 * r - M) := mul_nonneg hc0 (by linarith)
    have hAgeB : χ * (2 * r - M) ≤ M * r - Q ^ 2 - 2 * χ ^ 2 := by nlinarith
    have hA1 : M * r - Q ^ 2 - 2 * χ ^ 2 = r * (r - M) - χ ^ 2 := by
      linear_combination (-1 : ℝ) * hΔ
    rw [hA1] at hAgeB
    have hlt : χ < r - M := by
      by_contra hge
      rw [not_lt] at hge
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ r) (sub_nonneg.2 hge)]
    have hsq : (r - M) ^ 2 = M ^ 2 - χ ^ 2 - Q ^ 2 := by
      rw [hr_def]
      unfold knOuterHorizon
      rw [add_sub_cancel_left, Real.sq_sqrt (by linarith)]
    nlinarith
  · rw [← hzero]
    linarith

/-! ### Evenness in the charge -/

/-- The set depends on the charge only through `Q²`. -/
theorem knNonnegSpinSet_neg_charge (β M Q : ℝ) :
    knNonnegSpinSet β M (-Q) = knNonnegSpinSet β M Q := by
  have hD : ∀ χ, knDomain M χ (-Q) = knDomain M χ Q := by
    intro χ; unfold knDomain knDelta; rw [neg_sq]
  have hR : ∀ χ, knOuterHorizon M χ (-Q) = knOuterHorizon M χ Q := by
    intro χ; unfold knOuterHorizon; rw [neg_sq]
  have hI : ∀ χ x, x ∈ knDomain M χ Q →
      knMixedInvariant β M χ (-Q) x = knMixedInvariant β M χ Q x := by
    intro χ x hx
    rw [knMixedInvariant_eq_poly β M χ (-Q) (by rwa [hD]), knMixedInvariant_eq_poly β M χ Q hx,
      knMixedPoly_eq, knMixedPoly_eq]
    ring
  ext χ
  simp only [knNonnegSpinSet, Set.mem_ofPred_eq, neg_sq, hD, hR]
  constructor
  · rintro ⟨h0, h1, hno⟩
    exact ⟨h0, h1, fun ⟨x, hx, hr, hneg⟩ => hno ⟨x, hx, hr, by rw [hI χ x hx]; exact hneg⟩⟩
  · rintro ⟨h0, h1, hno⟩
    exact ⟨h0, h1, fun ⟨x, hx, hr, hneg⟩ => hno ⟨x, hx, hr, by rw [← hI χ x hx]; exact hneg⟩⟩

/-- `χ_c` depends on the charge only through `|Q|`. -/
theorem knCriticalSpin_neg_charge (β M Q : ℝ) :
    knCriticalSpin β M (-Q) = knCriticalSpin β M Q := by
  unfold knCriticalSpin
  rw [knNonnegSpinSet_neg_charge]

/-- `χ_c(|Q|) = χ_c(Q)`. -/
theorem knCriticalSpin_abs_charge (β M Q : ℝ) :
    knCriticalSpin β M |Q| = knCriticalSpin β M Q := by
  rcases abs_choice Q with h | h <;> rw [h]
  exact knCriticalSpin_neg_charge β M Q

/-- **Strict decrease in `|Q|`**: for `|Q₀| < |Q₁| < q_RN M`, `χ_c(Q₁) < χ_c(Q₀)`. -/
theorem knCriticalSpin_lt_of_abs_lt (β : ℝ) {M Q₀ Q₁ : ℝ} (hM : 0 < M) (hlt : |Q₀| < |Q₁|)
    (h1 : |Q₁| < √((18 + 2 * √6) / 25) * M) :
    knCriticalSpin β M Q₁ < knCriticalSpin β M Q₀ := by
  rw [← knCriticalSpin_abs_charge β M Q₀, ← knCriticalSpin_abs_charge β M Q₁]
  exact knCriticalSpin_strictAntiOn β hM ⟨abs_nonneg _, hlt.trans h1⟩ ⟨abs_nonneg _, h1⟩ hlt

/-! ### `χ_c → 0` at the Reissner–Nordström threshold -/

/-- `M (M + √(M² - Q²)) - Q² - Q²/√6`, which vanishes at the RN threshold. -/
private noncomputable def knRNGap (M Q : ℝ) : ℝ :=
  M * (M + √(M ^ 2 - Q ^ 2)) - Q ^ 2 - Q ^ 2 / √6

private theorem continuous_knRNGap (M : ℝ) : Continuous (knRNGap M) := by
  unfold knRNGap
  fun_prop

private theorem knRNGap_threshold {M : ℝ} (hM : 0 < M) :
    knRNGap M (√((18 + 2 * √6) / 25) * M) = 0 := by
  have hk2 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hk0 : 0 < √6 := Real.sqrt_pos.2 (by norm_num)
  have hk1 : 1 < √6 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hc : 0 ≤ (18 + 2 * √6) / 25 := by positivity
  have hq2 : (√((18 + 2 * √6) / 25) * M) ^ 2 = (18 + 2 * √6) / 25 * M ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc]
  have hs : √(M ^ 2 - (√((18 + 2 * √6) / 25) * M) ^ 2) = M * (√6 - 1) / 5 := by
    rw [hq2, show M ^ 2 - (18 + 2 * √6) / 25 * M ^ 2 = (M * (√6 - 1) / 5) ^ 2 by
      linear_combination (-(M ^ 2) / 25) * hk2]
    exact Real.sqrt_sq (div_nonneg (mul_nonneg hM.le (by linarith)) (by norm_num))
  have e : √6 * knRNGap M (√((18 + 2 * √6) / 25) * M) = M ^ 2 * (3 * √6 ^ 2 - 18) / 25 := by
    unfold knRNGap
    rw [hs, hq2]
    field_simp
    ring
  rw [hk2] at e
  have e' : √6 * knRNGap M (√((18 + 2 * √6) / 25) * M) = 0 := by rw [e]; ring
  rcases mul_eq_zero.1 e' with h | h
  · exact absurd h hk0.ne'
  · exact h

/-- Upper bound `2 χ_c² ≤ knRNGap M Q` for `Q ≠ 0` below the threshold. -/
private theorem two_mul_criticalSpin_sq_le {β M Q : ℝ} (hM : 0 < M) (hQ0 : Q ≠ 0)
    (hQ : 25 * Q ^ 2 < (18 + 2 * √6) * M ^ 2) :
    2 * knCriticalSpin β M Q ^ 2 ≤ knRNGap M Q := by
  obtain ⟨hc0, hcM, hno⟩ := knCriticalSpin_mem (β := β) hM hQ0 hQ
  set χ := knCriticalSpin β M Q
  obtain ⟨hp, hm⟩ := poles_of_not_neg hM hcM hno
  have hΔ := knOuterHorizon_sq_add_sq hcM
  have hrM := le_knOuterHorizon M χ Q
  have haM : χ ≤ M := by nlinarith [sq_nonneg Q]
  obtain ⟨-, hA, -⟩ := pole_algebra_any hM hc0 haM hrM hΔ (fun h' => hQ0 h'.1) hp hm
  set r := knOuterHorizon M χ Q with hr_def
  have hsum : 12 * ((M * r - Q ^ 2 - 2 * χ ^ 2) ^ 2 - (χ * (2 * r - M)) ^ 2) - 2 * Q ^ 4 =
      knHorizonPoleH β M χ Q r + knHorizonPoleH (-β) M χ Q r := by
    unfold knHorizonPoleH; ring
  have hk0 : 0 < √6 := Real.sqrt_pos.2 (by norm_num)
  have h6A : (Q ^ 2) ^ 2 ≤ (√6 * (M * r - Q ^ 2 - 2 * χ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg (χ * (2 * r - M))]
  have hkA : Q ^ 2 ≤ √6 * (M * r - Q ^ 2 - 2 * χ ^ 2) :=
    (pow_le_pow_iff_left₀ (sq_nonneg Q) (by positivity) two_ne_zero).1 h6A
  have hr : r ≤ M + √(M ^ 2 - Q ^ 2) := by
    rw [hr_def]
    unfold knOuterHorizon
    have := Real.sqrt_le_sqrt (show M ^ 2 - χ ^ 2 - Q ^ 2 ≤ M ^ 2 - Q ^ 2 by nlinarith)
    linarith
  have hdiv : Q ^ 2 / √6 ≤ M * r - Q ^ 2 - 2 * χ ^ 2 := by
    rw [div_le_iff₀ hk0]
    linarith
  have := mul_le_mul_of_nonneg_left hr hM.le
  unfold knRNGap
  linarith

/-- **`χ_c → 0` as `|Q| ↑ q_RN M`** (from below, `Q > 0`; use `knCriticalSpin_abs_charge` for
`Q < 0`). -/
theorem tendsto_knCriticalSpin_rnThreshold (β : ℝ) {M : ℝ} (hM : 0 < M) :
    Tendsto (knCriticalSpin β M) (𝓝[<] (√((18 + 2 * √6) / 25) * M)) (𝓝 0) := by
  have hq0 : 0 < √((18 + 2 * √6) / 25) * M :=
    mul_pos (Real.sqrt_pos.2 (by positivity)) hM
  have hu : Tendsto (fun Q => √(knRNGap M Q / 2))
      (𝓝[<] (√((18 + 2 * √6) / 25) * M)) (𝓝 0) := by
    have h1 : Continuous fun Q => √(knRNGap M Q / 2) := by
      have := continuous_knRNGap M
      fun_prop
    have h2 := (h1.tendsto (√((18 + 2 * √6) / 25) * M)).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (√((18 + 2 * √6) / 25) * M)))
    rwa [knRNGap_threshold hM, zero_div, Real.sqrt_zero] at h2
  have hmem := Ioo_mem_nhdsLT hq0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hmem] with Q hQ
    exact knCriticalSpin_nonneg β hM (sq_lt_of_mem_Ico ⟨hQ.1.le, hQ.2⟩)
  · filter_upwards [hmem] with Q hQ
    have hQ' := sq_lt_of_mem_Ico (M := M) ⟨hQ.1.le, hQ.2⟩
    have hb := two_mul_criticalSpin_sq_le (β := β) hM hQ.1.ne' hQ'
    have h0 := knCriticalSpin_nonneg β hM hQ'
    calc knCriticalSpin β M Q = √(knCriticalSpin β M Q ^ 2) := (Real.sqrt_sq h0).symm
      _ ≤ √(knRNGap M Q / 2) := Real.sqrt_le_sqrt (by linarith)

/-! ### The smaller pole value vanishes at the critical spin -/

/-- **At `χ = χ_c` the smaller horizon-pole value vanishes.** For `0 < M` and `Q` below the
Reissner–Nordström threshold, with `χ = knCriticalSpin β M Q` and `r₊ = knOuterHorizon M χ Q`:
`min h₊ h₋ = 0`. -/
theorem knCriticalSpin_poleH_min_eq_zero {β M Q : ℝ} (hM : 0 < M)
    (hQ : 25 * Q ^ 2 < (18 + 2 * √6) * M ^ 2) :
    min (knHorizonPoleH β M (knCriticalSpin β M Q) Q
        (knOuterHorizon M (knCriticalSpin β M Q) Q))
      (knHorizonPoleH (-β) M (knCriticalSpin β M Q) Q
        (knOuterHorizon M (knCriticalSpin β M Q) Q)) = 0 := by
  have hc0 := knCriticalSpin_nonneg β hM hQ
  have hsq := knCriticalSpin_sq_lt (β := β) hM hQ
  set χ₁ := knCriticalSpin β M Q with hχ₁
  have hroom : χ₁ ^ 2 + Q ^ 2 < M ^ 2 := by nlinarith [sq_nonneg χ₁]
  have hno : ¬ ∃ x ∈ knDomain M χ₁ Q, knOuterHorizon M χ₁ Q < x 1 ∧
      knMixedInvariant β M χ₁ Q x < 0 := by
    rw [kn_exterior_neg_iff_criticalSpin_lt hM hQ hc0 hroom.le]
    exact lt_irrefl _
  obtain ⟨hp, hm⟩ := poles_of_not_neg hM hroom.le hno
  refine le_antisymm ?_ (le_min hp hm)
  by_contra hpos
  rw [not_le, lt_min_iff] at hpos
  obtain ⟨hp0, hm0⟩ := hpos
  have hc1 := continuous_pole β M Q
  have hc2 := continuous_pole (-β) M Q
  have hc3 : Continuous fun χ : ℝ => χ ^ 2 + Q ^ 2 := by fun_prop
  have hev : ∀ᶠ χ in 𝓝[>] χ₁,
      ((0 < knHorizonPoleH β M χ Q (knOuterHorizon M χ Q) ∧
        0 < knHorizonPoleH (-β) M χ Q (knOuterHorizon M χ Q)) ∧
        χ ^ 2 + Q ^ 2 < M ^ 2) ∧ χ ∈ Set.Ioi χ₁ :=
    (((((hc1.tendsto χ₁).eventually (lt_mem_nhds hp0)).and
      ((hc2.tendsto χ₁).eventually (lt_mem_nhds hm0))).and
      ((hc3.tendsto χ₁).eventually (gt_mem_nhds hroom))).filter_mono nhdsWithin_le_nhds).and
      eventually_mem_nhdsWithin
  obtain ⟨χ, ⟨⟨hpχ, hmχ⟩, hχroom⟩, hχgt⟩ := hev.exists
  have hχgt' : χ₁ < χ := hχgt
  have hmem : χ ∈ knNonnegSpinSet β M Q := by
    refine ⟨hc0.trans hχgt'.le, hχroom.le, not_neg_of_poles hM hχroom.le ?_ hpχ.le hmχ.le⟩
    rintro ⟨-, h2, -⟩
    nlinarith [sq_nonneg Q]
  exact absurd (le_csSup (knNonnegSpinSet_bddAbove β hM.le Q) hmem) (not_le.2 hχgt')

/-- **A horizon pole is a zero of the numerator at `χ = χ_c`.** Under the hypotheses of
`knCriticalSpin_poleH_min_eq_zero`, `knMixedPoly β M Q r₊ y = 0` at `y = χ_c` (north pole) or
at `y = -χ_c` (south pole). -/
theorem exists_knMixedPoly_eq_zero_at_criticalSpin {β M Q : ℝ} (hM : 0 < M)
    (hQ : 25 * Q ^ 2 < (18 + 2 * √6) * M ^ 2) :
    knMixedPoly β M Q (knOuterHorizon M (knCriticalSpin β M Q) Q) (knCriticalSpin β M Q) = 0 ∨
      knMixedPoly β M Q (knOuterHorizon M (knCriticalSpin β M Q) Q)
        (-knCriticalSpin β M Q) = 0 := by
  have hmin := knCriticalSpin_poleH_min_eq_zero (β := β) hM hQ
  have hsq := knCriticalSpin_sq_lt (β := β) hM hQ
  set χ := knCriticalSpin β M Q
  have h : χ ^ 2 + Q ^ 2 ≤ M ^ 2 := by nlinarith [sq_nonneg χ]
  rw [knMixedPoly_outerHorizon_north h, knMixedPoly_outerHorizon_south h,
    knHorizonPoleH_neg_spin]
  rcases min_choice (knHorizonPoleH β M χ Q (knOuterHorizon M χ Q))
      (knHorizonPoleH (-β) M χ Q (knOuterHorizon M χ Q)) with hc | hc
  · left
    rw [← hc, hmin, mul_zero]
  · right
    rw [← hc, hmin, mul_zero]

/-! ### The charge derivative of the critical spin vanishes at `Q = 0` -/

/-- The pole value with `s = Q²` as variable. -/
private def poleS (σ M χ s r : ℝ) : ℝ :=
  6 * ((M * r - s - 2 * χ ^ 2) ^ 2 - (χ * (2 * r - M)) ^ 2) -
    12 * σ * (M * r - s - 2 * χ ^ 2) * (χ * (2 * r - M)) - s ^ 2

/-- The outer horizon with `s = Q²` as variable. -/
private noncomputable def horS (M χ s : ℝ) : ℝ := M + √(M ^ 2 - χ ^ 2 - s)

private theorem knHorizonPoleH_eq_poleS (σ M χ Q r : ℝ) :
    knHorizonPoleH σ M χ Q r = poleS σ M χ (Q ^ 2) r := by
  unfold knHorizonPoleH poleS; ring

private theorem knOuterHorizon_eq_horS (M χ Q : ℝ) :
    knOuterHorizon M χ Q = horS M χ (Q ^ 2) := rfl

/-- The pole value along the path `χ = χ₀ - C s`, `Q² = s`. -/
private noncomputable def pathPole (σ M χ₀ C s : ℝ) : ℝ :=
  poleS σ M (χ₀ - C * s) s (horS M (χ₀ - C * s) s)

private theorem continuous_pathPole (σ M χ₀ C : ℝ) : Continuous (pathPole σ M χ₀ C) := by
  unfold pathPole poleS horS
  fun_prop

/-- The derivative of `pathPole` at `s = 0`. -/
private noncomputable def pathDeriv (σ M χ₀ C : ℝ) : ℝ :=
  (12 * ((M * (M + √(M ^ 2 - χ₀ ^ 2)) - 2 * χ₀ ^ 2 -
    σ * (χ₀ * (2 * (M + √(M ^ 2 - χ₀ ^ 2)) - M))) *
    (M * ((2 * χ₀ * C - 1) / (2 * √(M ^ 2 - χ₀ ^ 2))) - 1 + 4 * C * χ₀) -
  (χ₀ * (2 * (M + √(M ^ 2 - χ₀ ^ 2)) - M) +
    σ * (M * (M + √(M ^ 2 - χ₀ ^ 2)) - 2 * χ₀ ^ 2)) *
    (-C * (2 * (M + √(M ^ 2 - χ₀ ^ 2)) - M) +
      2 * χ₀ * ((2 * χ₀ * C - 1) / (2 * √(M ^ 2 - χ₀ ^ 2))))))

private theorem hasDerivAt_pathPole (σ M χ₀ C : ℝ) (hu : M ^ 2 - χ₀ ^ 2 ≠ 0) :
    HasDerivAt (pathPole σ M χ₀ C) (pathDeriv σ M χ₀ C) 0 := by
  unfold pathDeriv
  have hX : HasDerivAt (fun s : ℝ => χ₀ - C * s) (-C) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul C).const_sub χ₀
  have hU : HasDerivAt (fun s : ℝ => M ^ 2 - (χ₀ - C * s) ^ 2 - s) (2 * χ₀ * C - 1) 0 := by
    have := ((hX.pow 2).const_sub (M ^ 2)).sub (hasDerivAt_id' (0 : ℝ))
    convert this using 1
    norm_num
  have hU0 : M ^ 2 - (χ₀ - C * 0) ^ 2 - 0 = M ^ 2 - χ₀ ^ 2 := by ring
  have hR : HasDerivAt (fun s : ℝ => M + √(M ^ 2 - (χ₀ - C * s) ^ 2 - s))
      ((2 * χ₀ * C - 1) / (2 * √(M ^ 2 - χ₀ ^ 2))) 0 := by
    have := (hU.sqrt (by rw [hU0]; exact hu)).const_add M
    rw [hU0] at this
    exact this
  have hA : HasDerivAt (fun s : ℝ => M * (M + √(M ^ 2 - (χ₀ - C * s) ^ 2 - s)) - s -
      2 * (χ₀ - C * s) ^ 2)
      (M * ((2 * χ₀ * C - 1) / (2 * √(M ^ 2 - χ₀ ^ 2))) - 1 + 4 * C * χ₀) 0 := by
    have := ((hR.const_mul M).sub (hasDerivAt_id' (0 : ℝ))).sub ((hX.pow 2).const_mul 2)
    convert this using 1
    norm_num
    ring
  have hB : HasDerivAt (fun s : ℝ => (χ₀ - C * s) * (2 * (M + √(M ^ 2 - (χ₀ - C * s) ^ 2 - s)) - M))
      (-C * (2 * (M + √(M ^ 2 - χ₀ ^ 2)) - M) +
        2 * χ₀ * ((2 * χ₀ * C - 1) / (2 * √(M ^ 2 - χ₀ ^ 2)))) 0 := by
    have := hX.mul ((hR.const_mul 2).sub_const M)
    convert this using 1
    norm_num
    ring
  have h := (((hA.pow 2).sub (hB.pow 2)).const_mul 6).sub
    (((hA.mul hB).const_mul (12 * σ))) |>.sub (hasDerivAt_pow 2 (0 : ℝ))
  unfold pathPole poleS horS
  convert h using 1
  · funext s
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  · norm_num
    ring

/-- The derivative along the path is positive for large `C` when the pole value vanishes at a
Kerr point with both pole values `≥ 0`. -/
private theorem exists_pathDeriv_pos {σ M χ₀ : ℝ} (hM : 0 < M) (hχ : 0 < χ₀)
    (h2 : 2 * χ₀ ^ 2 < M ^ 2) (hσ : 0 ≤ σ)
    (hφ : 0 ≤ (M * (M + √(M ^ 2 - χ₀ ^ 2)) - 2 * χ₀ ^ 2) ^ 2 -
      (χ₀ * (2 * (M + √(M ^ 2 - χ₀ ^ 2)) - M)) ^ 2 -
      2 * σ * (M * (M + √(M ^ 2 - χ₀ ^ 2)) - 2 * χ₀ ^ 2) *
        (χ₀ * (2 * (M + √(M ^ 2 - χ₀ ^ 2)) - M))) :
    ∃ C₀, ∀ C, C₀ ≤ C → 0 < pathDeriv σ M χ₀ C := by
  have hρ2 : √(M ^ 2 - χ₀ ^ 2) ^ 2 = M ^ 2 - χ₀ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hρ : 0 < √(M ^ 2 - χ₀ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  unfold pathDeriv
  generalize √(M ^ 2 - χ₀ ^ 2) = ρ at hρ2 hρ hφ ⊢
  set A := M * (M + ρ) - 2 * χ₀ ^ 2 with hA_def
  set B := χ₀ * (2 * (M + ρ) - M) with hB_def
  have hA : 0 < A := by nlinarith
  have hB : 0 < B := mul_pos hχ (by linarith)
  have hAσB : 0 ≤ A - σ * B := by
    have : 0 ≤ A * (A - σ * B) := by nlinarith [mul_nonneg hσ (mul_nonneg hA.le hB.le)]
    exact le_of_mul_le_mul_left (by linarith : A * 0 ≤ A * (A - σ * B)) hA
  have hBσA : 0 < B + σ * A := by nlinarith [mul_nonneg hσ hA.le]
  set P := 12 * ((A - σ * B) * (χ₀ * (M + 4 * ρ)) + (B + σ * A) * (ρ * (2 * (M + ρ) - M) -
    2 * χ₀ ^ 2)) with hP_def
  set R := 12 * ((A - σ * B) * (-M / 2 - ρ) + (B + σ * A) * χ₀) with hR_def
  have hfac : 0 < ρ * (2 * (M + ρ) - M) - 2 * χ₀ ^ 2 := by nlinarith
  have hP : 0 < P := by
    have h1 : 0 ≤ (A - σ * B) * (χ₀ * (M + 4 * ρ)) :=
      mul_nonneg hAσB (mul_nonneg hχ.le (by linarith))
    have h2' : 0 < (B + σ * A) * (ρ * (2 * (M + ρ) - M) - 2 * χ₀ ^ 2) := mul_pos hBσA hfac
    rw [hP_def]
    linarith
  refine ⟨(|R| + 1) / P, fun C hC => ?_⟩
  have hCP : |R| + 1 ≤ C * P := by rwa [div_le_iff₀ hP] at hC
  have e : 12 * ((A - σ * B) * (M * ((2 * χ₀ * C - 1) / (2 * ρ)) - 1 + 4 * C * χ₀) -
      (B + σ * A) * (-C * (2 * (M + ρ) - M) + 2 * χ₀ * ((2 * χ₀ * C - 1) / (2 * ρ)))) =
      (C * P + R) / ρ := by
    rw [hP_def, hR_def]
    field_simp
    ring
  rw [e]
  apply div_pos _ hρ
  linarith [le_abs_self R, neg_abs_le R]

/-- Eventual positivity of the pole value along `χ = χ₀ - C s`, `Q² = s`, for all large `C`,
starting from a Kerr point where both pole values are `≥ 0`. -/
private theorem exists_eventually_pathPole_pos {σ M χ₀ : ℝ} (hM : 0 < M) (hχ : 0 < χ₀)
    (h2 : 2 * χ₀ ^ 2 < M ^ 2) (hp : 0 ≤ poleS σ M χ₀ 0 (horS M χ₀ 0))
    (hm : 0 ≤ poleS (-σ) M χ₀ 0 (horS M χ₀ 0)) :
    ∃ C₀, ∀ C, C₀ ≤ C → ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < pathPole σ M χ₀ C s := by
  have h0 : ∀ C, pathPole σ M χ₀ C 0 = poleS σ M χ₀ 0 (horS M χ₀ 0) := by
    intro C; simp [pathPole]
  rcases hp.lt_or_eq with hpos | hzero
  · refine ⟨0, fun C _ => ?_⟩
    have := (continuous_pathPole σ M χ₀ C).tendsto 0
    rw [h0] at this
    exact (this.eventually (lt_mem_nhds hpos)).filter_mono nhdsWithin_le_nhds
  · have hz : poleS σ M χ₀ 0 (horS M χ₀ 0) = 0 := hzero.symm
    have hu : M ^ 2 - χ₀ ^ 2 ≠ 0 := by nlinarith
    have hρ : 0 < √(M ^ 2 - χ₀ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
    have hhor : horS M χ₀ 0 = M + √(M ^ 2 - χ₀ ^ 2) := by simp [horS]
    rw [hhor] at hzero hm
    unfold poleS at hzero hm
    have hA : 0 < M * (M + √(M ^ 2 - χ₀ ^ 2)) - 2 * χ₀ ^ 2 := by nlinarith
    have hB : 0 < χ₀ * (2 * (M + √(M ^ 2 - χ₀ ^ 2)) - M) := mul_pos hχ (by linarith)
    have hAB := mul_pos hA hB
    have hσ : 0 ≤ σ := by
      by_contra hneg
      rw [not_le] at hneg
      nlinarith [mul_neg_of_neg_of_pos hneg hAB]
    have hφ : 0 ≤ (M * (M + √(M ^ 2 - χ₀ ^ 2)) - 2 * χ₀ ^ 2) ^ 2 -
        (χ₀ * (2 * (M + √(M ^ 2 - χ₀ ^ 2)) - M)) ^ 2 -
        2 * σ * (M * (M + √(M ^ 2 - χ₀ ^ 2)) - 2 * χ₀ ^ 2) *
          (χ₀ * (2 * (M + √(M ^ 2 - χ₀ ^ 2)) - M)) := by
      simp only [sub_zero] at hzero
      nlinarith
    obtain ⟨C₀, hC₀⟩ := exists_pathDeriv_pos hM hχ h2 hσ hφ
    refine ⟨C₀, fun C hC => ?_⟩
    have hd := (hasDerivAt_pathPole σ M χ₀ C hu).tendsto_slope
    have hev := (hd.eventually (lt_mem_nhds (hC₀ C hC))).filter_mono
      (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt hx))
    filter_upwards [hev, self_mem_nhdsWithin] with s hs hs0
    have hs0' : 0 < s := hs0
    rw [slope_def_field, h0, hz, sub_zero, sub_zero] at hs
    exact (div_pos_iff_of_pos_right hs0').1 hs

/-- **Quadratic lower bound.** For `0 < M` and every `β` there are `C ≥ 0` and `δ > 0`
(depending on `β`, `M`) with `χ_c(0) - C Q² ≤ χ_c(Q)` for `|Q| < δ`. -/
theorem knCriticalSpin_charge_zero_sub_le (β : ℝ) {M : ℝ} (hM : 0 < M) :
    ∃ C, 0 ≤ C ∧ ∃ δ, 0 < δ ∧ ∀ Q : ℝ, |Q| < δ →
      knCriticalSpin β M 0 - C * Q ^ 2 ≤ knCriticalSpin β M Q := by
  have h0Q : 25 * (0 : ℝ) ^ 2 < (18 + 2 * √6) * M ^ 2 := by
    rw [zero_pow two_ne_zero, mul_zero]; positivity
  set χ₀ := knCriticalSpin β M 0 with hχ₀_def
  have hχ : 0 < χ₀ := by
    rw [hχ₀_def, knCriticalSpin_charge_zero β hM]
    exact mul_pos hM (kerrMixedThreshold_pos β)
  have h2 : 2 * χ₀ ^ 2 < M ^ 2 := by
    have := knCriticalSpin_sq_lt (β := β) hM h0Q
    rw [zero_pow two_ne_zero, sub_zero] at this
    exact this
  have hmin := knCriticalSpin_poleH_min_eq_zero (β := β) hM h0Q
  rw [← hχ₀_def] at hmin
  have hboth := le_min_iff.1 hmin.ge
  rw [knHorizonPoleH_eq_poleS, knHorizonPoleH_eq_poleS, knOuterHorizon_eq_horS,
    zero_pow two_ne_zero] at hboth
  obtain ⟨hp, hm⟩ := hboth
  obtain ⟨C₁, hC₁⟩ := exists_eventually_pathPole_pos hM hχ h2 hp hm
  obtain ⟨C₂, hC₂⟩ := exists_eventually_pathPole_pos (σ := -β) hM hχ h2 hm
    (by rw [neg_neg]; exact hp)
  set C := max (max C₁ C₂) 0
  have hc1 : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hc2 : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hside1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < χ₀ - C * s := by
    have : Continuous fun s : ℝ => χ₀ - C * s := by fun_prop
    have h := this.tendsto 0
    simp only [mul_zero, sub_zero] at h
    exact (h.eventually (lt_mem_nhds hχ)).filter_mono nhdsWithin_le_nhds
  have hside2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (χ₀ - C * s) ^ 2 + s < M ^ 2 := by
    have : Continuous fun s : ℝ => (χ₀ - C * s) ^ 2 + s := by fun_prop
    have h := this.tendsto 0
    simp only [mul_zero, sub_zero, add_zero] at h
    exact (h.eventually (gt_mem_nhds (by nlinarith))).filter_mono nhdsWithin_le_nhds
  have hev := ((hC₁ C hc1).and (hC₂ C hc2)).and (hside1.and hside2)
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hε0 : 0 < ε := hε
  refine ⟨C, le_max_right _ _, √ε, Real.sqrt_pos.2 hε0, fun Q hQ => ?_⟩
  rcases eq_or_ne Q 0 with rfl | hQ0
  · rw [zero_pow two_ne_zero, mul_zero, sub_zero]
  have hQ2 : Q ^ 2 < ε := by
    have h := (Real.lt_sqrt (abs_nonneg Q)).1 hQ
    rwa [sq_abs] at h
  obtain ⟨⟨hpQ, hmQ⟩, hχQ, hroom⟩ := hsub ⟨by positivity, hQ2⟩
  have hmem : χ₀ - C * Q ^ 2 ∈ knNonnegSpinSet β M Q := by
    refine ⟨hχQ.le, hroom.le, not_neg_of_poles hM hroom.le ?_ ?_ ?_⟩
    · rintro ⟨-, h, -⟩
      nlinarith [sq_nonneg Q]
    · rw [knHorizonPoleH_eq_poleS, knOuterHorizon_eq_horS]
      exact hpQ.le
    · rw [knHorizonPoleH_eq_poleS, knOuterHorizon_eq_horS]
      exact hmQ.le
  exact le_csSup (knNonnegSpinSet_bddAbove β hM.le Q) hmem

/-- **The charge derivative of the critical spin vanishes at `Q = 0`.** For `0 < M` and every
`β`, `Q ↦ knCriticalSpin β M Q` has (two-sided) derivative `0` at `Q = 0`; in fact
`χ_c(Q) - χ_c(0) = O(Q²)`. Differentiability at `Q ≠ 0` is in
`KerrNewmanCriticalSpinRegularity.lean`. -/
theorem hasDerivAt_knCriticalSpin_zero (β : ℝ) {M : ℝ} (hM : 0 < M) :
    HasDerivAt (knCriticalSpin β M) 0 0 := by
  obtain ⟨C, -, δ, hδ, hlow⟩ := knCriticalSpin_charge_zero_sub_le β hM
  have hq0 : 0 < √((18 + 2 * √6) / 25) * M := mul_pos (Real.sqrt_pos.2 (by positivity)) hM
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hbig : (fun h : ℝ => knCriticalSpin β M (0 + h) - knCriticalSpin β M 0 - h • (0 : ℝ))
      =O[𝓝 0] fun h : ℝ => h ^ 2 := by
    refine Asymptotics.IsBigO.of_bound C ?_
    have hball : Metric.ball (0 : ℝ) (min δ (√((18 + 2 * √6) / 25) * M)) ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds 0 (lt_min hδ hq0)
    filter_upwards [hball] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hlo := hlow h (hh.trans_le (min_le_left _ _))
    have hup : knCriticalSpin β M h ≤ knCriticalSpin β M 0 := by
      rcases eq_or_ne h 0 with rfl | hne
      · exact le_rfl
      · refine (knCriticalSpin_lt_of_abs_lt β hM ?_ (hh.trans_le (min_le_right _ _))).le
        rw [abs_zero]
        exact abs_pos.2 hne
    rw [zero_add, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonpos (by linarith), abs_of_nonneg (sq_nonneg h)]
    linarith
  exact hbig.trans_isLittleO (Asymptotics.isLittleO_pow_id (by norm_num))

/-- `χ_c > 0` below the Reissner–Nordström threshold. -/
theorem knCriticalSpin_pos (β : ℝ) {M Q : ℝ} (hM : 0 < M)
    (hQ : 25 * Q ^ 2 < (18 + 2 * √6) * M ^ 2) : 0 < knCriticalSpin β M Q := by
  have hc : 0 ≤ (18 + 2 * √6) / 25 := by positivity
  have hq0 : 0 ≤ √((18 + 2 * √6) / 25) * M := by positivity
  have habs : |Q| < √((18 + 2 * √6) / 25) * M := by
    apply abs_lt_of_sq_lt_sq _ hq0
    rw [mul_pow, Real.sq_sqrt hc]
    linarith
  obtain ⟨Q₁, h0, h1⟩ := exists_between habs
  have hQ₁ : |Q₁| = Q₁ := abs_of_nonneg ((abs_nonneg Q).trans h0.le)
  have hlt := knCriticalSpin_lt_of_abs_lt β hM (Q₀ := Q) (Q₁ := Q₁) (by rwa [hQ₁]) (by rwa [hQ₁])
  have hQ₁' : 25 * Q₁ ^ 2 < (18 + 2 * √6) * M ^ 2 := by
    have := pow_lt_pow_left₀ h1 ((abs_nonneg Q).trans h0.le) two_ne_zero
    rw [mul_pow, Real.sq_sqrt hc] at this
    linarith
  exact (knCriticalSpin_nonneg β hM hQ₁').trans_lt hlt

/-- Exterior negativity is even in the spin. -/
theorem kn_exterior_neg_neg_spin {β M a Q : ℝ} (hM : 0 < M) (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    (∃ x ∈ knDomain M (-a) Q, knOuterHorizon M (-a) Q < x 1 ∧ knMixedInvariant β M (-a) Q x < 0) ↔
      (∃ x ∈ knDomain M a Q, knOuterHorizon M a Q < x 1 ∧ knMixedInvariant β M a Q x < 0) := by
  have hr : knOuterHorizon M (-a) Q = knOuterHorizon M a Q := by
    unfold knOuterHorizon; rw [neg_sq]
  have h' : (-a) ^ 2 + Q ^ 2 ≤ M ^ 2 := by rwa [neg_sq]
  by_cases hex : Q = 0 ∧ a ^ 2 = M ^ 2 ∧ β = 0
  · obtain ⟨rfl, ha, rfl⟩ := hex
    have hM' : |a| = M := by
      rw [← abs_of_pos hM]; exact (sq_eq_sq_iff_abs_eq_abs a M).1 ha
    have key : ∀ b : ℝ, |b| = M →
        ∃ x ∈ knDomain M b 0, knOuterHorizon M b 0 < x 1 ∧ knMixedInvariant 0 M b 0 x < 0 := by
      intro b hb
      rw [knDomain_charge_zero, knOuterHorizon_charge_zero]
      obtain ⟨x, hx, hr, hneg⟩ :=
        (kerr_mixedInvariant_exterior_neg_iff_threshold (β := 0) hM hb.le).2 (by
          rw [hb, div_self hM.ne']
          have := kerrMixedThreshold_le_half 0
          linarith)
      refine ⟨x, hx, hr, ?_⟩
      have hx' : x ∈ knDomain M b 0 := by rwa [knDomain_charge_zero]
      rwa [knMixedInvariant_eq_poly 0 M b 0 hx', knMixedPoly_charge_zero,
        ← kerrMixedInvariant_eq 0 M b hx]
    exact iff_of_true (key (-a) (by rwa [abs_neg])) (key a hM')
  · have hex' : ¬(Q = 0 ∧ (-a) ^ 2 = M ^ 2 ∧ β = 0) := by rwa [neg_sq]
    rw [knMixedInvariant_exterior_neg_iff hM h' hex', knMixedInvariant_exterior_neg_iff hM h hex,
      hr]
    have e : β * (M * knOuterHorizon M a Q - Q ^ 2 - 2 * (-a) ^ 2) *
        (-a * (2 * knOuterHorizon M a Q - M)) =
        -(β * (M * knOuterHorizon M a Q - Q ^ 2 - 2 * a ^ 2) *
          (a * (2 * knOuterHorizon M a Q - M))) := by ring
    rw [e, abs_neg, neg_sq, show (-a * (2 * knOuterHorizon M a Q - M)) ^ 2 =
      (a * (2 * knOuterHorizon M a Q - M)) ^ 2 by ring]

/-- **Exterior negativity iff `|a| > χ_c`**, for either sign of the spin `a`. -/
theorem kn_exterior_neg_iff_criticalSpin_lt_abs {β M a Q : ℝ} (hM : 0 < M)
    (hQ : 25 * Q ^ 2 < (18 + 2 * √6) * M ^ 2) (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    (∃ x ∈ knDomain M a Q, knOuterHorizon M a Q < x 1 ∧ knMixedInvariant β M a Q x < 0) ↔
      knCriticalSpin β M Q < |a| := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    exact kn_exterior_neg_iff_criticalSpin_lt hM hQ ha h
  · rw [abs_of_nonpos ha, ← kn_exterior_neg_neg_spin hM h]
    exact kn_exterior_neg_iff_criticalSpin_lt hM hQ (neg_nonneg.2 ha) (by rwa [neg_sq])

/-- `kn_exterior_neg_iff_criticalSpin_lt_abs` written with `G + β P`. -/
theorem kn_gaussBonnet_add_pontryagin_exterior_neg_iff_criticalSpin_lt_abs {β M a Q : ℝ}
    (hM : 0 < M) (hQ : 25 * Q ^ 2 < (18 + 2 * √6) * M ^ 2) (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    (∃ x ∈ knDomain M a Q, knOuterHorizon M a Q < x 1 ∧
        (knMetric M a Q).gaussBonnetDensity x + β * knPontryagin M a Q x < 0) ↔
      knCriticalSpin β M Q < |a| := by
  simp_rw [← knMixedInvariant_def]
  exact kn_exterior_neg_iff_criticalSpin_lt_abs hM hQ h

end PseudoRiemannian