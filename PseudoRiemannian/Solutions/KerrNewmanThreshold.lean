import PseudoRiemannian.Solutions.KerrNewmanInvariants

/-!
# Exterior negativity of `G + β P` on Kerr–Newman: horizon poles and the Reissner–Nordström threshold

`G = (knMetric M a Q).gaussBonnetDensity x` is the Gauss–Bonnet density and
`P = knPontryagin M a Q x` the Chern–Pontryagin contraction, in the Carter-frame orientation
(lower `ε₀₁₂₃ = +1`) used in `KerrNewmanInvariants.lean`. Coordinates are Boyer–Lindquist
`x = (t, r, θ, φ)`; the chart is `knDomain M a Q = {Σ > 0, Δ > 0, sin θ ≠ 0}`, so neither the
horizon nor the axis is a chart point. "Exterior" below always means chart points with
`r > r₊`.

On the chart `G + β P = N(r, a cos θ) / Σ⁶` with `N = knMixedPoly β M Q`
(`kn_gaussBonnet_add_pontryagin_eq_poly`).

## Contents

1. `knOuterHorizon M a Q = M + √(M² - a² - Q²)` with `knDelta_outerHorizon`
   (`Δ(r₊) = 0` when `a² + Q² ≤ M²`), `knDelta_pos_of_outerHorizon_lt` (`Δ(r) > 0` for `r > r₊`,
   no hypothesis needed), `knOuterHorizon_pos`, `knOuterHorizon_sq_add_sq`
   (`Σ₊ = r₊² + a² = 2 M r₊ - Q²`).
2. **Horizon-pole identity** (`knMixedPoly_horizon_pole`, valid at any root of `Δ`): with
   `A = M r - Q² - 2 a²`, `B = a (2 r - M)`,
   `N(r, a) = 8 (r² + a²)² h`, `h = 6 (A² - B²) - 12 β A B - Q⁴` (`knHorizonPoleH`).
   Scaling: the identity holds verbatim for every real `M` (no extra factors of `M`). Giving
   `M, a, Q, r` weight 1, `N` has weight 8, `Σ₊²` weight 4 and `h` weight 4, so
   `h(β, M, a, Q, r₊) = M⁴ h(β, 1, a/M, Q/M, r₊/M)`; the research note's `M = 1` formula
   (`χ = a/M`, `q = Q/M`, `A = r₊ - q² - 2χ²`, `B = χ (2 r₊ - 1)`) is the case `M = 1`.
   The south pole `y = -a` is the same identity with `a ↦ -a`, i.e. `β ↦ -β` in `h`
   (`knHorizonPoleH_neg_spin`), and `min h₊ h₋ = 6 (A² - B²) - 12 |β A B| - Q⁴`
   (`min_knHorizonPoleH`).
3. `knMixedInvariant β M a Q x`, an irreducible name for `G + β P` (same technical reason as
   `kerrMixedInvariant`), with `knMixedInvariant_def`, `knMixedInvariant_eq_poly`,
   `knMixedInvariant_spin_zero`.
4. **Sufficiency** (`exists_knMixedInvariant_neg_near_pole`, `..._of_north`, `..._of_south`,
   `..._of_horizon_criterion`): if `h < 0` at a horizon pole then `G + β P < 0` at exterior
   chart points arbitrarily close to that pole.
5. **Reissner–Nordström** (`a = 0`): `knMixedInvariant_spin_zero_neg_iff`
   (`G + β P < 0 ↔ 6 (M r - Q²)² < Q⁴`) and the exact threshold
   `knMixedInvariant_spin_zero_exterior_neg_iff`: exterior negativity
   `↔ (18 + 2 √6) / 25 < Q² / M²` (for `0 < M`, `Q² ≤ M²`, any `β`), i.e.
   `|Q| / M > √(18 + 2√6) / 5 ≈ 0.95706`.
6. The same statements written with `(knMetric M a Q).gaussBonnetDensity x + β * knPontryagin`:
   `exists_kn_gaussBonnet_add_pontryagin_neg_*`, `rn_gaussBonnet_add_pontryagin_neg_iff`,
   `rn_gaussBonnet_add_pontryagin_exterior_neg_iff(')`.

The converse of 4 (no exterior negativity when both pole values are `≥ 0`) is proved in
`KerrNewmanThresholdConverse.lean` (`knMixedInvariant_exterior_neg_iff`).
-/

namespace PseudoRiemannian

open Real Filter
open scoped Topology

/-! ### 1. Outer horizon -/

/-- The Kerr–Newman outer horizon radius `r₊ = M + √(M² - a² - Q²)`. It is a root of `Δ` only
in the range `a² + Q² ≤ M²` (sub-extremal or extremal); outside it `r₊ = M` and `Δ > 0`
everywhere. -/
noncomputable def knOuterHorizon (M a Q : ℝ) : ℝ :=
  M + √(M ^ 2 - a ^ 2 - Q ^ 2)

theorem le_knOuterHorizon (M a Q : ℝ) : M ≤ knOuterHorizon M a Q := by
  unfold knOuterHorizon
  linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2 - Q ^ 2)]

theorem knOuterHorizon_pos {M : ℝ} (hM : 0 < M) (a Q : ℝ) : 0 < knOuterHorizon M a Q :=
  lt_of_lt_of_le hM (le_knOuterHorizon M a Q)

/-- With `Q = 0` the outer horizon is Kerr's `kerrOuterHorizon`. -/
theorem knOuterHorizon_charge_zero (M a : ℝ) : knOuterHorizon M a 0 = kerrOuterHorizon M a := by
  unfold knOuterHorizon kerrOuterHorizon
  norm_num

/-- With `a = 0` the outer horizon is the Reissner–Nordström `M + √(M² - Q²)`. -/
theorem knOuterHorizon_spin_zero (M Q : ℝ) : knOuterHorizon M 0 Q = M + √(M ^ 2 - Q ^ 2) := by
  unfold knOuterHorizon
  norm_num

/-- `Δ(r₊) = 0` for `a² + Q² ≤ M²` (sub-extremal or extremal). -/
theorem knDelta_outerHorizon {M a Q : ℝ} (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    knDelta M a Q (knOuterHorizon M a Q) = 0 := by
  have hs := Real.sq_sqrt (show 0 ≤ M ^ 2 - a ^ 2 - Q ^ 2 by linarith)
  unfold knDelta knOuterHorizon
  linear_combination hs

/-- `Δ(r) > 0` for `r > r₊` (for all real `M, a, Q`). -/
theorem knDelta_pos_of_outerHorizon_lt {M a Q r : ℝ} (hr : knOuterHorizon M a Q < r) :
    0 < knDelta M a Q r := by
  have hs0 := Real.sqrt_nonneg (M ^ 2 - a ^ 2 - Q ^ 2)
  unfold knOuterHorizon at hr
  have hd : 0 < r - (M + √(M ^ 2 - a ^ 2 - Q ^ 2)) := sub_pos.2 hr
  unfold knDelta
  rcases le_or_gt 0 (M ^ 2 - a ^ 2 - Q ^ 2) with hD | hD
  · have hs := Real.sq_sqrt hD
    nlinarith [mul_pos hd hd, mul_nonneg hs0 hd.le]
  · nlinarith [sq_nonneg (r - M)]

/-- A chart point with `r ≥ r₊` lies strictly outside the outer horizon. -/
theorem knOuterHorizon_lt_of_mem {M a Q : ℝ} (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) {x : Fin 4 → ℝ}
    (hx : x ∈ knDomain M a Q) (hr : knOuterHorizon M a Q ≤ x 1) :
    knOuterHorizon M a Q < x 1 := by
  refine lt_of_le_of_ne hr fun heq => ?_
  have hΔ : 0 < knDelta M a Q (x 1) := hx.2.1
  rw [← heq, knDelta_outerHorizon h] at hΔ
  exact lt_irrefl _ hΔ

/-- `Σ₊ = r₊² + a² = 2 M r₊ - Q²` at any root of `Δ`. -/
theorem sq_add_sq_of_knDelta_eq_zero {M a Q r : ℝ} (hΔ : knDelta M a Q r = 0) :
    r ^ 2 + a ^ 2 = 2 * M * r - Q ^ 2 := by
  unfold knDelta at hΔ
  linear_combination hΔ

/-- `Σ₊ = r₊² + a² = 2 M r₊ - Q²` at the outer horizon. -/
theorem knOuterHorizon_sq_add_sq {M a Q : ℝ} (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    knOuterHorizon M a Q ^ 2 + a ^ 2 = 2 * M * knOuterHorizon M a Q - Q ^ 2 :=
  sq_add_sq_of_knDelta_eq_zero (knDelta_outerHorizon h)

/-! ### 2. The horizon-pole identity -/

/-- The reduced pole value `h = 6 (A² - B²) - 12 β A B - Q⁴` with `A = M r - Q² - 2 a²` and
`B = a (2 r - M)`. At a root `r` of `Δ`, `A + i B = ζ (ζ - M)` for `ζ = r + i a` (the north
pole `θ = 0`), and `knMixedPoly β M Q r a = 8 (r² + a²)² h` (`knMixedPoly_horizon_pole`). -/
def knHorizonPoleH (β M a Q r : ℝ) : ℝ :=
  6 * ((M * r - Q ^ 2 - 2 * a ^ 2) ^ 2 - (a * (2 * r - M)) ^ 2) -
    12 * β * (M * r - Q ^ 2 - 2 * a ^ 2) * (a * (2 * r - M)) - Q ^ 4

/-- Flipping the spin is flipping `β`: the south-pole value is
`h₋ = 6 (A² - B²) + 12 β A B - Q⁴`. -/
theorem knHorizonPoleH_neg_spin (β M a Q r : ℝ) :
    knHorizonPoleH β M (-a) Q r = knHorizonPoleH (-β) M a Q r := by
  unfold knHorizonPoleH
  ring

/-- `min h₊ h₋ = 6 (A² - B²) - 12 |β A B| - Q⁴`. -/
theorem min_knHorizonPoleH (β M a Q r : ℝ) :
    min (knHorizonPoleH β M a Q r) (knHorizonPoleH β M (-a) Q r) =
      6 * ((M * r - Q ^ 2 - 2 * a ^ 2) ^ 2 - (a * (2 * r - M)) ^ 2) -
        12 * |β * (M * r - Q ^ 2 - 2 * a ^ 2) * (a * (2 * r - M))| - Q ^ 4 := by
  rw [knHorizonPoleH_neg_spin]
  unfold knHorizonPoleH
  rcases le_total 0 (β * (M * r - Q ^ 2 - 2 * a ^ 2) * (a * (2 * r - M))) with hc | hc
  · rw [abs_of_nonneg hc, min_eq_left (by nlinarith)]
    ring
  · rw [abs_of_nonpos hc, min_eq_right (by nlinarith)]
    ring

/-- **Horizon-pole identity** (general `M`, any root `r` of `Δ`):
`knMixedPoly β M Q r a = 8 (r² + a²)² (6 (A² - B²) - 12 β A B - Q⁴)`.
It comes from `M ζ - Q² = ζ̄ (ζ - M) - Δ(r)` for `ζ = r + i a`. -/
theorem knMixedPoly_horizon_pole (β M a Q r : ℝ) (hΔ : knDelta M a Q r = 0) :
    knMixedPoly β M Q r a = 8 * (r ^ 2 + a ^ 2) ^ 2 * knHorizonPoleH β M a Q r := by
  rw [knMixedPoly_eq]
  unfold knDelta at hΔ
  unfold knHorizonPoleH
  linear_combination
    (192 * a * (M * a ^ 4 * β - 2 * M * a ^ 3 * r - 2 * M * a ^ 2 * β * r ^ 2 +
      2 * M * a * r ^ 3 + M * β * r ^ 4 + Q ^ 2 * a ^ 2 * β * r - 2 * Q ^ 2 * a * r ^ 2 -
      Q ^ 2 * β * r ^ 3 - a ^ 5 - 2 * a ^ 4 * β * r - 2 * a ^ 2 * β * r ^ 3 + a * r ^ 4)) * hΔ

/-- **North horizon pole** (`r = r₊`, `θ = 0`, `y = a`), sub-extremal or extremal:
`N(r₊, a) = 8 Σ₊² h₊` with `Σ₊ = 2 M r₊ - Q²`. -/
theorem knMixedPoly_outerHorizon_north {β M a Q : ℝ} (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    knMixedPoly β M Q (knOuterHorizon M a Q) a =
      8 * (2 * M * knOuterHorizon M a Q - Q ^ 2) ^ 2 *
        knHorizonPoleH β M a Q (knOuterHorizon M a Q) := by
  rw [knMixedPoly_horizon_pole β M a Q _ (knDelta_outerHorizon h), knOuterHorizon_sq_add_sq h]

/-- **South horizon pole** (`r = r₊`, `θ = π`, `y = -a`), sub-extremal or extremal:
`N(r₊, -a) = 8 Σ₊² h₋` with `h₋ = knHorizonPoleH β M (-a) Q r₊ = 6 (A² - B²) + 12 β A B - Q⁴`. -/
theorem knMixedPoly_outerHorizon_south {β M a Q : ℝ} (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    knMixedPoly β M Q (knOuterHorizon M a Q) (-a) =
      8 * (2 * M * knOuterHorizon M a Q - Q ^ 2) ^ 2 *
        knHorizonPoleH β M (-a) Q (knOuterHorizon M a Q) := by
  have hΔ : knDelta M (-a) Q (knOuterHorizon M a Q) = 0 := by
    rw [show knDelta M (-a) Q (knOuterHorizon M a Q) = knDelta M a Q (knOuterHorizon M a Q) by
      unfold knDelta; ring]
    exact knDelta_outerHorizon h
  rw [knMixedPoly_horizon_pole β M (-a) Q _ hΔ, neg_sq, knOuterHorizon_sq_add_sq h]

/-! ### 3. The mixed invariant as an irreducible wrapper -/

/-- The mixed invariant `G + β P` on the Kerr–Newman chart.

It is irreducible for the same technical reason as `kerrMixedInvariant` (see its docstring):
closing a goal `f x < 0` with a hypothesis of the identical type, and the
`constructorNameAsVariable` linter on such hypotheses, exceed `maxRecDepth` when `f x` is the
unfolded curvature contraction. Use `knMixedInvariant_def` to unfold it. -/
@[irreducible] noncomputable def knMixedInvariant (β M a Q : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (knMetric M a Q).gaussBonnetDensity x + β * knPontryagin M a Q x

/-- Unfolding lemma for `knMixedInvariant`. -/
theorem knMixedInvariant_def (β M a Q : ℝ) (x : Fin 4 → ℝ) :
    knMixedInvariant β M a Q x =
      (knMetric M a Q).gaussBonnetDensity x + β * knPontryagin M a Q x := by
  unfold knMixedInvariant
  rfl

/-- `knMixedInvariant β M a Q x = knMixedPoly β M Q r (a cos θ) / Σ⁶` on `knDomain M a Q`. -/
theorem knMixedInvariant_eq_poly (β M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    knMixedInvariant β M a Q x =
      knMixedPoly β M Q (x 1) (a * cos (x 2)) / kerrSigma a (x 1) (x 2) ^ 6 := by
  rw [knMixedInvariant_def]
  exact kn_gaussBonnet_add_pontryagin_eq_poly β M a Q hx

/-- Reissner–Nordström value: `(48 (M r - Q²)² - 8 Q⁴) / r⁸` on `knDomain M 0 Q`. -/
theorem knMixedInvariant_spin_zero (β M Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M 0 Q) :
    knMixedInvariant β M 0 Q x = (48 * (M * x 1 - Q ^ 2) ^ 2 - 8 * Q ^ 4) / x 1 ^ 8 := by
  rw [knMixedInvariant_def]
  exact kn_gaussBonnet_add_pontryagin_zero_spin β M Q hx

/-! ### 4. Sufficiency: a negative pole value gives exterior negativity -/

/-- `knMixedPoly β M Q` is continuous in `(r, y)`. -/
theorem continuous_knMixedPoly (β M Q : ℝ) :
    Continuous (fun p : ℝ × ℝ => knMixedPoly β M Q p.1 p.2) := by
  simp only [knMixedPoly_eq]
  fun_prop

/-- **Localised sufficiency.** Let `0 < M` and let `θ₀` be a pole (`sin θ₀ = 0`). If the numerator
is negative at `(r₊, θ₀)`, then for every `ε > 0` there is an exterior chart point with
`r₊ < r < r₊ + ε` and `|θ - θ₀| < ε` at which `G + β P < 0`. No sub-extremality hypothesis is
needed here (it enters only through the evaluation of `N` at `r₊`). -/
theorem exists_knMixedInvariant_neg_near_pole {β M a Q θ₀ ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (hθ₀ : sin θ₀ = 0)
    (hneg : knMixedPoly β M Q (knOuterHorizon M a Q) (a * cos θ₀) < 0) :
    ∃ x ∈ knDomain M a Q, knOuterHorizon M a Q < x 1 ∧ x 1 < knOuterHorizon M a Q + ε ∧
      |x 2 - θ₀| < ε ∧ knMixedInvariant β M a Q x < 0 := by
  have hrp : 0 < knOuterHorizon M a Q := knOuterHorizon_pos hM a Q
  obtain ⟨rp, hrp_def⟩ : ∃ rp, rp = knOuterHorizon M a Q := ⟨_, rfl⟩
  rw [← hrp_def] at hneg hrp ⊢
  have hg : Continuous fun t : ℝ => knMixedPoly β M Q (rp + t) (a * cos (θ₀ + t)) :=
    by simp only [knMixedPoly_eq]; fun_prop
  have h0 : knMixedPoly β M Q (rp + 0) (a * cos (θ₀ + 0)) < 0 := by
    rw [add_zero, add_zero]
    exact hneg
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (knMixedPoly β M Q (rp + t) (a * cos (θ₀ + t)) < 0 ∧ t < min ε 1) ∧
        t ∈ Set.Ioi (0 : ℝ) :=
    ((((hg.tendsto 0).eventually (gt_mem_nhds h0)).and
      (gt_mem_nhds (lt_min hε one_pos))).filter_mono nhdsWithin_le_nhds).and
      eventually_mem_nhdsWithin
  obtain ⟨t, ⟨hgt, htm⟩, ht0⟩ := hev.exists
  have ht0 : 0 < t := ht0
  have htε : t < ε := htm.trans_le (min_le_left _ _)
  have ht1 : t < 1 := htm.trans_le (min_le_right _ _)
  have hr0 : 0 < rp + t := by linarith
  have hcos0 : cos θ₀ ≠ 0 := by
    intro hc
    have := sin_sq_add_cos_sq θ₀
    rw [hθ₀, hc] at this
    norm_num at this
  have hsin : sin (θ₀ + t) ≠ 0 := by
    rw [sin_add, hθ₀, zero_mul, zero_add]
    exact mul_ne_zero hcos0 (sin_pos_of_pos_of_lt_pi ht0 (by linarith [two_le_pi])).ne'
  have hSigma : 0 < kerrSigma a (rp + t) (θ₀ + t) := by
    unfold kerrSigma
    have := pow_pos hr0 2
    positivity
  have hmem : (![0, rp + t, θ₀ + t, 0] : Fin 4 → ℝ) ∈ knDomain M a Q := by
    change 0 < kerrSigma a (rp + t) (θ₀ + t) ∧ 0 < knDelta M a Q (rp + t) ∧ sin (θ₀ + t) ≠ 0
    exact ⟨hSigma, knDelta_pos_of_outerHorizon_lt (by linarith), hsin⟩
  refine ⟨_, hmem, ?_, ?_, ?_, ?_⟩
  · change rp < rp + t
    linarith
  · change rp + t < rp + ε
    linarith
  · change |θ₀ + t - θ₀| < ε
    rw [add_sub_cancel_left, abs_of_pos ht0]
    exact htε
  · rw [knMixedInvariant_eq_poly β M a Q hmem]
    change knMixedPoly β M Q (rp + t) (a * cos (θ₀ + t)) / kerrSigma a (rp + t) (θ₀ + t) ^ 6 < 0
    exact div_neg_of_neg_of_pos hgt (pow_pos hSigma 6)

/-- **Sufficiency at the north pole** (`θ → 0`). For `0 < M` and `a² + Q² ≤ M²`, if
`h₊ = knHorizonPoleH β M a Q r₊ < 0` then `G + β P < 0` at some exterior chart point. -/
theorem exists_knMixedInvariant_neg_of_north {β M a Q : ℝ} (hM : 0 < M)
    (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (hneg : knHorizonPoleH β M a Q (knOuterHorizon M a Q) < 0) :
    ∃ x ∈ knDomain M a Q, knOuterHorizon M a Q < x 1 ∧ knMixedInvariant β M a Q x < 0 := by
  have hrp := knOuterHorizon_pos hM a Q
  have hN : knMixedPoly β M Q (knOuterHorizon M a Q) (a * cos 0) < 0 := by
    rw [cos_zero, mul_one, knMixedPoly_horizon_pole β M a Q _ (knDelta_outerHorizon h)]
    exact mul_neg_of_pos_of_neg (by positivity) hneg
  obtain ⟨x, hx, hr, -, -, hx'⟩ := exists_knMixedInvariant_neg_near_pole hM one_pos sin_zero hN
  exact ⟨x, hx, hr, hx'⟩

/-- **Sufficiency at the south pole** (`θ → π`). For `0 < M` and `a² + Q² ≤ M²`, if
`h₋ = knHorizonPoleH β M (-a) Q r₊ < 0` then `G + β P < 0` at some exterior chart point. -/
theorem exists_knMixedInvariant_neg_of_south {β M a Q : ℝ} (hM : 0 < M)
    (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (hneg : knHorizonPoleH β M (-a) Q (knOuterHorizon M a Q) < 0) :
    ∃ x ∈ knDomain M a Q, knOuterHorizon M a Q < x 1 ∧ knMixedInvariant β M a Q x < 0 := by
  have hrp := knOuterHorizon_pos hM a Q
  have hN : knMixedPoly β M Q (knOuterHorizon M a Q) (a * cos π) < 0 := by
    have hΔ : knDelta M (-a) Q (knOuterHorizon M a Q) = 0 := by
      rw [show knDelta M (-a) Q (knOuterHorizon M a Q) = knDelta M a Q (knOuterHorizon M a Q) by
        unfold knDelta; ring]
      exact knDelta_outerHorizon h
    rw [cos_pi, mul_neg_one, knMixedPoly_horizon_pole β M (-a) Q _ hΔ]
    exact mul_neg_of_pos_of_neg (by positivity) hneg
  obtain ⟨x, hx, hr, -, -, hx'⟩ := exists_knMixedInvariant_neg_near_pole hM one_pos sin_pi hN
  exact ⟨x, hx, hr, hx'⟩

/-- **Sufficiency, combined criterion.** For `0 < M` and `a² + Q² ≤ M²`, with
`A = M r₊ - Q² - 2 a²` and `B = a (2 r₊ - M)`: if `6 (A² - B²) - Q⁴ < 12 |β A B|`
(equivalently `min h₊ h₋ < 0`), then `G + β P < 0` at some exterior chart point. -/
theorem exists_knMixedInvariant_neg_of_horizon_criterion {β M a Q : ℝ} (hM : 0 < M)
    (h : a ^ 2 + Q ^ 2 ≤ M ^ 2)
    (hc : 6 * ((M * knOuterHorizon M a Q - Q ^ 2 - 2 * a ^ 2) ^ 2 -
          (a * (2 * knOuterHorizon M a Q - M)) ^ 2) - Q ^ 4 <
        12 * |β * (M * knOuterHorizon M a Q - Q ^ 2 - 2 * a ^ 2) *
          (a * (2 * knOuterHorizon M a Q - M))|) :
    ∃ x ∈ knDomain M a Q, knOuterHorizon M a Q < x 1 ∧ knMixedInvariant β M a Q x < 0 := by
  have hmin := min_knHorizonPoleH β M a Q (knOuterHorizon M a Q)
  have hlt : min (knHorizonPoleH β M a Q (knOuterHorizon M a Q))
      (knHorizonPoleH β M (-a) Q (knOuterHorizon M a Q)) < 0 := by
    rw [hmin]
    linarith
  rcases min_lt_iff.1 hlt with hn | hs
  · exact exists_knMixedInvariant_neg_of_north hM h hn
  · exact exists_knMixedInvariant_neg_of_south hM h hs

/-! ### 5. Reissner–Nordström: the exact threshold -/

/-- On the Reissner–Nordström chart (`a = 0`), `G + β P < 0 ↔ 6 (M r - Q²)² < Q⁴`,
independently of `β`. -/
theorem knMixedInvariant_spin_zero_neg_iff (β M Q : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ knDomain M 0 Q) :
    knMixedInvariant β M 0 Q x < 0 ↔ 6 * (M * x 1 - Q ^ 2) ^ 2 < Q ^ 4 := by
  have hS : 0 < kerrSigma 0 (x 1) (x 2) := hx.1
  have hr2 : 0 < x 1 ^ 2 := by
    unfold kerrSigma at hS
    simpa using hS
  have hr8 : 0 < x 1 ^ 8 := by
    rw [show x 1 ^ 8 = (x 1 ^ 2) ^ 4 by ring]
    positivity
  rw [knMixedInvariant_spin_zero β M Q hx, div_lt_iff₀ hr8, zero_mul]
  constructor <;> intro h' <;> linarith

/-- The algebraic core of the RN threshold: with `k = √6`, `S = √(M² - Q²)`,
`k M (M + S) < (k + 1) Q² ↔ (18 + 2k) M² < 25 Q²` for `0 < M`, `Q² ≤ M²`. -/
private theorem rn_threshold_core {M Q : ℝ} (hM : 0 < M) (hQ : Q ^ 2 ≤ M ^ 2) :
    √6 * M * (M + √(M ^ 2 - Q ^ 2)) < (√6 + 1) * Q ^ 2 ↔
      (18 + 2 * √6) * M ^ 2 < 25 * Q ^ 2 := by
  have hk2 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hk0 : 0 < √6 := Real.sqrt_pos.2 (by norm_num)
  have hS2 : √(M ^ 2 - Q ^ 2) ^ 2 = M ^ 2 - Q ^ 2 := Real.sq_sqrt (by linarith)
  have hS0 : 0 ≤ √(M ^ 2 - Q ^ 2) := Real.sqrt_nonneg _
  generalize √6 = k at hk2 hk0 ⊢
  generalize √(M ^ 2 - Q ^ 2) = S at hS2 hS0 ⊢
  have hk7 : 2 * k < 7 := by nlinarith
  -- `(k + 1) Q² - k M (M + S) = (M - (k + 1) S) (M + S)` using `Q² = M² - S²`.
  have hfac : (k + 1) * Q ^ 2 - k * M * (M + S) = (M - (k + 1) * S) * (M + S) := by
    have hQ2 : Q ^ 2 = M ^ 2 - S ^ 2 := by linarith
    rw [hQ2]
    ring
  have hMS : 0 < M + S := by linarith
  have e : ((k + 1) * S) ^ 2 = (7 + 2 * k) * (M ^ 2 - Q ^ 2) := by
    rw [mul_pow, hS2]
    nlinarith
  have hkS : 0 ≤ (k + 1) * S := mul_nonneg (by linarith) hS0
  constructor
  · intro h
    have h1 : 0 < (M - (k + 1) * S) * (M + S) := by linarith
    have h2 : (k + 1) * S < M := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith [mul_nonneg (sub_nonneg.2 hc) hMS.le]
    have h3 : ((k + 1) * S) ^ 2 < M ^ 2 := by nlinarith
    have h4 : (6 + 2 * k) * M ^ 2 < (7 + 2 * k) * Q ^ 2 := by nlinarith
    have h5 : 0 < 7 - 2 * k := by linarith
    have := mul_lt_mul_of_pos_left h4 h5
    nlinarith
  · intro h
    have h4 : (6 + 2 * k) * M ^ 2 < (7 + 2 * k) * Q ^ 2 := by
      have h5 : 0 < 7 + 2 * k := by linarith
      have := mul_lt_mul_of_pos_left h h5
      nlinarith
    have h3 : ((k + 1) * S) ^ 2 < M ^ 2 := by nlinarith
    have h2 : (k + 1) * S < M := by nlinarith
    have h1 : 0 < (M - (k + 1) * S) * (M + S) := mul_pos (by linarith) hMS
    linarith

/-- **Exact Reissner–Nordström threshold** (`a = 0`, any `β`), polynomial form. For `0 < M` and
`Q² ≤ M²`, `G + β P` is negative at some chart point strictly outside `r₊ = M + √(M² - Q²)` iff
`(18 + 2√6) M² < 25 Q²`. (Equivalently `M r₊ < Q² (1 + 1/√6)`.) -/
theorem knMixedInvariant_spin_zero_exterior_neg_iff' {β M Q : ℝ} (hM : 0 < M)
    (hQ : Q ^ 2 ≤ M ^ 2) :
    (∃ x ∈ knDomain M 0 Q, knOuterHorizon M 0 Q < x 1 ∧ knMixedInvariant β M 0 Q x < 0) ↔
      (18 + 2 * √6) * M ^ 2 < 25 * Q ^ 2 := by
  rw [← rn_threshold_core hM hQ, knOuterHorizon_spin_zero]
  have hk2 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hk0 : 0 < √6 := Real.sqrt_pos.2 (by norm_num)
  have hrpM : M ≤ M + √(M ^ 2 - Q ^ 2) := by linarith [Real.sqrt_nonneg (M ^ 2 - Q ^ 2)]
  have hΔ : ∀ r, M + √(M ^ 2 - Q ^ 2) < r → 0 < knDelta M 0 Q r := fun r hr =>
    knDelta_pos_of_outerHorizon_lt (by rw [knOuterHorizon_spin_zero]; exact hr)
  generalize √6 = k at hk2 hk0 ⊢
  generalize M + √(M ^ 2 - Q ^ 2) = rp at hrpM hΔ ⊢
  have hkM : 0 < k * M := mul_pos hk0 hM
  constructor
  · rintro ⟨x, hx, hr, hneg⟩
    rw [knMixedInvariant_spin_zero_neg_iff β M Q hx] at hneg
    have hkX : k * (M * x 1 - Q ^ 2) < Q ^ 2 := by
      by_contra hc
      rw [not_lt] at hc
      have hQ0 : 0 ≤ Q ^ 2 := sq_nonneg Q
      have h1 : Q ^ 2 * Q ^ 2 ≤ (k * (M * x 1 - Q ^ 2)) * (k * (M * x 1 - Q ^ 2)) :=
        mul_le_mul hc hc hQ0 (hQ0.trans hc)
      have h2 : (k * (M * x 1 - Q ^ 2)) * (k * (M * x 1 - Q ^ 2)) =
          6 * (M * x 1 - Q ^ 2) ^ 2 := by
        rw [← hk2]
        ring
      nlinarith
    have := mul_lt_mul_of_pos_left hr hkM
    nlinarith
  · intro h
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = ((k + 1) * Q ^ 2 - k * M * rp) / (2 * (k * M)) := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by
      rw [hδ]
      exact div_pos (by linarith) (by positivity)
    have hkMδ : k * M * δ = ((k + 1) * Q ^ 2 - k * M * rp) / 2 := by
      rw [hδ]
      field_simp
    have hr0 : 0 < rp + δ := by linarith
    have hupper : k * (M * (rp + δ) - Q ^ 2) < Q ^ 2 := by
      have : k * (M * (rp + δ) - Q ^ 2) = k * M * rp + k * M * δ - k * Q ^ 2 := by ring
      rw [this, hkMδ]
      linarith
    have hlower : -Q ^ 2 < k * (M * (rp + δ) - Q ^ 2) := by
      have h1 : M * M ≤ M * rp := mul_le_mul_of_nonneg_left hrpM hM.le
      have h2 : 0 < M * δ := mul_pos hM hδ0
      have h3 : 0 < M * (rp + δ) - Q ^ 2 := by nlinarith
      have := mul_pos hk0 h3
      nlinarith [sq_nonneg Q]
    have hneg : 6 * (M * (rp + δ) - Q ^ 2) ^ 2 < Q ^ 4 := by
      have hprod := mul_pos (sub_pos.2 hupper) (sub_pos.2 hlower)
      have h2 : (k * (M * (rp + δ) - Q ^ 2)) ^ 2 = 6 * (M * (rp + δ) - Q ^ 2) ^ 2 := by
        rw [mul_pow, hk2]
      nlinarith
    have hmem : (![0, rp + δ, π / 2, 0] : Fin 4 → ℝ) ∈ knDomain M 0 Q := by
      change 0 < kerrSigma 0 (rp + δ) (π / 2) ∧ 0 < knDelta M 0 Q (rp + δ) ∧ sin (π / 2) ≠ 0
      refine ⟨?_, hΔ _ (by linarith), ?_⟩
      · unfold kerrSigma
        have := pow_pos hr0 2
        simpa using this
      · rw [sin_pi_div_two]
        exact one_ne_zero
    refine ⟨_, hmem, ?_, ?_⟩
    · change rp < rp + δ
      linarith
    · rw [knMixedInvariant_spin_zero_neg_iff β M Q hmem]
      exact hneg

/-- **Exact Reissner–Nordström threshold** (`a = 0`, any `β`), ratio form: for `0 < M` and
`Q² ≤ M²`, exterior negativity of `G + β P` iff `(18 + 2√6)/25 < Q²/M²`
(i.e. `|Q|/M > √(18 + 2√6)/5 ≈ 0.95706`). -/
theorem knMixedInvariant_spin_zero_exterior_neg_iff {β M Q : ℝ} (hM : 0 < M)
    (hQ : Q ^ 2 ≤ M ^ 2) :
    (∃ x ∈ knDomain M 0 Q, knOuterHorizon M 0 Q < x 1 ∧ knMixedInvariant β M 0 Q x < 0) ↔
      (18 + 2 * √6) / 25 < Q ^ 2 / M ^ 2 := by
  rw [knMixedInvariant_spin_zero_exterior_neg_iff' hM hQ,
    div_lt_div_iff₀ (by norm_num) (by positivity)]
  constructor <;> intro h <;> linarith

/-! ### 6. Unfolded statements for citation -/

/-- `exists_knMixedInvariant_neg_near_pole` written with `G + β P`. -/
theorem exists_kn_gaussBonnet_add_pontryagin_neg_near_pole {β M a Q θ₀ ε : ℝ} (hM : 0 < M)
    (hε : 0 < ε) (hθ₀ : sin θ₀ = 0)
    (hneg : knMixedPoly β M Q (knOuterHorizon M a Q) (a * cos θ₀) < 0) :
    ∃ x ∈ knDomain M a Q, knOuterHorizon M a Q < x 1 ∧ x 1 < knOuterHorizon M a Q + ε ∧
      |x 2 - θ₀| < ε ∧
      (knMetric M a Q).gaussBonnetDensity x + β * knPontryagin M a Q x < 0 := by
  simp_rw [← knMixedInvariant_def]
  exact exists_knMixedInvariant_neg_near_pole hM hε hθ₀ hneg

/-- `exists_knMixedInvariant_neg_of_north` written with `G + β P`. -/
theorem exists_kn_gaussBonnet_add_pontryagin_neg_of_north {β M a Q : ℝ} (hM : 0 < M)
    (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (hneg : knHorizonPoleH β M a Q (knOuterHorizon M a Q) < 0) :
    ∃ x ∈ knDomain M a Q, knOuterHorizon M a Q < x 1 ∧
      (knMetric M a Q).gaussBonnetDensity x + β * knPontryagin M a Q x < 0 := by
  simp_rw [← knMixedInvariant_def]
  exact exists_knMixedInvariant_neg_of_north hM h hneg

/-- `exists_knMixedInvariant_neg_of_south` written with `G + β P`. -/
theorem exists_kn_gaussBonnet_add_pontryagin_neg_of_south {β M a Q : ℝ} (hM : 0 < M)
    (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (hneg : knHorizonPoleH β M (-a) Q (knOuterHorizon M a Q) < 0) :
    ∃ x ∈ knDomain M a Q, knOuterHorizon M a Q < x 1 ∧
      (knMetric M a Q).gaussBonnetDensity x + β * knPontryagin M a Q x < 0 := by
  simp_rw [← knMixedInvariant_def]
  exact exists_knMixedInvariant_neg_of_south hM h hneg

/-- `exists_knMixedInvariant_neg_of_horizon_criterion` written with `G + β P`. -/
theorem exists_kn_gaussBonnet_add_pontryagin_neg_of_horizon_criterion {β M a Q : ℝ}
    (hM : 0 < M) (h : a ^ 2 + Q ^ 2 ≤ M ^ 2)
    (hc : 6 * ((M * knOuterHorizon M a Q - Q ^ 2 - 2 * a ^ 2) ^ 2 -
          (a * (2 * knOuterHorizon M a Q - M)) ^ 2) - Q ^ 4 <
        12 * |β * (M * knOuterHorizon M a Q - Q ^ 2 - 2 * a ^ 2) *
          (a * (2 * knOuterHorizon M a Q - M))|) :
    ∃ x ∈ knDomain M a Q, knOuterHorizon M a Q < x 1 ∧
      (knMetric M a Q).gaussBonnetDensity x + β * knPontryagin M a Q x < 0 := by
  simp_rw [← knMixedInvariant_def]
  exact exists_knMixedInvariant_neg_of_horizon_criterion hM h hc

/-- `knMixedInvariant_spin_zero_neg_iff` written with `G + β P`. -/
theorem rn_gaussBonnet_add_pontryagin_neg_iff (β M Q : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ knDomain M 0 Q) :
    (knMetric M 0 Q).gaussBonnetDensity x + β * knPontryagin M 0 Q x < 0 ↔
      6 * (M * x 1 - Q ^ 2) ^ 2 < Q ^ 4 := by
  rw [← knMixedInvariant_def]
  exact knMixedInvariant_spin_zero_neg_iff β M Q hx

/-- **Exact Reissner–Nordström threshold** written with `G + β P`, polynomial form. -/
theorem rn_gaussBonnet_add_pontryagin_exterior_neg_iff' {β M Q : ℝ} (hM : 0 < M)
    (hQ : Q ^ 2 ≤ M ^ 2) :
    (∃ x ∈ knDomain M 0 Q, knOuterHorizon M 0 Q < x 1 ∧
        (knMetric M 0 Q).gaussBonnetDensity x + β * knPontryagin M 0 Q x < 0) ↔
      (18 + 2 * √6) * M ^ 2 < 25 * Q ^ 2 := by
  simp_rw [← knMixedInvariant_def]
  exact knMixedInvariant_spin_zero_exterior_neg_iff' hM hQ

/-- **Exact Reissner–Nordström threshold** written with `G + β P`, ratio form:
`(18 + 2√6)/25 < Q²/M²`. -/
theorem rn_gaussBonnet_add_pontryagin_exterior_neg_iff {β M Q : ℝ} (hM : 0 < M)
    (hQ : Q ^ 2 ≤ M ^ 2) :
    (∃ x ∈ knDomain M 0 Q, knOuterHorizon M 0 Q < x 1 ∧
        (knMetric M 0 Q).gaussBonnetDensity x + β * knPontryagin M 0 Q x < 0) ↔
      (18 + 2 * √6) / 25 < Q ^ 2 / M ^ 2 := by
  simp_rw [← knMixedInvariant_def]
  exact knMixedInvariant_spin_zero_exterior_neg_iff hM hQ

end PseudoRiemannian

