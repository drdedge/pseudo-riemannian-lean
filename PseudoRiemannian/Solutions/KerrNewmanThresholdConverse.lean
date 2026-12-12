import PseudoRiemannian.Solutions.KerrNewmanThreshold
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Exterior negativity of `G + β P` on Kerr–Newman: the converse, the exact criterion and the onset location

Conventions as in `KerrNewmanThreshold.lean`: `G = (knMetric M a Q).gaussBonnetDensity x`,
`P = knPontryagin M a Q x` in the Carter-frame orientation (lower `ε₀₁₂₃ = +1`); Boyer–Lindquist
chart `knDomain M a Q = {Σ > 0, Δ > 0, sin θ ≠ 0}`; "exterior" means chart points with
`r > r₊ = knOuterHorizon M a Q`. On the chart `G + β P = N(r, a cos θ) / Σ⁶` with
`N = knMixedPoly β M Q`.

With `A = M r₊ - Q² - 2 a²`, `B = a (2 r₊ - M)` the horizon-pole values are
`h₊ = knHorizonPoleH β M a Q r₊ = 6 (A² - B²) - 12 β A B - Q⁴` and
`h₋ = knHorizonPoleH (-β) M a Q r₊` (`= knHorizonPoleH β M (-a) Q r₊`).

## Main results

* `knMixedPoly_nonneg_of_horizon_poles`: for `0 < M`, `a² + Q² ≤ M²`,
  `¬(Q = 0 ∧ a² = M² ∧ β = 0)` and `h₊, h₋ ≥ 0`: `N(r, y) ≥ 0` for all `r ≥ r₊`, `|y| ≤ |a|`.
* `knMixedInvariant_nonneg_of_horizon_poles` (and `..._of_horizon_criterion`, hypothesis
  `12 |β A B| ≤ 6 (A² - B²) - Q⁴`): `G + β P ≥ 0` at every chart point with `r ≥ r₊`.
* `knMixedInvariant_exterior_neg_iff`: under the same standing hypotheses,
  `(∃ exterior chart point with G + β P < 0) ↔ 6 (A² - B²) - Q⁴ < 12 |β A B|`.
  The direction `←` is `exists_knMixedInvariant_neg_of_horizon_criterion`.
* `knMixedPoly_eq_zero_imp_horizon_pole` / `knMixedPoly_pos_of_horizon_poles` (onset
  location): under the same hypotheses, zeros of `N` on `r ≥ r₊`, `|y| ≤ |a|` occur only at
  `r = r₊`, `|y| = |a|` (at `y = a` if `β a > 0`, at `y = -a` if `β a < 0`); elsewhere `N > 0`.
  `knMixedPoly_eq_zero_iff_of_horizon_poles`: the exact zero set (a pole is a zero iff its pole
  value vanishes).
* `knMixedInvariant_pos_of_horizon_poles_of_lt`: `G + β P > 0` at every chart point with
  `r > r₊` (chart points with `r ≥ r₊` have `r > r₊`; `knMixedInvariant_pos_of_horizon_poles`
  is the same statement with hypothesis `r ≥ r₊`, `a ≠ 0`).
* `kn_gaussBonnet_add_pontryagin_nonneg_of_horizon_poles`,
  `kn_gaussBonnet_add_pontryagin_exterior_neg_iff`,
  `kn_gaussBonnet_add_pontryagin_pos_of_horizon_poles(_of_lt)`: the pole forms, the iff and
  the positivity statements with `G + β P` written out (the criterion form of the
  nonnegativity statement has no unfolded twin).

The exclusion is necessary and exact (not proved in this file): at extremal Kerr with `β = 0`
one has `A² = B²`, so `h₊ = h₋ = 0`, yet `G` is negative outside the horizon
(`kerr_mixedInvariant_exterior_neg_iff`, `|a| / M = 1 > 1/2`). At extremal Kerr with `β ≠ 0`
the criterion `0 < 12 |β| M⁴` holds, so only this one point is excluded. On the rest of the
extremal locus `a² + Q² = M²` the criterion always holds (`A = -a²`, `B = a` for `M = 1`).

## Proof outline (research note E08 §3, trig-light)

Work with general `M > 0`. Put `ζ = r + i y`, `w = M ζ - Q²`, `P = (1 + i β) w² ζ⁴`, so
`N = 48 Re P - 8 Q⁴ Σ²`, and `F = Re P / Σ²`. WLOG `a ≥ 0`, `β ≥ 0`
(`N(β; r, -y) = N(-β; r, y)`, and `a ↦ -a` swaps `h₊` and `h₋`).

0. (`pole_algebra`) `h₊, h₋ ≥ 0` give `M r₊ > Q²`, `A ≥ 0` (since `B ≥ 0`, `A + B ≥ 0` and
   `A² ≥ B²`, `A < 0` would force `A + B = 0`, which with `A < 0` happens only at extremal
   Kerr, where `h₋ ≥ 0` gives `β = 0`: the excluded point), `A² - B² ≥ 0` and
   `A² - B² - 2 β A B ≥ 0`.
1. (`phasor_polar`, `knV_polar`, `knPhase_pole_le`, `knPhase_mono`) For `Re w > 0`, `r > 0`:
   `w = |w| e^{i φ₁}`, `ζ = |ζ| e^{i φ₂}`, `1 + i β = √(1+β²) e^{i γ}` with
   `φ₁ = arctan (M y / (M r - Q²))`, `φ₂ = arctan (y / r)`, `γ = arctan β`; so
   `P = c e^{i α}`, `α = γ + 2 (φ₁ + 2 φ₂)`. At the north pole `w ζ² = Σ₊ (A + i B)`, and
   the sign facts of step 0 force `α₊ ≤ π / 2`. The phase increases in `y ≥ 0` and
   decreases in `r`, so `0 ≤ α ≤ π / 2` on `r ≥ r₊`, `0 ≤ y ≤ a` (`phasor_signs` turns this
   into polynomial sign facts).
2. (`knF_antitoneOn`, `knF_monotoneOn`) `∂_y F = -2 Im(P L) / (Σ³ R)`,
   `∂_r F = 2 Re(P L') / (Σ³ R)` with `R = |w|²`, `L = M w̄ Σ + 2 r R`, `L' = M w̄ Σ - 2 i y R`
   (`phasorDy_identity`, `phasorDr_identity`), so `F` decreases in
   `y ∈ [0, a]` and `F(·, a)` increases on `[r₊, ∞)`.
3. (`core_abs`) `N(r, -y) - N(r, y) = 192 β X Y ≥ 0` for `y ≥ 0`, where `w ζ² = X + i Y`.
4. (`core_upper`) `F(r, y) ≥ F(r, a) ≥ F(r₊, a)` and `48 F(r₊, a) - 8 Q⁴ = 8 h₊ ≥ 0`.
-/

namespace PseudoRiemannian

open Real

/-! ### The phasor `P = (1 + i β) w² ζ⁴` -/

/-- `(1 + i β) w² ζ⁴` with `w = u + i v`, `ζ = r + i y`. -/
private noncomputable def phasor (β u v r y : ℝ) : ℂ :=
  (1 + (β : ℂ) * Complex.I) * ((⟨u, v⟩ : ℂ) ^ 2 * (⟨r, y⟩ : ℂ) ^ 4)

/-- `∂_y` of `phasor` along `w = (M r - Q²) + i M y`. -/
private noncomputable def phasorDy (β M u v r y : ℝ) : ℂ :=
  (1 + (β : ℂ) * Complex.I) * (2 * (⟨u, v⟩ : ℂ) * ((M : ℂ) * Complex.I) * (⟨r, y⟩ : ℂ) ^ 4 +
    (⟨u, v⟩ : ℂ) ^ 2 * (4 * (⟨r, y⟩ : ℂ) ^ 3 * Complex.I))

/-- `∂_r` of `phasor` along `w = (M r - Q²) + i M y`. -/
private noncomputable def phasorDr (β M u v r y : ℝ) : ℂ :=
  (1 + (β : ℂ) * Complex.I) * (2 * (⟨u, v⟩ : ℂ) * (M : ℂ) * (⟨r, y⟩ : ℂ) ^ 4 +
    (⟨u, v⟩ : ℂ) ^ 2 * (4 * (⟨r, y⟩ : ℂ) ^ 3))

private theorem phasorDy_identity (β M u v r y : ℝ) :
    ((phasorDy β M u v r y).re * (r ^ 2 + y ^ 2) - 4 * y * (phasor β u v r y).re) *
        (u ^ 2 + v ^ 2) =
      -2 * (M * (r ^ 2 + y ^ 2) *
          ((phasor β u v r y).im * u - (phasor β u v r y).re * v) +
        2 * r * (u ^ 2 + v ^ 2) * (phasor β u v r y).im) := by
  unfold phasorDy phasor
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

private theorem phasorDr_identity (β M u v r y : ℝ) :
    ((phasorDr β M u v r y).re * (r ^ 2 + y ^ 2) - 4 * r * (phasor β u v r y).re) *
        (u ^ 2 + v ^ 2) =
      2 * (M * (r ^ 2 + y ^ 2) *
          ((phasor β u v r y).re * u + (phasor β u v r y).im * v) +
        2 * y * (u ^ 2 + v ^ 2) * (phasor β u v r y).im) := by
  unfold phasorDr phasor
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- `X`, `Y` with `w ζ² = X + i Y`. -/
private def knX (M Q r y : ℝ) : ℝ := M * r * (r ^ 2 - 3 * y ^ 2) - Q ^ 2 * (r ^ 2 - y ^ 2)

private def knY (M Q r y : ℝ) : ℝ := y * (M * (3 * r ^ 2 - y ^ 2) - 2 * Q ^ 2 * r)

private theorem knV_eq (M Q r y : ℝ) :
    (⟨M * r - Q ^ 2, M * y⟩ : ℂ) * (⟨r, y⟩ : ℂ) ^ 2 = ⟨knX M Q r y, knY M Q r y⟩ := by
  apply Complex.ext <;> simp [knX, knY, pow_two] <;> ring

private theorem phasor_re (β M Q r y : ℝ) :
    (phasor β (M * r - Q ^ 2) (M * y) r y).re =
      knX M Q r y ^ 2 - knY M Q r y ^ 2 - 2 * β * knX M Q r y * knY M Q r y := by
  have h : phasor β (M * r - Q ^ 2) (M * y) r y =
      (1 + (β : ℂ) * Complex.I) * (⟨knX M Q r y, knY M Q r y⟩ : ℂ) ^ 2 := by
    rw [← knV_eq]; unfold phasor; ring
  rw [h]
  simp [pow_two]
  ring

private theorem knMixedPoly_eq_phasor (β M Q r y : ℝ) :
    knMixedPoly β M Q r y =
      48 * (phasor β (M * r - Q ^ 2) (M * y) r y).re - 8 * Q ^ 4 * (r ^ 2 + y ^ 2) ^ 2 := by
  have h : ((M : ℂ) * Complex.mk r y - ((Q ^ 2 : ℝ) : ℂ)) = ⟨M * r - Q ^ 2, M * y⟩ := by
    apply Complex.ext <;>
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im] <;> ring
  unfold knMixedPoly phasor
  rw [h]

/-! ### Step 1: polar forms and the phase -/

private theorem mk_eq_polar {u : ℝ} (v : ℝ) (hu : 0 < u) :
    (⟨u, v⟩ : ℂ) =
      ((√(u ^ 2 + v ^ 2) : ℝ) : ℂ) * Complex.exp ((arctan (v / u) : ℝ) * Complex.I) := by
  have hs : 0 < √(u ^ 2 + v ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h1 : √(1 + (v / u) ^ 2) = √(u ^ 2 + v ^ 2) / u := by
    rw [show 1 + (v / u) ^ 2 = (u ^ 2 + v ^ 2) / u ^ 2 by field_simp,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq hu.le]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, cos_arctan, h1]
    field_simp
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, sin_arctan, h1]
    field_simp

private theorem polar_mul (a b x y : ℝ) :
    ((a : ℂ) * Complex.exp ((x : ℂ) * Complex.I)) * ((b : ℂ) * Complex.exp ((y : ℂ) * Complex.I)) =
      ((a * b : ℝ) : ℂ) * Complex.exp (((x + y : ℝ) : ℂ) * Complex.I) := by
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

private theorem polar_pow (a x : ℝ) (n : ℕ) :
    ((a : ℂ) * Complex.exp ((x : ℂ) * Complex.I)) ^ n =
      ((a ^ n : ℝ) : ℂ) * Complex.exp (((n * x : ℝ) : ℂ) * Complex.I) := by
  rw [mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

private theorem polar_re (a x : ℝ) :
    ((a : ℂ) * Complex.exp ((x : ℂ) * Complex.I)).re = a * cos x := by
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private theorem polar_im (a x : ℝ) :
    ((a : ℂ) * Complex.exp ((x : ℂ) * Complex.I)).im = a * sin x := by
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- Polar form of the phasor: `P = c e^{i α}` with `α = arctan β + 2 φ₁ + 4 φ₂`. -/
private theorem phasor_polar (β M Q r y : ℝ) (hu : 0 < M * r - Q ^ 2) (hr : 0 < r) :
    ∃ c > 0, (phasor β (M * r - Q ^ 2) (M * y) r y).re =
        c * cos (arctan β + (2 * arctan (M * y / (M * r - Q ^ 2)) + 4 * arctan (y / r))) ∧
      (phasor β (M * r - Q ^ 2) (M * y) r y).im =
        c * sin (arctan β + (2 * arctan (M * y / (M * r - Q ^ 2)) + 4 * arctan (y / r))) := by
  have hb : (1 + (β : ℂ) * Complex.I) = ⟨1, β⟩ := by apply Complex.ext <;> simp
  have key : phasor β (M * r - Q ^ 2) (M * y) r y =
      ((√(1 ^ 2 + β ^ 2) * ((√((M * r - Q ^ 2) ^ 2 + (M * y) ^ 2)) ^ 2 *
        (√(r ^ 2 + y ^ 2)) ^ 4) : ℝ) : ℂ) *
        Complex.exp (((arctan β + (2 * arctan (M * y / (M * r - Q ^ 2)) +
          4 * arctan (y / r)) : ℝ) : ℂ) * Complex.I) := by
    unfold phasor
    rw [hb, mk_eq_polar (M * y) hu, mk_eq_polar y hr, mk_eq_polar β one_pos, polar_pow,
      polar_pow, polar_mul, polar_mul, div_one]
    push_cast
    ring_nf
  refine ⟨_, ?_, by rw [key, polar_re], by rw [key, polar_im]⟩
  have h1 : 0 < √(1 ^ 2 + β ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h2 : 0 < √((M * r - Q ^ 2) ^ 2 + (M * y) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h3 : 0 < √(r ^ 2 + y ^ 2) := Real.sqrt_pos.2 (by positivity)
  positivity

/-- Polar form of `w ζ² = X + i Y`: angle `φ₁ + 2 φ₂`. -/
private theorem knV_polar (M Q r y : ℝ) (hu : 0 < M * r - Q ^ 2) (hr : 0 < r) :
    ∃ c > 0, knX M Q r y = c * cos (arctan (M * y / (M * r - Q ^ 2)) + 2 * arctan (y / r)) ∧
      knY M Q r y = c * sin (arctan (M * y / (M * r - Q ^ 2)) + 2 * arctan (y / r)) := by
  have key : (⟨knX M Q r y, knY M Q r y⟩ : ℂ) =
      ((√((M * r - Q ^ 2) ^ 2 + (M * y) ^ 2) * (√(r ^ 2 + y ^ 2)) ^ 2 : ℝ) : ℂ) *
        Complex.exp (((arctan (M * y / (M * r - Q ^ 2)) + 2 * arctan (y / r) : ℝ) : ℂ) *
          Complex.I) := by
    rw [← knV_eq, mk_eq_polar (M * y) hu, mk_eq_polar y hr, polar_pow, polar_mul]
    push_cast
    ring_nf
  refine ⟨_, ?_, by rw [← polar_re, ← key], by rw [← polar_im, ← key]⟩
  have h2 : 0 < √((M * r - Q ^ 2) ^ 2 + (M * y) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h3 : 0 < √(r ^ 2 + y ^ 2) := Real.sqrt_pos.2 (by positivity)
  positivity

/-! ### Step 1 (continued): the phase bound -/

/-- The phase `α = arctan β + 2 (φ₁ + 2 φ₂)` of `P` at `(r, y)`. -/
private noncomputable def knPhase (β M Q r y : ℝ) : ℝ :=
  arctan β + 2 * (arctan (M * y / (M * r - Q ^ 2)) + 2 * arctan (y / r))

private theorem le_pi_div_two_of_cos_nonneg {x : ℝ} (h1 : x < π + π / 2)
    (hc : 0 ≤ cos x) : x ≤ π / 2 := by
  by_contra h
  rw [not_le] at h
  linarith [cos_neg_of_pi_div_two_lt_of_lt h h1]

private theorem phasor_signs {β M Q r y : ℝ} (hβ : 0 ≤ β) (hM : 0 < M)
    (hu : 0 < M * r - Q ^ 2) (hr : 0 < r) (hy : 0 ≤ y) (hα : knPhase β M Q r y ≤ π / 2) :
    0 ≤ (phasor β (M * r - Q ^ 2) (M * y) r y).im ∧
    0 ≤ (phasor β (M * r - Q ^ 2) (M * y) r y).im * (M * r - Q ^ 2) -
        (phasor β (M * r - Q ^ 2) (M * y) r y).re * (M * y) ∧
    0 ≤ (phasor β (M * r - Q ^ 2) (M * y) r y).re * (M * r - Q ^ 2) +
        (phasor β (M * r - Q ^ 2) (M * y) r y).im * (M * y) ∧
    0 ≤ knX M Q r y ∧ 0 ≤ knY M Q r y := by
  obtain ⟨c, hc, hre, him⟩ := phasor_polar β M Q r y hu hr
  obtain ⟨ρ, hρ, hX, hY⟩ := knV_polar M Q r y hu hr
  have hw := mk_eq_polar (M * y) hu
  have hu' := congrArg Complex.re hw
  have hv' := congrArg Complex.im hw
  rw [polar_re] at hu'
  rw [polar_im] at hv'
  change M * r - Q ^ 2 = _ at hu'
  change M * y = _ at hv'
  have hρ₁ : 0 < √((M * r - Q ^ 2) ^ 2 + (M * y) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h1 : 0 ≤ arctan (M * y / (M * r - Q ^ 2)) :=
    arctan_nonneg.2 (div_nonneg (by positivity) hu.le)
  have h2 : 0 ≤ arctan (y / r) := arctan_nonneg.2 (div_nonneg hy hr.le)
  have h3 : 0 ≤ arctan β := arctan_nonneg.2 hβ
  unfold knPhase at hα
  set φ₁ := arctan (M * y / (M * r - Q ^ 2))
  set φ₂ := arctan (y / r)
  set γ := arctan β
  set ρ₁ := √((M * r - Q ^ 2) ^ 2 + (M * y) ^ 2)
  set p := (phasor β (M * r - Q ^ 2) (M * y) r y).re
  set q := (phasor β (M * r - Q ^ 2) (M * y) r y).im
  set u := M * r - Q ^ 2
  set v := M * y
  set α := γ + (2 * φ₁ + 4 * φ₂) with hα_def
  have hpi := pi_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [him]
    exact mul_nonneg hc.le (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  · have hss : sin (α - φ₁) = sin α * cos φ₁ - cos α * sin φ₁ := sin_sub _ _
    have e : q * u - p * v = c * ρ₁ * sin (α - φ₁) := by
      linear_combination u * him + c * sin α * hu' - v * hre - c * cos α * hv' - c * ρ₁ * hss
    rw [e]
    exact mul_nonneg (mul_nonneg hc.le hρ₁.le)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  · have hcs : cos (α - φ₁) = cos α * cos φ₁ + sin α * sin φ₁ := cos_sub _ _
    have e : p * u + q * v = c * ρ₁ * cos (α - φ₁) := by
      linear_combination u * hre + c * cos α * hu' + v * him + c * sin α * hv' - c * ρ₁ * hcs
    rw [e]
    exact mul_nonneg (mul_nonneg hc.le hρ₁.le)
      (cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
  · rw [hX]
    exact mul_nonneg hρ.le (cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
  · rw [hY]
    exact mul_nonneg hρ.le (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

/-- The phase at the north horizon pole is at most `π / 2`. -/
private theorem knPhase_pole_le {β M a Q rp : ℝ} (hβ : 0 ≤ β) (hM : 0 < M) (ha : 0 ≤ a)
    (hrp : 0 < rp) (hΔ : rp ^ 2 + a ^ 2 = 2 * M * rp - Q ^ 2) (hu : 0 < M * rp - Q ^ 2)
    (hA : 0 ≤ M * rp - Q ^ 2 - 2 * a ^ 2)
    (hAB : 0 ≤ (M * rp - Q ^ 2 - 2 * a ^ 2) ^ 2 - (a * (2 * rp - M)) ^ 2)
    (hP : 0 ≤ (M * rp - Q ^ 2 - 2 * a ^ 2) ^ 2 - (a * (2 * rp - M)) ^ 2 -
      2 * β * (M * rp - Q ^ 2 - 2 * a ^ 2) * (a * (2 * rp - M))) :
    knPhase β M Q rp a ≤ π / 2 := by
  have hS : 0 < rp ^ 2 + a ^ 2 := by positivity
  have hXe : knX M Q rp a = (rp ^ 2 + a ^ 2) * (M * rp - Q ^ 2 - 2 * a ^ 2) := by
    unfold knX; linear_combination (2 * a ^ 2) * hΔ
  have hYe : knY M Q rp a = (rp ^ 2 + a ^ 2) * (a * (2 * rp - M)) := by
    unfold knY; linear_combination (-2 * a * rp) * hΔ
  obtain ⟨ρ, hρ, hX, hY⟩ := knV_polar M Q rp a hu hrp
  obtain ⟨c, hc, hre, -⟩ := phasor_polar β M Q rp a hu hrp
  rw [phasor_re, hXe, hYe] at hre
  have h1 : 0 ≤ arctan (M * a / (M * rp - Q ^ 2)) :=
    arctan_nonneg.2 (div_nonneg (by positivity) hu.le)
  have h2 : 0 ≤ arctan (a / rp) := arctan_nonneg.2 (div_nonneg ha hrp.le)
  have h3 : 0 ≤ arctan β := arctan_nonneg.2 hβ
  have h1' := arctan_lt_pi_div_two (M * a / (M * rp - Q ^ 2))
  have h2' := arctan_lt_pi_div_two (a / rp)
  have h3' := arctan_lt_pi_div_two β
  unfold knPhase
  set φ₁ := arctan (M * a / (M * rp - Q ^ 2))
  set φ₂ := arctan (a / rp)
  set γ := arctan β
  set A := M * rp - Q ^ 2 - 2 * a ^ 2
  set B := a * (2 * rp - M)
  set S := rp ^ 2 + a ^ 2
  have hpi := pi_pos
  -- the phase `θ₊ = φ₁ + 2 φ₂` of `w ζ² = Σ₊ (A + i B)` lies in `[0, π/2]`
  have hcos : 0 ≤ cos (φ₁ + 2 * φ₂) := by
    by_contra hneg
    rw [not_le] at hneg
    have : ρ * cos (φ₁ + 2 * φ₂) < 0 := mul_neg_of_pos_of_neg hρ hneg
    rw [← hX, hXe] at this
    linarith [mul_nonneg hS.le hA]
  have hθ : φ₁ + 2 * φ₂ ≤ π / 2 := le_pi_div_two_of_cos_nonneg (by linarith) hcos
  -- `2 θ₊ ∈ [0, π/2]`
  have hcos2 : 0 ≤ cos (2 * (φ₁ + 2 * φ₂)) := by
    have e : ρ ^ 2 * cos (2 * (φ₁ + 2 * φ₂)) = S ^ 2 * (A ^ 2 - B ^ 2) := by
      have e1 : ρ ^ 2 * cos (2 * (φ₁ + 2 * φ₂)) = knX M Q rp a ^ 2 - knY M Q rp a ^ 2 := by
        rw [hX, hY, cos_two_mul]
        linear_combination ρ ^ 2 * sin_sq_add_cos_sq (φ₁ + 2 * φ₂)
      rw [e1, hXe, hYe]
      ring
    by_contra hneg
    rw [not_le] at hneg
    have : ρ ^ 2 * cos (2 * (φ₁ + 2 * φ₂)) < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    rw [e] at this
    linarith [mul_nonneg (sq_nonneg S) hAB]
  have hθ2 : 2 * (φ₁ + 2 * φ₂) ≤ π / 2 :=
    le_pi_div_two_of_cos_nonneg (by linarith) hcos2
  -- `α₊ = γ + 2 θ₊ ∈ [0, π/2]`
  have hcosα : 0 ≤ cos (γ + (2 * φ₁ + 4 * φ₂)) := by
    by_contra hneg
    rw [not_le] at hneg
    have : c * cos (γ + (2 * φ₁ + 4 * φ₂)) < 0 := mul_neg_of_pos_of_neg hc hneg
    rw [← hre] at this
    have e : (S * A) ^ 2 - (S * B) ^ 2 - 2 * β * (S * A) * (S * B) =
        S ^ 2 * (A ^ 2 - B ^ 2 - 2 * β * A * B) := by ring
    rw [e] at this
    linarith [mul_nonneg (sq_nonneg S) hP]
  have := le_pi_div_two_of_cos_nonneg (by linarith) hcosα
  linarith

/-- The phase is nondecreasing in `y ≥ 0` and nonincreasing in `r`. -/
private theorem knPhase_mono {β M Q r y r' y' : ℝ} (hM : 0 < M) (hu' : 0 < M * r' - Q ^ 2)
    (hr' : 0 < r') (hrr : r' ≤ r) (hy : 0 ≤ y) (hyy : y ≤ y') :
    knPhase β M Q r y ≤ knPhase β M Q r' y' := by
  unfold knPhase
  have hMr := mul_le_mul_of_nonneg_left hrr hM.le
  have h1 : M * y / (M * r - Q ^ 2) ≤ M * y' / (M * r' - Q ^ 2) :=
    div_le_div₀ (mul_nonneg hM.le (hy.trans hyy)) (mul_le_mul_of_nonneg_left hyy hM.le) hu'
      (by linarith)
  have h2 : y / r ≤ y' / r' := div_le_div₀ (hy.trans hyy) hyy hr' hrr
  have := arctan_mono h1
  have := arctan_mono h2
  linarith

/-! ### Step 2: derivatives of `F = Re P / Σ²` -/

private theorem hasDerivAt_mk_im (c k t : ℝ) :
    HasDerivAt (fun s : ℝ => (⟨c, k * s⟩ : ℂ)) ((k : ℂ) * Complex.I) t := by
  have e : (fun s : ℝ => (⟨c, k * s⟩ : ℂ)) =
      fun s => (c : ℂ) + ((k * s : ℝ) : ℂ) * Complex.I := by
    funext s; apply Complex.ext <;> simp
  rw [e]
  have h := ((((hasDerivAt_id' t).const_mul k).ofReal_comp).mul_const Complex.I).const_add (c : ℂ)
  convert h using 1
  push_cast; ring

private theorem hasDerivAt_mk_re (k c d t : ℝ) :
    HasDerivAt (fun s : ℝ => (⟨k * s - c, d⟩ : ℂ)) (k : ℂ) t := by
  have e : (fun s : ℝ => (⟨k * s - c, d⟩ : ℂ)) = fun s => ((k * s : ℝ) : ℂ) + (⟨-c, d⟩ : ℂ) := by
    funext s
    apply Complex.ext <;> simp
    ring
  rw [e]
  have h := (((hasDerivAt_id' t).const_mul k).ofReal_comp).add_const (⟨-c, d⟩ : ℂ)
  convert h using 1
  push_cast; ring

private theorem hasDerivAt_phasor_y (β M Q r t : ℝ) :
    HasDerivAt (fun s => phasor β (M * r - Q ^ 2) (M * s) r s)
      (phasorDy β M (M * r - Q ^ 2) (M * t) r t) t := by
  have hw := hasDerivAt_mk_im (M * r - Q ^ 2) M t
  have hz : HasDerivAt (fun s : ℝ => (⟨r, s⟩ : ℂ)) Complex.I t := by
    simpa using hasDerivAt_mk_im r 1 t
  have h := ((hw.pow 2).mul (hz.pow 4)).const_mul (1 + (β : ℂ) * Complex.I)
  unfold phasor phasorDy
  convert h using 1
  norm_num

private theorem hasDerivAt_phasor_r (β M Q a t : ℝ) :
    HasDerivAt (fun s => phasor β (M * s - Q ^ 2) (M * a) s a)
      (phasorDr β M (M * t - Q ^ 2) (M * a) t a) t := by
  have hw := hasDerivAt_mk_re M (Q ^ 2) (M * a) t
  have hz : HasDerivAt (fun s : ℝ => (⟨s, a⟩ : ℂ)) 1 t := by
    simpa using hasDerivAt_mk_re 1 0 a t
  have h := ((hw.pow 2).mul (hz.pow 4)).const_mul (1 + (β : ℂ) * Complex.I)
  unfold phasor phasorDr
  convert h using 1
  norm_num

/-- `F = Re P / Σ²`. -/
private noncomputable def knF (β M Q r y : ℝ) : ℝ :=
  (phasor β (M * r - Q ^ 2) (M * y) r y).re / (r ^ 2 + y ^ 2) ^ 2

private theorem hasDerivAt_knF_y (β M Q r t : ℝ) (h : r ^ 2 + t ^ 2 ≠ 0) :
    HasDerivAt (fun s => knF β M Q r s)
      (((phasorDy β M (M * r - Q ^ 2) (M * t) r t).re * (r ^ 2 + t ^ 2) ^ 2 -
        (phasor β (M * r - Q ^ 2) (M * t) r t).re * (2 * (r ^ 2 + t ^ 2) * (2 * t))) /
        ((r ^ 2 + t ^ 2) ^ 2) ^ 2) t := by
  have hre : HasDerivAt (fun s => (phasor β (M * r - Q ^ 2) (M * s) r s).re)
      (phasorDy β M (M * r - Q ^ 2) (M * t) r t).re t := by
    have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_phasor_y β M Q r t)
    simpa only [Function.comp_def, Complex.reCLM_apply] using this
  have hg : HasDerivAt (fun s => (r ^ 2 + s ^ 2) ^ 2) (2 * (r ^ 2 + t ^ 2) * (2 * t)) t := by
    have := ((hasDerivAt_pow 2 t).const_add (r ^ 2)).pow 2
    convert this using 1
    norm_num
  exact hre.div hg (pow_ne_zero 2 h)

private theorem hasDerivAt_knF_r (β M Q a t : ℝ) (h : t ^ 2 + a ^ 2 ≠ 0) :
    HasDerivAt (fun s => knF β M Q s a)
      (((phasorDr β M (M * t - Q ^ 2) (M * a) t a).re * (t ^ 2 + a ^ 2) ^ 2 -
        (phasor β (M * t - Q ^ 2) (M * a) t a).re * (2 * (t ^ 2 + a ^ 2) * (2 * t))) /
        ((t ^ 2 + a ^ 2) ^ 2) ^ 2) t := by
  have hre : HasDerivAt (fun s => (phasor β (M * s - Q ^ 2) (M * a) s a).re)
      (phasorDr β M (M * t - Q ^ 2) (M * a) t a).re t := by
    have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_phasor_r β M Q a t)
    simpa only [Function.comp_def, Complex.reCLM_apply] using this
  have hg : HasDerivAt (fun s => (s ^ 2 + a ^ 2) ^ 2) (2 * (t ^ 2 + a ^ 2) * (2 * t)) t := by
    have := ((hasDerivAt_pow 2 t).add_const (a ^ 2)).pow 2
    convert this using 1
    norm_num
  exact hre.div hg (pow_ne_zero 2 h)

/-- `y ↦ F(r, y)` is antitone on `[0, a]` when the phase stays in `[0, π/2]`. -/
private theorem knF_antitoneOn {β M Q r a : ℝ} (hβ : 0 ≤ β) (hM : 0 < M)
    (hu : 0 < M * r - Q ^ 2) (hr : 0 < r)
    (hα : ∀ t, 0 ≤ t → t ≤ a → knPhase β M Q r t ≤ π / 2) :
    AntitoneOn (fun t => knF β M Q r t) (Set.Icc 0 a) := by
  have hSig : ∀ t : ℝ, r ^ 2 + t ^ 2 ≠ 0 := fun t => by positivity
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 a)
    (fun t _ => (hasDerivAt_knF_y β M Q r t (hSig t)).continuousAt.continuousWithinAt)
    (fun t _ => (hasDerivAt_knF_y β M Q r t (hSig t)).hasDerivWithinAt) ?_
  intro t ht
  rw [interior_Icc] at ht
  obtain ⟨ht0, hta⟩ := ht
  obtain ⟨hq, hcross, -, -, -⟩ := phasor_signs hβ hM hu hr ht0.le (hα t ht0.le hta.le)
  have hid := phasorDy_identity β M (M * r - Q ^ 2) (M * t) r t
  have hR : 0 < (M * r - Q ^ 2) ^ 2 + (M * t) ^ 2 := by positivity
  have hS : 0 < r ^ 2 + t ^ 2 := by positivity
  have hneg : (phasorDy β M (M * r - Q ^ 2) (M * t) r t).re * (r ^ 2 + t ^ 2) -
      4 * t * (phasor β (M * r - Q ^ 2) (M * t) r t).re ≤ 0 := by
    by_contra hc
    rw [not_le] at hc
    have h1 := mul_pos hc hR
    rw [hid] at h1
    nlinarith [mul_nonneg (mul_nonneg hM.le hS.le) hcross, mul_nonneg (mul_nonneg hr.le hR.le) hq]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hS.le hneg]

/-- `r ↦ F(r, a)` is monotone on `[r₊, ∞)` when the phase stays in `[0, π/2]`. -/
private theorem knF_monotoneOn {β M Q a rp : ℝ} (hβ : 0 ≤ β) (hM : 0 < M)
    (hu : 0 < M * rp - Q ^ 2) (hrp : 0 < rp) (ha : 0 ≤ a)
    (hα : ∀ s, rp < s → knPhase β M Q s a ≤ π / 2) :
    MonotoneOn (fun s => knF β M Q s a) (Set.Ici rp) := by
  have hSig : ∀ s ∈ Set.Ici rp, s ^ 2 + a ^ 2 ≠ 0 := fun s hs => by
    have : 0 < s := lt_of_lt_of_le hrp hs
    positivity
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici rp)
    (fun s hs => (hasDerivAt_knF_r β M Q a s (hSig s hs)).continuousAt.continuousWithinAt)
    (fun s hs => (hasDerivAt_knF_r β M Q a s
      (hSig s (interior_subset hs))).hasDerivWithinAt) ?_
  intro s hs
  rw [interior_Ici] at hs
  have hs' : rp < s := hs
  have hs0 : 0 < s := hrp.trans hs'
  have hus : 0 < M * s - Q ^ 2 := by nlinarith
  obtain ⟨hq, -, hdot, -, -⟩ := phasor_signs hβ hM hus hs0 ha (hα s hs')
  have hid := phasorDr_identity β M (M * s - Q ^ 2) (M * a) s a
  have hR : 0 < (M * s - Q ^ 2) ^ 2 + (M * a) ^ 2 := by positivity
  have hS : 0 < s ^ 2 + a ^ 2 := by positivity
  have hpos : 0 ≤ (phasorDr β M (M * s - Q ^ 2) (M * a) s a).re * (s ^ 2 + a ^ 2) -
      4 * s * (phasor β (M * s - Q ^ 2) (M * a) s a).re := by
    by_contra hc
    rw [not_le] at hc
    have h1 := mul_neg_of_neg_of_pos hc hR
    rw [hid] at h1
    nlinarith [mul_nonneg (mul_nonneg hM.le hS.le) hdot, mul_nonneg (mul_nonneg ha hR.le) hq]
  apply div_nonneg _ (by positivity)
  nlinarith [mul_nonneg hS.le hpos]


/-! ### Step 0: algebraic consequences of `h₊, h₋ ≥ 0` -/

/-- With `a ≥ 0`, `β ≥ 0`, both pole values `≥ 0` and extremal Kerr with `β = 0` excluded:
`M r₊ - Q² > 0`, `A ≥ 0`, `A² - B² ≥ 0` and `A² - B² - 2 β A B ≥ 0`. -/
private theorem pole_algebra {β M a Q rp : ℝ} (hM : 0 < M) (ha : 0 ≤ a) (haM : a ≤ M)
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
  -- `M r₊ > Q²`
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
  -- `A ≥ 0`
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

/-! ### Steps 3–4: assembly -/

/-- Exterior, `0 ≤ y ≤ a`: `N ≥ 0`, given the pole phase bound and `h₊ ≥ 0`. -/
private theorem core_upper {β M a Q rp : ℝ} (hβ : 0 ≤ β) (hM : 0 < M) (ha : 0 ≤ a)
    (hrp : 0 < rp) (hΔ : rp ^ 2 + a ^ 2 = 2 * M * rp - Q ^ 2) (hu : 0 < M * rp - Q ^ 2)
    (hα : knPhase β M Q rp a ≤ π / 2) (hp : 0 ≤ knHorizonPoleH β M a Q rp)
    {r y : ℝ} (hr : rp ≤ r) (hy0 : 0 ≤ y) (hya : y ≤ a) : 0 ≤ knMixedPoly β M Q r y := by
  have hr0 : 0 < r := hrp.trans_le hr
  have hur : 0 < M * r - Q ^ 2 := by nlinarith
  have hαr : ∀ t, 0 ≤ t → t ≤ a → knPhase β M Q r t ≤ π / 2 := fun t h0 h1 =>
    (knPhase_mono hM hu hrp hr h0 h1).trans hα
  have hαs : ∀ s, rp < s → knPhase β M Q s a ≤ π / 2 := fun s hs =>
    (knPhase_mono hM hu hrp hs.le ha le_rfl).trans hα
  have h1 : knF β M Q r a ≤ knF β M Q r y :=
    knF_antitoneOn hβ hM hur hr0 hαr ⟨hy0, hya⟩ ⟨ha, le_rfl⟩ hya
  have h2 : knF β M Q rp a ≤ knF β M Q r a :=
    knF_monotoneOn hβ hM hu hrp ha hαs (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hr) hr
  have hSp : 0 < (rp ^ 2 + a ^ 2) ^ 2 := by positivity
  have hS : 0 < (r ^ 2 + y ^ 2) ^ 2 := by positivity
  have hFp : (phasor β (M * rp - Q ^ 2) (M * a) rp a).re =
      knF β M Q rp a * (rp ^ 2 + a ^ 2) ^ 2 := by
    unfold knF; field_simp
  have hF : (phasor β (M * r - Q ^ 2) (M * y) r y).re =
      knF β M Q r y * (r ^ 2 + y ^ 2) ^ 2 := by
    unfold knF; field_simp
  have hpole := knMixedPoly_horizon_pole β M a Q rp (by unfold knDelta; linarith)
  rw [knMixedPoly_eq_phasor, hFp] at hpole
  have hk : (rp ^ 2 + a ^ 2) ^ 2 *
      (48 * knF β M Q rp a - 8 * Q ^ 4 - 8 * knHorizonPoleH β M a Q rp) = 0 := by
    linear_combination hpole
  have hk' : 48 * knF β M Q rp a - 8 * Q ^ 4 - 8 * knHorizonPoleH β M a Q rp = 0 := by
    rcases mul_eq_zero.1 hk with h | h
    · exact absurd h hSp.ne'
    · exact h
  rw [knMixedPoly_eq_phasor, hF]
  have hK : 0 ≤ 48 * knF β M Q r y - 8 * Q ^ 4 := by linarith
  have e : 48 * (knF β M Q r y * (r ^ 2 + y ^ 2) ^ 2) - 8 * Q ^ 4 * (r ^ 2 + y ^ 2) ^ 2 =
      (r ^ 2 + y ^ 2) ^ 2 * (48 * knF β M Q r y - 8 * Q ^ 4) := by ring
  rw [e]
  exact mul_nonneg hS.le hK

/-- Exterior, `|y| ≤ a`: the southern hemisphere is handled by
`N(r, -y) - N(r, y) = 192 β X Y ≥ 0` for `y ≥ 0`. -/
private theorem core_abs {β M a Q rp : ℝ} (hβ : 0 ≤ β) (hM : 0 < M) (ha : 0 ≤ a)
    (hrp : 0 < rp) (hΔ : rp ^ 2 + a ^ 2 = 2 * M * rp - Q ^ 2) (hu : 0 < M * rp - Q ^ 2)
    (hα : knPhase β M Q rp a ≤ π / 2) (hp : 0 ≤ knHorizonPoleH β M a Q rp)
    {r y : ℝ} (hr : rp ≤ r) (hy : |y| ≤ a) : 0 ≤ knMixedPoly β M Q r y := by
  rcases le_total 0 y with hy0 | hy0
  · exact core_upper hβ hM ha hrp hΔ hu hα hp hr hy0 ((le_abs_self y).trans hy)
  · have hy' : 0 ≤ -y := neg_nonneg.2 hy0
    have hya : -y ≤ a := by rwa [abs_of_nonpos hy0] at hy
    have h0 := core_upper hβ hM ha hrp hΔ hu hα hp hr hy' hya
    have hr0 : 0 < r := hrp.trans_le hr
    have hur : 0 < M * r - Q ^ 2 := by nlinarith
    obtain ⟨-, -, -, hX, hY⟩ :=
      phasor_signs hβ hM hur hr0 hy' ((knPhase_mono hM hu hrp hr hy' hya).trans hα)
    have e : knMixedPoly β M Q r y =
        knMixedPoly β M Q r (-y) + 192 * β * knX M Q r (-y) * knY M Q r (-y) := by
      rw [knMixedPoly_eq, knMixedPoly_eq]
      unfold knX knY
      ring
    rw [e]
    have := mul_nonneg (mul_nonneg hβ hX) hY
    linarith

/-- The polynomial core for `a ≥ 0`, `β ≥ 0`. -/
private theorem core_nonneg_pos {β M a Q : ℝ} (hβ : 0 ≤ β) (hM : 0 < M) (ha : 0 ≤ a)
    (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (hex : ¬(Q = 0 ∧ a ^ 2 = M ^ 2 ∧ β = 0))
    (hp : 0 ≤ knHorizonPoleH β M a Q (knOuterHorizon M a Q))
    (hm : 0 ≤ knHorizonPoleH (-β) M a Q (knOuterHorizon M a Q))
    {r y : ℝ} (hr : knOuterHorizon M a Q ≤ r) (hy : |y| ≤ a) :
    0 ≤ knMixedPoly β M Q r y := by
  have hrpM : M ≤ knOuterHorizon M a Q := le_knOuterHorizon M a Q
  have hΔ := knOuterHorizon_sq_add_sq h
  have haM : a ≤ M := by nlinarith [sq_nonneg Q]
  obtain ⟨hu, hA, hAB, hP⟩ := pole_algebra hM ha haM hrpM hΔ hβ hex hp hm
  have hα := knPhase_pole_le hβ hM ha (by linarith) hΔ hu hA hAB hP
  exact core_abs hβ hM ha (by linarith) hΔ hu hα hp hr hy

/-- The polynomial core for `a ≥ 0` and any `β` (via `N(β; r, y) = N(-β; r, -y)`). -/
private theorem core_nonneg_spin {β M a Q : ℝ} (hM : 0 < M) (ha : 0 ≤ a)
    (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (hex : ¬(Q = 0 ∧ a ^ 2 = M ^ 2 ∧ β = 0))
    (hp : 0 ≤ knHorizonPoleH β M a Q (knOuterHorizon M a Q))
    (hm : 0 ≤ knHorizonPoleH (-β) M a Q (knOuterHorizon M a Q))
    {r y : ℝ} (hr : knOuterHorizon M a Q ≤ r) (hy : |y| ≤ a) :
    0 ≤ knMixedPoly β M Q r y := by
  rcases le_total 0 β with hβ | hβ
  · exact core_nonneg_pos hβ hM ha h hex hp hm hr hy
  · have e : knMixedPoly β M Q r y = knMixedPoly (-β) M Q r (-y) := by
      rw [knMixedPoly_eq, knMixedPoly_eq]; ring
    rw [e]
    refine core_nonneg_pos (neg_nonneg.2 hβ) hM ha h ?_ hm ?_ hr (by rwa [abs_neg])
    · rintro ⟨h1, h2, h3⟩
      exact hex ⟨h1, h2, neg_eq_zero.1 h3⟩
    · rwa [neg_neg]

/-! ### Public statements -/

/-- **Polynomial core of the converse.** Let `0 < M`, `a² + Q² ≤ M²`, exclude extremal Kerr
with `β = 0` (`Q = 0`, `a² = M²`, `β = 0`), and assume both horizon-pole values are
nonnegative: `h₊ = knHorizonPoleH β M a Q r₊ ≥ 0` and
`h₋ = knHorizonPoleH (-β) M a Q r₊ ≥ 0`. Then `knMixedPoly β M Q r y ≥ 0` for all `r ≥ r₊`
and `|y| ≤ |a|`. -/
theorem knMixedPoly_nonneg_of_horizon_poles {β M a Q : ℝ} (hM : 0 < M)
    (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (hex : ¬(Q = 0 ∧ a ^ 2 = M ^ 2 ∧ β = 0))
    (hp : 0 ≤ knHorizonPoleH β M a Q (knOuterHorizon M a Q))
    (hm : 0 ≤ knHorizonPoleH (-β) M a Q (knOuterHorizon M a Q))
    {r y : ℝ} (hr : knOuterHorizon M a Q ≤ r) (hy : |y| ≤ |a|) :
    0 ≤ knMixedPoly β M Q r y := by
  rcases le_total 0 a with ha | ha
  · exact core_nonneg_spin hM ha h hex hp hm hr (by rwa [abs_of_nonneg ha] at hy)
  · have hrp : knOuterHorizon M (-a) Q = knOuterHorizon M a Q := by
      unfold knOuterHorizon; rw [neg_sq]
    refine core_nonneg_spin (a := -a) hM (neg_nonneg.2 ha) (by rwa [neg_sq]) (by rwa [neg_sq])
      ?_ ?_ (by rwa [hrp]) (by rwa [abs_of_nonpos ha] at hy)
    · rw [hrp, knHorizonPoleH_neg_spin]
      exact hm
    · rw [hrp, knHorizonPoleH_neg_spin, neg_neg]
      exact hp

/-- **Converse (T1).** Under the hypotheses of `knMixedPoly_nonneg_of_horizon_poles`,
`G + β P ≥ 0` at every chart point with `r ≥ r₊`. -/
theorem knMixedInvariant_nonneg_of_horizon_poles {β M a Q : ℝ} (hM : 0 < M)
    (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (hex : ¬(Q = 0 ∧ a ^ 2 = M ^ 2 ∧ β = 0))
    (hp : 0 ≤ knHorizonPoleH β M a Q (knOuterHorizon M a Q))
    (hm : 0 ≤ knHorizonPoleH (-β) M a Q (knOuterHorizon M a Q))
    {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) (hr : knOuterHorizon M a Q ≤ x 1) :
    0 ≤ knMixedInvariant β M a Q x := by
  rw [knMixedInvariant_eq_poly β M a Q hx]
  have hy : |a * cos (x 2)| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg a) (abs_cos_le_one _)
  exact div_nonneg (knMixedPoly_nonneg_of_horizon_poles hM h hex hp hm hr hy)
    (pow_nonneg (le_of_lt hx.1) 6)

/-- **Converse (T1), criterion form.** If `12 |β A B| ≤ 6 (A² - B²) - Q⁴` (with
`A = M r₊ - Q² - 2 a²`, `B = a (2 r₊ - M)`), then `G + β P ≥ 0` at every chart point with
`r ≥ r₊` (extremal Kerr with `β = 0` excluded). -/
theorem knMixedInvariant_nonneg_of_horizon_criterion {β M a Q : ℝ} (hM : 0 < M)
    (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (hex : ¬(Q = 0 ∧ a ^ 2 = M ^ 2 ∧ β = 0))
    (hc : 12 * |β * (M * knOuterHorizon M a Q - Q ^ 2 - 2 * a ^ 2) *
          (a * (2 * knOuterHorizon M a Q - M))| ≤
        6 * ((M * knOuterHorizon M a Q - Q ^ 2 - 2 * a ^ 2) ^ 2 -
          (a * (2 * knOuterHorizon M a Q - M)) ^ 2) - Q ^ 4)
    {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) (hr : knOuterHorizon M a Q ≤ x 1) :
    0 ≤ knMixedInvariant β M a Q x := by
  have hmin := min_knHorizonPoleH β M a Q (knOuterHorizon M a Q)
  have h0 : 0 ≤ min (knHorizonPoleH β M a Q (knOuterHorizon M a Q))
      (knHorizonPoleH β M (-a) Q (knOuterHorizon M a Q)) := by
    rw [hmin]
    linarith
  rw [knHorizonPoleH_neg_spin] at h0
  exact knMixedInvariant_nonneg_of_horizon_poles hM h hex (le_min_iff.1 h0).1
    (le_min_iff.1 h0).2 hx hr

/-- **Exact exterior criterion (T2).** For `0 < M`, `a² + Q² ≤ M²`, extremal Kerr with
`β = 0` excluded, and `A = M r₊ - Q² - 2 a²`, `B = a (2 r₊ - M)`:
`G + β P < 0` at some chart point (`x ∈ knDomain M a Q`, so off the axis) with `r > r₊` iff
`6 (A² - B²) - Q⁴ < 12 |β A B|`. The exclusion cannot be dropped: at `Q = 0`, `a² = M²`,
`β = 0` the right side is `0 < 0` while the left side is true. -/
theorem knMixedInvariant_exterior_neg_iff {β M a Q : ℝ} (hM : 0 < M)
    (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (hex : ¬(Q = 0 ∧ a ^ 2 = M ^ 2 ∧ β = 0)) :
    (∃ x ∈ knDomain M a Q, knOuterHorizon M a Q < x 1 ∧ knMixedInvariant β M a Q x < 0) ↔
      6 * ((M * knOuterHorizon M a Q - Q ^ 2 - 2 * a ^ 2) ^ 2 -
          (a * (2 * knOuterHorizon M a Q - M)) ^ 2) - Q ^ 4 <
        12 * |β * (M * knOuterHorizon M a Q - Q ^ 2 - 2 * a ^ 2) *
          (a * (2 * knOuterHorizon M a Q - M))| := by
  constructor
  · rintro ⟨x, hx, hr, hneg⟩
    by_contra hc
    rw [not_lt] at hc
    have := knMixedInvariant_nonneg_of_horizon_criterion hM h hex hc hx hr.le
    linarith
  · exact exists_knMixedInvariant_neg_of_horizon_criterion hM h

/-! ### Unfolded statements for citation -/

/-- `knMixedInvariant_nonneg_of_horizon_poles` written with `G + β P`. -/
theorem kn_gaussBonnet_add_pontryagin_nonneg_of_horizon_poles {β M a Q : ℝ} (hM : 0 < M)
    (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (hex : ¬(Q = 0 ∧ a ^ 2 = M ^ 2 ∧ β = 0))
    (hp : 0 ≤ knHorizonPoleH β M a Q (knOuterHorizon M a Q))
    (hm : 0 ≤ knHorizonPoleH (-β) M a Q (knOuterHorizon M a Q))
    {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) (hr : knOuterHorizon M a Q ≤ x 1) :
    0 ≤ (knMetric M a Q).gaussBonnetDensity x + β * knPontryagin M a Q x := by
  simp_rw [← knMixedInvariant_def]
  exact knMixedInvariant_nonneg_of_horizon_poles hM h hex hp hm hx hr

/-- `knMixedInvariant_exterior_neg_iff` written with `G + β P`. -/
theorem kn_gaussBonnet_add_pontryagin_exterior_neg_iff {β M a Q : ℝ} (hM : 0 < M)
    (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (hex : ¬(Q = 0 ∧ a ^ 2 = M ^ 2 ∧ β = 0)) :
    (∃ x ∈ knDomain M a Q, knOuterHorizon M a Q < x 1 ∧
        (knMetric M a Q).gaussBonnetDensity x + β * knPontryagin M a Q x < 0) ↔
      6 * ((M * knOuterHorizon M a Q - Q ^ 2 - 2 * a ^ 2) ^ 2 -
          (a * (2 * knOuterHorizon M a Q - M)) ^ 2) - Q ^ 4 <
        12 * |β * (M * knOuterHorizon M a Q - Q ^ 2 - 2 * a ^ 2) *
          (a * (2 * knOuterHorizon M a Q - M))| := by
  simp_rw [← knMixedInvariant_def]
  exact knMixedInvariant_exterior_neg_iff hM h hex

/-! ### Onset location: zeros on the closed exterior lie at the horizon poles

Strict versions of steps 2–4. For `0 < y` the phase satisfies `0 < α ≤ π / 2`, so `Im P > 0`;
this makes `∂_y F < 0` on `(0, a)` and, for `a > 0`, `∂_r F(·, a) > 0` on `(r₊, ∞)` (for
`a = 0`, `Re P = X² > 0` does the job). In the southern hemisphere the defect
`192 β X Y` is strictly positive at the pole when `β > 0`, `a > 0`, because `Y₊ = Σ₊ B > 0`
and `X₊ = Σ₊ A` with `A ≠ 0` (else `h₊ = -6 B² - Q⁴ < 0`). -/

/-- For `y > 0` (and phase at most `π / 2`) the phasor has `Im P > 0`. -/
private theorem phasor_im_pos {β M Q r y : ℝ} (hβ : 0 ≤ β) (hM : 0 < M)
    (hu : 0 < M * r - Q ^ 2) (hr : 0 < r) (hy : 0 < y) (hα : knPhase β M Q r y ≤ π / 2) :
    0 < (phasor β (M * r - Q ^ 2) (M * y) r y).im := by
  obtain ⟨c, hc, -, him⟩ := phasor_polar β M Q r y hu hr
  rw [him]
  have h1 : 0 ≤ arctan (M * y / (M * r - Q ^ 2)) :=
    arctan_nonneg.2 (div_nonneg (by positivity) hu.le)
  have h2 : 0 < arctan (y / r) := arctan_pos.2 (div_pos hy hr)
  have h3 : 0 ≤ arctan β := arctan_nonneg.2 hβ
  unfold knPhase at hα
  have hpi := pi_pos
  exact mul_pos hc (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

/-- Strict form of `knF_antitoneOn`. -/
private theorem knF_strictAntiOn {β M Q r a : ℝ} (hβ : 0 ≤ β) (hM : 0 < M)
    (hu : 0 < M * r - Q ^ 2) (hr : 0 < r)
    (hα : ∀ t, 0 ≤ t → t ≤ a → knPhase β M Q r t ≤ π / 2) :
    StrictAntiOn (fun t => knF β M Q r t) (Set.Icc 0 a) := by
  have hSig : ∀ t : ℝ, r ^ 2 + t ^ 2 ≠ 0 := fun t => by positivity
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 a)
    (fun t _ => (hasDerivAt_knF_y β M Q r t (hSig t)).continuousAt.continuousWithinAt)
    (fun t _ => (hasDerivAt_knF_y β M Q r t (hSig t)).hasDerivWithinAt) ?_
  intro t ht
  rw [interior_Icc] at ht
  obtain ⟨ht0, hta⟩ := ht
  obtain ⟨-, hcross, -, -, -⟩ := phasor_signs hβ hM hu hr ht0.le (hα t ht0.le hta.le)
  have hq := phasor_im_pos hβ hM hu hr ht0 (hα t ht0.le hta.le)
  have hid := phasorDy_identity β M (M * r - Q ^ 2) (M * t) r t
  have hR : 0 < (M * r - Q ^ 2) ^ 2 + (M * t) ^ 2 := by positivity
  have hS : 0 < r ^ 2 + t ^ 2 := by positivity
  have hneg : (phasorDy β M (M * r - Q ^ 2) (M * t) r t).re * (r ^ 2 + t ^ 2) -
      4 * t * (phasor β (M * r - Q ^ 2) (M * t) r t).re < 0 := by
    by_contra hc
    rw [not_lt] at hc
    have h1 := mul_nonneg hc hR.le
    rw [hid] at h1
    nlinarith [mul_nonneg (mul_nonneg hM.le hS.le) hcross, mul_pos (mul_pos hr hR) hq]
  apply div_neg_of_neg_of_pos _ (by positivity)
  nlinarith [mul_neg_of_pos_of_neg hS hneg]

/-- Strict form of `knF_monotoneOn`. -/
private theorem knF_strictMonoOn {β M Q a rp : ℝ} (hβ : 0 ≤ β) (hM : 0 < M)
    (hu : 0 < M * rp - Q ^ 2) (hrp : 0 < rp) (ha : 0 ≤ a)
    (hα : ∀ s, rp < s → knPhase β M Q s a ≤ π / 2) :
    StrictMonoOn (fun s => knF β M Q s a) (Set.Ici rp) := by
  have hSig : ∀ s ∈ Set.Ici rp, s ^ 2 + a ^ 2 ≠ 0 := fun s hs => by
    have : 0 < s := lt_of_lt_of_le hrp hs
    positivity
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici rp)
    (fun s hs => (hasDerivAt_knF_r β M Q a s (hSig s hs)).continuousAt.continuousWithinAt)
    (fun s hs => (hasDerivAt_knF_r β M Q a s
      (hSig s (interior_subset hs))).hasDerivWithinAt) ?_
  intro s hs
  rw [interior_Ici] at hs
  have hs' : rp < s := hs
  have hs0 : 0 < s := hrp.trans hs'
  have hus : 0 < M * s - Q ^ 2 := by nlinarith
  obtain ⟨hq, -, hdot, -, -⟩ := phasor_signs hβ hM hus hs0 ha (hα s hs')
  have hid := phasorDr_identity β M (M * s - Q ^ 2) (M * a) s a
  have hR : 0 < (M * s - Q ^ 2) ^ 2 + (M * a) ^ 2 := by positivity
  have hS : 0 < s ^ 2 + a ^ 2 := by positivity
  have hstrict : 0 < M * (s ^ 2 + a ^ 2) *
      ((phasor β (M * s - Q ^ 2) (M * a) s a).re * (M * s - Q ^ 2) +
        (phasor β (M * s - Q ^ 2) (M * a) s a).im * (M * a)) +
      2 * a * ((M * s - Q ^ 2) ^ 2 + (M * a) ^ 2) * (phasor β (M * s - Q ^ 2) (M * a) s a).im := by
    rcases ha.lt_or_eq with ha0 | ha0
    · have hq' := phasor_im_pos hβ hM hus hs0 ha0 (hα s hs')
      nlinarith [mul_nonneg (mul_nonneg hM.le hS.le) hdot, mul_pos (mul_pos ha0 hR) hq']
    · subst ha0
      have hY0 : knY M Q s 0 = 0 := by unfold knY; ring
      have hX0 : knX M Q s 0 = s ^ 2 * (M * s - Q ^ 2) := by unfold knX; ring
      have hp : 0 < (phasor β (M * s - Q ^ 2) (M * 0) s 0).re := by
        rw [phasor_re, hY0, hX0]
        have : 0 < s ^ 2 * (M * s - Q ^ 2) := by positivity
        nlinarith
      have : 0 < M * (s ^ 2 + 0 ^ 2) *
          ((phasor β (M * s - Q ^ 2) (M * 0) s 0).re * (M * s - Q ^ 2)) := by positivity
      nlinarith
  have hpos : 0 < (phasorDr β M (M * s - Q ^ 2) (M * a) s a).re * (s ^ 2 + a ^ 2) -
      4 * s * (phasor β (M * s - Q ^ 2) (M * a) s a).re := by
    by_contra hc
    rw [not_lt] at hc
    have h1 := mul_nonpos_of_nonpos_of_nonneg hc hR.le
    rw [hid] at h1
    linarith
  apply div_pos _ (by positivity)
  nlinarith [mul_pos hS hpos]

/-- Strict form of `core_upper`: a zero with `r ≥ r₊`, `0 ≤ y ≤ a` sits at `(r₊, a)`. -/
private theorem core_upper_eq {β M a Q rp : ℝ} (hβ : 0 ≤ β) (hM : 0 < M) (ha : 0 ≤ a)
    (hrp : 0 < rp) (hΔ : rp ^ 2 + a ^ 2 = 2 * M * rp - Q ^ 2) (hu : 0 < M * rp - Q ^ 2)
    (hα : knPhase β M Q rp a ≤ π / 2) (hp : 0 ≤ knHorizonPoleH β M a Q rp)
    {r y : ℝ} (hr : rp ≤ r) (hy0 : 0 ≤ y) (hya : y ≤ a) (h0 : knMixedPoly β M Q r y = 0) :
    r = rp ∧ y = a := by
  have hr0 : 0 < r := hrp.trans_le hr
  have hur : 0 < M * r - Q ^ 2 := by nlinarith
  have hαr : ∀ t, 0 ≤ t → t ≤ a → knPhase β M Q r t ≤ π / 2 := fun t h0 h1 =>
    (knPhase_mono hM hu hrp hr h0 h1).trans hα
  have hαs : ∀ s, rp < s → knPhase β M Q s a ≤ π / 2 := fun s hs =>
    (knPhase_mono hM hu hrp hs.le ha le_rfl).trans hα
  have h1 : knF β M Q r a ≤ knF β M Q r y :=
    knF_antitoneOn hβ hM hur hr0 hαr ⟨hy0, hya⟩ ⟨ha, le_rfl⟩ hya
  have h2 : knF β M Q rp a ≤ knF β M Q r a :=
    knF_monotoneOn hβ hM hu hrp ha hαs (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hr) hr
  have hSp : 0 < (rp ^ 2 + a ^ 2) ^ 2 := by positivity
  have hS : 0 < (r ^ 2 + y ^ 2) ^ 2 := by positivity
  have hFp : (phasor β (M * rp - Q ^ 2) (M * a) rp a).re =
      knF β M Q rp a * (rp ^ 2 + a ^ 2) ^ 2 := by
    unfold knF; field_simp
  have hF : (phasor β (M * r - Q ^ 2) (M * y) r y).re =
      knF β M Q r y * (r ^ 2 + y ^ 2) ^ 2 := by
    unfold knF; field_simp
  have hpole := knMixedPoly_horizon_pole β M a Q rp (by unfold knDelta; linarith)
  rw [knMixedPoly_eq_phasor, hFp] at hpole
  have hk : (rp ^ 2 + a ^ 2) ^ 2 *
      (48 * knF β M Q rp a - 8 * Q ^ 4 - 8 * knHorizonPoleH β M a Q rp) = 0 := by
    linear_combination hpole
  have hk' : 48 * knF β M Q rp a - 8 * Q ^ 4 - 8 * knHorizonPoleH β M a Q rp = 0 := by
    rcases mul_eq_zero.1 hk with h | h
    · exact absurd h hSp.ne'
    · exact h
  rw [knMixedPoly_eq_phasor, hF] at h0
  have hK0 : (r ^ 2 + y ^ 2) ^ 2 * (48 * knF β M Q r y - 8 * Q ^ 4) = 0 := by
    linear_combination h0
  have hK : 48 * knF β M Q r y - 8 * Q ^ 4 = 0 := by
    rcases mul_eq_zero.1 hK0 with h | h
    · exact absurd h hS.ne'
    · exact h
  constructor
  · by_contra hne
    have hlt : rp < r := lt_of_le_of_ne hr (Ne.symm hne)
    have h2s : knF β M Q rp a < knF β M Q r a :=
      knF_strictMonoOn hβ hM hu hrp ha hαs (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hr) hlt
    linarith
  · by_contra hne
    have hlt : y < a := lt_of_le_of_ne hya hne
    have h1s : knF β M Q r a < knF β M Q r y :=
      knF_strictAntiOn hβ hM hur hr0 hαr ⟨hy0, hya⟩ ⟨ha, le_rfl⟩ hlt
    linarith

/-- Strict form of `core_abs`: a zero with `r ≥ r₊`, `|y| ≤ a` has `r = r₊`, `|y| = a`, and
`y = a` when `β > 0`. -/
private theorem core_abs_eq {β M a Q rp : ℝ} (hβ : 0 ≤ β) (hM : 0 < M) (ha : 0 ≤ a)
    (hrpM : M ≤ rp) (hΔ : rp ^ 2 + a ^ 2 = 2 * M * rp - Q ^ 2) (hu : 0 < M * rp - Q ^ 2)
    (hα : knPhase β M Q rp a ≤ π / 2) (hp : 0 ≤ knHorizonPoleH β M a Q rp)
    {r y : ℝ} (hr : rp ≤ r) (hy : |y| ≤ a) (h0 : knMixedPoly β M Q r y = 0) :
    r = rp ∧ |y| = a ∧ (0 < β → y = a) := by
  have hrp : 0 < rp := by linarith
  rcases le_total 0 y with hy0 | hy0
  · obtain ⟨h1, h2⟩ :=
      core_upper_eq hβ hM ha hrp hΔ hu hα hp hr hy0 ((le_abs_self y).trans hy) h0
    exact ⟨h1, by rw [abs_of_nonneg hy0, h2], fun _ => h2⟩
  · have hy' : 0 ≤ -y := neg_nonneg.2 hy0
    have hya : -y ≤ a := by rwa [abs_of_nonpos hy0] at hy
    have hN := core_upper hβ hM ha hrp hΔ hu hα hp hr hy' hya
    have hr0 : 0 < r := hrp.trans_le hr
    have hur : 0 < M * r - Q ^ 2 := by nlinarith
    obtain ⟨-, -, -, hX, hY⟩ :=
      phasor_signs hβ hM hur hr0 hy' ((knPhase_mono hM hu hrp hr hy' hya).trans hα)
    have e : knMixedPoly β M Q r y =
        knMixedPoly β M Q r (-y) + 192 * β * knX M Q r (-y) * knY M Q r (-y) := by
      rw [knMixedPoly_eq, knMixedPoly_eq]
      unfold knX knY
      ring
    have hXY := mul_nonneg (mul_nonneg hβ hX) hY
    have hN0 : knMixedPoly β M Q r (-y) = 0 := by linarith
    have hXY0 : β * knX M Q r (-y) * knY M Q r (-y) = 0 := by linarith
    obtain ⟨h1, h2⟩ := core_upper_eq hβ hM ha hrp hΔ hu hα hp hr hy' hya hN0
    refine ⟨h1, by rw [abs_of_nonpos hy0, h2], fun hβ0 => ?_⟩
    rcases ha.lt_or_eq with ha0 | ha0
    · exfalso
      rw [h1, h2] at hXY0
      have hS : 0 < rp ^ 2 + a ^ 2 := by positivity
      have hXe : knX M Q rp a = (rp ^ 2 + a ^ 2) * (M * rp - Q ^ 2 - 2 * a ^ 2) := by
        unfold knX; linear_combination (2 * a ^ 2) * hΔ
      have hYe : knY M Q rp a = (rp ^ 2 + a ^ 2) * (a * (2 * rp - M)) := by
        unfold knY; linear_combination (-2 * a * rp) * hΔ
      rw [hXe, hYe] at hXY0
      have hB : 0 < a * (2 * rp - M) := mul_pos ha0 (by linarith)
      have hA : M * rp - Q ^ 2 - 2 * a ^ 2 = 0 := by
        rcases mul_eq_zero.1 hXY0 with h | h
        · rcases mul_eq_zero.1 h with h | h
          · exact absurd h hβ0.ne'
          · rcases mul_eq_zero.1 h with h | h
            · exact absurd h hS.ne'
            · exact h
        · exfalso
          rcases mul_eq_zero.1 h with h | h
          · exact hS.ne' h
          · exact hB.ne' h
      have ep : knHorizonPoleH β M a Q rp =
          6 * ((M * rp - Q ^ 2 - 2 * a ^ 2) ^ 2 - (a * (2 * rp - M)) ^ 2 -
            2 * β * (M * rp - Q ^ 2 - 2 * a ^ 2) * (a * (2 * rp - M))) - Q ^ 4 := by
        unfold knHorizonPoleH; ring
      rw [ep, hA] at hp
      nlinarith [mul_pos hB hB, pow_two_nonneg (Q ^ 2)]
    · linarith

/-- Strict polynomial core for `a ≥ 0`, `β ≥ 0`. -/
private theorem core_eq_pos {β M a Q : ℝ} (hβ : 0 ≤ β) (hM : 0 < M) (ha : 0 ≤ a)
    (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (hex : ¬(Q = 0 ∧ a ^ 2 = M ^ 2 ∧ β = 0))
    (hp : 0 ≤ knHorizonPoleH β M a Q (knOuterHorizon M a Q))
    (hm : 0 ≤ knHorizonPoleH (-β) M a Q (knOuterHorizon M a Q))
    {r y : ℝ} (hr : knOuterHorizon M a Q ≤ r) (hy : |y| ≤ a)
    (h0 : knMixedPoly β M Q r y = 0) :
    r = knOuterHorizon M a Q ∧ |y| = a ∧ (0 < β → y = a) := by
  have hrpM : M ≤ knOuterHorizon M a Q := le_knOuterHorizon M a Q
  have hΔ := knOuterHorizon_sq_add_sq h
  have haM : a ≤ M := by nlinarith [sq_nonneg Q]
  obtain ⟨hu, hA, hAB, hP⟩ := pole_algebra hM ha haM hrpM hΔ hβ hex hp hm
  have hα := knPhase_pole_le hβ hM ha (by linarith) hΔ hu hA hAB hP
  exact core_abs_eq hβ hM ha hrpM hΔ hu hα hp hr hy h0

/-- Strict polynomial core for `a ≥ 0` and any `β`. -/
private theorem core_eq_spin {β M a Q : ℝ} (hM : 0 < M) (ha : 0 ≤ a)
    (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (hex : ¬(Q = 0 ∧ a ^ 2 = M ^ 2 ∧ β = 0))
    (hp : 0 ≤ knHorizonPoleH β M a Q (knOuterHorizon M a Q))
    (hm : 0 ≤ knHorizonPoleH (-β) M a Q (knOuterHorizon M a Q))
    {r y : ℝ} (hr : knOuterHorizon M a Q ≤ r) (hy : |y| ≤ a)
    (h0 : knMixedPoly β M Q r y = 0) :
    r = knOuterHorizon M a Q ∧ |y| = a ∧ (0 < β → y = a) ∧ (β < 0 → y = -a) := by
  rcases le_total 0 β with hβ | hβ
  · obtain ⟨h1, h2, h3⟩ := core_eq_pos hβ hM ha h hex hp hm hr hy h0
    exact ⟨h1, h2, h3, fun hneg => absurd hβ (not_le.2 hneg)⟩
  · have e : knMixedPoly β M Q r y = knMixedPoly (-β) M Q r (-y) := by
      rw [knMixedPoly_eq, knMixedPoly_eq]; ring
    rw [e] at h0
    have hex' : ¬(Q = 0 ∧ a ^ 2 = M ^ 2 ∧ -β = 0) := by
      rintro ⟨h1, h2, h3⟩
      exact hex ⟨h1, h2, neg_eq_zero.1 h3⟩
    obtain ⟨h1, h2, h3⟩ := core_eq_pos (neg_nonneg.2 hβ) hM ha h hex' hm (by rwa [neg_neg]) hr
      (by rwa [abs_neg]) h0
    refine ⟨h1, by rwa [abs_neg] at h2, fun hpos => absurd hβ (not_le.2 hpos), fun hneg => ?_⟩
    have := h3 (neg_pos.2 hneg)
    linarith

/-- **Onset location (polynomial form).** Under the hypotheses of
`knMixedPoly_nonneg_of_horizon_poles` (`0 < M`, `a² + Q² ≤ M²`, extremal Kerr with `β = 0`
excluded, `h₊, h₋ ≥ 0`), every zero of `knMixedPoly β M Q r y` on the closed exterior
`r ≥ r₊`, `|y| ≤ |a|` lies on the horizon at a pole: `r = r₊` and `|y| = |a|` (for `a = 0`
this reads `y = 0`, i.e. the whole horizon sphere). Moreover the zero is at `y = a` if
`β a > 0` and at `y = -a` if `β a < 0`. The statement does not assert that a zero exists; the
pole is a zero iff its pole value vanishes (`knMixedPoly_eq_zero_iff_of_horizon_poles`). -/
theorem knMixedPoly_eq_zero_imp_horizon_pole {β M a Q : ℝ} (hM : 0 < M)
    (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (hex : ¬(Q = 0 ∧ a ^ 2 = M ^ 2 ∧ β = 0))
    (hp : 0 ≤ knHorizonPoleH β M a Q (knOuterHorizon M a Q))
    (hm : 0 ≤ knHorizonPoleH (-β) M a Q (knOuterHorizon M a Q))
    {r y : ℝ} (hr : knOuterHorizon M a Q ≤ r) (hy : |y| ≤ |a|)
    (h0 : knMixedPoly β M Q r y = 0) :
    r = knOuterHorizon M a Q ∧ |y| = |a| ∧ (0 < β * a → y = a) ∧ (β * a < 0 → y = -a) := by
  rcases le_total 0 a with ha | ha
  · obtain ⟨h1, h2, h3, h4⟩ :=
      core_eq_spin hM ha h hex hp hm hr (by rwa [abs_of_nonneg ha] at hy) h0
    refine ⟨h1, by rw [h2, abs_of_nonneg ha], fun hba => h3 ?_, fun hba => h4 ?_⟩
    · by_contra hc
      rw [not_lt] at hc
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hc ha]
    · by_contra hc
      rw [not_lt] at hc
      nlinarith [mul_nonneg hc ha]
  · have hrp : knOuterHorizon M (-a) Q = knOuterHorizon M a Q := by
      unfold knOuterHorizon; rw [neg_sq]
    obtain ⟨h1, h2, h3, h4⟩ := core_eq_spin (a := -a) hM (neg_nonneg.2 ha) (by rwa [neg_sq])
      (by rwa [neg_sq])
      (by rw [hrp, knHorizonPoleH_neg_spin]; exact hm)
      (by rw [hrp, knHorizonPoleH_neg_spin, neg_neg]; exact hp)
      (by rwa [hrp]) (by rwa [abs_of_nonpos ha] at hy) h0
    rw [hrp] at h1
    refine ⟨h1, by rw [h2, abs_of_nonpos ha], fun hba => ?_, fun hba => h3 ?_⟩
    · have := h4 (by
        by_contra hc
        rw [not_lt] at hc
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hc ha])
      linarith
    · by_contra hc
      rw [not_lt] at hc
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hc ha]

/-- **Strict positivity off the horizon poles.** Under the hypotheses of
`knMixedPoly_nonneg_of_horizon_poles`, `knMixedPoly β M Q r y > 0` at every point of the
closed exterior `r ≥ r₊`, `|y| ≤ |a|` other than the horizon poles `r = r₊`, `|y| = |a|`. -/
theorem knMixedPoly_pos_of_horizon_poles {β M a Q : ℝ} (hM : 0 < M)
    (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (hex : ¬(Q = 0 ∧ a ^ 2 = M ^ 2 ∧ β = 0))
    (hp : 0 ≤ knHorizonPoleH β M a Q (knOuterHorizon M a Q))
    (hm : 0 ≤ knHorizonPoleH (-β) M a Q (knOuterHorizon M a Q))
    {r y : ℝ} (hr : knOuterHorizon M a Q ≤ r) (hy : |y| ≤ |a|)
    (hne : ¬(r = knOuterHorizon M a Q ∧ |y| = |a|)) :
    0 < knMixedPoly β M Q r y := by
  rcases (knMixedPoly_nonneg_of_horizon_poles hM h hex hp hm hr hy).lt_or_eq with h1 | h1
  · exact h1
  · obtain ⟨h2, h3, -⟩ := knMixedPoly_eq_zero_imp_horizon_pole hM h hex hp hm hr hy h1.symm
    exact absurd ⟨h2, h3⟩ hne

/-- **Exact zero set on the closed exterior.** Under the hypotheses of
`knMixedPoly_nonneg_of_horizon_poles`, `knMixedPoly β M Q r y = 0` at a point of the closed
exterior `r ≥ r₊`, `|y| ≤ |a|` iff the point is a horizon pole whose pole value vanishes:
`r = r₊` and (`y = a` and `h₊ = 0`, or `y = -a` and `h₋ = 0`). With the sign conjuncts of
`knMixedPoly_eq_zero_imp_horizon_pole` this gives the onset location in polynomial
form: at `h₊ = 0 ≤ h₋` and `β a > 0` the zero set is the north pole; at `β = 0` and
`h₊ = h₋ = 0` it is both poles; if `h₊, h₋ > 0` there is no zero. -/
theorem knMixedPoly_eq_zero_iff_of_horizon_poles {β M a Q : ℝ} (hM : 0 < M)
    (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (hex : ¬(Q = 0 ∧ a ^ 2 = M ^ 2 ∧ β = 0))
    (hp : 0 ≤ knHorizonPoleH β M a Q (knOuterHorizon M a Q))
    (hm : 0 ≤ knHorizonPoleH (-β) M a Q (knOuterHorizon M a Q))
    {r y : ℝ} (hr : knOuterHorizon M a Q ≤ r) (hy : |y| ≤ |a|) :
    knMixedPoly β M Q r y = 0 ↔
      r = knOuterHorizon M a Q ∧
        ((y = a ∧ knHorizonPoleH β M a Q (knOuterHorizon M a Q) = 0) ∨
          (y = -a ∧ knHorizonPoleH (-β) M a Q (knOuterHorizon M a Q) = 0)) := by
  have hS : (8 : ℝ) * (2 * M * knOuterHorizon M a Q - Q ^ 2) ^ 2 ≠ 0 := by
    have h1 := knOuterHorizon_sq_add_sq h
    have h2 := knOuterHorizon_pos hM a Q
    have h3 : 0 < 2 * M * knOuterHorizon M a Q - Q ^ 2 := by nlinarith [sq_nonneg a]
    positivity
  constructor
  · intro h0
    obtain ⟨rfl, h2, -⟩ := knMixedPoly_eq_zero_imp_horizon_pole hM h hex hp hm hr hy h0
    refine ⟨rfl, ?_⟩
    rcases abs_eq_abs.1 h2 with rfl | rfl
    · rw [knMixedPoly_outerHorizon_north h] at h0
      exact Or.inl ⟨rfl, (mul_eq_zero.1 h0).resolve_left hS⟩
    · rw [knMixedPoly_outerHorizon_south h, knHorizonPoleH_neg_spin] at h0
      exact Or.inr ⟨rfl, (mul_eq_zero.1 h0).resolve_left hS⟩
  · rintro ⟨rfl, ⟨rfl, h0⟩ | ⟨rfl, h0⟩⟩
    · rw [knMixedPoly_outerHorizon_north h, h0, mul_zero]
    · rw [knMixedPoly_outerHorizon_south h, knHorizonPoleH_neg_spin, h0, mul_zero]

/-- On the chart (`sin θ ≠ 0`) with `a ≠ 0`, `|a cos θ| < |a|`. -/
private theorem abs_mul_cos_lt {a θ : ℝ} (ha : a ≠ 0) (hs : sin θ ≠ 0) :
    |a * cos θ| < |a| := by
  have h2 := sin_sq_add_cos_sq θ
  have hs2 : 0 < sin θ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hs))
  have hc2 : cos θ ^ 2 < 1 := by linarith
  have hc : |cos θ| < 1 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
  rw [abs_mul]
  calc |a| * |cos θ| < |a| * 1 := mul_lt_mul_of_pos_left hc (abs_pos.2 ha)
    _ = |a| := mul_one _

/-- **Positivity on the chart at and below threshold.** Under the hypotheses of
`knMixedInvariant_nonneg_of_horizon_poles` and `a ≠ 0`, `G + β P > 0` at every chart point with
`r ≥ r₊`. Chart points have `Δ > 0`, hence `r > r₊`, so this is a special case of
`knMixedInvariant_pos_of_horizon_poles_of_lt` (which needs no `a ≠ 0`); the horizon poles, the
only possible zeros of the numerator, are not chart points. -/
theorem knMixedInvariant_pos_of_horizon_poles {β M a Q : ℝ} (hM : 0 < M)
    (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (hex : ¬(Q = 0 ∧ a ^ 2 = M ^ 2 ∧ β = 0))
    (hp : 0 ≤ knHorizonPoleH β M a Q (knOuterHorizon M a Q))
    (hm : 0 ≤ knHorizonPoleH (-β) M a Q (knOuterHorizon M a Q)) (ha : a ≠ 0)
    {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) (hr : knOuterHorizon M a Q ≤ x 1) :
    0 < knMixedInvariant β M a Q x := by
  rw [knMixedInvariant_eq_poly β M a Q hx]
  have hy := abs_mul_cos_lt ha hx.2.2
  exact div_pos (knMixedPoly_pos_of_horizon_poles hM h hex hp hm hr hy.le
    (fun h' => hy.ne h'.2)) (pow_pos hx.1 6)

/-- **Onset location (chart form, strict exterior).** Under the hypotheses of
`knMixedInvariant_nonneg_of_horizon_poles` (any `a`), `G + β P > 0` at every chart point with
`r > r₊`. -/
theorem knMixedInvariant_pos_of_horizon_poles_of_lt {β M a Q : ℝ} (hM : 0 < M)
    (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (hex : ¬(Q = 0 ∧ a ^ 2 = M ^ 2 ∧ β = 0))
    (hp : 0 ≤ knHorizonPoleH β M a Q (knOuterHorizon M a Q))
    (hm : 0 ≤ knHorizonPoleH (-β) M a Q (knOuterHorizon M a Q))
    {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) (hr : knOuterHorizon M a Q < x 1) :
    0 < knMixedInvariant β M a Q x := by
  rw [knMixedInvariant_eq_poly β M a Q hx]
  have hy : |a * cos (x 2)| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg a) (abs_cos_le_one _)
  exact div_pos (knMixedPoly_pos_of_horizon_poles hM h hex hp hm hr.le hy
    (fun h' => hr.ne' h'.1)) (pow_pos hx.1 6)

/-- `knMixedInvariant_pos_of_horizon_poles` written with `G + β P`. -/
theorem kn_gaussBonnet_add_pontryagin_pos_of_horizon_poles {β M a Q : ℝ} (hM : 0 < M)
    (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (hex : ¬(Q = 0 ∧ a ^ 2 = M ^ 2 ∧ β = 0))
    (hp : 0 ≤ knHorizonPoleH β M a Q (knOuterHorizon M a Q))
    (hm : 0 ≤ knHorizonPoleH (-β) M a Q (knOuterHorizon M a Q)) (ha : a ≠ 0)
    {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) (hr : knOuterHorizon M a Q ≤ x 1) :
    0 < (knMetric M a Q).gaussBonnetDensity x + β * knPontryagin M a Q x := by
  simp_rw [← knMixedInvariant_def]
  exact knMixedInvariant_pos_of_horizon_poles hM h hex hp hm ha hx hr

/-- `knMixedInvariant_pos_of_horizon_poles_of_lt` written with `G + β P`. -/
theorem kn_gaussBonnet_add_pontryagin_pos_of_horizon_poles_of_lt {β M a Q : ℝ} (hM : 0 < M)
    (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (hex : ¬(Q = 0 ∧ a ^ 2 = M ^ 2 ∧ β = 0))
    (hp : 0 ≤ knHorizonPoleH β M a Q (knOuterHorizon M a Q))
    (hm : 0 ≤ knHorizonPoleH (-β) M a Q (knOuterHorizon M a Q))
    {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) (hr : knOuterHorizon M a Q < x 1) :
    0 < (knMetric M a Q).gaussBonnetDensity x + β * knPontryagin M a Q x := by
  simp_rw [← knMixedInvariant_def]
  exact knMixedInvariant_pos_of_horizon_poles_of_lt hM h hex hp hm hx hr

end PseudoRiemannian
