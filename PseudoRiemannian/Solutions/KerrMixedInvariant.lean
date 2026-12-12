import PseudoRiemannian.Solutions.KerrInvariants
import PseudoRiemannian.Integral.ChernGaussBonnet.LeviCivita4
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Exterior sign change of the mixed invariant `G + β P` on Kerr

For a real parameter `β` we study the mixed curvature invariant
`kerrMixedInvariant β M a = G + β P`, where `G` is the Gauss–Bonnet density and `P` is the
Chern–Pontryagin contraction in the Carter-frame orientation (`kerrPontryagin`).

**Orientation convention.** `kerrPontryagin` uses lower `ε₀₁₂₃ = +1` in the Carter frame and
equals `-96 I J` (`kerr_pontryagin`). This is the opposite sign to the common convention with
`ε^{0123} > 0`. Every statement below that names a hemisphere (the sign of `a cos θ` or of
`cos θ` relative to `β`) refers to this convention; under the other one, replace `β` by `-β`.

On the Kerr chart `G` coincides with the Kretschmann scalar because the metric is Ricci-flat.
The formulas `K = 48 (I² - J²)` and `P = -96 I J` then give
`G + β P = 48 M² Q_β(r, a cos θ) / Σ⁶` with the real sextic
`Q_β(r, y) = Re[(1 + iβ)(r + iy)⁶]` (`mixedSextic`). Writing `y = r tan φ`, its sign is the sign
of `cos 6φ - β sin 6φ`. In the strict exterior `r > r₊` the slope `a cos θ / r` fills the open
interval `(-t, t)` with `t = |a| / r₊ = tan (α / 2)` and `sin α = |a| / M`.

Main results (all for `0 < M` and `|a| ≤ M`, including `a = 0`):
* `kerr_gaussBonnetDensity_eq_kretschmann`: `G = K` on `kerrDomain M a`.
* `kerrMixedInvariant_eq`: the closed form `48 M² Q_β(r, a cos θ) / Σ⁶`.
* `mixedSextic_mul_tan`: the trigonometric form of `Q_β`.
* `kerr_mixedInvariant_exterior_neg_iff`: the invariant is negative somewhere in the strict
  exterior iff `1/2 < |a|/M ∨ 1 < (1 + β²) (|a|/M)² (3 - 4 (|a|/M)²)²`.
* `kerr_mixedInvariant_exterior_neg_iff_threshold`: the same criterion as
  `sin (π/6 - arctan |β| / 3) < |a|/M` (`kerrMixedThreshold`).
* `kerrMixedInvariant_pos_of_le_threshold`, `kerrMixedInvariant_pos_at_threshold`: at or
  below the threshold the invariant is strictly positive at every chart point with `r ≥ r₊`.
* `kerr_gaussBonnet_add_pontryagin_*`: the same statements written with
  `(kerrMetric M a).gaussBonnetDensity x + β * kerrPontryagin M a x`.
* Closed exterior, chart-free (horizon and axis included): `mixedSextic_nonneg_of_le_threshold`
  and `mixedSextic_eq_zero_iff_of_le_threshold` (the zero set is one horizon pole, or two
  when `β = 0`, and only at `|a|/M = kerrMixedThreshold β`).
* Location: `exists_kerrMixedInvariant_neg_of_nonneg`, `exists_kerrMixedInvariant_neg_of_nonpos`,
  `exists_kerrMixedInvariant_neg_cos_pos` (the first cap lies where `β a cos θ > 0`) and
  `kerrMixedInvariant_pos_of_mul_nonpos` (no negativity where `β a cos θ ≤ 0` up to the
  second threshold `sin (π/6 + arctan |β| / 3)`).
* Threshold facts: `kerrMixedThreshold_pos`, `kerrMixedThreshold_le_half`,
  `kerrMixedThreshold_strictAntiOn`, `kerrMixedThreshold_cubic`, `mixedCriterion_iff'`,
  `tendsto_kerrMixedThreshold_atTop`; values `kerrMixedThreshold_zero` (`1/2`) and
  `kerrMixedThreshold_one` (`(√6 - √2)/4`).
* `isOpen_kerrMixedInvariant_neg`: the strict-exterior negative set is open.

Points of `kerrDomain M a` have `Δ > 0` and `sin θ ≠ 0`, so the horizon and the axis are not
in the chart. In particular `r ≥ r₊` and `r > r₊` define the same set of chart points.
-/

namespace PseudoRiemannian

open Real Filter
open scoped Topology

/-! ### 1. Gauss–Bonnet density on Ricci-flat metrics -/

/-- On a Ricci-flat point the Gauss–Bonnet density reduces to the Kretschmann scalar. -/
theorem MetricField.gaussBonnetDensity_eq_kretschmann_of_ricci_zero (g : MetricField 4)
    {x : Fin 4 → ℝ} (hRic : ∀ μ ν, g.ricci μ ν x = 0) :
    g.gaussBonnetDensity x = g.kretschmann x := by
  have hR : g.scalarCurvature x = 0 := by
    unfold MetricField.scalarCurvature
    simp [hRic]
  simp [MetricField.gaussBonnetDensity, hRic, hR]

/-- **Kerr Gauss–Bonnet density**: `G = K` on `kerrDomain M a`, from Ricci-flatness. -/
theorem kerr_gaussBonnetDensity_eq_kretschmann (M a : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).gaussBonnetDensity x = (kerrMetric M a).kretschmann x :=
  (kerrMetric M a).gaussBonnetDensity_eq_kretschmann_of_ricci_zero (kerr_ricci_zero M a hx)

/-! ### 2. The mixed invariant and its closed form -/

/-- The mixed invariant `G + β P` on the Kerr chart.

It is irreducible for a narrow technical reason. Mathlib's `Real.lt` is defined by matching
on Cauchy-sequence representatives, so reducing `0 < f x` or `f x < 0` to weak head normal
form unfolds `f x`. For `f x` the full curvature contraction (the unfolded `G + β P`, or
`kretschmann` or `kerrPontryagin` alone) we observed the following. Stating such a
proposition, `assumption`, and `rw [← kerrMixedInvariant_def]` all work. But two steps exceed
the default `maxRecDepth`: (i) closing a goal `0 < f x` (or `f x < 0`) with `exact h` or a
term-mode `h` whose type is the identical proposition, and (ii) the
`constructorNameAsVariable` linter, whenever a local hypothesis has that form. With the
definition reducible, `have h := lemma …` for a lemma concluding `0 < kerrMixedInvariant …`
also failed. Use `kerrMixedInvariant_def` to unfold it. -/
@[irreducible] noncomputable def kerrMixedInvariant (β M a : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (kerrMetric M a).gaussBonnetDensity x + β * kerrPontryagin M a x

/-- Unfolding lemma for `kerrMixedInvariant`. -/
theorem kerrMixedInvariant_def (β M a : ℝ) (x : Fin 4 → ℝ) :
    kerrMixedInvariant β M a x =
      (kerrMetric M a).gaussBonnetDensity x + β * kerrPontryagin M a x := by
  unfold kerrMixedInvariant
  rfl

/-- The real sextic `Q_β(r, y) = Re[(1 + iβ)(r + iy)⁶]`. -/
def mixedSextic (β r y : ℝ) : ℝ :=
  (r ^ 6 - 15 * r ^ 4 * y ^ 2 + 15 * r ^ 2 * y ^ 4 - y ^ 6) -
    β * (6 * r ^ 5 * y - 20 * r ^ 3 * y ^ 3 + 6 * r * y ^ 5)

/-- **Closed form**: `G + β P = 48 M² Q_β(r, a cos θ) / Σ⁶` on `kerrDomain M a`. -/
theorem kerrMixedInvariant_eq (β M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    kerrMixedInvariant β M a x =
      48 * M ^ 2 * mixedSextic β (x 1) (a * Real.cos (x 2)) /
        kerrSigma a (x 1) (x 2) ^ 6 := by
  have hSigma : 0 < kerrSigma a (x 1) (x 2) := hx.1
  rw [kerrMixedInvariant_def, kerr_gaussBonnetDensity_eq_kretschmann M a hx,
    kerr_kretschmann_eq_curv M a hx, kerr_pontryagin M a hx]
  unfold kerrCurvI kerrCurvJ mixedSextic
  field_simp
  ring

/-- Homogeneity of `Q_β` of degree six. -/
theorem mixedSextic_mul (β r u : ℝ) : mixedSextic β r (u * r) = r ^ 6 * mixedSextic β 1 u := by
  unfold mixedSextic
  ring

/-- The reflection `y ↦ -y` (that is, `θ ↦ π - θ`) is the same as `β ↦ -β`. -/
theorem mixedSextic_neg (β r y : ℝ) : mixedSextic β r (-y) = mixedSextic (-β) r y := by
  unfold mixedSextic
  ring

private theorem mixedSextic_eq_slope (β : ℝ) {r : ℝ} (y : ℝ) (hr : 0 < r) :
    mixedSextic β r y = r ^ 6 * mixedSextic β 1 (y / r) := by
  rw [← mixedSextic_mul, div_mul_cancel₀ y hr.ne']

/-! ### 3. Trigonometric form -/

private theorem cos_six_mul_eq (φ : ℝ) :
    cos (6 * φ) = cos φ ^ 6 - 15 * cos φ ^ 4 * sin φ ^ 2 + 15 * cos φ ^ 2 * sin φ ^ 4 -
      sin φ ^ 6 := by
  have h6 : 6 * φ = 2 * (3 * φ) := by ring
  have hs : sin φ ^ 2 = 1 - cos φ ^ 2 := by linarith [sin_sq_add_cos_sq φ]
  have hs4 : sin φ ^ 4 = (1 - cos φ ^ 2) ^ 2 := by rw [← hs]; ring
  have hs6 : sin φ ^ 6 = (1 - cos φ ^ 2) ^ 3 := by rw [← hs]; ring
  rw [h6, cos_two_mul, cos_three_mul]
  linear_combination 15 * cos φ ^ 4 * hs - 15 * cos φ ^ 2 * hs4 + hs6

private theorem sin_six_mul_eq (φ : ℝ) :
    sin (6 * φ) = 6 * cos φ ^ 5 * sin φ - 20 * cos φ ^ 3 * sin φ ^ 3 +
      6 * cos φ * sin φ ^ 5 := by
  have h6 : 6 * φ = 2 * (3 * φ) := by ring
  rw [h6, sin_two_mul, sin_three_mul, cos_three_mul]
  linear_combination (-6 * sin φ * cos φ * (sin φ ^ 2 + cos φ ^ 2 - 3)) * sin_sq_add_cos_sq φ

/-- **Trigonometric bridge**: `Q_β(r, r tan φ) = r⁶ (cos 6φ - β sin 6φ) / cos⁶ φ`. -/
theorem mixedSextic_mul_tan (β r φ : ℝ) (hφ : cos φ ≠ 0) :
    mixedSextic β r (r * tan φ) = r ^ 6 * (cos (6 * φ) - β * sin (6 * φ)) / cos φ ^ 6 := by
  rw [tan_eq_sin_div_cos, cos_six_mul_eq, sin_six_mul_eq]
  unfold mixedSextic
  field_simp

/-- The one-variable sextic in terms of the phase `6 arctan u`. -/
theorem mixedSextic_one_eq (β u : ℝ) :
    mixedSextic β 1 u =
      (cos (6 * arctan u) - β * sin (6 * arctan u)) / cos (arctan u) ^ 6 := by
  have h := mixedSextic_mul_tan β 1 (arctan u) (cos_arctan_pos u).ne'
  rwa [tan_arctan, one_mul, one_pow, one_mul] at h

/-! ### 4. Phase analysis of `cos ψ - β sin ψ` on a symmetric interval -/

private theorem cos_sub_mul_sin_eq (β ψ : ℝ) :
    cos ψ - β * sin ψ = √(1 + β ^ 2) * cos (ψ + arctan β) := by
  have hpos : 0 < √(1 + β ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [cos_add, cos_arctan, sin_arctan]
  field_simp

private theorem cos_sub_mul_sin_reflect (β ψ : ℝ) :
    cos (-ψ) - -β * sin (-ψ) = cos ψ - β * sin ψ := by
  rw [cos_neg, sin_neg]
  ring

/-- A negative value at a positive phase below `A`. -/
private theorem phase_neg {β A : ℝ} (h : π / 2 < A + arctan β) :
    ∃ ψ, 0 < ψ ∧ ψ < A ∧ cos ψ - β * sin ψ < 0 := by
  have hγ1 : arctan β < π / 2 := arctan_lt_pi_div_two β
  have hε0 : 0 < min ((A + arctan β - π / 2) / 2) 1 := lt_min (by linarith) one_pos
  have hε1 : min ((A + arctan β - π / 2) / 2) 1 ≤ (A + arctan β - π / 2) / 2 :=
    min_le_left _ _
  have hε2 : min ((A + arctan β - π / 2) / 2) 1 ≤ 1 := min_le_right _ _
  refine ⟨π / 2 - arctan β + min ((A + arctan β - π / 2) / 2) 1, by linarith, by linarith, ?_⟩
  rw [cos_sub_mul_sin_eq, show π / 2 - arctan β + min ((A + arctan β - π / 2) / 2) 1 +
    arctan β = min ((A + arctan β - π / 2) / 2) 1 + π / 2 by ring, cos_add_pi_div_two]
  have hs : 0 < sin (min ((A + arctan β - π / 2) / 2) 1) :=
    sin_pos_of_pos_of_lt_pi hε0 (by linarith [two_le_pi])
  exact mul_neg_of_pos_of_neg (Real.sqrt_pos.2 (by positivity)) (neg_lt_zero.2 hs)

private theorem phase_pos_of_nonneg {β A : ℝ} (hβ : 0 ≤ β) (h : A + arctan β ≤ π / 2)
    {ψ : ℝ} (hψ : |ψ| < A) : 0 < cos ψ - β * sin ψ := by
  have hγ0 : 0 ≤ arctan β := arctan_nonneg.2 hβ
  rw [abs_lt] at hψ
  rw [cos_sub_mul_sin_eq]
  refine mul_pos (Real.sqrt_pos.2 (by positivity)) (cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;>
    linarith [hψ.1, hψ.2]

/-- For `β ≥ 0` and `π/2 < A + arctan |β|`, `cos ψ - β sin ψ < 0` at some `0 < ψ < A`. -/
theorem exists_cos_sub_mul_sin_neg_of_nonneg {β A : ℝ} (hβ : 0 ≤ β)
    (h : π / 2 < A + arctan |β|) : ∃ ψ, 0 < ψ ∧ ψ < A ∧ cos ψ - β * sin ψ < 0 := by
  rw [abs_of_nonneg hβ] at h
  exact phase_neg h

/-- For `β ≤ 0` and `π/2 < A + arctan |β|`, `cos ψ - β sin ψ < 0` at some `-A < ψ < 0`. -/
theorem exists_cos_sub_mul_sin_neg_of_nonpos {β A : ℝ} (hβ : β ≤ 0)
    (h : π / 2 < A + arctan |β|) : ∃ ψ, -A < ψ ∧ ψ < 0 ∧ cos ψ - β * sin ψ < 0 := by
  rw [abs_of_nonpos hβ] at h
  obtain ⟨ψ, h0, hA, hneg⟩ := phase_neg h
  refine ⟨-ψ, by linarith, by linarith, ?_⟩
  rw [← cos_sub_mul_sin_reflect, neg_neg]
  exact hneg

/-- If `π/2 < A + arctan |β|` then `cos ψ - β sin ψ` is negative for some `|ψ| < A`. -/
theorem exists_cos_sub_mul_sin_neg {β A : ℝ} (h : π / 2 < A + arctan |β|) :
    ∃ ψ, |ψ| < A ∧ cos ψ - β * sin ψ < 0 := by
  rcases le_total 0 β with hβ | hβ
  · obtain ⟨ψ, h0, hA, hneg⟩ := exists_cos_sub_mul_sin_neg_of_nonneg hβ h
    exact ⟨ψ, by rw [abs_lt]; constructor <;> linarith, hneg⟩
  · obtain ⟨ψ, h0, hA, hneg⟩ := exists_cos_sub_mul_sin_neg_of_nonpos hβ h
    exact ⟨ψ, by rw [abs_lt]; constructor <;> linarith, hneg⟩

/-- If `A + arctan |β| ≤ π/2` then `cos ψ - β sin ψ > 0` for all `|ψ| < A`. -/
theorem cos_sub_mul_sin_pos {β A : ℝ} (h : A + arctan |β| ≤ π / 2) {ψ : ℝ} (hψ : |ψ| < A) :
    0 < cos ψ - β * sin ψ := by
  rcases le_or_gt 0 β with hβ | hβ
  · rw [abs_of_nonneg hβ] at h
    exact phase_pos_of_nonneg hβ h hψ
  · rw [abs_of_neg hβ] at h
    have hpos := phase_pos_of_nonneg (neg_nonneg.2 hβ.le) h (ψ := -ψ) (by rwa [abs_neg])
    rwa [cos_sub_mul_sin_reflect] at hpos

/-- Closed interval, `β ≥ 0`: sign and exact zero set. -/
private theorem phase_closed_of_nonneg {β A ψ : ℝ} (hβ : 0 ≤ β) (h : A + arctan β ≤ π / 2)
    (hψ : |ψ| ≤ A) :
    0 ≤ cos ψ - β * sin ψ ∧
      (cos ψ - β * sin ψ = 0 ↔ A + arctan β = π / 2 ∧ (ψ = A ∨ (β = 0 ∧ ψ = -A))) := by
  have hγ0 : 0 ≤ arctan β := arctan_nonneg.2 hβ
  rw [abs_le] at hψ
  have hlo : -(π / 2) ≤ ψ + arctan β := by linarith [hψ.1]
  have hhi : ψ + arctan β ≤ π / 2 := by linarith [hψ.2]
  have hs : 0 < √(1 + β ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [cos_sub_mul_sin_eq]
  refine ⟨mul_nonneg hs.le (cos_nonneg_of_mem_Icc ⟨hlo, hhi⟩), ?_⟩
  rw [mul_eq_zero, or_iff_right hs.ne']
  constructor
  · intro hc
    rcases eq_or_lt_of_le hhi with hhi' | hhi'
    · exact ⟨by linarith [hψ.2], Or.inl (by linarith [hψ.2])⟩
    rcases eq_or_lt_of_le hlo with hlo' | hlo'
    · have hγ : arctan β = 0 := by linarith [hψ.1]
      exact ⟨by linarith [hψ.1], Or.inr ⟨arctan_eq_zero_iff.1 hγ, by linarith [hψ.1]⟩⟩
    · exact absurd hc (cos_pos_of_mem_Ioo ⟨hlo', hhi'⟩).ne'
  · rintro ⟨hA, hψA | ⟨hβ0, hψA⟩⟩
    · rw [show ψ + arctan β = π / 2 by linarith, cos_pi_div_two]
    · rw [hβ0, arctan_zero] at hA
      rw [hβ0, arctan_zero, add_zero, hψA, show A = π / 2 by linarith, cos_neg, cos_pi_div_two]

/-- If `A + arctan |β| ≤ π/2` then `cos ψ - β sin ψ ≥ 0` for all `|ψ| ≤ A`. -/
theorem cos_sub_mul_sin_nonneg {β A ψ : ℝ} (h : A + arctan |β| ≤ π / 2) (hψ : |ψ| ≤ A) :
    0 ≤ cos ψ - β * sin ψ := by
  rcases le_total 0 β with hβ | hβ
  · rw [abs_of_nonneg hβ] at h
    exact (phase_closed_of_nonneg hβ h hψ).1
  · rw [abs_of_nonpos hβ] at h
    have := (phase_closed_of_nonneg (neg_nonneg.2 hβ) h (ψ := -ψ) (by rwa [abs_neg])).1
    rwa [cos_sub_mul_sin_reflect] at this

/-- **Zero set on the closed interval.** If `A + arctan |β| ≤ π/2` and `|ψ| ≤ A`, then
`cos ψ - β sin ψ = 0` iff `A + arctan |β| = π/2` and `ψ` is the endpoint `A` (allowed when
`β ≥ 0`) or `-A` (allowed when `β ≤ 0`). -/
theorem cos_sub_mul_sin_eq_zero_iff {β A ψ : ℝ} (h : A + arctan |β| ≤ π / 2) (hψ : |ψ| ≤ A) :
    cos ψ - β * sin ψ = 0 ↔
      A + arctan |β| = π / 2 ∧ ((ψ = A ∧ 0 ≤ β) ∨ (ψ = -A ∧ β ≤ 0)) := by
  rcases le_or_gt 0 β with hβ | hβ
  · rw [abs_of_nonneg hβ] at h ⊢
    rw [(phase_closed_of_nonneg hβ h hψ).2]
    constructor
    · rintro ⟨hA, hψA | ⟨hβ0, hψA⟩⟩
      · exact ⟨hA, Or.inl ⟨hψA, hβ⟩⟩
      · exact ⟨hA, Or.inr ⟨hψA, hβ0.le⟩⟩
    · rintro ⟨hA, ⟨hψA, -⟩ | ⟨hψA, hβ0⟩⟩
      · exact ⟨hA, Or.inl hψA⟩
      · exact ⟨hA, Or.inr ⟨le_antisymm hβ0 hβ, hψA⟩⟩
  · rw [abs_of_neg hβ] at h ⊢
    rw [← cos_sub_mul_sin_reflect,
      (phase_closed_of_nonneg (neg_nonneg.2 hβ.le) h (ψ := -ψ) (by rwa [abs_neg])).2]
    constructor
    · rintro ⟨hA, hψA | ⟨hβ0, -⟩⟩
      · exact ⟨hA, Or.inr ⟨by linarith, hβ.le⟩⟩
      · exact absurd hβ0 (neg_pos.2 hβ).ne'
    · rintro ⟨hA, ⟨-, hβ0⟩ | ⟨hψA, -⟩⟩
      · exact absurd hβ0 (not_le.2 hβ)
      · exact ⟨hA, Or.inl (by linarith)⟩

private theorem phase_pos_half_of_nonneg {β A ψ : ℝ} (hβ : 0 ≤ β)
    (h : A ≤ π / 2 + arctan β) (hψ : |ψ| < A) (hβψ : β * ψ ≤ 0) :
    0 < cos ψ - β * sin ψ := by
  have hγ1 := arctan_lt_pi_div_two β
  rw [abs_lt] at hψ
  have hhi : ψ + arctan β < π / 2 := by
    rcases le_or_gt ψ 0 with hψ0 | hψ0
    · linarith
    · have hβ0 : β = 0 := le_antisymm (by nlinarith) hβ
      rw [hβ0, arctan_zero] at h ⊢
      linarith [hψ.2]
  rw [cos_sub_mul_sin_eq]
  exact mul_pos (Real.sqrt_pos.2 (by positivity))
    (cos_pos_of_mem_Ioo ⟨by linarith [hψ.1], hhi⟩)

/-- **Half-interval positivity.** If `A ≤ π/2 + arctan |β|`, then `cos ψ - β sin ψ > 0` for
all `|ψ| < A` on the side `β ψ ≤ 0`. -/
theorem cos_sub_mul_sin_pos_of_mul_nonpos {β A ψ : ℝ} (h : A ≤ π / 2 + arctan |β|)
    (hψ : |ψ| < A) (hβψ : β * ψ ≤ 0) : 0 < cos ψ - β * sin ψ := by
  rcases le_total 0 β with hβ | hβ
  · rw [abs_of_nonneg hβ] at h
    exact phase_pos_half_of_nonneg hβ h hψ hβψ
  · rw [abs_of_nonpos hβ] at h
    have := phase_pos_half_of_nonneg (neg_nonneg.2 hβ) h (ψ := -ψ) (by rwa [abs_neg])
      (by linarith [show -β * -ψ = β * ψ by ring])
    rwa [cos_sub_mul_sin_reflect] at this

/-! ### 5. The one-variable sextic on a slope interval -/

private theorem abs_six_arctan_le {u t : ℝ} (hu : |u| ≤ t) : |6 * arctan u| ≤ 6 * arctan t := by
  rw [abs_le] at hu ⊢
  have h1 := arctan_mono hu.1
  have h2 := arctan_mono hu.2
  rw [arctan_neg] at h1
  constructor <;> linarith

private theorem abs_six_arctan_lt {u t : ℝ} (hu : |u| < t) : |6 * arctan u| < 6 * arctan t := by
  rw [abs_lt] at hu ⊢
  have h1 := arctan_strictMono hu.1
  have h2 := arctan_strictMono hu.2
  rw [arctan_neg] at h1
  constructor <;> linarith

/-- For `β ≥ 0`, negativity of `Q_β(1, u)` at some positive slope `0 < u < t`. -/
theorem exists_mixedSextic_one_neg_of_nonneg {β t : ℝ} (hβ : 0 ≤ β)
    (h : π / 2 < 6 * arctan t + arctan |β|) : ∃ u, 0 < u ∧ u < t ∧ mixedSextic β 1 u < 0 := by
  obtain ⟨ψ, h0, hA, hneg⟩ := exists_cos_sub_mul_sin_neg_of_nonneg hβ h
  have h1 : -(π / 2) < ψ / 6 := by linarith [pi_pos]
  have h2 : ψ / 6 < π / 2 := by linarith [arctan_lt_pi_div_two t]
  have hu : arctan (tan (ψ / 6)) = ψ / 6 := arctan_tan h1 h2
  refine ⟨tan (ψ / 6), arctan_pos.1 (by rw [hu]; linarith), ?_, ?_⟩
  · apply arctan_strictMono.lt_iff_lt.1
    rw [hu]
    linarith
  · rw [mixedSextic_one_eq]
    refine div_neg_of_neg_of_pos ?_ (pow_pos (cos_arctan_pos _) 6)
    rw [hu, show 6 * (ψ / 6) = ψ by ring]
    exact hneg

/-- Negativity of `Q_β(1, u)` for some slope `|u| < t` from the phase inequality. -/
theorem exists_mixedSextic_one_neg {β t : ℝ} (h : π / 2 < 6 * arctan t + arctan |β|) :
    ∃ u, |u| < t ∧ mixedSextic β 1 u < 0 := by
  rcases le_total 0 β with hβ | hβ
  · obtain ⟨u, h0, ht, hq⟩ := exists_mixedSextic_one_neg_of_nonneg hβ h
    exact ⟨u, by rwa [abs_of_pos h0], hq⟩
  · rw [← abs_neg β] at h
    obtain ⟨u, h0, ht, hq⟩ := exists_mixedSextic_one_neg_of_nonneg (neg_nonneg.2 hβ) h
    refine ⟨-u, by rwa [abs_neg, abs_of_pos h0], ?_⟩
    rwa [mixedSextic_neg]

/-- Positivity of `Q_β(1, u)` for all slopes `|u| < t` from the reverse phase inequality. -/
theorem mixedSextic_one_pos {β t : ℝ} (h : 6 * arctan t + arctan |β| ≤ π / 2) {u : ℝ}
    (hu : |u| < t) : 0 < mixedSextic β 1 u := by
  rw [mixedSextic_one_eq]
  exact div_pos (cos_sub_mul_sin_pos (A := 6 * arctan t) h (abs_six_arctan_lt hu))
    (pow_pos (cos_arctan_pos u) 6)

/-- Nonnegativity of `Q_β(1, u)` on the closed slope interval `|u| ≤ t`. -/
theorem mixedSextic_one_nonneg {β t u : ℝ} (h : 6 * arctan t + arctan |β| ≤ π / 2)
    (hu : |u| ≤ t) : 0 ≤ mixedSextic β 1 u := by
  rw [mixedSextic_one_eq]
  exact div_nonneg (cos_sub_mul_sin_nonneg h (abs_six_arctan_le hu))
    (pow_pos (cos_arctan_pos u) 6).le

/-- Zero set of `Q_β(1, u)` on the closed slope interval `|u| ≤ t`. -/
theorem mixedSextic_one_eq_zero_iff {β t u : ℝ} (h : 6 * arctan t + arctan |β| ≤ π / 2)
    (hu : |u| ≤ t) :
    mixedSextic β 1 u = 0 ↔
      6 * arctan t + arctan |β| = π / 2 ∧ ((u = t ∧ 0 ≤ β) ∨ (u = -t ∧ β ≤ 0)) := by
  rw [mixedSextic_one_eq, div_eq_zero_iff, or_iff_left (pow_pos (cos_arctan_pos u) 6).ne',
    cos_sub_mul_sin_eq_zero_iff h (abs_six_arctan_le hu)]
  have e1 : 6 * arctan u = 6 * arctan t ↔ u = t := by
    rw [mul_right_inj' (by norm_num : (6 : ℝ) ≠ 0)]
    exact arctan_strictMono.injective.eq_iff
  have e2 : 6 * arctan u = -(6 * arctan t) ↔ u = -t := by
    rw [← mul_neg, ← arctan_neg, mul_right_inj' (by norm_num : (6 : ℝ) ≠ 0)]
    exact arctan_strictMono.injective.eq_iff
  rw [e1, e2]

/-- Positivity of `Q_β(1, u)` on the half `β u ≤ 0` of `|u| < t`, if
`6 arctan t ≤ π/2 + arctan |β|`. -/
theorem mixedSextic_one_pos_of_mul_nonpos {β t u : ℝ} (h : 6 * arctan t ≤ π / 2 + arctan |β|)
    (hu : |u| < t) (hβu : β * u ≤ 0) : 0 < mixedSextic β 1 u := by
  rw [mixedSextic_one_eq]
  refine div_pos (cos_sub_mul_sin_pos_of_mul_nonpos h (abs_six_arctan_lt hu) ?_)
    (pow_pos (cos_arctan_pos u) 6)
  rcases lt_trichotomy u 0 with hu0 | rfl | hu0
  · have hneg : arctan u < 0 := by
      rw [← arctan_zero]
      exact arctan_strictMono hu0
    have hβ : 0 ≤ β := by nlinarith
    nlinarith
  · simp
  · have hpos : 0 < arctan u := arctan_pos.2 hu0
    have hβ : β ≤ 0 := by nlinarith
    nlinarith

/-! ### 6. The polynomial criterion -/

/-- **Polynomial criterion as a phase inequality.** For `0 < α ≤ π/2` with `sin α = χ`:
`1/2 < χ ∨ 1 < (1 + β²) χ² (3 - 4χ²)²` iff `π/2 < 3α + arctan |β|`. -/
theorem mixedCriterion_iff_phase {χ β α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ π / 2)
    (hχ : sin α = χ) :
    (1 / 2 < χ ∨ 1 < (1 + β ^ 2) * χ ^ 2 * (3 - 4 * χ ^ 2) ^ 2) ↔
      π / 2 < 3 * α + arctan |β| := by
  have hγ0 : 0 ≤ arctan |β| := arctan_nonneg.2 (abs_nonneg β)
  have hγ1 : arctan |β| < π / 2 := arctan_lt_pi_div_two _
  have hpi := pi_pos
  by_cases hχ2 : 1 / 2 < χ
  · have hα6 : π / 6 < α := by
      by_contra hle
      have := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (not_lt.1 hle)
      rw [sin_pi_div_six, hχ] at this
      linarith
    exact ⟨fun _ => by linarith, fun _ => Or.inl hχ2⟩
  · replace hχ2 := not_lt.1 hχ2
    have hα6 : α ≤ π / 6 := by
      by_contra hlt
      have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hα1 (not_le.1 hlt)
      rw [sin_pi_div_six, hχ] at this
      linarith
    have hχ0 : 0 < χ := hχ ▸ sin_pos_of_pos_of_lt_pi hα0 (by linarith)
    have h3 : sin (3 * α) = χ * (3 - 4 * χ ^ 2) := by
      rw [sin_three_mul, hχ]
      ring
    have hs3 : 0 < χ * (3 - 4 * χ ^ 2) := mul_pos hχ0 (by nlinarith)
    rw [or_iff_right (not_lt.2 hχ2)]
    have key : π / 2 < 3 * α + arctan |β| ↔ sin (π / 2 - arctan |β|) < sin (3 * α) := by
      rw [strictMonoOn_sin.lt_iff_lt ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
      constructor <;> intro h <;> linarith
    rw [key, sin_pi_div_two_sub, h3]
    have hc0 : 0 < cos (arctan |β|) := cos_arctan_pos _
    have hc2 : cos (arctan |β|) ^ 2 * (1 + β ^ 2) = 1 := by
      rw [cos_sq_arctan, sq_abs]
      field_simp
    have hb : 0 < 1 + β ^ 2 := by positivity
    have e : χ * (3 - 4 * χ ^ 2) * (χ * (3 - 4 * χ ^ 2)) * (1 + β ^ 2) =
        (1 + β ^ 2) * χ ^ 2 * (3 - 4 * χ ^ 2) ^ 2 := by ring
    have e' : cos (arctan |β|) * cos (arctan |β|) * (1 + β ^ 2) = 1 := by
      linear_combination hc2
    constructor
    · intro h
      by_contra hle
      have hsq := mul_le_mul (not_lt.1 hle) (not_lt.1 hle) hs3.le hc0.le
      have := mul_le_mul_of_nonneg_right hsq hb.le
      linarith
    · intro h
      have hsq := mul_self_lt_mul_self hc0.le h
      have := mul_lt_mul_of_pos_right hsq hb
      linarith

/-- **Trigonometric form of the criterion.** For `0 < χ ≤ 1`:
`1/2 < χ ∨ 1 < (1 + β²) χ² (3 - 4χ²)²` iff `sin (π/6 - arctan |β| / 3) < χ`. -/
theorem mixedCriterion_iff_sin_lt {χ β : ℝ} (hχ0 : 0 < χ) (hχ1 : χ ≤ 1) :
    (1 / 2 < χ ∨ 1 < (1 + β ^ 2) * χ ^ 2 * (3 - 4 * χ ^ 2) ^ 2) ↔
      sin (π / 6 - arctan |β| / 3) < χ := by
  have hα0 : 0 < arcsin χ := arcsin_pos.2 hχ0
  have hα1 := arcsin_le_pi_div_two χ
  have hs : sin (arcsin χ) = χ := sin_arcsin (by linarith) hχ1
  have hγ0 : 0 ≤ arctan |β| := arctan_nonneg.2 (abs_nonneg β)
  have hγ1 : arctan |β| < π / 2 := arctan_lt_pi_div_two _
  have hpi := pi_pos
  rw [mixedCriterion_iff_phase hα0 hα1 hs]
  conv_rhs => rw [← hs]
  rw [strictMonoOn_sin.lt_iff_lt ⟨by linarith, by linarith⟩ ⟨by linarith, hα1⟩]
  constructor <;> intro h <;> linarith

/-- **Form (6') of the criterion**, valid for all real `χ` and `β`:
`1 < (1 + β²) χ² (3 - 4χ²)²` iff `(1 - χ²)(1 - 4χ²)² < β² χ² (3 - 4χ²)²`. -/
theorem mixedCriterion_iff' (χ β : ℝ) :
    (1 / 2 < χ ∨ 1 < (1 + β ^ 2) * χ ^ 2 * (3 - 4 * χ ^ 2) ^ 2) ↔
      (1 / 2 < χ ∨
        (1 - χ ^ 2) * (1 - 4 * χ ^ 2) ^ 2 < β ^ 2 * χ ^ 2 * (3 - 4 * χ ^ 2) ^ 2) := by
  have e : (1 + β ^ 2) * χ ^ 2 * (3 - 4 * χ ^ 2) ^ 2 =
      β ^ 2 * χ ^ 2 * (3 - 4 * χ ^ 2) ^ 2 + 1 - (1 - χ ^ 2) * (1 - 4 * χ ^ 2) ^ 2 := by ring
  rw [e]
  exact or_congr Iff.rfl ⟨fun h => by linarith, fun h => by linarith⟩

/-- **Equality case of the phase inequality.** For `0 < α ≤ π/2` with `sin α = χ`:
`3α + arctan |β| = π/2` iff `χ = sin (π/6 - arctan |β| / 3)`. -/
theorem mixedThreshold_phase_eq_iff {χ β α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ π / 2)
    (hχ : sin α = χ) :
    3 * α + arctan |β| = π / 2 ↔ χ = sin (π / 6 - arctan |β| / 3) := by
  have hγ0 : 0 ≤ arctan |β| := arctan_nonneg.2 (abs_nonneg β)
  have hγ1 : arctan |β| < π / 2 := arctan_lt_pi_div_two _
  have hpi := pi_pos
  rw [← hχ]
  constructor
  · intro h
    rw [show α = π / 6 - arctan |β| / 3 by linarith]
  · intro h
    have := injOn_sin ⟨by linarith, hα1⟩ ⟨by linarith, by linarith⟩ h
    linarith

/-- **Second-cap phase inequality.** For `0 < α ≤ π/2` with `sin α = χ`:
`3α ≤ π/2 + arctan |β|` iff `χ ≤ sin (π/6 + arctan |β| / 3)`. -/
theorem mixedSecondThreshold_phase_le_iff {χ β α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ π / 2)
    (hχ : sin α = χ) :
    3 * α ≤ π / 2 + arctan |β| ↔ χ ≤ sin (π / 6 + arctan |β| / 3) := by
  have hγ0 : 0 ≤ arctan |β| := arctan_nonneg.2 (abs_nonneg β)
  have hγ1 : arctan |β| < π / 2 := arctan_lt_pi_div_two _
  have hpi := pi_pos
  rw [← hχ, strictMonoOn_sin.le_iff_le ⟨by linarith, hα1⟩ ⟨by linarith, by linarith⟩]
  constructor <;> intro h <;> linarith

/-! ### 7. The thresholds -/

/-- The critical spin ratio `χ_c(β) = sin (π/6 - arctan |β| / 3)`. -/
noncomputable def kerrMixedThreshold (β : ℝ) : ℝ :=
  sin (π / 6 - arctan |β| / 3)

/-- The second-cap spin ratio `sin (π/6 + arctan |β| / 3)`. -/
noncomputable def kerrMixedSecondThreshold (β : ℝ) : ℝ :=
  sin (π / 6 + arctan |β| / 3)

/-- `χ_c(β) > 0`. -/
theorem kerrMixedThreshold_pos (β : ℝ) : 0 < kerrMixedThreshold β := by
  have := arctan_lt_pi_div_two |β|
  have := arctan_nonneg.2 (abs_nonneg β)
  have := pi_pos
  exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- `χ_c(β) ≤ 1/2`, with equality at `β = 0` (`kerrMixedThreshold_zero`). -/
theorem kerrMixedThreshold_le_half (β : ℝ) : kerrMixedThreshold β ≤ 1 / 2 := by
  have := arctan_lt_pi_div_two |β|
  have := arctan_nonneg.2 (abs_nonneg β)
  have := pi_pos
  rw [← sin_pi_div_six]
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- `χ_c` is strictly decreasing in `|β|`. -/
theorem kerrMixedThreshold_lt_of_abs_lt {β₁ β₂ : ℝ} (h : |β₁| < |β₂|) :
    kerrMixedThreshold β₂ < kerrMixedThreshold β₁ := by
  have h' := arctan_strictMono h
  have := arctan_lt_pi_div_two |β₂|
  have := arctan_nonneg.2 (abs_nonneg β₁)
  have := pi_pos
  exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- `χ_c` is strictly antitone on `β ≥ 0`. -/
theorem kerrMixedThreshold_strictAntiOn : StrictAntiOn kerrMixedThreshold (Set.Ici 0) := by
  intro β₁ h₁ β₂ h₂ hlt
  apply kerrMixedThreshold_lt_of_abs_lt
  rwa [abs_of_nonneg (Set.mem_Ici.1 h₁), abs_of_nonneg (Set.mem_Ici.1 h₂)]

/-- **Cubic equation for the threshold**: `3 s - 4 s³ = 1 / √(1 + β²)` with `s = χ_c(β)`. -/
theorem kerrMixedThreshold_cubic (β : ℝ) :
    3 * kerrMixedThreshold β - 4 * kerrMixedThreshold β ^ 3 = 1 / √(1 + β ^ 2) := by
  unfold kerrMixedThreshold
  rw [← sin_three_mul, show 3 * (π / 6 - arctan |β| / 3) = π / 2 - arctan |β| by ring,
    sin_pi_div_two_sub, cos_arctan, sq_abs]

/-- `χ_c(β) → 0` as `β → ∞`. -/
theorem tendsto_kerrMixedThreshold_atTop : Tendsto kerrMixedThreshold atTop (𝓝 0) := by
  have h1 : Tendsto (fun β : ℝ => arctan |β|) atTop (𝓝 (π / 2)) :=
    (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_abs_atTop_atTop
  have h2 : Tendsto (fun β : ℝ => sin (π / 6 - arctan |β| / 3)) atTop
      (𝓝 (sin (π / 6 - π / 2 / 3))) :=
    (continuous_sin.tendsto _).comp (tendsto_const_nhds.sub (h1.div_const 3))
  rw [show π / 6 - π / 2 / 3 = 0 by ring, sin_zero] at h2
  exact h2

/-- The first threshold is at most the second. -/
theorem kerrMixedThreshold_le_secondThreshold (β : ℝ) :
    kerrMixedThreshold β ≤ kerrMixedSecondThreshold β := by
  have := arctan_lt_pi_div_two |β|
  have := arctan_nonneg.2 (abs_nonneg β)
  have := pi_pos
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- For `β = 0` the threshold is `1/2`. -/
theorem kerrMixedThreshold_zero : kerrMixedThreshold 0 = 1 / 2 := by
  simp [kerrMixedThreshold, sin_pi_div_six]

/-- For `β = 1` the threshold is `sin (π/12) = (√6 - √2)/4`. -/
theorem kerrMixedThreshold_one : kerrMixedThreshold 1 = (√6 - √2) / 4 := by
  unfold kerrMixedThreshold
  rw [abs_one, arctan_one, show π / 6 - π / 4 / 3 = π / 3 - π / 4 by ring, sin_sub,
    sin_pi_div_three, cos_pi_div_four, cos_pi_div_three, sin_pi_div_four]
  have h6 : √6 = √3 * √2 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  rw [h6]
  ring

/-! ### 8. Outer horizon -/

/-- The outer horizon radius `r₊ = M + √(M² - a²)`. -/
noncomputable def kerrOuterHorizon (M a : ℝ) : ℝ :=
  M + √(M ^ 2 - a ^ 2)

private theorem sub_sq_nonneg_of_abs_le {M a : ℝ} (h : |a| ≤ M) : 0 ≤ M ^ 2 - a ^ 2 := by
  have h0 := abs_nonneg a
  nlinarith [sq_abs a]

theorem le_kerrOuterHorizon (M a : ℝ) : M ≤ kerrOuterHorizon M a := by
  unfold kerrOuterHorizon
  linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2)]

theorem kerrOuterHorizon_pos {M : ℝ} (hM : 0 < M) (a : ℝ) : 0 < kerrOuterHorizon M a :=
  lt_of_lt_of_le hM (le_kerrOuterHorizon M a)

/-- `Δ(r₊) = 0`. -/
theorem kerrDelta_outerHorizon {M a : ℝ} (h : |a| ≤ M) :
    kerrDelta M a (kerrOuterHorizon M a) = 0 := by
  unfold kerrDelta kerrOuterHorizon
  linear_combination Real.sq_sqrt (sub_sq_nonneg_of_abs_le h)

/-- `Δ(r) > 0` for `r > r₊`. -/
theorem kerrDelta_pos_of_outerHorizon_lt {M a r : ℝ} (h : |a| ≤ M)
    (hr : kerrOuterHorizon M a < r) : 0 < kerrDelta M a r := by
  have hs := Real.sq_sqrt (sub_sq_nonneg_of_abs_le h)
  have hs0 := Real.sqrt_nonneg (M ^ 2 - a ^ 2)
  unfold kerrOuterHorizon at hr
  have hd : 0 < r - (M + √(M ^ 2 - a ^ 2)) := sub_pos.2 hr
  unfold kerrDelta
  nlinarith [mul_pos hd hd, mul_nonneg hs0 hd.le]

/-- A chart point with `r ≥ r₊` lies strictly outside the outer horizon. -/
theorem kerrOuterHorizon_lt_of_mem {M a : ℝ} (h : |a| ≤ M) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) (hr : kerrOuterHorizon M a ≤ x 1) :
    kerrOuterHorizon M a < x 1 := by
  refine lt_of_le_of_ne hr fun heq => ?_
  have hΔ : 0 < kerrDelta M a (x 1) := hx.2.1
  rw [← heq, kerrDelta_outerHorizon h] at hΔ
  exact lt_irrefl _ hΔ

/-- **Half-angle relation**: `sin (2 arctan (|a| / r₊)) = |a| / M`, i.e.
`|a| / r₊ = tan (α / 2)` with `sin α = |a| / M`. -/
theorem sin_two_mul_arctan_outerHorizon {M a : ℝ} (hM : 0 < M) (h : |a| ≤ M) :
    sin (2 * arctan (|a| / kerrOuterHorizon M a)) = |a| / M := by
  have hr : 0 < kerrOuterHorizon M a := kerrOuterHorizon_pos hM a
  have hΔ := kerrDelta_outerHorizon h
  unfold kerrDelta at hΔ
  have hq : 0 < 1 + (|a| / kerrOuterHorizon M a) ^ 2 := by positivity
  rw [sin_two_mul, sin_arctan, cos_arctan,
    show ∀ t s : ℝ, 2 * (t / s) * (1 / s) = 2 * t / (s * s) by intros; ring,
    Real.mul_self_sqrt hq.le, div_eq_div_iff hq.ne' hM.ne']
  field_simp
  rw [sq_abs]
  linear_combination (-|a|) * hΔ

/-! ### 9. The phase angle of the Kerr exterior -/

private theorem kerr_alpha {M a : ℝ} (hM : 0 < M) (ha : a ≠ 0) (h : |a| ≤ M) :
    0 < 2 * arctan (|a| / kerrOuterHorizon M a) ∧
      2 * arctan (|a| / kerrOuterHorizon M a) ≤ π / 2 ∧
      sin (2 * arctan (|a| / kerrOuterHorizon M a)) = |a| / M := by
  have hrp := kerrOuterHorizon_pos hM a
  have ht0 : 0 < |a| / kerrOuterHorizon M a := div_pos (abs_pos.2 ha) hrp
  have ht1 : |a| / kerrOuterHorizon M a ≤ 1 :=
    (div_le_one hrp).2 (h.trans (le_kerrOuterHorizon M a))
  refine ⟨?_, ?_, sin_two_mul_arctan_outerHorizon hM h⟩
  · have := arctan_pos.2 ht0
    linarith
  · have := arctan_mono ht1
    rw [arctan_one] at this
    linarith

/-- The polynomial criterion for `χ = |a| / M` as a phase inequality for `t = |a| / r₊`. -/
private theorem kerr_mixedCriterion_iff_phase {β M a : ℝ} (hM : 0 < M) (ha : a ≠ 0)
    (h : |a| ≤ M) :
    (1 / 2 < |a| / M ∨
        1 < (1 + β ^ 2) * (|a| / M) ^ 2 * (3 - 4 * (|a| / M) ^ 2) ^ 2) ↔
      π / 2 < 6 * arctan (|a| / kerrOuterHorizon M a) + arctan |β| := by
  obtain ⟨hα0, hα1, hs⟩ := kerr_alpha hM ha h
  rw [mixedCriterion_iff_phase hα0 hα1 hs]
  constructor <;> intro h' <;> linarith

private theorem kerr_threshold_lt_iff_phase {β M a : ℝ} (hM : 0 < M) (ha : a ≠ 0)
    (h : |a| ≤ M) :
    kerrMixedThreshold β < |a| / M ↔
      π / 2 < 6 * arctan (|a| / kerrOuterHorizon M a) + arctan |β| := by
  rw [← kerr_mixedCriterion_iff_phase hM ha h,
    mixedCriterion_iff_sin_lt (div_pos (abs_pos.2 ha) hM) ((div_le_one hM).2 h)]
  exact Iff.rfl

private theorem kerr_phase_le_iff {β M a : ℝ} (hM : 0 < M) (ha : a ≠ 0) (h : |a| ≤ M) :
    6 * arctan (|a| / kerrOuterHorizon M a) + arctan |β| ≤ π / 2 ↔
      |a| / M ≤ kerrMixedThreshold β := by
  rw [← not_lt, ← not_lt, kerr_threshold_lt_iff_phase hM ha h]

private theorem kerr_phase_eq_iff {β M a : ℝ} (hM : 0 < M) (ha : a ≠ 0) (h : |a| ≤ M) :
    6 * arctan (|a| / kerrOuterHorizon M a) + arctan |β| = π / 2 ↔
      |a| / M = kerrMixedThreshold β := by
  obtain ⟨hα0, hα1, hs⟩ := kerr_alpha hM ha h
  unfold kerrMixedThreshold
  rw [← mixedThreshold_phase_eq_iff hα0 hα1 hs]
  constructor <;> intro h' <;> linarith

private theorem kerr_phase_second_iff {β M a : ℝ} (hM : 0 < M) (ha : a ≠ 0) (h : |a| ≤ M) :
    6 * arctan (|a| / kerrOuterHorizon M a) ≤ π / 2 + arctan |β| ↔
      |a| / M ≤ kerrMixedSecondThreshold β := by
  obtain ⟨hα0, hα1, hs⟩ := kerr_alpha hM ha h
  unfold kerrMixedSecondThreshold
  rw [← mixedSecondThreshold_phase_le_iff hα0 hα1 hs]
  constructor <;> intro h' <;> linarith

/-- The criterion fails for `a = 0`. -/
private theorem mixedCriterion_spin_zero (β M : ℝ) :
    ¬ (1 / 2 < |(0 : ℝ)| / M ∨
      1 < (1 + β ^ 2) * (|(0 : ℝ)| / M) ^ 2 * (3 - 4 * (|(0 : ℝ)| / M) ^ 2) ^ 2) := by
  norm_num

/-- A failed criterion means `|a|/M ≤ χ_c(β)`, including for `a = 0`. -/
private theorem le_threshold_of_not_criterion {β M a : ℝ} (hM : 0 < M) (h : |a| ≤ M)
    (hc : ¬ (1 / 2 < |a| / M ∨
        1 < (1 + β ^ 2) * (|a| / M) ^ 2 * (3 - 4 * (|a| / M) ^ 2) ^ 2)) :
    |a| / M ≤ kerrMixedThreshold β := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [abs_zero, zero_div]
    exact (kerrMixedThreshold_pos β).le
  · rw [mixedCriterion_iff_sin_lt (div_pos (abs_pos.2 ha) hM) ((div_le_one hM).2 h),
      not_lt] at hc
    exact hc

/-! ### 10. From slopes to chart points -/

private theorem abs_slope_lt {M a : ℝ} (hM : 0 < M) (ha : a ≠ 0) {x : Fin 4 → ℝ}
    (hr : kerrOuterHorizon M a < x 1) :
    |a * cos (x 2) / x 1| < |a| / kerrOuterHorizon M a := by
  have hrp := kerrOuterHorizon_pos hM a
  have hr0 : 0 < x 1 := hrp.trans hr
  rw [abs_div, abs_mul, abs_of_pos hr0]
  calc |a| * |cos (x 2)| / x 1 ≤ |a| / x 1 := by
        gcongr
        exact mul_le_of_le_one_right (abs_nonneg a) (abs_cos_le_one _)
    _ < |a| / kerrOuterHorizon M a := div_lt_div_of_pos_left (abs_pos.2 ha) hrp hr

private theorem kerrMixedInvariant_pos_of_slope_pos {β M a : ℝ} (hM : 0 < M)
    {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) (hr0 : 0 < x 1)
    (hq : 0 < mixedSextic β 1 (a * cos (x 2) / x 1)) : 0 < kerrMixedInvariant β M a x := by
  rw [kerrMixedInvariant_eq β M a hx, mixedSextic_eq_slope β _ hr0]
  exact div_pos (mul_pos (by positivity) (mul_pos (pow_pos hr0 6) hq)) (pow_pos hx.1 6)

/-- **Zero spin.** For `a = 0` the mixed invariant is `48 M² / r⁶ > 0` on the chart. -/
theorem kerrMixedInvariant_pos_of_spin_zero (β : ℝ) {M : ℝ} (hM : M ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M 0) : 0 < kerrMixedInvariant β M 0 x := by
  have hSig : 0 < kerrSigma 0 (x 1) (x 2) := hx.1
  have h2 : 0 < x 1 ^ 2 := by
    unfold kerrSigma at hSig
    simpa using hSig
  rw [kerrMixedInvariant_eq β M 0 hx,
    show mixedSextic β (x 1) (0 * cos (x 2)) = (x 1 ^ 2) ^ 3 by unfold mixedSextic; ring]
  exact div_pos (mul_pos (by positivity) (pow_pos h2 3)) (pow_pos hSig 6)

/-- An explicit radius strictly outside `r₊` at which a slope `|u| < |a| / r₊` is realised. -/
private theorem exists_radius_of_slope {a rp u : ℝ} (hrp : 0 < rp) (hu : |u| < |a| / rp) :
    ∃ r, rp < r ∧ |u| * r < |a| := by
  have hd : 0 < |a| - |u| * rp := by
    rw [lt_div_iff₀ hrp] at hu
    linarith
  have hu0 := abs_nonneg u
  have he : 0 < (|a| - |u| * rp) / (2 * (|u| + 1)) := by positivity
  have hmul : |u| * ((|a| - |u| * rp) / (2 * (|u| + 1))) < |a| - |u| * rp := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨rp + (|a| - |u| * rp) / (2 * (|u| + 1)), by linarith, ?_⟩
  rw [mul_add]
  linarith

private theorem exists_kerrMixedInvariant_neg_of_slope {β M a : ℝ} (hM : 0 < M) (ha : a ≠ 0)
    (h : |a| ≤ M) {u : ℝ} (hu : |u| < |a| / kerrOuterHorizon M a)
    (hq : mixedSextic β 1 u < 0) :
    ∃ x ∈ kerrDomain M a, kerrOuterHorizon M a < x 1 ∧ a * cos (x 2) = u * x 1 ∧
      kerrMixedInvariant β M a x < 0 := by
  have hrp := kerrOuterHorizon_pos hM a
  obtain ⟨r, hr, hur⟩ := exists_radius_of_slope hrp hu
  have hr0 : 0 < r := hrp.trans hr
  have haa : 0 < |a| := abs_pos.2 ha
  have hc : |u * r / a| < 1 := by
    rw [abs_div, abs_mul, abs_of_pos hr0, div_lt_one haa]
    exact hur
  rw [abs_lt] at hc
  have hcos : cos (arccos (u * r / a)) = u * r / a := cos_arccos hc.1.le hc.2.le
  have hy : a * cos (arccos (u * r / a)) = u * r := by
    rw [hcos]
    field_simp
  have hSigma : 0 < kerrSigma a r (arccos (u * r / a)) := by
    unfold kerrSigma
    positivity
  have hmem : (![0, r, arccos (u * r / a), 0] : Fin 4 → ℝ) ∈ kerrDomain M a := by
    change 0 < kerrSigma a r (arccos (u * r / a)) ∧ 0 < kerrDelta M a r ∧
      sin (arccos (u * r / a)) ≠ 0
    refine ⟨hSigma, kerrDelta_pos_of_outerHorizon_lt h hr, ?_⟩
    rw [sin_arccos]
    exact (Real.sqrt_pos.2 (by nlinarith)).ne'
  refine ⟨_, hmem, hr, hy, ?_⟩
  rw [kerrMixedInvariant_eq β M a hmem]
  change 48 * M ^ 2 * mixedSextic β r (a * cos (arccos (u * r / a))) /
    kerrSigma a r (arccos (u * r / a)) ^ 6 < 0
  rw [hy, mixedSextic_mul]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (pow_pos hr0 6) hq))
    (pow_pos hSigma 6)

/-! ### 11. Main theorems -/

/-- **Exact exterior sign-change threshold for `G + β P` on Kerr (polynomial form).**
For `0 < M` and `|a| ≤ M`, the mixed invariant is negative at some chart point strictly
outside the outer horizon iff `1/2 < |a|/M ∨ 1 < (1 + β²) (|a|/M)² (3 - 4 (|a|/M)²)²`. -/
theorem kerr_mixedInvariant_exterior_neg_iff {β M a : ℝ} (hM : 0 < M) (h : |a| ≤ M) :
    (∃ x ∈ kerrDomain M a, kerrOuterHorizon M a < x 1 ∧ kerrMixedInvariant β M a x < 0) ↔
      (1 / 2 < |a| / M ∨
        1 < (1 + β ^ 2) * (|a| / M) ^ 2 * (3 - 4 * (|a| / M) ^ 2) ^ 2) := by
  rcases eq_or_ne a 0 with rfl | ha
  · refine iff_of_false ?_ (mixedCriterion_spin_zero β M)
    rintro ⟨x, hx, -, hneg⟩
    exact lt_asymm (kerrMixedInvariant_pos_of_spin_zero β hM.ne' hx) hneg
  rw [kerr_mixedCriterion_iff_phase hM ha h]
  constructor
  · rintro ⟨x, hx, hr, hneg⟩
    by_contra hle
    exact lt_asymm (kerrMixedInvariant_pos_of_slope_pos hM hx ((kerrOuterHorizon_pos hM a).trans hr)
      (mixedSextic_one_pos (not_lt.1 hle) (abs_slope_lt hM ha hr))) hneg
  · intro hc
    obtain ⟨u, hu, hq⟩ := exists_mixedSextic_one_neg hc
    obtain ⟨x, hx, hr, -, hneg⟩ := exists_kerrMixedInvariant_neg_of_slope hM ha h hu hq
    exact ⟨x, hx, hr, hneg⟩

/-- **Strict positivity below the criterion.** If the polynomial criterion fails, the mixed
invariant is strictly positive at every chart point with `r ≥ r₊`. -/
theorem kerrMixedInvariant_pos_of_not_criterion {β M a : ℝ} (hM : 0 < M) (h : |a| ≤ M)
    (hc : ¬ (1 / 2 < |a| / M ∨
        1 < (1 + β ^ 2) * (|a| / M) ^ 2 * (3 - 4 * (|a| / M) ^ 2) ^ 2))
    {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) (hr : kerrOuterHorizon M a ≤ x 1) :
    0 < kerrMixedInvariant β M a x := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact kerrMixedInvariant_pos_of_spin_zero β hM.ne' hx
  rw [kerr_mixedCriterion_iff_phase hM ha h, not_lt] at hc
  have hr' := kerrOuterHorizon_lt_of_mem h hx hr
  exact kerrMixedInvariant_pos_of_slope_pos hM hx ((kerrOuterHorizon_pos hM a).trans hr')
    (mixedSextic_one_pos hc (abs_slope_lt hM ha hr'))

/-- **Trigonometric form of the threshold.** For `0 < M` and `|a| ≤ M`, the mixed invariant
is negative somewhere strictly outside the outer horizon iff
`sin (π/6 - arctan |β| / 3) < |a|/M`. -/
theorem kerr_mixedInvariant_exterior_neg_iff_threshold {β M a : ℝ} (hM : 0 < M)
    (h : |a| ≤ M) :
    (∃ x ∈ kerrDomain M a, kerrOuterHorizon M a < x 1 ∧ kerrMixedInvariant β M a x < 0) ↔
      kerrMixedThreshold β < |a| / M := by
  rw [kerr_mixedInvariant_exterior_neg_iff hM h]
  rcases eq_or_ne a 0 with rfl | ha
  · refine iff_of_false (mixedCriterion_spin_zero β M) ?_
    rw [abs_zero, zero_div]
    exact lt_asymm (kerrMixedThreshold_pos β)
  · exact mixedCriterion_iff_sin_lt (div_pos (abs_pos.2 ha) hM) ((div_le_one hM).2 h)

/-- **At or below the threshold** the mixed invariant is strictly positive at every chart
point with `r ≥ r₊`. -/
theorem kerrMixedInvariant_pos_of_le_threshold {β M a : ℝ} (hM : 0 < M)
    (h : |a| ≤ M) (hχ : |a| / M ≤ kerrMixedThreshold β)
    {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) (hr : kerrOuterHorizon M a ≤ x 1) :
    0 < kerrMixedInvariant β M a x := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact kerrMixedInvariant_pos_of_spin_zero β hM.ne' hx
  refine kerrMixedInvariant_pos_of_not_criterion hM h ?_ hx hr
  rw [mixedCriterion_iff_sin_lt (div_pos (abs_pos.2 ha) hM) ((div_le_one hM).2 h)]
  exact not_lt.2 hχ

/-- **Equality case**: at `|a|/M = sin (π/6 - arctan |β| / 3)` the mixed invariant is
strictly positive at every chart point with `r ≥ r₊`. -/
theorem kerrMixedInvariant_pos_at_threshold {β M a : ℝ} (hM : 0 < M)
    (h : |a| ≤ M) (hχ : |a| / M = kerrMixedThreshold β)
    {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) (hr : kerrOuterHorizon M a ≤ x 1) :
    0 < kerrMixedInvariant β M a x :=
  kerrMixedInvariant_pos_of_le_threshold hM h hχ.le hx hr

/-- **The `β = 0` case for the Kretschmann scalar.** For `0 < M` and `|a| ≤ M`, `K` is negative
at some chart point strictly outside the outer horizon iff `|a|/M > 1/2`. -/
theorem kerr_kretschmann_exterior_neg_iff {M a : ℝ} (hM : 0 < M) (h : |a| ≤ M) :
    (∃ x ∈ kerrDomain M a, kerrOuterHorizon M a < x 1 ∧ (kerrMetric M a).kretschmann x < 0) ↔
      1 / 2 < |a| / M := by
  rw [← kerrMixedThreshold_zero, ← kerr_mixedInvariant_exterior_neg_iff_threshold hM h]
  refine exists_congr fun x => and_congr_right fun hx => ?_
  rw [kerrMixedInvariant_def, kerr_gaussBonnetDensity_eq_kretschmann M a hx, zero_mul,
    add_zero]

/-- **Criterion (6') on Kerr**: negativity in the strict exterior iff
`|a|/M > 1/2 ∨ β² χ² (3 - 4χ²)² > (1 - χ²)(1 - 4χ²)²` with `χ = |a|/M`. -/
theorem kerr_mixedInvariant_exterior_neg_iff' {β M a : ℝ} (hM : 0 < M) (h : |a| ≤ M) :
    (∃ x ∈ kerrDomain M a, kerrOuterHorizon M a < x 1 ∧ kerrMixedInvariant β M a x < 0) ↔
      (1 / 2 < |a| / M ∨
        (1 - (|a| / M) ^ 2) * (1 - 4 * (|a| / M) ^ 2) ^ 2 <
          β ^ 2 * (|a| / M) ^ 2 * (3 - 4 * (|a| / M) ^ 2) ^ 2) := by
  rw [kerr_mixedInvariant_exterior_neg_iff hM h, mixedCriterion_iff']

/-! ### 12. Unfolded statements for citation -/

/-- `G + β P = 48 M² Q_β(r, a cos θ) / Σ⁶` on `kerrDomain M a`, written without
`kerrMixedInvariant`. -/
theorem kerr_gaussBonnet_add_pontryagin_eq (β M a : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).gaussBonnetDensity x + β * kerrPontryagin M a x =
      48 * M ^ 2 * mixedSextic β (x 1) (a * Real.cos (x 2)) /
        kerrSigma a (x 1) (x 2) ^ 6 := by
  rw [← kerrMixedInvariant_def]
  exact kerrMixedInvariant_eq β M a hx

/-- `kerr_mixedInvariant_exterior_neg_iff` written without `kerrMixedInvariant`. -/
theorem kerr_gaussBonnet_add_pontryagin_exterior_neg_iff {β M a : ℝ} (hM : 0 < M)
    (h : |a| ≤ M) :
    (∃ x ∈ kerrDomain M a, kerrOuterHorizon M a < x 1 ∧
        (kerrMetric M a).gaussBonnetDensity x + β * kerrPontryagin M a x < 0) ↔
      (1 / 2 < |a| / M ∨
        1 < (1 + β ^ 2) * (|a| / M) ^ 2 * (3 - 4 * (|a| / M) ^ 2) ^ 2) := by
  simp_rw [← kerrMixedInvariant_def]
  exact kerr_mixedInvariant_exterior_neg_iff hM h

/-- `kerr_mixedInvariant_exterior_neg_iff_threshold` written without `kerrMixedInvariant`. -/
theorem kerr_gaussBonnet_add_pontryagin_exterior_neg_iff_threshold {β M a : ℝ} (hM : 0 < M)
    (h : |a| ≤ M) :
    (∃ x ∈ kerrDomain M a, kerrOuterHorizon M a < x 1 ∧
        (kerrMetric M a).gaussBonnetDensity x + β * kerrPontryagin M a x < 0) ↔
      kerrMixedThreshold β < |a| / M := by
  simp_rw [← kerrMixedInvariant_def]
  exact kerr_mixedInvariant_exterior_neg_iff_threshold hM h

/-- `kerrMixedInvariant_pos_of_le_threshold` written without `kerrMixedInvariant`. -/
theorem kerr_gaussBonnet_add_pontryagin_pos_of_le_threshold {β M a : ℝ} (hM : 0 < M)
    (h : |a| ≤ M) (hχ : |a| / M ≤ kerrMixedThreshold β)
    {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) (hr : kerrOuterHorizon M a ≤ x 1) :
    0 < (kerrMetric M a).gaussBonnetDensity x + β * kerrPontryagin M a x := by
  rw [← kerrMixedInvariant_def]
  exact kerrMixedInvariant_pos_of_le_threshold hM h hχ hx hr

/-! ### 13. Closed exterior including horizon and axis (chart-free) -/

private theorem abs_slope_le {a rp r y : ℝ} (hrp : 0 < rp) (hr : rp ≤ r) (hy : |y| ≤ |a|) :
    |y / r| ≤ |a| / rp := by
  have hr0 : 0 < r := hrp.trans_le hr
  rw [abs_div, abs_of_pos hr0, div_le_div_iff₀ hr0 hrp]
  nlinarith [mul_le_mul_of_nonneg_right hy hrp.le, mul_le_mul_of_nonneg_left hr (abs_nonneg a)]

private theorem slope_eq_iff {a rp r y : ℝ} (hrp : 0 < rp) (ha : 0 < |a|) (hr : rp ≤ r)
    (hy : |y| ≤ |a|) : y / r = |a| / rp ↔ r = rp ∧ y = |a| := by
  have hr0 : 0 < r := hrp.trans_le hr
  constructor
  · intro e
    rw [div_eq_div_iff hr0.ne' hrp.ne'] at e
    have hy' : y ≤ |a| := (le_abs_self y).trans hy
    have h1 : y * rp ≤ |a| * rp := mul_le_mul_of_nonneg_right hy' hrp.le
    have hrr : r = rp := by
      by_contra hne
      have hlt : rp < r := lt_of_le_of_ne hr (Ne.symm hne)
      have := mul_lt_mul_of_pos_left hlt ha
      linarith
    refine ⟨hrr, ?_⟩
    rw [hrr] at e
    exact mul_right_cancel₀ hrp.ne' e
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

private theorem slope_eq_neg_iff {a rp r y : ℝ} (hrp : 0 < rp) (ha : 0 < |a|) (hr : rp ≤ r)
    (hy : |y| ≤ |a|) : y / r = -(|a| / rp) ↔ r = rp ∧ y = -|a| := by
  have key := slope_eq_iff hrp ha hr (y := -y) (by rwa [abs_neg])
  rw [neg_div] at key
  constructor
  · intro e
    obtain ⟨h1, h2⟩ := key.1 (by rw [e, neg_neg])
    exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩
    have := key.2 ⟨h1, by linarith⟩
    linarith

/-- **Closed-exterior nonnegativity (polynomial form).** If `|a|/M ≤ χ_c(β)`, then
`Q_β(r, y) ≥ 0` whenever `r ≥ r₊` and `|y| ≤ |a|`. This includes the horizon `r = r₊` and the
axis `|y| = |a|`, which are not in `kerrDomain`. -/
theorem mixedSextic_nonneg_of_le_threshold {β M a r y : ℝ} (hM : 0 < M) (h : |a| ≤ M)
    (hχ : |a| / M ≤ kerrMixedThreshold β) (hr : kerrOuterHorizon M a ≤ r)
    (hy : |y| ≤ |a|) : 0 ≤ mixedSextic β r y := by
  have hrp := kerrOuterHorizon_pos hM a
  have hr0 : 0 < r := hrp.trans_le hr
  rw [mixedSextic_eq_slope β y hr0]
  rcases eq_or_ne a 0 with rfl | ha
  · have hy0 : y = 0 := by simpa using hy
    rw [hy0, zero_div, show mixedSextic β 1 0 = 1 by unfold mixedSextic; ring]
    positivity
  · exact mul_nonneg (pow_pos hr0 6).le (mixedSextic_one_nonneg
      ((kerr_phase_le_iff hM ha h).2 hχ) (abs_slope_le hrp hr hy))

/-- `mixedSextic_nonneg_of_le_threshold` with the hypothesis written as a failed polynomial
criterion. -/
theorem mixedSextic_nonneg_of_not_criterion {β M a r y : ℝ} (hM : 0 < M) (h : |a| ≤ M)
    (hc : ¬ (1 / 2 < |a| / M ∨
        1 < (1 + β ^ 2) * (|a| / M) ^ 2 * (3 - 4 * (|a| / M) ^ 2) ^ 2))
    (hr : kerrOuterHorizon M a ≤ r) (hy : |y| ≤ |a|) : 0 ≤ mixedSextic β r y :=
  mixedSextic_nonneg_of_le_threshold hM h (le_threshold_of_not_criterion hM h hc) hr hy

/-- **Exact zero set on the closed exterior.** If `|a|/M ≤ χ_c(β)`, `r ≥ r₊` and `|y| ≤ |a|`,
then `Q_β(r, y) = 0` iff `|a|/M = χ_c(β)`, `r = r₊`, and `y` is the pole value `|a|` (when
`β ≥ 0`) or `-|a|` (when `β ≤ 0`). For `β ≠ 0` this is the single pole with
`sign y = sign β`; for `β = 0` both poles. -/
theorem mixedSextic_eq_zero_iff_of_le_threshold {β M a r y : ℝ} (hM : 0 < M) (h : |a| ≤ M)
    (hχ : |a| / M ≤ kerrMixedThreshold β) (hr : kerrOuterHorizon M a ≤ r)
    (hy : |y| ≤ |a|) :
    mixedSextic β r y = 0 ↔
      |a| / M = kerrMixedThreshold β ∧ r = kerrOuterHorizon M a ∧
        ((y = |a| ∧ 0 ≤ β) ∨ (y = -|a| ∧ β ≤ 0)) := by
  have hrp := kerrOuterHorizon_pos hM a
  have hr0 : 0 < r := hrp.trans_le hr
  rcases eq_or_ne a 0 with rfl | ha
  · have hy0 : y = 0 := by simpa using hy
    rw [hy0]
    refine iff_of_false ?_ ?_
    · rw [show mixedSextic β r 0 = r ^ 6 by unfold mixedSextic; ring]
      exact (pow_pos hr0 6).ne'
    · rintro ⟨hχ', -⟩
      rw [abs_zero, zero_div] at hχ'
      exact (kerrMixedThreshold_pos β).ne hχ'
  have haa : 0 < |a| := abs_pos.2 ha
  rw [mixedSextic_eq_slope β y hr0, mul_eq_zero, or_iff_right (pow_pos hr0 6).ne',
    mixedSextic_one_eq_zero_iff ((kerr_phase_le_iff hM ha h).2 hχ) (abs_slope_le hrp hr hy),
    kerr_phase_eq_iff hM ha h, slope_eq_iff hrp haa hr hy, slope_eq_neg_iff hrp haa hr hy]
  tauto

/-- **Strict positivity strictly below the threshold**, on the closed exterior. -/
theorem mixedSextic_pos_of_lt_threshold {β M a r y : ℝ} (hM : 0 < M) (h : |a| ≤ M)
    (hχ : |a| / M < kerrMixedThreshold β) (hr : kerrOuterHorizon M a ≤ r)
    (hy : |y| ≤ |a|) : 0 < mixedSextic β r y :=
  lt_of_le_of_ne (mixedSextic_nonneg_of_le_threshold hM h hχ.le hr hy) fun h0 =>
    hχ.ne ((mixedSextic_eq_zero_iff_of_le_threshold hM h hχ.le hr hy).1 h0.symm).1

/-- **Strict positivity off the horizon pole**, at or below the threshold, on the closed
exterior. -/
theorem mixedSextic_pos_of_le_threshold_of_not_pole {β M a r y : ℝ} (hM : 0 < M)
    (h : |a| ≤ M) (hχ : |a| / M ≤ kerrMixedThreshold β) (hr : kerrOuterHorizon M a ≤ r)
    (hy : |y| ≤ |a|)
    (hpole : ¬ (r = kerrOuterHorizon M a ∧ ((y = |a| ∧ 0 ≤ β) ∨ (y = -|a| ∧ β ≤ 0)))) :
    0 < mixedSextic β r y :=
  lt_of_le_of_ne (mixedSextic_nonneg_of_le_threshold hM h hχ hr hy) fun h0 =>
    hpole ((mixedSextic_eq_zero_iff_of_le_threshold hM h hχ hr hy).1 h0.symm).2

/-- **Horizon-pole zero at the threshold, `β ≥ 0`**: `Q_β(r₊, |a|) = 0`. -/
theorem mixedSextic_outerHorizon_eq_zero_of_nonneg {β M a : ℝ} (hM : 0 < M) (h : |a| ≤ M)
    (hχ : |a| / M = kerrMixedThreshold β) (hβ : 0 ≤ β) :
    mixedSextic β (kerrOuterHorizon M a) |a| = 0 :=
  (mixedSextic_eq_zero_iff_of_le_threshold hM h hχ.le le_rfl (abs_abs a).le).2
    ⟨hχ, rfl, Or.inl ⟨rfl, hβ⟩⟩

/-- **Horizon-pole zero at the threshold, `β ≤ 0`**: `Q_β(r₊, -|a|) = 0`. -/
theorem mixedSextic_outerHorizon_eq_zero_of_nonpos {β M a : ℝ} (hM : 0 < M) (h : |a| ≤ M)
    (hχ : |a| / M = kerrMixedThreshold β) (hβ : β ≤ 0) :
    mixedSextic β (kerrOuterHorizon M a) (-|a|) = 0 :=
  (mixedSextic_eq_zero_iff_of_le_threshold hM h hχ.le le_rfl (by rw [abs_neg, abs_abs])).2
    ⟨hχ, rfl, Or.inr ⟨rfl, hβ⟩⟩

/-! ### 14. Location of the negative region

In the orientation of `kerrPontryagin` (`P = -96 I J`), the first negative cap lies on the
side `β · a cos θ > 0`. -/

/-- **Location, `β ≥ 0`.** Above the threshold, a negative witness exists with
`a cos θ > 0`. -/
theorem exists_kerrMixedInvariant_neg_of_nonneg {β M a : ℝ} (hM : 0 < M) (h : |a| ≤ M)
    (hβ : 0 ≤ β) (hc : kerrMixedThreshold β < |a| / M) :
    ∃ x ∈ kerrDomain M a, kerrOuterHorizon M a < x 1 ∧ 0 < a * cos (x 2) ∧
      kerrMixedInvariant β M a x < 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [abs_zero, zero_div] at hc
    exact absurd hc (lt_asymm (kerrMixedThreshold_pos β))
  obtain ⟨u, hu0, hut, hq⟩ :=
    exists_mixedSextic_one_neg_of_nonneg hβ ((kerr_threshold_lt_iff_phase hM ha h).1 hc)
  obtain ⟨x, hx, hr, hy, hneg⟩ :=
    exists_kerrMixedInvariant_neg_of_slope hM ha h (by rwa [abs_of_pos hu0]) hq
  refine ⟨x, hx, hr, ?_, hneg⟩
  rw [hy]
  exact mul_pos hu0 ((kerrOuterHorizon_pos hM a).trans hr)

/-- **Location, `β ≤ 0`.** Above the threshold, a negative witness exists with
`a cos θ < 0`. -/
theorem exists_kerrMixedInvariant_neg_of_nonpos {β M a : ℝ} (hM : 0 < M) (h : |a| ≤ M)
    (hβ : β ≤ 0) (hc : kerrMixedThreshold β < |a| / M) :
    ∃ x ∈ kerrDomain M a, kerrOuterHorizon M a < x 1 ∧ a * cos (x 2) < 0 ∧
      kerrMixedInvariant β M a x < 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [abs_zero, zero_div] at hc
    exact absurd hc (lt_asymm (kerrMixedThreshold_pos β))
  have hc' := (kerr_threshold_lt_iff_phase hM ha h).1 hc
  rw [← abs_neg β] at hc'
  obtain ⟨u, hu0, hut, hq⟩ := exists_mixedSextic_one_neg_of_nonneg (neg_nonneg.2 hβ) hc'
  rw [← mixedSextic_neg] at hq
  obtain ⟨x, hx, hr, hy, hneg⟩ :=
    exists_kerrMixedInvariant_neg_of_slope hM ha h (u := -u) (by rwa [abs_neg, abs_of_pos hu0]) hq
  refine ⟨x, hx, hr, ?_, hneg⟩
  rw [hy]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.2 hu0) ((kerrOuterHorizon_pos hM a).trans hr)

/-- **Location in `θ`.** If `a β > 0`, or `a > 0` and `β ≥ 0`, then above the threshold a
negative witness exists in the hemisphere `cos θ > 0`. -/
theorem exists_kerrMixedInvariant_neg_cos_pos {β M a : ℝ} (hM : 0 < M) (h : |a| ≤ M)
    (hab : 0 < a * β ∨ (0 < a ∧ 0 ≤ β)) (hc : kerrMixedThreshold β < |a| / M) :
    ∃ x ∈ kerrDomain M a, kerrOuterHorizon M a < x 1 ∧ 0 < cos (x 2) ∧
      kerrMixedInvariant β M a x < 0 := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hβ : β < 0 := by
      rcases hab with hab | ⟨ha', -⟩
      · nlinarith
      · linarith
    obtain ⟨x, hx, hr, hy, hneg⟩ := exists_kerrMixedInvariant_neg_of_nonpos hM h hβ.le hc
    exact ⟨x, hx, hr, by nlinarith, hneg⟩
  · simp at hab
  · have hβ : 0 ≤ β := by
      rcases hab with hab | ⟨-, hβ0⟩
      · nlinarith
      · exact hβ0
    obtain ⟨x, hx, hr, hy, hneg⟩ := exists_kerrMixedInvariant_neg_of_nonneg hM h hβ hc
    exact ⟨x, hx, hr, by nlinarith, hneg⟩

/-- **No negativity on the opposite side up to the second threshold.** If
`|a|/M ≤ sin (π/6 + arctan |β| / 3)`, the mixed invariant is strictly positive at every chart
point with `r ≥ r₊` and `β · a cos θ ≤ 0`. -/
theorem kerrMixedInvariant_pos_of_mul_nonpos {β M a : ℝ} (hM : 0 < M) (h : |a| ≤ M)
    (hχ : |a| / M ≤ kerrMixedSecondThreshold β) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (hr : kerrOuterHorizon M a ≤ x 1) (hy : β * (a * cos (x 2)) ≤ 0) :
    0 < kerrMixedInvariant β M a x := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact kerrMixedInvariant_pos_of_spin_zero β hM.ne' hx
  have hr' := kerrOuterHorizon_lt_of_mem h hx hr
  have hr0 := (kerrOuterHorizon_pos hM a).trans hr'
  refine kerrMixedInvariant_pos_of_slope_pos hM hx hr0
    (mixedSextic_one_pos_of_mul_nonpos ((kerr_phase_second_iff hM ha h).2 hχ)
      (abs_slope_lt hM ha hr') ?_)
  rw [← mul_div_assoc]
  exact div_nonpos_of_nonpos_of_nonneg hy hr0.le

/-- **Hemisphere form.** If `a β ≥ 0` and `|a|/M ≤ sin (π/6 + arctan |β| / 3)`, the mixed
invariant is strictly positive at every chart point with `r ≥ r₊` and `cos θ ≤ 0`. -/
theorem kerrMixedInvariant_pos_of_cos_nonpos {β M a : ℝ} (hM : 0 < M) (h : |a| ≤ M)
    (hab : 0 ≤ a * β) (hχ : |a| / M ≤ kerrMixedSecondThreshold β) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) (hr : kerrOuterHorizon M a ≤ x 1) (hcos : cos (x 2) ≤ 0) :
    0 < kerrMixedInvariant β M a x :=
  kerrMixedInvariant_pos_of_mul_nonpos hM h hχ hx hr (by
    rw [show β * (a * cos (x 2)) = a * β * cos (x 2) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos hab hcos)

/-! ### 15. Openness -/

/-- The negative set of the mixed invariant in the strict exterior is open. -/
theorem isOpen_kerrMixedInvariant_neg (β : ℝ) {M : ℝ} (hM : M ≠ 0) (a : ℝ) :
    IsOpen {x : Fin 4 → ℝ | x ∈ kerrDomain M a ∧ kerrOuterHorizon M a < x 1 ∧
      kerrMixedInvariant β M a x < 0} := by
  have hset : {x : Fin 4 → ℝ | x ∈ kerrDomain M a ∧ kerrOuterHorizon M a < x 1 ∧
      kerrMixedInvariant β M a x < 0} = kerrDomain M a ∩ ({x | kerrOuterHorizon M a < x 1} ∩
        {x | mixedSextic β (x 1) (a * cos (x 2)) < 0}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    refine and_congr_right fun hx => and_congr_right fun _ => ?_
    rw [kerrMixedInvariant_eq β M a hx, div_lt_iff₀ (pow_pos hx.1 6), zero_mul]
    have hc : 0 < 48 * M ^ 2 := by positivity
    constructor <;> intro h' <;> nlinarith
  rw [hset]
  refine (isOpen_kerrDomain M a).inter ((isOpen_lt continuous_const (continuous_apply 1)).inter
    (isOpen_lt ?_ continuous_const))
  unfold mixedSextic
  fun_prop

end PseudoRiemannian
