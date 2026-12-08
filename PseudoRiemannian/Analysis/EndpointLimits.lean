import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Endpoint Limits for FLRW Whole Histories

This file proves the endpoint limit theorems for the volume-velocity variable `a² ȧ` in 4D FLRW
cosmologies as the scale factor approaches a bang or crunch (`a → 0`):

1. **Friedmann identity for `(a² ȧ)²`** (`flrw_a2adot_sq_eq`):
   from `3 (ȧ² / a² + k / a²) = κ² ρ + Λ` with `a ≠ 0`,
   `(a² ȧ)² = (κ² / 3) a⁶ ρ + (Λ / 3) a⁶ - k a⁴`.
2. **Dust + radiation bang endpoint limit** (`dust_radiation_a2adot_sq_tendsto_zero`,
   `dust_radiation_a2adot_tendsto_zero`):
   for `ρ = ρ_m0 / a³ + ρ_r0 / a⁴`, as `a → 0` along any filter `l`, `(a² ȧ)² → 0` and `a² ȧ → 0`.
3. **Free homogeneous scalar momentum conservation** (`freeScalar_momentum_const`):
   on a convex set `s ⊆ ℝ`, if `a, φ` are `C²` and `(a³ φ̇)' = 0` on `s` (the massless FLRW
   Klein–Gordon equation from `flrw_kleinGordon_iff`), then `a³ φ̇` is constant on `s`.
4. **Kinetic-scalar end limit** (`kinetic_scalar_a2adot_sq_tendsto`,
   `kinetic_scalar_abs_a2adot_tendsto`, `kinetic_scalar_a2adot_tendsto_pos`,
   `kinetic_scalar_a2adot_tendsto_neg`):
   for a kinetic scalar (`a³ φ̇ = c_φ`) together with dust, radiation, curvature `k`, and
   cosmological constant `Λ`, as `a → 0` along `l`:
   * `(a² ȧ)² → κ² c_φ² / 6`,
   * `|a² ȧ| → √(κ² c_φ² / 6)`,
   * on an expanding branch (`0 ≤ ȧ` eventually), `a² ȧ → +√(κ² c_φ² / 6)`,
   * on a contracting branch (`ȧ ≤ 0` eventually), `a² ȧ → -√(κ² c_φ² / 6)`.
-/

namespace PseudoRiemannian.Analysis

open Filter

/-! ### 1. Friedmann identity for `(a² ȧ)²` -/

/-- Algebraic rearrangement of the unit-lapse FLRW Friedmann equation for `(a² ȧ)²`:
if `a t ≠ 0` and `3 (ȧ² / a² + k / a²) = κ² ρ + Λ`, then
`(a² ȧ)² = (κ² / 3) a⁶ ρ + (Λ / 3) a⁶ - k a⁴`. -/
theorem flrw_a2adot_sq_eq {a ρ : ℝ → ℝ} {κ Λ k t : ℝ} (ha : a t ≠ 0)
    (hF : 3 * (deriv a t ^ 2 / a t ^ 2 + k / a t ^ 2) = κ ^ 2 * ρ t + Λ) :
    (a t ^ 2 * deriv a t) ^ 2 = (κ ^ 2 / 3) * a t ^ 6 * ρ t + (Λ / 3) * a t ^ 6 - k * a t ^ 4 := by
  have hmul := congrArg (fun z => z * (a t ^ 6 / 3)) hF
  have hlhs :
      3 * (deriv a t ^ 2 / a t ^ 2 + k / a t ^ 2) * (a t ^ 6 / 3) =
        (a t ^ 2 * deriv a t) ^ 2 + k * a t ^ 4 := by
    field_simp [ha]
  have hrhs :
      (κ ^ 2 * ρ t + Λ) * (a t ^ 6 / 3) =
        (κ ^ 2 / 3) * a t ^ 6 * ρ t + (Λ / 3) * a t ^ 6 := by
    ring
  linarith

/-! ### 2. Dust + radiation bang endpoint limit (`a² ȧ → 0`) -/

/-- For an FLRW cosmology with dust (`ρ_m0 / a³`), radiation (`ρ_r0 / a⁴`), spatial curvature `k`,
and cosmological constant `Λ`, as `a t → 0` along a filter `l`, `(a² ȧ)² → 0`. -/
theorem dust_radiation_a2adot_sq_tendsto_zero {κ Λ k ρ_m0 ρ_r0 : ℝ} {l : Filter ℝ} {a : ℝ → ℝ}
    (ha0 : Tendsto a l (nhds 0))
    (hne : ∀ᶠ t in l, a t ≠ 0)
    (hF : ∀ᶠ t in l,
      3 * (deriv a t ^ 2 / a t ^ 2 + k / a t ^ 2) =
        κ ^ 2 * (ρ_m0 / a t ^ 3 + ρ_r0 / a t ^ 4) + Λ) :
    Tendsto (fun t => (a t ^ 2 * deriv a t) ^ 2) l (nhds 0) := by
  have hpoly :
      Tendsto
        (fun t =>
          (κ ^ 2 / 3) * ρ_m0 * a t ^ 3 + (κ ^ 2 / 3) * ρ_r0 * a t ^ 2 +
            (Λ / 3) * a t ^ 6 - k * a t ^ 4)
        l (nhds 0) := by
    have h1 : Tendsto (fun t => (κ ^ 2 / 3) * ρ_m0 * a t ^ 3) l (nhds 0) := by
      simpa using (ha0.pow 3).const_mul ((κ ^ 2 / 3) * ρ_m0)
    have h2 : Tendsto (fun t => (κ ^ 2 / 3) * ρ_r0 * a t ^ 2) l (nhds 0) := by
      simpa using (ha0.pow 2).const_mul ((κ ^ 2 / 3) * ρ_r0)
    have h3 : Tendsto (fun t => (Λ / 3) * a t ^ 6) l (nhds 0) := by
      simpa using (ha0.pow 6).const_mul (Λ / 3)
    have h4 : Tendsto (fun t => k * a t ^ 4) l (nhds 0) := by
      simpa using (ha0.pow 4).const_mul k
    simpa using ((h1.add h2).add h3).sub h4
  refine hpoly.congr' ?_
  filter_upwards [hne, hF] with t hta hFt
  have hid := flrw_a2adot_sq_eq (ρ := fun u => ρ_m0 / a u ^ 3 + ρ_r0 / a u ^ 4) hta hFt
  rw [hid]
  field_simp [hta]

/-- For an FLRW cosmology with dust (`ρ_m0 / a³`), radiation (`ρ_r0 / a⁴`), spatial curvature `k`,
and cosmological constant `Λ`, as `a t → 0` along a filter `l`, `a² ȧ → 0`. -/
theorem dust_radiation_a2adot_tendsto_zero {κ Λ k ρ_m0 ρ_r0 : ℝ} {l : Filter ℝ} {a : ℝ → ℝ}
    (ha0 : Tendsto a l (nhds 0))
    (hne : ∀ᶠ t in l, a t ≠ 0)
    (hF : ∀ᶠ t in l,
      3 * (deriv a t ^ 2 / a t ^ 2 + k / a t ^ 2) =
        κ ^ 2 * (ρ_m0 / a t ^ 3 + ρ_r0 / a t ^ 4) + Λ) :
    Tendsto (fun t => a t ^ 2 * deriv a t) l (nhds 0) := by
  have hsq := dust_radiation_a2adot_sq_tendsto_zero ha0 hne hF
  have habs : Tendsto (fun t => |a t ^ 2 * deriv a t|) l (nhds 0) := by
    have hsqrt : Tendsto (fun t => Real.sqrt ((a t ^ 2 * deriv a t) ^ 2)) l (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)

/-! ### 3. Free (massless) homogeneous scalar momentum conservation (`a³ φ̇ = const`) -/

/-- Conservation of homogeneous scalar momentum `a³ φ̇ = const` on any convex set `s ⊆ ℝ`:
if `a, φ : ℝ → ℝ` are `C²` and satisfy the massless FLRW Klein–Gordon equation
`deriv (fun u => a u ^ 3 * deriv φ u) t = 0` for all `t ∈ s`, then `a³ φ̇` is constant on `s`. -/
theorem freeScalar_momentum_const {a φ : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (ha : ContDiff ℝ 2 a) (hφ : ContDiff ℝ 2 φ)
    (hKG : ∀ t ∈ s, deriv (fun u => a u ^ 3 * deriv φ u) t = 0) :
    ∃ c : ℝ, ∀ t ∈ s, a t ^ 3 * deriv φ t = c := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨0, fun _ ht => ht.elim⟩
  · let f : ℝ → ℝ := fun u => a u ^ 3 * deriv φ u
    have hdiff_a : Differentiable ℝ a := ha.differentiable (by norm_num)
    have hdiff_φ' : Differentiable ℝ (deriv φ) :=
      ((contDiff_succ_iff_deriv.mp hφ).2.2).differentiable one_ne_zero
    have hdiff : Differentiable ℝ f := (hdiff_a.pow 3).mul hdiff_φ'
    have hEq : ∀ {x y : ℝ}, x ∈ s → y ∈ s → x < y → f x = f y := by
      intro x y hx hy hxy
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hxy
        hdiff.continuous.continuousOn hdiff.differentiableOn
      have hcs : c ∈ s := hs.ordConnected.out hx hy ⟨le_of_lt hc.1, le_of_lt hc.2⟩
      rw [hKG c hcs] at hslope
      have hsub : f y - f x = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hxy.ne')
      linarith
    refine ⟨f t₀, fun t ht => ?_⟩
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · exact hEq ht ht₀ hlt
    · rfl
    · exact (hEq ht₀ ht hgt).symm

/-! ### 4. Kinetic-scalar end limit (`(a² ȧ)² → κ² (a³ φ̇)² / 6`) -/

/-- For an FLRW cosmology with a kinetic scalar (`a³ φ̇ = c_φ`), dust (`ρ_m0 / a³`),
radiation (`ρ_r0 / a⁴`), spatial curvature `k`, and cosmological constant `Λ`, as `a t → 0`
along a filter `l`, `(a² ȧ)² → κ² c_φ² / 6`. -/
theorem kinetic_scalar_a2adot_sq_tendsto {κ Λ k ρ_m0 ρ_r0 c_φ : ℝ} {l : Filter ℝ} {a φ : ℝ → ℝ}
    (ha0 : Tendsto a l (nhds 0))
    (hne : ∀ᶠ t in l, a t ≠ 0)
    (hmom : ∀ᶠ t in l, a t ^ 3 * deriv φ t = c_φ)
    (hF : ∀ᶠ t in l,
      3 * (deriv a t ^ 2 / a t ^ 2 + k / a t ^ 2) =
        κ ^ 2 * (deriv φ t ^ 2 / 2 + ρ_m0 / a t ^ 3 + ρ_r0 / a t ^ 4) + Λ) :
    Tendsto (fun t => (a t ^ 2 * deriv a t) ^ 2) l (nhds (κ ^ 2 * c_φ ^ 2 / 6)) := by
  have hpoly :
      Tendsto
        (fun t =>
          κ ^ 2 * c_φ ^ 2 / 6 + (κ ^ 2 / 3) * ρ_m0 * a t ^ 3 + (κ ^ 2 / 3) * ρ_r0 * a t ^ 2 +
            (Λ / 3) * a t ^ 6 - k * a t ^ 4)
        l (nhds (κ ^ 2 * c_φ ^ 2 / 6)) := by
    have h0 : Tendsto (fun _ : ℝ => κ ^ 2 * c_φ ^ 2 / 6) l (nhds (κ ^ 2 * c_φ ^ 2 / 6)) :=
      tendsto_const_nhds
    have h1 : Tendsto (fun t => (κ ^ 2 / 3) * ρ_m0 * a t ^ 3) l (nhds 0) := by
      simpa using (ha0.pow 3).const_mul ((κ ^ 2 / 3) * ρ_m0)
    have h2 : Tendsto (fun t => (κ ^ 2 / 3) * ρ_r0 * a t ^ 2) l (nhds 0) := by
      simpa using (ha0.pow 2).const_mul ((κ ^ 2 / 3) * ρ_r0)
    have h3 : Tendsto (fun t => (Λ / 3) * a t ^ 6) l (nhds 0) := by
      simpa using (ha0.pow 6).const_mul (Λ / 3)
    have h4 : Tendsto (fun t => k * a t ^ 4) l (nhds 0) := by
      simpa using (ha0.pow 4).const_mul k
    simpa using (((h0.add h1).add h2).add h3).sub h4
  refine hpoly.congr' ?_
  filter_upwards [hne, hmom, hF] with t hta hmt hFt
  have hid :=
    flrw_a2adot_sq_eq (ρ := fun u => deriv φ u ^ 2 / 2 + ρ_m0 / a u ^ 3 + ρ_r0 / a u ^ 4) hta hFt
  rw [hid]
  have hsq : a t ^ 6 * deriv φ t ^ 2 = c_φ ^ 2 := by
    calc
      a t ^ 6 * deriv φ t ^ 2 = (a t ^ 3 * deriv φ t) ^ 2 := by ring
      _ = c_φ ^ 2 := by rw [hmt]
  have halg :
      (κ ^ 2 / 3) * a t ^ 6 * (deriv φ t ^ 2 / 2 + ρ_m0 / a t ^ 3 + ρ_r0 / a t ^ 4) +
          (Λ / 3) * a t ^ 6 - k * a t ^ 4 =
        κ ^ 2 * (a t ^ 6 * deriv φ t ^ 2) / 6 + (κ ^ 2 / 3) * ρ_m0 * a t ^ 3 +
          (κ ^ 2 / 3) * ρ_r0 * a t ^ 2 + (Λ / 3) * a t ^ 6 - k * a t ^ 4 := by
    field_simp [hta]
    ring
  rw [halg, hsq]

/-- Under the hypotheses of `kinetic_scalar_a2adot_sq_tendsto`,
`|a² ȧ| → √(κ² c_φ² / 6)`. -/
theorem kinetic_scalar_abs_a2adot_tendsto {κ Λ k ρ_m0 ρ_r0 c_φ : ℝ} {l : Filter ℝ} {a φ : ℝ → ℝ}
    (ha0 : Tendsto a l (nhds 0))
    (hne : ∀ᶠ t in l, a t ≠ 0)
    (hmom : ∀ᶠ t in l, a t ^ 3 * deriv φ t = c_φ)
    (hF : ∀ᶠ t in l,
      3 * (deriv a t ^ 2 / a t ^ 2 + k / a t ^ 2) =
        κ ^ 2 * (deriv φ t ^ 2 / 2 + ρ_m0 / a t ^ 3 + ρ_r0 / a t ^ 4) + Λ) :
    Tendsto (fun t => |a t ^ 2 * deriv a t|) l (nhds (Real.sqrt (κ ^ 2 * c_φ ^ 2 / 6))) := by
  have hsq := kinetic_scalar_a2adot_sq_tendsto ha0 hne hmom hF
  have hsqrt := (Real.continuous_sqrt.tendsto (κ ^ 2 * c_φ ^ 2 / 6)).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs] using hsqrt

/-- Positive-branch (bang / expanding) kinetic-scalar end limit:
if eventually `0 ≤ ȧ`, then `a² ȧ → +√(κ² c_φ² / 6)`. -/
theorem kinetic_scalar_a2adot_tendsto_pos {κ Λ k ρ_m0 ρ_r0 c_φ : ℝ} {l : Filter ℝ} {a φ : ℝ → ℝ}
    (ha0 : Tendsto a l (nhds 0))
    (hne : ∀ᶠ t in l, a t ≠ 0)
    (hmom : ∀ᶠ t in l, a t ^ 3 * deriv φ t = c_φ)
    (hF : ∀ᶠ t in l,
      3 * (deriv a t ^ 2 / a t ^ 2 + k / a t ^ 2) =
        κ ^ 2 * (deriv φ t ^ 2 / 2 + ρ_m0 / a t ^ 3 + ρ_r0 / a t ^ 4) + Λ)
    (hpos : ∀ᶠ t in l, 0 ≤ deriv a t) :
    Tendsto (fun t => a t ^ 2 * deriv a t) l (nhds (Real.sqrt (κ ^ 2 * c_φ ^ 2 / 6))) := by
  refine (kinetic_scalar_abs_a2adot_tendsto ha0 hne hmom hF).congr' ?_
  filter_upwards [hpos] with t ht
  exact abs_of_nonneg (mul_nonneg (sq_nonneg (a t)) ht)

/-- Negative-branch (crunch / contracting) kinetic-scalar end limit:
if eventually `ȧ ≤ 0`, then `a² ȧ → -√(κ² c_φ² / 6)`. -/
theorem kinetic_scalar_a2adot_tendsto_neg {κ Λ k ρ_m0 ρ_r0 c_φ : ℝ} {l : Filter ℝ} {a φ : ℝ → ℝ}
    (ha0 : Tendsto a l (nhds 0))
    (hne : ∀ᶠ t in l, a t ≠ 0)
    (hmom : ∀ᶠ t in l, a t ^ 3 * deriv φ t = c_φ)
    (hF : ∀ᶠ t in l,
      3 * (deriv a t ^ 2 / a t ^ 2 + k / a t ^ 2) =
        κ ^ 2 * (deriv φ t ^ 2 / 2 + ρ_m0 / a t ^ 3 + ρ_r0 / a t ^ 4) + Λ)
    (hneg : ∀ᶠ t in l, deriv a t ≤ 0) :
    Tendsto (fun t => a t ^ 2 * deriv a t) l (nhds (-Real.sqrt (κ ^ 2 * c_φ ^ 2 / 6))) := by
  have hneg_abs := (kinetic_scalar_abs_a2adot_tendsto ha0 hne hmom hF).neg
  refine hneg_abs.congr' ?_
  filter_upwards [hneg] with t ht
  have hle : a t ^ 2 * deriv a t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (a t)) ht
  rw [abs_of_nonpos hle, neg_neg]

end PseudoRiemannian.Analysis
