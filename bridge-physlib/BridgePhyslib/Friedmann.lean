import PseudoRiemannian.Solutions.FLRW
import Physlib.Cosmology.FLRW.Basic

/-!
# Friedmann Equations Bridge (`PseudoRiemannian` ↔ `Physlib`)

This file bridges the geometric FLRW Einstein-tensor derivation in
`PseudoRiemannian.Solutions.FLRW` with the cosmological Friedmann equation API in
`Physlib.Cosmology.FLRW.Basic`.

## Main results

* **Time-derivative bridge**:
  * `timeDeriv_eq_deriv`: PhysLib's `∂ₜ f t` equals Mathlib's `deriv (fun τ : ℝ => f ⟨τ⟩) t.val`.
  * `timeDeriv_timeDeriv_eq_deriv_deriv` and `timeDeriv_timeDeriv_eq_iteratedDeriv_two`:
    `∂ₜ (∂ₜ f) t` equals `deriv (deriv (fun τ : ℝ => f ⟨τ⟩)) t.val` and
    `iteratedDeriv 2 (fun τ : ℝ => f ⟨τ⟩) t.val`.
* **General speed of light `c : SpeedOfLight`** (with coordinate `x 0 = c * t`,
  rescaled scale factor `scaleFactorOfSpeedOfLight a c τ = a ⟨τ / c⟩`,
  Einstein coupling `κ² = 8 π G / c⁴`, and comoving perfect-fluid energy density `T₀₀ = ρ c²`,
  pressure `Tᵢᵢ = p gᵢᵢ`):
  * `flrw_einstein_iff_physlib_friedmann_kappa`: equivalence between
    `G_{μν} + Λ g_{μν} = κ² T_{μν}` (via `PseudoRiemannian.flrw_friedmann_kappa_iff`) and
    `FirstOrderFriedmann a ρ k Λ G c t ∧ SecondOrderFriedmann a ρ p Λ G c t`.
  * `flrw_einstein_iff_physlib_friedmann`: direct equivalence for arbitrary `G : ℝ` with
    `G_{μν} + Λ g_{μν} = (8 π G / c⁴) T_{μν}`.
* **Unit speed of light (`(c : ℝ) = 1`)**:
  * `flrw_einstein_iff_physlib_friedmann_unit_c_kappa` and
    `flrw_einstein_iff_physlib_friedmann_unit_c`: direct equivalences on `fun τ : ℝ => a ⟨τ⟩`
    with `x 0 = t.val` and `T₀₀ = ρ t`.
  * `flrw_einstein_iff_physlib_friedmann_geometrized`: specialization `c = 1`, `G = 1` via
    `PseudoRiemannian.flrw_friedmann_iff`.
* **Whole-model corollary**:
  * `flrw_friedmannSolution_iff_einstein`: equivalence between PhysLib's
    `Cosmology.FLRW.FriedmannSolution U F Λ G c` and the Einstein field equations on `U.I`.
-/

namespace BridgePhyslib

open PseudoRiemannian Cosmology Cosmology.FLRW.FriedmannEquation
open scoped Time ContDiff

section TimeDerivBridge

/-- A `C^n` function on `Time` yields a `C^n` function on `ℝ` via `τ ↦ f ⟨τ⟩`. -/
theorem contDiff_toReal_of_time {n : WithTop ℕ∞} {f : Time → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun τ : ℝ => f ⟨τ⟩) :=
  hf.comp Time.toRealCLE.symm.contDiff

/-- A `C^n` function on `ℝ` yields a `C^n` function on `Time` via `t ↦ g t.val`. -/
theorem contDiff_time_of_toReal {n : WithTop ℕ∞} {g : ℝ → ℝ} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun t : Time => g t.val) :=
  hg.comp Time.toRealCLE.contDiff

/-- PhysLib's time derivative `∂ₜ f t` equals Mathlib's `deriv (fun τ : ℝ => f ⟨τ⟩) t.val`
unconditionally for every `f : Time → ℝ` and `t : Time`. -/
theorem timeDeriv_eq_deriv (f : Time → ℝ) (t : Time) :
    ∂ₜ f t = deriv (fun τ : ℝ => f ⟨τ⟩) t.val := by
  by_cases hf : DifferentiableAt ℝ f t
  · exact (Time.hasDerivAt_mk_of_differentiableAt hf).deriv.symm
  · have hnot : ¬ DifferentiableAt ℝ (fun τ : ℝ => f ⟨τ⟩) t.val := by
      intro hd
      have hcomp : DifferentiableAt ℝ ((fun τ : ℝ => f ⟨τ⟩) ∘ Time.toRealCLE) t :=
        hd.comp t Time.toRealCLE.differentiableAt
      have heq : ((fun τ : ℝ => f ⟨τ⟩) ∘ Time.toRealCLE) = f := by
        ext s
        rfl
      rw [heq] at hcomp
      exact hf hcomp
    rw [Time.deriv_eq, fderiv_zero_of_not_differentiableAt hf, zero_apply,
        deriv_zero_of_not_differentiableAt hnot]

/-- Functional form of `timeDeriv_eq_deriv`: `(fun τ : ℝ => ∂ₜ f ⟨τ⟩) = deriv (fun τ : ℝ => f ⟨τ⟩)`. -/
theorem timeDeriv_eq_deriv_fun (f : Time → ℝ) :
    (fun τ : ℝ => ∂ₜ f ⟨τ⟩) = deriv (fun τ : ℝ => f ⟨τ⟩) := by
  funext τ
  exact timeDeriv_eq_deriv f ⟨τ⟩

/-- The second PhysLib time derivative `∂ₜ (∂ₜ f) t` equals
`deriv (deriv (fun τ : ℝ => f ⟨τ⟩)) t.val`. -/
theorem timeDeriv_timeDeriv_eq_deriv_deriv (f : Time → ℝ) (t : Time) :
    ∂ₜ (∂ₜ f) t = deriv (deriv (fun τ : ℝ => f ⟨τ⟩)) t.val := by
  rw [timeDeriv_eq_deriv, timeDeriv_eq_deriv_fun]

/-- The second PhysLib time derivative `∂ₜ (∂ₜ f) t` equals
`iteratedDeriv 2 (fun τ : ℝ => f ⟨τ⟩) t.val`. -/
theorem timeDeriv_timeDeriv_eq_iteratedDeriv_two (f : Time → ℝ) (t : Time) :
    ∂ₜ (∂ₜ f) t = iteratedDeriv 2 (fun τ : ℝ => f ⟨τ⟩) t.val := by
  rw [timeDeriv_timeDeriv_eq_deriv_deriv, iteratedDeriv_succ, iteratedDeriv_one]

/-- Scale factor reparametrized by the geometric time coordinate `τ = c * t`:
`scaleFactorOfSpeedOfLight a c τ = a ⟨τ / c⟩`. -/
noncomputable def scaleFactorOfSpeedOfLight (a : Time → ℝ) (c : SpeedOfLight) : ℝ → ℝ :=
  fun τ => a ⟨τ / (c : ℝ)⟩

@[simp]
theorem scaleFactorOfSpeedOfLight_apply (a : Time → ℝ) (c : SpeedOfLight) (τ : ℝ) :
    scaleFactorOfSpeedOfLight a c τ = a ⟨τ / (c : ℝ)⟩ := rfl

@[simp]
theorem scaleFactorOfSpeedOfLight_mul (a : Time → ℝ) (c : SpeedOfLight) (t : Time) :
    scaleFactorOfSpeedOfLight a c ((c : ℝ) * t.val) = a t := by
  have hc : (c : ℝ) ≠ 0 := c.val_ne_zero
  simp [scaleFactorOfSpeedOfLight, mul_div_cancel_left₀ _ hc]

theorem scaleFactorOfSpeedOfLight_one (a : Time → ℝ) :
    scaleFactorOfSpeedOfLight a 1 = fun τ : ℝ => a ⟨τ⟩ := by
  ext τ
  simp [scaleFactorOfSpeedOfLight]

/-- Smoothness of the rescaled scale factor `τ ↦ a ⟨τ / c⟩`. -/
theorem contDiff_scaleFactorOfSpeedOfLight {n : WithTop ℕ∞} {a : Time → ℝ}
    (ha : ContDiff ℝ n a) (c : SpeedOfLight) :
    ContDiff ℝ n (scaleFactorOfSpeedOfLight a c) :=
  (contDiff_toReal_of_time ha).comp (contDiff_id.div_const (c : ℝ))

/-- Chain rule for a real function precomposed with division by a constant `c`. -/
private theorem deriv_comp_div_const (g : ℝ → ℝ) (c τ : ℝ) :
    deriv (fun s : ℝ => g (s / c)) τ = deriv g (τ / c) / c := by
  have heq : (fun s : ℝ => g (s / c)) = fun s : ℝ => g (c⁻¹ * s) := by
    ext s
    rw [div_eq_inv_mul]
  rw [heq, deriv_comp_mul_left c⁻¹ g τ, smul_eq_mul, div_eq_inv_mul, div_eq_inv_mul]

/-- First derivative of `scaleFactorOfSpeedOfLight a c` at `τ = c * t.val`:
`a_R'(c t) = ∂ₜ a t / c`. -/
theorem deriv_scaleFactorOfSpeedOfLight (a : Time → ℝ) (c : SpeedOfLight) (t : Time) :
    deriv (scaleFactorOfSpeedOfLight a c) ((c : ℝ) * t.val) = ∂ₜ a t / (c : ℝ) := by
  have hc : (c : ℝ) ≠ 0 := c.val_ne_zero
  change deriv (fun s : ℝ => (fun u : ℝ => a ⟨u⟩) (s / (c : ℝ))) ((c : ℝ) * t.val) = _
  rw [deriv_comp_div_const (fun u : ℝ => a ⟨u⟩) (c : ℝ) ((c : ℝ) * t.val),
      mul_div_cancel_left₀ _ hc, timeDeriv_eq_deriv]

/-- Second derivative of `scaleFactorOfSpeedOfLight a c` at `τ = c * t.val`:
`a_R''(c t) = ∂ₜ (∂ₜ a) t / c²`. -/
theorem deriv_deriv_scaleFactorOfSpeedOfLight (a : Time → ℝ) (c : SpeedOfLight) (t : Time) :
    deriv (deriv (scaleFactorOfSpeedOfLight a c)) ((c : ℝ) * t.val) =
      ∂ₜ (∂ₜ a) t / (c : ℝ) ^ 2 := by
  have hc : (c : ℝ) ≠ 0 := c.val_ne_zero
  have hfun : deriv (scaleFactorOfSpeedOfLight a c) =
      fun s : ℝ => deriv (fun u : ℝ => a ⟨u⟩) (s / (c : ℝ)) / (c : ℝ) := by
    ext s
    exact deriv_comp_div_const (fun u : ℝ => a ⟨u⟩) (c : ℝ) s
  rw [hfun]
  have hdiv : deriv (fun s : ℝ => deriv (fun u : ℝ => a ⟨u⟩) (s / (c : ℝ)) / (c : ℝ))
      ((c : ℝ) * t.val) =
      deriv (fun s : ℝ => deriv (fun u : ℝ => a ⟨u⟩) (s / (c : ℝ))) ((c : ℝ) * t.val) /
        (c : ℝ) := by
    simp only [div_eq_mul_inv, deriv_mul_const_field]
  rw [hdiv, deriv_comp_div_const (deriv (fun u : ℝ => a ⟨u⟩)) (c : ℝ) ((c : ℝ) * t.val),
      mul_div_cancel_left₀ _ hc, timeDeriv_timeDeriv_eq_deriv_deriv, div_div, sq]

end TimeDerivBridge

section FriedmannBridge

/-- Algebraic equivalence between the `PseudoRiemannian` Friedmann equations (evaluated on the
rescaled scale factor `a_R(τ) = a ⟨τ / c⟩` at `τ = c * t.val` with coupling `8 π G / c⁴`, energy
density `ρ t * c²`, and pressure `p t`) and PhysLib's `FirstOrderFriedmann` and
`SecondOrderFriedmann`. -/
theorem friedmann_algebraic_iff
    (a ρ p : Time → ℝ) (k Λ G : ℝ) (c : SpeedOfLight) (t : Time)
    (ha0 : a t ≠ 0) :
    (3 * (deriv (scaleFactorOfSpeedOfLight a c) ((c : ℝ) * t.val) ^ 2 + k) /
          scaleFactorOfSpeedOfLight a c ((c : ℝ) * t.val) ^ 2 - Λ =
        (8 * Real.pi * G / (c : ℝ) ^ 4) * (ρ t * (c : ℝ) ^ 2) ∧
     -(2 * deriv (deriv (scaleFactorOfSpeedOfLight a c)) ((c : ℝ) * t.val) /
           scaleFactorOfSpeedOfLight a c ((c : ℝ) * t.val) +
         (deriv (scaleFactorOfSpeedOfLight a c) ((c : ℝ) * t.val) ^ 2 + k) /
           scaleFactorOfSpeedOfLight a c ((c : ℝ) * t.val) ^ 2) + Λ =
        (8 * Real.pi * G / (c : ℝ) ^ 4) * p t) ↔
    (FirstOrderFriedmann a ρ k Λ G c t ∧ SecondOrderFriedmann a ρ p Λ G c t) := by
  have hc : (c : ℝ) ≠ 0 := c.val_ne_zero
  rw [scaleFactorOfSpeedOfLight_mul, deriv_scaleFactorOfSpeedOfLight,
      deriv_deriv_scaleFactorOfSpeedOfLight, FirstOrderFriedmann, SecondOrderFriedmann]
  constructor
  · rintro ⟨h1, h2⟩
    have hF1 : (∂ₜ a t / a t) ^ 2 =
        ((8 * Real.pi * G) / 3) * ρ t - k * (c : ℝ) ^ 2 / (a t) ^ 2 + Λ * (c : ℝ) ^ 2 / 3 := by
      have h1' : 3 * ((∂ₜ a t) ^ 2 + k * (c : ℝ) ^ 2) - Λ * (c : ℝ) ^ 2 * (a t) ^ 2 =
          8 * Real.pi * G * ρ t * (a t) ^ 2 := by
        field_simp [ha0, hc] at h1
        linarith
      field_simp [ha0]
      linarith
    refine ⟨hF1, ?_⟩
    have h2' : -(2 * ∂ₜ (∂ₜ a) t * a t + (∂ₜ a t) ^ 2 + k * (c : ℝ) ^ 2) +
        Λ * (c : ℝ) ^ 2 * (a t) ^ 2 = 8 * Real.pi * G * p t * (a t) ^ 2 / (c : ℝ) ^ 2 := by
      field_simp [ha0, hc] at h2 ⊢
      linarith
    have h1' : (∂ₜ a t) ^ 2 + k * (c : ℝ) ^ 2 =
        (8 * Real.pi * G / 3 * ρ t + Λ * (c : ℝ) ^ 2 / 3) * (a t) ^ 2 := by
      field_simp [ha0] at hF1
      linarith
    field_simp [ha0, hc] at h2' ⊢
    apply mul_left_cancel₀ ha0
    linear_combination (-3 / 2) * h2' - (3 / 2) * (c : ℝ) ^ 2 * h1'
  · rintro ⟨hF1, hF2⟩
    have h1' : 3 * ((∂ₜ a t) ^ 2 + k * (c : ℝ) ^ 2) - Λ * (c : ℝ) ^ 2 * (a t) ^ 2 =
        8 * Real.pi * G * ρ t * (a t) ^ 2 := by
      field_simp [ha0] at hF1
      linarith
    have h2' : 3 * (c : ℝ) ^ 2 * ∂ₜ (∂ₜ a) t =
        (-4 * Real.pi * G * (ρ t * (c : ℝ) ^ 2 + 3 * p t) + Λ * (c : ℝ) ^ 4) * a t := by
      field_simp [ha0, hc] at hF2
      linarith
    constructor
    · field_simp [ha0, hc]
      linarith
    · field_simp [ha0, hc]
      linear_combination (-2 / 3) * a t * h2' - (1 / 3) * (c : ℝ) ^ 2 * h1'

/-- Equivalence between `PseudoRiemannian`'s FLRW Einstein field equations
`G_{μν} + Λ g_{μν} = κ² T_{μν}` (with `κ² = 8 π G / c⁴`, `T₀₀ = ρ(t) c²`, `Tᵢᵢ = p(t) gᵢᵢ`,
`T_{μν} = 0` for `μ ≠ ν`) and PhysLib's first- and second-order Friedmann equations for general
speed of light `c : SpeedOfLight`. -/
theorem flrw_einstein_iff_physlib_friedmann_kappa
    {a ρ p : Time → ℝ} {k Λ G κ : ℝ} {c : SpeedOfLight} {t : Time}
    (ha : ContDiff ℝ 2 a)
    (hκ : κ ^ 2 = 8 * Real.pi * G / (c : ℝ) ^ 4)
    {x : Fin 4 → ℝ}
    (hx : x ∈ flrwDomain (scaleFactorOfSpeedOfLight a c) k)
    (hx0 : x 0 = (c : ℝ) * t.val)
    (T : Fin 4 → Fin 4 → ℝ)
    (hT00 : T 0 0 = ρ t * (c : ℝ) ^ 2)
    (hTii : ∀ i : Fin 4, i ≠ 0 →
      T i i = p t * (flrw (scaleFactorOfSpeedOfLight a c) k
        (contDiff_scaleFactorOfSpeedOfLight ha c)).val x i i)
    (hToff : ∀ μ ν : Fin 4, μ ≠ ν → T μ ν = 0) :
    (∀ μ ν : Fin 4,
      (flrw (scaleFactorOfSpeedOfLight a c) k
        (contDiff_scaleFactorOfSpeedOfLight ha c)).einstein μ ν x +
      Λ * (flrw (scaleFactorOfSpeedOfLight a c) k
        (contDiff_scaleFactorOfSpeedOfLight ha c)).val x μ ν =
      κ ^ 2 * T μ ν) ↔
    (FirstOrderFriedmann a ρ k Λ G c t ∧ SecondOrderFriedmann a ρ p Λ G c t) := by
  have ha0 : a t ≠ 0 := by
    have h := hx.1
    rw [hx0, scaleFactorOfSpeedOfLight_mul] at h
    exact h
  rw [flrw_friedmann_kappa_iff (contDiff_scaleFactorOfSpeedOfLight ha c) hx
        (ρ t * (c : ℝ) ^ 2) (p t) Λ κ T hT00 hTii hToff,
      hx0, hκ]
  exact friedmann_algebraic_iff a ρ p k Λ G c t ha0

/-- Direct equivalence between `PseudoRiemannian`'s FLRW Einstein field equations
`G_{μν} + Λ g_{μν} = (8 π G / c⁴) T_{μν}` and PhysLib's first- and second-order Friedmann equations
for general `G : ℝ` and `c : SpeedOfLight` (without requiring `0 ≤ G` to extract a square root
`κ`). -/
theorem flrw_einstein_iff_physlib_friedmann
    {a ρ p : Time → ℝ} {k Λ G : ℝ} {c : SpeedOfLight} {t : Time}
    (ha : ContDiff ℝ 2 a)
    {x : Fin 4 → ℝ}
    (hx : x ∈ flrwDomain (scaleFactorOfSpeedOfLight a c) k)
    (hx0 : x 0 = (c : ℝ) * t.val)
    (T : Fin 4 → Fin 4 → ℝ)
    (hT00 : T 0 0 = ρ t * (c : ℝ) ^ 2)
    (hTii : ∀ i : Fin 4, i ≠ 0 →
      T i i = p t * (flrw (scaleFactorOfSpeedOfLight a c) k
        (contDiff_scaleFactorOfSpeedOfLight ha c)).val x i i)
    (hToff : ∀ μ ν : Fin 4, μ ≠ ν → T μ ν = 0) :
    (∀ μ ν : Fin 4,
      (flrw (scaleFactorOfSpeedOfLight a c) k
        (contDiff_scaleFactorOfSpeedOfLight ha c)).einstein μ ν x +
      Λ * (flrw (scaleFactorOfSpeedOfLight a c) k
        (contDiff_scaleFactorOfSpeedOfLight ha c)).val x μ ν =
      (8 * Real.pi * G / (c : ℝ) ^ 4) * T μ ν) ↔
    (FirstOrderFriedmann a ρ k Λ G c t ∧ SecondOrderFriedmann a ρ p Λ G c t) := by
  let aR := scaleFactorOfSpeedOfLight a c
  have haR : ContDiff ℝ 2 aR := contDiff_scaleFactorOfSpeedOfLight ha c
  have ha0 : a t ≠ 0 := by
    have h := hx.1
    rw [hx0, scaleFactorOfSpeedOfLight_mul] at h
    exact h
  have hEFE_iff :
      (∀ μ ν : Fin 4,
        (flrw aR k haR).einstein μ ν x + Λ * (flrw aR k haR).val x μ ν =
          (8 * Real.pi * G / (c : ℝ) ^ 4) * T μ ν) ↔
      (3 * (deriv aR (x 0) ^ 2 + k) / aR (x 0) ^ 2 - Λ =
          (8 * Real.pi * G / (c : ℝ) ^ 4) * (ρ t * (c : ℝ) ^ 2) ∧
       -(2 * deriv (deriv aR) (x 0) / aR (x 0) + (deriv aR (x 0) ^ 2 + k) / aR (x 0) ^ 2) + Λ =
          (8 * Real.pi * G / (c : ℝ) ^ 4) * p t) := by
    constructor
    · intro hEFE
      constructor
      · have h0 := hEFE 0 0
        rw [flrw_einstein_00 hx, flrw, DiagonalMetric.toMetricField_val_diag, flrwDiag_diag_0,
            hT00] at h0
        linarith
      · have h1 := hEFE 1 1
        have h10 : (1 : Fin 4) ≠ 0 := by decide
        have hd1 : (flrwDiag aR k haR).diag 1 x ≠ 0 := (flrwDiag aR k haR).diag_ne_zero x hx 1
        rw [flrw_einstein_spatial hx h10, hTii 1 h10, flrw,
            DiagonalMetric.toMetricField_val_diag] at h1
        have hmul :
            (-(2 * deriv (deriv aR) (x 0) / aR (x 0) +
                (deriv aR (x 0) ^ 2 + k) / aR (x 0) ^ 2) + Λ) *
              (flrwDiag aR k haR).diag 1 x =
            ((8 * Real.pi * G / (c : ℝ) ^ 4) * p t) * (flrwDiag aR k haR).diag 1 x := by
          linarith
        exact mul_right_cancel₀ hd1 hmul
    · rintro ⟨hF1, hF2⟩ μ ν
      by_cases hμν : μ = ν
      · subst hμν
        by_cases hμ0 : μ = 0
        · subst hμ0
          rw [flrw_einstein_00 hx, flrw, DiagonalMetric.toMetricField_val_diag, flrwDiag_diag_0,
              hT00]
          linarith
        · rw [flrw_einstein_spatial hx hμ0, hTii μ hμ0]
          calc
            -(2 * deriv (deriv aR) (x 0) / aR (x 0) +
                (deriv aR (x 0) ^ 2 + k) / aR (x 0) ^ 2) *
                (flrw aR k haR).val x μ μ + Λ * (flrw aR k haR).val x μ μ
              = (-(2 * deriv (deriv aR) (x 0) / aR (x 0) +
                  (deriv aR (x 0) ^ 2 + k) / aR (x 0) ^ 2) + Λ) *
                  (flrw aR k haR).val x μ μ := by ring
            _ = ((8 * Real.pi * G / (c : ℝ) ^ 4) * p t) * (flrw aR k haR).val x μ μ := by
                  rw [hF2]
            _ = (8 * Real.pi * G / (c : ℝ) ^ 4) * (p t * (flrw aR k haR).val x μ μ) := by ring
      · rw [flrw_einstein_offDiag hx hμν, hToff μ ν hμν,
            flrw, DiagonalMetric.toMetricField_val_offDiag _ x hμν]
        ring
  rw [hEFE_iff, hx0]
  exact friedmann_algebraic_iff a ρ p k Λ G c t ha0

/-- Unit-speed-of-light (`(c : ℝ) = 1`) specialization with free gravitational coupling `κ`
satisfying `κ² = 8 π G`, directly on `fun τ : ℝ => a ⟨τ⟩` and `x 0 = t.val`. -/
theorem flrw_einstein_iff_physlib_friedmann_unit_c_kappa
    {a ρ p : Time → ℝ} {k Λ G κ : ℝ} {c : SpeedOfLight} {t : Time}
    (hc : (c : ℝ) = 1)
    (ha : ContDiff ℝ 2 a)
    (hκ : κ ^ 2 = 8 * Real.pi * G)
    {x : Fin 4 → ℝ}
    (hx : x ∈ flrwDomain (fun τ : ℝ => a ⟨τ⟩) k)
    (hx0 : x 0 = t.val)
    (T : Fin 4 → Fin 4 → ℝ)
    (hT00 : T 0 0 = ρ t)
    (hTii : ∀ i : Fin 4, i ≠ 0 →
      T i i = p t * (flrw (fun τ : ℝ => a ⟨τ⟩) k (contDiff_toReal_of_time ha)).val x i i)
    (hToff : ∀ μ ν : Fin 4, μ ≠ ν → T μ ν = 0) :
    (∀ μ ν : Fin 4,
      (flrw (fun τ : ℝ => a ⟨τ⟩) k (contDiff_toReal_of_time ha)).einstein μ ν x +
      Λ * (flrw (fun τ : ℝ => a ⟨τ⟩) k (contDiff_toReal_of_time ha)).val x μ ν =
      κ ^ 2 * T μ ν) ↔
    (FirstOrderFriedmann a ρ k Λ G c t ∧ SecondOrderFriedmann a ρ p Λ G c t) := by
  have hc1 : c = 1 := by
    cases c with
    | mk v hv =>
      dsimp at hc
      subst hc
      rfl
  subst hc1
  have hfun : (fun τ : ℝ => a ⟨τ⟩) = scaleFactorOfSpeedOfLight a 1 :=
    (scaleFactorOfSpeedOfLight_one a).symm
  have hres := flrw_einstein_iff_physlib_friedmann_kappa (c := (1 : SpeedOfLight))
    (k := k) (Λ := Λ) (G := G) (κ := κ) (t := t) ha
    (by simpa [SpeedOfLight.val_one] using hκ)
    (by simpa [hfun] using hx)
    (by simpa [SpeedOfLight.val_one] using hx0)
    T
    (by simpa [SpeedOfLight.val_one] using hT00)
    (by intro i hi; simpa [hfun] using hTii i hi)
    hToff
  simpa [hfun] using hres

/-- Unit-speed-of-light (`(c : ℝ) = 1`) equivalence for arbitrary `G : ℝ`, directly on
`fun τ : ℝ => a ⟨τ⟩` and `x 0 = t.val`. -/
theorem flrw_einstein_iff_physlib_friedmann_unit_c
    {a ρ p : Time → ℝ} {k Λ G : ℝ} {c : SpeedOfLight} {t : Time}
    (hc : (c : ℝ) = 1)
    (ha : ContDiff ℝ 2 a)
    {x : Fin 4 → ℝ}
    (hx : x ∈ flrwDomain (fun τ : ℝ => a ⟨τ⟩) k)
    (hx0 : x 0 = t.val)
    (T : Fin 4 → Fin 4 → ℝ)
    (hT00 : T 0 0 = ρ t)
    (hTii : ∀ i : Fin 4, i ≠ 0 →
      T i i = p t * (flrw (fun τ : ℝ => a ⟨τ⟩) k (contDiff_toReal_of_time ha)).val x i i)
    (hToff : ∀ μ ν : Fin 4, μ ≠ ν → T μ ν = 0) :
    (∀ μ ν : Fin 4,
      (flrw (fun τ : ℝ => a ⟨τ⟩) k (contDiff_toReal_of_time ha)).einstein μ ν x +
      Λ * (flrw (fun τ : ℝ => a ⟨τ⟩) k (contDiff_toReal_of_time ha)).val x μ ν =
      8 * Real.pi * G * T μ ν) ↔
    (FirstOrderFriedmann a ρ k Λ G c t ∧ SecondOrderFriedmann a ρ p Λ G c t) := by
  have hc1 : c = 1 := by
    cases c with
    | mk v hv =>
      dsimp at hc
      subst hc
      rfl
  subst hc1
  have hfun : (fun τ : ℝ => a ⟨τ⟩) = scaleFactorOfSpeedOfLight a 1 :=
    (scaleFactorOfSpeedOfLight_one a).symm
  have hres := flrw_einstein_iff_physlib_friedmann (c := (1 : SpeedOfLight))
    (k := k) (Λ := Λ) (G := G) (t := t) ha
    (by simpa [hfun] using hx)
    (by simpa [SpeedOfLight.val_one] using hx0)
    T
    (by simpa [SpeedOfLight.val_one] using hT00)
    (by intro i hi; simpa [hfun] using hTii i hi)
    hToff
  simpa [hfun, SpeedOfLight.val_one] using hres

/-- Geometrized-units (`c = 1`, `G = 1`) specialization directly matching
`PseudoRiemannian.flrw_friedmann_iff`: `G_{μν} + Λ g_{μν} = 8 π T_{μν}` iff PhysLib's
`FirstOrderFriedmann` and `SecondOrderFriedmann` hold with `G = 1` and `c = 1`. -/
theorem flrw_einstein_iff_physlib_friedmann_geometrized
    {a ρ p : Time → ℝ} {k Λ : ℝ} {t : Time}
    (ha : ContDiff ℝ 2 a)
    {x : Fin 4 → ℝ}
    (hx : x ∈ flrwDomain (fun τ : ℝ => a ⟨τ⟩) k)
    (hx0 : x 0 = t.val)
    (T : Fin 4 → Fin 4 → ℝ)
    (hT00 : T 0 0 = ρ t)
    (hTii : ∀ i : Fin 4, i ≠ 0 →
      T i i = p t * (flrw (fun τ : ℝ => a ⟨τ⟩) k (contDiff_toReal_of_time ha)).val x i i)
    (hToff : ∀ μ ν : Fin 4, μ ≠ ν → T μ ν = 0) :
    (∀ μ ν : Fin 4,
      (flrw (fun τ : ℝ => a ⟨τ⟩) k (contDiff_toReal_of_time ha)).einstein μ ν x +
      Λ * (flrw (fun τ : ℝ => a ⟨τ⟩) k (contDiff_toReal_of_time ha)).val x μ ν =
      8 * Real.pi * T μ ν) ↔
    (FirstOrderFriedmann a ρ k Λ 1 1 t ∧ SecondOrderFriedmann a ρ p Λ 1 1 t) := by
  simpa using flrw_einstein_iff_physlib_friedmann_unit_c
    (c := (1 : SpeedOfLight)) (G := 1) rfl ha hx hx0 T hT00 hTii hToff

/-- The comoving perfect-fluid stress-energy tensor `T_{μν}` in the FLRW chart for mass density
`ρ`, pressure `p`, and speed of light `c`: `T₀₀ = ρ c²`, `Tᵢᵢ = p gᵢᵢ` (`i ≠ 0`), and `T_{μν} = 0`
(`μ ≠ ν`). -/
noncomputable def flrwPerfectFluidStressEnergy
    (a : Time → ℝ) (k : ℝ) (ha : ContDiff ℝ 2 a) (c : SpeedOfLight)
    (ρ p : ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  if μ = ν then
    if μ = 0 then ρ * (c : ℝ) ^ 2
    else p * (flrw (scaleFactorOfSpeedOfLight a c) k
      (contDiff_scaleFactorOfSpeedOfLight ha c)).val x μ μ
  else 0

/-- Whole-model bridge: for a `C²` PhysLib `FLRW` universe `U` and `CosmicFluid` `F`,
`U.FriedmannSolution F Λ G c` holds if and only if the `PseudoRiemannian` FLRW metric satisfies
the Einstein field equations `G_{μν} + Λ g_{μν} = (8 π G / c⁴) T_{μν}` at every time `t ∈ U.I`
and every chart point `x` with `x 0 = c * t.val`. -/
theorem flrw_friedmannSolution_iff_einstein
    (U : Cosmology.FLRW) (F : CosmicFluid) (Λ G : ℝ) (c : SpeedOfLight)
    (ha : ContDiff ℝ 2 U.a) :
    U.FriedmannSolution F Λ G c ↔
    (∀ t ∈ U.I, ∀ x ∈ flrwDomain (scaleFactorOfSpeedOfLight U.a c) U.geometry.curvature,
      x 0 = (c : ℝ) * t.val →
      ∀ μ ν : Fin 4,
        (flrw (scaleFactorOfSpeedOfLight U.a c) U.geometry.curvature
          (contDiff_scaleFactorOfSpeedOfLight ha c)).einstein μ ν x +
        Λ * (flrw (scaleFactorOfSpeedOfLight U.a c) U.geometry.curvature
          (contDiff_scaleFactorOfSpeedOfLight ha c)).val x μ ν =
        (8 * Real.pi * G / (c : ℝ) ^ 4) *
          flrwPerfectFluidStressEnergy U.a U.geometry.curvature ha c (F.ρ t) (F.p t) x μ ν) := by
  have hT_iff : ∀ t : Time,
      ∀ x ∈ flrwDomain (scaleFactorOfSpeedOfLight U.a c) U.geometry.curvature,
      x 0 = (c : ℝ) * t.val →
      ((∀ μ ν : Fin 4,
          (flrw (scaleFactorOfSpeedOfLight U.a c) U.geometry.curvature
            (contDiff_scaleFactorOfSpeedOfLight ha c)).einstein μ ν x +
          Λ * (flrw (scaleFactorOfSpeedOfLight U.a c) U.geometry.curvature
            (contDiff_scaleFactorOfSpeedOfLight ha c)).val x μ ν =
          (8 * Real.pi * G / (c : ℝ) ^ 4) *
            flrwPerfectFluidStressEnergy U.a U.geometry.curvature ha c (F.ρ t) (F.p t) x μ ν) ↔
       (FirstOrderFriedmann U.a F.ρ U.geometry.curvature Λ G c t ∧
        SecondOrderFriedmann U.a F.ρ F.p Λ G c t)) := by
    intro t x hx hx0
    exact flrw_einstein_iff_physlib_friedmann ha hx hx0
      (flrwPerfectFluidStressEnergy U.a U.geometry.curvature ha c (F.ρ t) (F.p t) x)
      (by simp [flrwPerfectFluidStressEnergy])
      (by intro i hi; simp [flrwPerfectFluidStressEnergy, hi])
      (by intro μ ν hμν; simp [flrwPerfectFluidStressEnergy, hμν])
  constructor
  · intro hsol t ht x hx hx0
    exact (hT_iff t x hx hx0).mpr ⟨hsol.firstOrder t ht, hsol.secondOrder t ht⟩
  · intro hEFE
    have hboth : ∀ t ∈ U.I,
        FirstOrderFriedmann U.a F.ρ U.geometry.curvature Λ G c t ∧
        SecondOrderFriedmann U.a F.ρ F.p Λ G c t := by
      intro t ht
      have ha0 : scaleFactorOfSpeedOfLight U.a c ((c : ℝ) * t.val) ≠ 0 := by
        rw [scaleFactorOfSpeedOfLight_mul]
        exact U.a_ne_zero ht
      obtain ⟨x, hx, hx0⟩ := flrwDomain_exists_point
        (scaleFactorOfSpeedOfLight U.a c) U.geometry.curvature ((c : ℝ) * t.val) ha0
      exact (hT_iff t x hx hx0).mp (hEFE t ht x hx hx0)
    exact ⟨fun t ht => (hboth t ht).1, fun t ht => (hboth t ht).2⟩

end FriedmannBridge

end BridgePhyslib
