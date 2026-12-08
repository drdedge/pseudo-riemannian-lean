import PseudoRiemannian.Basic.Geodesic
import PseudoRiemannian.Solutions.FLRW
import PseudoRiemannian.Solutions.Schwarzschild

/-!
# Geodesics and Killing Vector Fields of Exact Solutions

This file applies the general geodesic and Killing vector field framework from
`PseudoRiemannian.Basic.Geodesic` to standard exact solutions:

* **FLRW comoving observers:** `flrw_comoving_isGeodesic` — curves of constant comoving spatial
  coordinates `(t, r₀, θ₀, φ₀)` are geodesics of FLRW spacetime.
* **Schwarzschild geodesics:** `schwarzschild_time_isKillingAt`, `schwarzschild_phi_isKillingAt`,
  `schwarzschild_radial_geodesic_energy` (energy conservation `E = (1 - 2M/r) t'`), and
  `schwarzschild_circular_geodesic_iff` (Kepler's third law `ω² r₀³ = M α²` for circular
  equatorial orbits).
-/

namespace PseudoRiemannian

section FLRWComoving

/-- Comoving observers `γ(s) = (s, r₀, θ₀, φ₀)` of FLRW spacetime are geodesics. -/
theorem flrw_comoving_isGeodesic {a : ℝ → ℝ} {k : ℝ} (ha : ContDiff ℝ 2 a)
    (r₀ θ₀ φ₀ s : ℝ)
    (hx : (![s, r₀, θ₀, φ₀] : Fin 4 → ℝ) ∈ flrwDomain a k) :
    (flrw a k ha).IsGeodesicAt (fun t => ![t, r₀, θ₀, φ₀]) s := by
  set γ : ℝ → Fin 4 → ℝ := fun t => ![t, r₀, θ₀, φ₀]
  have hv0 : curveVel γ 0 = fun _ => 1 := by
    ext t
    change deriv (fun u : ℝ => u) t = 1
    exact congrFun deriv_id'' t
  have hv1 : curveVel γ 1 = fun _ => 0 := by
    ext t
    change deriv (fun _ : ℝ => r₀) t = 0
    exact deriv_const t r₀
  have hv2 : curveVel γ 2 = fun _ => 0 := by
    ext t
    change deriv (fun _ : ℝ => θ₀) t = 0
    exact deriv_const t θ₀
  have hv3 : curveVel γ 3 = fun _ => 0 := by
    ext t
    change deriv (fun _ : ℝ => φ₀) t = 0
    exact deriv_const t φ₀
  have hacc : ∀ lam : Fin 4, curveAcc γ lam s = 0 := by
    intro lam
    have hrew : curveAcc γ lam s = deriv (curveVel γ lam) s := by
      simp [curveAcc, iteratedDeriv_succ]
      rfl
    rw [hrew]
    match lam with
    | 0 => rw [hv0]; exact deriv_const s 1
    | 1 => rw [hv1]; exact deriv_const s 0
    | 2 => rw [hv2]; exact deriv_const s 0
    | 3 => rw [hv3]; exact deriv_const s 0
  intro lam
  rw [hacc lam, zero_add]
  simp only [Fin.sum_univ_four, hv0, hv1, hv2, hv3, mul_zero, mul_one, add_zero]
  exact flrw_christoffel_i00_eq_zero hx lam

end FLRWComoving

section SchwarzschildGeodesics

/-- If a differentiable function `f : (Fin n → ℝ) → ℝ` is invariant under translation along the
`ρ`-th coordinate axis at `x`, then `partialDeriv ρ f x = 0`. -/
private lemma partialDeriv_eq_zero_of_invariant {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (ρ : Fin n) (hf : DifferentiableAt ℝ f x)
    (hinv : ∀ t : ℝ, f (x + t • Pi.single (M := fun _ : Fin n => ℝ) ρ 1) = f x) :
    partialDeriv ρ f x = 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • Pi.single (M := fun _ : Fin n => ℝ) ρ 1)
      (Pi.single (M := fun _ : Fin n => ℝ) ρ 1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (M := fun _ : Fin n => ℝ) ρ 1))
  have h0 : x + (0 : ℝ) • Pi.single (M := fun _ : Fin n => ℝ) ρ 1 = x := by simp
  have hf0 : HasFDerivAt f (fderiv ℝ f x)
      (x + (0 : ℝ) • Pi.single (M := fun _ : Fin n => ℝ) ρ 1) := by
    rw [h0]
    exact hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => f (x + t • Pi.single (M := fun _ : Fin n => ℝ) ρ 1))
      (fderiv ℝ f x (Pi.single (M := fun _ : Fin n => ℝ) ρ 1)) 0 :=
    hf0.comp_hasDerivAt (0 : ℝ) hline
  have hconst : HasDerivAt (fun t : ℝ => f (x + t • Pi.single (M := fun _ : Fin n => ℝ) ρ 1))
      0 0 := by
    simpa [hinv] using hasDerivAt_const (0 : ℝ) (f x)
  exact hcomp.unique hconst

/-- The time-translation vector field `∂_t = Pi.single 0 1` is a Killing vector field of the
Schwarzschild metric on `schwarzschildDomain M`. -/
theorem schwarzschild_time_isKillingAt (M : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).IsKillingAt (fun _ => Pi.single (M := fun _ : Fin 4 => ℝ) 0 1) x := by
  refine (schwarzschild M).coordBasis_isKillingAt hx 0 fun μ ν => ?_
  refine partialDeriv_eq_zero_of_invariant 0
    ((schwarzschild M).differentiableAt_val hx le_rfl (schwarzschild_isSmooth M 1) μ ν)
    fun t => ?_
  have h1 : (x + t • Pi.single (M := fun _ : Fin 4 => ℝ) 0 1) 1 = x 1 := by simp
  have h2 : (x + t • Pi.single (M := fun _ : Fin 4 => ℝ) 0 1) 2 = x 2 := by simp
  fin_cases μ <;> fin_cases ν <;>
    simp [schwarzschild, DiagonalMetric.toMetricField, h1, h2]

/-- The azimuthal rotation vector field `∂_φ = Pi.single 3 1` is a Killing vector field of the
Schwarzschild metric on `schwarzschildDomain M`. -/
theorem schwarzschild_phi_isKillingAt (M : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).IsKillingAt (fun _ => Pi.single (M := fun _ : Fin 4 => ℝ) 3 1) x := by
  refine (schwarzschild M).coordBasis_isKillingAt hx 3 fun μ ν => ?_
  refine partialDeriv_eq_zero_of_invariant 3
    ((schwarzschild M).differentiableAt_val hx le_rfl (schwarzschild_isSmooth M 1) μ ν)
    fun t => ?_
  have h1 : (x + t • Pi.single (M := fun _ : Fin 4 => ℝ) 3 1) 1 = x 1 := by simp
  have h2 : (x + t • Pi.single (M := fun _ : Fin 4 => ℝ) 3 1) 2 = x 2 := by simp
  fin_cases μ <;> fin_cases ν <;>
    simp [schwarzschild, DiagonalMetric.toMetricField, h1, h2]

/-- Energy conservation along a radial equatorial Schwarzschild geodesic
`γ(s) = (t(s), r(s), π/2, φ₀)`: the Killing energy `E = (1 - 2M/r) t'` has zero derivative. -/
theorem schwarzschild_radial_geodesic_energy (M : ℝ) {t r : ℝ → ℝ} {φ₀ s : ℝ}
    (ht : ContDiffAt ℝ 2 t s)
    (hr : ContDiffAt ℝ 2 r s)
    (hx : (![t s, r s, Real.pi / 2, φ₀] : Fin 4 → ℝ) ∈ schwarzschildDomain M)
    (hgeo : (schwarzschild M).IsGeodesicAt (fun u => ![t u, r u, Real.pi / 2, φ₀]) s) :
    deriv (fun u => -(1 - 2 * M / r u) * deriv t u) s = 0 := by
  set γ : ℝ → Fin 4 → ℝ := fun u => ![t u, r u, Real.pi / 2, φ₀]
  set K : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun _ => Pi.single (M := fun _ : Fin 4 => ℝ) 0 1
  have heq : (fun u => -(1 - 2 * M / r u) * deriv t u) = (schwarzschild M).killingInner K γ := by
    ext u
    unfold MetricField.killingInner curveVel
    simp [K, γ, Fin.sum_univ_four, Pi.single_apply, schwarzschild, DiagonalMetric.toMetricField]
  rw [heq]
  refine (schwarzschild M).deriv_killingInner_eq_zero (schwarzschild_isSmooth M 1)
    (fun _ => differentiableAt_const _) ?_ hx (schwarzschild_time_isKillingAt M hx) hgeo
  intro μ
  fin_cases μ
  · exact ht
  · exact hr
  · exact contDiffAt_const
  · exact contDiffAt_const

/-- Circular equatorial Schwarzschild geodesic condition (Kepler's third law):
the curve `γ(s) = (α s, r₀, π/2, ω s)` with `r₀ > 0` and `1 - 2M/r₀ ≠ 0` satisfies the geodesic
equation at `s` if and only if `ω² r₀³ = M α²`. -/
theorem schwarzschild_circular_geodesic_iff (M α ω r₀ s : ℝ)
    (hr₀ : 0 < r₀) (hf₀ : 1 - 2 * M / r₀ ≠ 0) :
    (schwarzschild M).IsGeodesicAt (fun t => ![α * t, r₀, Real.pi / 2, ω * t]) s ↔
      ω ^ 2 * r₀ ^ 3 = M * α ^ 2 := by
  set γ : ℝ → Fin 4 → ℝ := fun t => ![α * t, r₀, Real.pi / 2, ω * t]
  have hx : γ s ∈ schwarzschildDomain M := by
    refine ⟨hr₀, hf₀, ?_⟩
    simp [γ, Real.sin_pi_div_two]
  have hv0 : curveVel γ 0 = fun _ => α := by
    ext t
    change deriv (fun u : ℝ => α * u) t = α
    simp
  have hv1 : curveVel γ 1 = fun _ => 0 := by
    ext t
    change deriv (fun _ : ℝ => r₀) t = 0
    exact deriv_const t r₀
  have hv2 : curveVel γ 2 = fun _ => 0 := by
    ext t
    change deriv (fun _ : ℝ => Real.pi / 2) t = 0
    exact deriv_const t (Real.pi / 2)
  have hv3 : curveVel γ 3 = fun _ => ω := by
    ext t
    change deriv (fun u : ℝ => ω * u) t = ω
    simp
  have hacc : ∀ lam : Fin 4, curveAcc γ lam s = 0 := by
    intro lam
    have hrew : curveAcc γ lam s = deriv (curveVel γ lam) s := by
      simp [curveAcc, iteratedDeriv_succ]
      rfl
    rw [hrew]
    match lam with
    | 0 => rw [hv0]; exact deriv_const s α
    | 1 => rw [hv1]; exact deriv_const s 0
    | 2 => rw [hv2]; exact deriv_const s 0
    | 3 => rw [hv3]; exact deriv_const s ω
  have hgeo_expand : ∀ lam : Fin 4,
      (curveAcc γ lam s +
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          (schwarzschild M).christoffel lam μ ν (γ s) * curveVel γ μ s * curveVel γ ν s = 0) ↔
      ((schwarzschild M).christoffel lam 0 0 (γ s) * α * α +
       (schwarzschild M).christoffel lam 0 3 (γ s) * α * ω +
       (schwarzschild M).christoffel lam 3 0 (γ s) * ω * α +
       (schwarzschild M).christoffel lam 3 3 (γ s) * ω * ω = 0) := by
    intro lam
    rw [hacc lam, zero_add]
    simp only [Fin.sum_univ_four, hv0, hv1, hv2, hv3, mul_zero, add_zero]
    constructor <;> intro h <;> linarith
  have h0 : (schwarzschild M).christoffel 0 0 0 (γ s) * α * α +
      (schwarzschild M).christoffel 0 0 3 (γ s) * α * ω +
      (schwarzschild M).christoffel 0 3 0 (γ s) * ω * α +
      (schwarzschild M).christoffel 0 3 3 (γ s) * ω * ω = 0 := by
    rw [schwarzschild_christoffel_eq_zero hx (by simp [schwarzschildChristoffelSupport]),
        schwarzschild_christoffel_eq_zero hx (by simp [schwarzschildChristoffelSupport]),
        schwarzschild_christoffel_eq_zero hx (by simp [schwarzschildChristoffelSupport]),
        schwarzschild_christoffel_eq_zero hx (by simp [schwarzschildChristoffelSupport])]
    ring
  have h2 : (schwarzschild M).christoffel 2 0 0 (γ s) * α * α +
      (schwarzschild M).christoffel 2 0 3 (γ s) * α * ω +
      (schwarzschild M).christoffel 2 3 0 (γ s) * ω * α +
      (schwarzschild M).christoffel 2 3 3 (γ s) * ω * ω = 0 := by
    rw [schwarzschild_christoffel_eq_zero hx (by simp [schwarzschildChristoffelSupport]),
        schwarzschild_christoffel_eq_zero hx (by simp [schwarzschildChristoffelSupport]),
        schwarzschild_christoffel_eq_zero hx (by simp [schwarzschildChristoffelSupport]),
        schwarzschild_christoffel_2_3_3 hx]
    simp [γ, Real.cos_pi_div_two]
  have h3 : (schwarzschild M).christoffel 3 0 0 (γ s) * α * α +
      (schwarzschild M).christoffel 3 0 3 (γ s) * α * ω +
      (schwarzschild M).christoffel 3 3 0 (γ s) * ω * α +
      (schwarzschild M).christoffel 3 3 3 (γ s) * ω * ω = 0 := by
    rw [schwarzschild_christoffel_eq_zero hx (by simp [schwarzschildChristoffelSupport]),
        schwarzschild_christoffel_eq_zero hx (by simp [schwarzschildChristoffelSupport]),
        schwarzschild_christoffel_eq_zero hx (by simp [schwarzschildChristoffelSupport]),
        schwarzschild_christoffel_eq_zero hx (by simp [schwarzschildChristoffelSupport])]
    ring
  have h1_iff :
      ((schwarzschild M).christoffel 1 0 0 (γ s) * α * α +
       (schwarzschild M).christoffel 1 0 3 (γ s) * α * ω +
       (schwarzschild M).christoffel 1 3 0 (γ s) * ω * α +
       (schwarzschild M).christoffel 1 3 3 (γ s) * ω * ω = 0) ↔
      ω ^ 2 * r₀ ^ 3 = M * α ^ 2 := by
    rw [schwarzschild_christoffel_1_0_0 hx,
        schwarzschild_christoffel_eq_zero hx (by simp [schwarzschildChristoffelSupport]),
        schwarzschild_christoffel_eq_zero hx (by simp [schwarzschildChristoffelSupport]),
        schwarzschild_christoffel_1_3_3 hx]
    have hr_val : γ s 1 = r₀ := rfl
    have hth_val : γ s 2 = Real.pi / 2 := rfl
    rw [hr_val, hth_val, Real.sin_pi_div_two]
    simp only [one_pow, mul_one, zero_mul, add_zero]
    have hr₀_ne : r₀ ≠ 0 := hr₀.ne'
    have hfac :
        M * (1 - 2 * M / r₀) / r₀ ^ 2 * α * α + -(r₀ * (1 - 2 * M / r₀)) * ω * ω =
        (1 - 2 * M / r₀) / r₀ ^ 2 * (M * α ^ 2 - ω ^ 2 * r₀ ^ 3) := by
      field_simp [hr₀_ne]
      ring
    rw [hfac, mul_eq_zero]
    have hcoeff : (1 - 2 * M / r₀) / r₀ ^ 2 ≠ 0 := div_ne_zero hf₀ (pow_ne_zero 2 hr₀_ne)
    simp [hcoeff, sub_eq_zero, eq_comm]
  constructor
  · intro h
    exact h1_iff.mp ((hgeo_expand 1).mp (h 1))
  · intro h lam
    rw [hgeo_expand lam]
    match lam with
    | 0 => exact h0
    | 1 => exact h1_iff.mpr h
    | 2 => exact h2
    | 3 => exact h3

end SchwarzschildGeodesics

end PseudoRiemannian
