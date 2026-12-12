import PseudoRiemannian.Basic.Geodesic
import PseudoRiemannian.Solutions.KerrInvariants
import PseudoRiemannian.Solutions.KerrSpecification
import PseudoRiemannian.Analysis.Inextendibility
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Principal null geodesics of Kerr and the ring singularity

All statements are about the Boyer–Lindquist chart `kerrMetric M a` on `kerrDomain M a`
(`Σ > 0`, `Δ > 0`, `sin θ ≠ 0`). For `0 < |a| ≤ M` (the black-hole case; the lemmas themselves
assume nothing about `|a|` versus `M`) this chart covers the exterior `r > r₊` and the inner region
`r < r₋` (including `r ≤ 0`), but **not** the horizons `Δ = 0` nor the band `r₋ < r < r₊`:
a geodesic from the exterior to the ring has to cross the horizons, which needs the ingoing
Kerr–Schild chart (PR #52). We therefore work inside the inner region, where the BL chart
suffices.

## Main results

* `MetricField.isGeodesicAt_of_lowered`: the geodesic equation follows from its index-lowered
  form `g_{σρ} γ''^ρ + Γ_{σμν} γ'^μ γ'^ν = 0` (the metric is invertible on its domain).
* `kerr_partialDeriv_val`: all first partial derivatives of the BL metric components.
* `kerr_principalNull_isGeodesicAt`, `kerr_principalNull_curveNormSq`: every curve with
  `θ = θ₀`, `r = r₀ + k λ`, `dt/dλ = E (r² + a²)/Δ`, `dφ/dλ = a E/Δ`, `k² = E²`, is an affinely
  parametrised null geodesic wherever it lies in the chart (the principal null congruences;
  `k = E` outgoing, `k = -E` ingoing; at `θ₀ = π/2` these are the equatorial null geodesics with
  `L = a E`; the values of the conserved quantities are a SymPy/prose remark, not a Lean statement).
* `kerr_equatorial_principal_null_geodesic`: an explicit ingoing equatorial principal null
  geodesic (time and azimuth given by integrals) on the affine interval `(0, r₀/E)`, staying in
  the chart, with `Σ → 0` and Kretschmann `K = 48 M²/r⁶ → +∞` as `λ → r₀/E` from below, i.e.
  it reaches the ring `r = 0, θ = π/2` at finite affine parameter.
* `kerr_no_C2_extension_of_sigma_tendsto_zero`: along **any** curve in the chart with `Σ → 0`
  (so `K² + P² → ∞`) on which `P` stays bounded, there is no `C²` endpoint extension.
* `kerr_equatorial_principal_null_no_C2_extension`: along this geodesic there is no `C²` endpoint
  extension in the sense of `C2EndpointExtension` (derived from `K² + P² → ∞`).

## What is *not* claimed

* Nothing about the horizons, or about the Kerr–Schild chart.
* The inextendibility statement is the local, chart-level one of
  `PseudoRiemannian.Analysis.Inextendibility`; the passage to a manifold-level statement is prose.
* Anything about `θ₀ ≠ π/2` beyond the geodesic property. (Prose remark, not proved here: along
  such a curve `Σ ≥ a² cos² θ₀ > 0`, so it does not reach `Σ = 0`; it crosses `r = 0` through the
  disc.)
* The link between the coordinate tangent of these curves and the Carter-frame null vector
  `e₀ + ε e₁` used in `kerrFrameR_principal_tidal` (the tangent is `E √(Σ/Δ) (e₀ + ε e₁)`): that
  link is checked in SymPy, not in Lean.
-/

namespace PseudoRiemannian

open Filter Topology Set

/-! ### Lowered form of the geodesic equation -/

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-- The geodesic equation holds as soon as its index-lowered form holds:
`∑ ρ, g_{σρ} γ''^ρ + ∑ μ ν, Γ_{σμν} γ'^μ γ'^ν = 0` for every `σ`. -/
theorem isGeodesicAt_of_lowered {γ : ℝ → Fin n → ℝ} {s : ℝ} (hx : γ s ∈ g.domain)
    (h : ∀ σ : Fin n, ∑ ρ : Fin n, g.val (γ s) σ ρ * curveAcc γ ρ s +
      ∑ μ : Fin n, ∑ ν : Fin n,
        g.christoffelLower σ μ ν (γ s) * curveVel γ μ s * curveVel γ ν s = 0) :
    g.IsGeodesicAt γ s := by
  set w : Fin n → ℝ := fun l => curveAcc γ l s +
    ∑ μ : Fin n, ∑ ν : Fin n, g.christoffel l μ ν (γ s) * curveVel γ μ s * curveVel γ ν s
    with hw_def
  have hw : (g.val (γ s)).mulVec w = 0 := by
    funext σ
    rw [Pi.zero_apply, ← h σ]
    simp only [Matrix.mulVec, dotProduct, hw_def, mul_add, Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← g.sum_val_mul_christoffel hx σ μ ν, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ _ => by ring
  have hw0 : w = 0 := Matrix.eq_zero_of_mulVec_eq_zero (g.det_ne_zero _ hx) hw
  intro l
  exact congrFun hw0 l

end MetricField

/-! ### Boyer–Lindquist components as functions of `(r, θ)` and their derivatives -/

/-- Smoothness of the Kerr metric, from the Carter coframe. -/
theorem kerrMetric_isSmooth (M a : ℝ) : (kerrMetric M a).IsSmooth 2 :=
  (kerrCoframe M a).metric_isSmooth (kerrCoframe_isSmooth M a)

/-- The Boyer–Lindquist entry `g_{μν}` as a function of `(r, θ)`. -/
noncomputable def kerrBLEntry (M a : ℝ) (μ ν : Fin 4) (r θ : ℝ) : ℝ :=
  kerrBoyerLindquistMatrix M a ![0, r, θ, 0] μ ν

/-- `∂_r g_{μν}` as a function of `(r, θ)`. -/
noncomputable def kerrDGr (M a : ℝ) (μ ν : Fin 4) (r θ : ℝ) : ℝ :=
  match μ, ν with
  | 0, 0 => 2 * M * (a ^ 2 * Real.cos θ ^ 2 - r ^ 2) / kerrSigma a r θ ^ 2
  | 0, 3 => -2 * M * a * Real.sin θ ^ 2 * (a ^ 2 * Real.cos θ ^ 2 - r ^ 2) / kerrSigma a r θ ^ 2
  | 3, 0 => -2 * M * a * Real.sin θ ^ 2 * (a ^ 2 * Real.cos θ ^ 2 - r ^ 2) / kerrSigma a r θ ^ 2
  | 1, 1 => (2 * r * kerrDelta M a r - kerrSigma a r θ * (2 * r - 2 * M)) / kerrDelta M a r ^ 2
  | 2, 2 => 2 * r
  | 3, 3 => ((4 * r * (r ^ 2 + a ^ 2) - (2 * r - 2 * M) * a ^ 2 * Real.sin θ ^ 2) *
        Real.sin θ ^ 2 * kerrSigma a r θ -
      ((r ^ 2 + a ^ 2) ^ 2 - kerrDelta M a r * a ^ 2 * Real.sin θ ^ 2) * Real.sin θ ^ 2 *
        (2 * r)) / kerrSigma a r θ ^ 2
  | _, _ => 0

/-- `∂_θ g_{μν}` as a function of `(r, θ)`. -/
noncomputable def kerrDGth (M a : ℝ) (μ ν : Fin 4) (r θ : ℝ) : ℝ :=
  match μ, ν with
  | 0, 0 => 4 * M * r * a ^ 2 * Real.cos θ * Real.sin θ / kerrSigma a r θ ^ 2
  | 0, 3 => -4 * M * a * r * Real.sin θ * Real.cos θ * (r ^ 2 + a ^ 2) / kerrSigma a r θ ^ 2
  | 3, 0 => -4 * M * a * r * Real.sin θ * Real.cos θ * (r ^ 2 + a ^ 2) / kerrSigma a r θ ^ 2
  | 1, 1 => -2 * a ^ 2 * Real.cos θ * Real.sin θ / kerrDelta M a r
  | 2, 2 => -2 * a ^ 2 * Real.cos θ * Real.sin θ
  | 3, 3 => ((-(kerrDelta M a r * a ^ 2 * (2 * Real.sin θ * Real.cos θ)) * Real.sin θ ^ 2 +
        ((r ^ 2 + a ^ 2) ^ 2 - kerrDelta M a r * a ^ 2 * Real.sin θ ^ 2) *
          (2 * Real.sin θ * Real.cos θ)) * kerrSigma a r θ -
      ((r ^ 2 + a ^ 2) ^ 2 - kerrDelta M a r * a ^ 2 * Real.sin θ ^ 2) * Real.sin θ ^ 2 *
        (-2 * a ^ 2 * Real.cos θ * Real.sin θ)) / kerrSigma a r θ ^ 2
  | _, _ => 0

/-- All coordinate partial derivatives `∂_i g_{μν}` of the BL metric, as functions of `(r, θ)`. -/
noncomputable def kerrDG (M a : ℝ) (i μ ν : Fin 4) (r θ : ℝ) : ℝ :=
  match i with
  | 1 => kerrDGr M a μ ν r θ
  | 2 => kerrDGth M a μ ν r θ
  | _ => 0

section Derivatives

variable {M a : ℝ}

private theorem hasDerivAt_sigma_r (r θ : ℝ) :
    HasDerivAt (fun r => kerrSigma a r θ) (2 * r) r := by
  have h := (hasDerivAt_pow 2 r).add_const (a ^ 2 * Real.cos θ ^ 2)
  simpa [kerrSigma] using h

private theorem hasDerivAt_sigma_th (r θ : ℝ) :
    HasDerivAt (fun θ => kerrSigma a r θ) (-2 * a ^ 2 * Real.cos θ * Real.sin θ) θ := by
  have h := (((Real.hasDerivAt_cos θ).pow 2).const_mul (a ^ 2)).const_add (r ^ 2)
  refine h.congr_deriv ?_
  push_cast
  ring

private theorem hasDerivAt_delta_r (r : ℝ) :
    HasDerivAt (fun r => kerrDelta M a r) (2 * r - 2 * M) r := by
  have h := ((hasDerivAt_pow 2 r).sub ((hasDerivAt_id' r).const_mul (2 * M))).add_const (a ^ 2)
  refine h.congr_deriv ?_
  push_cast
  ring

private theorem hasDerivAt_sin_sq (θ : ℝ) :
    HasDerivAt (fun θ => Real.sin θ ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
  refine ((Real.hasDerivAt_sin θ).pow 2).congr_deriv ?_
  push_cast
  ring

/-- A differentiable component that agrees with a function of `(r, θ)` on the domain has the
expected partial derivatives. -/
private theorem kerr_pd_of {μ ν : Fin 4} (F dr dth : ℝ → ℝ → ℝ)
    (hF : ∀ y ∈ kerrDomain M a, (kerrMetric M a).val y μ ν = F (y 1) (y 2))
    {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (hdr : HasDerivAt (fun r => F r (x 2)) (dr (x 1) (x 2)) (x 1))
    (hdth : HasDerivAt (fun θ => F (x 1) θ) (dth (x 1) (x 2)) (x 2)) (i : Fin 4) :
    partialDeriv i (fun y => (kerrMetric M a).val y μ ν) x =
      (match i with
        | 1 => dr (x 1) (x 2)
        | 2 => dth (x 1) (x 2)
        | _ => 0) := by
  have heq : (fun y => (kerrMetric M a).val y μ ν) =ᶠ[𝓝 x] fun y => F (y 1) (y 2) :=
    Filter.eventuallyEq_of_mem ((isOpen_kerrDomain M a).mem_nhds hx) hF
  have hdiff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => F (y 1) (y 2)) x :=
    ((kerrMetric M a).differentiableAt_val hx (by norm_num) (kerrMetric_isSmooth M a) μ ν
      ).congr_of_eventuallyEq heq.symm
  rw [partialDeriv_congr_of_eventuallyEq i heq]
  fin_cases i
  · exact partialDeriv_r_th_zero hdiff
  · exact partialDeriv_r_th_one hdiff hdr
  · exact partialDeriv_r_th_two hdiff hdth
  · exact partialDeriv_r_th_three hdiff

private theorem kerr_val_eq_entry (μ ν : Fin 4) :
    ∀ y ∈ kerrDomain M a, (kerrMetric M a).val y μ ν = kerrBLEntry M a μ ν (y 1) (y 2) := by
  intro y hy
  rw [kerrMetric_eq_boyerLindquist M a hy]
  rfl

/-- Every first partial derivative of the BL metric components. -/
theorem kerr_partialDeriv_val {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) (i μ ν : Fin 4) :
    partialDeriv i (fun y => (kerrMetric M a).val y μ ν) x =
      kerrDG M a i μ ν (x 1) (x 2) := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := hx.1.ne'
  have hD : kerrDelta M a (x 1) ≠ 0 := hx.2.1.ne'
  have hsr := hasDerivAt_sigma_r (a := a) (x 1) (x 2)
  have hsth := hasDerivAt_sigma_th (a := a) (x 1) (x 2)
  have hdr := hasDerivAt_delta_r (M := M) (a := a) (x 1)
  have hss := hasDerivAt_sin_sq (x 2)
  -- zero entries
  have hzero : ∀ μ ν : Fin 4, (∀ r θ, kerrBLEntry M a μ ν r θ = 0) →
      (∀ r θ, kerrDGr M a μ ν r θ = 0) → (∀ r θ, kerrDGth M a μ ν r θ = 0) →
      partialDeriv i (fun y => (kerrMetric M a).val y μ ν) x =
        kerrDG M a i μ ν (x 1) (x 2) := by
    intro μ ν h0 hr hth
    have hF : ∀ y ∈ kerrDomain M a, (kerrMetric M a).val y μ ν = (fun _ _ => (0 : ℝ)) (y 1) (y 2) :=
      fun y hy => (kerr_val_eq_entry μ ν y hy).trans (h0 _ _)
    rw [kerr_pd_of (fun _ _ => (0 : ℝ)) (kerrDGr M a μ ν) (kerrDGth M a μ ν) hF hx
      (by rw [hr]; exact hasDerivAt_const _ _) (by rw [hth]; exact hasDerivAt_const _ _) i]
    fin_cases i <;> rfl
  have hentry : ∀ μ ν : Fin 4,
      HasDerivAt (fun r => kerrBLEntry M a μ ν r (x 2)) (kerrDGr M a μ ν (x 1) (x 2)) (x 1) →
      HasDerivAt (fun θ => kerrBLEntry M a μ ν (x 1) θ) (kerrDGth M a μ ν (x 1) (x 2)) (x 2) →
      partialDeriv i (fun y => (kerrMetric M a).val y μ ν) x =
        kerrDG M a i μ ν (x 1) (x 2) := by
    intro μ ν h1 h2
    rw [kerr_pd_of (kerrBLEntry M a μ ν) (kerrDGr M a μ ν) (kerrDGth M a μ ν)
      (kerr_val_eq_entry μ ν) hx h1 h2 i]
    fin_cases i <;> rfl
  fin_cases μ <;> fin_cases ν
  -- (0,0)
  · refine hentry 0 0 ?_ ?_
    · refine ((((hasDerivAt_id' (x 1)).const_mul (2 * M)).div hsr hS).const_sub 1).neg
        |>.congr_deriv ?_
      simp only [kerrDGr]
      field_simp
      unfold kerrSigma
      ring
    · refine (((hasDerivAt_const (x 2) (2 * M * x 1)).div hsth hS).const_sub 1).neg
        |>.congr_deriv ?_
      simp only [kerrDGth]
      field_simp
      ring
  · exact hzero 0 1 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · exact hzero 0 2 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  -- (0,3)
  · refine hentry 0 3 ?_ ?_
    · refine ((((hasDerivAt_id' (x 1)).const_mul (-2 * M * a)).mul_const
        (Real.sin (x 2) ^ 2)).div hsr hS).congr_deriv ?_
      simp only [kerrDGr]
      field_simp
      unfold kerrSigma
      ring
    · refine ((hss.const_mul (-2 * M * a * x 1)).div hsth hS).congr_deriv ?_
      simp only [kerrDGth]
      field_simp
      unfold kerrSigma
      linear_combination (-4 * M * a ^ 3 * x 1 * Real.sin (x 2) * Real.cos (x 2)) *
        Real.sin_sq_add_cos_sq (x 2)
  · exact hzero 1 0 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  -- (1,1)
  · refine hentry 1 1 ?_ ?_
    · refine (hsr.div hdr hD).congr_deriv ?_
      simp only [kerrDGr]
    · refine (hsth.div_const (kerrDelta M a (x 1))).congr_deriv ?_
      simp only [kerrDGth]
  · exact hzero 1 2 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · exact hzero 1 3 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · exact hzero 2 0 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · exact hzero 2 1 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  -- (2,2)
  · exact hentry 2 2 hsr hsth
  · exact hzero 2 3 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  -- (3,0)
  · refine hentry 3 0 ?_ ?_
    · refine ((((hasDerivAt_id' (x 1)).const_mul (-2 * M * a)).mul_const
        (Real.sin (x 2) ^ 2)).div hsr hS).congr_deriv ?_
      simp only [kerrDGr]
      field_simp
      unfold kerrSigma
      ring
    · refine ((hss.const_mul (-2 * M * a * x 1)).div hsth hS).congr_deriv ?_
      simp only [kerrDGth]
      field_simp
      unfold kerrSigma
      linear_combination (-4 * M * a ^ 3 * x 1 * Real.sin (x 2) * Real.cos (x 2)) *
        Real.sin_sq_add_cos_sq (x 2)
  · exact hzero 3 1 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · exact hzero 3 2 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  -- (3,3)
  · refine hentry 3 3 ?_ ?_
    · refine (((((hasDerivAt_pow 2 (x 1)).add_const (a ^ 2)).pow 2).sub
        ((hdr.mul_const (a ^ 2)).mul_const (Real.sin (x 2) ^ 2))).mul_const
          (Real.sin (x 2) ^ 2) |>.div hsr hS).congr_deriv ?_
      simp only [kerrDGr, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, Pi.add_apply]
      push_cast
      ring
    · refine ((((hss.const_mul (kerrDelta M a (x 1) * a ^ 2)).const_sub
        (((x 1) ^ 2 + a ^ 2) ^ 2)).mul hss).div hsth hS).congr_deriv ?_
      simp only [kerrDGth, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, Pi.add_apply]

end Derivatives

/-! ### The principal null congruences -/

/-- The rate `dt/dλ = E (r² + a²)/Δ` along the principal null curve with `r = r₀ + k λ`. -/
noncomputable def kerrPNTimeRate (M a E r₀ k u : ℝ) : ℝ :=
  E * ((r₀ + k * u) ^ 2 + a ^ 2) / kerrDelta M a (r₀ + k * u)

/-- The rate `dφ/dλ = a E/Δ` along the principal null curve with `r = r₀ + k λ`. -/
noncomputable def kerrPNPhiRate (M a E r₀ k u : ℝ) : ℝ :=
  a * E / kerrDelta M a (r₀ + k * u)

/-- The coordinate curve `λ ↦ (T λ, r₀ + k λ, θ₀, Φ λ)`. -/
def kerrPrincipalCurve (T Φ : ℝ → ℝ) (r₀ k θ₀ : ℝ) : ℝ → Fin 4 → ℝ :=
  fun u => ![T u, r₀ + k * u, θ₀, Φ u]

section PrincipalNull

variable {M a E k r₀ θ₀ : ℝ} {T Φ : ℝ → ℝ} {s : ℝ}

private theorem hasDerivAt_radius (u : ℝ) : HasDerivAt (fun u => r₀ + k * u) k u := by
  simpa using ((hasDerivAt_id' u).const_mul k).const_add r₀

private theorem hasDerivAt_delta_radius (u : ℝ) :
    HasDerivAt (fun u => kerrDelta M a (r₀ + k * u)) ((2 * (r₀ + k * u) - 2 * M) * k) u := by
  have h := (hasDerivAt_delta_r (M := M) (a := a) (r₀ + k * u)).comp u
    (hasDerivAt_radius (r₀ := r₀) (k := k) u)
  exact h

private theorem hasDerivAt_timeRate (hD : kerrDelta M a (r₀ + k * s) ≠ 0) :
    HasDerivAt (kerrPNTimeRate M a E r₀ k)
      ((E * (2 * (r₀ + k * s) * k) * kerrDelta M a (r₀ + k * s) -
        E * ((r₀ + k * s) ^ 2 + a ^ 2) * ((2 * (r₀ + k * s) - 2 * M) * k)) /
        kerrDelta M a (r₀ + k * s) ^ 2) s := by
  have h1 : HasDerivAt (fun u => (r₀ + k * u) ^ 2) (2 * (r₀ + k * s) * k) s := by
    refine ((hasDerivAt_radius s).pow 2).congr_deriv ?_
    push_cast
    ring
  have h := ((h1.add_const (a ^ 2)).const_mul E).div (hasDerivAt_delta_radius s) hD
  refine h.congr_deriv ?_
  ring

private theorem hasDerivAt_phiRate (hD : kerrDelta M a (r₀ + k * s) ≠ 0) :
    HasDerivAt (kerrPNPhiRate M a E r₀ k)
      (-(a * E) * ((2 * (r₀ + k * s) - 2 * M) * k) / kerrDelta M a (r₀ + k * s) ^ 2) s := by
  have h := (hasDerivAt_const s (a * E)).div (hasDerivAt_delta_radius s) hD
  refine h.congr_deriv ?_
  ring

/-- Velocity and acceleration of the principal null curve at `s`. -/
private theorem principal_kinematics
    (hT : ∀ᶠ u in 𝓝 s, HasDerivAt T (kerrPNTimeRate M a E r₀ k u) u)
    (hΦ : ∀ᶠ u in 𝓝 s, HasDerivAt Φ (kerrPNPhiRate M a E r₀ k u) u)
    (hD : kerrDelta M a (r₀ + k * s) ≠ 0) :
    let γ := kerrPrincipalCurve T Φ r₀ k θ₀
    curveVel γ 0 s = kerrPNTimeRate M a E r₀ k s ∧ curveVel γ 1 s = k ∧
    curveVel γ 2 s = 0 ∧ curveVel γ 3 s = kerrPNPhiRate M a E r₀ k s ∧
    curveAcc γ 0 s =
      (E * (2 * (r₀ + k * s) * k) * kerrDelta M a (r₀ + k * s) -
        E * ((r₀ + k * s) ^ 2 + a ^ 2) * ((2 * (r₀ + k * s) - 2 * M) * k)) /
        kerrDelta M a (r₀ + k * s) ^ 2 ∧
    curveAcc γ 1 s = 0 ∧ curveAcc γ 2 s = 0 ∧
    curveAcc γ 3 s =
      -(a * E) * ((2 * (r₀ + k * s) - 2 * M) * k) / kerrDelta M a (r₀ + k * s) ^ 2 := by
  intro γ
  have hacc : ∀ f : ℝ → ℝ, iteratedDeriv 2 f s = deriv (deriv f) s := fun f => by
    simp [iteratedDeriv_succ]
  have hr : deriv (fun u => r₀ + k * u) = fun _ => k :=
    funext fun u => (hasDerivAt_radius u).deriv
  have hTd : deriv T =ᶠ[𝓝 s] kerrPNTimeRate M a E r₀ k := by
    filter_upwards [hT] with u hu
    exact hu.deriv
  have hΦd : deriv Φ =ᶠ[𝓝 s] kerrPNPhiRate M a E r₀ k := by
    filter_upwards [hΦ] with u hu
    exact hu.deriv
  refine ⟨hT.self_of_nhds.deriv, (hasDerivAt_radius s).deriv, ?_, hΦ.self_of_nhds.deriv,
    ?_, ?_, ?_, ?_⟩
  · change deriv (fun _ : ℝ => θ₀) s = 0
    exact deriv_const s θ₀
  · change iteratedDeriv 2 T s = _
    rw [hacc, hTd.deriv_eq]
    exact (hasDerivAt_timeRate hD).deriv
  · change iteratedDeriv 2 (fun u => r₀ + k * u) s = 0
    rw [hacc, hr]
    exact deriv_const s k
  · change iteratedDeriv 2 (fun _ : ℝ => θ₀) s = 0
    rw [hacc]
    simp
  · change iteratedDeriv 2 Φ s = _
    rw [hacc, hΦd.deriv_eq]
    exact (hasDerivAt_phiRate hD).deriv

/-- **Principal null congruences are geodesics.** Wherever the curve
`λ ↦ (T λ, r₀ + k λ, θ₀, Φ λ)` with `T' = E (r² + a²)/Δ`, `Φ' = a E/Δ` and `k² = E²` lies in the
Boyer–Lindquist chart, it satisfies the geodesic equation of the verified Kerr metric. -/
theorem kerr_principalNull_isGeodesicAt (hk : k ^ 2 = E ^ 2)
    (hT : ∀ᶠ u in 𝓝 s, HasDerivAt T (kerrPNTimeRate M a E r₀ k u) u)
    (hΦ : ∀ᶠ u in 𝓝 s, HasDerivAt Φ (kerrPNPhiRate M a E r₀ k u) u)
    (hx : kerrPrincipalCurve T Φ r₀ k θ₀ s ∈ kerrDomain M a) :
    (kerrMetric M a).IsGeodesicAt (kerrPrincipalCurve T Φ r₀ k θ₀) s := by
  have h1 : kerrPrincipalCurve T Φ r₀ k θ₀ s 1 = r₀ + k * s := rfl
  have h2 : kerrPrincipalCurve T Φ r₀ k θ₀ s 2 = θ₀ := rfl
  have hS : kerrSigma a (r₀ + k * s) θ₀ ≠ 0 := by rw [← h1, ← h2]; exact hx.1.ne'
  have hD : kerrDelta M a (r₀ + k * s) ≠ 0 := by rw [← h1]; exact hx.2.1.ne'
  obtain ⟨hv0, hv1, hv2, hv3, ha0, ha1, ha2, ha3⟩ :=
    principal_kinematics (θ₀ := θ₀) hT hΦ hD
  refine (kerrMetric M a).isGeodesicAt_of_lowered hx fun σ => ?_
  have hsc : Real.sin θ₀ ^ 2 + Real.cos θ₀ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ₀
  simp only [Fin.sum_univ_four, MetricField.christoffelLower, kerr_partialDeriv_val hx,
    kerrMetric_eq_boyerLindquist M a hx, hv0, hv1, hv2, hv3, ha0, ha1, ha2, ha3]
  fin_cases σ <;>
    simp [h1, h2, kerrDG, kerrDGr, kerrDGth, kerrBoyerLindquistMatrix, kerrPNTimeRate,
      kerrPNPhiRate, kerrSigma, kerrDelta] at hS hD ⊢
  all_goals
    generalize Real.sin θ₀ = S at *
    generalize Real.cos θ₀ = C at *
    generalize r₀ + k * s = r at *
    field_simp
    rw [mul_zero, div_eq_zero_iff]
    left
  · linear_combination 2 * E * M * a ^ 2 * k * (-C ^ 2 * a ^ 4 + C ^ 2 * a ^ 2 * r ^ 2 -
      4 * M * r ^ 3 + a ^ 2 * r ^ 2 + 3 * r ^ 4) * hsc
  · linear_combination -2 * E ^ 2 * a ^ 2 * (-C ^ 4 * M * a ^ 4 + C ^ 4 * a ^ 4 * r +
      C ^ 2 * M * S ^ 2 * a ^ 4 - C ^ 2 * M * a ^ 4 - C ^ 2 * M * a ^ 2 * r ^ 2 -
      C ^ 2 * S ^ 2 * a ^ 4 * r + 2 * C ^ 2 * a ^ 2 * r ^ 3 - M * S ^ 2 * a ^ 2 * r ^ 2 +
      M * a ^ 2 * r ^ 2 + 2 * M * r ^ 4 + S ^ 2 * a ^ 4 * r + r ^ 5) * hsc +
      -2 * (C ^ 2 * a ^ 2 + r ^ 2) ^ 2 * (-C ^ 2 * M * a ^ 2 + C ^ 2 * a ^ 2 * r + M * r ^ 2 -
        a ^ 2 * r) * hk
  · linear_combination 2 * C * E ^ 2 * S * a ^ 4 * (-2 * C ^ 2 * M * a ^ 2 * r + C ^ 2 * a ^ 4 +
      C ^ 2 * a ^ 2 * r ^ 2 - 2 * M * S ^ 2 * a ^ 2 * r - 2 * M * a ^ 2 * r - 4 * M * r ^ 3 +
      S ^ 2 * a ^ 4 + S ^ 2 * a ^ 2 * r ^ 2 + a ^ 2 * r ^ 2 + r ^ 4) * hsc +
      2 * C * S * a ^ 2 * (C ^ 2 * a ^ 2 + r ^ 2) ^ 2 * (-2 * M * r + a ^ 2 + r ^ 2) * hk
  · linear_combination 4 * E * S ^ 2 * a ^ 3 * k * r * (-2 * M * r + a ^ 2 + r ^ 2) ^ 2 * hsc

/-- The principal null curves are null. -/
theorem kerr_principalNull_curveNormSq (hk : k ^ 2 = E ^ 2)
    (hT : ∀ᶠ u in 𝓝 s, HasDerivAt T (kerrPNTimeRate M a E r₀ k u) u)
    (hΦ : ∀ᶠ u in 𝓝 s, HasDerivAt Φ (kerrPNPhiRate M a E r₀ k u) u)
    (hx : kerrPrincipalCurve T Φ r₀ k θ₀ s ∈ kerrDomain M a) :
    (kerrMetric M a).curveNormSq (kerrPrincipalCurve T Φ r₀ k θ₀) s = 0 := by
  have h1 : kerrPrincipalCurve T Φ r₀ k θ₀ s 1 = r₀ + k * s := rfl
  have h2 : kerrPrincipalCurve T Φ r₀ k θ₀ s 2 = θ₀ := rfl
  have hS : kerrSigma a (r₀ + k * s) θ₀ ≠ 0 := by rw [← h1, ← h2]; exact hx.1.ne'
  have hD : kerrDelta M a (r₀ + k * s) ≠ 0 := by rw [← h1]; exact hx.2.1.ne'
  obtain ⟨hv0, hv1, hv2, hv3, -⟩ := principal_kinematics (θ₀ := θ₀) hT hΦ hD
  unfold MetricField.curveNormSq
  have hsc : Real.sin θ₀ ^ 2 + Real.cos θ₀ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ₀
  simp only [Fin.sum_univ_four, kerrMetric_eq_boyerLindquist M a hx, hv0, hv1, hv2, hv3]
  simp [h1, h2, kerrBoyerLindquistMatrix, kerrPNTimeRate, kerrPNPhiRate, kerrSigma,
    kerrDelta] at hS hD ⊢
  generalize Real.sin θ₀ = S at *
  generalize Real.cos θ₀ = C at *
  generalize r₀ + k * s = r at *
  field_simp
  rw [mul_zero, div_eq_zero_iff]
  left
  linear_combination E ^ 2 * a ^ 2 * (-2 * C ^ 2 * M * a ^ 2 * r + C ^ 2 * a ^ 4 +
    C ^ 2 * a ^ 2 * r ^ 2 + 2 * M * S ^ 2 * a ^ 2 * r - 2 * M * a ^ 2 * r - 4 * M * r ^ 3 -
    S ^ 2 * a ^ 4 - S ^ 2 * a ^ 2 * r ^ 2 + a ^ 2 * r ^ 2 + r ^ 4) * hsc +
    (C ^ 2 * a ^ 2 + r ^ 2) ^ 2 * (-2 * M * r + a ^ 2 + r ^ 2) * hk

end PrincipalNull

/-! ### `K² + P² → ∞` excludes `C²` endpoint extensions (when `P` stays bounded) -/

/-- **Inextendibility through the ring from `K² + P² → ∞`.** Let `γ` be any curve (no geodesic
hypothesis) that eventually lies in the Boyer–Lindquist chart and along which `Σ → 0`. Then
`K² + P² → ∞` (`kerr_curvature_tendsto_atTop`). If moreover the Pontryagin-type pseudoscalar `P`
stays bounded along `γ` — e.g. on the equator, where `P = 0` — then `|K| → ∞`, and the abstract
lemma (`kretschmannInvariant`) shows that the Kerr metric has no `C²` endpoint extension along `γ`.

The boundedness of `P` is needed only because the library does not know `P` as a
chart-transition invariant (it is a pseudoscalar defined through the oriented Carter frame).
Superseded by `kerr_ring_no_C2_extension` (`Solutions/KerrGeodesicsRing.lean`), which drops the
bound on `P` by using the orientation-free invariants `tr O²` and `tr O³`. -/
theorem kerr_no_C2_extension_of_sigma_tendsto_zero {M a : ℝ} (hM : M ≠ 0) {ι : Type*}
    {l : Filter ι} [l.NeBot] (γ : ι → Fin 4 → ℝ) (hγ : ∀ᶠ i in l, γ i ∈ kerrDomain M a)
    (hSig : Tendsto (fun i => kerrSigma a (γ i 1) (γ i 2)) l (𝓝 0)) {C : ℝ}
    (hP : ∀ᶠ i in l, |kerrPontryagin M a (γ i)| ≤ C) :
    IsEmpty (C2EndpointExtension (kerrMetric M a) γ l) := by
  have hKP := kerr_curvature_tendsto_atTop hM a γ hγ hSig
  refine (kretschmannInvariant 4).isEmpty_extension_of_tendsto_abs_atTop ?_
  refine tendsto_atTop.2 fun b => ?_
  -- pure real arithmetic, kept away from the curvature expressions (avoids `maxRecDepth`)
  have key : ∀ K P : ℝ, b ^ 2 + C ^ 2 ≤ K ^ 2 + P ^ 2 → |P| ≤ C → b ≤ |K| := by
    intro K P h1 h2
    have hP2 : P ^ 2 ≤ C ^ 2 := by nlinarith [abs_nonneg P, sq_abs P]
    by_contra hlt
    push_neg at hlt
    have hK0 : 0 ≤ |K| := abs_nonneg K
    nlinarith [sq_abs K, mul_pos (sub_pos.2 hlt) (by linarith : 0 < b + |K|)]
  filter_upwards [tendsto_atTop.1 hKP (b ^ 2 + C ^ 2), hP] with i hi hPi
  exact key _ _ hi hPi

/-! ### The equatorial principal null geodesic reaching the ring -/

/-- A sufficient explicit condition for `Δ > 0` near `r = 0`: `0 ≤ r < a²/(2M)` with `M > 0`.
(For `M > 0`, `0 < |a| ≤ M` one has `a²/(2M) ≤ r₋`, so this lies inside the inner horizon.) -/
theorem kerrDelta_pos_of_lt {M a r : ℝ} (hM : 0 < M) (hr : 0 ≤ r) (hlt : r < a ^ 2 / (2 * M)) :
    0 < kerrDelta M a r := by
  have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).1 hlt
  unfold kerrDelta
  nlinarith [sq_nonneg r]

/-- The explicit ingoing equatorial principal null curve: `r = r₀ - E λ`, `θ = π/2`,
`t(λ) = ∫₀^λ E (r² + a²)/Δ`, `φ(λ) = ∫₀^λ a E/Δ`. -/
noncomputable def kerrEquatorialPN (M a E r₀ : ℝ) : ℝ → Fin 4 → ℝ :=
  kerrPrincipalCurve (fun s => ∫ u in (0 : ℝ)..s, kerrPNTimeRate M a E r₀ (-E) u)
    (fun s => ∫ u in (0 : ℝ)..s, kerrPNPhiRate M a E r₀ (-E) u) r₀ (-E) (Real.pi / 2)

@[simp] theorem kerrEquatorialPN_one (M a E r₀ s : ℝ) :
    kerrEquatorialPN M a E r₀ s 1 = r₀ + -E * s := rfl

@[simp] theorem kerrEquatorialPN_two (M a E r₀ s : ℝ) :
    kerrEquatorialPN M a E r₀ s 2 = Real.pi / 2 := rfl

section Equatorial

variable {M a E r₀ : ℝ}

private theorem radius_pos_of_mem (hE : 0 < E) {u : ℝ} (hu : u < r₀ / E) : 0 < r₀ + -E * u := by
  have h := (lt_div_iff₀ hE).1 hu
  linarith

private theorem delta_pos_on (hE : 0 < E) (hΔ : ∀ r, 0 < r → r ≤ r₀ → 0 < kerrDelta M a r)
    {u : ℝ} (hu : u ∈ Ico 0 (r₀ / E)) : 0 < kerrDelta M a (r₀ + -E * u) :=
  hΔ _ (radius_pos_of_mem hE hu.2) (by nlinarith [hu.1])

private theorem continuousOn_timeRate (hE : 0 < E)
    (hΔ : ∀ r, 0 < r → r ≤ r₀ → 0 < kerrDelta M a r) :
    ContinuousOn (kerrPNTimeRate M a E r₀ (-E)) (Ico 0 (r₀ / E)) := by
  have hnum : Continuous fun u : ℝ => E * ((r₀ + -E * u) ^ 2 + a ^ 2) := by fun_prop
  have hden : Continuous fun u : ℝ => kerrDelta M a (r₀ + -E * u) := by
    unfold kerrDelta; fun_prop
  exact hnum.continuousOn.div hden.continuousOn fun u hu => (delta_pos_on hE hΔ hu).ne'

private theorem continuousOn_phiRate (hE : 0 < E)
    (hΔ : ∀ r, 0 < r → r ≤ r₀ → 0 < kerrDelta M a r) :
    ContinuousOn (kerrPNPhiRate M a E r₀ (-E)) (Ico 0 (r₀ / E)) := by
  have hden : Continuous fun u : ℝ => kerrDelta M a (r₀ + -E * u) := by
    unfold kerrDelta; fun_prop
  exact continuousOn_const.div hden.continuousOn fun u hu => (delta_pos_on hE hΔ hu).ne'

/-- Fundamental theorem of calculus on `[0, s] ⊆ [0, b)` for an integrand continuous on `[0, b)`. -/
private theorem hasDerivAt_integral_of_continuousOn {f : ℝ → ℝ} {b : ℝ}
    (hf : ContinuousOn f (Ico 0 b)) {s : ℝ} (hs : s ∈ Ioo 0 b) :
    HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, f u) (f s) s := by
  have hsub : uIcc 0 s ⊆ Ico 0 b := by
    rw [uIcc_of_le hs.1.le]
    exact Icc_subset_Ico_right hs.2
  have hint : IntervalIntegrable f MeasureTheory.volume 0 s := (hf.mono hsub).intervalIntegrable
  have hopen : ContinuousOn f (Ioo 0 b) := hf.mono Ioo_subset_Ico_self
  have hmeas : StronglyMeasurableAtFilter f (𝓝 s) :=
    hopen.stronglyMeasurableAtFilter isOpen_Ioo s hs
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas
    (hopen.continuousAt (isOpen_Ioo.mem_nhds hs))

/-- On `(0, r₀/E)` the explicit curve lies in the Boyer–Lindquist chart. -/
theorem kerrEquatorialPN_mem (hE : 0 < E) (hΔ : ∀ r, 0 < r → r ≤ r₀ → 0 < kerrDelta M a r)
    {s : ℝ} (hs : s ∈ Ioo 0 (r₀ / E)) : kerrEquatorialPN M a E r₀ s ∈ kerrDomain M a := by
  have hr := radius_pos_of_mem hE hs.2
  refine ⟨?_, ?_, ?_⟩
  · simp only [kerrEquatorialPN_one, kerrEquatorialPN_two, kerrSigma, Real.cos_pi_div_two]
    positivity
  · exact delta_pos_on hE hΔ ⟨hs.1.le, hs.2⟩
  · simp [Real.sin_pi_div_two]

/-- **D-01.** The explicit ingoing equatorial principal null curve (`L = a E`) is an affinely
parametrised null geodesic of the verified Kerr metric at every affine parameter in
`(0, r₀/E)`, staying inside the Boyer–Lindquist chart, provided `Δ > 0` on `(0, r₀]`. -/
theorem kerr_equatorial_principal_null_geodesic (hE : 0 < E)
    (hΔ : ∀ r, 0 < r → r ≤ r₀ → 0 < kerrDelta M a r) {s : ℝ} (hs : s ∈ Ioo 0 (r₀ / E)) :
    kerrEquatorialPN M a E r₀ s ∈ kerrDomain M a ∧
      (kerrMetric M a).IsGeodesicAt (kerrEquatorialPN M a E r₀) s ∧
      (kerrMetric M a).curveNormSq (kerrEquatorialPN M a E r₀) s = 0 := by
  have hx := kerrEquatorialPN_mem hE hΔ hs
  have hT : ∀ᶠ u in 𝓝 s, HasDerivAt (fun t => ∫ v in (0 : ℝ)..t, kerrPNTimeRate M a E r₀ (-E) v)
      (kerrPNTimeRate M a E r₀ (-E) u) u := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
    exact hasDerivAt_integral_of_continuousOn (continuousOn_timeRate hE hΔ) hu
  have hΦ : ∀ᶠ u in 𝓝 s, HasDerivAt (fun t => ∫ v in (0 : ℝ)..t, kerrPNPhiRate M a E r₀ (-E) v)
      (kerrPNPhiRate M a E r₀ (-E) u) u := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
    exact hasDerivAt_integral_of_continuousOn (continuousOn_phiRate hE hΔ) hu
  have hk : (-E) ^ 2 = E ^ 2 := by ring
  exact ⟨hx, kerr_principalNull_isGeodesicAt hk hT hΦ hx,
    kerr_principalNull_curveNormSq hk hT hΦ hx⟩

/-- **D-02.** Along the curve, `Σ → 0` as the affine parameter increases to the finite value
`r₀/E`: the geodesic runs into the ring `r = 0, θ = π/2` (the boundary of the chart domain). -/
theorem kerrEquatorialPN_sigma_tendsto_zero (hE : 0 < E) :
    Tendsto (fun s => kerrSigma a (kerrEquatorialPN M a E r₀ s 1) (kerrEquatorialPN M a E r₀ s 2))
      (𝓝[<] (r₀ / E)) (𝓝 0) := by
  have hcont : Continuous fun s : ℝ => (r₀ + -E * s) ^ 2 + a ^ 2 * Real.cos (Real.pi / 2) ^ 2 := by
    fun_prop
  have h0 : (r₀ + -E * (r₀ / E)) ^ 2 + a ^ 2 * Real.cos (Real.pi / 2) ^ 2 = 0 := by
    rw [Real.cos_pi_div_two]
    field_simp
    ring
  have h := (hcont.tendsto (r₀ / E)).mono_left (nhdsWithin_le_nhds (s := Iio (r₀ / E)))
  rw [h0] at h
  simp only [kerrEquatorialPN_one, kerrEquatorialPN_two, kerrSigma]
  exact h

/-- On the curve the Kretschmann scalar is `48 M² / r⁶` (equatorial plane). -/
theorem kerrEquatorialPN_kretschmann (hE : 0 < E)
    (hΔ : ∀ r, 0 < r → r ≤ r₀ → 0 < kerrDelta M a r) {s : ℝ} (hs : s ∈ Ioo 0 (r₀ / E)) :
    (kerrMetric M a).kretschmann (kerrEquatorialPN M a E r₀ s) =
      48 * M ^ 2 / (r₀ + -E * s) ^ 6 := by
  have hx := kerrEquatorialPN_mem hE hΔ hs
  have hr := (radius_pos_of_mem hE hs.2).ne'
  rw [kerr_kretschmann M a hx]
  simp only [kerrEquatorialPN_one, kerrEquatorialPN_two, kerrSigma, Real.cos_pi_div_two]
  generalize r₀ + -E * s = r at hr ⊢
  field_simp
  ring

/-- On the curve the Pontryagin-type pseudoscalar of `KerrInvariants` vanishes, so the divergence
of `K² + P²` along it is carried entirely by `K`. -/
theorem kerrEquatorialPN_pontryagin (hE : 0 < E)
    (hΔ : ∀ r, 0 < r → r ≤ r₀ → 0 < kerrDelta M a r) {s : ℝ} (hs : s ∈ Ioo 0 (r₀ / E)) :
    kerrPontryagin M a (kerrEquatorialPN M a E r₀ s) = 0 := by
  rw [kerr_pontryagin M a (kerrEquatorialPN_mem hE hΔ hs)]
  simp [kerrCurvJ, Real.cos_pi_div_two]

/-- **D-02/D-03.** The Kretschmann scalar tends to `+∞` along the curve as the affine parameter
tends to the finite value `r₀/E` (nonzero mass). -/
theorem kerrEquatorialPN_kretschmann_tendsto_atTop (hM : M ≠ 0) (hE : 0 < E) (hr₀ : 0 < r₀)
    (hΔ : ∀ r, 0 < r → r ≤ r₀ → 0 < kerrDelta M a r) :
    Tendsto (fun s => (kerrMetric M a).kretschmann (kerrEquatorialPN M a E r₀ s))
      (𝓝[<] (r₀ / E)) atTop := by
  have hb : (0 : ℝ) < r₀ / E := div_pos hr₀ hE
  have hev : ∀ᶠ s in 𝓝[<] (r₀ / E), s ∈ Ioo 0 (r₀ / E) := Ioo_mem_nhdsLT hb
  -- the radius tends to `0` from above
  have hrad : Tendsto (fun s : ℝ => r₀ + -E * s) (𝓝[<] (r₀ / E)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous fun s : ℝ => r₀ + -E * s := by fun_prop
      have h0 : r₀ + -E * (r₀ / E) = 0 := by field_simp; ring
      have h := (hcont.tendsto (r₀ / E)).mono_left (nhdsWithin_le_nhds (s := Iio (r₀ / E)))
      rw [h0] at h
      exact h
    · filter_upwards [hev] with s hs
      exact radius_pos_of_mem hE hs.2
  have hpow : Tendsto (fun s : ℝ => 48 * M ^ 2 * ((r₀ + -E * s)⁻¹) ^ 6) (𝓝[<] (r₀ / E)) atTop :=
    ((tendsto_pow_atTop (by norm_num : (6 : ℕ) ≠ 0)).comp
      (tendsto_inv_nhdsGT_zero.comp hrad)).const_mul_atTop (by positivity)
  refine hpow.congr' ?_
  filter_upwards [hev] with s hs
  rw [kerrEquatorialPN_kretschmann hE hΔ hs, inv_pow, div_eq_mul_inv]

/-- The `K² + P²` form (the invariant of `KerrInvariants`) along the same curve. -/
theorem kerrEquatorialPN_KP_tendsto_atTop (hM : M ≠ 0) (hE : 0 < E) (hr₀ : 0 < r₀)
    (hΔ : ∀ r, 0 < r → r ≤ r₀ → 0 < kerrDelta M a r) :
    Tendsto (fun s => (kerrMetric M a).kretschmann (kerrEquatorialPN M a E r₀ s) ^ 2 +
      kerrPontryagin M a (kerrEquatorialPN M a E r₀ s) ^ 2) (𝓝[<] (r₀ / E)) atTop :=
  kerr_curvature_tendsto_atTop hM a _
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT (div_pos hr₀ hE)) fun _ hs =>
      kerrEquatorialPN_mem hE hΔ hs)
    (kerrEquatorialPN_sigma_tendsto_zero hE)

/-- **D-03.** No `C²` endpoint extension of the Kerr metric exists along the equatorial principal
null geodesic as it reaches the ring at the finite affine parameter `r₀/E`. Obtained from
`K² + P² → ∞` via `kerr_no_C2_extension_of_sigma_tendsto_zero` (`P = 0` on the equator); the
direct Kretschmann route is `kerr_equatorial_principal_null_no_C2_extension_of_K`. -/
theorem kerr_equatorial_principal_null_no_C2_extension (hM : M ≠ 0) (hE : 0 < E) (hr₀ : 0 < r₀)
    (hΔ : ∀ r, 0 < r → r ≤ r₀ → 0 < kerrDelta M a r) :
    IsEmpty (C2EndpointExtension (kerrMetric M a) (kerrEquatorialPN M a E r₀) (𝓝[<] (r₀ / E))) := by
  have hev : ∀ᶠ s in 𝓝[<] (r₀ / E), s ∈ Ioo 0 (r₀ / E) := Ioo_mem_nhdsLT (div_pos hr₀ hE)
  refine kerr_no_C2_extension_of_sigma_tendsto_zero hM _
    (hev.mono fun _ hs => kerrEquatorialPN_mem hE hΔ hs) (kerrEquatorialPN_sigma_tendsto_zero hE)
    (C := 0) (hev.mono fun _ hs => ?_)
  rw [kerrEquatorialPN_pontryagin hE hΔ hs, abs_zero]

/-- The same obstruction obtained directly from the Kretschmann blow-up `K = 48M²/r⁶ → ∞`. -/
theorem kerr_equatorial_principal_null_no_C2_extension_of_K (hM : M ≠ 0) (hE : 0 < E)
    (hr₀ : 0 < r₀) (hΔ : ∀ r, 0 < r → r ≤ r₀ → 0 < kerrDelta M a r) :
    IsEmpty (C2EndpointExtension (kerrMetric M a) (kerrEquatorialPN M a E r₀) (𝓝[<] (r₀ / E))) :=
  isEmpty_C2EndpointExtension_of_kretschmann_tendsto_atTop
    (kerrEquatorialPN_kretschmann_tendsto_atTop hM hE hr₀ hΔ)

/-- **Packaged non-vacuous instance.** For every Kerr metric with `M > 0`, `a ≠ 0` and every
`E > 0`, starting at `r₀ = a²/(4M)` (inside the region `Δ > 0` around the ring), the explicit
ingoing equatorial principal null geodesic is an affinely parametrised null geodesic on
`(0, r₀/E)`, its Kretschmann scalar diverges as `λ → r₀/E`, and it admits no `C²` endpoint
extension there. -/
theorem kerr_ring_reached_at_finite_affine_parameter (hM : 0 < M) (ha : a ≠ 0) (hE : 0 < E) :
    let r₀ := a ^ 2 / (4 * M)
    (∀ s ∈ Ioo 0 (r₀ / E), kerrEquatorialPN M a E r₀ s ∈ kerrDomain M a ∧
      (kerrMetric M a).IsGeodesicAt (kerrEquatorialPN M a E r₀) s ∧
      (kerrMetric M a).curveNormSq (kerrEquatorialPN M a E r₀) s = 0) ∧
    Tendsto (fun s => (kerrMetric M a).kretschmann (kerrEquatorialPN M a E r₀ s))
      (𝓝[<] (r₀ / E)) atTop ∧
    IsEmpty (C2EndpointExtension (kerrMetric M a) (kerrEquatorialPN M a E r₀) (𝓝[<] (r₀ / E))) := by
  intro r₀
  have hr₀ : 0 < r₀ := by positivity
  have hΔ : ∀ r, 0 < r → r ≤ r₀ → 0 < kerrDelta M a r := fun r hr hle =>
    kerrDelta_pos_of_lt hM hr.le (lt_of_le_of_lt hle (by
      show a ^ 2 / (4 * M) < a ^ 2 / (2 * M)
      have ha2 : 0 < a ^ 2 := by positivity
      exact div_lt_div_of_pos_left ha2 (by positivity) (by linarith)))
  exact ⟨fun s hs => kerr_equatorial_principal_null_geodesic hE hΔ hs,
    kerrEquatorialPN_kretschmann_tendsto_atTop hM.ne' hE hr₀ hΔ,
    kerr_equatorial_principal_null_no_C2_extension hM.ne' hE hr₀ hΔ⟩

end Equatorial

/-! ### Tidal tensor along the principal null directions (frame algebra, D-05) -/

/-- Along a principal null direction `l = e₀ + ε e₁` of the Carter frame (`ε² = 1`), the tidal
tensor `R_{p b q d} l^b l^d` of the verified Kerr curvature equals `-2 I l♭_p l♭_q`, where
`l♭ = (-1, ε, 0, 0)`. In particular all screen components (`p, q ∈ {2, 3}`) and all mixed
screen components vanish: the optical tidal matrix along principal null geodesics is zero. -/
theorem kerrFrameR_principal_tidal (M a ε : ℝ) (hε : ε ^ 2 = 1) (x : Fin 4 → ℝ) (p q : Fin 4) :
    ∑ b : Fin 4, ∑ d : Fin 4,
        kerrFrameR M a x p b q d * (![1, ε, 0, 0] : Fin 4 → ℝ) b * (![1, ε, 0, 0] : Fin 4 → ℝ) d =
      -2 * kerrCurvI M a (x 1) (x 2) * (![-1, ε, 0, 0] : Fin 4 → ℝ) p *
        (![-1, ε, 0, 0] : Fin 4 → ℝ) q := by
  fin_cases p <;> fin_cases q <;>
    simp [Fin.sum_univ_four, kerrFrameR, kerrFrameRUpper] <;>
    first
    | ring1
    | linear_combination (-2 * kerrCurvI M a (x 1) (x 2)) * hε
    | linear_combination (2 * kerrCurvI M a (x 1) (x 2)) * hε
    | linear_combination (-kerrCurvI M a (x 1) (x 2)) * hε
    | linear_combination (kerrCurvI M a (x 1) (x 2)) * hε

/-- The boost-invariant component `R(l, n, l, n)` for the principal null pair
`l = e₀ + ε e₁`, `n = (e₀ - ε e₁)/2` (`g(l, n) = -1`) equals `-2 I`. Here `l` is the Carter-frame
null vector, not the affinely parametrised tangent `k = E √(Σ/Δ) l` of the geodesics above. For
any `n'` with `g(k, n') = -1`, the tidal identity `kerrFrameR_principal_tidal` gives
`R(n', k, n', k) = -2 I (k·n')² = -2 I` (prose consequence; see `research/programmes/D`). -/
theorem kerrFrameR_principal_lnln (M a ε : ℝ) (hε : ε ^ 2 = 1) (x : Fin 4 → ℝ) :
    ∑ p : Fin 4, ∑ q : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        kerrFrameR M a x p q c d * (![1, ε, 0, 0] : Fin 4 → ℝ) p *
          (![1 / 2, -ε / 2, 0, 0] : Fin 4 → ℝ) q * (![1, ε, 0, 0] : Fin 4 → ℝ) c *
          (![1 / 2, -ε / 2, 0, 0] : Fin 4 → ℝ) d =
      -2 * kerrCurvI M a (x 1) (x 2) := by
  simp [Fin.sum_univ_four, kerrFrameR, kerrFrameRUpper]
  linear_combination (-2 * kerrCurvI M a (x 1) (x 2)) * hε

/-- The tidal identity of `kerrFrameR_principal_tidal` stated for the frame components of the
**actual Riemann tensor of `kerrMetric`** (via `kerr_frameRiemannLower_eq`), at every point of the
chart. -/
theorem kerr_frameRiemannLower_principal_tidal (M a ε : ℝ) (hε : ε ^ 2 = 1) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) (p q : Fin 4) :
    ∑ b : Fin 4, ∑ d : Fin 4,
        (kerrCoframe M a).frameRiemannLower x p b q d * (![1, ε, 0, 0] : Fin 4 → ℝ) b *
          (![1, ε, 0, 0] : Fin 4 → ℝ) d =
      -2 * kerrCurvI M a (x 1) (x 2) * (![-1, ε, 0, 0] : Fin 4 → ℝ) p *
        (![-1, ε, 0, 0] : Fin 4 → ℝ) q := by
  rw [kerr_frameRiemannLower_eq M a hx]
  exact kerrFrameR_principal_tidal M a ε hε x p q

end PseudoRiemannian
