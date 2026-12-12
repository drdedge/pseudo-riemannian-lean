import PseudoRiemannian.Thermo.KerrHorizon
import PseudoRiemannian.Solutions.Kerr

/-!
# Horizon integrals of the Kerr Weyl scalar (Programme H, item H-02 support)

Let `Z = I + i J = M / (r − i a cos θ)³` be the complex Weyl scalar of Kerr, with
`I = kerrCurvI M a r θ` and `J = kerrCurvJ M a r θ` (defined in `PseudoRiemannian.Solutions.Kerr`;
`Ψ₂ = −Z` in the Kinnersley tetrad). On the outer horizon cross-section `r = r₊`, `t = const`, the
induced area element is `(r₊² + a²) sin θ dθ dφ` (see `kerr_horizon_section_det_rPlus`).

## Main results

* `integral_kerrCurvI_sin`, `integral_kerrCurvJ_sin`: for `r ≠ 0`,
  `∫₀^π I sin θ dθ = 2 M r / (r² + a²)²` and `∫₀^π J sin θ dθ = 0`.
* `kerr_horizon_integral_curvI`: `∮_H I dA = 2π`; `kerr_horizon_integral_curvJ`: `∮_H J dA = 0`.
  So `∮_H Z dA = 2π` for **every** non-extremal or extremal Kerr black hole with `M > 0`.
* `kerr_horizon_gaussCurvature_eq`: the Gaussian curvature of the horizon cross-section, computed
  from its induced metric `Σ dθ² + ((r₊² + a²)² sin² θ / Σ) dφ²` by the standard formula
  `K = −(1/√(EG)) ∂_θ(∂_θ √G / √E)`, equals `2 I(r₊, θ)` (Smarr 1973).
* `kerr_horizon_gaussBonnet`: hence `∮_H K dA = 4π` (Gauss–Bonnet for the horizon sphere).

## Interpretation

For the action `R/16π + f(φ)(λ_G 𝒢 + λ_P P)` with `φ = φ_H` constant on the horizon, the Wald
entropy densities of the Gauss–Bonnet and Pontryagin terms on Kerr are `−16 I` and `16 J`. That
identification, from the library's Carter-frame Riemann tensor of `kerrMetric`, and the resulting
entropy `S = A/4 + 64π² λ_G f(φ_H)` with zero Pontryagin contribution, are proved in
`PseudoRiemannian.Thermo.KerrWaldEntropy` from the two integrals of this file.
-/

namespace PseudoRiemannian

open Real intervalIntegral

/-! ## The θ-integrals -/

private theorem sigma_pos_of_r_ne_zero (a : ℝ) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    0 < kerrSigma a r θ := by
  unfold kerrSigma
  have := pow_pos (abs_pos.mpr hr) 2
  rw [sq_abs] at this
  positivity

/-- Antiderivative of `I sin θ` in `θ`: `−M r cos θ / Σ²`. -/
private theorem hasDerivAt_curvI_anti (M a : ℝ) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    HasDerivAt (fun θ => -(M * r * Real.cos θ) / kerrSigma a r θ ^ 2)
      (kerrCurvI M a r θ * Real.sin θ) θ := by
  have hS := sigma_pos_of_r_ne_zero a hr θ
  have hSig : HasDerivAt (fun θ => kerrSigma a r θ)
      (-(2 * a ^ 2 * Real.cos θ * Real.sin θ)) θ := by
    unfold kerrSigma
    have h := ((Real.hasDerivAt_cos θ).pow 2).const_mul (a ^ 2)
    convert h.const_add (r ^ 2) using 1
    push_cast
    ring
  have hnum : HasDerivAt (fun θ => -(M * r * Real.cos θ)) (M * r * Real.sin θ) θ := by
    convert ((Real.hasDerivAt_cos θ).const_mul (M * r)).neg using 1
    ring
  have hS2 : HasDerivAt (fun θ => kerrSigma a r θ ^ 2)
      (2 * kerrSigma a r θ * -(2 * a ^ 2 * Real.cos θ * Real.sin θ)) θ := by
    convert hSig.pow 2 using 1
    push_cast
    ring
  have h := hnum.div hS2 (pow_ne_zero 2 hS.ne')
  convert h using 1
  unfold kerrCurvI
  field_simp
  unfold kerrSigma
  ring

/-- Antiderivative of `J sin θ` in `θ`: `−M a cos² θ (3 r² + a² cos² θ) / (2 r² Σ²)`. -/
private theorem hasDerivAt_curvJ_anti (M a : ℝ) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    HasDerivAt
      (fun θ => -(M * a * Real.cos θ ^ 2 * (3 * r ^ 2 + a ^ 2 * Real.cos θ ^ 2)) /
        (2 * r ^ 2 * kerrSigma a r θ ^ 2))
      (kerrCurvJ M a r θ * Real.sin θ) θ := by
  have hS := sigma_pos_of_r_ne_zero a hr θ
  have hc := Real.hasDerivAt_cos θ
  have hSig : HasDerivAt (fun θ => kerrSigma a r θ)
      (-(2 * a ^ 2 * Real.cos θ * Real.sin θ)) θ := by
    unfold kerrSigma
    have h := (hc.pow 2).const_mul (a ^ 2)
    convert h.const_add (r ^ 2) using 1
    push_cast
    ring
  have hnum : HasDerivAt (fun θ => -(M * a * Real.cos θ ^ 2 * (3 * r ^ 2 + a ^ 2 * Real.cos θ ^ 2)))
      (-(M * a * (2 * Real.cos θ * -Real.sin θ) * (3 * r ^ 2 + a ^ 2 * Real.cos θ ^ 2) +
        M * a * Real.cos θ ^ 2 * (a ^ 2 * (2 * Real.cos θ * -Real.sin θ)))) θ := by
    have h1 : HasDerivAt (fun θ => Real.cos θ ^ 2) (2 * Real.cos θ * -Real.sin θ) θ := by
      convert hc.pow 2 using 1
      push_cast
      ring
    have h2 := ((h1.const_mul (M * a)).mul ((h1.const_mul (a ^ 2)).const_add (3 * r ^ 2))).neg
    convert h2 using 1
  have hden : HasDerivAt (fun θ => 2 * r ^ 2 * kerrSigma a r θ ^ 2)
      (2 * r ^ 2 * (2 * kerrSigma a r θ * -(2 * a ^ 2 * Real.cos θ * Real.sin θ))) θ := by
    have := (hSig.pow 2).const_mul (2 * r ^ 2)
    convert this using 1
    push_cast
    ring
  have hr2 : (2 * r ^ 2 * kerrSigma a r θ ^ 2) ≠ 0 := by positivity
  have h := hnum.div hden hr2
  convert h using 1
  unfold kerrCurvJ
  field_simp
  unfold kerrSigma
  ring

private theorem continuous_curvI_sin (M a : ℝ) {r : ℝ} (hr : r ≠ 0) :
    Continuous fun θ => kerrCurvI M a r θ * Real.sin θ := by
  unfold kerrCurvI
  have hS : ∀ θ, kerrSigma a r θ ^ 3 ≠ 0 := fun θ =>
    pow_ne_zero 3 (sigma_pos_of_r_ne_zero a hr θ).ne'
  unfold kerrSigma at hS ⊢
  fun_prop (disch := exact hS _)

private theorem continuous_curvJ_sin (M a : ℝ) {r : ℝ} (hr : r ≠ 0) :
    Continuous fun θ => kerrCurvJ M a r θ * Real.sin θ := by
  unfold kerrCurvJ
  have hS : ∀ θ, kerrSigma a r θ ^ 3 ≠ 0 := fun θ =>
    pow_ne_zero 3 (sigma_pos_of_r_ne_zero a hr θ).ne'
  unfold kerrSigma at hS ⊢
  fun_prop (disch := exact hS _)

/-- `∫₀^π I(r, θ) sin θ dθ = 2 M r / (r² + a²)²` for `r ≠ 0`. -/
theorem integral_kerrCurvI_sin (M a : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ∫ θ in (0 : ℝ)..π, kerrCurvI M a r θ * Real.sin θ = 2 * M * r / (r ^ 2 + a ^ 2) ^ 2 := by
  rw [integral_eq_sub_of_hasDerivAt (fun θ _ => hasDerivAt_curvI_anti M a hr θ)
    ((continuous_curvI_sin M a hr).intervalIntegrable _ _)]
  simp only [Real.cos_pi, Real.cos_zero, kerrSigma]
  have h : r ^ 2 + a ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- `∫₀^π J(r, θ) sin θ dθ = 0` for `r ≠ 0`. -/
theorem integral_kerrCurvJ_sin (M a : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ∫ θ in (0 : ℝ)..π, kerrCurvJ M a r θ * Real.sin θ = 0 := by
  rw [integral_eq_sub_of_hasDerivAt (fun θ _ => hasDerivAt_curvJ_anti M a hr θ)
    ((continuous_curvJ_sin M a hr).intervalIntegrable _ _)]
  simp only [Real.cos_pi, Real.cos_zero, kerrSigma]
  ring

/-! ## Horizon integrals -/

/-- **`∮_H Re Z dA = 2π`** on the outer horizon of every Kerr black hole (`M > 0`, `a² ≤ M²`). -/
theorem kerr_horizon_integral_curvI {M a : ℝ} (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) :
    (∫ _φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π,
        kerrCurvI M a (kerrRPlus M a) θ * ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ)) =
      2 * π := by
  have hr := kerrRPlus_pos (a := a) hM
  have hW := kerr_rPlus_sq_add_sq h
  have hWpos := kerr_rPlus_sq_add_sq_pos (a := a) hM h
  have hint : ∫ θ in (0 : ℝ)..π,
      kerrCurvI M a (kerrRPlus M a) θ * ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ) =
      (kerrRPlus M a ^ 2 + a ^ 2) * (2 * M * kerrRPlus M a / (kerrRPlus M a ^ 2 + a ^ 2) ^ 2) := by
    rw [← integral_kerrCurvI_sin M a hr.ne', ← intervalIntegral.integral_const_mul]
    congr 1
    funext θ
    ring
  rw [hint, intervalIntegral.integral_const, smul_eq_mul, hW]
  field_simp
  ring

/-- **`∮_H Im Z dA = 0`** on the outer horizon of every Kerr black hole. Nothing here is
horizon-specific: `∫₀^π J(r, θ) sin θ dθ = 0` for every `r ≠ 0` by oddness in `cos θ`
(`integral_kerrCurvJ_sin`); only the `Re Z` integral uses `Δ(r₊) = 0`. Without `a² ≤ M²` the
`r₊` in the statement is the junk value `M + √0`, and the statement still holds. -/
theorem kerr_horizon_integral_curvJ {M a : ℝ} (hM : 0 < M) :
    (∫ _φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π,
        kerrCurvJ M a (kerrRPlus M a) θ * ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ)) = 0 := by
  have hr := kerrRPlus_pos (a := a) hM
  have hint : ∫ θ in (0 : ℝ)..π,
      kerrCurvJ M a (kerrRPlus M a) θ * ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ) = 0 := by
    have := integral_kerrCurvJ_sin M a hr.ne'
    rw [show (fun θ => kerrCurvJ M a (kerrRPlus M a) θ * ((kerrRPlus M a ^ 2 + a ^ 2) *
        Real.sin θ)) = fun θ => (kerrRPlus M a ^ 2 + a ^ 2) *
          (kerrCurvJ M a (kerrRPlus M a) θ * Real.sin θ) by funext θ; ring,
      intervalIntegral.integral_const_mul, this, mul_zero]
  rw [hint, intervalIntegral.integral_const, smul_eq_mul, mul_zero]

/-! ## Gaussian curvature of the horizon cross-section -/

/-- `∂_θ √G / √E` for the horizon 2-metric `E dθ² + G dφ²`, `E = Σ`, `G = W² sin²θ / Σ`,
`W = r₊² + a²`, in closed form: `W² cos θ / Σ²` (no square roots survive). -/
noncomputable def kerrHorizonProfile (M a θ : ℝ) : ℝ :=
  (kerrRPlus M a ^ 2 + a ^ 2) ^ 2 * Real.cos θ / kerrSigma a (kerrRPlus M a) θ ^ 2

/-- Justification of `kerrHorizonProfile`: with `G = W² sin² θ / Σ` and `√(EG) = W sin θ`
(`0 < θ < π`), `∂_θ √G / √E = G_θ / (2 √(EG))`, and `G_θ = 2 W sin θ · kerrHorizonProfile`. -/
theorem hasDerivAt_kerrHorizon_G {M a : ℝ} (hM : 0 < M) (θ : ℝ) :
    HasDerivAt
      (fun θ => (kerrRPlus M a ^ 2 + a ^ 2) ^ 2 * Real.sin θ ^ 2 / kerrSigma a (kerrRPlus M a) θ)
      (2 * ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ) * kerrHorizonProfile M a θ) θ := by
  set r := kerrRPlus M a
  have hr : r ≠ 0 := (kerrRPlus_pos hM).ne'
  have hS := sigma_pos_of_r_ne_zero a hr θ
  have hSig : HasDerivAt (fun θ => kerrSigma a r θ)
      (-(2 * a ^ 2 * Real.cos θ * Real.sin θ)) θ := by
    unfold kerrSigma
    have h := ((Real.hasDerivAt_cos θ).pow 2).const_mul (a ^ 2)
    convert h.const_add (r ^ 2) using 1
    push_cast
    ring
  have hs2 : HasDerivAt (fun θ => Real.sin θ ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    convert (Real.hasDerivAt_sin θ).pow 2 using 1
    push_cast
    ring
  have h := (hs2.const_mul ((r ^ 2 + a ^ 2) ^ 2)).div hSig hS.ne'
  -- `Σ + a² sin² θ = r² + a²`
  have key : kerrSigma a r θ + a ^ 2 * Real.sin θ ^ 2 = r ^ 2 + a ^ 2 := by
    unfold kerrSigma
    linear_combination a ^ 2 * Real.sin_sq_add_cos_sq θ
  refine h.congr_deriv ?_
  unfold kerrHorizonProfile
  rw [show kerrRPlus M a = r from rfl, ← key]
  field_simp
  ring

/-- Derivative of the profile: `∂_θ (W² cos θ / Σ²) = −W² sin θ (r₊² − 3a² cos² θ) / Σ³`. -/
theorem hasDerivAt_kerrHorizonProfile {M a : ℝ} (hM : 0 < M) (θ : ℝ) :
    HasDerivAt (kerrHorizonProfile M a)
      (-(kerrRPlus M a ^ 2 + a ^ 2) ^ 2 * Real.sin θ *
        (kerrRPlus M a ^ 2 - 3 * a ^ 2 * Real.cos θ ^ 2) / kerrSigma a (kerrRPlus M a) θ ^ 3) θ := by
  set r := kerrRPlus M a
  have hr : r ≠ 0 := (kerrRPlus_pos hM).ne'
  have hS := sigma_pos_of_r_ne_zero a hr θ
  have hSig : HasDerivAt (fun θ => kerrSigma a r θ)
      (-(2 * a ^ 2 * Real.cos θ * Real.sin θ)) θ := by
    unfold kerrSigma
    have h := ((Real.hasDerivAt_cos θ).pow 2).const_mul (a ^ 2)
    convert h.const_add (r ^ 2) using 1
    push_cast
    ring
  have hS2 : HasDerivAt (fun θ => kerrSigma a r θ ^ 2)
      (2 * kerrSigma a r θ * -(2 * a ^ 2 * Real.cos θ * Real.sin θ)) θ := by
    convert hSig.pow 2 using 1
    push_cast
    ring
  have h := ((Real.hasDerivAt_cos θ).const_mul ((r ^ 2 + a ^ 2) ^ 2)).div hS2
    (pow_ne_zero 2 hS.ne')
  unfold kerrHorizonProfile
  convert h using 1
  field_simp
  unfold kerrSigma
  ring

/-- Gaussian curvature of the horizon cross-section, `K = −(1/√(EG)) ∂_θ(∂_θ√G/√E)` with
`√(EG) = (r₊² + a²) sin θ`. -/
noncomputable def kerrHorizonGaussCurvature (M a θ : ℝ) : ℝ :=
  -(deriv (kerrHorizonProfile M a) θ) / ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ)

/-- **Smarr's horizon curvature `K = 2 Re Z|_{r₊}`.** Away from the poles,
`K(θ) = (r₊² + a²)(r₊² − 3a² cos² θ)/Σ₊³ = 2 I(r₊, θ)`. -/
theorem kerr_horizon_gaussCurvature_eq {M a : ℝ} (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) {θ : ℝ}
    (hθ : Real.sin θ ≠ 0) :
    kerrHorizonGaussCurvature M a θ = 2 * kerrCurvI M a (kerrRPlus M a) θ := by
  have hWpos := kerr_rPlus_sq_add_sq_pos (a := a) hM h
  have hW := kerr_rPlus_sq_add_sq h
  have hr := kerrRPlus_pos (a := a) hM
  have hS := sigma_pos_of_r_ne_zero a hr.ne' θ
  unfold kerrHorizonGaussCurvature
  rw [(hasDerivAt_kerrHorizonProfile hM θ).deriv]
  unfold kerrCurvI
  field_simp
  rw [hW]
  ring

/-- The profile `∂_θ√G/√E` equals `1` at the north pole: no conical defect at `θ = 0`. -/
theorem kerrHorizonProfile_zero {M a : ℝ} (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) :
    kerrHorizonProfile M a 0 = 1 := by
  have hWpos := kerr_rPlus_sq_add_sq_pos (a := a) hM h
  unfold kerrHorizonProfile kerrSigma
  rw [Real.cos_zero]
  field_simp

/-- The profile equals `−1` at the south pole: no conical defect at `θ = π`. -/
theorem kerrHorizonProfile_pi {M a : ℝ} (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) :
    kerrHorizonProfile M a π = -1 := by
  have hWpos := kerr_rPlus_sq_add_sq_pos (a := a) hM h
  unfold kerrHorizonProfile kerrSigma
  rw [Real.cos_pi]
  field_simp

/-- `K dA / dθ dφ = K · (r₊² + a²) sin θ = −∂_θ(profile)` at **every** `θ`, poles included
(at a pole both sides vanish). -/
theorem kerrHorizonGaussCurvature_mul_area {M a : ℝ} (hM : 0 < M) (θ : ℝ) :
    kerrHorizonGaussCurvature M a θ * ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ) =
      -(-(kerrRPlus M a ^ 2 + a ^ 2) ^ 2 * Real.sin θ *
        (kerrRPlus M a ^ 2 - 3 * a ^ 2 * Real.cos θ ^ 2) / kerrSigma a (kerrRPlus M a) θ ^ 3) := by
  unfold kerrHorizonGaussCurvature
  rw [(hasDerivAt_kerrHorizonProfile hM θ).deriv]
  by_cases hs : Real.sin θ = 0
  · simp [hs]
  · have hW : kerrRPlus M a ^ 2 + a ^ 2 ≠ 0 := by
      have := kerrRPlus_pos (a := a) hM
      positivity
    field_simp

/-- **Gauss–Bonnet on the Kerr horizon:** `∮_H K dA = 4π` for the Gaussian curvature
`kerrHorizonGaussCurvature` of the cross-section metric `Σ dθ² + ((r₊²+a²)² sin²θ/Σ) dφ²`.
Proof: `K dA = −∂_θ(profile) dθ dφ`, and the profile is `±1` at the poles. (That this 2-metric is
the induced metric on `r = r₊`, `t = const` is `kerr_horizon_section_det_rPlus`; that the
Brioschi-type formula is the Gaussian curvature is classical surface theory, not formalised.) This
is consistent with Gauss–Bonnet `2πχ(S²)`; `χ` itself is not derived. -/
theorem kerr_horizon_gaussBonnet {M a : ℝ} (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) :
    (∫ _φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π,
        kerrHorizonGaussCurvature M a θ * ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ)) =
      4 * π := by
  set r := kerrRPlus M a with hrdef
  have hr : r ≠ 0 := (kerrRPlus_pos hM).ne'
  have hcont : Continuous fun θ => -(r ^ 2 + a ^ 2) ^ 2 * Real.sin θ *
      (r ^ 2 - 3 * a ^ 2 * Real.cos θ ^ 2) / kerrSigma a r θ ^ 3 := by
    have hS : ∀ θ, kerrSigma a r θ ^ 3 ≠ 0 := fun θ =>
      pow_ne_zero 3 (sigma_pos_of_r_ne_zero a hr θ).ne'
    unfold kerrSigma at hS ⊢
    fun_prop (disch := exact hS _)
  have hfun : (fun θ => kerrHorizonGaussCurvature M a θ * ((r ^ 2 + a ^ 2) * Real.sin θ)) =
      fun θ => -(-(r ^ 2 + a ^ 2) ^ 2 * Real.sin θ *
        (r ^ 2 - 3 * a ^ 2 * Real.cos θ ^ 2) / kerrSigma a r θ ^ 3) :=
    funext fun θ => kerrHorizonGaussCurvature_mul_area hM θ
  have hint : ∫ θ in (0 : ℝ)..π, kerrHorizonGaussCurvature M a θ * ((r ^ 2 + a ^ 2) * Real.sin θ) =
      2 := by
    rw [hfun, intervalIntegral.integral_neg,
      integral_eq_sub_of_hasDerivAt (fun θ _ => hasDerivAt_kerrHorizonProfile hM θ)
        (hcont.intervalIntegrable _ _),
      kerrHorizonProfile_zero hM h, kerrHorizonProfile_pi hM h]
    norm_num
  rw [hint, intervalIntegral.integral_const, smul_eq_mul]
  ring

end PseudoRiemannian
