import PseudoRiemannian.Solutions.KerrTetrad
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Kerr horizon mechanics within the Kerr family (Programme H, item H-01)

For the Kerr family with mass `M` and spin parameter `a` (Boyer–Lindquist conventions of
`PseudoRiemannian.Solutions.KerrTetrad`, `Δ(r) = r² − 2Mr + a²`), define the outer horizon radius
`r₊ = M + √(M² − a²)` and the standard horizon quantities

* area `A = 4π (r₊² + a²)`, entropy `S = A / 4`,
* surface gravity `κ = (r₊ − M) / (r₊² + a²) = Δ'(r₊) / (2 (r₊² + a²))`, temperature `T = κ / 2π`,
* horizon angular velocity `Ω_H = a / (r₊² + a²)`, angular momentum `J = M a`.

## Scope (read before citing)

Everything here is **differentiation and algebra within the explicit Kerr solution family**:
the horizon quantities are given by their standard closed forms as functions of `(M, a)`, and the
first law is the statement that these closed forms satisfy `dM = T dS + Ω_H dJ` along every `C¹`
path in the strictly sub-extremal parameter region. This is *not* a derivation of the first law
from the Einstein equations or from Killing-horizon geometry (Bardeen–Carter–Hawking 1973), and
`κ`, `A`, `Ω_H` are not derived here from a Killing horizon structure: they are tied to the Lean
Kerr metric only through `kerrDelta_rPlus` (the horizon root), `kerr_horizonAngularVelocity_eq_metric`
(`−g_tφ / g_φφ = Ω_H` evaluated on `r = r₊`; also `kerr_frameDragging_ratio_tendsto` as a limit),
`kerr_horizon_section_det_rPlus` (the induced `(θ, φ)` metric on `r = r₊` has determinant
`(r₊² + a²)² sin² θ`) and the area integral `kerr_horizonArea_integral`. Further stipulations, not
derived: `J = M a` (the Komar angular momentum is not computed), `M` as the energy, and the split of
`κ dA / 8π` into `T = κ/2π` and `S = A/4`. The surface gravity is the closed form `Δ'(r₊)/(2(r₊²+a²))`
(the SymPy check `research/verification/HIJ_H_kerr_thermo.py` confirms `κ² = −½ (∇χ)²` on the
horizon for `χ = ∂_t + Ω_H ∂_φ`).

## Main results

* `kerrDelta_rPlus`: `Δ(r₊) = 0`; `kerrDelta_pos_of_rPlus_lt`: `Δ > 0` for `r > r₊`.
* `kerr_rPlus_sq_add_sq`: `r₊² + a² = 2 M r₊`.
* `kerr_smarr`: Smarr's formula `M = 2 T S + 2 Ω_H J` (all `M > 0`, `a² ≤ M²`, extremal included).
* `kerr_first_law`: `M' = T S' + Ω_H J'` along any differentiable path with `a² < M²`.
* `kerrHawkingTemperature_eq_zero_iff`: `T = 0 ↔ a² = M²` (extremality).
* `kerr_horizonArea_integral`: `∫₀^{2π} ∫₀^π (r₊² + a²) sin θ dθ dφ = A`.
* `kerr_frameDragging_ratio_tendsto`: `−g_tφ / g_φφ → Ω_H` as `r → r₊`.
-/

namespace PseudoRiemannian

open Real

/-! ## Definitions -/

/-- Outer horizon radius `r₊ = M + √(M² − a²)` of the Kerr family. -/
noncomputable def kerrRPlus (M a : ℝ) : ℝ := M + Real.sqrt (M ^ 2 - a ^ 2)

/-- Horizon area `A = 4π (r₊² + a²)`. -/
noncomputable def kerrHorizonArea (M a : ℝ) : ℝ := 4 * π * (kerrRPlus M a ^ 2 + a ^ 2)

/-- Bekenstein–Hawking entropy `S = A / 4` (units `G = ħ = c = k_B = 1`). -/
noncomputable def kerrEntropy (M a : ℝ) : ℝ := kerrHorizonArea M a / 4

/-- Surface gravity `κ = (r₊ − M) / (r₊² + a²)`, i.e. `Δ'(r₊) / (2 (r₊² + a²))`. -/
noncomputable def kerrSurfaceGravity (M a : ℝ) : ℝ :=
  (kerrRPlus M a - M) / (kerrRPlus M a ^ 2 + a ^ 2)

/-- Hawking temperature `T = κ / 2π`. -/
noncomputable def kerrHawkingTemperature (M a : ℝ) : ℝ := kerrSurfaceGravity M a / (2 * π)

/-- Horizon angular velocity `Ω_H = a / (r₊² + a²)`. -/
noncomputable def kerrHorizonAngularVelocity (M a : ℝ) : ℝ := a / (kerrRPlus M a ^ 2 + a ^ 2)

/-- Komar angular momentum of Kerr, `J = M a`. -/
def kerrAngularMomentum (M a : ℝ) : ℝ := M * a

/-! ## The horizon root -/

theorem kerr_sqrt_sq {M a : ℝ} (h : a ^ 2 ≤ M ^ 2) :
    Real.sqrt (M ^ 2 - a ^ 2) ^ 2 = M ^ 2 - a ^ 2 :=
  Real.sq_sqrt (by linarith)

/-- `r₊` is a root of `Δ`. -/
theorem kerrDelta_rPlus {M a : ℝ} (h : a ^ 2 ≤ M ^ 2) : kerrDelta M a (kerrRPlus M a) = 0 := by
  unfold kerrDelta kerrRPlus
  linear_combination kerr_sqrt_sq h

/-- `r₊² + a² = 2 M r₊`. -/
theorem kerr_rPlus_sq_add_sq {M a : ℝ} (h : a ^ 2 ≤ M ^ 2) :
    kerrRPlus M a ^ 2 + a ^ 2 = 2 * M * kerrRPlus M a := by
  have := kerrDelta_rPlus h
  unfold kerrDelta at this
  linarith

/-- For `M > 0`, the outer horizon radius is positive. -/
theorem kerrRPlus_pos {M a : ℝ} (hM : 0 < M) : 0 < kerrRPlus M a := by
  unfold kerrRPlus
  have := Real.sqrt_nonneg (M ^ 2 - a ^ 2)
  linarith

theorem kerr_rPlus_sq_add_sq_pos {M a : ℝ} (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) :
    0 < kerrRPlus M a ^ 2 + a ^ 2 := by
  rw [kerr_rPlus_sq_add_sq h]
  have := kerrRPlus_pos (a := a) hM
  positivity

/-- `r₊` is the largest root of `Δ`: `Δ(r) > 0` for every `r > r₊`. -/
theorem kerrDelta_pos_of_rPlus_lt {M a r : ℝ} (h : a ^ 2 ≤ M ^ 2) (hr : kerrRPlus M a < r) :
    0 < kerrDelta M a r := by
  -- `Δ(r) = (r − r₊)(r − r₋)` with `r₋ = M − √(M² − a²) ≤ r₊`.
  have hs := kerr_sqrt_sq h
  have hfac : kerrDelta M a r =
      (r - kerrRPlus M a) * (r - (M - Real.sqrt (M ^ 2 - a ^ 2))) := by
    unfold kerrDelta kerrRPlus
    linear_combination hs
  rw [hfac]
  have h1 : 0 < r - kerrRPlus M a := by linarith
  have h2 : 0 < r - (M - Real.sqrt (M ^ 2 - a ^ 2)) := by
    have := Real.sqrt_nonneg (M ^ 2 - a ^ 2)
    unfold kerrRPlus at hr
    linarith
  positivity

/-! ## Closed forms of the horizon quantities -/

/-- `κ = √(M² − a²) / (2 M r₊)`. -/
theorem kerrSurfaceGravity_eq {M a : ℝ} (h : a ^ 2 ≤ M ^ 2) :
    kerrSurfaceGravity M a = Real.sqrt (M ^ 2 - a ^ 2) / (2 * M * kerrRPlus M a) := by
  unfold kerrSurfaceGravity
  rw [kerr_rPlus_sq_add_sq h]
  congr 1
  unfold kerrRPlus
  ring

/-- `κ = Δ'(r₊) / (2 (r₊² + a²))` with `Δ'(r) = 2r − 2M`. -/
theorem kerrSurfaceGravity_eq_deriv (M a : ℝ) :
    kerrSurfaceGravity M a = (2 * kerrRPlus M a - 2 * M) / (2 * (kerrRPlus M a ^ 2 + a ^ 2)) := by
  unfold kerrSurfaceGravity
  rw [show 2 * kerrRPlus M a - 2 * M = 2 * (kerrRPlus M a - M) by ring, mul_div_mul_left _ _
    (two_ne_zero)]

/-- `κ = Δ'(r₊) / (2 (r₊² + a²))` with `Δ'` the actual derivative `deriv (kerrDelta M a)`. -/
theorem kerrSurfaceGravity_eq_deriv_delta (M a : ℝ) :
    kerrSurfaceGravity M a =
      deriv (kerrDelta M a) (kerrRPlus M a) / (2 * (kerrRPlus M a ^ 2 + a ^ 2)) := by
  have h : HasDerivAt (kerrDelta M a) (2 * kerrRPlus M a - 2 * M) (kerrRPlus M a) := by
    have h1 := ((hasDerivAt_pow 2 (kerrRPlus M a)).sub
      ((hasDerivAt_id (kerrRPlus M a)).const_mul (2 * M))).add_const (a ^ 2)
    convert h1 using 1
    · funext r
      simp [kerrDelta]
    · push_cast
      ring
  rw [h.deriv, kerrSurfaceGravity_eq_deriv]

/-- `Ω_H = a / (2 M r₊)`. -/
theorem kerrHorizonAngularVelocity_eq {M a : ℝ} (h : a ^ 2 ≤ M ^ 2) :
    kerrHorizonAngularVelocity M a = a / (2 * M * kerrRPlus M a) := by
  unfold kerrHorizonAngularVelocity
  rw [kerr_rPlus_sq_add_sq h]

/-- `S = π (r₊² + a²) = 2π M r₊`. -/
theorem kerrEntropy_eq {M a : ℝ} (h : a ^ 2 ≤ M ^ 2) :
    kerrEntropy M a = 2 * π * M * kerrRPlus M a := by
  unfold kerrEntropy kerrHorizonArea
  rw [kerr_rPlus_sq_add_sq h]
  ring

/-- The temperature is non-negative on the Kerr family (`M > 0`, `a² ≤ M²`). -/
theorem kerrHawkingTemperature_nonneg {M a : ℝ} (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) :
    0 ≤ kerrHawkingTemperature M a := by
  unfold kerrHawkingTemperature
  rw [kerrSurfaceGravity_eq h]
  have := kerrRPlus_pos (a := a) hM
  have := Real.sqrt_nonneg (M ^ 2 - a ^ 2)
  positivity

/-- Extremality criterion within the family: `T = 0` exactly at `a² = M²`. -/
theorem kerrHawkingTemperature_eq_zero_iff {M a : ℝ} (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) :
    kerrHawkingTemperature M a = 0 ↔ a ^ 2 = M ^ 2 := by
  unfold kerrHawkingTemperature
  rw [kerrSurfaceGravity_eq h]
  have hr := kerrRPlus_pos (a := a) hM
  have hden : 2 * M * kerrRPlus M a ≠ 0 := by positivity
  rw [div_eq_zero_iff, div_eq_zero_iff, Real.sqrt_eq_zero (by linarith)]
  constructor
  · rintro ((h1 | h1) | h1)
    · linarith
    · exact absurd h1 hden
    · exact absurd h1 (by positivity)
  · intro h1
    left; left; linarith

/-! ## Smarr formula -/

/-- **Smarr formula** for the Kerr family: `M = 2 T S + 2 Ω_H J`, for every `M > 0` and
`a² ≤ M²` (the extremal case included, where `T = 0` and `M = 2 Ω_H J`). -/
theorem kerr_smarr {M a : ℝ} (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) :
    M = 2 * kerrHawkingTemperature M a * kerrEntropy M a +
      2 * kerrHorizonAngularVelocity M a * kerrAngularMomentum M a := by
  have hr := kerrRPlus_pos (a := a) hM
  have hW := kerr_rPlus_sq_add_sq h
  have hWpos := kerr_rPlus_sq_add_sq_pos (a := a) hM h
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hTS : kerrHawkingTemperature M a * kerrEntropy M a = (kerrRPlus M a - M) / 2 := by
    unfold kerrHawkingTemperature kerrSurfaceGravity kerrEntropy kerrHorizonArea
    field_simp
  have hOJ : kerrHorizonAngularVelocity M a * kerrAngularMomentum M a =
      a ^ 2 / (2 * kerrRPlus M a) := by
    unfold kerrHorizonAngularVelocity kerrAngularMomentum
    rw [hW]
    field_simp
  have hΔ := kerrDelta_rPlus h
  unfold kerrDelta at hΔ
  rw [mul_assoc 2 (kerrHawkingTemperature M a), hTS, mul_assoc 2 (kerrHorizonAngularVelocity M a),
    hOJ]
  field_simp
  linear_combination -hΔ

/-! ## First law along paths in the sub-extremal family -/

/-- **First law within the Kerr family.** Let `s ↦ (m s, α s)` be a path of Kerr parameters,
differentiable at `t`, with `m t > 0` and `α t² < m t²` (strictly sub-extremal). If `S'` and `J'`
are the derivatives at `t` of the entropy and angular momentum along the path, then
`m'(t) = T S' + Ω_H J'`. This is an identity between the closed-form horizon quantities of the
family (see the module docstring), not a derivation from the field equations. -/
theorem kerr_first_law {m α : ℝ → ℝ} {t m' α' S' J' : ℝ}
    (hm : HasDerivAt m m' t) (hα : HasDerivAt α α' t)
    (hM : 0 < m t) (hsub : α t ^ 2 < m t ^ 2)
    (hS : HasDerivAt (fun s => kerrEntropy (m s) (α s)) S' t)
    (hJ : HasDerivAt (fun s => kerrAngularMomentum (m s) (α s)) J' t) :
    m' = kerrHawkingTemperature (m t) (α t) * S' +
      kerrHorizonAngularVelocity (m t) (α t) * J' := by
  set D := Real.sqrt (m t ^ 2 - α t ^ 2) with hDdef
  have hupos : 0 < m t ^ 2 - α t ^ 2 := by linarith
  have hDpos : 0 < D := Real.sqrt_pos.mpr hupos
  have hD2 : D ^ 2 = m t ^ 2 - α t ^ 2 := Real.sq_sqrt hupos.le
  -- derivative of `√(m² − α²)` along the path
  have hu : HasDerivAt (fun s => m s ^ 2 - α s ^ 2) (2 * m t * m' - 2 * α t * α') t := by
    have h1 := hm.pow 2
    have h2 := hα.pow 2
    convert h1.sub h2 using 1
    push_cast
    ring
  have hsq : HasDerivAt (fun s => Real.sqrt (m s ^ 2 - α s ^ 2))
      ((2 * m t * m' - 2 * α t * α') / (2 * D)) t :=
    hu.sqrt hupos.ne'
  have hr : HasDerivAt (fun s => kerrRPlus (m s) (α s))
      (m' + (2 * m t * m' - 2 * α t * α') / (2 * D)) t := by
    unfold kerrRPlus
    exact hm.add hsq
  -- the entropy along the path is `π (r₊² + α²)`
  have hS2 : HasDerivAt (fun s => kerrEntropy (m s) (α s))
      (π * (2 * kerrRPlus (m t) (α t) * (m' + (2 * m t * m' - 2 * α t * α') / (2 * D)) +
        2 * α t * α')) t := by
    have h1 := (hr.pow 2).add (hα.pow 2)
    have h2 := h1.const_mul π
    have hfun : (fun s => kerrEntropy (m s) (α s)) =
        fun s => π * (kerrRPlus (m s) (α s) ^ 2 + α s ^ 2) := by
      funext s
      unfold kerrEntropy kerrHorizonArea
      ring
    rw [hfun]
    convert h2 using 1
    push_cast
    ring
  have hJ2 : HasDerivAt (fun s => kerrAngularMomentum (m s) (α s))
      (m' * α t + m t * α') t := by
    unfold kerrAngularMomentum
    exact hm.mul hα
  rw [hS.unique hS2, hJ.unique hJ2]
  have hle : α t ^ 2 ≤ m t ^ 2 := hsub.le
  have hW := kerr_rPlus_sq_add_sq hle
  have hWpos := kerr_rPlus_sq_add_sq_pos (a := α t) hM hle
  have hrp : kerrRPlus (m t) (α t) = m t + D := rfl
  unfold kerrHawkingTemperature kerrSurfaceGravity kerrHorizonAngularVelocity
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hrp] at hW hWpos ⊢
  field_simp
  ring

/-- **First law without derivative hypotheses.** Along any path differentiable at a strictly
sub-extremal point, the entropy and angular momentum are differentiable and their derivatives
satisfy `m' = T S' + Ω_H J'`: the 1-form identity `dM = T dS + Ω_H dJ` on the open sub-extremal
region. (Reading it as `T = ∂M/∂S|_J` additionally needs `(M, a) ↦ (S, J)` to be a local
diffeomorphism; that Jacobian is not computed in Lean.) -/
theorem kerr_first_law_exists {m α : ℝ → ℝ} {t m' α' : ℝ}
    (hm : HasDerivAt m m' t) (hα : HasDerivAt α α' t)
    (hM : 0 < m t) (hsub : α t ^ 2 < m t ^ 2) :
    ∃ S' J', HasDerivAt (fun s => kerrEntropy (m s) (α s)) S' t ∧
      HasDerivAt (fun s => kerrAngularMomentum (m s) (α s)) J' t ∧
      m' = kerrHawkingTemperature (m t) (α t) * S' +
        kerrHorizonAngularVelocity (m t) (α t) * J' := by
  have hupos : 0 < m t ^ 2 - α t ^ 2 := by linarith
  have hdS : DifferentiableAt ℝ (fun s => kerrEntropy (m s) (α s)) t := by
    have hu : DifferentiableAt ℝ (fun s => m s ^ 2 - α s ^ 2) t :=
      (hm.differentiableAt.pow 2).sub (hα.differentiableAt.pow 2)
    have hr : DifferentiableAt ℝ (fun s => kerrRPlus (m s) (α s)) t := by
      unfold kerrRPlus
      exact hm.differentiableAt.add (hu.sqrt hupos.ne')
    have hfun : (fun s => kerrEntropy (m s) (α s)) =
        fun s => π * (kerrRPlus (m s) (α s) ^ 2 + α s ^ 2) := by
      funext s
      unfold kerrEntropy kerrHorizonArea
      ring
    rw [hfun]
    exact ((hr.pow 2).add (hα.differentiableAt.pow 2)).const_mul π
  have hJ : HasDerivAt (fun s => kerrAngularMomentum (m s) (α s)) (m' * α t + m t * α') t := by
    unfold kerrAngularMomentum
    exact hm.mul hα
  exact ⟨_, _, hdS.hasDerivAt, hJ, kerr_first_law hm hα hM hsub hdS.hasDerivAt hJ⟩

/-! ## Horizon area as an integral -/

/-- The horizon area is the integral of the induced area element `(r₊² + a²) sin θ` of the
`r = r₊`, `t = const` cross-section (whose `(θ, φ)` metric has determinant `(r₊² + a²)² sin² θ`,
see `kerr_horizon_section_det`). -/
theorem kerr_horizonArea_integral (M a : ℝ) :
    (∫ _φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, (kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ) =
      kerrHorizonArea M a := by
  simp only [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  unfold kerrHorizonArea
  ring

/-- Determinant of the `(θ, φ)` block of the Boyer–Lindquist metric, as a polynomial expression:
`g_θθ g_φφ − g_θφ² = ((r² + a²)² − Δ a² sin² θ) sin² θ` on `kerrDomain`. At a root of `Δ` the
right-hand side becomes `(r² + a²)² sin² θ`. -/
theorem kerr_horizon_section_det (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).val x 2 2 * (kerrMetric M a).val x 3 3 -
        (kerrMetric M a).val x 2 3 ^ 2 =
      (((x 1) ^ 2 + a ^ 2) ^ 2 - kerrDelta M a (x 1) * a ^ 2 * Real.sin (x 2) ^ 2) *
        Real.sin (x 2) ^ 2 := by
  have h23 : (kerrMetric M a).val x 2 3 = 0 := by
    simp [kerrMetric, Matrix.of_apply, Fin.sum_univ_four, kerrCoframeMatrix]
  rw [kerrMetric_val_22 M a hx, kerrMetric_val_33 M a hx, h23]
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := hx.1.ne'
  field_simp
  ring

/-! ## Metric components on and outside the horizon (`Δ ≥ 0`)

`kerrMetric M a` is defined through the Carter coframe at every point, not only on `kerrDomain`;
its `(t, φ)` and `(θ, φ)` entries involve `Δ` only through `(√Δ)²`, so their closed forms hold
whenever `Δ ≥ 0`, in particular **on the horizon** `r = r₊` (where `g_rr` is singular). -/

private theorem kerrMetric_sig :
    sigDiag 3 (-1) 0 = -1 ∧ sigDiag 3 (-1) 1 = 1 ∧ sigDiag 3 (-1) 2 = 1 ∧
      sigDiag 3 (-1) 3 = 1 := ⟨rfl, rfl, rfl, rfl⟩

theorem kerrMetric_val_22_of_sigma_pos (M a : ℝ) {x : Fin 4 → ℝ}
    (hS : 0 < kerrSigma a (x 1) (x 2)) :
    (kerrMetric M a).val x 2 2 = kerrSigma a (x 1) (x 2) := by
  obtain ⟨h0, h1, h2, h3⟩ := kerrMetric_sig
  simp only [kerrMetric, Matrix.of_apply, Fin.sum_univ_four, kerrCoframeMatrix, h0, h1, h2, h3]
  simp only [mul_zero, add_zero, zero_add, one_mul]
  exact Real.mul_self_sqrt hS.le

theorem kerrMetric_val_23 (M a : ℝ) (x : Fin 4 → ℝ) : (kerrMetric M a).val x 2 3 = 0 := by
  simp [kerrMetric, Matrix.of_apply, Fin.sum_univ_four, kerrCoframeMatrix]

theorem kerrMetric_val_33_of_nonneg (M a : ℝ) {x : Fin 4 → ℝ}
    (hS : 0 < kerrSigma a (x 1) (x 2)) (hD : 0 ≤ kerrDelta M a (x 1)) :
    (kerrMetric M a).val x 3 3 =
      (((x 1) ^ 2 + a ^ 2) ^ 2 - kerrDelta M a (x 1) * a ^ 2 * Real.sin (x 2) ^ 2) *
        Real.sin (x 2) ^ 2 / kerrSigma a (x 1) (x 2) := by
  obtain ⟨h0, h1, h2, h3⟩ := kerrMetric_sig
  simp only [kerrMetric, Matrix.of_apply, Fin.sum_univ_four, kerrCoframeMatrix, h0, h1, h2, h3]
  have hsqS : Real.sqrt (kerrSigma a (x 1) (x 2)) ^ 2 = kerrSigma a (x 1) (x 2) :=
    Real.sq_sqrt hS.le
  have hsqD : Real.sqrt (kerrDelta M a (x 1)) ^ 2 = kerrDelta M a (x 1) := Real.sq_sqrt hD
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := (Real.sqrt_pos.mpr hS).ne'
  field_simp
  rw [hsqS, hsqD]
  ring

theorem kerrMetric_val_03_of_nonneg (M a : ℝ) {x : Fin 4 → ℝ}
    (hS : 0 < kerrSigma a (x 1) (x 2)) (hD : 0 ≤ kerrDelta M a (x 1)) :
    (kerrMetric M a).val x 0 3 =
      -2 * M * a * x 1 * Real.sin (x 2) ^ 2 / kerrSigma a (x 1) (x 2) := by
  obtain ⟨h0, h1, h2, h3⟩ := kerrMetric_sig
  simp only [kerrMetric, Matrix.of_apply, Fin.sum_univ_four, kerrCoframeMatrix, h0, h1, h2, h3]
  have hsqS : Real.sqrt (kerrSigma a (x 1) (x 2)) ^ 2 = kerrSigma a (x 1) (x 2) :=
    Real.sq_sqrt hS.le
  have hsqD : Real.sqrt (kerrDelta M a (x 1)) ^ 2 = kerrDelta M a (x 1) := Real.sq_sqrt hD
  have hsS : Real.sqrt (kerrSigma a (x 1) (x 2)) ≠ 0 := (Real.sqrt_pos.mpr hS).ne'
  field_simp
  rw [hsqS, hsqD, kerrDelta]
  ring

/-- **Induced metric of the horizon cross-section from `kerrMetric`.** At any point with `r = r₊`
(and `Σ > 0`), the `(θ, φ)` block of the Boyer–Lindquist metric has `g_θθ = Σ`, `g_θφ = 0` and
determinant `(r₊² + a²)² sin² θ`, so the area element is `(r₊² + a²)|sin θ| dθ dφ`. -/
theorem kerr_horizon_section_det_rPlus {M a : ℝ} (h : a ^ 2 ≤ M ^ 2) {x : Fin 4 → ℝ}
    (hx1 : x 1 = kerrRPlus M a) (hS : 0 < kerrSigma a (x 1) (x 2)) :
    (kerrMetric M a).val x 2 2 * (kerrMetric M a).val x 3 3 -
        (kerrMetric M a).val x 2 3 ^ 2 =
      (kerrRPlus M a ^ 2 + a ^ 2) ^ 2 * Real.sin (x 2) ^ 2 := by
  have hD : kerrDelta M a (x 1) = 0 := by rw [hx1]; exact kerrDelta_rPlus h
  rw [kerrMetric_val_22_of_sigma_pos M a hS, kerrMetric_val_33_of_nonneg M a hS hD.ge,
    kerrMetric_val_23, hD, hx1]
  rw [hx1] at hS
  field_simp
  ring

/-- **`Ω_H` from the metric on the horizon.** At every point of the horizon `r = r₊` off the axis,
`−g_tφ / g_φφ = Ω_H` (rigid rotation; no limit needed since `kerrMetric` is evaluated directly at
`Δ = 0`). -/
theorem kerr_horizonAngularVelocity_eq_metric {M a : ℝ} (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2)
    {x : Fin 4 → ℝ} (hx1 : x 1 = kerrRPlus M a) (hs : Real.sin (x 2) ≠ 0) :
    -(kerrMetric M a).val x 0 3 / (kerrMetric M a).val x 3 3 = kerrHorizonAngularVelocity M a := by
  have hr := kerrRPlus_pos (a := a) hM
  have hS : 0 < kerrSigma a (x 1) (x 2) := by
    rw [hx1]; unfold kerrSigma; positivity
  have hD : kerrDelta M a (x 1) = 0 := by rw [hx1]; exact kerrDelta_rPlus h
  have hW := kerr_rPlus_sq_add_sq h
  have hWpos := kerr_rPlus_sq_add_sq_pos (a := a) hM h
  rw [kerrMetric_val_03_of_nonneg M a hS hD.ge, kerrMetric_val_33_of_nonneg M a hS hD.ge, hD, hx1]
  rw [hx1] at hS
  unfold kerrHorizonAngularVelocity
  field_simp
  linear_combination (-a * (kerrRPlus M a ^ 2 + a ^ 2)) * hW

/-! ## Horizon angular velocity as the limit of the frame-dragging ratio -/

/-- The frame-dragging angular velocity `ω = −g_tφ / g_φφ` of the Boyer–Lindquist metric on
`kerrDomain`, at points with `r > 0` and for `M ≥ 0`:
`ω = 2 M a r / ((r² + a²)² − Δ a² sin² θ)`. -/
theorem kerr_frameDragging_ratio {M : ℝ} (a : ℝ) (hM : 0 ≤ M) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) (hr : 0 < x 1) :
    -(kerrMetric M a).val x 0 3 / (kerrMetric M a).val x 3 3 =
      2 * M * a * x 1 /
        (((x 1) ^ 2 + a ^ 2) ^ 2 - kerrDelta M a (x 1) * a ^ 2 * Real.sin (x 2) ^ 2) := by
  rw [kerrMetric_val_03 M a hx, kerrMetric_val_33 M a hx]
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := hx.1.ne'
  have hs : Real.sin (x 2) ≠ 0 := hx.2.2
  -- the denominator is `Σ g_φφ / sin² θ > 0`
  -- `(r²+a²)² − Δ a² s² = Σ (r² + a²) + 2 M r a² s² > 0` for `r > 0`, `M ≥ 0`
  -- (for `r < 0` the factor can vanish: `g_φφ` changes sign in the causality-violating region)
  have hden : ((x 1) ^ 2 + a ^ 2) ^ 2 - kerrDelta M a (x 1) * a ^ 2 * Real.sin (x 2) ^ 2 ≠ 0 := by
    have hSig : 0 < kerrSigma a (x 1) (x 2) := hx.1
    have hid : ((x 1) ^ 2 + a ^ 2) ^ 2 - kerrDelta M a (x 1) * a ^ 2 * Real.sin (x 2) ^ 2 =
        kerrSigma a (x 1) (x 2) * ((x 1) ^ 2 + a ^ 2) +
          2 * M * x 1 * (a ^ 2 * Real.sin (x 2) ^ 2) := by
      unfold kerrSigma kerrDelta
      have := Real.sin_sq_add_cos_sq (x 2)
      linear_combination (-(a ^ 2) * ((x 1) ^ 2 + a ^ 2)) * this
    rw [hid]
    have h1 : 0 < kerrSigma a (x 1) (x 2) * ((x 1) ^ 2 + a ^ 2) :=
      mul_pos hSig (by positivity)
    have h2 : 0 ≤ 2 * M * x 1 * (a ^ 2 * Real.sin (x 2) ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hM) hr.le) (by positivity)
    linarith
  field_simp

/-- **`Ω_H` is the horizon limit of frame dragging.** For fixed `θ`, as `r → r₊` the
frame-dragging angular velocity `2 M a r / ((r² + a²)² − Δ a² sin² θ)` tends to
`Ω_H = a / (r₊² + a²)`, independently of `θ` (rigid rotation of the horizon). -/
theorem kerr_frameDragging_ratio_tendsto {M a : ℝ} (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) (θ : ℝ) :
    Filter.Tendsto
      (fun r => 2 * M * a * r / ((r ^ 2 + a ^ 2) ^ 2 - kerrDelta M a r * a ^ 2 * Real.sin θ ^ 2))
      (nhds (kerrRPlus M a)) (nhds (kerrHorizonAngularVelocity M a)) := by
  have hWpos := kerr_rPlus_sq_add_sq_pos (a := a) hM h
  have hden : (kerrRPlus M a ^ 2 + a ^ 2) ^ 2 -
      kerrDelta M a (kerrRPlus M a) * a ^ 2 * Real.sin θ ^ 2 ≠ 0 := by
    rw [kerrDelta_rPlus h]
    simp only [zero_mul, sub_zero]
    exact (pow_pos hWpos 2).ne'
  have hcont : ContinuousAt
      (fun r => 2 * M * a * r / ((r ^ 2 + a ^ 2) ^ 2 - kerrDelta M a r * a ^ 2 * Real.sin θ ^ 2))
      (kerrRPlus M a) := by
    unfold kerrDelta at hden ⊢
    fun_prop (disch := exact hden)
  have hval : 2 * M * a * kerrRPlus M a / ((kerrRPlus M a ^ 2 + a ^ 2) ^ 2 -
      kerrDelta M a (kerrRPlus M a) * a ^ 2 * Real.sin θ ^ 2) = kerrHorizonAngularVelocity M a := by
    rw [kerrDelta_rPlus h]
    unfold kerrHorizonAngularVelocity
    have hW := kerr_rPlus_sq_add_sq h
    field_simp
    rw [hW]
    ring
  rw [← hval]
  exact hcont.tendsto

end PseudoRiemannian
