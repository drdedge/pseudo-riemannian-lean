import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-!
# FLRW Scalar-Tensor Reduced Lagrangians and Variational Calculus

This file develops the pure variational calculus and explicit polynomial identities for the
four scalar-tensor Lagrangian terms on FLRW spacetimes with spatial curvature `k`, lapse `N(t)`,
scale factor `a(t)`, and homogeneous scalar field `φ(t)`:

1. **The 4 reduced FLRW scalar-tensor Lagrangians**:
   * `stLagrangianR` (Ricci coupling `V_G(φ) R`)
   * `stLagrangianGB` (Gauss–Bonnet coupling `V_R(φ) 𝒢`)
   * `stLagrangianG` (Einstein-tensor kinetic coupling `V_J(φ) G^{μν} ∂_μ φ ∂_ν φ`)
   * `stLagrangianP` (Double-dual kinetic coupling `V_P(φ) P^{μναβ} ∂_μ φ ∂_α φ ∇_ν ∇_β φ`)

2. **Total-derivative reduction identities**:
   * `st_R_totalDeriv_reduction`
   * `st_GB_totalDeriv_reduction`

3. **Exact lapse `N`-derivatives (`HasDerivAt` and `deriv`)** expressed in terms of
   `H = adot / (N * a)`, `ψ = φdot / N`, `Kc = k / a ^ 2`:
   * `hasDerivAt_stLagrangianR_N`, `deriv_stLagrangianR_N`
   * `hasDerivAt_stLagrangianGB_N`, `deriv_stLagrangianGB_N`
   * `hasDerivAt_stLagrangianG_N`, `deriv_stLagrangianG_N`
   * `hasDerivAt_stLagrangianP_N`, `deriv_stLagrangianP_N`

4. **Partial derivatives (`HasDerivAt`) and unit-lapse Euler–Lagrange expressions**
   (`eulerLagrange`, `stLagrangian*_dL_d*`, `stLagrangian*_EL_a`, `stLagrangian*_EL_phi`)
   expressed as explicit polynomials in `H = a'/a`, `Hdot = a''/a - (a'/a)^2`, `φ'`, `φ''`,
   `Kc = k/a^2`, and the couplings and their derivatives.
-/

namespace PseudoRiemannian

noncomputable section

/-! ## Shared 1D calculus helpers -/

section Helpers

private lemma diffAt_of_contDiff1 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (t : ℝ) :
    DifferentiableAt ℝ f t :=
  (hf.differentiable one_ne_zero).differentiableAt

private lemma diffAt_of_contDiff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    DifferentiableAt ℝ f t :=
  (hf.differentiable (by norm_num)).differentiableAt

private lemma hasDerivAt_of_contDiff1 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (t : ℝ) :
    HasDerivAt f (deriv f t) t :=
  (diffAt_of_contDiff1 hf t).hasDerivAt

private lemma hasDerivAt_of_contDiff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    HasDerivAt f (deriv f t) t :=
  (diffAt_of_contDiff2 hf t).hasDerivAt

private lemma hasDerivAt_deriv_of_contDiff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
  have h1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have h2 : HasDerivAt (deriv f) (deriv (deriv f) t) t :=
    (h1.differentiable one_ne_zero).differentiableAt.hasDerivAt
  simpa [iteratedDeriv_succ, iteratedDeriv_one] using h2

end Helpers

/-! ## 1. The 4 reduced FLRW scalar-tensor Lagrangians -/

/-- Reduced FLRW Lagrangian for the Ricci coupling `V_G(φ) R`. -/
def stLagrangianR (k VG VG' a adot _φ φdot N : ℝ) : ℝ :=
  -6 * VG * a * adot ^ 2 / N - 6 * VG' * a ^ 2 * adot * φdot / N + 6 * k * N * a * VG

/-- Reduced FLRW Lagrangian for the Gauss–Bonnet coupling `V_R(φ) 𝒢`. -/
def stLagrangianGB (k VR' _a adot _φ φdot N : ℝ) : ℝ :=
  -8 * VR' * (φdot * adot / N) * ((adot / N) ^ 2 + 3 * k)

/-- Reduced FLRW Lagrangian for the Einstein-tensor kinetic coupling
`V_J(φ) G^{μν} ∂_μ φ ∂_ν φ`. -/
def stLagrangianG (k VJ a adot _φ φdot N : ℝ) : ℝ :=
  3 * VJ * a * (adot ^ 2 + k * N ^ 2) * φdot ^ 2 / N ^ 3

/-- Reduced FLRW Lagrangian for the double-dual kinetic coupling
`V_P(φ) P^{μναβ} ∂_μ φ ∂_α φ ∇_ν ∇_β φ`. -/
def stLagrangianP (k VP _a adot _φ φdot N : ℝ) : ℝ :=
  3 * VP * (adot ^ 2 + k * N ^ 2) * adot * φdot ^ 3 / N ^ 5

/-! ## 2. Total-derivative reduction identities -/

/-- Total-derivative reduction for the Ricci coupling `N a^3 V_G(φ) R`:
isolates the boundary derivative `d/dt (6 V_G(φ) a^2 a' / N)` plus `stLagrangianR`. -/
theorem st_R_totalDeriv_reduction (k : ℝ) {a N φ VG : ℝ → ℝ} (t : ℝ)
    (ha : ContDiff ℝ 2 a) (hN : ContDiff ℝ 2 N) (hφ : ContDiff ℝ 1 φ)
    (hVG : ContDiff ℝ 1 VG) (_hat : a t ≠ 0) (hNt : N t ≠ 0) :
    N t * a t ^ 3 * VG (φ t) *
        (6 * (iteratedDeriv 2 a t / (N t ^ 2 * a t) -
          deriv a t * deriv N t / (N t ^ 3 * a t) +
          deriv a t ^ 2 / (N t ^ 2 * a t ^ 2) + k / a t ^ 2)) =
      deriv (fun s => 6 * VG (φ s) * a s ^ 2 * deriv a s / N s) t +
        stLagrangianR k (VG (φ t)) (deriv VG (φ t)) (a t) (deriv a t) (φ t) (deriv φ t) (N t) := by
  have ha' : HasDerivAt a (deriv a t) t := hasDerivAt_of_contDiff2 ha t
  have ha'' : HasDerivAt (deriv a) (iteratedDeriv 2 a t) t := hasDerivAt_deriv_of_contDiff2 ha t
  have hN' : HasDerivAt N (deriv N t) t := hasDerivAt_of_contDiff2 hN t
  have hφ' : HasDerivAt φ (deriv φ t) t := hasDerivAt_of_contDiff1 hφ t
  have hVGφ : HasDerivAt (fun s => VG (φ s)) (deriv VG (φ t) * deriv φ t) t :=
    (hasDerivAt_of_contDiff1 hVG (φ t)).comp t hφ'
  have hnum := (((hVGφ.const_mul 6).fun_mul (ha'.fun_pow 2)).fun_mul ha'')
  have hquot := hnum.fun_div hN' hNt
  rw [hquot.deriv]
  unfold stLagrangianR
  field_simp [hNt]
  ring

/-- Total-derivative reduction for the Gauss–Bonnet coupling `V_R(φ) d/dt [8 (a'/N)((a'/N)^2 + 3k)]`:
isolates the boundary derivative `d/dt (8 V_R(φ) (a'/N)((a'/N)^2 + 3k))` plus `stLagrangianGB`. -/
theorem st_GB_totalDeriv_reduction (k : ℝ) {a N φ VR : ℝ → ℝ} (t : ℝ)
    (ha : ContDiff ℝ 2 a) (hN : ContDiff ℝ 2 N) (hφ : ContDiff ℝ 1 φ)
    (hVR : ContDiff ℝ 1 VR) (hNt : N t ≠ 0) :
    VR (φ t) * deriv (fun s => 8 * (deriv a s / N s) * ((deriv a s / N s) ^ 2 + 3 * k)) t =
      deriv (fun s => 8 * VR (φ s) * (deriv a s / N s) * ((deriv a s / N s) ^ 2 + 3 * k)) t +
        stLagrangianGB k (deriv VR (φ t)) (a t) (deriv a t) (φ t) (deriv φ t) (N t) := by
  have ha'' : HasDerivAt (deriv a) (iteratedDeriv 2 a t) t := hasDerivAt_deriv_of_contDiff2 ha t
  have hN' : HasDerivAt N (deriv N t) t := hasDerivAt_of_contDiff2 hN t
  have hφ' : HasDerivAt φ (deriv φ t) t := hasDerivAt_of_contDiff1 hφ t
  have hVRφ : HasDerivAt (fun s => VR (φ s)) (deriv VR (φ t) * deriv φ t) t :=
    (hasDerivAt_of_contDiff1 hVR (φ t)).comp t hφ'
  have hq : DifferentiableAt ℝ (fun s => deriv a s / N s) t :=
    (ha''.div hN' hNt).differentiableAt
  have hg : DifferentiableAt ℝ (fun s => 8 * (deriv a s / N s) * ((deriv a s / N s) ^ 2 + 3 * k)) t :=
    (hq.const_mul 8).mul ((hq.pow 2).add (differentiableAt_const (3 * k)))
  have hprod :
      (fun s => 8 * VR (φ s) * (deriv a s / N s) * ((deriv a s / N s) ^ 2 + 3 * k)) =
      (fun s => VR (φ s) * (8 * (deriv a s / N s) * ((deriv a s / N s) ^ 2 + 3 * k))) := by
    ext s; ring
  rw [hprod]
  have hmul : HasDerivAt
      (fun s => VR (φ s) * (8 * (deriv a s / N s) * ((deriv a s / N s) ^ 2 + 3 * k)))
      (deriv VR (φ t) * deriv φ t * (8 * (deriv a t / N t) * ((deriv a t / N t) ^ 2 + 3 * k)) +
        VR (φ t) * deriv (fun s => 8 * (deriv a s / N s) * ((deriv a s / N s) ^ 2 + 3 * k)) t) t :=
    hVRφ.mul hg.hasDerivAt
  rw [hmul.deriv]
  unfold stLagrangianGB
  ring

/-! ## 3. Exact `N`-derivatives (`HasDerivAt` and `deriv`) -/

/-- Exact `HasDerivAt` of `stLagrangianR` with respect to the lapse `N`. -/
theorem hasDerivAt_stLagrangianR_N (k VG VG' a adot φ φdot N : ℝ)
    (_ha : a ≠ 0) (hN : N ≠ 0) :
    let H := adot / (N * a)
    let ψ := φdot / N
    let Kc := k / a ^ 2
    HasDerivAt (fun n => stLagrangianR k VG VG' a adot φ φdot n)
      (a ^ 3 * (6 * VG * (H ^ 2 + Kc) + 6 * VG' * H * ψ)) N := by
  dsimp only
  unfold stLagrangianR
  have h1 := (hasDerivAt_const N (-6 * VG * a * adot ^ 2)).div (hasDerivAt_id' N) hN
  have h2 := (hasDerivAt_const N (6 * VG' * a ^ 2 * adot * φdot)).div (hasDerivAt_id' N) hN
  have h3 := (((hasDerivAt_id' N).const_mul (6 * k)).mul_const a).mul_const VG
  convert (h1.sub h2).add h3 using 1
  field_simp [hN]
  ring

/-- Exact `deriv` of `stLagrangianR` with respect to the lapse `N`. -/
theorem deriv_stLagrangianR_N (k VG VG' a adot φ φdot N : ℝ)
    (ha : a ≠ 0) (hN : N ≠ 0) :
    let H := adot / (N * a)
    let ψ := φdot / N
    let Kc := k / a ^ 2
    deriv (fun n => stLagrangianR k VG VG' a adot φ φdot n) N =
      a ^ 3 * (6 * VG * (H ^ 2 + Kc) + 6 * VG' * H * ψ) :=
  (hasDerivAt_stLagrangianR_N k VG VG' a adot φ φdot N ha hN).deriv

/-- Exact `HasDerivAt` of `stLagrangianGB` with respect to the lapse `N`. -/
theorem hasDerivAt_stLagrangianGB_N (k VR' a adot φ φdot N : ℝ)
    (ha : a ≠ 0) (hN : N ≠ 0) :
    let H := adot / (N * a)
    let ψ := φdot / N
    let Kc := k / a ^ 2
    HasDerivAt (fun n => stLagrangianGB k VR' a adot φ φdot n)
      (a ^ 3 * (24 * VR' * H * ψ * (H ^ 2 + Kc))) N := by
  dsimp only
  unfold stLagrangianGB
  have h1 := (hasDerivAt_const N (φdot * adot)).fun_div (hasDerivAt_id' N) hN
  have h2 := (hasDerivAt_const N adot).fun_div (hasDerivAt_id' N) hN
  have h3 := (h2.fun_pow 2).add_const (3 * k)
  convert ((h1.const_mul (-8 * VR')).fun_mul h3) using 1
  simp only [Nat.reduceSub, pow_one]
  field_simp [ha, hN]
  ring

/-- Exact `deriv` of `stLagrangianGB` with respect to the lapse `N`. -/
theorem deriv_stLagrangianGB_N (k VR' a adot φ φdot N : ℝ)
    (ha : a ≠ 0) (hN : N ≠ 0) :
    let H := adot / (N * a)
    let ψ := φdot / N
    let Kc := k / a ^ 2
    deriv (fun n => stLagrangianGB k VR' a adot φ φdot n) N =
      a ^ 3 * (24 * VR' * H * ψ * (H ^ 2 + Kc)) :=
  (hasDerivAt_stLagrangianGB_N k VR' a adot φ φdot N ha hN).deriv

/-- Exact `HasDerivAt` of `stLagrangianG` with respect to the lapse `N`. -/
theorem hasDerivAt_stLagrangianG_N (k VJ a adot φ φdot N : ℝ)
    (ha : a ≠ 0) (hN : N ≠ 0) :
    let H := adot / (N * a)
    let ψ := φdot / N
    let Kc := k / a ^ 2
    HasDerivAt (fun n => stLagrangianG k VJ a adot φ φdot n)
      (a ^ 3 * (-3 * VJ * ψ ^ 2 * (3 * H ^ 2 + Kc))) N := by
  dsimp only
  unfold stLagrangianG
  have hnum := (((((hasDerivAt_id' N).fun_pow 2).const_mul k).const_add (adot ^ 2)).const_mul
    (3 * VJ * a)).mul_const (φdot ^ 2)
  have hden := (hasDerivAt_id' N).fun_pow 3
  have hden_ne : N ^ 3 ≠ 0 := pow_ne_zero 3 hN
  convert hnum.fun_div hden hden_ne using 1
  field_simp [ha, hN]
  ring

/-- Exact `deriv` of `stLagrangianG` with respect to the lapse `N`. -/
theorem deriv_stLagrangianG_N (k VJ a adot φ φdot N : ℝ)
    (ha : a ≠ 0) (hN : N ≠ 0) :
    let H := adot / (N * a)
    let ψ := φdot / N
    let Kc := k / a ^ 2
    deriv (fun n => stLagrangianG k VJ a adot φ φdot n) N =
      a ^ 3 * (-3 * VJ * ψ ^ 2 * (3 * H ^ 2 + Kc)) :=
  (hasDerivAt_stLagrangianG_N k VJ a adot φ φdot N ha hN).deriv

/-- Exact `HasDerivAt` of `stLagrangianP` with respect to the lapse `N`. -/
theorem hasDerivAt_stLagrangianP_N (k VP a adot φ φdot N : ℝ)
    (ha : a ≠ 0) (hN : N ≠ 0) :
    let H := adot / (N * a)
    let ψ := φdot / N
    let Kc := k / a ^ 2
    HasDerivAt (fun n => stLagrangianP k VP a adot φ φdot n)
      (a ^ 3 * (-3 * VP * H * ψ ^ 3 * (5 * H ^ 2 + 3 * Kc))) N := by
  dsimp only
  unfold stLagrangianP
  have hnum := ((((((hasDerivAt_id' N).fun_pow 2).const_mul k).const_add (adot ^ 2)).const_mul
    (3 * VP)).mul_const adot).mul_const (φdot ^ 3)
  have hden := (hasDerivAt_id' N).fun_pow 5
  have hden_ne : N ^ 5 ≠ 0 := pow_ne_zero 5 hN
  convert hnum.fun_div hden hden_ne using 1
  field_simp [ha, hN]
  ring

/-- Exact `deriv` of `stLagrangianP` with respect to the lapse `N`. -/
theorem deriv_stLagrangianP_N (k VP a adot φ φdot N : ℝ)
    (ha : a ≠ 0) (hN : N ≠ 0) :
    let H := adot / (N * a)
    let ψ := φdot / N
    let Kc := k / a ^ 2
    deriv (fun n => stLagrangianP k VP a adot φ φdot n) N =
      a ^ 3 * (-3 * VP * H * ψ ^ 3 * (5 * H ^ 2 + 3 * Kc)) :=
  (hasDerivAt_stLagrangianP_N k VP a adot φ φdot N ha hN).deriv

/-! ## 4. Partial derivatives (`HasDerivAt`) and Euler–Lagrange expressions -/

/-- Standard 1D Euler–Lagrange operator `∂L/∂q - d/dt(∂L/∂q̇)` evaluated at `t`. -/
def eulerLagrange (dL_dq dL_dqdot : ℝ → ℝ) (t : ℝ) : ℝ :=
  dL_dq t - deriv dL_dqdot t

/-! ### 4.1 Partial derivatives for `stLagrangianR` -/

theorem stLagrangianR_dL_da (k VG VG' a adot φ φdot N : ℝ) :
    HasDerivAt (fun x => stLagrangianR k VG VG' x adot φ φdot N)
      (-6 * VG * adot ^ 2 / N - 12 * VG' * a * adot * φdot / N + 6 * k * N * VG) a := by
  unfold stLagrangianR
  have h1 := ((((hasDerivAt_id' a).const_mul (-6 * VG)).mul_const (adot ^ 2)).div_const N)
  have h2 := ((((((hasDerivAt_id' a).pow 2).const_mul (6 * VG')).mul_const adot).mul_const φdot).div_const N)
  have h3 := (((hasDerivAt_id' a).const_mul (6 * k * N)).mul_const VG)
  convert (h1.sub h2).add h3 using 1
  ring

theorem stLagrangianR_dL_dadot (k VG VG' a adot φ φdot N : ℝ) :
    HasDerivAt (fun x => stLagrangianR k VG VG' a x φ φdot N)
      (-12 * VG * a * adot / N - 6 * VG' * a ^ 2 * φdot / N) adot := by
  unfold stLagrangianR
  have h1 := ((((hasDerivAt_id' adot).pow 2).const_mul (-6 * VG * a)).div_const N)
  have h2 := ((((hasDerivAt_id' adot).const_mul (6 * VG' * a ^ 2)).mul_const φdot).div_const N)
  convert (h1.sub h2).add_const (6 * k * N * a * VG) using 1
  ring

theorem stLagrangianR_dL_dphi (k : ℝ) {VG : ℝ → ℝ} (hVG : ContDiff ℝ 2 VG)
    (a adot φ φdot N : ℝ) :
    HasDerivAt (fun x => stLagrangianR k (VG x) (deriv VG x) a adot x φdot N)
      (-6 * deriv VG φ * a * adot ^ 2 / N -
        6 * iteratedDeriv 2 VG φ * a ^ 2 * adot * φdot / N +
        6 * k * N * a * deriv VG φ) φ := by
  unfold stLagrangianR
  have hV1 : HasDerivAt VG (deriv VG φ) φ := hasDerivAt_of_contDiff2 hVG φ
  have hV2 : HasDerivAt (deriv VG) (iteratedDeriv 2 VG φ) φ := hasDerivAt_deriv_of_contDiff2 hVG φ
  have h1 := ((((hV1.const_mul (-6)).mul_const a).mul_const (adot ^ 2)).div_const N)
  have h2 := (((((hV2.const_mul 6).mul_const (a ^ 2)).mul_const adot).mul_const φdot).div_const N)
  have h3 := hV1.const_mul (6 * k * N * a)
  convert (h1.sub h2).add h3 using 1

theorem stLagrangianR_dL_dphidot (k VG VG' a adot φ φdot N : ℝ) :
    HasDerivAt (fun x => stLagrangianR k VG VG' a adot φ x N)
      (-6 * VG' * a ^ 2 * adot / N) φdot := by
  unfold stLagrangianR
  have h2 := (((hasDerivAt_id' φdot).const_mul (6 * VG' * a ^ 2 * adot)).div_const N)
  convert ((hasDerivAt_const φdot (-6 * VG * a * adot ^ 2 / N)).sub h2).add_const
    (6 * k * N * a * VG) using 1
  ring

/-! ### 4.2 Partial derivatives for `stLagrangianGB` -/

theorem stLagrangianGB_dL_da (k VR' a adot φ φdot N : ℝ) :
    HasDerivAt (fun x => stLagrangianGB k VR' x adot φ φdot N) 0 a := by
  unfold stLagrangianGB
  exact hasDerivAt_const a _

theorem stLagrangianGB_dL_dadot (k VR' a adot φ φdot N : ℝ) :
    HasDerivAt (fun x => stLagrangianGB k VR' a x φ φdot N)
      (-24 * VR' * (φdot / N) * ((adot / N) ^ 2 + k)) adot := by
  unfold stLagrangianGB
  have h1 := (((hasDerivAt_id' adot).const_mul φdot).div_const N)
  have h2 := (((hasDerivAt_id' adot).div_const N).fun_pow 2).add_const (3 * k)
  convert ((h1.const_mul (-8 * VR')).fun_mul h2) using 1
  ring

theorem stLagrangianGB_dL_dphi (k : ℝ) {VR : ℝ → ℝ} (hVR : ContDiff ℝ 2 VR)
    (a adot φ φdot N : ℝ) :
    HasDerivAt (fun x => stLagrangianGB k (deriv VR x) a adot x φdot N)
      (-8 * iteratedDeriv 2 VR φ * (φdot * adot / N) * ((adot / N) ^ 2 + 3 * k)) φ := by
  unfold stLagrangianGB
  have hV2 : HasDerivAt (deriv VR) (iteratedDeriv 2 VR φ) φ := hasDerivAt_deriv_of_contDiff2 hVR φ
  convert (((hV2.const_mul (-8)).mul_const (φdot * adot / N)).mul_const ((adot / N) ^ 2 + 3 * k)) using 1

theorem stLagrangianGB_dL_dphidot (k VR' a adot φ φdot N : ℝ) :
    HasDerivAt (fun x => stLagrangianGB k VR' a adot φ x N)
      (-8 * VR' * (adot / N) * ((adot / N) ^ 2 + 3 * k)) φdot := by
  unfold stLagrangianGB
  have h1 := (((hasDerivAt_id' φdot).mul_const adot).div_const N)
  convert (h1.const_mul (-8 * VR')).mul_const ((adot / N) ^ 2 + 3 * k) using 1
  ring

/-! ### 4.3 Partial derivatives for `stLagrangianG` -/

theorem stLagrangianG_dL_da (k VJ a adot φ φdot N : ℝ) :
    HasDerivAt (fun x => stLagrangianG k VJ x adot φ φdot N)
      (3 * VJ * (adot ^ 2 + k * N ^ 2) * φdot ^ 2 / N ^ 3) a := by
  unfold stLagrangianG
  have h := (((((hasDerivAt_id' a).const_mul (3 * VJ)).mul_const (adot ^ 2 + k * N ^ 2)).mul_const
    (φdot ^ 2)).div_const (N ^ 3))
  convert h using 1
  ring

theorem stLagrangianG_dL_dadot (k VJ a adot φ φdot N : ℝ) :
    HasDerivAt (fun x => stLagrangianG k VJ a x φ φdot N)
      (6 * VJ * a * adot * φdot ^ 2 / N ^ 3) adot := by
  unfold stLagrangianG
  have h := (((((((hasDerivAt_id' adot).pow 2).add_const (k * N ^ 2)).const_mul
    (3 * VJ * a)).mul_const (φdot ^ 2)).div_const (N ^ 3)))
  convert h using 1
  ring

theorem stLagrangianG_dL_dphi (k : ℝ) {VJ : ℝ → ℝ} (a adot φ φdot N : ℝ)
    (hVJ : DifferentiableAt ℝ VJ φ) :
    HasDerivAt (fun x => stLagrangianG k (VJ x) a adot x φdot N)
      (3 * deriv VJ φ * a * (adot ^ 2 + k * N ^ 2) * φdot ^ 2 / N ^ 3) φ := by
  unfold stLagrangianG
  have h := (((((hVJ.hasDerivAt.const_mul 3).mul_const a).mul_const
    (adot ^ 2 + k * N ^ 2)).mul_const (φdot ^ 2)).div_const (N ^ 3))
  convert h using 1

theorem stLagrangianG_dL_dphidot (k VJ a adot φ φdot N : ℝ) :
    HasDerivAt (fun x => stLagrangianG k VJ a adot φ x N)
      (6 * VJ * a * (adot ^ 2 + k * N ^ 2) * φdot / N ^ 3) φdot := by
  unfold stLagrangianG
  have h := ((((hasDerivAt_id' φdot).pow 2).const_mul
    (3 * VJ * a * (adot ^ 2 + k * N ^ 2))).div_const (N ^ 3))
  convert h using 1
  ring

/-! ### 4.4 Partial derivatives for `stLagrangianP` -/

theorem stLagrangianP_dL_da (k VP a adot φ φdot N : ℝ) :
    HasDerivAt (fun x => stLagrangianP k VP x adot φ φdot N) 0 a := by
  unfold stLagrangianP
  exact hasDerivAt_const a _

theorem stLagrangianP_dL_dadot (k VP a adot φ φdot N : ℝ) :
    HasDerivAt (fun x => stLagrangianP k VP a x φ φdot N)
      (3 * VP * (3 * adot ^ 2 + k * N ^ 2) * φdot ^ 3 / N ^ 5) adot := by
  unfold stLagrangianP
  have h1 := (((hasDerivAt_id' adot).fun_pow 2).add_const (k * N ^ 2)).const_mul (3 * VP)
  have h := (((h1.fun_mul (hasDerivAt_id' adot)).mul_const (φdot ^ 3)).div_const (N ^ 5))
  convert h using 1
  ring

theorem stLagrangianP_dL_dphi (k : ℝ) {VP : ℝ → ℝ} (a adot φ φdot N : ℝ)
    (hVP : DifferentiableAt ℝ VP φ) :
    HasDerivAt (fun x => stLagrangianP k (VP x) a adot x φdot N)
      (3 * deriv VP φ * (adot ^ 2 + k * N ^ 2) * adot * φdot ^ 3 / N ^ 5) φ := by
  unfold stLagrangianP
  have h := (((((hVP.hasDerivAt.const_mul 3).mul_const
    (adot ^ 2 + k * N ^ 2)).mul_const adot).mul_const (φdot ^ 3)).div_const (N ^ 5))
  convert h using 1

theorem stLagrangianP_dL_dphidot (k VP a adot φ φdot N : ℝ) :
    HasDerivAt (fun x => stLagrangianP k VP a adot φ x N)
      (9 * VP * (adot ^ 2 + k * N ^ 2) * adot * φdot ^ 2 / N ^ 5) φdot := by
  unfold stLagrangianP
  have h := ((((hasDerivAt_id' φdot).pow 3).const_mul
    (3 * VP * (adot ^ 2 + k * N ^ 2) * adot)).div_const (N ^ 5))
  convert h using 1
  ring

/-! ### 4.5 Unit-lapse Euler–Lagrange equations for all 4 terms -/

/-- Scale-factor Euler–Lagrange expression for `stLagrangianR` at unit lapse `N = 1`. -/
theorem stLagrangianR_EL_a (k : ℝ) {a φ VG : ℝ → ℝ} (t : ℝ)
    (ha : ContDiff ℝ 2 a) (hφ : ContDiff ℝ 2 φ) (hVG : ContDiff ℝ 2 VG)
    (hat : a t ≠ 0) :
    let H := deriv a t / a t
    let Hdot := iteratedDeriv 2 a t / a t - (deriv a t / a t) ^ 2
    let Kc := k / a t ^ 2
    eulerLagrange
      (fun s => deriv (fun x => stLagrangianR k (VG (φ s)) (deriv VG (φ s)) x (deriv a s) (φ s) (deriv φ s) 1) (a s))
      (fun s => deriv (fun x => stLagrangianR k (VG (φ s)) (deriv VG (φ s)) (a s) x (φ s) (deriv φ s) 1) (deriv a s))
      t =
      a t ^ 2 * (6 * VG (φ t) * (2 * Hdot + 3 * H ^ 2 + Kc) +
        6 * deriv VG (φ t) * (iteratedDeriv 2 φ t + 2 * H * deriv φ t) +
        6 * iteratedDeriv 2 VG (φ t) * deriv φ t ^ 2) := by
  unfold eulerLagrange
  dsimp only
  have hda : deriv (fun x => stLagrangianR k (VG (φ t)) (deriv VG (φ t)) x (deriv a t) (φ t) (deriv φ t) 1) (a t) =
      -6 * VG (φ t) * deriv a t ^ 2 - 12 * deriv VG (φ t) * a t * deriv a t * deriv φ t + 6 * k * VG (φ t) := by
    have h := (stLagrangianR_dL_da k (VG (φ t)) (deriv VG (φ t)) (a t) (deriv a t) (φ t) (deriv φ t) 1).deriv
    rw [h]; ring
  have hdadot_fun :
      (fun s => deriv (fun x => stLagrangianR k (VG (φ s)) (deriv VG (φ s)) (a s) x (φ s) (deriv φ s) 1) (deriv a s)) =
      (fun s => -12 * VG (φ s) * a s * deriv a s - 6 * deriv VG (φ s) * a s ^ 2 * deriv φ s) := by
    ext s
    have h := (stLagrangianR_dL_dadot k (VG (φ s)) (deriv VG (φ s)) (a s) (deriv a s) (φ s) (deriv φ s) 1).deriv
    rw [h]; ring
  rw [hda, hdadot_fun]
  have ha' := hasDerivAt_of_contDiff2 ha t
  have ha'' := hasDerivAt_deriv_of_contDiff2 ha t
  have hφ' := hasDerivAt_of_contDiff2 hφ t
  have hφ'' := hasDerivAt_deriv_of_contDiff2 hφ t
  have hVGφ : HasDerivAt (fun s => VG (φ s)) (deriv VG (φ t) * deriv φ t) t :=
    (hasDerivAt_of_contDiff2 hVG (φ t)).comp t hφ'
  have hVG'φ : HasDerivAt (fun s => deriv VG (φ s)) (iteratedDeriv 2 VG (φ t) * deriv φ t) t :=
    (hasDerivAt_deriv_of_contDiff2 hVG (φ t)).comp t hφ'
  have ht1 := ((hVGφ.const_mul (-12)).fun_mul ha').fun_mul ha''
  have ht2 := ((hVG'φ.const_mul 6).fun_mul (ha'.fun_pow 2)).fun_mul hφ''
  rw [(ht1.fun_sub ht2).deriv]
  field_simp [hat]
  ring

/-- Scalar-field Euler–Lagrange expression for `stLagrangianR` at unit lapse `N = 1`. -/
theorem stLagrangianR_EL_phi (k : ℝ) {a φ VG : ℝ → ℝ} (t : ℝ)
    (ha : ContDiff ℝ 2 a) (hφ : ContDiff ℝ 1 φ) (hVG : ContDiff ℝ 2 VG)
    (_hat : a t ≠ 0) :
    let H := deriv a t / a t
    let Hdot := iteratedDeriv 2 a t / a t - (deriv a t / a t) ^ 2
    let Kc := k / a t ^ 2
    eulerLagrange
      (fun s => deriv (fun x => stLagrangianR k (VG x) (deriv VG x) (a s) (deriv a s) x (deriv φ s) 1) (φ s))
      (fun s => deriv (fun x => stLagrangianR k (VG (φ s)) (deriv VG (φ s)) (a s) (deriv a s) (φ s) x 1) (deriv φ s))
      t =
      a t ^ 3 * (6 * deriv VG (φ t) * (Hdot + 2 * H ^ 2 + Kc)) := by
  unfold eulerLagrange
  dsimp only
  have hdphi : deriv (fun x => stLagrangianR k (VG x) (deriv VG x) (a t) (deriv a t) x (deriv φ t) 1) (φ t) =
      -6 * deriv VG (φ t) * a t * deriv a t ^ 2 -
        6 * iteratedDeriv 2 VG (φ t) * a t ^ 2 * deriv a t * deriv φ t +
        6 * k * a t * deriv VG (φ t) := by
    have h := (stLagrangianR_dL_dphi k hVG (a t) (deriv a t) (φ t) (deriv φ t) 1).deriv
    rw [h]; ring
  have hdphidot_fun :
      (fun s => deriv (fun x => stLagrangianR k (VG (φ s)) (deriv VG (φ s)) (a s) (deriv a s) (φ s) x 1) (deriv φ s)) =
      (fun s => -6 * deriv VG (φ s) * a s ^ 2 * deriv a s) := by
    ext s
    have h := (stLagrangianR_dL_dphidot k (VG (φ s)) (deriv VG (φ s)) (a s) (deriv a s) (φ s) (deriv φ s) 1).deriv
    rw [h]; ring
  rw [hdphi, hdphidot_fun]
  have ha' := hasDerivAt_of_contDiff2 ha t
  have ha'' := hasDerivAt_deriv_of_contDiff2 ha t
  have hφ' := hasDerivAt_of_contDiff1 hφ t
  have hVG'φ : HasDerivAt (fun s => deriv VG (φ s)) (iteratedDeriv 2 VG (φ t) * deriv φ t) t :=
    (hasDerivAt_deriv_of_contDiff2 hVG (φ t)).comp t hφ'
  have ht := ((hVG'φ.const_mul (-6)).fun_mul (ha'.fun_pow 2)).fun_mul ha''
  rw [ht.deriv]
  field_simp
  ring

/-- Scale-factor Euler–Lagrange expression for `stLagrangianGB` at unit lapse `N = 1`. -/
theorem stLagrangianGB_EL_a (k : ℝ) {a φ VR : ℝ → ℝ} (t : ℝ)
    (ha : ContDiff ℝ 2 a) (hφ : ContDiff ℝ 2 φ) (hVR : ContDiff ℝ 2 VR)
    (hat : a t ≠ 0) :
    let H := deriv a t / a t
    let Hdot := iteratedDeriv 2 a t / a t - (deriv a t / a t) ^ 2
    let Kc := k / a t ^ 2
    eulerLagrange
      (fun s => deriv (fun x => stLagrangianGB k (deriv VR (φ s)) x (deriv a s) (φ s) (deriv φ s) 1) (a s))
      (fun s => deriv (fun x => stLagrangianGB k (deriv VR (φ s)) (a s) x (φ s) (deriv φ s) 1) (deriv a s))
      t =
      a t ^ 2 * (24 * deriv VR (φ t) * (2 * H * (Hdot + H ^ 2) * deriv φ t + (H ^ 2 + Kc) * iteratedDeriv 2 φ t) +
        24 * iteratedDeriv 2 VR (φ t) * (H ^ 2 + Kc) * deriv φ t ^ 2) := by
  unfold eulerLagrange
  dsimp only
  have hda : deriv (fun x => stLagrangianGB k (deriv VR (φ t)) x (deriv a t) (φ t) (deriv φ t) 1) (a t) = 0 :=
    (stLagrangianGB_dL_da k (deriv VR (φ t)) (a t) (deriv a t) (φ t) (deriv φ t) 1).deriv
  have hdadot_fun :
      (fun s => deriv (fun x => stLagrangianGB k (deriv VR (φ s)) (a s) x (φ s) (deriv φ s) 1) (deriv a s)) =
      (fun s => -24 * deriv VR (φ s) * deriv φ s * (deriv a s ^ 2 + k)) := by
    ext s
    have h := (stLagrangianGB_dL_dadot k (deriv VR (φ s)) (a s) (deriv a s) (φ s) (deriv φ s) 1).deriv
    rw [h]; ring
  rw [hda, hdadot_fun]
  have ha'' := hasDerivAt_deriv_of_contDiff2 ha t
  have hφ' := hasDerivAt_of_contDiff2 hφ t
  have hφ'' := hasDerivAt_deriv_of_contDiff2 hφ t
  have hVR'φ : HasDerivAt (fun s => deriv VR (φ s)) (iteratedDeriv 2 VR (φ t) * deriv φ t) t :=
    (hasDerivAt_deriv_of_contDiff2 hVR (φ t)).comp t hφ'
  have ht := ((hVR'φ.const_mul (-24)).fun_mul hφ'').fun_mul ((ha''.fun_pow 2).add_const k)
  rw [ht.deriv]
  field_simp [hat]
  ring

/-- Scalar-field Euler–Lagrange expression for `stLagrangianGB` at unit lapse `N = 1`. -/
theorem stLagrangianGB_EL_phi (k : ℝ) {a φ VR : ℝ → ℝ} (t : ℝ)
    (ha : ContDiff ℝ 2 a) (hφ : ContDiff ℝ 1 φ) (hVR : ContDiff ℝ 2 VR)
    (hat : a t ≠ 0) :
    let H := deriv a t / a t
    let Hdot := iteratedDeriv 2 a t / a t - (deriv a t / a t) ^ 2
    let Kc := k / a t ^ 2
    eulerLagrange
      (fun s => deriv (fun x => stLagrangianGB k (deriv VR x) (a s) (deriv a s) x (deriv φ s) 1) (φ s))
      (fun s => deriv (fun x => stLagrangianGB k (deriv VR (φ s)) (a s) (deriv a s) (φ s) x 1) (deriv φ s))
      t =
      a t ^ 3 * (24 * deriv VR (φ t) * (Hdot + H ^ 2) * (H ^ 2 + Kc)) := by
  unfold eulerLagrange
  dsimp only
  have hdphi : deriv (fun x => stLagrangianGB k (deriv VR x) (a t) (deriv a t) x (deriv φ t) 1) (φ t) =
      -8 * iteratedDeriv 2 VR (φ t) * deriv φ t * deriv a t * (deriv a t ^ 2 + 3 * k) := by
    have h := (stLagrangianGB_dL_dphi k hVR (a t) (deriv a t) (φ t) (deriv φ t) 1).deriv
    rw [h]; ring
  have hdphidot_fun :
      (fun s => deriv (fun x => stLagrangianGB k (deriv VR (φ s)) (a s) (deriv a s) (φ s) x 1) (deriv φ s)) =
      (fun s => -8 * deriv VR (φ s) * deriv a s * (deriv a s ^ 2 + 3 * k)) := by
    ext s
    have h := (stLagrangianGB_dL_dphidot k (deriv VR (φ s)) (a s) (deriv a s) (φ s) (deriv φ s) 1).deriv
    rw [h]; ring
  rw [hdphi, hdphidot_fun]
  have ha'' := hasDerivAt_deriv_of_contDiff2 ha t
  have hφ' := hasDerivAt_of_contDiff1 hφ t
  have hVR'φ : HasDerivAt (fun s => deriv VR (φ s)) (iteratedDeriv 2 VR (φ t) * deriv φ t) t :=
    (hasDerivAt_deriv_of_contDiff2 hVR (φ t)).comp t hφ'
  have ht := ((hVR'φ.const_mul (-8)).fun_mul ha'').fun_mul ((ha''.fun_pow 2).add_const (3 * k))
  rw [ht.deriv]
  field_simp [hat]
  ring

/-- Scale-factor Euler–Lagrange expression for `stLagrangianG` at unit lapse `N = 1`. -/
theorem stLagrangianG_EL_a (k : ℝ) {a φ VJ : ℝ → ℝ} (t : ℝ)
    (ha : ContDiff ℝ 2 a) (hφ : ContDiff ℝ 2 φ) (hVJ : ContDiff ℝ 1 VJ)
    (hat : a t ≠ 0) :
    let H := deriv a t / a t
    let Hdot := iteratedDeriv 2 a t / a t - (deriv a t / a t) ^ 2
    let Kc := k / a t ^ 2
    eulerLagrange
      (fun s => deriv (fun x => stLagrangianG k (VJ (φ s)) x (deriv a s) (φ s) (deriv φ s) 1) (a s))
      (fun s => deriv (fun x => stLagrangianG k (VJ (φ s)) (a s) x (φ s) (deriv φ s) 1) (deriv a s))
      t =
      a t ^ 2 * (-3 * VJ (φ t) * deriv φ t ^ 2 * (2 * Hdot + 3 * H ^ 2 - Kc) -
        12 * VJ (φ t) * H * deriv φ t * iteratedDeriv 2 φ t -
        6 * deriv VJ (φ t) * H * deriv φ t ^ 3) := by
  unfold eulerLagrange
  dsimp only
  have hda : deriv (fun x => stLagrangianG k (VJ (φ t)) x (deriv a t) (φ t) (deriv φ t) 1) (a t) =
      3 * VJ (φ t) * (deriv a t ^ 2 + k) * deriv φ t ^ 2 := by
    have h := (stLagrangianG_dL_da k (VJ (φ t)) (a t) (deriv a t) (φ t) (deriv φ t) 1).deriv
    rw [h]; ring
  have hdadot_fun :
      (fun s => deriv (fun x => stLagrangianG k (VJ (φ s)) (a s) x (φ s) (deriv φ s) 1) (deriv a s)) =
      (fun s => 6 * VJ (φ s) * a s * deriv a s * deriv φ s ^ 2) := by
    ext s
    have h := (stLagrangianG_dL_dadot k (VJ (φ s)) (a s) (deriv a s) (φ s) (deriv φ s) 1).deriv
    rw [h]; ring
  rw [hda, hdadot_fun]
  have ha' := hasDerivAt_of_contDiff2 ha t
  have ha'' := hasDerivAt_deriv_of_contDiff2 ha t
  have hφ' := hasDerivAt_of_contDiff2 hφ t
  have hφ'' := hasDerivAt_deriv_of_contDiff2 hφ t
  have hVJφ : HasDerivAt (fun s => VJ (φ s)) (deriv VJ (φ t) * deriv φ t) t :=
    (hasDerivAt_of_contDiff1 hVJ (φ t)).comp t hφ'
  have ht := (((hVJφ.const_mul 6).fun_mul ha').fun_mul ha'').fun_mul (hφ''.fun_pow 2)
  rw [ht.deriv]
  field_simp [hat]
  ring

/-- Scalar-field Euler–Lagrange expression for `stLagrangianG` at unit lapse `N = 1`. -/
theorem stLagrangianG_EL_phi (k : ℝ) {a φ VJ : ℝ → ℝ} (t : ℝ)
    (ha : ContDiff ℝ 2 a) (hφ : ContDiff ℝ 2 φ) (hVJ : ContDiff ℝ 1 VJ)
    (hat : a t ≠ 0) :
    let H := deriv a t / a t
    let Hdot := iteratedDeriv 2 a t / a t - (deriv a t / a t) ^ 2
    let Kc := k / a t ^ 2
    eulerLagrange
      (fun s => deriv (fun x => stLagrangianG k (VJ x) (a s) (deriv a s) x (deriv φ s) 1) (φ s))
      (fun s => deriv (fun x => stLagrangianG k (VJ (φ s)) (a s) (deriv a s) (φ s) x 1) (deriv φ s))
      t =
      a t ^ 3 * (-6 * VJ (φ t) * ((H ^ 2 + Kc) * iteratedDeriv 2 φ t +
          H * (2 * Hdot + 3 * H ^ 2 + Kc) * deriv φ t) -
        3 * deriv VJ (φ t) * (H ^ 2 + Kc) * deriv φ t ^ 2) := by
  unfold eulerLagrange
  dsimp only
  have hdphi : deriv (fun x => stLagrangianG k (VJ x) (a t) (deriv a t) x (deriv φ t) 1) (φ t) =
      3 * deriv VJ (φ t) * a t * (deriv a t ^ 2 + k) * deriv φ t ^ 2 := by
    have h := (stLagrangianG_dL_dphi k (a t) (deriv a t) (φ t) (deriv φ t) 1 (diffAt_of_contDiff1 hVJ (φ t))).deriv
    rw [h]; ring
  have hdphidot_fun :
      (fun s => deriv (fun x => stLagrangianG k (VJ (φ s)) (a s) (deriv a s) (φ s) x 1) (deriv φ s)) =
      (fun s => 6 * VJ (φ s) * a s * (deriv a s ^ 2 + k) * deriv φ s) := by
    ext s
    have h := (stLagrangianG_dL_dphidot k (VJ (φ s)) (a s) (deriv a s) (φ s) (deriv φ s) 1).deriv
    rw [h]; ring
  rw [hdphi, hdphidot_fun]
  have ha' := hasDerivAt_of_contDiff2 ha t
  have ha'' := hasDerivAt_deriv_of_contDiff2 ha t
  have hφ' := hasDerivAt_of_contDiff2 hφ t
  have hφ'' := hasDerivAt_deriv_of_contDiff2 hφ t
  have hVJφ : HasDerivAt (fun s => VJ (φ s)) (deriv VJ (φ t) * deriv φ t) t :=
    (hasDerivAt_of_contDiff1 hVJ (φ t)).comp t hφ'
  have ht := (((hVJφ.const_mul 6).fun_mul ha').fun_mul ((ha''.fun_pow 2).add_const k)).fun_mul hφ''
  rw [ht.deriv]
  field_simp [hat]
  ring

/-- Scale-factor Euler–Lagrange expression for `stLagrangianP` at unit lapse `N = 1`. -/
theorem stLagrangianP_EL_a (k : ℝ) {a φ VP : ℝ → ℝ} (t : ℝ)
    (ha : ContDiff ℝ 2 a) (hφ : ContDiff ℝ 2 φ) (hVP : ContDiff ℝ 1 VP)
    (hat : a t ≠ 0) :
    let H := deriv a t / a t
    let Hdot := iteratedDeriv 2 a t / a t - (deriv a t / a t) ^ 2
    let Kc := k / a t ^ 2
    eulerLagrange
      (fun s => deriv (fun x => stLagrangianP k (VP (φ s)) x (deriv a s) (φ s) (deriv φ s) 1) (a s))
      (fun s => deriv (fun x => stLagrangianP k (VP (φ s)) (a s) x (φ s) (deriv φ s) 1) (deriv a s))
      t =
      a t ^ 2 * (-9 * VP (φ t) * deriv φ t ^ 2 *
          (2 * H * (Hdot + H ^ 2) * deriv φ t + (3 * H ^ 2 + Kc) * iteratedDeriv 2 φ t) -
        3 * deriv VP (φ t) * (3 * H ^ 2 + Kc) * deriv φ t ^ 4) := by
  unfold eulerLagrange
  dsimp only
  have hda : deriv (fun x => stLagrangianP k (VP (φ t)) x (deriv a t) (φ t) (deriv φ t) 1) (a t) = 0 :=
    (stLagrangianP_dL_da k (VP (φ t)) (a t) (deriv a t) (φ t) (deriv φ t) 1).deriv
  have hdadot_fun :
      (fun s => deriv (fun x => stLagrangianP k (VP (φ s)) (a s) x (φ s) (deriv φ s) 1) (deriv a s)) =
      (fun s => 3 * VP (φ s) * (3 * deriv a s ^ 2 + k) * deriv φ s ^ 3) := by
    ext s
    have h := (stLagrangianP_dL_dadot k (VP (φ s)) (a s) (deriv a s) (φ s) (deriv φ s) 1).deriv
    rw [h]; ring
  rw [hda, hdadot_fun]
  have ha'' := hasDerivAt_deriv_of_contDiff2 ha t
  have hφ' := hasDerivAt_of_contDiff2 hφ t
  have hφ'' := hasDerivAt_deriv_of_contDiff2 hφ t
  have hVPφ : HasDerivAt (fun s => VP (φ s)) (deriv VP (φ t) * deriv φ t) t :=
    (hasDerivAt_of_contDiff1 hVP (φ t)).comp t hφ'
  have ht := ((hVPφ.const_mul 3).fun_mul (((ha''.fun_pow 2).const_mul 3).add_const k)).fun_mul (hφ''.fun_pow 3)
  rw [ht.deriv]
  field_simp [hat]
  ring

/-- Scalar-field Euler–Lagrange expression for `stLagrangianP` at unit lapse `N = 1`. -/
theorem stLagrangianP_EL_phi (k : ℝ) {a φ VP : ℝ → ℝ} (t : ℝ)
    (ha : ContDiff ℝ 2 a) (hφ : ContDiff ℝ 2 φ) (hVP : ContDiff ℝ 1 VP)
    (hat : a t ≠ 0) :
    let H := deriv a t / a t
    let Hdot := iteratedDeriv 2 a t / a t - (deriv a t / a t) ^ 2
    let Kc := k / a t ^ 2
    eulerLagrange
      (fun s => deriv (fun x => stLagrangianP k (VP x) (a s) (deriv a s) x (deriv φ s) 1) (φ s))
      (fun s => deriv (fun x => stLagrangianP k (VP (φ s)) (a s) (deriv a s) (φ s) x 1) (deriv φ s))
      t =
      a t ^ 3 * (-9 * VP (φ t) * deriv φ t *
          (2 * H * (H ^ 2 + Kc) * iteratedDeriv 2 φ t + (Hdot + H ^ 2) * (3 * H ^ 2 + Kc) * deriv φ t) -
        6 * deriv VP (φ t) * H * (H ^ 2 + Kc) * deriv φ t ^ 3) := by
  unfold eulerLagrange
  dsimp only
  have hdphi : deriv (fun x => stLagrangianP k (VP x) (a t) (deriv a t) x (deriv φ t) 1) (φ t) =
      3 * deriv VP (φ t) * (deriv a t ^ 2 + k) * deriv a t * deriv φ t ^ 3 := by
    have h := (stLagrangianP_dL_dphi k (a t) (deriv a t) (φ t) (deriv φ t) 1 (diffAt_of_contDiff1 hVP (φ t))).deriv
    rw [h]; ring
  have hdphidot_fun :
      (fun s => deriv (fun x => stLagrangianP k (VP (φ s)) (a s) (deriv a s) (φ s) x 1) (deriv φ s)) =
      (fun s => 9 * VP (φ s) * (deriv a s ^ 2 + k) * deriv a s * deriv φ s ^ 2) := by
    ext s
    have h := (stLagrangianP_dL_dphidot k (VP (φ s)) (a s) (deriv a s) (φ s) (deriv φ s) 1).deriv
    rw [h]; ring
  rw [hdphi, hdphidot_fun]
  have ha'' := hasDerivAt_deriv_of_contDiff2 ha t
  have hφ' := hasDerivAt_of_contDiff2 hφ t
  have hφ'' := hasDerivAt_deriv_of_contDiff2 hφ t
  have hVPφ : HasDerivAt (fun s => VP (φ s)) (deriv VP (φ t) * deriv φ t) t :=
    (hasDerivAt_of_contDiff1 hVP (φ t)).comp t hφ'
  have ht := (((hVPφ.const_mul 9).fun_mul ((ha''.fun_pow 2).add_const k)).fun_mul ha'').fun_mul (hφ''.fun_pow 2)
  rw [ht.deriv]
  field_simp [hat]
  ring

end

end PseudoRiemannian
