import PseudoRiemannian.Solutions.KerrTetrad
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Kerr–Schild single copy: the Maxwell side for the Kerr family (Coulomb at `a = 0`)

This module verifies the **gauge-theory (Maxwell) side** of the classical Kerr–Schild double
copy of Monteiro–O'Connell–White (arXiv:1410.0239) for the Kerr family, in the oblate-spheroidal
Kerr–Schild chart `x = (t, r, θ, ψ) = (x 0, x 1, x 2, x 3)`.

In this chart the Kerr metric has the Kerr–Schild form `g = η + H k ⊗ k` with
* `Σ = r² + a² cos²θ` (`kerrSigma a r θ`), `s = sin²θ`, `H = 2 M r / Σ` (`ksProfile`);
* flat background `η = [[-1,0,0,0],[0,1,0,-a s],[0,0,Σ,0],[0,-a s,0,(r²+a²) s]]`
  (`ksFlatMatrix`);
* null covector `k = (1, 1, 0, -a s)` (`ksNullCovector`).

## Contents
* `ksMatrix M a x = η + H k kᵀ`, and `ksMatrix_eq_entrywise`, its entrywise form (intended to
  match the entrywise Kerr–Schild matrix of the upstream gravity-side module; not checked here,
  since that module is not imported).
* The explicit flat inverse `ksFlatInvMatrix` with `ksFlatMatrix_mul_inv`, the determinant
  `ksFlatMatrix_det : det η = -Σ² sin²θ`, and `√(-det η) = Σ |sin θ|`.
* Nullity: `ksFlatInv_mulVec_null` (`k^♯ = η⁻¹ k = (-1, 1, 0, 0)`), `ksNullCovector_flat_null`,
  `ksRaisedNull_flat_null`, and for the full Kerr–Schild metric the exact inverse
  `ksMatrix_mul_inv : (η + H k k) (η⁻¹ - H k^♯ k^♯) = 1` and `ksNullCovector_kerr_null`.
* The single-copy potential `A_μ = (Q r / Σ) k_μ` (`ksSingleCopyPotential`), equal to
  `(Q / 2M) H k_μ` for `M ≠ 0` (`ksSingleCopyPotential_eq_profile`), its field strength
  `F_{μν} = ∂_μ A_ν - ∂_ν A_μ` (`ksFieldStrength`, built from the library's `partialDeriv`), and
  the closed form `ksFieldStrength_eq` of every component on `Σ ≠ 0`.
* The densitised contravariant field strength `Σ sin θ F^{μν}` in closed form
  (`ksMaxwellDensity_eq`).
* **Main theorem** `ksSingleCopy_maxwell`: the flat-space vacuum Maxwell equations
  `∂_μ (Σ sin θ η^{μα} η^{νβ} F_{αβ}) = 0` hold for every `Q`, `a` on the domain
  `{Σ > 0, sin θ ≠ 0}`.
* `coulomb_singleCopy_maxwell` and `coulomb_fieldStrength`: the `a = 0` case
  (Schwarzschild ↔ Coulomb), with `F_{tr} = Q / r²` and all other independent components zero.
* `ksZerothCopy_wave`: the zeroth copy `φ = r / Σ` solves the flat scalar wave equation.

## Scope and conventions
* **Flatness of `η`** is proved in the companion module `DoubleCopy/KerrSchildFlat.lean`
  (`ksFlatMetric_riemann_zero`: `η` is the pull-back of Cartesian Minkowski space by the oblate
  spheroidal map, so `R^ρ_{σμν}(η) = 0` on `{Σ > 0, sin θ ≠ 0}`). This module itself states
  Maxwell for the metric `ksFlatMatrix`; together the two give flat-space Maxwell.
* Domain. Nothing is proved on the axis `sin θ = 0` (removed from the domain). This hides nothing
  physical: `A_ψ = O(sin²θ)`, so there is no Dirac string. The domain `Σ > 0` contains the disc
  `r = 0` (`cos θ ≠ 0`) and the region `r < 0`; the field is source-free there only on the
  two-sheeted analytic continuation through the disc. On single-sheeted Minkowski space the
  √Kerr field has a source on the disc. No Gauss-flux or total-charge statement is proved.
* Hypotheses of the general Monteiro–O'Connell–White theorem that this instance meets (prose):
  `k` null and geodesic for `η` (vacuum forces geodesic), stationarity with respect to the time
  translation `∂_t` of `η`, and constant time component `k_t = +1` (`k^t = −1`). The sign of
  `R^μ_0 = (k_0/2) ∂_α F^{μα}` in MOW is that of `k_0`.
* Only the **gauge side** is verified here. The gravity side — Ricci-flatness of `η + H k k`
  — is proved upstream (`kerrSchild_ricci_zero`, PR #52) in exactly this chart; the two are to be
  connected after a rebase (at which point `ksMatrix_eq_entrywise` should identify `ksMatrix`
  with the upstream `kerrSchildMatrix`). This module deliberately does not import it.
* The "single copy" proved here is a statement about this specific family (the map
  `H k_μ k_ν ↦ (Q r / Σ) k_μ` with the same `k` and flat background), not a theory-level
  equivalence between gravity and gauge theory.
* `√(-det η) = Σ |sin θ|`; the Maxwell density uses `Σ sin θ` instead, which differs by the
  locally constant sign of `sin θ` on the domain. Since the Maxwell equations are linear this is
  harmless: `∂_μ(±𝔉^{μν}) = 0` is the same equation.
* Sign: `F_{tr} = ∂_t A_r - ∂_r A_t = Q (r² - a² cos²θ) / Σ²`, so at `a = 0`, `F_{tr} = +Q/r²`.
  With signature `(-,+,+,+)` and `A_t = +Q/r` this is the Coulomb field of a point charge whose
  sign is fixed by the convention `A_t = ∓Φ`; the `A_r = Q/r` piece at `a = 0` is pure gauge.
  In the convention `A_μ = (−Φ, A⃗)`, `E_i = F_{it}`, so `E_r = −Q/r²`: the potential here is the
  single copy of MOW with charge `−Q`.
-/

namespace PseudoRiemannian

open scoped Matrix

/-! ## The Kerr–Schild data -/

/-- The flat background metric `η` of the Kerr–Schild chart `(t, r, θ, ψ)`:
`η = -dt² + dr² - 2 a sin²θ dr dψ + Σ dθ² + (r² + a²) sin²θ dψ²` (flat space in oblate
spheroidal coordinates). -/
noncomputable def ksFlatMatrix (a : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1, 0, 0, 0;
     0, 1, 0, -a * Real.sin (x 2) ^ 2;
     0, 0, kerrSigma a (x 1) (x 2), 0;
     0, -a * Real.sin (x 2) ^ 2, 0, (x 1 ^ 2 + a ^ 2) * Real.sin (x 2) ^ 2]

/-- The Kerr–Schild null covector `k_μ = (1, 1, 0, -a sin²θ)`. -/
noncomputable def ksNullCovector (a : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![1, 1, 0, -a * Real.sin (x 2) ^ 2]

/-- The raised null vector `k^μ = η^{μν} k_ν = (-1, 1, 0, 0)` (see `ksFlatInv_mulVec_null`). -/
def ksRaisedNull : Fin 4 → ℝ := ![-1, 1, 0, 0]

/-- The Kerr–Schild profile `H = 2 M r / Σ`. -/
noncomputable def ksProfile (M a : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  2 * M * x 1 / kerrSigma a (x 1) (x 2)

/-- The Kerr metric in Kerr–Schild form, `g = η + H k ⊗ k`. -/
noncomputable def ksMatrix (M a : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ksFlatMatrix a x +
    ksProfile M a x • Matrix.vecMulVec (ksNullCovector a x) (ksNullCovector a x)

/-- Entries of `ksMatrix`: `g_{ij} = η_{ij} + H k_i k_j`. -/
theorem ksMatrix_apply (M a : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    ksMatrix M a x i j =
      ksFlatMatrix a x i j + ksProfile M a x * ksNullCovector a x i * ksNullCovector a x j := by
  simp [ksMatrix, Matrix.vecMulVec_apply, mul_assoc]

/-- `η + H k kᵀ` equals the entrywise Kerr–Schild matrix used by the upstream gravity-side
module (`kerrSchildMatrix`). -/
theorem ksMatrix_eq_entrywise (M a : ℝ) (x : Fin 4 → ℝ) :
    ksMatrix M a x =
      let r := x 1
      let θ := x 2
      let S := kerrSigma a r θ
      let H := 2 * M * r / S
      let s := Real.sin θ ^ 2
      !![H - 1, H, 0, -a * s * H;
         H, 1 + H, 0, -a * s * (1 + H);
         0, 0, S, 0;
         -a * s * H, -a * s * (1 + H), 0, (r ^ 2 + a ^ 2) * s + a ^ 2 * s ^ 2 * H] := by
  ext i j
  rw [ksMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [ksFlatMatrix, ksNullCovector, ksProfile] <;> ring

/-- The inverse flat metric `η^{μν}` of the Kerr–Schild chart. -/
noncomputable def ksFlatInvMatrix (a : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1, 0, 0, 0;
     0, (x 1 ^ 2 + a ^ 2) / kerrSigma a (x 1) (x 2), 0, a / kerrSigma a (x 1) (x 2);
     0, 0, 1 / kerrSigma a (x 1) (x 2), 0;
     0, a / kerrSigma a (x 1) (x 2), 0, 1 / (Real.sin (x 2) ^ 2 * kerrSigma a (x 1) (x 2))]

/-- The inverse Kerr metric in Kerr–Schild form, `g^{μν} = η^{μν} - H k^μ k^ν`. -/
noncomputable def ksInvMatrix (M a : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ksFlatInvMatrix a x - ksProfile M a x • Matrix.vecMulVec ksRaisedNull ksRaisedNull

/-- Entries of `ksInvMatrix`. -/
theorem ksInvMatrix_apply (M a : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    ksInvMatrix M a x i j =
      ksFlatInvMatrix a x i j - ksProfile M a x * ksRaisedNull i * ksRaisedNull j := by
  simp [ksInvMatrix, Matrix.vecMulVec_apply, mul_assoc]

/-- `Σ = r² + a² - a² sin²θ`. -/
theorem kerrSigma_eq_sub_sin_sq (a r θ : ℝ) :
    kerrSigma a r θ = r ^ 2 + a ^ 2 - a ^ 2 * Real.sin θ ^ 2 := by
  unfold kerrSigma; rw [Real.cos_sq']; ring

/-! ## Algebra of the flat background and the Kerr–Schild metric -/

/-- `ksFlatInvMatrix` is the inverse of `ksFlatMatrix` wherever `Σ ≠ 0` and `sin θ ≠ 0`. -/
theorem ksFlatMatrix_mul_inv {a : ℝ} {x : Fin 4 → ℝ} (hS : kerrSigma a (x 1) (x 2) ≠ 0)
    (hsin : Real.sin (x 2) ≠ 0) : ksFlatMatrix a x * ksFlatInvMatrix a x = 1 := by
  have hS' := hS
  rw [kerrSigma_eq_sub_sin_sq] at hS'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, ksFlatMatrix, ksFlatInvMatrix,
      kerrSigma_eq_sub_sin_sq] <;>
    field_simp <;> ring

/-- `det η = -Σ² sin²θ`. -/
theorem ksFlatMatrix_det (a : ℝ) (x : Fin 4 → ℝ) :
    (ksFlatMatrix a x).det = -(kerrSigma a (x 1) (x 2) ^ 2 * Real.sin (x 2) ^ 2) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, ksFlatMatrix,
    kerrSigma_eq_sub_sin_sq]
  ring

/-- `√(-det η) = Σ |sin θ|` for `Σ > 0`. -/
theorem ksFlatMatrix_sqrt_neg_det {a : ℝ} {x : Fin 4 → ℝ} (hS : 0 < kerrSigma a (x 1) (x 2)) :
    Real.sqrt (-(ksFlatMatrix a x).det) = kerrSigma a (x 1) (x 2) * |Real.sin (x 2)| := by
  rw [ksFlatMatrix_det, neg_neg,
    show kerrSigma a (x 1) (x 2) ^ 2 * Real.sin (x 2) ^ 2 =
      (kerrSigma a (x 1) (x 2) * |Real.sin (x 2)|) ^ 2 by rw [mul_pow, sq_abs],
    Real.sqrt_sq (mul_nonneg hS.le (abs_nonneg _))]

/-- Raising `k` with `η⁻¹` gives `k^μ = (-1, 1, 0, 0)`. -/
theorem ksFlatInv_mulVec_null {a : ℝ} {x : Fin 4 → ℝ} (hS : kerrSigma a (x 1) (x 2) ≠ 0)
    (hsin : Real.sin (x 2) ≠ 0) :
    ksFlatInvMatrix a x *ᵥ ksNullCovector a x = ksRaisedNull := by
  have hS' := hS
  rw [kerrSigma_eq_sub_sin_sq] at hS'
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, ksFlatInvMatrix, ksNullCovector,
      ksRaisedNull, kerrSigma_eq_sub_sin_sq] <;>
    field_simp <;> ring

/-- `k` is null for the flat background: `η^{μν} k_μ k_ν = 0`. On the axis `sin θ = 0` this holds
only through Lean's convention `x / 0 = 0` (there `η⁻¹` is not the inverse of `η`). -/
theorem ksNullCovector_flat_null {a : ℝ} {x : Fin 4 → ℝ} (hS : kerrSigma a (x 1) (x 2) ≠ 0) :
    ∑ μ, ∑ ν, ksFlatInvMatrix a x μ ν * ksNullCovector a x μ * ksNullCovector a x ν = 0 := by
  have hS' := hS
  rw [kerrSigma_eq_sub_sin_sq] at hS'
  simp [Fin.sum_univ_four, ksFlatInvMatrix, ksNullCovector, kerrSigma_eq_sub_sin_sq]
  field_simp
  ring

/-- The raised vector is null for `η`: `η_{μν} k^μ k^ν = 0`. -/
theorem ksRaisedNull_flat_null (a : ℝ) (x : Fin 4 → ℝ) :
    ∑ μ, ∑ ν, ksFlatMatrix a x μ ν * ksRaisedNull μ * ksRaisedNull ν = 0 := by
  simp [Fin.sum_univ_four, ksFlatMatrix, ksRaisedNull]

/-- The Kerr–Schild inverse: `(η + H k k)(η⁻¹ - H k^♯ k^♯) = 1`. -/
theorem ksMatrix_mul_inv {M a : ℝ} {x : Fin 4 → ℝ} (hS : kerrSigma a (x 1) (x 2) ≠ 0)
    (hsin : Real.sin (x 2) ≠ 0) : ksMatrix M a x * ksInvMatrix M a x = 1 := by
  have hS' := hS
  rw [kerrSigma_eq_sub_sin_sq] at hS'
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, ksMatrix_apply, ksInvMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [ksFlatMatrix, ksFlatInvMatrix, ksNullCovector, ksRaisedNull, ksProfile,
      kerrSigma_eq_sub_sin_sq] <;>
    field_simp <;> ring

/-- `k` is also null for the full Kerr inverse metric: `g^{μν} k_μ k_ν = 0`. On the axis
`sin θ = 0` this holds only through Lean's convention `x / 0 = 0`. -/
theorem ksNullCovector_kerr_null {M a : ℝ} {x : Fin 4 → ℝ}
    (hS : kerrSigma a (x 1) (x 2) ≠ 0) :
    ∑ μ, ∑ ν, ksInvMatrix M a x μ ν * ksNullCovector a x μ * ksNullCovector a x ν = 0 := by
  have hS' := hS
  rw [kerrSigma_eq_sub_sin_sq] at hS'
  simp [Fin.sum_univ_four, ksInvMatrix_apply, ksFlatInvMatrix, ksNullCovector, ksRaisedNull,
    kerrSigma_eq_sub_sin_sq]
  field_simp
  ring

/-! ## The single-copy potential and its field strength -/

/-- The open domain `{Σ > 0, sin θ ≠ 0}` of the Kerr–Schild chart (ring singularity and the
symmetry axis removed). -/
def ksSingleCopyDomain (a : ℝ) : Set (Fin 4 → ℝ) :=
  {x | 0 < kerrSigma a (x 1) (x 2) ∧ Real.sin (x 2) ≠ 0}

theorem isOpen_ksSingleCopyDomain (a : ℝ) : IsOpen (ksSingleCopyDomain a) := by
  have hSigma : Continuous (fun x : Fin 4 → ℝ => kerrSigma a (x 1) (x 2)) := by
    unfold kerrSigma; fun_prop
  have hSin : Continuous (fun x : Fin 4 → ℝ => Real.sin (x 2)) := by fun_prop
  exact (isOpen_lt (continuous_const (y := (0 : ℝ))) hSigma).inter
    ((isClosed_singleton (x := (0 : ℝ))).isOpen_compl.preimage hSin)

/-- The single-copy (√Kerr) gauge potential `A_μ(x) = (Q r / Σ) k_μ`, obtained from the
graviton `H k_μ k_ν` by stripping one `k` and replacing `2M ↦ Q`. -/
noncomputable def ksSingleCopyPotential (Q a : ℝ) (ν : Fin 4) (y : Fin 4 → ℝ) : ℝ :=
  Q * y 1 / kerrSigma a (y 1) (y 2) * ksNullCovector a y ν

/-- The single copy is the graviton with one `k` stripped: `A_μ = (Q / 2M) H k_μ` for `M ≠ 0`. -/
theorem ksSingleCopyPotential_eq_profile {M : ℝ} (hM : M ≠ 0) (Q a : ℝ) (ν : Fin 4)
    (y : Fin 4 → ℝ) :
    ksSingleCopyPotential Q a ν y = Q / (2 * M) * ksProfile M a y * ksNullCovector a y ν := by
  unfold ksSingleCopyPotential ksProfile
  by_cases hS : kerrSigma a (y 1) (y 2) = 0
  · simp [hS]
  · field_simp

/-- The field strength `F_{μν} = ∂_μ A_ν - ∂_ν A_μ` of the single-copy potential. -/
noncomputable def ksFieldStrength (Q a : ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  partialDeriv μ (ksSingleCopyPotential Q a ν) x - partialDeriv ν (ksSingleCopyPotential Q a μ) x

/-- `F` is antisymmetric. -/
theorem ksFieldStrength_antisymm (Q a : ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    ksFieldStrength Q a μ ν x = -ksFieldStrength Q a ν μ x := by
  unfold ksFieldStrength; ring

/-- All four coordinate partials of a differentiable function of `(x 1, x 2)` at once. -/
theorem partialDeriv_r_th_eq_vec {F : ℝ → ℝ → ℝ} {x : Fin 4 → ℝ} {dr dθ : ℝ}
    (hf : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => F (y 1) (y 2)) x)
    (hr : HasDerivAt (fun r => F r (x 2)) dr (x 1))
    (hθ : HasDerivAt (fun θ => F (x 1) θ) dθ (x 2)) (μ : Fin 4) :
    partialDeriv μ (fun y : Fin 4 → ℝ => F (y 1) (y 2)) x = ![0, dr, dθ, 0] μ := by
  fin_cases μ
  · exact partialDeriv_r_th_zero hf
  · exact partialDeriv_r_th_one hf hr
  · exact partialDeriv_r_th_two hf hθ
  · exact partialDeriv_r_th_three hf

/-- `∂_r (r / Σ) = (a² cos²θ - r²) / Σ²`. -/
theorem hasDerivAt_ksScalar_r {a r θ : ℝ} (hS : kerrSigma a r θ ≠ 0) :
    HasDerivAt (fun r' => r' / kerrSigma a r' θ)
      ((a ^ 2 * Real.cos θ ^ 2 - r ^ 2) / kerrSigma a r θ ^ 2) r := by
  have h := (hasDerivAt_id' r).div (hasDerivAt_kerrSigma_r a r θ) hS
  convert h using 1
  congr 1
  unfold kerrSigma
  ring

/-- `∂_θ (r / Σ) = 2 a² r sin θ cos θ / Σ²`. -/
theorem hasDerivAt_ksScalar_th {a r θ : ℝ} (hS : kerrSigma a r θ ≠ 0) :
    HasDerivAt (fun θ' => r / kerrSigma a r θ')
      (2 * a ^ 2 * r * Real.sin θ * Real.cos θ / kerrSigma a r θ ^ 2) θ := by
  have h := (hasDerivAt_const θ r).div (hasDerivAt_kerrSigma_th a r θ) hS
  convert h using 1
  congr 1
  ring

/-- `∂_θ (sin²θ · r / Σ) = 2 r (r² + a²) sin θ cos θ / Σ²`. -/
theorem hasDerivAt_ksScalarSinSq_th {a r θ : ℝ} (hS : kerrSigma a r θ ≠ 0) :
    HasDerivAt (fun θ' => Real.sin θ' ^ 2 * (r / kerrSigma a r θ'))
      (2 * r * (r ^ 2 + a ^ 2) * Real.sin θ * Real.cos θ / kerrSigma a r θ ^ 2) θ := by
  have hsin2 : HasDerivAt (fun θ' => Real.sin θ' ^ 2)
      ((2 : ℕ) * Real.sin θ ^ (2 - 1) * Real.cos θ) θ := (Real.hasDerivAt_sin θ).pow 2
  have h := hsin2.mul (hasDerivAt_ksScalar_th hS)
  convert h using 1
  have hS' := hS
  rw [kerrSigma_eq_sub_sin_sq] at hS' ⊢
  field_simp
  norm_num
  ring

theorem differentiableAt_ksScalar {a : ℝ} {x : Fin 4 → ℝ} (hS : kerrSigma a (x 1) (x 2) ≠ 0) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y 1 / kerrSigma a (y 1) (y 2)) x := by
  unfold kerrSigma at *
  fun_prop (disch := exact hS)

/-- Closed form of the partial derivatives `∂_μ A_ν` (row `μ`, column `ν`). -/
noncomputable def ksPotentialDeriv (Q a r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0;
     Q * ((a ^ 2 * Real.cos θ ^ 2 - r ^ 2) / kerrSigma a r θ ^ 2),
       Q * ((a ^ 2 * Real.cos θ ^ 2 - r ^ 2) / kerrSigma a r θ ^ 2), 0,
       -(a * Q) * (Real.sin θ ^ 2 * ((a ^ 2 * Real.cos θ ^ 2 - r ^ 2) / kerrSigma a r θ ^ 2));
     Q * (2 * a ^ 2 * r * Real.sin θ * Real.cos θ / kerrSigma a r θ ^ 2),
       Q * (2 * a ^ 2 * r * Real.sin θ * Real.cos θ / kerrSigma a r θ ^ 2), 0,
       -(a * Q) * (2 * r * (r ^ 2 + a ^ 2) * Real.sin θ * Real.cos θ / kerrSigma a r θ ^ 2);
     0, 0, 0, 0]

/-- `∂_μ A_ν` in closed form wherever `Σ ≠ 0`. -/
theorem partialDeriv_ksSingleCopyPotential {Q a : ℝ} {x : Fin 4 → ℝ}
    (hS : kerrSigma a (x 1) (x 2) ≠ 0) (μ ν : Fin 4) :
    partialDeriv μ (ksSingleCopyPotential Q a ν) x = ksPotentialDeriv Q a (x 1) (x 2) μ ν := by
  have hP := differentiableAt_ksScalar hS
  have hs2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x := by fun_prop
  have hA01 : ∀ ν : Fin 4, ν = 0 ∨ ν = 1 → ∀ μ,
      partialDeriv μ (ksSingleCopyPotential Q a ν) x = ksPotentialDeriv Q a (x 1) (x 2) μ ν := by
    intro ν hν μ
    have hA : ksSingleCopyPotential Q a ν =
        fun y => (fun r θ => Q * (r / kerrSigma a r θ)) (y 1) (y 2) := by
      funext y
      rcases hν with rfl | rfl <;> simp [ksSingleCopyPotential, ksNullCovector] <;> ring
    rw [hA, partialDeriv_r_th_eq_vec (F := fun r θ => Q * (r / kerrSigma a r θ))
      (hP.const_mul Q) ((hasDerivAt_ksScalar_r hS).const_mul Q)
      ((hasDerivAt_ksScalar_th hS).const_mul Q)]
    rcases hν with rfl | rfl <;> fin_cases μ <;> simp [ksPotentialDeriv]
  have hA2 : ∀ μ, partialDeriv μ (ksSingleCopyPotential Q a 2) x =
      ksPotentialDeriv Q a (x 1) (x 2) μ 2 := by
    intro μ
    have hA : ksSingleCopyPotential Q a 2 = fun _ => (0 : ℝ) := by
      funext y
      simp [ksSingleCopyPotential, ksNullCovector]
    rw [hA, partialDeriv_const]
    fin_cases μ <;> simp [ksPotentialDeriv]
  have hA3 : ∀ μ, partialDeriv μ (ksSingleCopyPotential Q a 3) x =
      ksPotentialDeriv Q a (x 1) (x 2) μ 3 := by
    intro μ
    have hA : ksSingleCopyPotential Q a 3 = fun y =>
        (fun r θ => -(a * Q) * (Real.sin θ ^ 2 * (r / kerrSigma a r θ))) (y 1) (y 2) := by
      funext y
      simp [ksSingleCopyPotential, ksNullCovector]
      ring
    rw [hA, partialDeriv_r_th_eq_vec
      (F := fun r θ => -(a * Q) * (Real.sin θ ^ 2 * (r / kerrSigma a r θ)))
      ((hs2.mul hP).const_mul (-(a * Q)))
      (((hasDerivAt_ksScalar_r hS).const_mul (Real.sin (x 2) ^ 2)).const_mul (-(a * Q)))
      ((hasDerivAt_ksScalarSinSq_th hS).const_mul (-(a * Q)))]
    fin_cases μ <;> simp [ksPotentialDeriv]
  fin_cases ν
  · exact hA01 0 (Or.inl rfl) μ
  · exact hA01 1 (Or.inr rfl) μ
  · exact hA2 μ
  · exact hA3 μ

/-- Closed form of the single-copy field strength `F_{μν}`. The independent nonzero components
are
* `F_{tr} = Q (r² - a² cos²θ) / Σ²`,
* `F_{tθ} = F_{rθ} = -2 Q a² r sin θ cos θ / Σ²`,
* `F_{rψ} = Q a sin²θ (r² - a² cos²θ) / Σ²`,
* `F_{θψ} = -2 Q a r (r² + a²) sin θ cos θ / Σ²`,
and `F_{tψ} = 0`. -/
noncomputable def ksFieldMatrix (Q a r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let S := kerrSigma a r θ
  let Ftr := Q * (r ^ 2 - a ^ 2 * Real.cos θ ^ 2) / S ^ 2
  let Fth := -(2 * Q * a ^ 2 * r * Real.sin θ * Real.cos θ / S ^ 2)
  let Frp := Q * a * Real.sin θ ^ 2 * (r ^ 2 - a ^ 2 * Real.cos θ ^ 2) / S ^ 2
  let Fhp := -(2 * Q * a * r * (r ^ 2 + a ^ 2) * Real.sin θ * Real.cos θ / S ^ 2)
  !![0, Ftr, Fth, 0;
     -Ftr, 0, Fth, Frp;
     -Fth, -Fth, 0, Fhp;
     0, -Frp, -Fhp, 0]

/-- The field strength of the single-copy potential in closed form, wherever `Σ ≠ 0`. -/
theorem ksFieldStrength_eq {Q a : ℝ} {x : Fin 4 → ℝ}
    (hS : kerrSigma a (x 1) (x 2) ≠ 0) (μ ν : Fin 4) :
    ksFieldStrength Q a μ ν x = ksFieldMatrix Q a (x 1) (x 2) μ ν := by
  simp only [ksFieldStrength, partialDeriv_ksSingleCopyPotential hS]
  fin_cases μ <;> fin_cases ν <;> simp [ksPotentialDeriv, ksFieldMatrix] <;> ring

theorem ksFieldStrength_tr {Q a : ℝ} {x : Fin 4 → ℝ} (hS : kerrSigma a (x 1) (x 2) ≠ 0) :
    ksFieldStrength Q a 0 1 x =
      Q * (x 1 ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2) / kerrSigma a (x 1) (x 2) ^ 2 := by
  rw [ksFieldStrength_eq hS]; simp [ksFieldMatrix]

theorem ksFieldStrength_tθ {Q a : ℝ} {x : Fin 4 → ℝ} (hS : kerrSigma a (x 1) (x 2) ≠ 0) :
    ksFieldStrength Q a 0 2 x =
      -(2 * Q * a ^ 2 * x 1 * Real.sin (x 2) * Real.cos (x 2) / kerrSigma a (x 1) (x 2) ^ 2) := by
  rw [ksFieldStrength_eq hS]; simp [ksFieldMatrix]

theorem ksFieldStrength_tψ {Q a : ℝ} {x : Fin 4 → ℝ} (hS : kerrSigma a (x 1) (x 2) ≠ 0) :
    ksFieldStrength Q a 0 3 x = 0 := by
  rw [ksFieldStrength_eq hS]; simp [ksFieldMatrix]

theorem ksFieldStrength_rθ {Q a : ℝ} {x : Fin 4 → ℝ} (hS : kerrSigma a (x 1) (x 2) ≠ 0) :
    ksFieldStrength Q a 1 2 x =
      -(2 * Q * a ^ 2 * x 1 * Real.sin (x 2) * Real.cos (x 2) / kerrSigma a (x 1) (x 2) ^ 2) := by
  rw [ksFieldStrength_eq hS]; simp [ksFieldMatrix]

theorem ksFieldStrength_rψ {Q a : ℝ} {x : Fin 4 → ℝ} (hS : kerrSigma a (x 1) (x 2) ≠ 0) :
    ksFieldStrength Q a 1 3 x = Q * a * Real.sin (x 2) ^ 2 *
      (x 1 ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2) / kerrSigma a (x 1) (x 2) ^ 2 := by
  rw [ksFieldStrength_eq hS]; simp [ksFieldMatrix]

theorem ksFieldStrength_θψ {Q a : ℝ} {x : Fin 4 → ℝ} (hS : kerrSigma a (x 1) (x 2) ≠ 0) :
    ksFieldStrength Q a 2 3 x = -(2 * Q * a * x 1 * (x 1 ^ 2 + a ^ 2) * Real.sin (x 2) *
      Real.cos (x 2) / kerrSigma a (x 1) (x 2) ^ 2) := by
  rw [ksFieldStrength_eq hS]; simp [ksFieldMatrix]

/-! ## The Maxwell density `Σ sin θ F^{μν}` -/

/-- `U = (r² - a² cos²θ) sin θ / Σ²`. -/
noncomputable def ksSingleCopyU (a r θ : ℝ) : ℝ :=
  (r ^ 2 - a ^ 2 * Real.cos θ ^ 2) * Real.sin θ / kerrSigma a r θ ^ 2

/-- `V = r cos θ / Σ²`. -/
noncomputable def ksSingleCopyV (a r θ : ℝ) : ℝ :=
  r * Real.cos θ / kerrSigma a r θ ^ 2

/-- Closed form of the Maxwell density `𝔉^{μν} = Σ sin θ η^{μα} η^{νβ} F_{αβ}`:
`𝔉^{tr} = -Q (r²+a²) U`, `𝔉^{tθ} = 2 Q a² sin²θ V`, `𝔉^{tψ} = -Q a U`, `𝔉^{rθ} = 0`,
`𝔉^{rψ} = Q a U`, `𝔉^{θψ} = -2 Q a V`. At `a = 0` only `𝔉^{tr} = -Q sin θ` survives. -/
noncomputable def ksDensityMatrix (Q a r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let U := ksSingleCopyU a r θ
  let V := ksSingleCopyV a r θ
  !![0, -(Q * (r ^ 2 + a ^ 2) * U), 2 * Q * a ^ 2 * Real.sin θ ^ 2 * V, -(Q * a * U);
     Q * (r ^ 2 + a ^ 2) * U, 0, 0, Q * a * U;
     -(2 * Q * a ^ 2 * Real.sin θ ^ 2 * V), 0, 0, -(2 * Q * a * V);
     Q * a * U, -(Q * a * U), 2 * Q * a * V, 0]

/-- The Maxwell density of the single copy in closed form on the domain. -/
theorem ksMaxwellDensity_eq (Q a : ℝ) {y : Fin 4 → ℝ} (hy : y ∈ ksSingleCopyDomain a)
    (μ ν : Fin 4) :
    kerrSigma a (y 1) (y 2) * Real.sin (y 2) *
        ∑ α, ∑ β, ksFlatInvMatrix a y μ α * ksFlatInvMatrix a y ν β * ksFieldStrength Q a α β y =
      ksDensityMatrix Q a (y 1) (y 2) μ ν := by
  have hS : kerrSigma a (y 1) (y 2) ≠ 0 := hy.1.ne'
  have hsin : Real.sin (y 2) ≠ 0 := hy.2
  have hS' := hS
  rw [kerrSigma_eq_sub_sin_sq] at hS'
  simp only [ksFieldStrength_eq hS, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;>
    simp [ksFlatInvMatrix, ksFieldMatrix, ksDensityMatrix, ksSingleCopyU, ksSingleCopyV,
      kerrSigma_eq_sub_sin_sq] <;>
    field_simp <;> first | ring1 | simp

/-- `∂_r U = 2 r sin θ (3 a² cos²θ - r²) / Σ³`. -/
theorem hasDerivAt_ksSingleCopyU_r {a r θ : ℝ} (hS : kerrSigma a r θ ≠ 0) :
    HasDerivAt (fun r' => ksSingleCopyU a r' θ)
      (2 * r * Real.sin θ * (3 * a ^ 2 * Real.cos θ ^ 2 - r ^ 2) / kerrSigma a r θ ^ 3) r := by
  unfold ksSingleCopyU
  have hnum : HasDerivAt (fun r' : ℝ => (r' ^ 2 - a ^ 2 * Real.cos θ ^ 2) * Real.sin θ)
      (((2 : ℕ) * r ^ (2 - 1) - 0) * Real.sin θ) r :=
    ((hasDerivAt_pow 2 r).sub (hasDerivAt_const r _)).mul_const _
  have hden : HasDerivAt (fun r' => kerrSigma a r' θ ^ 2)
      ((2 : ℕ) * kerrSigma a r θ ^ (2 - 1) * (2 * r)) r := (hasDerivAt_kerrSigma_r a r θ).pow 2
  have h := hnum.div hden (pow_ne_zero 2 hS)
  convert h using 1
  norm_num
  field_simp
  unfold kerrSigma
  ring

/-- `∂_θ V = r sin θ (3 a² cos²θ - r²) / Σ³` (so `∂_r U = 2 ∂_θ V`). -/
theorem hasDerivAt_ksSingleCopyV_th {a r θ : ℝ} (hS : kerrSigma a r θ ≠ 0) :
    HasDerivAt (fun θ' => ksSingleCopyV a r θ')
      (r * Real.sin θ * (3 * a ^ 2 * Real.cos θ ^ 2 - r ^ 2) / kerrSigma a r θ ^ 3) θ := by
  unfold ksSingleCopyV
  have hnum := (Real.hasDerivAt_cos θ).const_mul r
  have hden : HasDerivAt (fun θ' => kerrSigma a r θ' ^ 2)
      ((2 : ℕ) * kerrSigma a r θ ^ (2 - 1) * (-2 * a ^ 2 * Real.cos θ * Real.sin θ)) θ :=
    (hasDerivAt_kerrSigma_th a r θ).pow 2
  have h := hnum.div hden (pow_ne_zero 2 hS)
  convert h using 1
  norm_num
  field_simp
  unfold kerrSigma
  ring

theorem differentiableAt_ksDensityMatrix (Q a : ℝ) {x : Fin 4 → ℝ}
    (hS : kerrSigma a (x 1) (x 2) ≠ 0) (μ ν : Fin 4) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ => ksDensityMatrix Q a (y 1) (y 2) μ ν) x := by
  have hS2 : kerrSigma a (x 1) (x 2) ^ 2 ≠ 0 := pow_ne_zero 2 hS
  unfold kerrSigma at hS2
  fin_cases μ <;> fin_cases ν <;>
    simp [ksDensityMatrix, ksSingleCopyU, ksSingleCopyV, kerrSigma] <;>
    fun_prop (disch := exact hS2)

/-- The closed-form Maxwell density is divergence-free: `∂_μ 𝔉^{μν} = 0` wherever `Σ ≠ 0`. -/
theorem ksDensityMatrix_divergence_free (Q a : ℝ) {x : Fin 4 → ℝ}
    (hS : kerrSigma a (x 1) (x 2) ≠ 0) (ν : Fin 4) :
    ∑ μ, partialDeriv μ (fun y : Fin 4 → ℝ => ksDensityMatrix Q a (y 1) (y 2) μ ν) x = 0 := by
  have hD := differentiableAt_ksDensityMatrix Q a hS
  have hU := hasDerivAt_ksSingleCopyU_r hS
  have hV := hasDerivAt_ksSingleCopyV_th hS
  have key : ∀ (ν : Fin 4) (dr dθ : ℝ),
      HasDerivAt (fun r => ksDensityMatrix Q a r (x 2) 1 ν) dr (x 1) →
      HasDerivAt (fun θ => ksDensityMatrix Q a (x 1) θ 2 ν) dθ (x 2) →
      ∑ μ, partialDeriv μ (fun y : Fin 4 → ℝ => ksDensityMatrix Q a (y 1) (y 2) μ ν) x =
        dr + dθ := by
    intro ν dr dθ hr hθ
    rw [Fin.sum_univ_four,
      partialDeriv_r_th_zero (F := fun r θ => ksDensityMatrix Q a r θ 0 ν) (hD 0 ν),
      partialDeriv_r_th_one (F := fun r θ => ksDensityMatrix Q a r θ 1 ν) (hD 1 ν) hr,
      partialDeriv_r_th_two (F := fun r θ => ksDensityMatrix Q a r θ 2 ν) (hD 2 ν) hθ,
      partialDeriv_r_th_three (F := fun r θ => ksDensityMatrix Q a r θ 3 ν) (hD 3 ν)]
    ring
  have hz1 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 (x 1) := hasDerivAt_const _ _
  have hz2 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 (x 2) := hasDerivAt_const _ _
  fin_cases ν
  · have hr : HasDerivAt (fun r => Q * (r ^ 2 + a ^ 2) * ksSingleCopyU a r (x 2))
        (Q * (2 * x 1) * ksSingleCopyU a (x 1) (x 2) + Q * (x 1 ^ 2 + a ^ 2) *
          (2 * x 1 * Real.sin (x 2) * (3 * a ^ 2 * Real.cos (x 2) ^ 2 - x 1 ^ 2) /
            kerrSigma a (x 1) (x 2) ^ 3)) (x 1) := by
      have h1 : HasDerivAt (fun r : ℝ => Q * (r ^ 2 + a ^ 2)) (Q * (2 * x 1)) (x 1) := by
        simpa using ((hasDerivAt_pow 2 (x 1)).add_const (a ^ 2)).const_mul Q
      exact h1.mul hU
    have hθ : HasDerivAt (fun θ => -(2 * Q * a ^ 2 * Real.sin θ ^ 2 * ksSingleCopyV a (x 1) θ))
        (-(2 * Q * a ^ 2 * (2 * Real.sin (x 2) * Real.cos (x 2)) * ksSingleCopyV a (x 1) (x 2) +
          2 * Q * a ^ 2 * Real.sin (x 2) ^ 2 *
            (x 1 * Real.sin (x 2) * (3 * a ^ 2 * Real.cos (x 2) ^ 2 - x 1 ^ 2) /
              kerrSigma a (x 1) (x 2) ^ 3))) (x 2) := by
      have h1 : HasDerivAt (fun θ : ℝ => 2 * Q * a ^ 2 * Real.sin θ ^ 2)
          (2 * Q * a ^ 2 * (2 * Real.sin (x 2) * Real.cos (x 2))) (x 2) := by
        have h := ((Real.hasDerivAt_sin (x 2)).pow 2).const_mul (2 * Q * a ^ 2)
        convert h using 1
        norm_num
      exact (h1.mul hV).neg
    refine (key 0 _ _ hr hθ).trans ?_
    unfold ksSingleCopyU ksSingleCopyV
    have hS' := hS
    rw [kerrSigma_eq_sub_sin_sq] at hS' ⊢
    field_simp
    ring
  · exact (key 1 _ _ hz1 hz2).trans (by ring)
  · exact (key 2 _ _ hz1 hz2).trans (by ring)
  · have hr : HasDerivAt (fun r => Q * a * ksSingleCopyU a r (x 2))
        (Q * a * (2 * x 1 * Real.sin (x 2) * (3 * a ^ 2 * Real.cos (x 2) ^ 2 - x 1 ^ 2) /
            kerrSigma a (x 1) (x 2) ^ 3)) (x 1) := hU.const_mul (Q * a)
    have hθ : HasDerivAt (fun θ => -(2 * Q * a * ksSingleCopyV a (x 1) θ))
        (-(2 * Q * a * (x 1 * Real.sin (x 2) * (3 * a ^ 2 * Real.cos (x 2) ^ 2 - x 1 ^ 2) /
            kerrSigma a (x 1) (x 2) ^ 3))) (x 2) := (hV.const_mul (2 * Q * a)).neg
    refine (key 3 _ _ hr hθ).trans ?_
    ring

/-! ## Main theorem: the single copy solves the flat-space Maxwell equations -/

/-- **Kerr–Schild single copy (Maxwell side).** For every charge `Q`, spin `a`, and every point
of the domain `{Σ > 0, sin θ ≠ 0}`, the single-copy field strength `F = dA`,
`A_μ = (Q r / Σ) k_μ`, satisfies the vacuum Maxwell equations on the flat background `η`:
`∂_μ (Σ sin θ η^{μα} η^{νβ} F_{αβ}) = 0` for each `ν`. (`Σ sin θ = ±√(-det η)`, see
`ksFlatMatrix_sqrt_neg_det`.) -/
theorem ksSingleCopy_maxwell (Q a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ ksSingleCopyDomain a)
    (ν : Fin 4) :
    ∑ μ, partialDeriv μ (fun y => kerrSigma a (y 1) (y 2) * Real.sin (y 2) *
      ∑ α, ∑ β, ksFlatInvMatrix a y μ α * ksFlatInvMatrix a y ν β * ksFieldStrength Q a α β y)
        x = 0 := by
  rw [Finset.sum_congr rfl fun μ _ => partialDeriv_congr_on μ (isOpen_ksSingleCopyDomain a) hx
    fun y hy => ksMaxwellDensity_eq Q a hy μ ν]
  exact ksDensityMatrix_divergence_free Q a hx.1.ne' ν

/-! ## The `a = 0` case: Schwarzschild ↔ Coulomb -/

/-- At `a = 0` the background is Minkowski space in spherical coordinates. -/
theorem ksFlatMatrix_zero (x : Fin 4 → ℝ) :
    ksFlatMatrix 0 x =
      Matrix.diagonal ![-1, 1, x 1 ^ 2, x 1 ^ 2 * Real.sin (x 2) ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ksFlatMatrix, kerrSigma]

/-- At `a = 0` the single-copy potential is `A = (Q / r)(dt + dr)` (the `dr` part is pure
gauge). -/
theorem coulomb_potential (Q : ℝ) {y : Fin 4 → ℝ} (hr : y 1 ≠ 0) (ν : Fin 4) :
    ksSingleCopyPotential Q 0 ν y = ![Q / y 1, Q / y 1, 0, 0] ν := by
  fin_cases ν <;> simp [ksSingleCopyPotential, ksNullCovector, kerrSigma] <;> field_simp

/-- **The radial piece is pure gauge.** At `a = 0` the radial component `A_r = Q / r` of
`coulomb_potential` is `∂_r (Q log |r|)` (Mathlib's `Real.log` is `log |·|`), for every `r ≠ 0`;
it does not contribute to `F` (`coulomb_fieldStrength`). -/
theorem coulomb_radial_pureGauge (Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s => Q * Real.log s) (Q / r) r := by
  simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hr).const_mul Q

/-- At `a = 0` the single-copy field strength is the Coulomb field: `F_{tr} = Q / r²`, and all
other independent components vanish. -/
theorem coulomb_fieldStrength (Q : ℝ) {x : Fin 4 → ℝ} (hr : x 1 ≠ 0) (μ ν : Fin 4) :
    ksFieldStrength Q 0 μ ν x =
      !![0, Q / x 1 ^ 2, 0, 0;
         -(Q / x 1 ^ 2), 0, 0, 0;
         0, 0, 0, 0;
         0, 0, 0, 0] μ ν := by
  have hS : kerrSigma 0 (x 1) (x 2) ≠ 0 := by
    simpa [kerrSigma] using hr
  rw [ksFieldStrength_eq hS]
  fin_cases μ <;> fin_cases ν <;> simp [ksFieldMatrix, kerrSigma] <;> field_simp

/-- **Schwarzschild ↔ Coulomb.** At `a = 0` the single copy solves the vacuum Maxwell
equations on Minkowski space in spherical coordinates, `∂_μ (r² sin θ F^{μν}) = 0`, away from
`r = 0` and the axis. -/
theorem coulomb_singleCopy_maxwell (Q : ℝ) {x : Fin 4 → ℝ} (hr : x 1 ≠ 0)
    (hsin : Real.sin (x 2) ≠ 0) (ν : Fin 4) :
    ∑ μ, partialDeriv μ (fun y => y 1 ^ 2 * Real.sin (y 2) *
      ∑ α, ∑ β, ksFlatInvMatrix 0 y μ α * ksFlatInvMatrix 0 y ν β * ksFieldStrength Q 0 α β y)
        x = 0 := by
  have hx : x ∈ ksSingleCopyDomain 0 := ⟨by simp [kerrSigma]; positivity, hsin⟩
  refine Eq.trans (Finset.sum_congr rfl fun μ _ => ?_) (ksSingleCopy_maxwell Q 0 hx ν)
  congr 1
  funext y
  simp [kerrSigma]

/-! ## The zeroth copy -/

/-- The zeroth copy (bi-adjoint scalar) `φ = r / Σ`. -/
noncomputable def ksZerothCopy (a : ℝ) (y : Fin 4 → ℝ) : ℝ :=
  y 1 / kerrSigma a (y 1) (y 2)

theorem partialDeriv_ksZerothCopy {a : ℝ} {x : Fin 4 → ℝ}
    (hS : kerrSigma a (x 1) (x 2) ≠ 0) (ν : Fin 4) :
    partialDeriv ν (ksZerothCopy a) x =
      ![0, (a ^ 2 * Real.cos (x 2) ^ 2 - x 1 ^ 2) / kerrSigma a (x 1) (x 2) ^ 2,
        2 * a ^ 2 * x 1 * Real.sin (x 2) * Real.cos (x 2) / kerrSigma a (x 1) (x 2) ^ 2, 0] ν :=
  partialDeriv_r_th_eq_vec (F := fun r θ => r / kerrSigma a r θ) (differentiableAt_ksScalar hS)
    (hasDerivAt_ksScalar_r hS) (hasDerivAt_ksScalar_th hS) ν

/-- The scalar density `Σ sin θ η^{μν} ∂_ν φ` equals `-𝔉^{μt}` of the single copy with `Q = 1`. -/
theorem ksZerothCopyDensity_eq (a : ℝ) {y : Fin 4 → ℝ} (hy : y ∈ ksSingleCopyDomain a)
    (μ : Fin 4) :
    kerrSigma a (y 1) (y 2) * Real.sin (y 2) *
        ∑ ν, ksFlatInvMatrix a y μ ν * partialDeriv ν (ksZerothCopy a) y =
      -ksDensityMatrix 1 a (y 1) (y 2) μ 0 := by
  have hS : kerrSigma a (y 1) (y 2) ≠ 0 := hy.1.ne'
  have hsin : Real.sin (y 2) ≠ 0 := hy.2
  have hS' := hS
  rw [kerrSigma_eq_sub_sin_sq] at hS'
  simp only [partialDeriv_ksZerothCopy hS, Fin.sum_univ_four]
  fin_cases μ <;>
    simp [ksFlatInvMatrix, ksDensityMatrix, ksSingleCopyU, ksSingleCopyV,
      kerrSigma_eq_sub_sin_sq] <;>
    field_simp <;> ring

/-- **Zeroth copy.** `φ = r / Σ` solves the flat scalar wave equation
`∂_μ (Σ sin θ η^{μν} ∂_ν φ) = 0` on the domain. -/
theorem ksZerothCopy_wave (a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ ksSingleCopyDomain a) :
    ∑ μ, partialDeriv μ (fun y => kerrSigma a (y 1) (y 2) * Real.sin (y 2) *
      ∑ ν, ksFlatInvMatrix a y μ ν * partialDeriv ν (ksZerothCopy a) y) x = 0 := by
  rw [Finset.sum_congr rfl fun μ _ => partialDeriv_congr_on μ (isOpen_ksSingleCopyDomain a) hx
    fun y hy => ksZerothCopyDensity_eq a hy μ]
  simp only [partialDeriv_neg, Finset.sum_neg_distrib,
    ksDensityMatrix_divergence_free 1 a hx.1.ne' 0, neg_zero]

end PseudoRiemannian
