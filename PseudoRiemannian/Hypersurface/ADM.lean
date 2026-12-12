import PseudoRiemannian.Hypersurface.Lapse
import PseudoRiemannian.Basic.CovariantDeriv

/-!
# Full ADM (Arnowitt-Deser-Misner) metric with lapse and shift

This file defines `ADMMetric m s`, representing a general `(m + 1)`-dimensional
pseudo-Riemannian metric in ADM `(1 + m)` decomposition with positive lapse `N(t, x) > 0`,
shift vector `N^i(t, x)`, and induced spatial metric `h_{ij}(t, x)`:

`ds² = (s N² + h_{ij} N^i N^j) dt² + 2 h_{ij} N^j dt dx^i + h_{ij} dx^i dx^j`,

where `s² = 1` (`s = -1` for spacelike hypersurfaces in a Lorentzian spacetime,
`s = +1` for Riemannian hypersurfaces).

We define:
* `shiftLower` — the lowered shift covector `N_i = ∑ j, h_{ij} N^j`.
* `shiftNormSq` — the squared norm of the shift `h_{ij} N^i N^j = ∑ i, N_i N^i`.
* `admMatrix` — the symmetric `(m + 1) × (m + 1)` ADM metric matrix `g_{μν}`.
* `admInvMatrix` — the explicit inverse ADM metric matrix `g^{μν}`.
* `toMetricField : MetricField (m + 1)` — the ambient `(m + 1)`-dimensional metric.
* `sliceMetric (t : ℝ) : MetricField m` — the induced `m`-dimensional metric on the slice `t`.
* `lieDerivShift` — the Lie derivative `ℒ_{\vec N} h_{ij}` of the spatial metric along the shift.
* `extCurv` — the ADM extrinsic curvature `K_{ij} = (1 / (2 N)) (∂_0 h_{ij} - ℒ_{\vec N} h_{ij})`.

We prove:
* `admMatrix_mul_admInvMatrix`: exact inverse identity `g * g⁻¹ = 1` on `domain`.
* `admMatrix_det`: Schur-complement determinant formula `det g = s N² det h` via
  lower-triangular congruence.
* `toMetricField_inv`: `adm.toMetricField.inv x = adm.admInvMatrix x`.
* `adm_volDensity`: `√|det g| = N √|det h|` (independent of the shift vector).
* `lieDerivShift_symm` and `extCurv_symm`: symmetry in spatial indices `i, j`.
* `lieDerivShift_eq_covDeriv_sum`: `ℒ_{\vec N} h_{ij} = \hat{∇}_i N_j + \hat{∇}_j N_i`.
* `LapseMetric.toADMMetric`: exact recovery of `LapseMetric` at zero shift (`N^i = 0`).
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-- A pseudo-Riemannian metric in full ADM `(1 + m)` form with lapse `N(t, x) > 0`,
shift vector `N^i(t, x)`, and spatial metric `h_{ij}(t, x)` on an open subset of `ℝ^{m+1}`:
`ds² = (s N² + h_{ij} N^i N^j) dt² + 2 h_{ij} N^j dt dx^i + h_{ij} dx^i dx^j` with `s² = 1`. -/
structure ADMMetric (m : ℕ) (s : ℝ) where
  /-- Normalization of the normal component: `s² = 1` (`s = -1` Lorentzian, `s = +1` Riemannian). -/
  hs : s ^ 2 = 1
  /-- The open coordinate domain in `ℝ^{m+1}`. -/
  domain : Set (Fin (m + 1) → ℝ)
  /-- Openness of the coordinate domain. -/
  isOpen_domain : IsOpen domain
  /-- The lapse function `N(t, x)` of all coordinates. -/
  N : (Fin (m + 1) → ℝ) → ℝ
  /-- Positivity of the lapse function `0 < N(x)` on `domain`. -/
  N_pos : ∀ x ∈ domain, 0 < N x
  /-- The shift vector `N^i(t, x)` on each hypersurface slice. -/
  shift : (Fin (m + 1) → ℝ) → (Fin m → ℝ)
  /-- The induced spatial metric `h_{ij}(t, x)` on each hypersurface slice. -/
  h : (Fin (m + 1) → ℝ) → Matrix (Fin m) (Fin m) ℝ
  /-- Symmetry of the induced spatial metric on `domain`. -/
  h_symm : ∀ x ∈ domain, (h x).IsSymm
  /-- Non-degeneracy (`det h(x) ≠ 0`) on `domain`. -/
  h_det_ne_zero : ∀ x ∈ domain, (h x).det ≠ 0

namespace ADMMetric

variable {m : ℕ} {s : ℝ} (adm : ADMMetric m s)

/-! ### Basic algebraic properties of `s`, `N`, and `h` -/

/-- The normal metric coefficient `s` is nonzero since `s² = 1`. -/
theorem s_ne_zero (adm : ADMMetric m s) : s ≠ 0 := by
  intro h0
  have h1 := adm.hs
  rw [h0] at h1
  norm_num at h1

/-- `s * s = 1`. -/
theorem s_mul_s (adm : ADMMetric m s) : s * s = 1 := by
  simpa [sq] using adm.hs

/-- The lapse function `adm.N x` is nonzero on `adm.domain`. -/
theorem N_ne_zero {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) : adm.N x ≠ 0 :=
  (adm.N_pos x hx).ne'

/-- The inverse spatial metric `h^{ij}(x) = (h(x))⁻¹`. -/
noncomputable def hInv (x : Fin (m + 1) → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (adm.h x)⁻¹

/-- `h_{ij}(x) = h_{ji}(x)` on `adm.domain`. -/
theorem h_symm_apply {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) (i j : Fin m) :
    adm.h x i j = adm.h x j i :=
  (adm.h_symm x hx).apply j i

/-- `IsUnit (adm.h x).det` on `adm.domain`. -/
theorem h_isUnit_det {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) :
    IsUnit (adm.h x).det :=
  isUnit_iff_ne_zero.mpr (adm.h_det_ne_zero x hx)

/-- `h(x) * hInv(x) = 1` on `adm.domain`. -/
theorem h_mul_hInv {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) :
    adm.h x * adm.hInv x = 1 :=
  Matrix.mul_nonsing_inv (adm.h x) (adm.h_isUnit_det hx)

/-- `hInv(x) * h(x) = 1` on `adm.domain`. -/
theorem hInv_mul_h {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) :
    adm.hInv x * adm.h x = 1 :=
  Matrix.nonsing_inv_mul (adm.h x) (adm.h_isUnit_det hx)

/-- Componentwise identity `∑ k, h_{ik} h^{kj} = δ_i^j`. -/
theorem sum_h_mul_hInv {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) (i j : Fin m) :
    ∑ k : Fin m, adm.h x i k * adm.hInv x k j = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (adm.h_mul_hInv hx) i) j
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- Componentwise identity `∑ k, h^{ik} h_{kj} = δ^i_j`. -/
theorem sum_hInv_mul_h {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) (i j : Fin m) :
    ∑ k : Fin m, adm.hInv x i k * adm.h x k j = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (adm.hInv_mul_h hx) i) j
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- Symmetry of the inverse spatial metric `h^{ij}(x) = h^{ji}(x)` on `adm.domain`. -/
theorem hInv_symm_apply {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) (i j : Fin m) :
    adm.hInv x i j = adm.hInv x j i := by
  have hsym : (adm.hInv x).IsSymm := by
    rw [Matrix.IsSymm, hInv, Matrix.transpose_nonsing_inv, (adm.h_symm x hx).eq]
  exact hsym.apply j i

/-! ### Shift covector and ADM metric / inverse matrices -/

/-- The lowered shift covector `N_i(x) = ∑ j, h_{ij}(x) N^j(x)`. -/
def shiftLower (x : Fin (m + 1) → ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin m, adm.h x i j * adm.shift x j

/-- The squared spatial norm of the shift vector `h_{ij} N^i N^j = ∑ i, N_i N^i`. -/
def shiftNormSq (x : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i : Fin m, adm.shiftLower x i * adm.shift x i

/-- Raising the index of `N_k` with `h^{kj}` recovers `N^j` on `adm.domain`. -/
theorem sum_shiftLower_mul_hInv {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) (j : Fin m) :
    ∑ k : Fin m, adm.shiftLower x k * adm.hInv x k j = adm.shift x j := by
  unfold shiftLower
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    ∑ l : Fin m, ∑ k : Fin m, adm.h x k l * adm.shift x l * adm.hInv x k j
      = ∑ l : Fin m, (∑ k : Fin m, adm.h x l k * adm.hInv x k j) * adm.shift x l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [adm.h_symm_apply hx k l]
        ring
    _ = ∑ l : Fin m, (if l = j then (1 : ℝ) else 0) * adm.shift x l := by
        refine Finset.sum_congr rfl fun l _ => by rw [adm.sum_h_mul_hInv hx l j]
    _ = adm.shift x j := by simp

/-- The symmetric `(m + 1) × (m + 1)` ADM metric matrix:
* `(0, 0) ↦ s N² + N_k N^k`
* `(0, j+1) ↦ N_j`
* `(i+1, 0) ↦ N_i`
* `(i+1, j+1) ↦ h_{ij}`. -/
def admMatrix (x : Fin (m + 1) → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun μ ν =>
    Fin.cases
      (Fin.cases (s * (adm.N x) ^ 2 + adm.shiftNormSq x) (fun j => adm.shiftLower x j) ν)
      (fun i => Fin.cases (adm.shiftLower x i) (fun j => adm.h x i j) ν)
      μ

@[simp]
theorem admMatrix_00 (x : Fin (m + 1) → ℝ) :
    adm.admMatrix x 0 0 = s * (adm.N x) ^ 2 + adm.shiftNormSq x := rfl

@[simp]
theorem admMatrix_0i (x : Fin (m + 1) → ℝ) (j : Fin m) :
    adm.admMatrix x 0 j.succ = adm.shiftLower x j := rfl

@[simp]
theorem admMatrix_i0 (x : Fin (m + 1) → ℝ) (i : Fin m) :
    adm.admMatrix x i.succ 0 = adm.shiftLower x i := rfl

@[simp]
theorem admMatrix_ij (x : Fin (m + 1) → ℝ) (i j : Fin m) :
    adm.admMatrix x i.succ j.succ = adm.h x i j := rfl

/-- The ADM metric matrix is symmetric on `adm.domain`. -/
theorem admMatrix_isSymm {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) :
    (adm.admMatrix x).IsSymm := by
  ext μ ν
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · rfl
  · rfl
  · rfl
  · exact adm.h_symm_apply hx j i

/-- The explicit inverse `(m + 1) × (m + 1)` ADM metric matrix:
* `(0, 0) ↦ s / N²`
* `(0, j+1) ↦ -s N^j / N²`
* `(i+1, 0) ↦ -s N^i / N²`
* `(i+1, j+1) ↦ h^{ij} + s N^i N^j / N²`. -/
noncomputable def admInvMatrix (x : Fin (m + 1) → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun μ ν =>
    Fin.cases
      (Fin.cases (s / (adm.N x) ^ 2) (fun j => -s * adm.shift x j / (adm.N x) ^ 2) ν)
      (fun i =>
        Fin.cases (-s * adm.shift x i / (adm.N x) ^ 2)
          (fun j => adm.hInv x i j + s * adm.shift x i * adm.shift x j / (adm.N x) ^ 2) ν)
      μ

@[simp]
theorem admInvMatrix_00 (x : Fin (m + 1) → ℝ) :
    adm.admInvMatrix x 0 0 = s / (adm.N x) ^ 2 := rfl

@[simp]
theorem admInvMatrix_0i (x : Fin (m + 1) → ℝ) (j : Fin m) :
    adm.admInvMatrix x 0 j.succ = -s * adm.shift x j / (adm.N x) ^ 2 := rfl

@[simp]
theorem admInvMatrix_i0 (x : Fin (m + 1) → ℝ) (i : Fin m) :
    adm.admInvMatrix x i.succ 0 = -s * adm.shift x i / (adm.N x) ^ 2 := rfl

@[simp]
theorem admInvMatrix_ij (x : Fin (m + 1) → ℝ) (i j : Fin m) :
    adm.admInvMatrix x i.succ j.succ =
      adm.hInv x i j + s * adm.shift x i * adm.shift x j / (adm.N x) ^ 2 := rfl

/-- The explicit inverse ADM metric matrix is symmetric on `adm.domain`. -/
theorem admInvMatrix_isSymm {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) :
    (adm.admInvMatrix x).IsSymm := by
  ext μ ν
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · rfl
  · rfl
  · rfl
  · simp only [Matrix.transpose_apply, admInvMatrix_ij, adm.hInv_symm_apply hx j i]
    ring

/-! ### Exact inverse and Schur-complement determinant -/

/-- Exact matrix inverse identity `admMatrix * admInvMatrix = 1` on `adm.domain`. -/
theorem admMatrix_mul_admInvMatrix {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) :
    adm.admMatrix x * adm.admInvMatrix x = 1 := by
  have hN2 : (adm.N x) ^ 2 ≠ 0 := pow_ne_zero 2 (adm.N_ne_zero hx)
  ext μ ν
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · -- (0, 0) entry
    simp only [admMatrix_00, admInvMatrix_00, admMatrix_0i, admInvMatrix_i0, Matrix.one_apply_eq]
    have hsum :
        ∑ k : Fin m, adm.shiftLower x k * (-s * adm.shift x k / (adm.N x) ^ 2) =
          -(s / (adm.N x) ^ 2) * adm.shiftNormSq x := by
      unfold shiftNormSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]
    calc
      (s * (adm.N x) ^ 2 + adm.shiftNormSq x) * (s / (adm.N x) ^ 2) +
          -(s / (adm.N x) ^ 2) * adm.shiftNormSq x
        = (s * s) * ((adm.N x) ^ 2 / (adm.N x) ^ 2) := by ring
      _ = 1 := by rw [adm.s_mul_s, div_self hN2, mul_one]
  · -- (0, j+1) entry
    simp only [admMatrix_00, admInvMatrix_0i, admMatrix_0i, admInvMatrix_ij,
      Matrix.one_apply_ne (Ne.symm (Fin.succ_ne_zero j))]
    have hsplit :
        ∑ k : Fin m,
            adm.shiftLower x k *
              (adm.hInv x k j + s * adm.shift x k * adm.shift x j / (adm.N x) ^ 2) =
          (∑ k : Fin m, adm.shiftLower x k * adm.hInv x k j) +
            (s * adm.shift x j / (adm.N x) ^ 2) * adm.shiftNormSq x := by
      unfold shiftNormSq
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit, adm.sum_shiftLower_mul_hInv hx j]
    calc
      (s * (adm.N x) ^ 2 + adm.shiftNormSq x) * (-s * adm.shift x j / (adm.N x) ^ 2) +
          (adm.shift x j + s * adm.shift x j / (adm.N x) ^ 2 * adm.shiftNormSq x)
        = (1 - (s * s) * ((adm.N x) ^ 2 / (adm.N x) ^ 2)) * adm.shift x j := by ring
      _ = 0 := by rw [adm.s_mul_s, div_self hN2, mul_one, sub_self, zero_mul]
  · -- (i+1, 0) entry
    simp only [admMatrix_i0, admInvMatrix_00, admMatrix_ij, admInvMatrix_i0,
      Matrix.one_apply_ne (Fin.succ_ne_zero i)]
    have hsum :
        ∑ k : Fin m, adm.h x i k * (-s * adm.shift x k / (adm.N x) ^ 2) =
          -(s / (adm.N x) ^ 2) * adm.shiftLower x i := by
      unfold shiftLower
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]
    ring
  · -- (i+1, j+1) entry
    simp only [admMatrix_i0, admInvMatrix_0i, admMatrix_ij, admInvMatrix_ij,
      Matrix.one_apply, Fin.succ_inj]
    have hsplit :
        ∑ k : Fin m,
            adm.h x i k *
              (adm.hInv x k j + s * adm.shift x k * adm.shift x j / (adm.N x) ^ 2) =
          (∑ k : Fin m, adm.h x i k * adm.hInv x k j) +
            (s * adm.shift x j / (adm.N x) ^ 2) * adm.shiftLower x i := by
      unfold shiftLower
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit, adm.sum_h_mul_hInv hx i j]
    ring

/-- Lower-triangular shift congruence matrix `L(v) = [[1, 0], [v, I]]` of size `(m + 1) × (m + 1)`. -/
def shiftLowerTri (v : Fin m → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun μ ν =>
    Fin.cases
      (Fin.cases 1 (fun _ => 0) ν)
      (fun i => Fin.cases (v i) (fun j => (1 : Matrix (Fin m) (Fin m) ℝ) i j) ν)
      μ

@[simp]
theorem shiftLowerTri_00 (v : Fin m → ℝ) : shiftLowerTri v 0 0 = 1 := rfl

@[simp]
theorem shiftLowerTri_0i (v : Fin m → ℝ) (j : Fin m) : shiftLowerTri v 0 j.succ = 0 := rfl

@[simp]
theorem shiftLowerTri_i0 (v : Fin m → ℝ) (i : Fin m) : shiftLowerTri v i.succ 0 = v i := rfl

@[simp]
theorem shiftLowerTri_ij (v : Fin m → ℝ) (i j : Fin m) :
    shiftLowerTri v i.succ j.succ = (1 : Matrix (Fin m) (Fin m) ℝ) i j := rfl

/-- The lower-triangular shift matrix has unit determinant: `det L(v) = 1`. -/
theorem shiftLowerTri_det (v : Fin m → ℝ) : (shiftLowerTri v).det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hsub : (shiftLowerTri v).submatrix Fin.succ Fin.succ = 1 := by
    ext i j; rfl
  simp [hsub]

/-- Lower-triangular congruence factorization of the ADM metric:
`admMatrix x = Lᵀ * blockMatrix (s N²) h * L` where `L = shiftLowerTri (adm.shift x)`. -/
theorem admMatrix_eq_congruence {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) :
    adm.admMatrix x =
      (shiftLowerTri (adm.shift x))ᵀ *
        GaussianNormalMetric.blockMatrix (s * (adm.N x) ^ 2) (adm.h x) *
        shiftLowerTri (adm.shift x) := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun μ ν =>
      Fin.cases
        (Fin.cases (s * (adm.N x) ^ 2) (fun j => adm.shiftLower x j) ν)
        (fun i => Fin.cases 0 (fun j => adm.h x i j) ν)
        μ
  have hL :
      (shiftLowerTri (adm.shift x))ᵀ *
        GaussianNormalMetric.blockMatrix (s * (adm.N x) ^ 2) (adm.h x) = M := by
    ext μ ν
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
    · simp [M]
    · simp only [M, Matrix.transpose_apply, shiftLowerTri_00, GaussianNormalMetric.blockMatrix_0i,
        mul_zero, zero_add, shiftLowerTri_i0, GaussianNormalMetric.blockMatrix_ij, shiftLower]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [adm.h_symm_apply hx j k, mul_comm]
    · simp [M, Matrix.one_apply]
    · simp [M, Matrix.one_apply]
  rw [hL]
  ext μ ν
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · simp [M, shiftNormSq]
  · simp [M, Matrix.one_apply]
  · simp [M, shiftLower]
  · simp [M, Matrix.one_apply]

/-- Schur-complement determinant formula for the ADM metric:
`det(admMatrix x) = s * N(x)² * det(h(x))`, independent of the shift vector `N^i`. -/
theorem admMatrix_det {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) :
    (adm.admMatrix x).det = s * (adm.N x) ^ 2 * (adm.h x).det := by
  rw [adm.admMatrix_eq_congruence hx, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      shiftLowerTri_det, GaussianNormalMetric.det_blockMatrix, one_mul, mul_one]

/-- Non-degeneracy of the ADM metric matrix on `adm.domain`. -/
theorem admMatrix_det_ne_zero {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) :
    (adm.admMatrix x).det ≠ 0 := by
  rw [adm.admMatrix_det hx]
  exact mul_ne_zero (mul_ne_zero adm.s_ne_zero (pow_ne_zero 2 (adm.N_ne_zero hx)))
    (adm.h_det_ne_zero x hx)

/-! ### Ambient `MetricField`, induced slice metric, and volume density -/

/-- The ambient `(m + 1)`-dimensional pseudo-Riemannian metric field associated to an ADM metric. -/
def toMetricField : MetricField (m + 1) where
  domain := adm.domain
  isOpen_domain := adm.isOpen_domain
  val := adm.admMatrix
  symm := fun _ hx => adm.admMatrix_isSymm hx
  det_ne_zero := fun _ hx => adm.admMatrix_det_ne_zero hx

/-- The inverse of `adm.toMetricField` at `x ∈ adm.domain` is `adm.admInvMatrix x`. -/
theorem toMetricField_inv {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) :
    adm.toMetricField.inv x = adm.admInvMatrix x := by
  unfold MetricField.inv
  exact Matrix.inv_eq_right_inv (adm.admMatrix_mul_admInvMatrix hx)

/-- `g^{00} = s / N²` on `adm.domain`. -/
theorem toMetricField_inv_00 {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) :
    adm.toMetricField.inv x 0 0 = s / (adm.N x) ^ 2 := by
  rw [adm.toMetricField_inv hx]; rfl

/-- `g^{0, j+1} = -s N^j / N²` on `adm.domain`. -/
theorem toMetricField_inv_0i {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) (j : Fin m) :
    adm.toMetricField.inv x 0 j.succ = -s * adm.shift x j / (adm.N x) ^ 2 := by
  rw [adm.toMetricField_inv hx]; rfl

/-- `g^{i+1, 0} = -s N^i / N²` on `adm.domain`. -/
theorem toMetricField_inv_i0 {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) (i : Fin m) :
    adm.toMetricField.inv x i.succ 0 = -s * adm.shift x i / (adm.N x) ^ 2 := by
  rw [adm.toMetricField_inv hx]; rfl

/-- `g^{i+1, j+1} = h^{ij} + s N^i N^j / N²` on `adm.domain`. -/
theorem toMetricField_inv_ij {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) (i j : Fin m) :
    adm.toMetricField.inv x i.succ j.succ =
      adm.hInv x i j + s * adm.shift x i * adm.shift x j / (adm.N x) ^ 2 := by
  rw [adm.toMetricField_inv hx]; rfl

/-- The induced `m`-dimensional metric on the constant-`t` hypersurface slice
`{y : Fin m → ℝ | Fin.cons t y ∈ adm.domain}`. -/
def sliceMetric (t : ℝ) : MetricField m where
  domain := {y : Fin m → ℝ | (Fin.cons t y : Fin (m + 1) → ℝ) ∈ adm.domain}
  isOpen_domain := adm.isOpen_domain.preimage (GaussianNormalMetric.continuous_cons (m := m) t)
  val := fun y => adm.h (Fin.cons t y)
  symm := fun y hy => adm.h_symm (Fin.cons t y) hy
  det_ne_zero := fun y hy => adm.h_det_ne_zero (Fin.cons t y) hy

/-- If `x ∈ adm.domain`, then `Fin.tail x ∈ (adm.sliceMetric (x 0)).domain`. -/
theorem mem_sliceMetric_domain {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) :
    Fin.tail x ∈ (adm.sliceMetric (x 0)).domain := by
  change Fin.cons (x 0) (Fin.tail x) ∈ adm.domain
  simpa [Fin.cons_self_tail] using hx

/-- The inverse of `sliceMetric t` at `y` is `adm.hInv (Fin.cons t y)`. -/
theorem sliceMetric_inv_eq (t : ℝ) (y : Fin m → ℝ) :
    (adm.sliceMetric t).inv y = adm.hInv (Fin.cons t y) := rfl

/-- The ADM volume density is independent of the shift vector:
`√|det g| = N √|det h|` on `adm.domain`. -/
theorem adm_volDensity {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) :
    adm.toMetricField.volDensity x = adm.N x * Real.sqrt |(adm.h x).det| := by
  unfold MetricField.volDensity
  change Real.sqrt |(adm.admMatrix x).det| = adm.N x * Real.sqrt |(adm.h x).det|
  rw [adm.admMatrix_det hx]
  have habs_s : |s| = 1 := by
    have h1 : |s| ^ 2 = 1 := by rw [sq_abs, adm.hs]
    nlinarith [abs_nonneg s]
  rw [abs_mul, abs_mul, habs_s, one_mul, abs_of_nonneg (sq_nonneg (adm.N x)),
      Real.sqrt_mul (sq_nonneg (adm.N x)), Real.sqrt_sq (adm.N_pos x hx).le]

/-- Volume density factorization in terms of the slice volume density:
`√|det g(x)| = N(x) * volDensity(sliceMetric (x 0)) (Fin.tail x)`. -/
theorem volDensity_eq {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) :
    adm.toMetricField.volDensity x = adm.N x * (adm.sliceMetric (x 0)).volDensity (Fin.tail x) := by
  rw [adm.adm_volDensity hx]
  unfold MetricField.volDensity
  change adm.N x * Real.sqrt |(adm.h x).det| =
    adm.N x * Real.sqrt |(adm.h (Fin.cons (x 0) (Fin.tail x))).det|
  rw [Fin.cons_self_tail]

/-! ### Lie derivative along the shift and ADM extrinsic curvature -/

/-- The Lie derivative of the spatial metric `h_{ij}` along the shift vector `N^k`:
`(ℒ_{\vec N} h)_{ij} = ∑ k, N^k ∂_{k+1} h_{ij} + ∑ k, h_{kj} ∂_{i+1} N^k + ∑ k, h_{ik} ∂_{j+1} N^k`. -/
noncomputable def lieDerivShift (i j : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  ∑ k : Fin m, adm.shift x k * partialDeriv k.succ (fun y => adm.h y i j) x +
    ∑ k : Fin m, adm.h x k j * partialDeriv i.succ (fun y => adm.shift y k) x +
    ∑ k : Fin m, adm.h x i k * partialDeriv j.succ (fun y => adm.shift y k) x

/-- The ADM extrinsic curvature (second fundamental form):
`K_{ij} = (1 / (2 N)) (∂_0 h_{ij} - ℒ_{\vec N} h_{ij})`. -/
noncomputable def extCurv (i j : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  (1 / (2 * adm.N x)) * (partialDeriv 0 (fun y => adm.h y i j) x - adm.lieDerivShift i j x)

/-- The mixed ADM extrinsic curvature `K^i_j(x) = ∑ k, h^{ik}(x) K_{kj}(x)`. -/
noncomputable def extCurvMixed (i j : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  ∑ k : Fin m, adm.hInv x i k * adm.extCurv k j x

/-- The ADM mean curvature (trace of extrinsic curvature) `K(x) = ∑ i, K^i_i(x)`. -/
noncomputable def meanCurv (x : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i : Fin m, adm.extCurvMixed i i x

/-- The squared norm of the ADM extrinsic curvature `K_{ij} K^{ij} = ∑ i j, K^i_j K^j_i`. -/
noncomputable def extCurvNormSq (x : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, adm.extCurvMixed i j x * adm.extCurvMixed j i x

/-- Symmetry of the Lie derivative of `h` along the shift on `adm.domain`:
`(ℒ_{\vec N} h)_{ij} = (ℒ_{\vec N} h)_{ji}`. -/
theorem lieDerivShift_symm {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) (i j : Fin m) :
    adm.lieDerivShift i j x = adm.lieDerivShift j i x := by
  unfold lieDerivShift
  have h1 :
      ∑ k : Fin m, adm.shift x k * partialDeriv k.succ (fun y => adm.h y i j) x =
        ∑ k : Fin m, adm.shift x k * partialDeriv k.succ (fun y => adm.h y j i) x := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [partialDeriv_congr_on k.succ adm.isOpen_domain hx (fun _ hy => adm.h_symm_apply hy i j)]
  have h2 :
      ∑ k : Fin m, adm.h x k j * partialDeriv i.succ (fun y => adm.shift y k) x =
        ∑ k : Fin m, adm.h x j k * partialDeriv i.succ (fun y => adm.shift y k) x := by
    refine Finset.sum_congr rfl fun k _ => by rw [adm.h_symm_apply hx k j]
  have h3 :
      ∑ k : Fin m, adm.h x i k * partialDeriv j.succ (fun y => adm.shift y k) x =
        ∑ k : Fin m, adm.h x k i * partialDeriv j.succ (fun y => adm.shift y k) x := by
    refine Finset.sum_congr rfl fun k _ => by rw [adm.h_symm_apply hx i k]
  rw [h1, h2, h3]
  ring

/-- Symmetry of the ADM extrinsic curvature `K_{ij}(x) = K_{ji}(x)` on `adm.domain`. -/
theorem extCurv_symm {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) (i j : Fin m) :
    adm.extCurv i j x = adm.extCurv j i x := by
  unfold extCurv
  rw [partialDeriv_congr_on 0 adm.isOpen_domain hx (fun _ hy => adm.h_symm_apply hy i j),
      adm.lieDerivShift_symm hx i j]

/-- Helper: spatial partial derivative of the lowered shift covector on the slice `t = x 0`. -/
private theorem partialDeriv_shiftLower_slice {x : Fin (m + 1) → ℝ}
    (hh : ∀ a b : Fin m, DifferentiableAt ℝ (fun y => adm.h y a b) x)
    (hN : ∀ a : Fin m, DifferentiableAt ℝ (fun y => adm.shift y a) x)
    (a b : Fin m) :
    partialDeriv a (fun y => adm.shiftLower (Fin.cons (x 0) y) b) (Fin.tail x) =
      ∑ l : Fin m,
        (partialDeriv a.succ (fun y => adm.h y b l) x * adm.shift x l +
          adm.h x b l * partialDeriv a.succ (fun y => adm.shift y l) x) := by
  have hcons_diff :
      DifferentiableAt ℝ (fun y : Fin m → ℝ => (Fin.cons (x 0) y : Fin (m + 1) → ℝ)) (Fin.tail x) :=
    ((GaussianNormalMetric.contDiff_cons (m := m) (k := 1) (x 0)).differentiable
      (by simp)).differentiableAt
  have hh_slice : ∀ l : Fin m,
      DifferentiableAt ℝ (fun y => adm.h (Fin.cons (x 0) y) b l) (Fin.tail x) := fun l =>
    (by simpa [Fin.cons_self_tail] using hh b l :
        DifferentiableAt ℝ (fun y => adm.h y b l) (Fin.cons (x 0) (Fin.tail x))).comp
      (Fin.tail x) hcons_diff
  have hN_slice : ∀ l : Fin m,
      DifferentiableAt ℝ (fun y => adm.shift (Fin.cons (x 0) y) l) (Fin.tail x) := fun l =>
    (by simpa [Fin.cons_self_tail] using hN l :
        DifferentiableAt ℝ (fun y => adm.shift y l) (Fin.cons (x 0) (Fin.tail x))).comp
      (Fin.tail x) hcons_diff
  unfold shiftLower
  rw [partialDeriv_sum Finset.univ a (fun l _ => (hh_slice l).fun_mul (hN_slice l))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [partialDeriv_mul a (hh_slice l) (hN_slice l),
      GaussianNormalMetric.partialDeriv_comp_cons_tail a (hh b l),
      GaussianNormalMetric.partialDeriv_comp_cons_tail a (hN l),
      Fin.cons_self_tail]

/-- Killing-operator identity for the Lie derivative of the spatial metric along the shift:
`(ℒ_{\vec N} h)_{ij} = \hat{∇}_i N_j + \hat{∇}_j N_i`,
where `\hat{∇}` is the Levi-Civita covariant derivative of the induced slice metric
`adm.sliceMetric (x 0)` at `Fin.tail x`. -/
theorem lieDerivShift_eq_covDeriv_sum {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain)
    (hh : ∀ a b : Fin m, DifferentiableAt ℝ (fun y => adm.h y a b) x)
    (hN : ∀ a : Fin m, DifferentiableAt ℝ (fun y => adm.shift y a) x)
    (i j : Fin m) :
    adm.lieDerivShift i j x =
      (adm.sliceMetric (x 0)).covDerivCovector
          (fun y => adm.shiftLower (Fin.cons (x 0) y)) i j (Fin.tail x) +
        (adm.sliceMetric (x 0)).covDerivCovector
          (fun y => adm.shiftLower (Fin.cons (x 0) y)) j i (Fin.tail x) := by
  have hx_slice : Fin.tail x ∈ (adm.sliceMetric (x 0)).domain := adm.mem_sliceMetric_domain hx
  unfold MetricField.covDerivCovector
  rw [adm.partialDeriv_shiftLower_slice hh hN i j,
      adm.partialDeriv_shiftLower_slice hh hN j i]
  have hchr :
      ∑ k : Fin m,
          (adm.sliceMetric (x 0)).christoffel k i j (Fin.tail x) *
            adm.shiftLower (Fin.cons (x 0) (Fin.tail x)) k =
        ∑ l : Fin m,
          (adm.sliceMetric (x 0)).christoffelLower l i j (Fin.tail x) * adm.shift x l := by
    rw [Fin.cons_self_tail]
    unfold shiftLower
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    calc
      ∑ k : Fin m,
          (adm.sliceMetric (x 0)).christoffel k i j (Fin.tail x) *
            (adm.h x k l * adm.shift x l)
        = (∑ k : Fin m,
            (adm.sliceMetric (x 0)).val (Fin.tail x) l k *
              (adm.sliceMetric (x 0)).christoffel k i j (Fin.tail x)) * adm.shift x l := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          change (adm.sliceMetric (x 0)).christoffel k i j (Fin.tail x) *
              (adm.h x k l * adm.shift x l) =
            adm.h (Fin.cons (x 0) (Fin.tail x)) l k *
              (adm.sliceMetric (x 0)).christoffel k i j (Fin.tail x) * adm.shift x l
          rw [Fin.cons_self_tail, adm.h_symm_apply hx l k]
          ring
      _ = (adm.sliceMetric (x 0)).christoffelLower l i j (Fin.tail x) * adm.shift x l := by
          rw [(adm.sliceMetric (x 0)).sum_val_mul_christoffel hx_slice l i j]
  have hchr_symm :
      ∑ k : Fin m,
          (adm.sliceMetric (x 0)).christoffel k j i (Fin.tail x) *
            adm.shiftLower (Fin.cons (x 0) (Fin.tail x)) k =
        ∑ k : Fin m,
          (adm.sliceMetric (x 0)).christoffel k i j (Fin.tail x) *
            adm.shiftLower (Fin.cons (x 0) (Fin.tail x)) k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(adm.sliceMetric (x 0)).christoffel_symm hx_slice k j i]
  rw [hchr_symm, hchr]
  have hchrLower : ∀ l : Fin m,
      (adm.sliceMetric (x 0)).christoffelLower l i j (Fin.tail x) =
        (1 / 2 : ℝ) *
          (partialDeriv i.succ (fun y => adm.h y j l) x +
            partialDeriv j.succ (fun y => adm.h y i l) x -
            partialDeriv l.succ (fun y => adm.h y i j) x) := by
    intro l
    unfold MetricField.christoffelLower
    change (1 / 2 : ℝ) *
        (partialDeriv i (fun z => adm.h (Fin.cons (x 0) z) j l) (Fin.tail x) +
          partialDeriv j (fun z => adm.h (Fin.cons (x 0) z) i l) (Fin.tail x) -
          partialDeriv l (fun z => adm.h (Fin.cons (x 0) z) i j) (Fin.tail x)) = _
    rw [GaussianNormalMetric.partialDeriv_comp_cons_tail i (hh j l),
        GaussianNormalMetric.partialDeriv_comp_cons_tail j (hh i l),
        GaussianNormalMetric.partialDeriv_comp_cons_tail l (hh i j)]
  simp_rw [hchrLower]
  unfold lieDerivShift
  have hsym_j :
      ∑ k : Fin m, adm.h x k j * partialDeriv i.succ (fun y => adm.shift y k) x =
        ∑ k : Fin m, adm.h x j k * partialDeriv i.succ (fun y => adm.shift y k) x :=
    Finset.sum_congr rfl fun k _ => by rw [adm.h_symm_apply hx k j]
  rw [hsym_j]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

end ADMMetric

/-! ### Exact recovery of `LapseMetric` at zero shift -/

namespace LapseMetric

variable {m : ℕ} {s : ℝ}

/-- View a `LapseMetric` as an `ADMMetric` with vanishing shift vector `N^i = 0`. -/
def toADMMetric (lm : LapseMetric m s) : ADMMetric m s where
  hs := lm.hs
  domain := lm.domain
  isOpen_domain := lm.isOpen_domain
  N := lm.N
  N_pos := lm.N_pos
  shift := fun _ _ => 0
  h := lm.h
  h_symm := lm.h_symm
  h_det_ne_zero := lm.h_det_ne_zero

/-- The lowered shift covector of `lm.toADMMetric` vanishes identically. -/
@[simp]
theorem toADMMetric_shiftLower (lm : LapseMetric m s) (x : Fin (m + 1) → ℝ) (i : Fin m) :
    lm.toADMMetric.shiftLower x i = 0 := by
  simp [toADMMetric, ADMMetric.shiftLower]

/-- The squared shift norm of `lm.toADMMetric` vanishes identically. -/
@[simp]
theorem toADMMetric_shiftNormSq (lm : LapseMetric m s) (x : Fin (m + 1) → ℝ) :
    lm.toADMMetric.shiftNormSq x = 0 := by
  simp [toADMMetric, ADMMetric.shiftNormSq]

/-- The ambient metric of `lm.toADMMetric` agrees with `lm.toMetricField`. -/
theorem toADMMetric_toMetricField (lm : LapseMetric m s) :
    lm.toADMMetric.toMetricField = lm.toMetricField := by
  cases lm
  simp only [toADMMetric, ADMMetric.toMetricField, LapseMetric.toMetricField]
  congr 1
  funext x
  ext μ ν
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · simp [ADMMetric.admMatrix, ADMMetric.shiftNormSq, ADMMetric.shiftLower]
  · simp [ADMMetric.admMatrix, ADMMetric.shiftLower]
  · simp [ADMMetric.admMatrix, ADMMetric.shiftLower]
  · rfl

/-- The slice metric of `lm.toADMMetric` agrees with `lm.sliceMetric`. -/
theorem toADMMetric_sliceMetric (lm : LapseMetric m s) (t : ℝ) :
    lm.toADMMetric.sliceMetric t = lm.sliceMetric t := rfl

/-- The inverse spatial metric of `lm.toADMMetric` agrees with `lm.hInv`. -/
theorem toADMMetric_hInv (lm : LapseMetric m s) :
    lm.toADMMetric.hInv = lm.hInv := rfl

/-- The Lie derivative of `h` along the zero shift of `lm.toADMMetric` vanishes identically. -/
@[simp]
theorem toADMMetric_lieDerivShift (lm : LapseMetric m s) (i j : Fin m) (x : Fin (m + 1) → ℝ) :
    lm.toADMMetric.lieDerivShift i j x = 0 := by
  simp [toADMMetric, ADMMetric.lieDerivShift, partialDeriv_const]

/-- The extrinsic curvature of `lm.toADMMetric` agrees with `lm.extCurv`. -/
theorem toADMMetric_extCurv (lm : LapseMetric m s) (i j : Fin m) (x : Fin (m + 1) → ℝ) :
    lm.toADMMetric.extCurv i j x = lm.extCurv i j x := by
  simp [toADMMetric, ADMMetric.extCurv, LapseMetric.extCurv, ADMMetric.lieDerivShift,
    partialDeriv_const]

/-- The mixed extrinsic curvature of `lm.toADMMetric` agrees with `lm.extCurvMixed`. -/
theorem toADMMetric_extCurvMixed (lm : LapseMetric m s) (i j : Fin m) (x : Fin (m + 1) → ℝ) :
    lm.toADMMetric.extCurvMixed i j x = lm.extCurvMixed i j x := by
  simp [ADMMetric.extCurvMixed, LapseMetric.extCurvMixed, toADMMetric_hInv, toADMMetric_extCurv]

/-- The mean curvature of `lm.toADMMetric` agrees with `lm.meanCurv`. -/
theorem toADMMetric_meanCurv (lm : LapseMetric m s) (x : Fin (m + 1) → ℝ) :
    lm.toADMMetric.meanCurv x = lm.meanCurv x := by
  simp [ADMMetric.meanCurv, LapseMetric.meanCurv, toADMMetric_extCurvMixed]

/-- The squared norm of extrinsic curvature of `lm.toADMMetric` agrees with `lm.extCurvNormSq`. -/
theorem toADMMetric_extCurvNormSq (lm : LapseMetric m s) (x : Fin (m + 1) → ℝ) :
    lm.toADMMetric.extCurvNormSq x = lm.extCurvNormSq x := by
  simp [ADMMetric.extCurvNormSq, LapseMetric.extCurvNormSq, toADMMetric_extCurvMixed]

end LapseMetric

end PseudoRiemannian
