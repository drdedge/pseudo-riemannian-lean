import PseudoRiemannian.Hypersurface.GaussianNormal
import PseudoRiemannian.Integral.VolumeDivergence

/-!
# Hypersurface coordinates with a general lapse function

This file defines `LapseMetric m s`, representing an `(m + 1)`-dimensional pseudo-Riemannian
metric in hypersurface-orthogonal coordinates with a general positive lapse function
`N(t, x) > 0` and zero shift:

`ds² = s N(t, x)² dt² + h_{ij}(t, x) dx^i dx^j`, where `s² = 1` (`s = -1` for spacelike
hypersurfaces in a Lorentzian spacetime, `s = +1` for Riemannian hypersurfaces).

We define:
* `toMetricField : MetricField (m + 1)` — the ambient `(m + 1)`-dimensional metric.
* `sliceMetric (t : ℝ) : MetricField m` — the induced `m`-dimensional metric on the slice `t`.
* `hInv` — the inverse spatial metric `h^{ij}`.
* `extCurv` — the extrinsic curvature `K_{ij} = (1 / (2 N)) ∂_0 h_{ij}`.
* `extCurvMixed` — the mixed extrinsic curvature `K^i_j = ∑ k, h^{ik} K_{kj}`.
* `meanCurv` — the mean curvature (trace) `K = ∑ i, K^i_i`.
* `extCurvNormSq` — the squared norm `K_{ij} K^{ij} = ∑ i j, K^i_j K^j_i`.

We prove:
* `volDensity_eq`: `√|det g| = N √|det h|`.
* Smoothness transfer from `toMetricField.IsSmooth k` to `N`, `h`, `hInv`, and `sliceMetric t`.
* Exact Christoffel symbol decomposition:
  * `Γ^0_{00} = ∂_0 N / N`, `Γ^0_{0i} = Γ^0_{i0} = ∂_i N / N`,
  * `Γ^i_{00} = -s N ∑ j, h^{ij} ∂_j N`,
  * `Γ^0_{ij} = -(s / N) K_{ij}`,
  * `Γ^i_{0j} = Γ^i_{j0} = N K^i_j`,
  * `Γ^i_{jk} = \hat{Γ}^i_{jk}` (the Christoffel symbols of `sliceMetric (x 0)` at `Fin.tail x`).
* `GaussianNormalMetric.toLapseMetric`: embedding of Gaussian normal coordinates (`N = 1`)
  into `LapseMetric` preserving the ambient metric and extrinsic curvature quantities.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-- A pseudo-Riemannian metric in hypersurface-orthogonal coordinates with a positive lapse
function `N(t, x) > 0` on an open subset of `ℝ^{m+1}`:
`ds² = s N(t, x)² dt² + h_{ij}(t, x) dx^i dx^j` with `s² = 1`. -/
structure LapseMetric (m : ℕ) (s : ℝ) where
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
  /-- The induced spatial metric `h_{ij}(t, x)` on each hypersurface slice. -/
  h : (Fin (m + 1) → ℝ) → Matrix (Fin m) (Fin m) ℝ
  /-- Symmetry of the induced spatial metric on `domain`. -/
  h_symm : ∀ x ∈ domain, (h x).IsSymm
  /-- Non-degeneracy (`det h(x) ≠ 0`) on `domain`. -/
  h_det_ne_zero : ∀ x ∈ domain, (h x).det ≠ 0

namespace LapseMetric

variable {m : ℕ} {s : ℝ} (lm : LapseMetric m s)

/-- The normal metric coefficient `s` is nonzero since `s² = 1`. -/
theorem s_ne_zero (lm : LapseMetric m s) : s ≠ 0 := by
  intro h0
  have h1 := lm.hs
  rw [h0] at h1
  norm_num at h1

/-- `s * s = 1`. -/
theorem s_mul_s (lm : LapseMetric m s) : s * s = 1 := by
  simpa [sq] using lm.hs

/-- The lapse function `lm.N x` is nonzero on `lm.domain`. -/
theorem N_ne_zero {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) : lm.N x ≠ 0 :=
  (lm.N_pos x hx).ne'

/-- The ambient `(m + 1)`-dimensional pseudo-Riemannian metric field with lapse `N` and
spatial metric `h`. -/
def toMetricField : MetricField (m + 1) where
  domain := lm.domain
  isOpen_domain := lm.isOpen_domain
  val := fun x => GaussianNormalMetric.blockMatrix (s * (lm.N x) ^ 2) (lm.h x)
  symm := fun x hx => GaussianNormalMetric.blockMatrix_isSymm (lm.h_symm x hx)
  det_ne_zero := fun x hx => by
    rw [GaussianNormalMetric.det_blockMatrix]
    exact mul_ne_zero (mul_ne_zero lm.s_ne_zero (pow_ne_zero 2 (lm.N_ne_zero hx)))
      (lm.h_det_ne_zero x hx)

/-- The inverse spatial metric `h^{ij}(x) = (h(x))⁻¹`. -/
noncomputable def hInv (x : Fin (m + 1) → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (lm.h x)⁻¹

/-- `g_{00} = s * N²`. -/
@[simp]
theorem toMetricField_val_00 (x : Fin (m + 1) → ℝ) :
    lm.toMetricField.val x 0 0 = s * (lm.N x) ^ 2 := rfl

/-- `g_{0, i+1} = 0`. -/
@[simp]
theorem toMetricField_val_0i (x : Fin (m + 1) → ℝ) (i : Fin m) :
    lm.toMetricField.val x 0 i.succ = 0 := rfl

/-- `g_{i+1, 0} = 0`. -/
@[simp]
theorem toMetricField_val_i0 (x : Fin (m + 1) → ℝ) (i : Fin m) :
    lm.toMetricField.val x i.succ 0 = 0 := rfl

/-- `g_{i+1, j+1} = h_{ij}`. -/
@[simp]
theorem toMetricField_val_ij (x : Fin (m + 1) → ℝ) (i j : Fin m) :
    lm.toMetricField.val x i.succ j.succ = lm.h x i j := rfl

/-- `h_{ij}(x) = h_{ji}(x)` on `lm.domain`. -/
theorem h_symm_apply {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) (i j : Fin m) :
    lm.h x i j = lm.h x j i :=
  (lm.h_symm x hx).apply j i

/-- `IsUnit (lm.h x).det` on `lm.domain`. -/
theorem h_isUnit_det {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) :
    IsUnit (lm.h x).det :=
  isUnit_iff_ne_zero.mpr (lm.h_det_ne_zero x hx)

/-- `h(x) * hInv(x) = 1` on `lm.domain`. -/
theorem h_mul_hInv {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) :
    lm.h x * lm.hInv x = 1 :=
  Matrix.mul_nonsing_inv (lm.h x) (lm.h_isUnit_det hx)

/-- `hInv(x) * h(x) = 1` on `lm.domain`. -/
theorem hInv_mul_h {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) :
    lm.hInv x * lm.h x = 1 :=
  Matrix.nonsing_inv_mul (lm.h x) (lm.h_isUnit_det hx)

/-- Componentwise identity `∑ k, h_{ik} h^{kj} = δ_i^j`. -/
theorem sum_h_mul_hInv {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) (i j : Fin m) :
    ∑ k : Fin m, lm.h x i k * lm.hInv x k j = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (lm.h_mul_hInv hx) i) j
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- Componentwise identity `∑ k, h^{ik} h_{kj} = δ^i_j`. -/
theorem sum_hInv_mul_h {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) (i j : Fin m) :
    ∑ k : Fin m, lm.hInv x i k * lm.h x k j = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (lm.hInv_mul_h hx) i) j
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- Symmetry of the inverse spatial metric `h^{ij}(x) = h^{ji}(x)` on `lm.domain`. -/
theorem hInv_symm_apply {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) (i j : Fin m) :
    lm.hInv x i j = lm.hInv x j i := by
  have hsym : (lm.hInv x).IsSymm := by
    rw [Matrix.IsSymm, hInv, Matrix.transpose_nonsing_inv, (lm.h_symm x hx).eq]
  exact hsym.apply j i

/-- The inverse of the ambient lapse metric is `blockMatrix (s / N²) (lm.hInv x)`. -/
theorem toMetricField_inv_eq {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) :
    lm.toMetricField.inv x =
      GaussianNormalMetric.blockMatrix (s / (lm.N x) ^ 2) (lm.hInv x) := by
  unfold MetricField.inv
  change (GaussianNormalMetric.blockMatrix (s * (lm.N x) ^ 2) (lm.h x))⁻¹ =
    GaussianNormalMetric.blockMatrix (s / (lm.N x) ^ 2) (lm.hInv x)
  refine Matrix.inv_eq_right_inv ?_
  have hN2 : (lm.N x) ^ 2 ≠ 0 := pow_ne_zero 2 (lm.N_ne_zero hx)
  have hmul : s * (lm.N x) ^ 2 * (s / (lm.N x) ^ 2) = 1 := by
    calc
      s * (lm.N x) ^ 2 * (s / (lm.N x) ^ 2)
        = (s * s) * ((lm.N x) ^ 2 / (lm.N x) ^ 2) := by ring
      _ = 1 := by rw [lm.s_mul_s, div_self hN2, mul_one]
  rw [GaussianNormalMetric.blockMatrix_mul, hmul, lm.h_mul_hInv hx,
      GaussianNormalMetric.blockMatrix_one]

/-- `g^{00} = s / N²` on `lm.domain`. -/
theorem toMetricField_inv_00 {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) :
    lm.toMetricField.inv x 0 0 = s / (lm.N x) ^ 2 := by
  rw [lm.toMetricField_inv_eq hx]; rfl

/-- `g^{0, i+1} = 0` on `lm.domain`. -/
theorem toMetricField_inv_0i {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) (i : Fin m) :
    lm.toMetricField.inv x 0 i.succ = 0 := by
  rw [lm.toMetricField_inv_eq hx]; rfl

/-- `g^{i+1, 0} = 0` on `lm.domain`. -/
theorem toMetricField_inv_i0 {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) (i : Fin m) :
    lm.toMetricField.inv x i.succ 0 = 0 := by
  rw [lm.toMetricField_inv_eq hx]; rfl

/-- `g^{i+1, j+1} = h^{ij}` on `lm.domain`. -/
theorem toMetricField_inv_ij {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) (i j : Fin m) :
    lm.toMetricField.inv x i.succ j.succ = lm.hInv x i j := by
  rw [lm.toMetricField_inv_eq hx]; rfl

/-- The induced `m`-dimensional metric on the constant-`t` hypersurface slice
`{y : Fin m → ℝ | Fin.cons t y ∈ lm.domain}`. -/
def sliceMetric (t : ℝ) : MetricField m where
  domain := {y : Fin m → ℝ | (Fin.cons t y : Fin (m + 1) → ℝ) ∈ lm.domain}
  isOpen_domain := lm.isOpen_domain.preimage (GaussianNormalMetric.continuous_cons (m := m) t)
  val := fun y => lm.h (Fin.cons t y)
  symm := fun y hy => lm.h_symm (Fin.cons t y) hy
  det_ne_zero := fun y hy => lm.h_det_ne_zero (Fin.cons t y) hy

/-- If `x ∈ lm.domain`, then `Fin.tail x ∈ (lm.sliceMetric (x 0)).domain`. -/
theorem mem_sliceMetric_domain {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) :
    Fin.tail x ∈ (lm.sliceMetric (x 0)).domain := by
  change Fin.cons (x 0) (Fin.tail x) ∈ lm.domain
  simpa [Fin.cons_self_tail] using hx

/-- The inverse of `sliceMetric t` at `y` is `lm.hInv (Fin.cons t y)`. -/
theorem sliceMetric_inv_eq (t : ℝ) (y : Fin m → ℝ) :
    (lm.sliceMetric t).inv y = lm.hInv (Fin.cons t y) := rfl

/-- The ambient volume density factors as `√|det g| = N √|det h|` on `lm.domain`. -/
theorem volDensity_eq {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) :
    lm.toMetricField.volDensity x = lm.N x * (lm.sliceMetric (x 0)).volDensity (Fin.tail x) := by
  unfold MetricField.volDensity
  change Real.sqrt |(GaussianNormalMetric.blockMatrix (s * (lm.N x) ^ 2) (lm.h x)).det| =
    lm.N x * Real.sqrt |(lm.h (Fin.cons (x 0) (Fin.tail x))).det|
  rw [GaussianNormalMetric.det_blockMatrix, Fin.cons_self_tail]
  have habs_s : |s| = 1 := by
    have h1 : |s| ^ 2 = 1 := by rw [sq_abs, lm.hs]
    nlinarith [abs_nonneg s]
  rw [abs_mul, abs_mul, habs_s, one_mul, abs_of_nonneg (sq_nonneg (lm.N x)),
      Real.sqrt_mul (sq_nonneg (lm.N x)), Real.sqrt_sq (lm.N_pos x hx).le]

/-! ### Smoothness transfer -/

/-- If the ambient metric `lm.toMetricField` is `C^k`, then the lapse `lm.N` is `C^k` on
`lm.domain`. -/
theorem contDiffOn_N {k : WithTop ℕ∞} (hg : lm.toMetricField.IsSmooth k) :
    ContDiffOn ℝ k lm.N lm.domain := by
  have hg00 : ContDiffOn ℝ k (fun x => s * (lm.N x) ^ 2) lm.domain := hg 0 0
  have hNsq : ContDiffOn ℝ k (fun x => (lm.N x) ^ 2) lm.domain := by
    have hmul : ContDiffOn ℝ k (fun x => s * (s * (lm.N x) ^ 2)) lm.domain :=
      contDiffOn_const.mul hg00
    refine hmul.congr fun x _ => ?_
    calc
      (lm.N x) ^ 2 = (s * s) * (lm.N x) ^ 2 := by rw [lm.s_mul_s, one_mul]
      _ = s * (s * (lm.N x) ^ 2) := by ring
  intro x hx
  have hNsq_at : ContDiffAt ℝ k (fun y => (lm.N y) ^ 2) x :=
    hNsq.contDiffAt (lm.isOpen_domain.mem_nhds hx)
  have hsqrt_at : ContDiffAt ℝ k (fun y => Real.sqrt ((lm.N y) ^ 2)) x :=
    hNsq_at.sqrt (pow_ne_zero 2 (lm.N_ne_zero hx))
  have hcongr : lm.N =ᶠ[nhds x] fun y => Real.sqrt ((lm.N y) ^ 2) := by
    filter_upwards [lm.isOpen_domain.mem_nhds hx] with y hy
    exact (Real.sqrt_sq (lm.N_pos y hy).le).symm
  exact (hsqrt_at.congr_of_eventuallyEq hcongr).contDiffWithinAt

/-- If the ambient metric `lm.toMetricField` is `C^k` with `1 ≤ k`, then `lm.N` is differentiable
at every `x ∈ lm.domain`. -/
theorem differentiableAt_N {k : WithTop ℕ∞} {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hk : 1 ≤ k) (hg : lm.toMetricField.IsSmooth k) :
    DifferentiableAt ℝ lm.N x :=
  differentiableAt_of_contDiffOn lm.isOpen_domain hx hk (lm.contDiffOn_N hg)

/-- If the ambient metric `lm.toMetricField` is `C^k`, then `lm.h · i j` is `C^k` on `lm.domain`. -/
theorem contDiffOn_h {k : WithTop ℕ∞} (hg : lm.toMetricField.IsSmooth k) (i j : Fin m) :
    ContDiffOn ℝ k (fun x => lm.h x i j) lm.domain :=
  hg i.succ j.succ

/-- If the ambient metric `lm.toMetricField` is `C^k`, then `lm.hInv · i j` is `C^k` on
`lm.domain`. -/
theorem contDiffOn_hInv {k : WithTop ℕ∞} (hg : lm.toMetricField.IsSmooth k) (i j : Fin m) :
    ContDiffOn ℝ k (fun x => lm.hInv x i j) lm.domain :=
  (lm.toMetricField.contDiffOn_inv hg i.succ j.succ).congr
    fun _ hx => (lm.toMetricField_inv_ij hx i j).symm

/-- If the ambient metric `lm.toMetricField` is `C^k`, then `lm.sliceMetric t` is `C^k`. -/
theorem sliceMetric_isSmooth {k : WithTop ℕ∞} (hg : lm.toMetricField.IsSmooth k) (t : ℝ) :
    (lm.sliceMetric t).IsSmooth k := by
  intro i j
  exact (lm.contDiffOn_h hg i j).comp
    (GaussianNormalMetric.contDiff_cons t).contDiffOn (fun _ hy => hy)

/-! ### Extrinsic curvature -/

/-- The extrinsic curvature (second fundamental form) `K_{ij}(x) = (1 / (2 N(x))) ∂_0 h_{ij}(x)`. -/
noncomputable def extCurv (i j : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  (1 / (2 * lm.N x)) * partialDeriv 0 (fun y => lm.h y i j) x

/-- The mixed extrinsic curvature `K^i_j(x) = ∑ k, h^{ik}(x) K_{kj}(x)`. -/
noncomputable def extCurvMixed (i j : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  ∑ k : Fin m, lm.hInv x i k * lm.extCurv k j x

/-- The mean curvature (trace of extrinsic curvature) `K(x) = ∑ i, K^i_i(x)`. -/
noncomputable def meanCurv (x : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i : Fin m, lm.extCurvMixed i i x

/-- The squared norm of the extrinsic curvature `K_{ij} K^{ij} = ∑ i j, K^i_j K^j_i`. -/
noncomputable def extCurvNormSq (x : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, lm.extCurvMixed i j x * lm.extCurvMixed j i x

/-- Symmetry of the extrinsic curvature `K_{ij}(x) = K_{ji}(x)` on `lm.domain`. -/
theorem extCurv_symm {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) (i j : Fin m) :
    lm.extCurv i j x = lm.extCurv j i x := by
  unfold extCurv
  congr 1
  exact partialDeriv_congr_on 0 lm.isOpen_domain hx (fun _ hy => lm.h_symm_apply hy i j)

/-- Lowering the upper index of `K^i_j` recovers `K_{ij}`:
`∑ k, h_{ik} K^k_j = K_{ij}` on `lm.domain`. -/
theorem sum_h_mul_extCurvMixed {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) (i j : Fin m) :
    ∑ k : Fin m, lm.h x i k * lm.extCurvMixed k j x = lm.extCurv i j x := by
  unfold extCurvMixed
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    ∑ l : Fin m, ∑ k : Fin m, lm.h x i k * (lm.hInv x k l * lm.extCurv l j x)
      = ∑ l : Fin m, (∑ k : Fin m, lm.h x i k * lm.hInv x k l) * lm.extCurv l j x := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ l : Fin m, (if i = l then (1 : ℝ) else 0) * lm.extCurv l j x := by
        refine Finset.sum_congr rfl fun l _ => by rw [lm.sum_h_mul_hInv hx i l]
    _ = lm.extCurv i j x := by simp

/-- `meanCurv x = ∑ i j, h^{ij} K_{ji}`. -/
theorem meanCurv_eq_sum_hInv_extCurv (x : Fin (m + 1) → ℝ) :
    lm.meanCurv x = ∑ i : Fin m, ∑ j : Fin m, lm.hInv x i j * lm.extCurv j i x := rfl

/-- If `lm.toMetricField` is `C^{k+1}`, then `extCurv i j` is `C^k` on `lm.domain`. -/
theorem contDiffOn_extCurv {k : WithTop ℕ∞} (hg : lm.toMetricField.IsSmooth (k + 1))
    (i j : Fin m) :
    ContDiffOn ℝ k (lm.extCurv i j) lm.domain := by
  have hg_k : lm.toMetricField.IsSmooth k := fun a b => (hg a b).of_le le_self_add
  have hinv : ContDiffOn ℝ k (fun x => 1 / (2 * lm.N x)) lm.domain :=
    contDiffOn_const.div (contDiffOn_const.mul (lm.contDiffOn_N hg_k))
      (fun x hx => mul_ne_zero two_ne_zero (lm.N_ne_zero hx))
  exact hinv.mul (contDiffOn_partialDeriv 0 lm.isOpen_domain (lm.contDiffOn_h hg i j))

/-- If `lm.toMetricField` is `C^{k+1}`, then `extCurvMixed i j` is `C^k` on `lm.domain`. -/
theorem contDiffOn_extCurvMixed {k : WithTop ℕ∞} (hg : lm.toMetricField.IsSmooth (k + 1))
    (i j : Fin m) :
    ContDiffOn ℝ k (lm.extCurvMixed i j) lm.domain := by
  have hg_k : lm.toMetricField.IsSmooth k := fun a b => (hg a b).of_le le_self_add
  unfold extCurvMixed
  exact ContDiffOn.sum fun l _ => (lm.contDiffOn_hInv hg_k i l).mul (lm.contDiffOn_extCurv hg l j)

/-- If `lm.toMetricField` is `C^{k+1}`, then `meanCurv` is `C^k` on `lm.domain`. -/
theorem contDiffOn_meanCurv {k : WithTop ℕ∞} (hg : lm.toMetricField.IsSmooth (k + 1)) :
    ContDiffOn ℝ k lm.meanCurv lm.domain :=
  ContDiffOn.sum fun i _ => lm.contDiffOn_extCurvMixed hg i i

/-- If `lm.toMetricField` is `C^2`, then `extCurv i j` is differentiable at every `x ∈ lm.domain`. -/
theorem differentiableAt_extCurv {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 2) (i j : Fin m) :
    DifferentiableAt ℝ (lm.extCurv i j) x := by
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  exact differentiableAt_of_contDiffOn lm.isOpen_domain hx le_rfl
    (lm.contDiffOn_extCurv (k := 1) (h11.symm ▸ hg) i j)

/-- If `lm.toMetricField` is `C^2`, then `extCurvMixed i j` is differentiable at every
`x ∈ lm.domain`. -/
theorem differentiableAt_extCurvMixed {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 2) (i j : Fin m) :
    DifferentiableAt ℝ (lm.extCurvMixed i j) x := by
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  exact differentiableAt_of_contDiffOn lm.isOpen_domain hx le_rfl
    (lm.contDiffOn_extCurvMixed (k := 1) (h11.symm ▸ hg) i j)

/-- If `lm.toMetricField` is `C^2`, then `meanCurv` is differentiable at every `x ∈ lm.domain`. -/
theorem differentiableAt_meanCurv {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 2) :
    DifferentiableAt ℝ lm.meanCurv x := by
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  exact differentiableAt_of_contDiffOn lm.isOpen_domain hx le_rfl
    (lm.contDiffOn_meanCurv (k := 1) (h11.symm ▸ hg))

/-! ### Christoffel symbol decomposition with a general lapse -/

/-- Helper: `∂_α (s * N²) = 2 * s * N * ∂_α N` when `lm.toMetricField` is `C^1`. -/
private theorem partialDeriv_g00 {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 1) (α : Fin (m + 1)) :
    partialDeriv α (fun y => s * (lm.N y) ^ 2) x = 2 * s * lm.N x * partialDeriv α lm.N x := by
  have hN : DifferentiableAt ℝ lm.N x := lm.differentiableAt_N hx le_rfl hg
  have hsq : (fun y => s * (lm.N y) ^ 2) = fun y => s * (lm.N y * lm.N y) := by
    ext y; ring
  rw [hsq, partialDeriv_const_mul α s (hN.fun_mul hN), partialDeriv_mul α hN hN]
  ring

/-- `Γ_{0, 00} = s * N * ∂_0 N` on `lm.domain` (requires `C^1` ambient metric). -/
theorem christoffelLower_000 {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 1) :
    lm.toMetricField.christoffelLower 0 0 0 x = s * lm.N x * partialDeriv 0 lm.N x := by
  unfold MetricField.christoffelLower
  simp only [toMetricField_val_00]
  rw [lm.partialDeriv_g00 hx hg 0]
  ring

/-- `Γ_{0, 0, i+1} = s * N * ∂_{i+1} N` on `lm.domain` (requires `C^1` ambient metric). -/
theorem christoffelLower_00i {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 1) (i : Fin m) :
    lm.toMetricField.christoffelLower 0 0 i.succ x = s * lm.N x * partialDeriv i.succ lm.N x := by
  unfold MetricField.christoffelLower
  simp only [toMetricField_val_00, toMetricField_val_0i, toMetricField_val_i0,
    partialDeriv_const, zero_add, sub_zero]
  rw [lm.partialDeriv_g00 hx hg i.succ]
  ring

/-- `Γ_{0, i+1, 0} = s * N * ∂_{i+1} N` on `lm.domain` (requires `C^1` ambient metric). -/
theorem christoffelLower_0i0 {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 1) (i : Fin m) :
    lm.toMetricField.christoffelLower 0 i.succ 0 x = s * lm.N x * partialDeriv i.succ lm.N x := by
  rw [lm.toMetricField.christoffelLower_symm hx 0 i.succ 0]
  exact lm.christoffelLower_00i hx hg i

/-- `Γ_{i+1, 00} = -s * N * ∂_{i+1} N` on `lm.domain` (requires `C^1` ambient metric). -/
theorem christoffelLower_i00 {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 1) (i : Fin m) :
    lm.toMetricField.christoffelLower i.succ 0 0 x =
      -s * lm.N x * partialDeriv i.succ lm.N x := by
  unfold MetricField.christoffelLower
  simp only [toMetricField_val_00, toMetricField_val_0i, partialDeriv_const, add_zero, zero_sub]
  rw [lm.partialDeriv_g00 hx hg i.succ]
  ring

/-- `Γ_{0, i+1, j+1} = -N * K_{ij}` on `lm.domain`. -/
theorem christoffelLower_0ij {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) (i j : Fin m) :
    lm.toMetricField.christoffelLower 0 i.succ j.succ x = -lm.N x * lm.extCurv i j x := by
  have hN : lm.N x ≠ 0 := lm.N_ne_zero hx
  unfold MetricField.christoffelLower extCurv
  simp only [toMetricField_val_i0, toMetricField_val_ij, partialDeriv_const, add_zero, zero_sub]
  field_simp [hN]

/-- `Γ_{k+1, 0, j+1} = N * K_{kj}` on `lm.domain`. -/
theorem christoffelLower_k0j {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) (k j : Fin m) :
    lm.toMetricField.christoffelLower k.succ 0 j.succ x = lm.N x * lm.extCurv k j x := by
  have hN : lm.N x ≠ 0 := lm.N_ne_zero hx
  unfold MetricField.christoffelLower extCurv
  simp only [toMetricField_val_ij, toMetricField_val_0i, partialDeriv_const, add_zero, sub_zero]
  rw [partialDeriv_congr_on 0 lm.isOpen_domain hx (fun _ hy => lm.h_symm_apply hy j k)]
  field_simp [hN]

/-- `Γ_{k+1, j+1, 0} = N * K_{kj}` on `lm.domain`. -/
theorem christoffelLower_kj0 {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) (k j : Fin m) :
    lm.toMetricField.christoffelLower k.succ j.succ 0 x = lm.N x * lm.extCurv k j x := by
  rw [lm.toMetricField.christoffelLower_symm hx k.succ j.succ 0]
  exact lm.christoffelLower_k0j hx k j

/-- `Γ_{k+1, i+1, j+1}` equals the slice Christoffel symbol of the first kind `\hat{Γ}_{k, ij}`
at `Fin.tail x` (requires `C^1` ambient metric). -/
theorem christoffelLower_kij {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 1) (k i j : Fin m) :
    lm.toMetricField.christoffelLower k.succ i.succ j.succ x =
      (lm.sliceMetric (x 0)).christoffelLower k i j (Fin.tail x) := by
  have hd : ∀ a b : Fin m, DifferentiableAt ℝ (fun y => lm.h y a b) x :=
    fun a b => differentiableAt_of_contDiffOn lm.isOpen_domain hx le_rfl (lm.contDiffOn_h hg a b)
  unfold MetricField.christoffelLower
  simp only [toMetricField_val_ij]
  change (1 / 2 : ℝ) * (partialDeriv i.succ (fun y => lm.h y j k) x +
      partialDeriv j.succ (fun y => lm.h y i k) x -
      partialDeriv k.succ (fun y => lm.h y i j) x) =
    (1 / 2 : ℝ) * (partialDeriv i (fun z => lm.h (Fin.cons (x 0) z) j k) (Fin.tail x) +
      partialDeriv j (fun z => lm.h (Fin.cons (x 0) z) i k) (Fin.tail x) -
      partialDeriv k (fun z => lm.h (Fin.cons (x 0) z) i j) (Fin.tail x))
  rw [GaussianNormalMetric.partialDeriv_comp_cons_tail i (hd j k),
      GaussianNormalMetric.partialDeriv_comp_cons_tail j (hd i k),
      GaussianNormalMetric.partialDeriv_comp_cons_tail k (hd i j)]

/-- `Γ^0_{00} = ∂_0 N / N` on `lm.domain` (requires `C^1` ambient metric). -/
theorem christoffel_000 {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 1) :
    lm.toMetricField.christoffel 0 0 0 x = partialDeriv 0 lm.N x / lm.N x := by
  have hN : lm.N x ≠ 0 := lm.N_ne_zero hx
  unfold MetricField.christoffel
  rw [Fin.sum_univ_succ]
  simp only [lm.toMetricField_inv_00 hx, lm.toMetricField_inv_0i hx, zero_mul,
    Finset.sum_const_zero, add_zero, lm.christoffelLower_000 hx hg]
  calc
    s / (lm.N x) ^ 2 * (s * lm.N x * partialDeriv 0 lm.N x)
      = (s * s) * (partialDeriv 0 lm.N x / lm.N x) := by field_simp [hN]
    _ = partialDeriv 0 lm.N x / lm.N x := by rw [lm.s_mul_s, one_mul]

/-- `Γ^0_{0, i+1} = ∂_{i+1} N / N` on `lm.domain` (requires `C^1` ambient metric). -/
theorem christoffel_00i {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 1) (i : Fin m) :
    lm.toMetricField.christoffel 0 0 i.succ x = partialDeriv i.succ lm.N x / lm.N x := by
  have hN : lm.N x ≠ 0 := lm.N_ne_zero hx
  unfold MetricField.christoffel
  rw [Fin.sum_univ_succ]
  simp only [lm.toMetricField_inv_00 hx, lm.toMetricField_inv_0i hx, zero_mul,
    Finset.sum_const_zero, add_zero, lm.christoffelLower_00i hx hg i]
  calc
    s / (lm.N x) ^ 2 * (s * lm.N x * partialDeriv i.succ lm.N x)
      = (s * s) * (partialDeriv i.succ lm.N x / lm.N x) := by field_simp [hN]
    _ = partialDeriv i.succ lm.N x / lm.N x := by rw [lm.s_mul_s, one_mul]

/-- `Γ^0_{i+1, 0} = ∂_{i+1} N / N` on `lm.domain` (requires `C^1` ambient metric). -/
theorem christoffel_0i0 {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 1) (i : Fin m) :
    lm.toMetricField.christoffel 0 i.succ 0 x = partialDeriv i.succ lm.N x / lm.N x := by
  rw [lm.toMetricField.christoffel_symm hx 0 i.succ 0]
  exact lm.christoffel_00i hx hg i

/-- `Γ^{i+1}_{00} = -s * N * ∑ j, h^{ij} ∂_{j+1} N` on `lm.domain`
(requires `C^1` ambient metric). -/
theorem christoffel_i00 {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 1) (i : Fin m) :
    lm.toMetricField.christoffel i.succ 0 0 x =
      -s * lm.N x * ∑ j : Fin m, lm.hInv x i j * partialDeriv j.succ lm.N x := by
  unfold MetricField.christoffel
  rw [Fin.sum_univ_succ, lm.toMetricField_inv_i0 hx, zero_mul, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lm.toMetricField_inv_ij hx i j, lm.christoffelLower_i00 hx hg j]
  ring

/-- `Γ^0_{i+1, j+1} = -(s / N) * K_{ij}` on `lm.domain`. -/
theorem christoffel_0ij {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) (i j : Fin m) :
    lm.toMetricField.christoffel 0 i.succ j.succ x = -(s / lm.N x) * lm.extCurv i j x := by
  have hN : lm.N x ≠ 0 := lm.N_ne_zero hx
  unfold MetricField.christoffel
  rw [Fin.sum_univ_succ]
  simp only [lm.toMetricField_inv_00 hx, lm.toMetricField_inv_0i hx, zero_mul,
    Finset.sum_const_zero, add_zero, lm.christoffelLower_0ij hx i j]
  field_simp [hN]

/-- `Γ^{i+1}_{0, j+1} = N * K^i_j` on `lm.domain`. -/
theorem christoffel_i0j {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) (i j : Fin m) :
    lm.toMetricField.christoffel i.succ 0 j.succ x = lm.N x * lm.extCurvMixed i j x := by
  unfold MetricField.christoffel extCurvMixed
  rw [Fin.sum_univ_succ, lm.toMetricField_inv_i0 hx, zero_mul, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lm.toMetricField_inv_ij hx i k, lm.christoffelLower_k0j hx k j]
  ring

/-- `Γ^{i+1}_{j+1, 0} = N * K^i_j` on `lm.domain`. -/
theorem christoffel_ij0 {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) (i j : Fin m) :
    lm.toMetricField.christoffel i.succ j.succ 0 x = lm.N x * lm.extCurvMixed i j x := by
  rw [lm.toMetricField.christoffel_symm hx i.succ j.succ 0]
  exact lm.christoffel_i0j hx i j

/-- `Γ^{i+1}_{j+1, k+1} = \hat{Γ}^i_{jk}` (Christoffel symbol of the induced slice metric
`lm.sliceMetric (x 0)` at `Fin.tail x`), requiring `C^1` ambient metric. -/
theorem christoffel_ijk {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 1) (i j k : Fin m) :
    lm.toMetricField.christoffel i.succ j.succ k.succ x =
      (lm.sliceMetric (x 0)).christoffel i j k (Fin.tail x) := by
  unfold MetricField.christoffel
  rw [Fin.sum_univ_succ, lm.toMetricField_inv_i0 hx, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [lm.toMetricField_inv_ij hx i l, lm.christoffelLower_kij hx hg l j k,
      lm.sliceMetric_inv_eq (x 0) (Fin.tail x), Fin.cons_self_tail]

end LapseMetric

namespace GaussianNormalMetric

variable {m : ℕ} {s : ℝ}

/-- View a `GaussianNormalMetric` as a `LapseMetric` with constant unit lapse `N = 1`. -/
def toLapseMetric (gn : GaussianNormalMetric m s) : LapseMetric m s where
  hs := gn.hs
  domain := gn.domain
  isOpen_domain := gn.isOpen_domain
  N := fun _ => 1
  N_pos := fun _ _ => zero_lt_one
  h := gn.h
  h_symm := gn.h_symm
  h_det_ne_zero := gn.h_det_ne_zero

/-- The ambient metric of `gn.toLapseMetric` agrees with `gn.toMetricField`. -/
theorem toLapseMetric_toMetricField (gn : GaussianNormalMetric m s) :
    gn.toLapseMetric.toMetricField = gn.toMetricField := by
  simp only [toLapseMetric, LapseMetric.toMetricField, GaussianNormalMetric.toMetricField,
    one_pow, mul_one]

/-- The slice metric of `gn.toLapseMetric` agrees with `gn.sliceMetric`. -/
theorem toLapseMetric_sliceMetric (gn : GaussianNormalMetric m s) (t : ℝ) :
    gn.toLapseMetric.sliceMetric t = gn.sliceMetric t := rfl

/-- The inverse spatial metric of `gn.toLapseMetric` agrees with `gn.hInv`. -/
theorem toLapseMetric_hInv (gn : GaussianNormalMetric m s) :
    gn.toLapseMetric.hInv = gn.hInv := rfl

/-- The extrinsic curvature of `gn.toLapseMetric` agrees with `gn.extCurv`. -/
theorem toLapseMetric_extCurv (gn : GaussianNormalMetric m s) :
    gn.toLapseMetric.extCurv = gn.extCurv := by
  ext i j x
  simp [toLapseMetric, LapseMetric.extCurv, GaussianNormalMetric.extCurv]

/-- The mixed extrinsic curvature of `gn.toLapseMetric` agrees with `gn.extCurvMixed`. -/
theorem toLapseMetric_extCurvMixed (gn : GaussianNormalMetric m s) :
    gn.toLapseMetric.extCurvMixed = gn.extCurvMixed := by
  ext i j x
  simp [LapseMetric.extCurvMixed, GaussianNormalMetric.extCurvMixed,
    toLapseMetric_hInv, toLapseMetric_extCurv]

/-- The mean curvature of `gn.toLapseMetric` agrees with `gn.meanCurv`. -/
theorem toLapseMetric_meanCurv (gn : GaussianNormalMetric m s) :
    gn.toLapseMetric.meanCurv = gn.meanCurv := by
  ext x
  simp [LapseMetric.meanCurv, GaussianNormalMetric.meanCurv, toLapseMetric_extCurvMixed]

/-- The squared norm of extrinsic curvature of `gn.toLapseMetric` agrees with
`gn.extCurvNormSq`. -/
theorem toLapseMetric_extCurvNormSq (gn : GaussianNormalMetric m s) :
    gn.toLapseMetric.extCurvNormSq = gn.extCurvNormSq := by
  ext x
  simp [LapseMetric.extCurvNormSq, GaussianNormalMetric.extCurvNormSq, toLapseMetric_extCurvMixed]

end GaussianNormalMetric

end PseudoRiemannian
