import PseudoRiemannian.Basic.RicciEinstein

/-!
# Gaussian normal coordinates for hypersurfaces

This file defines `GaussianNormalMetric m s`, representing an `(m + 1)`-dimensional
pseudo-Riemannian metric in Gaussian normal (synchronous) coordinates adapted to a
family of `m`-dimensional hypersurfaces `{t = const}`:

`ds² = s dt² + h_{ij}(t, x) dx^i dx^j`, where `s² = 1` (`s = -1` for spacelike hypersurfaces
in a Lorentzian spacetime, `s = +1` for Riemannian hypersurfaces).

We define:
* `toMetricField : MetricField (m + 1)` — the ambient `(m + 1)`-dimensional metric.
* `sliceMetric (t : ℝ) : MetricField m` — the induced `m`-dimensional metric on the slice `t`.
* `hInv` — the inverse spatial metric `h^{ij}`.
* `extCurv` — the extrinsic curvature (second fundamental form) `K_{ij} = ½ ∂_0 h_{ij}`.
* `extCurvMixed` — the mixed extrinsic curvature `K^i_j = ∑ k, h^{ik} K_{kj}`.
* `meanCurv` — the mean curvature (trace) `K = ∑ i, K^i_i`.
* `extCurvNormSq` — the squared norm `K_{ij} K^{ij} = ∑ i j, K^i_j K^j_i`.

We prove the exact Christoffel symbol decomposition in Gaussian normal coordinates:
* `Γ^0_{00} = 0`, `Γ^0_{0i} = 0`, `Γ^0_{i0} = 0`, `Γ^i_{00} = 0`,
* `Γ^0_{ij} = -s K_{ij}`,
* `Γ^i_{0j} = Γ^i_{j0} = K^i_j`,
* `Γ^i_{jk} = \hat{Γ}^i_{jk}` (the Christoffel symbols of `sliceMetric (x 0)` at `Fin.tail x`).
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-- A pseudo-Riemannian metric in Gaussian normal (synchronous) coordinates on an open subset
of `ℝ^{m+1}`: `ds² = s dt² + h_{ij}(t, x) dx^i dx^j` with `s² = 1`. -/
structure GaussianNormalMetric (m : ℕ) (s : ℝ) where
  /-- Normalization of the normal component: `s² = 1` (`s = -1` Lorentzian, `s = +1` Riemannian). -/
  hs : s ^ 2 = 1
  /-- The open coordinate domain in `ℝ^{m+1}`. -/
  domain : Set (Fin (m + 1) → ℝ)
  /-- Openness of the coordinate domain. -/
  isOpen_domain : IsOpen domain
  /-- The induced spatial metric `h_{ij}(t, x)` on each hypersurface slice. -/
  h : (Fin (m + 1) → ℝ) → Matrix (Fin m) (Fin m) ℝ
  /-- Symmetry of the induced spatial metric on `domain`. -/
  h_symm : ∀ x ∈ domain, (h x).IsSymm
  /-- Non-degeneracy (`det h(x) ≠ 0`) on `domain`. -/
  h_det_ne_zero : ∀ x ∈ domain, (h x).det ≠ 0

namespace GaussianNormalMetric

variable {m : ℕ} {s : ℝ} (gn : GaussianNormalMetric m s)

/-- Helper block-diagonal matrix `diag(s, A)` of size `(m + 1) × (m + 1)`. -/
def blockMatrix (s : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun μ ν =>
    Fin.cases (Fin.cases s (fun _ => 0) ν)
      (fun i => Fin.cases 0 (fun j => A i j) ν) μ

/-- Top-left entry of `blockMatrix s A` is `s`. -/
@[simp]
theorem blockMatrix_00 (s : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    blockMatrix s A 0 0 = s := rfl

/-- Top-right entries of `blockMatrix s A` are `0`. -/
@[simp]
theorem blockMatrix_0i (s : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    blockMatrix s A 0 i.succ = 0 := rfl

/-- Bottom-left entries of `blockMatrix s A` are `0`. -/
@[simp]
theorem blockMatrix_i0 (s : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    blockMatrix s A i.succ 0 = 0 := rfl

/-- Bottom-right block of `blockMatrix s A` is `A`. -/
@[simp]
theorem blockMatrix_ij (s : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    blockMatrix s A i.succ j.succ = A i j := rfl

/-- `blockMatrix s A` is symmetric whenever `A` is symmetric. -/
theorem blockMatrix_isSymm {s : ℝ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) :
    (blockMatrix s A).IsSymm := by
  ext μ ν
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · simp
  · simp
  · simp
  · simpa using hA.apply i j

/-- Determinant of the block-diagonal matrix `blockMatrix s A` is `s * A.det`. -/
theorem det_blockMatrix (s : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    (blockMatrix s A).det = s * A.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hsub : (blockMatrix s A).submatrix Fin.succ Fin.succ = A := by
    ext i j; rfl
  simp [hsub]

/-- Product of two block-diagonal matrices. -/
theorem blockMatrix_mul (s₁ s₂ : ℝ) (A B : Matrix (Fin m) (Fin m) ℝ) :
    blockMatrix s₁ A * blockMatrix s₂ B = blockMatrix (s₁ * s₂) (A * B) := by
  ext μ ν
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · simp
  · simp
  · simp
  · simp [Matrix.mul_apply]

/-- `blockMatrix 1 1 = 1`. -/
theorem blockMatrix_one :
    blockMatrix (m := m) 1 (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  ext μ ν
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · simp
  · simp [Ne.symm (Fin.succ_ne_zero j)]
  · simp
  · simp [Matrix.one_apply]

/-- The normal metric coefficient `s` is nonzero since `s² = 1`. -/
theorem s_ne_zero (gn : GaussianNormalMetric m s) : s ≠ 0 := by
  intro h0
  have h1 := gn.hs
  rw [h0] at h1
  norm_num at h1

/-- `s * s = 1`. -/
theorem s_mul_s (gn : GaussianNormalMetric m s) : s * s = 1 := by
  simpa [sq] using gn.hs

/-- The ambient `(m + 1)`-dimensional pseudo-Riemannian metric field in Gaussian normal
coordinates. -/
def toMetricField : MetricField (m + 1) where
  domain := gn.domain
  isOpen_domain := gn.isOpen_domain
  val := fun x => blockMatrix s (gn.h x)
  symm := fun x hx => blockMatrix_isSymm (gn.h_symm x hx)
  det_ne_zero := fun x hx => by
    rw [det_blockMatrix]
    exact mul_ne_zero gn.s_ne_zero (gn.h_det_ne_zero x hx)

/-- The inverse spatial metric `h^{ij}(x) = (h(x))⁻¹`. -/
noncomputable def hInv (x : Fin (m + 1) → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (gn.h x)⁻¹

/-- `g_{00} = s`. -/
@[simp]
theorem toMetricField_val_00 (x : Fin (m + 1) → ℝ) :
    gn.toMetricField.val x 0 0 = s := rfl

/-- `g_{0, i+1} = 0`. -/
@[simp]
theorem toMetricField_val_0i (x : Fin (m + 1) → ℝ) (i : Fin m) :
    gn.toMetricField.val x 0 i.succ = 0 := rfl

/-- `g_{i+1, 0} = 0`. -/
@[simp]
theorem toMetricField_val_i0 (x : Fin (m + 1) → ℝ) (i : Fin m) :
    gn.toMetricField.val x i.succ 0 = 0 := rfl

/-- `g_{i+1, j+1} = h_{ij}`. -/
@[simp]
theorem toMetricField_val_ij (x : Fin (m + 1) → ℝ) (i j : Fin m) :
    gn.toMetricField.val x i.succ j.succ = gn.h x i j := rfl

/-- `h_{ij}(x) = h_{ji}(x)` on `gn.domain`. -/
theorem h_symm_apply {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (i j : Fin m) :
    gn.h x i j = gn.h x j i :=
  (gn.h_symm x hx).apply j i

/-- `IsUnit (gn.h x).det` on `gn.domain`. -/
theorem h_isUnit_det {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) :
    IsUnit (gn.h x).det :=
  isUnit_iff_ne_zero.mpr (gn.h_det_ne_zero x hx)

/-- `h(x) * hInv(x) = 1` on `gn.domain`. -/
theorem h_mul_hInv {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) :
    gn.h x * gn.hInv x = 1 :=
  Matrix.mul_nonsing_inv (gn.h x) (gn.h_isUnit_det hx)

/-- `hInv(x) * h(x) = 1` on `gn.domain`. -/
theorem hInv_mul_h {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) :
    gn.hInv x * gn.h x = 1 :=
  Matrix.nonsing_inv_mul (gn.h x) (gn.h_isUnit_det hx)

/-- Componentwise identity `∑ k, h_{ik} h^{kj} = δ_i^j`. -/
theorem sum_h_mul_hInv {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (i j : Fin m) :
    ∑ k : Fin m, gn.h x i k * gn.hInv x k j = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (gn.h_mul_hInv hx) i) j
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- Componentwise identity `∑ k, h^{ik} h_{kj} = δ^i_j`. -/
theorem sum_hInv_mul_h {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (i j : Fin m) :
    ∑ k : Fin m, gn.hInv x i k * gn.h x k j = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (gn.hInv_mul_h hx) i) j
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- Symmetry of the inverse spatial metric `h^{ij}(x) = h^{ji}(x)` on `gn.domain`. -/
theorem hInv_symm_apply {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (i j : Fin m) :
    gn.hInv x i j = gn.hInv x j i := by
  have hsym : (gn.hInv x).IsSymm := by
    rw [Matrix.IsSymm, hInv, Matrix.transpose_nonsing_inv, (gn.h_symm x hx).eq]
  exact hsym.apply j i

/-- The inverse of the ambient Gaussian normal metric is `blockMatrix s (gn.hInv x)`. -/
theorem toMetricField_inv_eq {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) :
    gn.toMetricField.inv x = blockMatrix s (gn.hInv x) := by
  unfold MetricField.inv
  change (blockMatrix s (gn.h x))⁻¹ = blockMatrix s (gn.hInv x)
  refine Matrix.inv_eq_right_inv ?_
  rw [blockMatrix_mul, gn.s_mul_s, gn.h_mul_hInv hx, blockMatrix_one]

/-- `g^{00} = s` on `gn.domain`. -/
theorem toMetricField_inv_00 {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) :
    gn.toMetricField.inv x 0 0 = s := by
  rw [gn.toMetricField_inv_eq hx]; rfl

/-- `g^{0, i+1} = 0` on `gn.domain`. -/
theorem toMetricField_inv_0i {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (i : Fin m) :
    gn.toMetricField.inv x 0 i.succ = 0 := by
  rw [gn.toMetricField_inv_eq hx]; rfl

/-- `g^{i+1, 0} = 0` on `gn.domain`. -/
theorem toMetricField_inv_i0 {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (i : Fin m) :
    gn.toMetricField.inv x i.succ 0 = 0 := by
  rw [gn.toMetricField_inv_eq hx]; rfl

/-- `g^{i+1, j+1} = h^{ij}` on `gn.domain`. -/
theorem toMetricField_inv_ij {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (i j : Fin m) :
    gn.toMetricField.inv x i.succ j.succ = gn.hInv x i j := by
  rw [gn.toMetricField_inv_eq hx]; rfl

section SliceCalculus

/-- The continuous linear map `v ↦ Fin.cons 0 v` embedding `ℝ^m` into `ℝ^{m+1}`. -/
def consZeroCLM (m : ℕ) : (Fin m → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
  ContinuousLinearMap.pi fun μ =>
    Fin.cases (0 : (Fin m → ℝ) →L[ℝ] ℝ)
      (fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i) μ

/-- Evaluation of `consZeroCLM m` on a vector `v` is `Fin.cons 0 v`. -/
@[simp]
theorem consZeroCLM_apply (v : Fin m → ℝ) :
    consZeroCLM m v = Fin.cons 0 v := by
  ext μ
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp [consZeroCLM]
  · simp [consZeroCLM]

/-- `consZeroCLM m` maps `Pi.single i 1` to `Pi.single i.succ 1`. -/
theorem consZeroCLM_single (i : Fin m) :
    consZeroCLM m (Pi.single i (1 : ℝ)) = Pi.single i.succ (1 : ℝ) := by
  rw [consZeroCLM_apply]
  ext μ
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp
  · simp [Pi.single_apply]

/-- `Fin.cons t` is an affine map with constant Fréchet derivative `consZeroCLM m`. -/
theorem hasFDerivAt_cons (t : ℝ) (y : Fin m → ℝ) :
    HasFDerivAt (fun z : Fin m → ℝ => Fin.cons t z) (consZeroCLM m) y := by
  have heq : (fun z : Fin m → ℝ => Fin.cons t z) =
      fun z => Fin.cons t (0 : Fin m → ℝ) + consZeroCLM m z := by
    ext z μ
    refine Fin.cases ?_ (fun i => ?_) μ
    · simp
    · simp
  rw [heq]
  simpa using (hasFDerivAt_const (Fin.cons t (0 : Fin m → ℝ)) y).add (consZeroCLM m).hasFDerivAt

/-- `Fin.cons t : (Fin m → ℝ) → (Fin (m + 1) → ℝ)` is continuous. -/
theorem continuous_cons (t : ℝ) :
    Continuous (fun z : Fin m → ℝ => (Fin.cons t z : Fin (m + 1) → ℝ)) :=
  continuous_pi fun μ => Fin.cases continuous_const (fun i => continuous_apply i) μ

/-- `Fin.cons t : (Fin m → ℝ) → (Fin (m + 1) → ℝ)` is `C^∞`. -/
theorem contDiff_cons {k : WithTop ℕ∞} (t : ℝ) :
    ContDiff ℝ k (fun z : Fin m → ℝ => (Fin.cons t z : Fin (m + 1) → ℝ)) := by
  have heq : (fun z : Fin m → ℝ => (Fin.cons t z : Fin (m + 1) → ℝ)) =
      fun z => Fin.cons t (0 : Fin m → ℝ) + consZeroCLM m z := by
    ext z μ
    refine Fin.cases ?_ (fun i => ?_) μ
    · simp
    · simp
  rw [heq]
  exact contDiff_const.add (consZeroCLM m).contDiff

/-- Chain rule relating a spatial partial derivative on the slice `t` to the corresponding
`(i + 1)`-th partial derivative on `ℝ^{m+1}`. -/
theorem partialDeriv_comp_cons {f : (Fin (m + 1) → ℝ) → ℝ} {t : ℝ} {y : Fin m → ℝ}
    (i : Fin m) (hf : DifferentiableAt ℝ f (Fin.cons t y)) :
    partialDeriv i (fun z => f (Fin.cons t z)) y = partialDeriv i.succ f (Fin.cons t y) := by
  have hcomp : HasFDerivAt (f ∘ fun z : Fin m → ℝ => Fin.cons t z)
      ((fderiv ℝ f (Fin.cons t y)).comp (consZeroCLM m)) y :=
    hf.hasFDerivAt.comp y (hasFDerivAt_cons t y)
  unfold partialDeriv
  change fderiv ℝ (f ∘ fun z : Fin m → ℝ => Fin.cons t z) y (Pi.single i 1) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, consZeroCLM_single]

/-- Specialized form of `partialDeriv_comp_cons` at `x : Fin (m + 1) → ℝ` using
`Fin.cons (x 0) (Fin.tail x) = x`. -/
theorem partialDeriv_comp_cons_tail {f : (Fin (m + 1) → ℝ) → ℝ} {x : Fin (m + 1) → ℝ}
    (i : Fin m) (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun z => f (Fin.cons (x 0) z)) (Fin.tail x) = partialDeriv i.succ f x := by
  have h := partialDeriv_comp_cons (t := x 0) (y := Fin.tail x) i (by simpa [Fin.cons_self_tail] using hf)
  simpa [Fin.cons_self_tail] using h

end SliceCalculus

/-- The induced `m`-dimensional metric on the constant-`t` hypersurface slice
`{y : Fin m → ℝ | Fin.cons t y ∈ gn.domain}`. -/
def sliceMetric (t : ℝ) : MetricField m where
  domain := {y : Fin m → ℝ | (Fin.cons t y : Fin (m + 1) → ℝ) ∈ gn.domain}
  isOpen_domain := gn.isOpen_domain.preimage (continuous_cons (m := m) t)
  val := fun y => gn.h (Fin.cons t y)
  symm := fun y hy => gn.h_symm (Fin.cons t y) hy
  det_ne_zero := fun y hy => gn.h_det_ne_zero (Fin.cons t y) hy

/-- If `x ∈ gn.domain`, then `Fin.tail x ∈ (gn.sliceMetric (x 0)).domain`. -/
theorem mem_sliceMetric_domain {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) :
    Fin.tail x ∈ (gn.sliceMetric (x 0)).domain := by
  change Fin.cons (x 0) (Fin.tail x) ∈ gn.domain
  simpa [Fin.cons_self_tail] using hx

/-- The inverse of `sliceMetric t` at `y` is `gn.hInv (Fin.cons t y)`. -/
theorem sliceMetric_inv_eq (t : ℝ) (y : Fin m → ℝ) :
    (gn.sliceMetric t).inv y = gn.hInv (Fin.cons t y) := rfl

/-- If the ambient metric `gn.toMetricField` is `C^k`, then `gn.h · i j` is `C^k` on `gn.domain`. -/
theorem contDiffOn_h {k : WithTop ℕ∞} (hg : gn.toMetricField.IsSmooth k) (i j : Fin m) :
    ContDiffOn ℝ k (fun x => gn.h x i j) gn.domain :=
  hg i.succ j.succ

/-- If the ambient metric `gn.toMetricField` is `C^k`, then `gn.hInv · i j` is `C^k` on `gn.domain`. -/
theorem contDiffOn_hInv {k : WithTop ℕ∞} (hg : gn.toMetricField.IsSmooth k) (i j : Fin m) :
    ContDiffOn ℝ k (fun x => gn.hInv x i j) gn.domain := by
  exact (gn.toMetricField.contDiffOn_inv hg i.succ j.succ).congr
    fun x hx => (gn.toMetricField_inv_ij hx i j).symm

/-- If the ambient metric `gn.toMetricField` is `C^k`, then `gn.sliceMetric t` is `C^k`. -/
theorem sliceMetric_isSmooth {k : WithTop ℕ∞} (hg : gn.toMetricField.IsSmooth k) (t : ℝ) :
    (gn.sliceMetric t).IsSmooth k := by
  intro i j
  exact (gn.contDiffOn_h hg i j).comp (contDiff_cons t).contDiffOn (fun _ hy => hy)

/-- The extrinsic curvature (second fundamental form) `K_{ij}(x) = ½ ∂_0 h_{ij}(x)`. -/
noncomputable def extCurv (i j : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * partialDeriv 0 (fun y => gn.h y i j) x

/-- The mixed extrinsic curvature `K^i_j(x) = ∑ k, h^{ik}(x) K_{kj}(x)`. -/
noncomputable def extCurvMixed (i j : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  ∑ k : Fin m, gn.hInv x i k * gn.extCurv k j x

/-- The mean curvature (trace of extrinsic curvature) `K(x) = ∑ i, K^i_i(x)`. -/
noncomputable def meanCurv (x : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i : Fin m, gn.extCurvMixed i i x

/-- The squared norm of the extrinsic curvature `K_{ij} K^{ij} = ∑ i j, K^i_j K^j_i`. -/
noncomputable def extCurvNormSq (x : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, gn.extCurvMixed i j x * gn.extCurvMixed j i x

/-- Symmetry of the extrinsic curvature `K_{ij}(x) = K_{ji}(x)` on `gn.domain`. -/
theorem extCurv_symm {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (i j : Fin m) :
    gn.extCurv i j x = gn.extCurv j i x := by
  unfold extCurv
  congr 1
  exact partialDeriv_congr_on 0 gn.isOpen_domain hx (fun _ hy => gn.h_symm_apply hy i j)

/-- Lowering the upper index of `K^i_j` recovers `K_{ij}`:
`∑ k, h_{ik} K^k_j = K_{ij}` on `gn.domain`. -/
theorem sum_h_mul_extCurvMixed {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (i j : Fin m) :
    ∑ k : Fin m, gn.h x i k * gn.extCurvMixed k j x = gn.extCurv i j x := by
  unfold extCurvMixed
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    ∑ l : Fin m, ∑ k : Fin m, gn.h x i k * (gn.hInv x k l * gn.extCurv l j x)
      = ∑ l : Fin m, (∑ k : Fin m, gn.h x i k * gn.hInv x k l) * gn.extCurv l j x := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ l : Fin m, (if i = l then (1 : ℝ) else 0) * gn.extCurv l j x := by
        refine Finset.sum_congr rfl fun l _ => by rw [gn.sum_h_mul_hInv hx i l]
    _ = gn.extCurv i j x := by simp

/-- `meanCurv x = ∑ i j, h^{ij} K_{ij}` on `gn.domain`. -/
theorem meanCurv_eq_sum_hInv_extCurv (x : Fin (m + 1) → ℝ) :
    gn.meanCurv x = ∑ i : Fin m, ∑ j : Fin m, gn.hInv x i j * gn.extCurv j i x := rfl

/-- If `gn.toMetricField` is `C^{k+1}`, then `extCurv i j` is `C^k` on `gn.domain`. -/
theorem contDiffOn_extCurv {k : WithTop ℕ∞} (hg : gn.toMetricField.IsSmooth (k + 1))
    (i j : Fin m) :
    ContDiffOn ℝ k (gn.extCurv i j) gn.domain :=
  contDiffOn_const.mul (contDiffOn_partialDeriv 0 gn.isOpen_domain (gn.contDiffOn_h hg i j))

/-- If `gn.toMetricField` is `C^{k+1}`, then `extCurvMixed i j` is `C^k` on `gn.domain`. -/
theorem contDiffOn_extCurvMixed {k : WithTop ℕ∞} (hg : gn.toMetricField.IsSmooth (k + 1))
    (i j : Fin m) :
    ContDiffOn ℝ k (gn.extCurvMixed i j) gn.domain := by
  have hg_k : gn.toMetricField.IsSmooth k := fun a b => (hg a b).of_le le_self_add
  unfold extCurvMixed
  exact ContDiffOn.sum fun l _ => (gn.contDiffOn_hInv hg_k i l).mul (gn.contDiffOn_extCurv hg l j)

/-- If `gn.toMetricField` is `C^{k+1}`, then `meanCurv` is `C^k` on `gn.domain`. -/
theorem contDiffOn_meanCurv {k : WithTop ℕ∞} (hg : gn.toMetricField.IsSmooth (k + 1)) :
    ContDiffOn ℝ k gn.meanCurv gn.domain :=
  ContDiffOn.sum fun i _ => gn.contDiffOn_extCurvMixed hg i i

/-- If `gn.toMetricField` is `C^2`, then `extCurv i j` is differentiable at every `x ∈ gn.domain`. -/
theorem differentiableAt_extCurv {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (hg : gn.toMetricField.IsSmooth 2) (i j : Fin m) :
    DifferentiableAt ℝ (gn.extCurv i j) x := by
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  exact differentiableAt_of_contDiffOn gn.isOpen_domain hx le_rfl
    (gn.contDiffOn_extCurv (k := 1) (h11.symm ▸ hg) i j)

/-- If `gn.toMetricField` is `C^2`, then `extCurvMixed i j` is differentiable at every `x ∈ gn.domain`. -/
theorem differentiableAt_extCurvMixed {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (hg : gn.toMetricField.IsSmooth 2) (i j : Fin m) :
    DifferentiableAt ℝ (gn.extCurvMixed i j) x := by
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  exact differentiableAt_of_contDiffOn gn.isOpen_domain hx le_rfl
    (gn.contDiffOn_extCurvMixed (k := 1) (h11.symm ▸ hg) i j)

/-- If `gn.toMetricField` is `C^2`, then `meanCurv` is differentiable at every `x ∈ gn.domain`. -/
theorem differentiableAt_meanCurv {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (hg : gn.toMetricField.IsSmooth 2) :
    DifferentiableAt ℝ gn.meanCurv x := by
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  exact differentiableAt_of_contDiffOn gn.isOpen_domain hx le_rfl
    (gn.contDiffOn_meanCurv (k := 1) (h11.symm ▸ hg))

/-! ### Christoffel symbol decomposition in Gaussian normal coordinates -/

/-- `Γ_{0, 00} = 0`. -/
theorem christoffelLower_000 (x : Fin (m + 1) → ℝ) :
    gn.toMetricField.christoffelLower 0 0 0 x = 0 := by
  unfold MetricField.christoffelLower
  simp

/-- `Γ_{0, 0, i+1} = 0`. -/
theorem christoffelLower_00i (i : Fin m) (x : Fin (m + 1) → ℝ) :
    gn.toMetricField.christoffelLower 0 0 i.succ x = 0 := by
  unfold MetricField.christoffelLower
  simp

/-- `Γ_{0, i+1, 0} = 0`. -/
theorem christoffelLower_0i0 (i : Fin m) (x : Fin (m + 1) → ℝ) :
    gn.toMetricField.christoffelLower 0 i.succ 0 x = 0 := by
  unfold MetricField.christoffelLower
  simp

/-- `Γ_{i+1, 00} = 0`. -/
theorem christoffelLower_i00 (i : Fin m) (x : Fin (m + 1) → ℝ) :
    gn.toMetricField.christoffelLower i.succ 0 0 x = 0 := by
  unfold MetricField.christoffelLower
  simp

/-- `Γ_{0, i+1, j+1} = -K_{ij}`. -/
theorem christoffelLower_0ij (i j : Fin m) (x : Fin (m + 1) → ℝ) :
    gn.toMetricField.christoffelLower 0 i.succ j.succ x = -gn.extCurv i j x := by
  unfold MetricField.christoffelLower extCurv
  simp

/-- `Γ_{k+1, 0, j+1} = K_{kj}` on `gn.domain`. -/
theorem christoffelLower_k0j {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (k j : Fin m) :
    gn.toMetricField.christoffelLower k.succ 0 j.succ x = gn.extCurv k j x := by
  unfold MetricField.christoffelLower extCurv
  simp only [toMetricField_val_ij, toMetricField_val_0i, partialDeriv_const, add_zero, sub_zero]
  rw [partialDeriv_congr_on 0 gn.isOpen_domain hx (fun _ hy => gn.h_symm_apply hy j k)]

/-- `Γ_{k+1, j+1, 0} = K_{kj}` on `gn.domain`. -/
theorem christoffelLower_kj0 {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (k j : Fin m) :
    gn.toMetricField.christoffelLower k.succ j.succ 0 x = gn.extCurv k j x := by
  rw [gn.toMetricField.christoffelLower_symm hx k.succ j.succ 0]
  exact gn.christoffelLower_k0j hx k j

/-- `Γ_{k+1, i+1, j+1}` equals the slice Christoffel symbol of the first kind `\hat{Γ}_{k, ij}`
at `Fin.tail x` (requires `C^1` ambient metric). -/
theorem christoffelLower_kij {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (hg : gn.toMetricField.IsSmooth 1) (k i j : Fin m) :
    gn.toMetricField.christoffelLower k.succ i.succ j.succ x =
      (gn.sliceMetric (x 0)).christoffelLower k i j (Fin.tail x) := by
  have hd : ∀ a b : Fin m, DifferentiableAt ℝ (fun y => gn.h y a b) x :=
    fun a b => differentiableAt_of_contDiffOn gn.isOpen_domain hx le_rfl (gn.contDiffOn_h hg a b)
  unfold MetricField.christoffelLower
  simp only [toMetricField_val_ij]
  change (1 / 2 : ℝ) * (partialDeriv i.succ (fun y => gn.h y j k) x +
      partialDeriv j.succ (fun y => gn.h y i k) x -
      partialDeriv k.succ (fun y => gn.h y i j) x) =
    (1 / 2 : ℝ) * (partialDeriv i (fun z => gn.h (Fin.cons (x 0) z) j k) (Fin.tail x) +
      partialDeriv j (fun z => gn.h (Fin.cons (x 0) z) i k) (Fin.tail x) -
      partialDeriv k (fun z => gn.h (Fin.cons (x 0) z) i j) (Fin.tail x))
  rw [partialDeriv_comp_cons_tail i (hd j k),
      partialDeriv_comp_cons_tail j (hd i k),
      partialDeriv_comp_cons_tail k (hd i j)]

/-- `Γ^0_{00} = 0` on `gn.domain`. -/
theorem christoffel_000 {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) :
    gn.toMetricField.christoffel 0 0 0 x = 0 := by
  unfold MetricField.christoffel
  rw [Fin.sum_univ_succ]
  simp [gn.toMetricField_inv_00 hx, gn.toMetricField_inv_0i hx, gn.christoffelLower_000]

/-- `Γ^0_{0, i+1} = 0` on `gn.domain`. -/
theorem christoffel_00i {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (i : Fin m) :
    gn.toMetricField.christoffel 0 0 i.succ x = 0 := by
  unfold MetricField.christoffel
  rw [Fin.sum_univ_succ]
  simp [gn.toMetricField_inv_00 hx, gn.toMetricField_inv_0i hx, gn.christoffelLower_00i]

/-- `Γ^0_{i+1, 0} = 0` on `gn.domain`. -/
theorem christoffel_0i0 {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (i : Fin m) :
    gn.toMetricField.christoffel 0 i.succ 0 x = 0 := by
  unfold MetricField.christoffel
  rw [Fin.sum_univ_succ]
  simp [gn.toMetricField_inv_00 hx, gn.toMetricField_inv_0i hx, gn.christoffelLower_0i0]

/-- `Γ^{i+1}_{00} = 0` on `gn.domain`. -/
theorem christoffel_i00 {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (i : Fin m) :
    gn.toMetricField.christoffel i.succ 0 0 x = 0 := by
  unfold MetricField.christoffel
  rw [Fin.sum_univ_succ]
  simp [gn.toMetricField_inv_i0 hx, gn.toMetricField_inv_ij hx, gn.christoffelLower_i00]

/-- `Γ^0_{i+1, j+1} = -s * K_{ij}` on `gn.domain`. -/
theorem christoffel_0ij {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (i j : Fin m) :
    gn.toMetricField.christoffel 0 i.succ j.succ x = -s * gn.extCurv i j x := by
  unfold MetricField.christoffel
  rw [Fin.sum_univ_succ]
  simp [gn.toMetricField_inv_00 hx, gn.toMetricField_inv_0i hx, gn.christoffelLower_0ij]

/-- `Γ^{i+1}_{0, j+1} = K^i_j` on `gn.domain`. -/
theorem christoffel_i0j {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (i j : Fin m) :
    gn.toMetricField.christoffel i.succ 0 j.succ x = gn.extCurvMixed i j x := by
  unfold MetricField.christoffel extCurvMixed
  rw [Fin.sum_univ_succ, gn.toMetricField_inv_i0 hx, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [gn.toMetricField_inv_ij hx i k, gn.christoffelLower_k0j hx k j]

/-- `Γ^{i+1}_{j+1, 0} = K^i_j` on `gn.domain`. -/
theorem christoffel_ij0 {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (i j : Fin m) :
    gn.toMetricField.christoffel i.succ j.succ 0 x = gn.extCurvMixed i j x := by
  rw [gn.toMetricField.christoffel_symm hx i.succ j.succ 0]
  exact gn.christoffel_i0j hx i j

/-- `Γ^{i+1}_{j+1, k+1} = \hat{Γ}^i_{jk}` (Christoffel symbol of the induced slice metric
`gn.sliceMetric (x 0)` at `Fin.tail x`), requiring `C^1` ambient metric. -/
theorem christoffel_ijk {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (hg : gn.toMetricField.IsSmooth 1) (i j k : Fin m) :
    gn.toMetricField.christoffel i.succ j.succ k.succ x =
      (gn.sliceMetric (x 0)).christoffel i j k (Fin.tail x) := by
  unfold MetricField.christoffel
  rw [Fin.sum_univ_succ, gn.toMetricField_inv_i0 hx, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [gn.toMetricField_inv_ij hx i l, gn.christoffelLower_kij hx hg l j k,
      gn.sliceMetric_inv_eq (x 0) (Fin.tail x), Fin.cons_self_tail]

end GaussianNormalMetric

end PseudoRiemannian
