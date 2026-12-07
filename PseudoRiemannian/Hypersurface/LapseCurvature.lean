import PseudoRiemannian.Hypersurface.Lapse
import PseudoRiemannian.Hypersurface.Constraints

/-!
# Hypersurface curvature equations with a general lapse function

This file proves the Gauss, Codazzi, `R_{00}`, ADM constraint, scalar curvature, and
Einstein–Hilbert density identities for a `C^2` metric in hypersurface-orthogonal coordinates
with a general positive lapse `N(t, x) > 0` (`lm : LapseMetric m s`, `s² = 1`):

* **Gauss equation** (`gauss_equation_riemann`, `gauss_equation`):
  - `R^{i+1}_{j+1, k+1, l+1} = \hat{R}^i_{jkl} + s (K^i_l K_{jk} - K^i_k K_{jl})`
  - `R_{i+1, j+1, k+1, l+1} = \hat{R}_{ijkl} + s (K_{il} K_{jk} - K_{ik} K_{jl})`
* **Codazzi equation** (`codazzi_equation_riemann`, `codazzi_equation`):
  - `R^0_{i+1, j+1, k+1} = (s / N) (\hat{\nabla}_k K_{ij} - \hat{\nabla}_j K_{ik})`
  - `R_{0, i+1, j+1, k+1} = N (\hat{\nabla}_k K_{ij} - \hat{\nabla}_j K_{ik})`
* **Slice Laplacian of the lapse** (`sliceLaplacianN`, `volDensity_mul_sliceLaplacianN`):
  - `\hat{\Delta} N = \hat{\nabla}_i (h^{ij} ∂_{j+1} N)`
  - Voss–Weyl divergence identity: `√|h| \hat{\Delta} N = ∑ i, ∂_{i+1} (√|h| ∑ j, h^{ij} ∂_{j+1} N)`
* **Normal Ricci component** (`ricci_00`, `ricci_00_lorentzian`):
  - `R_{00} = -N ∂_0 K - N² K_{ij} K^{ij} - s N \hat{\Delta} N`
* **Hamiltonian and momentum constraints** (`hamiltonian_constraint`,
  `hamiltonian_constraint_lorentzian`, `momentum_constraint`):
  - `G_{00} = (N² / 2) (-s \hat{R} + K² - K_{ij} K^{ij})`
  - `G_{0, i+1} = N ((\hat{\nabla} · K)_i - ∂_{i+1} K)`
* **Scalar curvature and Einstein–Hilbert density** (`scalarCurvature_eq`,
  `volDensity_mul_scalarCurvature_eq`, `volDensity_mul_scalarCurvature_lorentzian`):
  - `R = \hat{R} - s (K² + K_{ij} K^{ij}) - (2 s / N) ∂_0 K - (2 / N) \hat{\Delta} N`
  - `√|g| R = N √|h| (\hat{R} + s (K² - K_{ij} K^{ij})) - 2 s ∂_0 (√|h| K) - 2 ∑_i ∂_{i+1} (√|h| h^{ij} ∂_{j+1} N)`
* **Gaussian-normal recovery** (`N = 1`): specialization of all equations to `gn.toLapseMetric`.
-/

namespace PseudoRiemannian

open scoped ContDiff

namespace LapseMetric

variable {m : ℕ} {s : ℝ} (lm : LapseMetric m s)

/-! ### Helper calculus lemmas -/

/-- Partial derivative of the reciprocal of a nonvanishing differentiable function. -/
private theorem partialDeriv_inv_fun {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (μ : Fin n)
    (hf : DifferentiableAt ℝ f x) (hne : f x ≠ 0) :
    partialDeriv μ (fun y => (f y)⁻¹) x = -(partialDeriv μ f x / (f x) ^ 2) := by
  have hinv : DifferentiableAt ℝ (fun y => (f y)⁻¹) x := hf.inv hne
  have hne_ev : ∀ᶠ y in nhds x, f y ≠ 0 := hf.continuousAt.eventually_ne hne
  have hprod : (fun y => f y * (f y)⁻¹) =ᶠ[nhds x] fun _ => (1 : ℝ) := by
    filter_upwards [hne_ev] with y hy
    exact mul_inv_cancel₀ hy
  have h0 := partialDeriv_congr_of_eventuallyEq μ hprod
  rw [partialDeriv_mul μ hf hinv, partialDeriv_const] at h0
  have hmul : f x * partialDeriv μ (fun y => (f y)⁻¹) x = -(partialDeriv μ f x * (f x)⁻¹) := by
    linarith
  have hdiv := congrArg (fun t => t / f x) hmul
  field_simp [hne] at hdiv ⊢
  linarith

/-- Spatial partial derivative of an ambient spatial Christoffel symbol `Γ^{i+1}_{j+1, k+1}`
equals the corresponding slice partial derivative of `\hat{Γ}^i_{jk}`. -/
theorem partialDeriv_christoffel_ijk {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 2) (p i j k : Fin m) :
    partialDeriv p.succ (lm.toMetricField.christoffel i.succ j.succ k.succ) x =
      partialDeriv p ((lm.sliceMetric (x 0)).christoffel i j k) (Fin.tail x) := by
  have hg1 : lm.toMetricField.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have hdiff : DifferentiableAt ℝ (lm.toMetricField.christoffel i.succ j.succ k.succ) x :=
    lm.toMetricField.differentiableAt_christoffel hx hg i.succ j.succ k.succ
  rw [← GaussianNormalMetric.partialDeriv_comp_cons_tail p hdiff]
  refine partialDeriv_congr_on p (lm.sliceMetric (x 0)).isOpen_domain
    (lm.mem_sliceMetric_domain hx) fun z hz => ?_
  have h := lm.christoffel_ijk hz hg1 i j k
  simpa using h

/-! ### Gauss equation -/

/-- **Gauss equation** in `(1, 3)` form:
`R^{i+1}_{j+1, k+1, l+1} = \hat{R}^i_{jkl} + s (K^i_l K_{jk} - K^i_k K_{jl})`. -/
theorem gauss_equation_riemann {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 2) (i j k l : Fin m) :
    lm.toMetricField.riemann i.succ j.succ k.succ l.succ x =
      (lm.sliceMetric (x 0)).riemann i j k l (Fin.tail x) +
        s * (lm.extCurvMixed i l x * lm.extCurv j k x -
             lm.extCurvMixed i k x * lm.extCurv j l x) := by
  have hg1 : lm.toMetricField.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have hN : lm.N x ≠ 0 := lm.N_ne_zero hx
  unfold MetricField.riemann
  rw [lm.partialDeriv_christoffel_ijk hx hg k i l j,
      lm.partialDeriv_christoffel_ijk hx hg l i k j,
      Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hsum1 :
      ∑ p : Fin m,
        lm.toMetricField.christoffel i.succ k.succ p.succ x *
          lm.toMetricField.christoffel p.succ l.succ j.succ x =
      ∑ p : Fin m,
        (lm.sliceMetric (x 0)).christoffel i k p (Fin.tail x) *
          (lm.sliceMetric (x 0)).christoffel p l j (Fin.tail x) :=
    Finset.sum_congr rfl fun p _ => by
      rw [lm.christoffel_ijk hx hg1 i k p, lm.christoffel_ijk hx hg1 p l j]
  have hsum2 :
      ∑ p : Fin m,
        lm.toMetricField.christoffel i.succ l.succ p.succ x *
          lm.toMetricField.christoffel p.succ k.succ j.succ x =
      ∑ p : Fin m,
        (lm.sliceMetric (x 0)).christoffel i l p (Fin.tail x) *
          (lm.sliceMetric (x 0)).christoffel p k j (Fin.tail x) :=
    Finset.sum_congr rfl fun p _ => by
      rw [lm.christoffel_ijk hx hg1 i l p, lm.christoffel_ijk hx hg1 p k j]
  rw [hsum1, hsum2,
      lm.christoffel_ij0 hx i k, lm.christoffel_0ij hx l j,
      lm.christoffel_ij0 hx i l, lm.christoffel_0ij hx k j,
      lm.extCurv_symm hx l j, lm.extCurv_symm hx k j]
  field_simp [hN]
  ring

/-- **Gauss equation** in `(0, 4)` lowered form:
`R_{i+1, j+1, k+1, l+1} = \hat{R}_{ijkl} + s (K_{il} K_{jk} - K_{ik} K_{jl})`. -/
theorem gauss_equation {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 2) (i j k l : Fin m) :
    lm.toMetricField.riemannLower i.succ j.succ k.succ l.succ x =
      (lm.sliceMetric (x 0)).riemannLower i j k l (Fin.tail x) +
        s * (lm.extCurv i l x * lm.extCurv j k x -
             lm.extCurv i k x * lm.extCurv j l x) := by
  unfold MetricField.riemannLower
  rw [Fin.sum_univ_succ, lm.toMetricField_val_i0, zero_mul, zero_add]
  have hterm : ∀ a : Fin m,
      lm.toMetricField.val x i.succ a.succ *
        lm.toMetricField.riemann a.succ j.succ k.succ l.succ x =
      (lm.sliceMetric (x 0)).val (Fin.tail x) i a *
        (lm.sliceMetric (x 0)).riemann a j k l (Fin.tail x) +
      s * ((lm.h x i a * lm.extCurvMixed a l x) * lm.extCurv j k x -
           (lm.h x i a * lm.extCurvMixed a k x) * lm.extCurv j l x) := by
    intro a
    rw [lm.toMetricField_val_ij, lm.gauss_equation_riemann hx hg a j k l]
    have hval : (lm.sliceMetric (x 0)).val (Fin.tail x) i a = lm.h x i a := by
      change lm.h (Fin.cons (x 0) (Fin.tail x)) i a = lm.h x i a
      rw [Fin.cons_self_tail]
    rw [hval]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, lm.sum_h_mul_extCurvMixed hx i l, lm.sum_h_mul_extCurvMixed hx i k]

/-! ### Codazzi equation -/

/-- **Codazzi equation** in `(1, 3)` form:
`R^0_{i+1, j+1, k+1} = (s / N) (\hat{\nabla}_k K_{ij} - \hat{\nabla}_j K_{ik})`. -/
theorem codazzi_equation_riemann {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 2) (i j k : Fin m) :
    lm.toMetricField.riemann 0 i.succ j.succ k.succ x =
      (s / lm.N x) * ((lm.sliceMetric (x 0)).covDerivTensor02
             (fun z a b => lm.extCurv a b (Fin.cons (x 0) z)) k i j (Fin.tail x) -
           (lm.sliceMetric (x 0)).covDerivTensor02
             (fun z a b => lm.extCurv a b (Fin.cons (x 0) z)) j i k (Fin.tail x)) := by
  have hg1 : lm.toMetricField.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have hx_slice : Fin.tail x ∈ (lm.sliceMetric (x 0)).domain := lm.mem_sliceMetric_domain hx
  have hN : lm.N x ≠ 0 := lm.N_ne_zero hx
  have hdiffN : DifferentiableAt ℝ lm.N x := lm.differentiableAt_N hx le_rfl hg1
  have hdiffNinv : DifferentiableAt ℝ (fun y => (lm.N y)⁻¹) x := hdiffN.inv hN
  have hpd_c0 : ∀ (p a b : Fin m),
      partialDeriv p.succ (lm.toMetricField.christoffel 0 a.succ b.succ) x =
        (s / (lm.N x) ^ 2) * partialDeriv p.succ lm.N x * lm.extCurv b a x -
          (s / lm.N x) * partialDeriv p (fun z => lm.extCurv b a (Fin.cons (x 0) z)) (Fin.tail x) := by
    intro p a b
    have hcongr : ∀ y ∈ lm.domain,
        lm.toMetricField.christoffel 0 a.succ b.succ y =
          (-s) * ((lm.N y)⁻¹ * lm.extCurv b a y) := by
      intro y hy
      rw [lm.christoffel_0ij hy a b, lm.extCurv_symm hy a b]
      ring
    rw [partialDeriv_congr_on p.succ lm.isOpen_domain hx hcongr]
    have hdiffK : DifferentiableAt ℝ (lm.extCurv b a) x := lm.differentiableAt_extCurv hx hg b a
    rw [partialDeriv_const_mul p.succ (-s) (hdiffNinv.fun_mul hdiffK),
        partialDeriv_mul p.succ hdiffNinv hdiffK,
        partialDeriv_inv_fun p.succ hdiffN hN,
        ← GaussianNormalMetric.partialDeriv_comp_cons_tail p hdiffK]
    field_simp [hN]
    ring
  unfold MetricField.riemann
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ,
      hpd_c0 j k i, hpd_c0 k j i,
      lm.christoffel_0i0 hx hg1 j, lm.christoffel_0i0 hx hg1 k,
      lm.christoffel_0ij hx k i, lm.christoffel_0ij hx j i,
      lm.extCurv_symm hx k i, lm.extCurv_symm hx j i]
  have hsum1 :
      ∑ p : Fin m,
        lm.toMetricField.christoffel 0 j.succ p.succ x *
          lm.toMetricField.christoffel p.succ k.succ i.succ x =
      -(s / lm.N x) * ∑ p : Fin m,
        (lm.sliceMetric (x 0)).christoffel p k i (Fin.tail x) * lm.extCurv p j x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [lm.christoffel_0ij hx j p, lm.christoffel_ijk hx hg1 p k i, lm.extCurv_symm hx j p]
    ring
  have hsum2 :
      ∑ p : Fin m,
        lm.toMetricField.christoffel 0 k.succ p.succ x *
          lm.toMetricField.christoffel p.succ j.succ i.succ x =
      -(s / lm.N x) * ∑ p : Fin m,
        (lm.sliceMetric (x 0)).christoffel p j i (Fin.tail x) * lm.extCurv p k x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [lm.christoffel_0ij hx k p, lm.christoffel_ijk hx hg1 p j i, lm.extCurv_symm hx k p]
    ring
  rw [hsum1, hsum2]
  unfold MetricField.covDerivTensor02
  simp only [Fin.cons_self_tail]
  have hsymm_cancel :
      ∑ p : Fin m, (lm.sliceMetric (x 0)).christoffel p k j (Fin.tail x) * lm.extCurv i p x =
      ∑ p : Fin m, (lm.sliceMetric (x 0)).christoffel p j k (Fin.tail x) * lm.extCurv i p x :=
    Finset.sum_congr rfl fun p _ => by
      rw [(lm.sliceMetric (x 0)).christoffel_symm hx_slice p k j]
  rw [hsymm_cancel]
  field_simp [hN]
  ring

/-- **Codazzi equation** in `(0, 4)` lowered form:
`R_{0, i+1, j+1, k+1} = N (\hat{\nabla}_k K_{ij} - \hat{\nabla}_j K_{ik})`. -/
theorem codazzi_equation {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 2) (i j k : Fin m) :
    lm.toMetricField.riemannLower 0 i.succ j.succ k.succ x =
      lm.N x * ((lm.sliceMetric (x 0)).covDerivTensor02
        (fun z a b => lm.extCurv a b (Fin.cons (x 0) z)) k i j (Fin.tail x) -
      (lm.sliceMetric (x 0)).covDerivTensor02
        (fun z a b => lm.extCurv a b (Fin.cons (x 0) z)) j i k (Fin.tail x)) := by
  have hN : lm.N x ≠ 0 := lm.N_ne_zero hx
  unfold MetricField.riemannLower
  rw [Fin.sum_univ_succ]
  simp only [toMetricField_val_00, toMetricField_val_0i, zero_mul, Finset.sum_const_zero, add_zero]
  rw [lm.codazzi_equation_riemann hx hg i j k]
  have hss := lm.s_mul_s
  calc
    s * (lm.N x) ^ 2 * ((s / lm.N x) *
        ((lm.sliceMetric (x 0)).covDerivTensor02
            (fun z a b => lm.extCurv a b (Fin.cons (x 0) z)) k i j (Fin.tail x) -
          (lm.sliceMetric (x 0)).covDerivTensor02
            (fun z a b => lm.extCurv a b (Fin.cons (x 0) z)) j i k (Fin.tail x)))
      = (s * s) * lm.N x *
          ((lm.sliceMetric (x 0)).covDerivTensor02
              (fun z a b => lm.extCurv a b (Fin.cons (x 0) z)) k i j (Fin.tail x) -
            (lm.sliceMetric (x 0)).covDerivTensor02
              (fun z a b => lm.extCurv a b (Fin.cons (x 0) z)) j i k (Fin.tail x)) := by
        field_simp [hN]
    _ = _ := by rw [hss, one_mul]

/-! ### Slice Laplacian of the lapse -/

/-- The slice Laplacian `\hat{\Delta} N` of the lapse function `N` with respect to the induced
slice metric `lm.sliceMetric (x 0)`, defined as the slice covariant divergence of the slice
gradient `V^i = ∑ j, h^{ij} ∂_{j+1} N`. -/
noncomputable def sliceLaplacianN (x : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i : Fin m, (lm.sliceMetric (x 0)).covDerivVector
    (fun y a => ∑ j : Fin m, (lm.sliceMetric (x 0)).inv y a j *
      partialDeriv j.succ lm.N (Fin.cons (x 0) y))
    i i (Fin.tail x)

/-- Differentiability of the slice volume density `y ↦ √|det h(y)|` on `lm.domain`. -/
theorem differentiableAt_sliceVolDensity {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 1) :
    DifferentiableAt ℝ (fun y => (lm.sliceMetric (y 0)).volDensity (Fin.tail y)) x := by
  have hvol_diff : DifferentiableAt ℝ lm.toMetricField.volDensity x :=
    lm.toMetricField.differentiableAt_volDensity hx le_rfl hg
  have hN_diff : DifferentiableAt ℝ lm.N x := lm.differentiableAt_N hx le_rfl hg
  have hdiv : DifferentiableAt ℝ (fun y => lm.toMetricField.volDensity y * (lm.N y)⁻¹) x :=
    hvol_diff.fun_mul (hN_diff.inv (lm.N_ne_zero hx))
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [lm.isOpen_domain.mem_nhds hx] with y hy
  rw [lm.volDensity_eq hy, mul_comm (lm.N y), mul_assoc, mul_inv_cancel₀ (lm.N_ne_zero hy), mul_one]

/-- Differentiability of the slice gradient `y ↦ ∑ j, h^{ij}(y) ∂_{j+1} N(y)` at `x ∈ lm.domain`
for a `C^2` ambient metric. -/
theorem differentiableAt_sliceGradN {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 2) (i : Fin m) :
    DifferentiableAt ℝ (fun y => ∑ j : Fin m, lm.hInv y i j * partialDeriv j.succ lm.N y) x := by
  have hg1 : lm.toMetricField.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  refine DifferentiableAt.fun_sum fun j _ => ?_
  have hhInv : DifferentiableAt ℝ (fun y => lm.hInv y i j) x :=
    differentiableAt_of_contDiffOn lm.isOpen_domain hx le_rfl (lm.contDiffOn_hInv hg1 i j)
  have hdN : DifferentiableAt ℝ (partialDeriv j.succ lm.N) x :=
    differentiableAt_partialDeriv j.succ lm.isOpen_domain hx le_rfl (lm.contDiffOn_N hg)
  exact hhInv.fun_mul hdN

/-- **Voss–Weyl divergence identity** for the slice Laplacian of the lapse:
`√|h| \hat{\Delta} N = ∑ i, ∂_{i+1} (√|h| ∑ j, h^{ij} ∂_{j+1} N)`. -/
theorem volDensity_mul_sliceLaplacianN {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 2) :
    (lm.sliceMetric (x 0)).volDensity (Fin.tail x) * lm.sliceLaplacianN x =
      ∑ i : Fin m, partialDeriv i.succ
        (fun y => (lm.sliceMetric (y 0)).volDensity (Fin.tail y) *
          ∑ j : Fin m, lm.hInv y i j * partialDeriv j.succ lm.N y) x := by
  have hg1 : lm.toMetricField.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have hs1 : (lm.sliceMetric (x 0)).IsSmooth 1 := lm.sliceMetric_isSmooth hg1 (x 0)
  have hx_slice : Fin.tail x ∈ (lm.sliceMetric (x 0)).domain := lm.mem_sliceMetric_domain hx
  let V : (Fin m → ℝ) → Fin m → ℝ := fun y a =>
    ∑ j : Fin m, (lm.sliceMetric (x 0)).inv y a j * partialDeriv j.succ lm.N (Fin.cons (x 0) y)
  have hV_diff : ∀ i : Fin m, DifferentiableAt ℝ (fun y => V y i) (Fin.tail x) := by
    intro i
    have hcomp : DifferentiableAt ℝ
        (fun y => ∑ j : Fin m, lm.hInv (Fin.cons (x 0) y) i j *
          partialDeriv j.succ lm.N (Fin.cons (x 0) y)) (Fin.tail x) := by
      have h1 : DifferentiableAt ℝ
          (fun y => ∑ j : Fin m, lm.hInv y i j * partialDeriv j.succ lm.N y)
          (Fin.cons (x 0) (Fin.tail x)) := by
        simpa [Fin.cons_self_tail] using lm.differentiableAt_sliceGradN hx hg i
      exact h1.comp (Fin.tail x)
        (GaussianNormalMetric.hasFDerivAt_cons (x 0) (Fin.tail x)).differentiableAt
    exact hcomp
  rw [sliceLaplacianN, (lm.sliceMetric (x 0)).volDensity_mul_divVector hx_slice hs1 hV_diff]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hprod_diff : DifferentiableAt ℝ
      (fun y => (lm.sliceMetric (y 0)).volDensity (Fin.tail y) *
        ∑ j : Fin m, lm.hInv y i j * partialDeriv j.succ lm.N y) x :=
    (lm.differentiableAt_sliceVolDensity hx hg1).fun_mul (lm.differentiableAt_sliceGradN hx hg i)
  rw [← GaussianNormalMetric.partialDeriv_comp_cons_tail i hprod_diff]
  rfl

/-! ### Normal Ricci component `R_{00}` -/

/-- **Normal Ricci component** `R_{00}` with a general lapse:
`R_{00} = -N ∂_0 K - N² K_{ij} K^{ij} - s N \hat{\Delta} N`. -/
theorem ricci_00 {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 2) :
    lm.toMetricField.ricci 0 0 x =
      -lm.N x * partialDeriv 0 lm.meanCurv x -
        (lm.N x) ^ 2 * lm.extCurvNormSq x -
        s * lm.N x * lm.sliceLaplacianN x := by
  have hg1 : lm.toMetricField.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have hN : lm.N x ≠ 0 := lm.N_ne_zero hx
  have hdiffN : DifferentiableAt ℝ lm.N x := lm.differentiableAt_N hx le_rfl hg1
  unfold MetricField.ricci
  rw [Fin.sum_univ_succ]
  have h00 : lm.toMetricField.riemann 0 0 0 0 x = 0 := by
    have h := lm.toMetricField.riemann_antisymm_last 0 0 0 0 x
    linarith
  rw [h00, zero_add]
  have hterm : ∀ i : Fin m,
      lm.toMetricField.riemann i.succ 0 i.succ 0 x =
        -lm.N x * partialDeriv 0 (lm.extCurvMixed i i) x -
          (lm.N x) ^ 2 * ∑ k : Fin m, lm.extCurvMixed i k x * lm.extCurvMixed k i x -
          s * lm.N x * (lm.sliceMetric (x 0)).covDerivVector
            (fun y a => ∑ j : Fin m, (lm.sliceMetric (x 0)).inv y a j *
              partialDeriv j.succ lm.N (Fin.cons (x 0) y))
            i i (Fin.tail x) := by
    intro i
    unfold MetricField.riemann
    -- Term 1: ∂_{i+1} Γ^{i+1}_{00}
    have hd1 : partialDeriv i.succ (lm.toMetricField.christoffel i.succ 0 0) x =
        -s * partialDeriv i.succ lm.N x *
            (∑ j : Fin m, lm.hInv x i j * partialDeriv j.succ lm.N x) -
          s * lm.N x * partialDeriv i
            (fun y => ∑ j : Fin m, (lm.sliceMetric (x 0)).inv y i j *
              partialDeriv j.succ lm.N (Fin.cons (x 0) y)) (Fin.tail x) := by
      have hcongr : ∀ y ∈ lm.domain,
          lm.toMetricField.christoffel i.succ 0 0 y =
            (-s) * (lm.N y * ∑ j : Fin m, lm.hInv y i j * partialDeriv j.succ lm.N y) := by
        intro y hy
        rw [lm.christoffel_i00 hy hg1 i]
        ring
      rw [partialDeriv_congr_on i.succ lm.isOpen_domain hx hcongr]
      have hdiffV := lm.differentiableAt_sliceGradN hx hg i
      rw [partialDeriv_const_mul i.succ (-s) (hdiffN.fun_mul hdiffV),
          partialDeriv_mul i.succ hdiffN hdiffV,
          ← GaussianNormalMetric.partialDeriv_comp_cons_tail i hdiffV]
      change (-s) * (partialDeriv i.succ lm.N x *
          (∑ j : Fin m, lm.hInv x i j * partialDeriv j.succ lm.N x) +
        lm.N x * partialDeriv i
          (fun y => ∑ j : Fin m, (lm.sliceMetric (x 0)).inv y i j *
            partialDeriv j.succ lm.N (Fin.cons (x 0) y)) (Fin.tail x)) = _
      ring
    -- Term 2: ∂_0 Γ^{i+1}_{i+1, 0}
    have hd2 : partialDeriv 0 (lm.toMetricField.christoffel i.succ i.succ 0) x =
        partialDeriv 0 lm.N x * lm.extCurvMixed i i x +
          lm.N x * partialDeriv 0 (lm.extCurvMixed i i) x := by
      rw [partialDeriv_congr_on 0 lm.isOpen_domain hx (fun y hy => lm.christoffel_ij0 hy i i),
          partialDeriv_mul 0 hdiffN (lm.differentiableAt_extCurvMixed hx hg i i)]
    -- Term 3: ∑ lam, Γ^{i+1}_{i+1, lam} Γ^lam_{00}
    have hsum1 :
        ∑ lam : Fin (m + 1),
          lm.toMetricField.christoffel i.succ i.succ lam x *
            lm.toMetricField.christoffel lam 0 0 x =
        partialDeriv 0 lm.N x * lm.extCurvMixed i i x -
          s * lm.N x * ∑ k : Fin m,
            (lm.sliceMetric (x 0)).christoffel i i k (Fin.tail x) *
              (∑ j : Fin m, (lm.sliceMetric (x 0)).inv (Fin.tail x) k j *
                partialDeriv j.succ lm.N (Fin.cons (x 0) (Fin.tail x))) := by
      rw [Fin.sum_univ_succ, lm.christoffel_ij0 hx i i, lm.christoffel_000 hx hg1]
      have h0 : lm.N x * lm.extCurvMixed i i x * (partialDeriv 0 lm.N x / lm.N x) =
          partialDeriv 0 lm.N x * lm.extCurvMixed i i x := by
        field_simp [hN]
      rw [h0]
      have hrest :
          ∑ k : Fin m,
            lm.toMetricField.christoffel i.succ i.succ k.succ x *
              lm.toMetricField.christoffel k.succ 0 0 x =
          -(s * lm.N x * ∑ k : Fin m,
            (lm.sliceMetric (x 0)).christoffel i i k (Fin.tail x) *
              (∑ j : Fin m, (lm.sliceMetric (x 0)).inv (Fin.tail x) k j *
                partialDeriv j.succ lm.N (Fin.cons (x 0) (Fin.tail x)))) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [lm.christoffel_ijk hx hg1 i i k, lm.christoffel_i00 hx hg1 k,
            lm.sliceMetric_inv_eq (x 0) (Fin.tail x), Fin.cons_self_tail]
        ring
      rw [hrest]
      ring
    -- Term 4: ∑ lam, Γ^{i+1}_{0, lam} Γ^lam_{i+1, 0}
    have hsum2 :
        ∑ lam : Fin (m + 1),
          lm.toMetricField.christoffel i.succ 0 lam x *
            lm.toMetricField.christoffel lam i.succ 0 x =
        -s * partialDeriv i.succ lm.N x *
            (∑ j : Fin m, lm.hInv x i j * partialDeriv j.succ lm.N x) +
          (lm.N x) ^ 2 * ∑ k : Fin m, lm.extCurvMixed i k x * lm.extCurvMixed k i x := by
      rw [Fin.sum_univ_succ, lm.christoffel_i00 hx hg1 i, lm.christoffel_0i0 hx hg1 i]
      have h0 : (-s * lm.N x * ∑ j : Fin m, lm.hInv x i j * partialDeriv j.succ lm.N x) *
          (partialDeriv i.succ lm.N x / lm.N x) =
          -s * partialDeriv i.succ lm.N x *
            (∑ j : Fin m, lm.hInv x i j * partialDeriv j.succ lm.N x) := by
        field_simp [hN]
      rw [h0]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [lm.christoffel_i0j hx i k, lm.christoffel_ij0 hx k i]
      ring
    rw [hd1, hd2, hsum1, hsum2]
    unfold MetricField.covDerivVector
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hpd : partialDeriv 0 lm.meanCurv x =
      ∑ i : Fin m, partialDeriv 0 (lm.extCurvMixed i i) x := by
    unfold meanCurv
    exact partialDeriv_sum Finset.univ 0 fun i _ => lm.differentiableAt_extCurvMixed hx hg i i
  rw [hpd]
  rfl

/-- Explicit Lorentzian (`s = -1`) corollary for `R_{00}`:
`R_{00} = -N ∂_0 K - N² K_{ij} K^{ij} + N \hat{\Delta} N`. -/
theorem ricci_00_lorentzian (lm : LapseMetric m (-1)) {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 2) :
    lm.toMetricField.ricci 0 0 x =
      -lm.N x * partialDeriv 0 lm.meanCurv x -
        (lm.N x) ^ 2 * lm.extCurvNormSq x +
        lm.N x * lm.sliceLaplacianN x := by
  rw [lm.ricci_00 hx hg]
  ring

/-! ### Hamiltonian and momentum constraints -/

/-- Contracting `h^{jl}` with `R^0_{j+1, 0, l+1}` yields `(s / N²) * R_{00}` (`C^2` metric). -/
theorem sum_hInv_riemann_0j0l {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 2) :
    ∑ j : Fin m, ∑ l : Fin m,
        lm.hInv x j l * lm.toMetricField.riemann 0 j.succ 0 l.succ x =
      (s / (lm.N x) ^ 2) * lm.toMetricField.ricci 0 0 x := by
  have hN : lm.N x ≠ 0 := lm.N_ne_zero hx
  have h1 : ∀ j l : Fin m,
      lm.toMetricField.riemann 0 j.succ 0 l.succ x =
        (s / (lm.N x) ^ 2) * lm.toMetricField.riemannLower j.succ 0 l.succ 0 x := by
    intro j l
    have hlow : lm.toMetricField.riemannLower 0 j.succ 0 l.succ x =
        s * (lm.N x) ^ 2 * lm.toMetricField.riemann 0 j.succ 0 l.succ x := by
      unfold MetricField.riemannLower
      rw [Fin.sum_univ_succ]
      simp only [toMetricField_val_00, toMetricField_val_0i, zero_mul, Finset.sum_const_zero,
        add_zero]
    have hsym : lm.toMetricField.riemannLower 0 j.succ 0 l.succ x =
        lm.toMetricField.riemannLower j.succ 0 l.succ 0 x := by
      rw [lm.toMetricField.riemannLower_antisymm_first hx hg 0 j.succ 0 l.succ,
          lm.toMetricField.riemannLower_antisymm_last j.succ 0 0 l.succ x]
      ring
    have hss := lm.s_mul_s
    calc
      lm.toMetricField.riemann 0 j.succ 0 l.succ x
        = (s * s) * lm.toMetricField.riemann 0 j.succ 0 l.succ x := by rw [hss, one_mul]
      _ = (s / (lm.N x) ^ 2) * lm.toMetricField.riemannLower 0 j.succ 0 l.succ x := by
          rw [hlow]; field_simp [hN]
      _ = (s / (lm.N x) ^ 2) * lm.toMetricField.riemannLower j.succ 0 l.succ 0 x := by rw [hsym]
  simp_rw [h1]
  have h2 :
      ∑ j : Fin m, ∑ l : Fin m,
          lm.hInv x j l * ((s / (lm.N x) ^ 2) * lm.toMetricField.riemannLower j.succ 0 l.succ 0 x) =
        (s / (lm.N x) ^ 2) * ∑ l : Fin m, ∑ j : Fin m,
          lm.hInv x l j * lm.toMetricField.riemannLower j.succ 0 l.succ 0 x := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lm.hInv_symm_apply hx j l]
    ring
  rw [h2]
  congr 1
  have h3 : ∀ l : Fin m,
      ∑ j : Fin m, lm.hInv x l j * lm.toMetricField.riemannLower j.succ 0 l.succ 0 x =
        lm.toMetricField.riemann l.succ 0 l.succ 0 x := by
    intro l
    rw [← lm.toMetricField.sum_inv_mul_riemannLower hx l.succ 0 l.succ 0, Fin.sum_univ_succ,
        lm.toMetricField_inv_i0 hx l, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j _ => by rw [lm.toMetricField_inv_ij hx l j]
  simp_rw [h3]
  unfold MetricField.ricci
  rw [Fin.sum_univ_succ]
  have h00 : lm.toMetricField.riemann 0 0 0 0 x = 0 := by
    have h := lm.toMetricField.riemann_antisymm_last 0 0 0 0 x
    linarith
  rw [h00, zero_add]

/-- Ambient scalar curvature decomposed in terms of `R_{00}`, intrinsic scalar curvature `\hat{R}`,
and extrinsic curvature invariants:
`R = (2 s / N²) R_{00} + \hat{R} + s (K_{ij} K^{ij} - K²)`. -/
theorem scalarCurvature_eq_ricci_00 {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 2) :
    lm.toMetricField.scalarCurvature x =
      (2 * s / (lm.N x) ^ 2) * lm.toMetricField.ricci 0 0 x +
        (lm.sliceMetric (x 0)).scalarCurvature (Fin.tail x) +
        s * (lm.extCurvNormSq x - (lm.meanCurv x) ^ 2) := by
  have hR : lm.toMetricField.scalarCurvature x =
      (s / (lm.N x) ^ 2) * lm.toMetricField.ricci 0 0 x +
        ∑ j : Fin m, ∑ l : Fin m, lm.hInv x j l * lm.toMetricField.ricci j.succ l.succ x := by
    unfold MetricField.scalarCurvature
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, lm.toMetricField_inv_00 hx]
    have h0i : ∑ l : Fin m, lm.toMetricField.inv x 0 l.succ * lm.toMetricField.ricci 0 l.succ x = 0 :=
      Finset.sum_eq_zero fun l _ => by rw [lm.toMetricField_inv_0i hx l, zero_mul]
    rw [h0i, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_succ, lm.toMetricField_inv_i0 hx j, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun l _ => by rw [lm.toMetricField_inv_ij hx j l]
  have hRic_split : ∀ j l : Fin m,
      lm.toMetricField.ricci j.succ l.succ x =
        lm.toMetricField.riemann 0 j.succ 0 l.succ x +
          ∑ i : Fin m, lm.toMetricField.riemann i.succ j.succ i.succ l.succ x := fun j l => by
    unfold MetricField.ricci
    exact Fin.sum_univ_succ _
  have hspatial :
      ∑ j : Fin m, ∑ l : Fin m,
          lm.hInv x j l * ∑ i : Fin m, lm.toMetricField.riemann i.succ j.succ i.succ l.succ x =
        (lm.sliceMetric (x 0)).scalarCurvature (Fin.tail x) +
          s * (lm.extCurvNormSq x - (lm.meanCurv x) ^ 2) := by
    have hinner : ∀ j l : Fin m,
        ∑ i : Fin m, lm.toMetricField.riemann i.succ j.succ i.succ l.succ x =
          (lm.sliceMetric (x 0)).ricci j l (Fin.tail x) +
            s * (∑ i : Fin m, lm.extCurvMixed i l x * lm.extCurv j i x -
                 lm.meanCurv x * lm.extCurv j l x) := by
      intro j l
      simp_rw [lm.gauss_equation_riemann hx hg, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib, ← Finset.sum_mul]
      rfl
    simp_rw [hinner, mul_add, Finset.sum_add_distrib]
    congr 1
    · unfold MetricField.scalarCurvature
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      rw [lm.sliceMetric_inv_eq (x 0) (Fin.tail x), Fin.cons_self_tail]
    · have hfactor :
          ∑ j : Fin m, ∑ l : Fin m,
              lm.hInv x j l * (s * (∑ i : Fin m, lm.extCurvMixed i l x * lm.extCurv j i x -
                lm.meanCurv x * lm.extCurv j l x)) =
            s * ((∑ j : Fin m, ∑ l : Fin m, ∑ i : Fin m,
                  lm.hInv x j l * (lm.extCurvMixed i l x * lm.extCurv j i x)) -
                 lm.meanCurv x * ∑ j : Fin m, ∑ l : Fin m, lm.hInv x j l * lm.extCurv j l x) := by
        simp_rw [← mul_assoc, mul_comm _ s, mul_assoc, ← Finset.mul_sum]
        congr 1
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      rw [hfactor]
      congr 1
      have hnorm :
          ∑ j : Fin m, ∑ l : Fin m, ∑ i : Fin m,
              lm.hInv x j l * (lm.extCurvMixed i l x * lm.extCurv j i x) =
            lm.extCurvNormSq x := by
        calc
          ∑ j : Fin m, ∑ l : Fin m, ∑ i : Fin m,
              lm.hInv x j l * (lm.extCurvMixed i l x * lm.extCurv j i x)
            = ∑ l : Fin m, ∑ j : Fin m, ∑ i : Fin m,
                lm.hInv x j l * (lm.extCurvMixed i l x * lm.extCurv j i x) := Finset.sum_comm
          _ = ∑ l : Fin m, ∑ i : Fin m, ∑ j : Fin m,
                lm.hInv x j l * (lm.extCurvMixed i l x * lm.extCurv j i x) :=
              Finset.sum_congr rfl fun l _ => Finset.sum_comm
          _ = ∑ i : Fin m, ∑ l : Fin m,
                lm.extCurvMixed i l x * ∑ j : Fin m, lm.hInv x l j * lm.extCurv j i x := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [lm.hInv_symm_apply hx j l]
              ring
          _ = lm.extCurvNormSq x := rfl
      have htr : ∑ j : Fin m, ∑ l : Fin m, lm.hInv x j l * lm.extCurv j l x = lm.meanCurv x := by
        unfold meanCurv extCurvMixed
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        rw [lm.extCurv_symm hx j l]
      rw [hnorm, htr]
      ring
  rw [hR]
  simp_rw [hRic_split, mul_add, Finset.sum_add_distrib]
  rw [lm.sum_hInv_riemann_0j0l hx hg, hspatial]
  ring

/-- **Hamiltonian constraint** (Gauss contraction for `G_{00}`) with a general lapse:
`G_{00} = (N² / 2) * (-s * \hat{R} + K² - K_{ij} K^{ij})`. -/
theorem hamiltonian_constraint {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 2) :
    lm.toMetricField.einstein 0 0 x =
      ((lm.N x) ^ 2 / 2) * (-s * (lm.sliceMetric (x 0)).scalarCurvature (Fin.tail x) +
        (lm.meanCurv x) ^ 2 - lm.extCurvNormSq x) := by
  have hN : lm.N x ≠ 0 := lm.N_ne_zero hx
  have hss := lm.s_mul_s
  unfold MetricField.einstein
  rw [lm.toMetricField_val_00, lm.scalarCurvature_eq_ricci_00 hx hg]
  have hcancel :
      (1 / 2 : ℝ) * (s * (lm.N x) ^ 2) * ((2 * s / (lm.N x) ^ 2) * lm.toMetricField.ricci 0 0 x) =
        lm.toMetricField.ricci 0 0 x := by
    calc
      (1 / 2 : ℝ) * (s * (lm.N x) ^ 2) * ((2 * s / (lm.N x) ^ 2) * lm.toMetricField.ricci 0 0 x)
        = (s * s) * lm.toMetricField.ricci 0 0 x := by field_simp [hN]
      _ = lm.toMetricField.ricci 0 0 x := by rw [hss, one_mul]
  linear_combination
    -hcancel - ((lm.N x) ^ 2 / 2) * (lm.extCurvNormSq x - (lm.meanCurv x) ^ 2) * hss

/-- Explicit Lorentzian (`s = -1`) corollary for the Hamiltonian constraint:
`G_{00} = (N² / 2) * (\hat{R} + K² - K_{ij} K^{ij})`. -/
theorem hamiltonian_constraint_lorentzian (lm : LapseMetric m (-1)) {x : Fin (m + 1) → ℝ}
    (hx : x ∈ lm.domain) (hg : lm.toMetricField.IsSmooth 2) :
    lm.toMetricField.einstein 0 0 x =
      ((lm.N x) ^ 2 / 2) * ((lm.sliceMetric (x 0)).scalarCurvature (Fin.tail x) +
        (lm.meanCurv x) ^ 2 - lm.extCurvNormSq x) := by
  rw [lm.hamiltonian_constraint hx hg]
  ring

/-- Contracting `h^{jk}` with `\hat{\nabla}_i K_{jk}` gives `∂_{i+1} K` (`C^2` metric). -/
theorem sum_hInv_covDeriv_extCurv {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 2) (i : Fin m) :
    ∑ j : Fin m, ∑ k : Fin m,
        lm.hInv x j k *
          (lm.sliceMetric (x 0)).covDerivTensor02
            (fun z a b => lm.extCurv a b (Fin.cons (x 0) z)) i j k (Fin.tail x) =
      partialDeriv i.succ lm.meanCurv x := by
  have hg1 : lm.toMetricField.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have hs1 : (lm.sliceMetric (x 0)).IsSmooth 1 := lm.sliceMetric_isSmooth hg1 (x 0)
  have hx_slice : Fin.tail x ∈ (lm.sliceMetric (x 0)).domain := lm.mem_sliceMetric_domain hx
  have hdiffK : ∀ a b : Fin m,
      DifferentiableAt ℝ (fun z => lm.extCurv a b (Fin.cons (x 0) z)) (Fin.tail x) := by
    intro a b
    have h1 : DifferentiableAt ℝ (lm.extCurv a b) (Fin.cons (x 0) (Fin.tail x)) := by
      simpa [Fin.cons_self_tail] using lm.differentiableAt_extCurv hx hg a b
    exact h1.comp (Fin.tail x)
      (GaussianNormalMetric.hasFDerivAt_cons (x 0) (Fin.tail x)).differentiableAt
  have hpdK :
      partialDeriv i.succ lm.meanCurv x =
        ∑ j : Fin m, ∑ k : Fin m,
          (partialDeriv i (fun z => (lm.sliceMetric (x 0)).inv z j k) (Fin.tail x) *
              lm.extCurv k j x +
           lm.hInv x j k *
              partialDeriv i (fun z => lm.extCurv j k (Fin.cons (x 0) z)) (Fin.tail x)) := by
    rw [← GaussianNormalMetric.partialDeriv_comp_cons_tail i (lm.differentiableAt_meanCurv hx hg)]
    have hmean_eq : (fun z => lm.meanCurv (Fin.cons (x 0) z)) =
        fun z => ∑ j : Fin m, ∑ k : Fin m,
          (lm.sliceMetric (x 0)).inv z j k * lm.extCurv k j (Fin.cons (x 0) z) := rfl
    rw [hmean_eq]
    rw [partialDeriv_sum Finset.univ i (fun j _ => DifferentiableAt.fun_sum fun k _ =>
      ((lm.sliceMetric (x 0)).differentiableAt_inv hx_slice le_rfl hs1 j k).fun_mul (hdiffK k j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [partialDeriv_sum Finset.univ i (fun k _ =>
      ((lm.sliceMetric (x 0)).differentiableAt_inv hx_slice le_rfl hs1 j k).fun_mul (hdiffK k j))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [partialDeriv_mul i ((lm.sliceMetric (x 0)).differentiableAt_inv hx_slice le_rfl hs1 j k)
          (hdiffK k j),
        lm.sliceMetric_inv_eq (x 0) (Fin.tail x), Fin.cons_self_tail]
    congr 2
    exact partialDeriv_congr_on i (lm.sliceMetric (x 0)).isOpen_domain hx_slice fun z hz =>
      lm.extCurv_symm hz k j
  rw [hpdK]
  simp_rw [Finset.sum_add_distrib]
  have hdinv :
      ∑ j : Fin m, ∑ k : Fin m,
          partialDeriv i (fun z => (lm.sliceMetric (x 0)).inv z j k) (Fin.tail x) *
            lm.extCurv k j x =
        - (∑ j : Fin m, ∑ k : Fin m, lm.hInv x j k *
            ∑ p : Fin m, (lm.sliceMetric (x 0)).christoffel p i j (Fin.tail x) *
              lm.extCurv p k x) -
        (∑ j : Fin m, ∑ k : Fin m, lm.hInv x j k *
            ∑ p : Fin m, (lm.sliceMetric (x 0)).christoffel p i k (Fin.tail x) *
              lm.extCurv j p x) := by
    have hsplit : ∀ j k : Fin m,
        partialDeriv i (fun z => (lm.sliceMetric (x 0)).inv z j k) (Fin.tail x) *
            lm.extCurv k j x =
          - (∑ p : Fin m, (lm.sliceMetric (x 0)).christoffel j i p (Fin.tail x) *
              lm.hInv x p k * lm.extCurv k j x) -
            (∑ p : Fin m, (lm.sliceMetric (x 0)).christoffel k i p (Fin.tail x) *
              lm.hInv x j p * lm.extCurv k j x) := by
      intro j k
      rw [(lm.sliceMetric (x 0)).partialDeriv_inv_eq_christoffel hx_slice hs1 i j k]
      simp_rw [lm.sliceMetric_inv_eq (x 0) (Fin.tail x), Fin.cons_self_tail,
        sub_mul, neg_mul, Finset.sum_mul]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    congr 1
    · congr 1
      calc
        ∑ j : Fin m, ∑ k : Fin m, ∑ p : Fin m,
            (lm.sliceMetric (x 0)).christoffel j i p (Fin.tail x) *
              lm.hInv x p k * lm.extCurv k j x
          = ∑ j : Fin m, ∑ p : Fin m, ∑ k : Fin m,
              (lm.sliceMetric (x 0)).christoffel j i p (Fin.tail x) *
                lm.hInv x p k * lm.extCurv k j x :=
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ p : Fin m, ∑ j : Fin m, ∑ k : Fin m,
              (lm.sliceMetric (x 0)).christoffel j i p (Fin.tail x) *
                lm.hInv x p k * lm.extCurv k j x := Finset.sum_comm
        _ = ∑ p : Fin m, ∑ k : Fin m, ∑ j : Fin m,
              lm.hInv x p k * ((lm.sliceMetric (x 0)).christoffel j i p (Fin.tail x) *
                lm.extCurv j k x) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
            rw [lm.extCurv_symm hx k j]
            ring
        _ = ∑ j : Fin m, ∑ k : Fin m, lm.hInv x j k *
              ∑ p : Fin m, (lm.sliceMetric (x 0)).christoffel p i j (Fin.tail x) *
                lm.extCurv p k x :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
              (Finset.mul_sum ..).symm
    · calc
        ∑ j : Fin m, ∑ k : Fin m, ∑ p : Fin m,
            (lm.sliceMetric (x 0)).christoffel k i p (Fin.tail x) *
              lm.hInv x j p * lm.extCurv k j x
          = ∑ j : Fin m, ∑ p : Fin m, ∑ k : Fin m,
              lm.hInv x j p * ((lm.sliceMetric (x 0)).christoffel k i p (Fin.tail x) *
                lm.extCurv j k x) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
            rw [lm.extCurv_symm hx k j]
            ring
        _ = ∑ j : Fin m, ∑ k : Fin m, lm.hInv x j k *
              ∑ p : Fin m, (lm.sliceMetric (x 0)).christoffel p i k (Fin.tail x) *
                lm.extCurv j p x :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
              (Finset.mul_sum ..).symm
  rw [hdinv]
  unfold MetricField.covDerivTensor02
  simp_rw [Fin.cons_self_tail, mul_sub, Finset.sum_sub_distrib]
  ring

/-- **Momentum constraint** (Codazzi contraction for `G_{0, i+1}`) with a general lapse:
`G_{0, i+1} = N ((\hat{\nabla} · K)_i - ∂_{i+1} K)`. -/
theorem momentum_constraint {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 2) (i : Fin m) :
    lm.toMetricField.einstein 0 i.succ x =
      lm.N x * ((lm.sliceMetric (x 0)).divTensor02
          (fun y a b => lm.extCurv a b (Fin.cons (x 0) y)) i (Fin.tail x) -
        partialDeriv i.succ lm.meanCurv x) := by
  unfold MetricField.einstein
  rw [lm.toMetricField_val_0i, mul_zero, sub_zero, lm.toMetricField.ricci_symm hx hg 0 i.succ]
  unfold MetricField.ricci
  rw [Fin.sum_univ_succ]
  have h00 : lm.toMetricField.riemann 0 i.succ 0 0 x = 0 := by
    have h := lm.toMetricField.riemann_antisymm_last 0 i.succ 0 0 x
    linarith
  rw [h00, zero_add]
  have hterm : ∀ j : Fin m,
      lm.toMetricField.riemann j.succ i.succ j.succ 0 x =
        lm.N x * ∑ k : Fin m, lm.hInv x j k *
          ((lm.sliceMetric (x 0)).covDerivTensor02
             (fun z a b => lm.extCurv a b (Fin.cons (x 0) z)) k j i (Fin.tail x) -
           (lm.sliceMetric (x 0)).covDerivTensor02
             (fun z a b => lm.extCurv a b (Fin.cons (x 0) z)) i j k (Fin.tail x)) := by
    intro j
    rw [← lm.toMetricField.sum_inv_mul_riemannLower hx j.succ i.succ j.succ 0,
        Fin.sum_univ_succ, lm.toMetricField_inv_i0 hx j, zero_mul, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lm.toMetricField_inv_ij hx j k]
    have hsym : lm.toMetricField.riemannLower k.succ i.succ j.succ 0 x =
        -lm.toMetricField.riemannLower 0 j.succ k.succ i.succ x := by
      rw [lm.toMetricField.riemannLower_pair_symm hx hg k.succ i.succ j.succ 0,
          lm.toMetricField.riemannLower_antisymm_first hx hg j.succ 0 k.succ i.succ]
    rw [hsym, lm.codazzi_equation hx hg j k i]
    ring
  simp_rw [hterm, ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  rw [lm.sum_hInv_covDeriv_extCurv hx hg i]
  have hdiv :
      (lm.sliceMetric (x 0)).divTensor02
        (fun y a b => lm.extCurv a b (Fin.cons (x 0) y)) i (Fin.tail x) =
      ∑ j : Fin m, ∑ k : Fin m, lm.hInv x j k *
        (lm.sliceMetric (x 0)).covDerivTensor02
          (fun z a b => lm.extCurv a b (Fin.cons (x 0) z)) k j i (Fin.tail x) := by
    unfold MetricField.divTensor02
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [lm.sliceMetric_inv_eq (x 0) (Fin.tail x), Fin.cons_self_tail]
  rw [hdiv]
  ring

/-! ### Scalar curvature & Einstein–Hilbert density identity -/

/-- Ambient scalar curvature with a general lapse:
`R = \hat{R} - s (K² + K_{ij} K^{ij}) - (2 s / N) ∂_0 K - (2 / N) \hat{\Delta} N`. -/
theorem scalarCurvature_eq {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 2) :
    lm.toMetricField.scalarCurvature x =
      (lm.sliceMetric (x 0)).scalarCurvature (Fin.tail x) -
        s * ((lm.meanCurv x) ^ 2 + lm.extCurvNormSq x) -
        (2 * s / lm.N x) * partialDeriv 0 lm.meanCurv x -
        (2 / lm.N x) * lm.sliceLaplacianN x := by
  have hN : lm.N x ≠ 0 := lm.N_ne_zero hx
  have hss := lm.s_mul_s
  rw [lm.scalarCurvature_eq_ricci_00 hx hg, lm.ricci_00 hx hg]
  have hlap : (2 * s / (lm.N x) ^ 2) * (s * lm.N x * lm.sliceLaplacianN x) =
      (2 / lm.N x) * lm.sliceLaplacianN x := by
    calc
      (2 * s / (lm.N x) ^ 2) * (s * lm.N x * lm.sliceLaplacianN x)
        = (s * s) * ((2 / lm.N x) * lm.sliceLaplacianN x) := by field_simp [hN]
      _ = (2 / lm.N x) * lm.sliceLaplacianN x := by rw [hss, one_mul]
  have h1 : (2 * s / (lm.N x) ^ 2) * (-lm.N x * partialDeriv 0 lm.meanCurv x -
      (lm.N x) ^ 2 * lm.extCurvNormSq x - s * lm.N x * lm.sliceLaplacianN x) =
      -(2 * s / lm.N x) * partialDeriv 0 lm.meanCurv x - 2 * s * lm.extCurvNormSq x -
        (2 * s / (lm.N x) ^ 2) * (s * lm.N x * lm.sliceLaplacianN x) := by
    field_simp [hN]
  rw [h1, hlap]
  ring

/-- Time derivative of the slice volume density: `∂_0 (√|h|) = N K √|h|`. -/
theorem partialDeriv_zero_sliceVolDensity {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 1) :
    partialDeriv 0 (fun y => (lm.sliceMetric (y 0)).volDensity (Fin.tail y)) x =
      lm.N x * lm.meanCurv x * (lm.sliceMetric (x 0)).volDensity (Fin.tail x) := by
  have hN : lm.N x ≠ 0 := lm.N_ne_zero hx
  have hvol_h : (lm.sliceMetric (x 0)).volDensity (Fin.tail x) ≠ 0 :=
    (lm.sliceMetric (x 0)).volDensity_ne_zero (lm.mem_sliceMetric_domain hx)
  have hvw := lm.toMetricField.sum_christoffel_eq_div_volDensity hx hg 0
  have hsum : ∑ ρ : Fin (m + 1), lm.toMetricField.christoffel ρ 0 ρ x =
      partialDeriv 0 lm.N x / lm.N x + lm.N x * lm.meanCurv x := by
    rw [Fin.sum_univ_succ, lm.christoffel_000 hx hg]
    congr 1
    unfold meanCurv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => lm.christoffel_i0j hx i i
  have hpd_g : partialDeriv 0 lm.toMetricField.volDensity x =
      partialDeriv 0 lm.N x * (lm.sliceMetric (x 0)).volDensity (Fin.tail x) +
        lm.N x * partialDeriv 0 (fun y => (lm.sliceMetric (y 0)).volDensity (Fin.tail y)) x := by
    rw [partialDeriv_congr_on 0 lm.isOpen_domain hx (fun y hy => lm.volDensity_eq hy),
        partialDeriv_mul 0 (lm.differentiableAt_N hx le_rfl hg)
          (lm.differentiableAt_sliceVolDensity hx hg)]
  rw [hsum, hpd_g, lm.volDensity_eq hx] at hvw
  have hmul := congrArg (fun t => t * (lm.N x * (lm.sliceMetric (x 0)).volDensity (Fin.tail x))) hvw
  field_simp [hN, hvol_h] at hmul
  have hNmul : lm.N x * partialDeriv 0 (fun y => (lm.sliceMetric (y 0)).volDensity (Fin.tail y)) x =
      lm.N x * (lm.N x * lm.meanCurv x * (lm.sliceMetric (x 0)).volDensity (Fin.tail x)) := by
    linarith
  exact mul_left_cancel₀ hN hNmul

/-- **Einstein–Hilbert density identity** (ADM / Gibbons–Hawking–York bulk + boundary split):
`√|g| R = N √|h| (\hat{R} + s (K² - K_{ij} K^{ij})) - 2 s ∂_0 (√|h| K) - 2 ∑_i ∂_{i+1} (√|h| ∑_j h^{ij} ∂_{j+1} N)`. -/
theorem volDensity_mul_scalarCurvature_eq {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 2) :
    lm.toMetricField.volDensity x * lm.toMetricField.scalarCurvature x =
      lm.N x * (lm.sliceMetric (x 0)).volDensity (Fin.tail x) *
          ((lm.sliceMetric (x 0)).scalarCurvature (Fin.tail x) +
            s * ((lm.meanCurv x) ^ 2 - lm.extCurvNormSq x)) -
        2 * s * partialDeriv 0
          (fun y => (lm.sliceMetric (y 0)).volDensity (Fin.tail y) * lm.meanCurv y) x -
        2 * ∑ i : Fin m, partialDeriv i.succ
          (fun y => (lm.sliceMetric (y 0)).volDensity (Fin.tail y) *
            ∑ j : Fin m, lm.hInv y i j * partialDeriv j.succ lm.N y) x := by
  have hg1 : lm.toMetricField.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have hN : lm.N x ≠ 0 := lm.N_ne_zero hx
  rw [lm.volDensity_eq hx, lm.scalarCurvature_eq hx hg]
  have hpd0 :
      partialDeriv 0 (fun y => (lm.sliceMetric (y 0)).volDensity (Fin.tail y) * lm.meanCurv y) x =
        lm.N x * (lm.sliceMetric (x 0)).volDensity (Fin.tail x) * (lm.meanCurv x) ^ 2 +
          (lm.sliceMetric (x 0)).volDensity (Fin.tail x) * partialDeriv 0 lm.meanCurv x := by
    rw [partialDeriv_mul 0 (lm.differentiableAt_sliceVolDensity hx hg1)
          (lm.differentiableAt_meanCurv hx hg),
        lm.partialDeriv_zero_sliceVolDensity hx hg1]
    ring
  rw [hpd0, ← lm.volDensity_mul_sliceLaplacianN hx hg]
  field_simp [hN]
  ring

/-- Explicit Lorentzian (`s = -1`) Einstein–Hilbert density identity:
`√|g| R = N √|h| (\hat{R} + K_{ij} K^{ij} - K²) + 2 ∂_0 (√|h| K) - 2 ∑_i ∂_{i+1} (√|h| ∑_j h^{ij} ∂_{j+1} N)`. -/
theorem volDensity_mul_scalarCurvature_lorentzian (lm : LapseMetric m (-1))
    {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) (hg : lm.toMetricField.IsSmooth 2) :
    lm.toMetricField.volDensity x * lm.toMetricField.scalarCurvature x =
      lm.N x * (lm.sliceMetric (x 0)).volDensity (Fin.tail x) *
          ((lm.sliceMetric (x 0)).scalarCurvature (Fin.tail x) +
            lm.extCurvNormSq x - (lm.meanCurv x) ^ 2) +
        2 * partialDeriv 0
          (fun y => (lm.sliceMetric (y 0)).volDensity (Fin.tail y) * lm.meanCurv y) x -
        2 * ∑ i : Fin m, partialDeriv i.succ
          (fun y => (lm.sliceMetric (y 0)).volDensity (Fin.tail y) *
            ∑ j : Fin m, lm.hInv y i j * partialDeriv j.succ lm.N y) x := by
  rw [lm.volDensity_mul_scalarCurvature_eq hx hg]
  ring

end LapseMetric

/-! ### Recovery of Gaussian-normal theorems at `N = 1` -/

namespace GaussianNormalMetric

variable {m : ℕ} {s : ℝ} (gn : GaussianNormalMetric m s)

/-- The lapse function of `gn.toLapseMetric` is identically `1`. -/
theorem toLapseMetric_N (x : Fin (m + 1) → ℝ) : gn.toLapseMetric.N x = 1 := rfl

/-- The slice Laplacian of the constant unit lapse `N = 1` vanishes identically. -/
theorem toLapseMetric_sliceLaplacianN (x : Fin (m + 1) → ℝ) :
    gn.toLapseMetric.sliceLaplacianN x = 0 := by
  unfold LapseMetric.sliceLaplacianN MetricField.covDerivVector
  refine Finset.sum_eq_zero fun i _ => ?_
  have hzero : (fun y : Fin m → ℝ =>
      ∑ j : Fin m, (gn.toLapseMetric.sliceMetric (x 0)).inv y i j *
        partialDeriv j.succ gn.toLapseMetric.N (Fin.cons (x 0) y)) = fun _ => 0 := by
    ext y
    exact Finset.sum_eq_zero fun j _ => by
      change (gn.toLapseMetric.sliceMetric (x 0)).inv y i j *
        partialDeriv j.succ (fun _ => (1 : ℝ)) (Fin.cons (x 0) y) = 0
      rw [partialDeriv_const, mul_zero]
  rw [hzero, partialDeriv_const, zero_add]
  exact Finset.sum_eq_zero fun k _ => by
    dsimp only
    have hk : ∑ j : Fin m, (gn.toLapseMetric.sliceMetric (x 0)).inv (Fin.tail x) k j *
        partialDeriv j.succ gn.toLapseMetric.N (Fin.cons (x 0) (Fin.tail x)) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        change (gn.toLapseMetric.sliceMetric (x 0)).inv (Fin.tail x) k j *
          partialDeriv j.succ (fun _ => (1 : ℝ)) (Fin.cons (x 0) (Fin.tail x)) = 0
        rw [partialDeriv_const, mul_zero]
    rw [hk, mul_zero]

/-- Specializing `LapseMetric.gauss_equation` to `gn.toLapseMetric` (`N = 1`) recovers the
Gaussian-normal Gauss equation. -/
theorem toLapseMetric_gauss_equation {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (hg : gn.toMetricField.IsSmooth 2) (i j k l : Fin m) :
    gn.toMetricField.riemannLower i.succ j.succ k.succ l.succ x =
      (gn.sliceMetric (x 0)).riemannLower i j k l (Fin.tail x) +
        s * (gn.extCurv i l x * gn.extCurv j k x -
             gn.extCurv i k x * gn.extCurv j l x) := by
  have hg' : gn.toLapseMetric.toMetricField.IsSmooth 2 := by
    rwa [gn.toLapseMetric_toMetricField]
  have h := gn.toLapseMetric.gauss_equation hx hg' i j k l
  simpa [gn.toLapseMetric_toMetricField, gn.toLapseMetric_sliceMetric,
    gn.toLapseMetric_extCurv] using h

/-- Specializing `LapseMetric.codazzi_equation` to `gn.toLapseMetric` (`N = 1`) recovers the
Gaussian-normal Codazzi equation. -/
theorem toLapseMetric_codazzi_equation {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (hg : gn.toMetricField.IsSmooth 2) (i j k : Fin m) :
    gn.toMetricField.riemannLower 0 i.succ j.succ k.succ x =
      (gn.sliceMetric (x 0)).covDerivTensor02
        (fun z a b => gn.extCurv a b (Fin.cons (x 0) z)) k i j (Fin.tail x) -
      (gn.sliceMetric (x 0)).covDerivTensor02
        (fun z a b => gn.extCurv a b (Fin.cons (x 0) z)) j i k (Fin.tail x) := by
  have hg' : gn.toLapseMetric.toMetricField.IsSmooth 2 := by
    rwa [gn.toLapseMetric_toMetricField]
  have h := gn.toLapseMetric.codazzi_equation hx hg' i j k
  simpa [gn.toLapseMetric_N, gn.toLapseMetric_toMetricField, gn.toLapseMetric_sliceMetric,
    gn.toLapseMetric_extCurv] using h

/-- Specializing `LapseMetric.ricci_00` to `gn.toLapseMetric` (`N = 1`) recovers the
Gaussian-normal `R_{00}` evolution equation. -/
theorem toLapseMetric_ricci_00 {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (hg : gn.toMetricField.IsSmooth 2) :
    gn.toMetricField.ricci 0 0 x =
      -partialDeriv 0 gn.meanCurv x - gn.extCurvNormSq x := by
  have hg' : gn.toLapseMetric.toMetricField.IsSmooth 2 := by
    rwa [gn.toLapseMetric_toMetricField]
  have h := gn.toLapseMetric.ricci_00 hx hg'
  rw [gn.toLapseMetric_sliceLaplacianN x] at h
  simpa [gn.toLapseMetric_N, gn.toLapseMetric_toMetricField, gn.toLapseMetric_meanCurv,
    gn.toLapseMetric_extCurvNormSq] using h

/-- Specializing `LapseMetric.hamiltonian_constraint` to `gn.toLapseMetric` (`N = 1`) recovers the
Gaussian-normal Hamiltonian constraint. -/
theorem toLapseMetric_hamiltonian_constraint {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (hg : gn.toMetricField.IsSmooth 2) :
    gn.toMetricField.einstein 0 0 x =
      (1 / 2 : ℝ) * (-s * (gn.sliceMetric (x 0)).scalarCurvature (Fin.tail x) +
        (gn.meanCurv x) ^ 2 - gn.extCurvNormSq x) := by
  have hg' : gn.toLapseMetric.toMetricField.IsSmooth 2 := by
    rwa [gn.toLapseMetric_toMetricField]
  have h := gn.toLapseMetric.hamiltonian_constraint hx hg'
  simpa [gn.toLapseMetric_N, gn.toLapseMetric_toMetricField, gn.toLapseMetric_sliceMetric,
    gn.toLapseMetric_meanCurv, gn.toLapseMetric_extCurvNormSq] using h

/-- Specializing `LapseMetric.momentum_constraint` to `gn.toLapseMetric` (`N = 1`) recovers the
Gaussian-normal momentum constraint. -/
theorem toLapseMetric_momentum_constraint {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (hg : gn.toMetricField.IsSmooth 2) (i : Fin m) :
    gn.toMetricField.einstein 0 i.succ x =
      (gn.sliceMetric (x 0)).divTensor02
        (fun y a b => gn.extCurv a b (Fin.cons (x 0) y)) i (Fin.tail x) -
      partialDeriv i.succ gn.meanCurv x := by
  have hg' : gn.toLapseMetric.toMetricField.IsSmooth 2 := by
    rwa [gn.toLapseMetric_toMetricField]
  have h := gn.toLapseMetric.momentum_constraint hx hg' i
  simpa [gn.toLapseMetric_N, gn.toLapseMetric_toMetricField, gn.toLapseMetric_sliceMetric,
    gn.toLapseMetric_extCurv, gn.toLapseMetric_meanCurv] using h

end GaussianNormalMetric

end PseudoRiemannian
