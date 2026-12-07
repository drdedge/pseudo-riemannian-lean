import PseudoRiemannian.Hypersurface.GaussianNormal

/-!
# Gauss, Codazzi, and Mainardi equations in Gaussian normal coordinates

This file proves the fundamental hypersurface curvature equations for a `C^2` metric in
Gaussian normal coordinates `gn : GaussianNormalMetric m s` (`s² = 1`), relating the
`(m + 1)`-dimensional ambient curvature to the intrinsic curvature of the `m`-dimensional
slice `gn.sliceMetric (x 0)` and the extrinsic curvature `K_{ij} = ½ ∂_0 h_{ij}`:

* **Gauss equation** (`gauss_equation_riemann`, `gauss_equation`):
  - `R^{i+1}_{j+1, k+1, l+1} = \hat{R}^i_{jkl} + s (K^i_l K_{jk} - K^i_k K_{jl})`
  - `R_{i+1, j+1, k+1, l+1} = \hat{R}_{ijkl} + s (K_{il} K_{jk} - K_{ik} K_{jl})`
* **Codazzi equation** (`codazzi_equation_riemann`, `codazzi_equation`):
  - `R^0_{i+1, j+1, k+1} = s (\hat{\nabla}_k K_{ij} - \hat{\nabla}_j K_{ik})`
  - `R_{0, i+1, j+1, k+1} = \hat{\nabla}_k K_{ij} - \hat{\nabla}_j K_{ik}`
* **Mainardi / Ricci evolution equations** (`riemann_i0j0`, `riemann_0i0j`, `riemannLower_0i0j`,
  `ricci_00_eq`):
  - `R^{i+1}_{0, j+1, 0} = -∂_0 K^i_j - ∑ k, K^i_k K^k_j`
  - `R_{0, i+1, 0, j+1} = -∂_0 K_{ij} + ∑ k, K_{ik} K^k_j`
  - `R_{00} = -∂_0 K - K_{ij} K^{ij}`
-/

namespace PseudoRiemannian

open scoped ContDiff

namespace GaussianNormalMetric

variable {m : ℕ} {s : ℝ} (gn : GaussianNormalMetric m s)

/-- Spatial partial derivative of an ambient spatial Christoffel symbol `Γ^{i+1}_{j+1, k+1}`
equals the corresponding slice partial derivative of `\hat{Γ}^i_{jk}`. -/
theorem partialDeriv_christoffel_ijk {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (hg : gn.toMetricField.IsSmooth 2) (p i j k : Fin m) :
    partialDeriv p.succ (gn.toMetricField.christoffel i.succ j.succ k.succ) x =
      partialDeriv p ((gn.sliceMetric (x 0)).christoffel i j k) (Fin.tail x) := by
  have hg1 : gn.toMetricField.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have hdiff : DifferentiableAt ℝ (gn.toMetricField.christoffel i.succ j.succ k.succ) x :=
    gn.toMetricField.differentiableAt_christoffel hx hg i.succ j.succ k.succ
  rw [← partialDeriv_comp_cons_tail p hdiff]
  refine partialDeriv_congr_on p (gn.sliceMetric (x 0)).isOpen_domain
    (gn.mem_sliceMetric_domain hx) fun z hz => ?_
  have h := gn.christoffel_ijk hz hg1 i j k
  simpa using h

/-- **Gauss equation** in `(1, 3)` form:
`R^{i+1}_{j+1, k+1, l+1} = \hat{R}^i_{jkl} + s (K^i_l K_{jk} - K^i_k K_{jl})`. -/
theorem gauss_equation_riemann {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (hg : gn.toMetricField.IsSmooth 2) (i j k l : Fin m) :
    gn.toMetricField.riemann i.succ j.succ k.succ l.succ x =
      (gn.sliceMetric (x 0)).riemann i j k l (Fin.tail x) +
        s * (gn.extCurvMixed i l x * gn.extCurv j k x -
             gn.extCurvMixed i k x * gn.extCurv j l x) := by
  have hg1 : gn.toMetricField.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  unfold MetricField.riemann
  rw [gn.partialDeriv_christoffel_ijk hx hg k i l j,
      gn.partialDeriv_christoffel_ijk hx hg l i k j,
      Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hsum1 :
      ∑ p : Fin m,
        gn.toMetricField.christoffel i.succ k.succ p.succ x *
          gn.toMetricField.christoffel p.succ l.succ j.succ x =
      ∑ p : Fin m,
        (gn.sliceMetric (x 0)).christoffel i k p (Fin.tail x) *
          (gn.sliceMetric (x 0)).christoffel p l j (Fin.tail x) :=
    Finset.sum_congr rfl fun p _ => by
      rw [gn.christoffel_ijk hx hg1 i k p, gn.christoffel_ijk hx hg1 p l j]
  have hsum2 :
      ∑ p : Fin m,
        gn.toMetricField.christoffel i.succ l.succ p.succ x *
          gn.toMetricField.christoffel p.succ k.succ j.succ x =
      ∑ p : Fin m,
        (gn.sliceMetric (x 0)).christoffel i l p (Fin.tail x) *
          (gn.sliceMetric (x 0)).christoffel p k j (Fin.tail x) :=
    Finset.sum_congr rfl fun p _ => by
      rw [gn.christoffel_ijk hx hg1 i l p, gn.christoffel_ijk hx hg1 p k j]
  rw [hsum1, hsum2,
      gn.christoffel_ij0 hx i k, gn.christoffel_0ij hx l j,
      gn.christoffel_ij0 hx i l, gn.christoffel_0ij hx k j,
      gn.extCurv_symm hx l j, gn.extCurv_symm hx k j]
  ring

/-- **Gauss equation** in `(0, 4)` lowered form:
`R_{i+1, j+1, k+1, l+1} = \hat{R}_{ijkl} + s (K_{il} K_{jk} - K_{ik} K_{jl})`. -/
theorem gauss_equation {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (hg : gn.toMetricField.IsSmooth 2) (i j k l : Fin m) :
    gn.toMetricField.riemannLower i.succ j.succ k.succ l.succ x =
      (gn.sliceMetric (x 0)).riemannLower i j k l (Fin.tail x) +
        s * (gn.extCurv i l x * gn.extCurv j k x -
             gn.extCurv i k x * gn.extCurv j l x) := by
  unfold MetricField.riemannLower
  rw [Fin.sum_univ_succ, gn.toMetricField_val_i0, zero_mul, zero_add]
  have hterm : ∀ a : Fin m,
      gn.toMetricField.val x i.succ a.succ *
        gn.toMetricField.riemann a.succ j.succ k.succ l.succ x =
      (gn.sliceMetric (x 0)).val (Fin.tail x) i a *
        (gn.sliceMetric (x 0)).riemann a j k l (Fin.tail x) +
      s * ((gn.h x i a * gn.extCurvMixed a l x) * gn.extCurv j k x -
           (gn.h x i a * gn.extCurvMixed a k x) * gn.extCurv j l x) := by
    intro a
    rw [gn.toMetricField_val_ij, gn.gauss_equation_riemann hx hg a j k l]
    have hval : (gn.sliceMetric (x 0)).val (Fin.tail x) i a = gn.h x i a := by
      change gn.h (Fin.cons (x 0) (Fin.tail x)) i a = gn.h x i a
      rw [Fin.cons_self_tail]
    rw [hval]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, gn.sum_h_mul_extCurvMixed hx i l, gn.sum_h_mul_extCurvMixed hx i k]

/-- **Codazzi equation** in `(1, 3)` form:
`R^0_{i+1, j+1, k+1} = s (\hat{\nabla}_k K_{ij} - \hat{\nabla}_j K_{ik})`. -/
theorem codazzi_equation_riemann {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (hg : gn.toMetricField.IsSmooth 2) (i j k : Fin m) :
    gn.toMetricField.riemann 0 i.succ j.succ k.succ x =
      s * ((gn.sliceMetric (x 0)).covDerivTensor02
             (fun z a b => gn.extCurv a b (Fin.cons (x 0) z)) k i j (Fin.tail x) -
           (gn.sliceMetric (x 0)).covDerivTensor02
             (fun z a b => gn.extCurv a b (Fin.cons (x 0) z)) j i k (Fin.tail x)) := by
  have hg1 : gn.toMetricField.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have hx_slice : Fin.tail x ∈ (gn.sliceMetric (x 0)).domain := gn.mem_sliceMetric_domain hx
  unfold MetricField.riemann
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ,
      gn.christoffel_0i0 hx j, gn.christoffel_0i0 hx k, zero_mul, zero_mul, zero_add, zero_add]
  have hd1 :
      partialDeriv j.succ (gn.toMetricField.christoffel 0 k.succ i.succ) x =
        -s * partialDeriv j (fun z => gn.extCurv i k (Fin.cons (x 0) z)) (Fin.tail x) := by
    rw [partialDeriv_congr_on j.succ gn.isOpen_domain hx (fun y hy => gn.christoffel_0ij hy k i)]
    rw [partialDeriv_const_mul j.succ (-s) (gn.differentiableAt_extCurv hx hg k i)]
    rw [partialDeriv_congr_on j.succ gn.isOpen_domain hx (fun y hy => gn.extCurv_symm hy k i)]
    rw [← partialDeriv_comp_cons_tail j (gn.differentiableAt_extCurv hx hg i k)]
  have hd2 :
      partialDeriv k.succ (gn.toMetricField.christoffel 0 j.succ i.succ) x =
        -s * partialDeriv k (fun z => gn.extCurv i j (Fin.cons (x 0) z)) (Fin.tail x) := by
    rw [partialDeriv_congr_on k.succ gn.isOpen_domain hx (fun y hy => gn.christoffel_0ij hy j i)]
    rw [partialDeriv_const_mul k.succ (-s) (gn.differentiableAt_extCurv hx hg j i)]
    rw [partialDeriv_congr_on k.succ gn.isOpen_domain hx (fun y hy => gn.extCurv_symm hy j i)]
    rw [← partialDeriv_comp_cons_tail k (gn.differentiableAt_extCurv hx hg i j)]
  have hsum1 :
      ∑ p : Fin m,
        gn.toMetricField.christoffel 0 j.succ p.succ x *
          gn.toMetricField.christoffel p.succ k.succ i.succ x =
      -s * ∑ p : Fin m,
        (gn.sliceMetric (x 0)).christoffel p k i (Fin.tail x) * gn.extCurv p j x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [gn.christoffel_0ij hx j p, gn.christoffel_ijk hx hg1 p k i, gn.extCurv_symm hx j p]
    ring
  have hsum2 :
      ∑ p : Fin m,
        gn.toMetricField.christoffel 0 k.succ p.succ x *
          gn.toMetricField.christoffel p.succ j.succ i.succ x =
      -s * ∑ p : Fin m,
        (gn.sliceMetric (x 0)).christoffel p j i (Fin.tail x) * gn.extCurv p k x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [gn.christoffel_0ij hx k p, gn.christoffel_ijk hx hg1 p j i, gn.extCurv_symm hx k p]
    ring
  rw [hd1, hd2, hsum1, hsum2]
  unfold MetricField.covDerivTensor02
  simp only [Fin.cons_self_tail]
  have hsymm_cancel :
      ∑ p : Fin m, (gn.sliceMetric (x 0)).christoffel p k j (Fin.tail x) * gn.extCurv i p x =
      ∑ p : Fin m, (gn.sliceMetric (x 0)).christoffel p j k (Fin.tail x) * gn.extCurv i p x :=
    Finset.sum_congr rfl fun p _ => by
      rw [(gn.sliceMetric (x 0)).christoffel_symm hx_slice p k j]
  rw [hsymm_cancel]
  ring

/-- **Codazzi equation** in `(0, 4)` lowered form:
`R_{0, i+1, j+1, k+1} = \hat{\nabla}_k K_{ij} - \hat{\nabla}_j K_{ik}`. -/
theorem codazzi_equation {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (hg : gn.toMetricField.IsSmooth 2) (i j k : Fin m) :
    gn.toMetricField.riemannLower 0 i.succ j.succ k.succ x =
      (gn.sliceMetric (x 0)).covDerivTensor02
        (fun z a b => gn.extCurv a b (Fin.cons (x 0) z)) k i j (Fin.tail x) -
      (gn.sliceMetric (x 0)).covDerivTensor02
        (fun z a b => gn.extCurv a b (Fin.cons (x 0) z)) j i k (Fin.tail x) := by
  unfold MetricField.riemannLower
  rw [Fin.sum_univ_succ]
  simp only [toMetricField_val_00, toMetricField_val_0i, zero_mul, Finset.sum_const_zero, add_zero]
  rw [gn.codazzi_equation_riemann hx hg i j k, ← mul_assoc, gn.s_mul_s, one_mul]

/-- Mixed normal-spatial Riemann component (Mainardi equation):
`R^{i+1}_{0, j+1, 0} = -∂_0 K^i_j - ∑ k, K^i_k K^k_j`. -/
theorem riemann_i0j0 {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (i j : Fin m) :
    gn.toMetricField.riemann i.succ 0 j.succ 0 x =
      -partialDeriv 0 (gn.extCurvMixed i j) x -
        ∑ k : Fin m, gn.extCurvMixed i k x * gn.extCurvMixed k j x := by
  unfold MetricField.riemann
  have hd1 : partialDeriv j.succ (gn.toMetricField.christoffel i.succ 0 0) x = 0 := by
    rw [partialDeriv_congr_on j.succ gn.isOpen_domain hx (fun y hy => gn.christoffel_i00 hy i)]
    exact partialDeriv_const j.succ 0 x
  have hd2 : partialDeriv 0 (gn.toMetricField.christoffel i.succ j.succ 0) x =
      partialDeriv 0 (gn.extCurvMixed i j) x :=
    partialDeriv_congr_on 0 gn.isOpen_domain hx (fun y hy => gn.christoffel_ij0 hy i j)
  have hsum1 :
      ∑ lam : Fin (m + 1),
        gn.toMetricField.christoffel i.succ j.succ lam x *
          gn.toMetricField.christoffel lam 0 0 x = 0 := by
    rw [Fin.sum_univ_succ, gn.christoffel_000 hx, mul_zero, zero_add]
    exact Finset.sum_eq_zero fun k _ => by rw [gn.christoffel_i00 hx k, mul_zero]
  have hsum2 :
      ∑ lam : Fin (m + 1),
        gn.toMetricField.christoffel i.succ 0 lam x *
          gn.toMetricField.christoffel lam j.succ 0 x =
      ∑ k : Fin m, gn.extCurvMixed i k x * gn.extCurvMixed k j x := by
    rw [Fin.sum_univ_succ, gn.christoffel_i00 hx i, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gn.christoffel_i0j hx i k, gn.christoffel_ij0 hx k j]
  rw [hd1, hd2, hsum1, hsum2]
  ring

/-- Helper symmetry identity `∑ k, K_{jk} K^k_i = ∑ k, K_{ik} K^k_j` on `gn.domain`. -/
theorem sum_extCurv_mul_extCurvMixed_comm {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (i j : Fin m) :
    ∑ k : Fin m, gn.extCurv j k x * gn.extCurvMixed k i x =
      ∑ k : Fin m, gn.extCurv i k x * gn.extCurvMixed k j x := by
  unfold extCurvMixed
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [gn.hInv_symm_apply hx l k, gn.extCurv_symm hx j l, gn.extCurv_symm hx k i]
  ring

/-- `(1, 3)` Mainardi equation for `R^0_{i+1, 0, j+1}`:
`R^0_{i+1, 0, j+1} = -s ∂_0 K_{ij} + s ∑ k, K_{ik} K^k_j`. -/
theorem riemann_0i0j {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (hg : gn.toMetricField.IsSmooth 2) (i j : Fin m) :
    gn.toMetricField.riemann 0 i.succ 0 j.succ x =
      -s * partialDeriv 0 (gn.extCurv i j) x +
        s * ∑ k : Fin m, gn.extCurv i k x * gn.extCurvMixed k j x := by
  unfold MetricField.riemann
  have hd1 : partialDeriv 0 (gn.toMetricField.christoffel 0 j.succ i.succ) x =
      -s * partialDeriv 0 (gn.extCurv i j) x := by
    rw [partialDeriv_congr_on 0 gn.isOpen_domain hx (fun y hy => gn.christoffel_0ij hy j i)]
    rw [partialDeriv_const_mul 0 (-s) (gn.differentiableAt_extCurv hx hg j i)]
    rw [partialDeriv_congr_on 0 gn.isOpen_domain hx (fun y hy => gn.extCurv_symm hy j i)]
  have hd2 : partialDeriv j.succ (gn.toMetricField.christoffel 0 0 i.succ) x = 0 := by
    rw [partialDeriv_congr_on j.succ gn.isOpen_domain hx (fun y hy => gn.christoffel_00i hy i)]
    exact partialDeriv_const j.succ 0 x
  have hsum1 :
      ∑ lam : Fin (m + 1),
        gn.toMetricField.christoffel 0 0 lam x *
          gn.toMetricField.christoffel lam j.succ i.succ x = 0 := by
    rw [Fin.sum_univ_succ, gn.christoffel_000 hx, zero_mul, zero_add]
    exact Finset.sum_eq_zero fun k _ => by rw [gn.christoffel_00i hx k, zero_mul]
  have hsum2 :
      ∑ lam : Fin (m + 1),
        gn.toMetricField.christoffel 0 j.succ lam x *
          gn.toMetricField.christoffel lam 0 i.succ x =
      -s * ∑ k : Fin m, gn.extCurv i k x * gn.extCurvMixed k j x := by
    rw [Fin.sum_univ_succ, gn.christoffel_0i0 hx j, zero_mul, zero_add]
    rw [← gn.sum_extCurv_mul_extCurvMixed_comm hx i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gn.christoffel_0ij hx j k, gn.christoffel_i0j hx k i]
    ring
  rw [hd1, hd2, hsum1, hsum2]
  ring

/-- `(0, 4)` Mainardi equation for `R_{0, i+1, 0, j+1}`:
`R_{0, i+1, 0, j+1} = -∂_0 K_{ij} + ∑ k, K_{ik} K^k_j`. -/
theorem riemannLower_0i0j {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (hg : gn.toMetricField.IsSmooth 2) (i j : Fin m) :
    gn.toMetricField.riemannLower 0 i.succ 0 j.succ x =
      -partialDeriv 0 (gn.extCurv i j) x +
        ∑ k : Fin m, gn.extCurv i k x * gn.extCurvMixed k j x := by
  unfold MetricField.riemannLower
  rw [Fin.sum_univ_succ]
  simp only [toMetricField_val_00, toMetricField_val_0i, zero_mul, Finset.sum_const_zero, add_zero]
  rw [gn.riemann_0i0j hx hg i j]
  have hss := gn.s_mul_s
  linear_combination
    (-partialDeriv 0 (gn.extCurv i j) x + ∑ k : Fin m, gn.extCurv i k x * gn.extCurvMixed k j x) * hss

/-- **Ricci evolution equation** in the normal direction:
`R_{00} = -∂_0 K - K_{ij} K^{ij}` (valid for both `s = -1` and `s = +1`). -/
theorem ricci_00_eq {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (hg : gn.toMetricField.IsSmooth 2) :
    gn.toMetricField.ricci 0 0 x =
      -partialDeriv 0 gn.meanCurv x - gn.extCurvNormSq x := by
  unfold MetricField.ricci
  rw [Fin.sum_univ_succ]
  have h00 : gn.toMetricField.riemann 0 0 0 0 x = 0 := by
    have h := gn.toMetricField.riemann_antisymm_last 0 0 0 0 x
    linarith
  rw [h00, zero_add]
  have hsum :
      ∑ i : Fin m, gn.toMetricField.riemann i.succ 0 i.succ 0 x =
        - (∑ i : Fin m, partialDeriv 0 (gn.extCurvMixed i i) x) -
          ∑ i : Fin m, ∑ k : Fin m, gn.extCurvMixed i k x * gn.extCurvMixed k i x := by
    simp_rw [gn.riemann_i0j0 hx, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hsum]
  have hpd : partialDeriv 0 gn.meanCurv x =
      ∑ i : Fin m, partialDeriv 0 (gn.extCurvMixed i i) x := by
    unfold meanCurv
    exact partialDeriv_sum Finset.univ 0 fun i _ => gn.differentiableAt_extCurvMixed hx hg i i
  rw [hpd]
  rfl

end GaussianNormalMetric

end PseudoRiemannian
