import PseudoRiemannian.Hypersurface.Lapse

/-!
# Gauss and Codazzi equations with a general lapse function

This file proves helper calculus lemmas (`partialDeriv_inv_fun`, `partialDeriv_christoffel_ijk`)
and the Gauss and Codazzi equations (`gauss_equation_riemann`, `gauss_equation`,
`codazzi_equation_riemann`, `codazzi_equation`) for a `C^2` metric in hypersurface-orthogonal
coordinates with a general positive lapse `N(t, x) > 0` (`lm : LapseMetric m s`, `s² = 1`).
-/

namespace PseudoRiemannian

open scoped ContDiff

namespace LapseMetric

variable {m : ℕ} {s : ℝ} (lm : LapseMetric m s)

/-! ### Helper calculus lemmas -/

/-- Partial derivative of the reciprocal of a nonvanishing differentiable function. -/
theorem partialDeriv_inv_fun {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (μ : Fin n)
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

end LapseMetric

end PseudoRiemannian
