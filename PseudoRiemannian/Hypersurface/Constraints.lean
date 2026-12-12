import PseudoRiemannian.Hypersurface.GaussCodazzi

/-!
# Hamiltonian and momentum constraints (ADM / Einstein constraint equations)

This file derives the Einstein constraint equations in Gaussian normal coordinates
`gn : GaussianNormalMetric m s` (`s² = 1`) from the Gauss and Codazzi equations:

* **Hamiltonian constraint** (`hamiltonian_constraint`):
  `G_{00} = ½ (-s \hat{R} + K² - K_{ij} K^{ij})`
  (giving `G_{00} = ½ (\hat{R} + K² - K_{ij} K^{ij})` in Lorentzian signature `s = -1`,
   and `G_{00} = ½ (-\hat{R} + K² - K_{ij} K^{ij})` in Riemannian signature `s = +1`).
* **Momentum constraint** (`momentum_constraint`):
  `G_{0, i+1} = (\hat{\nabla} · K)_i - ∂_{i+1} K`,
  where `(\hat{\nabla} · K)_i = \hat{\nabla}^j K_{ji}` is the slice divergence of `K`.
-/

namespace PseudoRiemannian

open scoped ContDiff

namespace GaussianNormalMetric

variable {m : ℕ} {s : ℝ} (gn : GaussianNormalMetric m s)

/-- Contracting `h^{jl}` with `R^0_{j+1, 0, l+1}` yields `s * R_{00}` (`C^2` metric). -/
theorem sum_hInv_riemann_0j0l {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (hg : gn.toMetricField.IsSmooth 2) :
    ∑ j : Fin m, ∑ l : Fin m,
        gn.hInv x j l * gn.toMetricField.riemann 0 j.succ 0 l.succ x =
      s * gn.toMetricField.ricci 0 0 x := by
  have h1 : ∀ j l : Fin m,
      gn.toMetricField.riemann 0 j.succ 0 l.succ x =
        s * gn.toMetricField.riemannLower j.succ 0 l.succ 0 x := by
    intro j l
    have hlow : gn.toMetricField.riemannLower 0 j.succ 0 l.succ x =
        s * gn.toMetricField.riemann 0 j.succ 0 l.succ x := by
      unfold MetricField.riemannLower
      rw [Fin.sum_univ_succ]
      simp only [toMetricField_val_00, toMetricField_val_0i, zero_mul, Finset.sum_const_zero,
        add_zero]
    have hsym : gn.toMetricField.riemannLower 0 j.succ 0 l.succ x =
        gn.toMetricField.riemannLower j.succ 0 l.succ 0 x := by
      rw [gn.toMetricField.riemannLower_antisymm_first hx hg 0 j.succ 0 l.succ,
          gn.toMetricField.riemannLower_antisymm_last j.succ 0 0 l.succ x]
      ring
    calc
      gn.toMetricField.riemann 0 j.succ 0 l.succ x
        = (s * s) * gn.toMetricField.riemann 0 j.succ 0 l.succ x := by rw [gn.s_mul_s, one_mul]
      _ = s * gn.toMetricField.riemannLower 0 j.succ 0 l.succ x := by rw [hlow]; ring
      _ = s * gn.toMetricField.riemannLower j.succ 0 l.succ 0 x := by rw [hsym]
  simp_rw [h1]
  have h2 :
      ∑ j : Fin m, ∑ l : Fin m,
          gn.hInv x j l * (s * gn.toMetricField.riemannLower j.succ 0 l.succ 0 x) =
        s * ∑ l : Fin m, ∑ j : Fin m,
          gn.hInv x l j * gn.toMetricField.riemannLower j.succ 0 l.succ 0 x := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gn.hInv_symm_apply hx j l]
    ring
  rw [h2]
  congr 1
  have h3 : ∀ l : Fin m,
      ∑ j : Fin m, gn.hInv x l j * gn.toMetricField.riemannLower j.succ 0 l.succ 0 x =
        gn.toMetricField.riemann l.succ 0 l.succ 0 x := by
    intro l
    rw [← gn.toMetricField.sum_inv_mul_riemannLower hx l.succ 0 l.succ 0, Fin.sum_univ_succ,
        gn.toMetricField_inv_i0 hx l, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j _ => by rw [gn.toMetricField_inv_ij hx l j]
  simp_rw [h3]
  unfold MetricField.ricci
  rw [Fin.sum_univ_succ]
  have h00 : gn.toMetricField.riemann 0 0 0 0 x = 0 := by
    have h := gn.toMetricField.riemann_antisymm_last 0 0 0 0 x
    linarith
  rw [h00, zero_add]

/-- **Hamiltonian constraint** (Gauss contraction for `G_{00}`):
`G_{00} = (1 / 2) * (-s * \hat{R} + K^2 - K_{ij} K^{ij})` for any `C^2` metric in Gaussian
normal coordinates (`s² = 1`). -/
theorem hamiltonian_constraint {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (hg : gn.toMetricField.IsSmooth 2) :
    gn.toMetricField.einstein 0 0 x =
      (1 / 2 : ℝ) * (-s * (gn.sliceMetric (x 0)).scalarCurvature (Fin.tail x) +
        (gn.meanCurv x) ^ 2 - gn.extCurvNormSq x) := by
  -- Expand ambient scalar curvature `R = s R_{00} + ∑ j l, h^{jl} R_{j+1, l+1}`
  have hR : gn.toMetricField.scalarCurvature x =
      s * gn.toMetricField.ricci 0 0 x +
        ∑ j : Fin m, ∑ l : Fin m, gn.hInv x j l * gn.toMetricField.ricci j.succ l.succ x := by
    unfold MetricField.scalarCurvature
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, gn.toMetricField_inv_00 hx]
    have h0i : ∑ l : Fin m, gn.toMetricField.inv x 0 l.succ * gn.toMetricField.ricci 0 l.succ x = 0 :=
      Finset.sum_eq_zero fun l _ => by rw [gn.toMetricField_inv_0i hx l, zero_mul]
    rw [h0i, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_succ, gn.toMetricField_inv_i0 hx j, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun l _ => by rw [gn.toMetricField_inv_ij hx j l]
  -- Split `R_{j+1, l+1} = R^0_{j+1, 0, l+1} + ∑ i, R^{i+1}_{j+1, i+1, l+1}`
  have hRic_split : ∀ j l : Fin m,
      gn.toMetricField.ricci j.succ l.succ x =
        gn.toMetricField.riemann 0 j.succ 0 l.succ x +
          ∑ i : Fin m, gn.toMetricField.riemann i.succ j.succ i.succ l.succ x := fun j l => by
    unfold MetricField.ricci
    exact Fin.sum_univ_succ _
  have hspatial :
      ∑ j : Fin m, ∑ l : Fin m,
          gn.hInv x j l * ∑ i : Fin m, gn.toMetricField.riemann i.succ j.succ i.succ l.succ x =
        (gn.sliceMetric (x 0)).scalarCurvature (Fin.tail x) +
          s * (gn.extCurvNormSq x - (gn.meanCurv x) ^ 2) := by
    have hinner : ∀ j l : Fin m,
        ∑ i : Fin m, gn.toMetricField.riemann i.succ j.succ i.succ l.succ x =
          (gn.sliceMetric (x 0)).ricci j l (Fin.tail x) +
            s * (∑ i : Fin m, gn.extCurvMixed i l x * gn.extCurv j i x -
                 gn.meanCurv x * gn.extCurv j l x) := by
      intro j l
      simp_rw [gn.gauss_equation_riemann hx hg, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib, ← Finset.sum_mul]
      rfl
    simp_rw [hinner, mul_add, Finset.sum_add_distrib]
    congr 1
    · unfold MetricField.scalarCurvature
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      rw [gn.sliceMetric_inv_eq (x 0) (Fin.tail x), Fin.cons_self_tail]
    · have hfactor :
          ∑ j : Fin m, ∑ l : Fin m,
              gn.hInv x j l * (s * (∑ i : Fin m, gn.extCurvMixed i l x * gn.extCurv j i x -
                gn.meanCurv x * gn.extCurv j l x)) =
            s * ((∑ j : Fin m, ∑ l : Fin m, ∑ i : Fin m,
                  gn.hInv x j l * (gn.extCurvMixed i l x * gn.extCurv j i x)) -
                 gn.meanCurv x * ∑ j : Fin m, ∑ l : Fin m, gn.hInv x j l * gn.extCurv j l x) := by
        simp_rw [← mul_assoc, mul_comm _ s, mul_assoc, ← Finset.mul_sum]
        congr 1
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      rw [hfactor]
      congr 1
      have hnorm :
          ∑ j : Fin m, ∑ l : Fin m, ∑ i : Fin m,
              gn.hInv x j l * (gn.extCurvMixed i l x * gn.extCurv j i x) =
            gn.extCurvNormSq x := by
        calc
          ∑ j : Fin m, ∑ l : Fin m, ∑ i : Fin m,
              gn.hInv x j l * (gn.extCurvMixed i l x * gn.extCurv j i x)
            = ∑ l : Fin m, ∑ j : Fin m, ∑ i : Fin m,
                gn.hInv x j l * (gn.extCurvMixed i l x * gn.extCurv j i x) := Finset.sum_comm
          _ = ∑ l : Fin m, ∑ i : Fin m, ∑ j : Fin m,
                gn.hInv x j l * (gn.extCurvMixed i l x * gn.extCurv j i x) :=
              Finset.sum_congr rfl fun l _ => Finset.sum_comm
          _ = ∑ i : Fin m, ∑ l : Fin m,
                gn.extCurvMixed i l x * ∑ j : Fin m, gn.hInv x l j * gn.extCurv j i x := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [gn.hInv_symm_apply hx j l]
              ring
          _ = gn.extCurvNormSq x := rfl
      have htr : ∑ j : Fin m, ∑ l : Fin m, gn.hInv x j l * gn.extCurv j l x = gn.meanCurv x := by
        unfold meanCurv extCurvMixed
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        rw [gn.extCurv_symm hx j l]
      rw [hnorm, htr]
      ring
  have hcomb :
      ∑ j : Fin m, ∑ l : Fin m, gn.hInv x j l * gn.toMetricField.ricci j.succ l.succ x =
        s * gn.toMetricField.ricci 0 0 x +
          ((gn.sliceMetric (x 0)).scalarCurvature (Fin.tail x) +
            s * (gn.extCurvNormSq x - (gn.meanCurv x) ^ 2)) := by
    simp_rw [hRic_split, mul_add, Finset.sum_add_distrib]
    rw [gn.sum_hInv_riemann_0j0l hx hg, hspatial]
  unfold MetricField.einstein
  rw [gn.toMetricField_val_00, hR, hcomb]
  have hss := gn.s_mul_s
  linear_combination
    (-gn.toMetricField.ricci 0 0 x - (1 / 2 : ℝ) * (gn.extCurvNormSq x - (gn.meanCurv x) ^ 2)) * hss

/-- Contracting `h^{jk}` with `\hat{\nabla}_i K_{jk}` gives `∂_{i+1} K` (`C^2` metric). -/
theorem sum_hInv_covDeriv_extCurv {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (hg : gn.toMetricField.IsSmooth 2) (i : Fin m) :
    ∑ j : Fin m, ∑ k : Fin m,
        gn.hInv x j k *
          (gn.sliceMetric (x 0)).covDerivTensor02
            (fun z a b => gn.extCurv a b (Fin.cons (x 0) z)) i j k (Fin.tail x) =
      partialDeriv i.succ gn.meanCurv x := by
  have hg1 : gn.toMetricField.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have hs1 : (gn.sliceMetric (x 0)).IsSmooth 1 := gn.sliceMetric_isSmooth hg1 (x 0)
  have hx_slice : Fin.tail x ∈ (gn.sliceMetric (x 0)).domain := gn.mem_sliceMetric_domain hx
  have hdiffK : ∀ a b : Fin m,
      DifferentiableAt ℝ (fun z => gn.extCurv a b (Fin.cons (x 0) z)) (Fin.tail x) := by
    intro a b
    have h1 : DifferentiableAt ℝ (gn.extCurv a b) (Fin.cons (x 0) (Fin.tail x)) := by
      simpa [Fin.cons_self_tail] using gn.differentiableAt_extCurv hx hg a b
    exact h1.comp (Fin.tail x) (hasFDerivAt_cons (x 0) (Fin.tail x)).differentiableAt
  have hpdK :
      partialDeriv i.succ gn.meanCurv x =
        ∑ j : Fin m, ∑ k : Fin m,
          (partialDeriv i (fun z => (gn.sliceMetric (x 0)).inv z j k) (Fin.tail x) *
              gn.extCurv k j x +
           gn.hInv x j k *
              partialDeriv i (fun z => gn.extCurv j k (Fin.cons (x 0) z)) (Fin.tail x)) := by
    rw [← partialDeriv_comp_cons_tail i (gn.differentiableAt_meanCurv hx hg)]
    have hmean_eq : (fun z => gn.meanCurv (Fin.cons (x 0) z)) =
        fun z => ∑ j : Fin m, ∑ k : Fin m,
          (gn.sliceMetric (x 0)).inv z j k * gn.extCurv k j (Fin.cons (x 0) z) := rfl
    rw [hmean_eq]
    rw [partialDeriv_sum Finset.univ i (fun j _ => DifferentiableAt.fun_sum fun k _ =>
      ((gn.sliceMetric (x 0)).differentiableAt_inv hx_slice le_rfl hs1 j k).fun_mul (hdiffK k j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [partialDeriv_sum Finset.univ i (fun k _ =>
      ((gn.sliceMetric (x 0)).differentiableAt_inv hx_slice le_rfl hs1 j k).fun_mul (hdiffK k j))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [partialDeriv_mul i ((gn.sliceMetric (x 0)).differentiableAt_inv hx_slice le_rfl hs1 j k)
          (hdiffK k j),
        gn.sliceMetric_inv_eq (x 0) (Fin.tail x), Fin.cons_self_tail]
    congr 2
    exact partialDeriv_congr_on i (gn.sliceMetric (x 0)).isOpen_domain hx_slice fun z hz =>
      gn.extCurv_symm hz k j
  rw [hpdK]
  simp_rw [Finset.sum_add_distrib]
  have hdinv :
      ∑ j : Fin m, ∑ k : Fin m,
          partialDeriv i (fun z => (gn.sliceMetric (x 0)).inv z j k) (Fin.tail x) *
            gn.extCurv k j x =
        - (∑ j : Fin m, ∑ k : Fin m, gn.hInv x j k *
            ∑ p : Fin m, (gn.sliceMetric (x 0)).christoffel p i j (Fin.tail x) *
              gn.extCurv p k x) -
        (∑ j : Fin m, ∑ k : Fin m, gn.hInv x j k *
            ∑ p : Fin m, (gn.sliceMetric (x 0)).christoffel p i k (Fin.tail x) *
              gn.extCurv j p x) := by
    have hsplit : ∀ j k : Fin m,
        partialDeriv i (fun z => (gn.sliceMetric (x 0)).inv z j k) (Fin.tail x) *
            gn.extCurv k j x =
          - (∑ p : Fin m, (gn.sliceMetric (x 0)).christoffel j i p (Fin.tail x) *
              gn.hInv x p k * gn.extCurv k j x) -
            (∑ p : Fin m, (gn.sliceMetric (x 0)).christoffel k i p (Fin.tail x) *
              gn.hInv x j p * gn.extCurv k j x) := by
      intro j k
      rw [(gn.sliceMetric (x 0)).partialDeriv_inv_eq_christoffel hx_slice hs1 i j k]
      simp_rw [gn.sliceMetric_inv_eq (x 0) (Fin.tail x), Fin.cons_self_tail,
        sub_mul, neg_mul, Finset.sum_mul]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    congr 1
    · congr 1
      calc
        ∑ j : Fin m, ∑ k : Fin m, ∑ p : Fin m,
            (gn.sliceMetric (x 0)).christoffel j i p (Fin.tail x) *
              gn.hInv x p k * gn.extCurv k j x
          = ∑ j : Fin m, ∑ p : Fin m, ∑ k : Fin m,
              (gn.sliceMetric (x 0)).christoffel j i p (Fin.tail x) *
                gn.hInv x p k * gn.extCurv k j x :=
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ p : Fin m, ∑ j : Fin m, ∑ k : Fin m,
              (gn.sliceMetric (x 0)).christoffel j i p (Fin.tail x) *
                gn.hInv x p k * gn.extCurv k j x := Finset.sum_comm
        _ = ∑ p : Fin m, ∑ k : Fin m, ∑ j : Fin m,
              gn.hInv x p k * ((gn.sliceMetric (x 0)).christoffel j i p (Fin.tail x) *
                gn.extCurv j k x) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
            rw [gn.extCurv_symm hx k j]
            ring
        _ = ∑ j : Fin m, ∑ k : Fin m, gn.hInv x j k *
              ∑ p : Fin m, (gn.sliceMetric (x 0)).christoffel p i j (Fin.tail x) *
                gn.extCurv p k x :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
              (Finset.mul_sum ..).symm
    · calc
        ∑ j : Fin m, ∑ k : Fin m, ∑ p : Fin m,
            (gn.sliceMetric (x 0)).christoffel k i p (Fin.tail x) *
              gn.hInv x j p * gn.extCurv k j x
          = ∑ j : Fin m, ∑ p : Fin m, ∑ k : Fin m,
              gn.hInv x j p * ((gn.sliceMetric (x 0)).christoffel k i p (Fin.tail x) *
                gn.extCurv j k x) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
            rw [gn.extCurv_symm hx k j]
            ring
        _ = ∑ j : Fin m, ∑ k : Fin m, gn.hInv x j k *
              ∑ p : Fin m, (gn.sliceMetric (x 0)).christoffel p i k (Fin.tail x) *
                gn.extCurv j p x :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
              (Finset.mul_sum ..).symm
  rw [hdinv]
  unfold MetricField.covDerivTensor02
  simp_rw [Fin.cons_self_tail, mul_sub, Finset.sum_sub_distrib]
  ring

/-- **Momentum constraint** (Codazzi contraction for `G_{0, i+1}`):
`G_{0, i+1} = (\hat{\nabla} · K)_i - ∂_{i+1} K` for any `C^2` metric in Gaussian normal
coordinates (`s² = 1`). -/
theorem momentum_constraint {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (hg : gn.toMetricField.IsSmooth 2) (i : Fin m) :
    gn.toMetricField.einstein 0 i.succ x =
      (gn.sliceMetric (x 0)).divTensor02
        (fun y a b => gn.extCurv a b (Fin.cons (x 0) y)) i (Fin.tail x) -
      partialDeriv i.succ gn.meanCurv x := by
  unfold MetricField.einstein
  rw [gn.toMetricField_val_0i, mul_zero, sub_zero, gn.toMetricField.ricci_symm hx hg 0 i.succ]
  unfold MetricField.ricci
  rw [Fin.sum_univ_succ]
  have h00 : gn.toMetricField.riemann 0 i.succ 0 0 x = 0 := by
    have h := gn.toMetricField.riemann_antisymm_last 0 i.succ 0 0 x
    linarith
  rw [h00, zero_add]
  have hterm : ∀ j : Fin m,
      gn.toMetricField.riemann j.succ i.succ j.succ 0 x =
        ∑ k : Fin m, gn.hInv x j k *
          ((gn.sliceMetric (x 0)).covDerivTensor02
             (fun z a b => gn.extCurv a b (Fin.cons (x 0) z)) k j i (Fin.tail x) -
           (gn.sliceMetric (x 0)).covDerivTensor02
             (fun z a b => gn.extCurv a b (Fin.cons (x 0) z)) i j k (Fin.tail x)) := by
    intro j
    rw [← gn.toMetricField.sum_inv_mul_riemannLower hx j.succ i.succ j.succ 0,
        Fin.sum_univ_succ, gn.toMetricField_inv_i0 hx j, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gn.toMetricField_inv_ij hx j k]
    have hsym : gn.toMetricField.riemannLower k.succ i.succ j.succ 0 x =
        -gn.toMetricField.riemannLower 0 j.succ k.succ i.succ x := by
      rw [gn.toMetricField.riemannLower_pair_symm hx hg k.succ i.succ j.succ 0,
          gn.toMetricField.riemannLower_antisymm_first hx hg j.succ 0 k.succ i.succ]
    rw [hsym, gn.codazzi_equation hx hg j k i]
    ring
  simp_rw [hterm, mul_sub, Finset.sum_sub_distrib]
  rw [gn.sum_hInv_covDeriv_extCurv hx hg i]
  congr 1
  unfold MetricField.divTensor02
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [gn.sliceMetric_inv_eq (x 0) (Fin.tail x), Fin.cons_self_tail]

end GaussianNormalMetric

end PseudoRiemannian
