import PseudoRiemannian.Hypersurface.ADMNormalBasic

/-!
# Connection in the spatial and normal directions for ADM evolution

Differentiating the inverse-metric relation `g^{k0} = −βᵏg^{00}` avoids
expanding either the lowered shift or the time derivative of the lapse.
-/

namespace PseudoRiemannian.ADMMetric

open scoped ContDiff Matrix

variable {m : ℕ} {s : ℝ} (adm : ADMMetric m s)
  {x : Fin (m + 1) → ℝ}

/-- Projection of a raised covector onto the slice along the normal. -/
theorem raise_spatial (hx : x ∈ adm.domain)
    (f : Fin (m + 1) → ℝ) (k : Fin m) :
    (∑ α, adm.toMetricField.inv x k.succ α * f α) +
        adm.shift x k * (∑ α, adm.toMetricField.inv x 0 α * f α) =
      ∑ l : Fin m, adm.hInv x k l * f l.succ := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Fin.sum_univ_succ,
    adm.toMetricField_inv_i0 hx, adm.toMetricField_inv_00 hx]
  have hzero : -s * adm.shift x k / adm.N x ^ 2 * f 0 +
      adm.shift x k * (s / adm.N x ^ 2 * f 0) = 0 := by ring
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [adm.toMetricField_inv_ij hx, adm.toMetricField_inv_0i hx]
  ring

/-- The spatial connection coefficients differ from the intrinsic ones by
the shift times the temporal Christoffel coefficient. -/
theorem christoffel_spatial_adm (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 1) (k i j : Fin m) :
    adm.toMetricField.christoffel k.succ i.succ j.succ x =
      (adm.sliceMetric (x 0)).christoffel k i j (Fin.tail x) -
        adm.shift x k * adm.toMetricField.christoffel 0 i.succ j.succ x := by
  rw [eq_sub_iff_add_eq]
  unfold MetricField.christoffel
  rw [adm.raise_spatial hx (fun α => adm.toMetricField.christoffelLower α i.succ j.succ x) k,
    adm.sliceMetric_inv_eq, Fin.cons_self_tail]
  refine Finset.sum_congr rfl fun l _ => congrArg (fun a => adm.hInv x k l * a) ?_
  have hh := adm.differentiableAt_h hx le_rfl hg
  unfold MetricField.christoffelLower
  change _ = (1 / 2 : ℝ) *
    (partialDeriv i (fun z => adm.h (Fin.cons (x 0) z) j l) (Fin.tail x) +
      partialDeriv j (fun z => adm.h (Fin.cons (x 0) z) i l) (Fin.tail x) -
      partialDeriv l (fun z => adm.h (Fin.cons (x 0) z) i j) (Fin.tail x))
  rw [GaussianNormalMetric.partialDeriv_comp_cons_tail i (hh j l),
    GaussianNormalMetric.partialDeriv_comp_cons_tail j (hh i l),
    GaussianNormalMetric.partialDeriv_comp_cons_tail l (hh i j)]
  rfl

/-- Contract a connection coefficient with the first row of the inverse metric. -/
private theorem contract_time (hx : x ∈ adm.domain) (a : Fin (m + 1)) (i : Fin m) :
    (∑ α, adm.toMetricField.christoffel a i.succ α x * adm.toMetricField.inv x α 0) =
      adm.toMetricField.inv x 0 0 *
        (adm.toMetricField.christoffel a 0 i.succ x -
          ∑ l : Fin m, adm.shift x l * adm.toMetricField.christoffel a l.succ i.succ x) := by
  rw [Fin.sum_univ_succ, mul_sub, Finset.mul_sum,
    adm.toMetricField.christoffel_symm hx a i.succ 0, mul_comm _ (adm.toMetricField.inv x 0 0),
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [adm.toMetricField.christoffel_symm hx a i.succ l.succ,
    adm.toMetricField_inv_i0 hx, adm.toMetricField_inv_00 hx]
  ring

private theorem shift_deriv (hx : x ∈ adm.domain) (hg : adm.toMetricField.IsSmooth 1)
    (k i : Fin m) :
    partialDeriv i.succ (fun y => adm.toMetricField.inv y k.succ 0) x =
      -(partialDeriv i.succ (fun y => adm.shift y k) x * adm.toMetricField.inv x 0 0 +
        adm.shift x k * partialDeriv i.succ (fun y => adm.toMetricField.inv y 0 0) x) := by
  have hm : ∀ y ∈ adm.domain, adm.toMetricField.inv y k.succ 0 =
      -(adm.shift y k * adm.toMetricField.inv y 0 0) := by
    intro y hy
    rw [adm.toMetricField_inv_i0 hy, adm.toMetricField_inv_00 hy]
    ring
  rw [partialDeriv_congr_on i.succ adm.isOpen_domain hx hm,
    partialDeriv_neg, partialDeriv_mul i.succ (adm.differentiableAt_shift hx le_rfl hg k)
      (adm.toMetricField.differentiableAt_inv hx le_rfl hg 0 0)]

private theorem contract_projection (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 1) (k i : Fin m) :
    (∑ α, adm.toMetricField.christoffel 0 i.succ α x * adm.toMetricField.inv x k.succ α) +
        adm.shift x k *
          (∑ α, adm.toMetricField.christoffel 0 i.succ α x * adm.toMetricField.inv x 0 α) =
      -(adm.toMetricField.inv x 0 0 * (adm.N x * adm.extCurvMixed k i x)) := by
  have hv := adm.raise_spatial hx (fun α => adm.toMetricField.christoffel 0 i.succ α x) k
  simp_rw [mul_comm (adm.toMetricField.inv x _ _) (adm.toMetricField.christoffel _ _ _ x)] at hv
  rw [hv, adm.toMetricField_inv_00 hx]
  unfold extCurvMixed
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [adm.adm_christoffel_0_ij hx hg, adm.extCurv_symm hx i l]
  have hN := adm.N_ne_zero hx
  field_simp

/-- Spatial part of the connection evaluated along `∂₀ − β`. -/
theorem christoffel_shift_adm (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 1) (k i : Fin m) :
    adm.toMetricField.christoffel k.succ 0 i.succ x -
        (∑ l : Fin m, adm.shift x l * adm.toMetricField.christoffel k.succ l.succ i.succ x) =
      partialDeriv i.succ (fun y => adm.shift y k) x + adm.N x * adm.extCurvMixed k i x -
        adm.shift x k * (partialDeriv i.succ adm.N x / adm.N x) := by
  have ht : adm.toMetricField.inv x 0 0 ≠ 0 := by
    rw [adm.toMetricField_inv_00 hx]
    exact div_ne_zero adm.s_ne_zero (pow_ne_zero _ (adm.N_ne_zero hx))
  have hd := adm.shift_deriv hx hg k i
  rw [adm.toMetricField.partialDeriv_inv_eq_christoffel hx hg,
    adm.toMetricField.partialDeriv_inv_eq_christoffel hx hg,
    adm.contract_time hx k.succ i, adm.contract_time hx 0 i] at hd
  have hc := adm.contract_projection hx hg k i
  rw [adm.christoffel_shift_zero_adm hx hg i.succ] at hd
  apply mul_left_cancel₀ ht
  linear_combination -hd - hc

end PseudoRiemannian.ADMMetric
