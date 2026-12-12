import PseudoRiemannian.Hypersurface.ADMEvolutionConnection

/-!
# Single contraction of the ADM Gauss equation

The time component of the Ricci contraction combines with the shift part
of the raised spatial index. This leaves the mixed Riemann component in
the evolution direction `∂₀ − β` and a purely spatial Gauss contraction.
-/

namespace PseudoRiemannian.ADMMetric

variable {m : ℕ} {s : ℝ} (adm : ADMMetric m s)
  {x : Fin (m + 1) → ℝ}

/-- Contract the first and third slots of the spatial Gauss equation with
the inverse slice metric, keeping the other two indices free. -/
theorem contracted_gauss_spatial (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 2) (i j : Fin m) :
    (∑ l : Fin m, ∑ k : Fin m, adm.hInv x l k *
      adm.toMetricField.riemannLower l.succ i.succ k.succ j.succ x) =
    (adm.sliceMetric (x 0)).ricci i j (Fin.tail x) +
      s * ((∑ l : Fin m, adm.extCurv j l x * adm.extCurvMixed l i x) -
        adm.meanCurv x * adm.extCurv i j x) := by
  have hy := adm.mem_sliceMetric_domain hx
  rw [(adm.sliceMetric (x 0)).ricci_eq_sum_inv_riemannLower hy,
    adm.sliceMetric_inv_eq, Fin.cons_self_tail]
  unfold meanCurv extCurvMixed
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [adm.gauss_equation hx hg, adm.hInv_symm_apply hx k l,
    adm.extCurv_symm hx l j, adm.extCurv_symm hx i k, adm.extCurv_symm hx l k]
  ring

/-- The spatial ambient Ricci tensor is the contracted Gauss term plus the
remaining normal curvature. This identity requires no field equations. -/
theorem ricci_spatial_normal (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 2) (i j : Fin m) :
    adm.toMetricField.ricci i.succ j.succ x =
      (adm.sliceMetric (x 0)).ricci i j (Fin.tail x) +
        s * ((∑ k : Fin m, adm.extCurv j k x * adm.extCurvMixed k i x) -
          adm.meanCurv x * adm.extCurv i j x) +
        (adm.toMetricField.riemann 0 i.succ 0 j.succ x -
          ∑ k : Fin m, adm.shift x k * adm.toMetricField.riemann 0 i.succ k.succ j.succ x) := by
  rw [← adm.contracted_gauss_spatial hx hg, Finset.sum_comm]
  have hraise (k : Fin m) :
      adm.toMetricField.riemann k.succ i.succ k.succ j.succ x +
        adm.shift x k * adm.toMetricField.riemann 0 i.succ k.succ j.succ x =
      ∑ l : Fin m, adm.hInv x l k *
        adm.toMetricField.riemannLower l.succ i.succ k.succ j.succ x := by
    rw [← adm.toMetricField.sum_inv_mul_riemannLower hx k.succ i.succ k.succ j.succ,
        ← adm.toMetricField.sum_inv_mul_riemannLower hx 0 i.succ k.succ j.succ,
        adm.raise_spatial hx
          (fun α => adm.toMetricField.riemannLower α i.succ k.succ j.succ x) k]
    exact Finset.sum_congr rfl fun l _ => by rw [adm.hInv_symm_apply hx k l]
  simp_rw [← hraise]
  unfold MetricField.ricci
  rw [Fin.sum_univ_succ, Finset.sum_add_distrib]
  ring

end PseudoRiemannian.ADMMetric
