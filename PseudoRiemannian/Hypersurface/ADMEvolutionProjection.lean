import PseudoRiemannian.Hypersurface.ADMCurvature
import PseudoRiemannian.Matter.StressEnergy

/-!
# Reconstructing the Einstein equations from their ADM projections

In four spacetime dimensions a symmetric tensor vanishes if its normal-normal
and normal-spatial components and its trace-reversed spatial components vanish.
This makes the evolution equations and constraints sufficient as well as necessary.
All statements here are algebraic at a single spacetime point.
-/

namespace PseudoRiemannian.ADMMetric

variable (adm : ADMMetric 3 (-1)) {x : Fin 4 → ℝ}

local notation "Tensor" => Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ

/-- Contraction of a covariant two-tensor with two unit normals. -/
noncomputable def normalNormal (T : Tensor) (x : Fin 4 → ℝ) : ℝ :=
  ∑ μ, ∑ ν, T μ ν x * adm.unitNormal x μ * adm.unitNormal x ν

/-- Mixed projection, with the normal in the first slot. -/
noncomputable def normalSpatial (T : Tensor) (i : Fin 3) (x : Fin 4 → ℝ) : ℝ :=
  ∑ μ, T μ i.succ x * adm.unitNormal x μ

/-- Pointwise error in `G + Λg = κ²T`. -/
noncomputable def equationResidual (Λ κ : ℝ) (T : Tensor)
    (μ ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  adm.toMetricField.einstein μ ν x + Λ * adm.toMetricField.val x μ ν - κ ^ 2 * T μ ν x

/-- Trace-reversed spatial residual. -/
noncomputable def reversedSpatial (F : Tensor) (i j : Fin 3) (x : Fin 4 → ℝ) : ℝ :=
  F i.succ j.succ x - (1 / 2 : ℝ) * adm.h x i j * adm.toMetricField.traceTensor02 F x

/-- The spatial metric and its inverse contract to three. -/
private theorem spatial_trace_three (hx : x ∈ adm.domain) :
    ∑ i, ∑ j, adm.hInv x i j * adm.h x i j = 3 := by
  have aux (i : Fin 3) : (∑ j, adm.hInv x i j * adm.h x i j) = 1 := by
    simp_rw [adm.h_symm_apply hx i]
    simpa using adm.sum_hInv_mul_h hx i i
  simp [aux]

/-- Full reconstruction from the normal projections and the trace-reversed
spatial projection. The sign convention is `g(n,n) = -1`. -/
theorem zero_iff_adm_projections (hx : x ∈ adm.domain) (F : Tensor)
    (hsymm : ∀ μ ν, F μ ν x = F ν μ x) :
    (∀ μ ν, F μ ν x = 0) ↔
      adm.normalNormal F x = 0 ∧ (∀ i, adm.normalSpatial F i x = 0) ∧
        ∀ i j, adm.reversedSpatial F i j x = 0 := by
  constructor
  · intro h
    simp [normalNormal, normalSpatial, reversedSpatial, MetricField.traceTensor02, h]
  rintro ⟨hn, hm, ht⟩
  have hs (i j : Fin 3) :
      F i.succ j.succ x = (1 / 2 : ℝ) * adm.h x i j * adm.toMetricField.traceTensor02 F x :=
    sub_eq_zero.mp (ht i j)
  have hn' : (∑ μ, ∑ ν, adm.unitNormal x μ * adm.unitNormal x ν * F μ ν x) = 0 := by
    rw [← hn]
    unfold normalNormal
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  have htr : adm.toMetricField.traceTensor02 F x = 0 := by
    have h := adm.sum_inv_split hx (fun μ ν => F μ ν x)
    rw [hn', mul_zero, add_zero] at h
    have aux : adm.toMetricField.traceTensor02 F x =
        (∑ i, ∑ j, adm.hInv x i j * adm.h x i j) *
          (adm.toMetricField.traceTensor02 F x / 2) := by
      refine h.trans ?_
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hs]
      ring
    rw [adm.spatial_trace_three hx] at aux
    linarith
  have hz (i j : Fin 3) : F i.succ j.succ x = 0 := by rw [hs, htr, mul_zero]
  have hn0 : adm.unitNormal x 0 ≠ 0 := by
    rw [unitNormal_zero]
    exact one_div_ne_zero (adm.N_ne_zero hx)
  have h0 (i : Fin 3) : F 0 i.succ x = 0 := by
    have h := hm i
    unfold normalSpatial at h
    rw [Fin.sum_univ_succ] at h
    simp only [hz, zero_mul, Finset.sum_const_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hn0
  have hi (i : Fin 3) : F i.succ 0 x = 0 := by rw [hsymm, h0]
  have h00 : F 0 0 x = 0 := by
    unfold normalNormal at hn
    rw [Fin.sum_univ_succ] at hn
    simp_rw [Fin.sum_univ_succ (n := 3)] at hn
    simp only [hz, h0, hi, zero_mul, Finset.sum_const_zero, add_zero] at hn
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hn).resolve_right hn0)).resolve_right hn0
  intro μ ν
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · exact h00
  · exact h0 j
  · exact hi i
  · exact hz i j

variable (Λ κ : ℝ) (T : Tensor)

theorem normalNormal_equationResidual (hx : x ∈ adm.domain) :
    adm.normalNormal (adm.equationResidual Λ κ T) x =
      adm.normalNormal adm.toMetricField.einstein x - Λ - κ ^ 2 * adm.normalNormal T x := by
  unfold normalNormal equationResidual
  simp_rw [sub_mul, add_mul, mul_assoc Λ, mul_assoc (κ ^ 2),
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [adm.unitNormal_norm hx]
  ring

theorem normalSpatial_equationResidual (hx : x ∈ adm.domain) (i : Fin 3) :
    adm.normalSpatial (adm.equationResidual Λ κ T) i x =
      adm.normalSpatial adm.toMetricField.einstein i x - κ ^ 2 * adm.normalSpatial T i x := by
  unfold normalSpatial equationResidual
  simp_rw [sub_mul, add_mul, mul_assoc Λ, mul_assoc (κ ^ 2),
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [adm.unitNormal_orth hx i, mul_zero, add_zero]

theorem trace_equationResidual (hx : x ∈ adm.domain) :
    adm.toMetricField.traceTensor02 (adm.equationResidual Λ κ T) x =
      -adm.toMetricField.scalarCurvature x + 4 * Λ -
        κ ^ 2 * adm.toMetricField.traceTensor02 T x := by
  have tr := adm.toMetricField.trace_einstein hx
  have dim := adm.toMetricField.trace_val hx
  norm_num at tr dim
  unfold MetricField.traceTensor02 at tr dim ⊢
  unfold equationResidual
  simp_rw [mul_sub, mul_add, mul_left_comm (adm.toMetricField.inv x _ _) Λ,
    mul_left_comm (adm.toMetricField.inv x _ _) (κ ^ 2), Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [tr, dim]
  ring

/-- Trace reversal of the full residual simplifies to the sourced Ricci equation. -/
theorem reversedSpatial_equationResidual (hx : x ∈ adm.domain) (i j : Fin 3) :
    adm.reversedSpatial (adm.equationResidual Λ κ T) i j x =
      adm.toMetricField.ricci i.succ j.succ x -
        (Λ * adm.h x i j + κ ^ 2 *
          (T i.succ j.succ x - (1 / 2 : ℝ) * adm.h x i j *
            adm.toMetricField.traceTensor02 T x)) := by
  unfold reversedSpatial
  rw [adm.trace_equationResidual Λ κ T hx]
  unfold equationResidual MetricField.einstein
  have h : adm.toMetricField.val x i.succ j.succ = adm.h x i j := rfl
  rw [h]
  ring

end PseudoRiemannian.ADMMetric
