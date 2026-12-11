import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall

/-!
# A compact-interval IVP for a time-dependent Lipschitz field fixing zero

Truncate states to a ball and extend time by clamping to the given interval.
The resulting bounded field satisfies Picard–Lindelöf on a larger interval.
Grönwall gives an a priori bound which makes the state truncation inactive.
This also gives ordinary two-sided derivatives at both original endpoints.
-/

namespace PseudoRiemannian.Penrose

open Set Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def cut (M : ℝ) (x : E) := (M / max M ‖x‖) • x

private theorem cut_eq {M : ℝ} (hm : 0 < M) {x : E} (hx : ‖x‖ ≤ M) :
    cut M x = x := by
  rw [cut, max_eq_left hx, div_self hm.ne', one_smul]

private theorem cut_bound {M : ℝ} (hm : 0 < M) (x : E) :
    ‖cut M x‖ ≤ M ∧ ‖cut M x‖ ≤ ‖x‖ := by
  have hp : 0 < max M ‖x‖ := hm.trans_le (le_max_left _ _)
  have hn := div_nonneg hm.le hp.le
  rw [cut, norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
  constructor
  · exact (mul_le_mul_of_nonneg_left (le_max_right M ‖x‖) hn).trans_eq (div_mul_cancel₀ M hp.ne')
  · exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hp).mpr (le_max_left _ _))

private theorem cut_lipschitz {M : ℝ} (hm : 0 < M) : LipschitzWith 2 (cut (E := E) M) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro x y
  let a := max M ‖x‖
  let b := max M ‖y‖
  have ha : 0 < a := hm.trans_le (le_max_left _ _)
  have hb : 0 < b := hm.trans_le (le_max_left _ _)
  have hc : M / a ≤ 1 := (div_le_one ha).mpr (le_max_left _ _)
  have hn : 0 ≤ M / a := div_nonneg hm.le ha.le
  have hd : |b - a| ≤ ‖x - y‖ := by
    have h := abs_le.mp (abs_norm_sub_norm_le x y)
    have ha' : ‖x‖ ≤ a := le_max_right _ _
    have hb' : ‖y‖ ≤ b := le_max_right _ _
    have hma : M ≤ a := le_max_left _ _
    have hmb : M ≤ b := le_max_left _ _
    have hp := norm_nonneg (x-y)
    apply abs_le.mpr
    constructor
    · rw [neg_le, neg_sub, sub_le_iff_le_add]
      exact max_le (by linarith) (by linarith)
    · rw [sub_le_iff_le_add]
      exact max_le (by linarith) (by linarith)
  have hratio : |M / a - M / b| * ‖y‖ ≤ ‖x - y‖ := by
    calc
      _ ≤ |M / a - M / b| * b :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)
      _ = (M / a) * |b - a| := by
        conv_lhs => rhs; rw [← abs_of_pos hb]
        rw [← abs_mul]
        rw [show (M / a - M / b) * b = (M / a) * (b - a) by field_simp,
          abs_mul, abs_of_nonneg hn]
      _ ≤ _ := (mul_le_of_le_one_left (abs_nonneg _) hc).trans hd
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat, two_mul]
  change ‖(M / a) • x - (M / b) • y‖ ≤ _
  rw [show (M / a) • x - (M / b) • y =
      (M / a) • (x - y) + (M / a - M / b) • y by rw [smul_sub, sub_smul]; abel]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hc) hratio

variable [CompleteSpace E]

/-- A uniform Lipschitz bound in the state and continuity in time suffice
on the whole compact interval. The field is assumed to fix the zero state. -/
theorem exists_solution_of_uniform_lipschitz {f : ℝ → E → E} {T : ℝ} (hT : 0 ≤ T)
    {K : ℝ≥0} (hl : ∀ t ∈ Icc 0 T, LipschitzWith K (f t))
    (hc : ∀ x, ContinuousOn (fun t => f t x) (Icc 0 T))
    (hz : ∀ t ∈ Icc 0 T, f t 0 = 0) (x₀ : E) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t ∈ Icc 0 T, HasDerivAt x (f t (x t)) t := by
  let M := (‖x₀‖ + 1) * Real.exp (K * T)
  have hm : 0 < M := by unfold M; positivity
  let c := projIcc 0 T hT
  let F (t : ℝ) (x : E) := f (c t) (cut M x)
  have hbound (t : ℝ) (x : E) : ‖F t x‖ ≤ K * ‖cut M x‖ := by
    have h := (hl _ (c t).property).dist_le_mul (cut M x) 0
    rw [hz _ (c t).property, dist_zero_right, dist_zero_right] at h
    exact h
  let L : ℝ≥0 := ⟨K * M, mul_nonneg K.coe_nonneg hm.le⟩
  let a : ℝ≥0 := ⟨L * (T + 1), mul_nonneg L.coe_nonneg (by linarith)⟩
  let t₀ : Icc (-1 : ℝ) (T + 1) := ⟨0, by constructor <;> linarith⟩
  have hpl : IsPicardLindelof F t₀ x₀ a 0 L (K * 2) := by
    constructor
    · intro t _
      exact ((hl _ (c t).property).comp (cut_lipschitz hm)).lipschitzOnWith
    · intro x _
      have ht : Continuous (fun t => f (c t) (cut M x)) :=
        (hc (cut M x)).comp_continuous (continuous_subtype_val.comp (LipschitzWith.projIcc hT).continuous)
          (fun t => (c t).property)
      exact ht.continuousOn
    · intro t _ x _
      exact (hbound t x).trans (mul_le_mul_of_nonneg_left (cut_bound hm x).1 K.coe_nonneg)
    · simp only [a, t₀, NNReal.coe_zero, sub_zero, sub_neg_eq_add, zero_add]
      rw [max_eq_left (by linarith)]
      exact le_rfl
  obtain ⟨x, hx, hd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hx₀ : x 0 = x₀ := hx
  have hder (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt x (F t (x t)) t := by
    have h : t ∈ Ioo (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (hd t (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2)
  refine ⟨x, hx₀, fun t ht => ?_⟩
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := x) (f' := fun u => F u (x u)) (K := (K : ℝ)) (δ := ‖x₀‖) (ε := 0)
    (fun u hu => (hder u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hder u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    (by rw [hx₀]) (fun u _ => by
      rw [add_zero]
      exact (hbound u _).trans (mul_le_mul_of_nonneg_left (cut_bound hm _).2 K.coe_nonneg))
    t ht
  rw [sub_zero, gronwallBound_ε0] at hgr
  have hcut : ‖x t‖ ≤ M := hgr.trans (mul_le_mul (by linarith)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg))
    (Real.exp_pos _).le (by positivity))
  simpa only [F, c, projIcc_of_mem hT ht, cut_eq hm hcut] using hder t ht

end PseudoRiemannian.Penrose
