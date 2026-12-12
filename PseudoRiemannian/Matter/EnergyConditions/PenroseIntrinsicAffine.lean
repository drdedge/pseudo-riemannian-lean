import PseudoRiemannian.Matter.EnergyConditions.PenroseNextCausalCurve
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # A twice differentiable affine parametrization on a closed interval -/

namespace PseudoRiemannian.Penrose

open Set Filter Topology
open scoped ContDiff

local notation "V" => (Fin 4 → ℝ)

private theorem affine_clock {a b : ℝ} (hab : a < b) {ρ : ℝ → ℝ}
    (hρ : ContinuousOn ρ (Icc a b)) (hp : ∀ t ∈ Icc a b, 0 < ρ t) :
    ∃ s r : ℝ → ℝ, StrictMono s ∧ Continuous s ∧ Function.LeftInverse r s ∧
      ∀ t ∈ Icc a b, HasDerivAt s (ρ t)⁻¹ t ∧ ContDiffAt ℝ 1 r (s t) ∧
        HasDerivAt r (ρ t) (s t) := by
  let R (t : ℝ) := ρ (max a (min b t))
  have hi (t : ℝ) : max a (min b t) ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hpos (t : ℝ) : 0 < R t := hp _ (hi t)
  have hR : Continuous R :=
    hρ.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hi
  have hc : Continuous (fun t => (R t)⁻¹) := hR.inv₀ (fun t => (hpos t).ne')
  let s (t : ℝ) := ∫ u in a..t, (R u)⁻¹
  have hd (t) : HasDerivAt s (R t)⁻¹ t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hs : ContDiff ℝ 1 s := contDiff_one_iff_deriv.mpr
    ⟨fun t => (hd t).differentiableAt, hc.congr fun t => (hd t).deriv.symm⟩
  have hm : StrictMono s := strictMono_of_deriv_pos fun t => by
    rw [(hd t).deriv]
    exact inv_pos.mpr (hpos t)
  let r := Function.invFun s
  have hl : Function.LeftInverse r s := Function.leftInverse_invFun hm.injective
  refine ⟨s,r,hm,hs.continuous,hl,?_⟩
  intro t ht
  have he : R t = ρ t := by simp only [R, min_eq_right ht.2, max_eq_right ht.1]
  rw [← he]
  have hn := (inv_pos.mpr (hpos t)).ne'
  have hd' := hs.contDiffAt.hasStrictDerivAt (hd t) (by norm_num)
  have hg : ∀ᶠ x in 𝓝 t, r (s x) = x := Eventually.of_forall hl
  refine ⟨hd t, ?_, ?_⟩
  · apply (hs.contDiffAt.to_localInverse ((hd t).hasFDerivAt_equiv hn)
      (by norm_num)).congr_of_eventuallyEq
    exact (hd'.hasStrictFDerivAt_equiv hn).localInverse_unique hg
  · simpa only [inv_inv] using (hd'.to_local_left_inverse hn hg).hasDerivAt

/-- Extend the velocity on a wider interval before taking the primitive, so
the derivatives at the two endpoints are ordinary two-sided derivatives. -/
private theorem affine_primitive {a b : ℝ} (hab : a < b) {v : ℝ → V}
    (hv : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 v t) (x : V) :
    ∃ δ : ℝ → V, δ a = x ∧ ∀ t ∈ Icc a b,
      ContDiffAt ℝ 2 δ t ∧ deriv δ =ᶠ[𝓝 t] v := by
  let U := {t | ContDiffAt ℝ 1 v t}
  have ha : U ∈ 𝓝 a := (hv a (left_mem_Icc.mpr hab.le)).eventually (by norm_num)
  have hb : U ∈ 𝓝 b := (hv b (right_mem_Icc.mpr hab.le)).eventually (by norm_num)
  obtain ⟨l,_,hla,hleft⟩ := mem_nhds_iff_exists_Ioo_subset.mp ha
  obtain ⟨_,r,hbr,hright⟩ := mem_nhds_iff_exists_Ioo_subset.mp hb
  obtain ⟨p,hlp,hpa⟩ := exists_between hla.1
  obtain ⟨q,hbq,hqr⟩ := exists_between hbr.2
  have hpq : p < q := hpa.trans (hab.trans hbq)
  have hV : ContinuousOn v (Icc p q) := by
    intro y hy
    have h : y ∈ U := by
      by_cases h₁ : y < a
      · exact hleft ⟨hlp.trans_le hy.1, h₁.trans hla.2⟩
      by_cases h₂ : b < y
      · exact hright ⟨hbr.1.trans h₂, hy.2.trans_lt hqr⟩
      exact hv y ⟨not_lt.mp h₁,not_lt.mp h₂⟩
    exact (show ContDiffAt ℝ 1 v y from h).continuousAt.continuousWithinAt
  let W (y : ℝ) := v (max p (min q y))
  have hc : Continuous W :=
    hV.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      (fun y => ⟨le_max_left _ _, max_le hpq.le (min_le_left _ _)⟩)
  let δ (u : ℝ) := x + ∫ y in a..u, W y
  have hd (t : ℝ) : HasDerivAt δ (W t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add x
  refine ⟨δ,by simp [δ],?_⟩
  intro t ht
  have he : W =ᶠ[𝓝 t] v := by
    filter_upwards [Ioo_mem_nhds (hpa.trans_le ht.1) (ht.2.trans_lt hbq)] with y hy
    simp only [W,min_eq_right hy.2.le,max_eq_right hy.1.le]
  refine ⟨?_,(EventuallyEq.of_eq (funext fun y => (hd y).deriv)).trans he⟩
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
  refine ⟨fun y => (ContinuousLinearMap.id ℝ ℝ).smulRight (W y),
    ⟨univ,univ_mem,fun y _ => (hd y).hasFDerivAt⟩,?_⟩
  exact (contDiffAt_const (c := ContinuousLinearMap.id ℝ ℝ)).smulRight
    ((hv t ht).congr_of_eventuallyEq he)

/-- A C¹ velocity after positive continuous rescaling gives a C² curve in the
new parameter. The velocity and acceleration formulas include both endpoints. -/
theorem exists_affine_parameter {a b : ℝ} (hab : a < b) {c w : ℝ → V} {ρ : ℝ → ℝ}
    (hc : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 c t) (hρ : ContinuousOn ρ (Icc a b))
    (hp : ∀ t ∈ Icc a b, 0 < ρ t) (hw : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 w t)
    (he : ∀ t ∈ Icc a b, w t = ρ t • deriv c t) :
    ∃ (s : ℝ → ℝ) (δ : ℝ → V), StrictMono s ∧
      (∀ t ∈ Icc a b, HasDerivAt s (ρ t)⁻¹ t) ∧
      (∀ u ∈ Icc (s a) (s b), ContDiffAt ℝ 2 δ u) ∧
      ∀ t ∈ Icc a b, δ (s t) = c t ∧ deriv δ (s t) = w t ∧
        deriv (deriv δ) (s t) = ρ t • deriv w t := by
  obtain ⟨s,r,hm,hs,hl,hd⟩ := affine_clock hab hρ hp
  have hv : ∀ u ∈ Icc (s a) (s b), ContDiffAt ℝ 1 (w ∘ r) u := by
    intro u hu
    obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc hab.le hs.continuousOn hu
    have h : ContDiffAt ℝ 1 w (r (s t)) := by rw [hl t]; exact hw t ht
    exact h.comp _ (hd t ht).2.1
  obtain ⟨δ,hδ,hvel⟩ := affine_primitive (hm hab) hv (c a)
  have hmem (t) (ht : t ∈ Icc a b) : s t ∈ Icc (s a) (s b) :=
    ⟨hm.monotone ht.1, hm.monotone ht.2⟩
  have hδ' (t) (ht : t ∈ Icc a b) : HasDerivAt δ (w t) (s t) := by
    obtain ⟨hdiff,hg⟩ := hvel _ (hmem t ht)
    have h := (hdiff.differentiableAt (by norm_num)).hasDerivAt
    rw [hg.eq_of_nhds, Function.comp_apply, hl] at h
    exact h
  have hcomp (t) (ht : t ∈ Icc a b) : HasDerivAt (δ ∘ s) (deriv c t) t := by
    have h := (hδ' t ht).scomp t (hd t ht).1
    rw [he t ht, inv_smul_smul₀ (hp t ht).ne'] at h
    exact h
  have hcurve : EqOn (δ ∘ s) c (Icc a b) :=
    eq_of_has_deriv_right_eq (f' := deriv c)
      (fun t ht => (hcomp t (mem_Icc_of_Ico ht)).hasDerivWithinAt)
      (fun t ht => ((hc t (mem_Icc_of_Ico ht)).differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt)
      (fun t ht => (hcomp t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hc t ht).continuousAt.continuousWithinAt) hδ
  refine ⟨s,δ,hm,fun t ht => (hd t ht).1,fun u hu => (hvel u hu).1,?_⟩
  intro t ht
  refine ⟨hcurve ht,(hδ' t ht).deriv,?_⟩
  have hw' : HasDerivAt w (deriv w t) (r (s t)) := by
    rw [hl t]
    exact ((hw t ht).differentiableAt (by norm_num)).hasDerivAt
  rw [(hvel _ (hmem t ht)).2.deriv_eq]
  exact (hw'.scomp _ (hd t ht).2.2).deriv

end PseudoRiemannian.Penrose
