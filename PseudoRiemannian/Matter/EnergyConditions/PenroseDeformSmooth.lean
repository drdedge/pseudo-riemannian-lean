import PseudoRiemannian.Matter.EnergyConditions.PenroseDeform
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# Smooth longitudinal corrections suffice

A continuous density need not have a smooth primitive. If its integral is
strictly negative, approximate the density by a polynomial with error less
than one third the magnitude of the mean. Subtract its mean and integrate
to produce a smooth correction vanishing at both endpoints. Both the local
and the mean approximation errors together preserve strict negativity.
-/

namespace PseudoRiemannian.Penrose

open Set
open scoped ContDiff

variable {T : ℝ} {Q : ℝ → ℝ}

/-- Only smooth corrections have to be realized by the geometric variation. -/
theorem exists_smooth_longitudinal_correction (hT : 0 < T) (hQ : ContinuousOn Q (Icc 0 T))
    (hneg : (∫ t in (0 : ℝ)..T, Q t) < 0) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ b 0 = 0 ∧ b T = 0 ∧
      ∀ t ∈ Icc 0 T, Q t + deriv b t < 0 := by
  let δ := -((∫ s in (0 : ℝ)..T, Q s) / T) / 3
  have hd : 0 < δ := div_pos (neg_pos.mpr (div_neg_of_neg_of_pos hneg hT)) (by norm_num)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 T Q hQ δ hd
  let P : ℝ → ℝ := fun s => p.eval s
  have hc : Continuous P := p.continuous
  have hs : ContDiff ℝ ∞ P := by
    have he : (fun x : ℝ => Polynomial.aeval x p) = P := by
      ext x
      simp [P, Polynomial.aeval_def]
    rw [← he]
    exact p.contDiff_aeval ∞
  let m := (∫ s in (0 : ℝ)..T, P s) / T
  have hi : (∫ s in (0 : ℝ)..T, P s) ≤ ∫ s in (0 : ℝ)..T, Q s + δ := by
    refine intervalIntegral.integral_mono_on hT.le (hc.intervalIntegrable _ _)
      ((hQ.intervalIntegrable_of_Icc hT.le).add intervalIntegrable_const) ?_
    intro s hs
    exact (sub_lt_iff_lt_add'.mp (abs_lt.mp (hp s hs)).2).le
  rw [intervalIntegral.integral_add (hQ.intervalIntegrable_of_Icc hT.le) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  have hm : m ≤ -2 * δ := by
    have he : (∫ s in (0 : ℝ)..T, Q s) = -(3 * δ) * T := by
      unfold δ
      field_simp
    exact (div_le_iff₀ hT).mpr (by rw [he] at hi; linarith)
  let b (t : ℝ) := m * t - ∫ s in (0 : ℝ)..t, P s
  have hb (t : ℝ) : HasDerivAt b (m - P t) t := by
    have hprim : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, P s) (P t) t :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    have h := ((hasDerivAt_id' t).const_mul m).sub hprim
    rw [mul_one] at h
    exact h
  refine ⟨b, contDiff_infty_iff_deriv.mpr ⟨fun t => (hb t).differentiableAt, ?_⟩,
    by simp [b], ?_, ?_⟩
  · rw [show deriv b = (fun t => m - P t) from funext fun t => (hb t).deriv]
    exact contDiff_const.sub hs
  · unfold b m
    rw [div_mul_cancel₀ _ hT.ne', sub_self]
  · intro t ht
    rw [(hb t).deriv]
    have hlt : -δ < P t - Q t := (abs_lt.mp (hp t ht)).1
    linarith

namespace SplitAtlas

variable {X : Type*} [TopologicalSpace X] {ι : Type*} (A : SplitAtlas X ι)
  {S : Set (ℝ × X)} {q : ℝ × X}

/-- Achronality yields the integrated sign even if variations with
nonsmooth longitudinal acceleration are unavailable. -/
theorem integral_nonneg_of_smooth_competitors (hT : 0 < T) (hq : q ∉ A.future S)
    (hQ : ContinuousOn Q (Icc 0 T))
    (hvar : ∀ b : ℝ → ℝ, ContDiff ℝ ∞ b → b 0 = 0 → b T = 0 →
      A.Competitor S q T (fun t => Q t + deriv b t)) :
    0 ≤ ∫ t in (0 : ℝ)..T, Q t := by
  by_contra! hneg
  obtain ⟨b, hb, h0, hend, hcorr⟩ := exists_smooth_longitudinal_correction hT hQ hneg
  exact hq (A.future_of_negative_jet hT (hvar b hb h0 hend) hcorr)

end SplitAtlas
end PseudoRiemannian.Penrose
