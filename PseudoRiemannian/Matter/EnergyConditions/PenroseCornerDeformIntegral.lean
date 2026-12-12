import PseudoRiemannian.Matter.EnergyConditions.PenroseCornerDeform
import PseudoRiemannian.Matter.EnergyConditions.PenroseDeformSmooth

/-!
# Longitudinal correction through one corner

Let the uncorrected integrals be I₁ and I₂. If I₁ + I₂ < 0, choose the
longitudinal correction at the join strictly between I₂ and −I₁.
The two pieces then have negative integrals after adding their affine
corrections. Apply smooth zero-endpoint corrections to each piece.
-/

namespace PseudoRiemannian.Penrose

open Set
open scoped ContDiff

/-- Smooth redistribution with prescribed endpoint values on an arbitrary
closed interval of positive length. -/
theorem exists_smooth_longitudinal_correction_on {l r α β : ℝ} {Q : ℝ → ℝ}
    (hlr : l < r) (hc : ContinuousOn Q (Icc l r))
    (hneg : (∫ t in l..r, Q t) + (β - α) < 0) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ b l = α ∧ b r = β ∧
      ∀ t ∈ Icc l r, Q t + deriv b t < 0 := by
  let d := (β - α) / (r - l)
  let P (t : ℝ) := Q (t + l)
  have hp : ContinuousOn P (Icc 0 (r-l)) :=
    hc.comp (continuous_id.add continuous_const).continuousOn
      (fun _ ht => ⟨le_add_of_nonneg_left ht.1, le_sub_iff_add_le.mp ht.2⟩)
  have hpos := sub_pos.mpr hlr
  have hd : (r - l) * d = β - α := mul_div_cancel₀ _ hpos.ne'
  have hmean : (∫ t in (0 : ℝ)..(r-l), P t + d) < 0 := by
    rw [intervalIntegral.integral_add (hp.intervalIntegrable_of_Icc hpos.le)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul, hd]
    unfold P
    rw [intervalIntegral.integral_comp_add_right, zero_add, sub_add_cancel]
    exact hneg
  obtain ⟨f,hf,h0,hend,hn⟩ := exists_smooth_longitudinal_correction hpos
    (hp.add continuousOn_const) hmean
  let b (t : ℝ) := f (t-l) + (t-l)*d + α
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · unfold b
    fun_prop
  · simp [b,h0]
  · simp [b,hend,hd]
  intro t ht
  have ht' : t - l ∈ Icc 0 (r-l) := ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
  have h := hn _ ht'
  change Q (t-l+l) + d + deriv f (t-l) < 0 at h
  rw [sub_add_cancel] at h
  have hs := (hasDerivAt_id' t).sub_const l
  have hb : HasDerivAt b (deriv f (t-l) * 1 + 1*d) t :=
    ((((hf.differentiable (by simp) _).hasDerivAt.comp t hs).add (hs.mul_const d)).add_const α)
  rw [hb.deriv]
  linarith only [h]

variable {s T : ℝ} {Q₁ Q₂ : ℝ → ℝ}

/-- Smooth on each piece with the same value at the corner. There is no
condition on the relative signs of the two uncorrected integrals. -/
theorem exists_smooth_corner_correction (hs : 0 < s) (hsT : s < T)
    (h₁ : ContinuousOn Q₁ (Icc 0 s)) (h₂ : ContinuousOn Q₂ (Icc s T))
    (hneg : (∫ t in (0:ℝ)..s, Q₁ t) + (∫ t in s..T, Q₂ t) < 0) :
    ∃ b₁ b₂ : ℝ → ℝ, ContDiff ℝ ∞ b₁ ∧ ContDiff ℝ ∞ b₂ ∧
      b₁ 0 = 0 ∧ b₁ s = b₂ s ∧ b₂ T = 0 ∧
      (∀ t ∈ Icc 0 s, Q₁ t + deriv b₁ t < 0) ∧
      (∀ t ∈ Icc s T, Q₂ t + deriv b₂ t < 0) := by
  obtain ⟨c,hc,hc'⟩ := exists_between (show (∫ t in s..T, Q₂ t) < -(∫ t in (0:ℝ)..s, Q₁ t)
    by linarith)
  obtain ⟨b₁,hb₁,h₀,hc₁,hn₁⟩ := exists_smooth_longitudinal_correction_on
    (α := 0) (β := c) hs h₁ (by linarith)
  obtain ⟨b₂,hb₂,hc₂,hT,hn₂⟩ := exists_smooth_longitudinal_correction_on
    (α := c) (β := 0) hsT h₂ (by linarith)
  exact ⟨b₁,b₂,hb₁,hb₂,h₀,hc₁.trans hc₂.symm,hT,hn₁,hn₂⟩

namespace SplitAtlas

variable {X : Type*} [TopologicalSpace X] {ι : Type*} (A : SplitAtlas X ι)
  {S : Set (ℝ × X)} {q : ℝ × X}

/-- Outside the chronological future of the initial set, the sum of second
variations on two pieces sharing a moving corner is nonnegative. -/
theorem integral_nonneg_of_corner_competitors (hs : 0 < s) (hsT : s < T)
    (hq : q ∉ A.future S) (h₁ : ContinuousOn Q₁ (Icc 0 s)) (h₂ : ContinuousOn Q₂ (Icc s T))
    (hvar : ∀ b₁ b₂ : ℝ → ℝ, ContDiff ℝ ∞ b₁ → ContDiff ℝ ∞ b₂ →
      b₁ 0 = 0 → b₁ s = b₂ s → b₂ T = 0 →
      A.CornerCompetitor S q s T (fun t => Q₁ t + deriv b₁ t) (fun t => Q₂ t + deriv b₂ t)) :
    0 ≤ (∫ t in (0:ℝ)..s, Q₁ t) + (∫ t in s..T, Q₂ t) := by
  by_contra! hneg
  obtain ⟨b₁,b₂,hb₁,hb₂,h₀,hc,hT,hn₁,hn₂⟩ := exists_smooth_corner_correction hs hsT h₁ h₂ hneg
  exact hq (A.future_of_negative_corner_jet hs hsT (hvar b₁ b₂ hb₁ hb₂ h₀ hc hT) hn₁ hn₂)

end SplitAtlas
end PseudoRiemannian.Penrose
