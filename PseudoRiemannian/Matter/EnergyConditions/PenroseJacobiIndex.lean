import PseudoRiemannian.Matter.EnergyConditions.PenroseIndex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Scalar index comparison without a regularity assumption at the endpoint

On every strict prefix with right endpoint s, complete the square for the
test profile f − f(s). Taking s to T removes the shift. This avoids having
to estimate a possibly singular boundary term at a terminal focal point.
-/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology

variable {R θ f : ℝ → ℝ} {T s : ℝ}

private theorem complete_square {y d k a v : ℝ} (h : d ≤ -y^2 / 2 - k) :
    d * a^2 + y * (2 * a * v) ≤ 2 * v^2 - k * a^2 := by
  linarith only [sq_nonneg (2 * v - y * a), mul_le_mul_of_nonneg_right h (sq_nonneg a)]

private theorem prefix_index (hs : s ∈ Ico 0 T) (hR : ContinuousOn R (Icc 0 T))
    (hθ : ∀ t ∈ Ico 0 T, DifferentiableAt ℝ θ t ∧ deriv θ t ≤ -(θ t)^2 / 2 - R t)
    (hf : ContDiff ℝ 1 f) :
    0 ≤ (∫ t in (0 : ℝ)..s, 2 * (deriv f t)^2 - R t * (f t - f s)^2) +
      θ 0 * (f 0 - f s)^2 := by
  let g (t : ℝ) := θ t * (f t - f s)^2
  let p (t : ℝ) := 2 * (deriv f t)^2 - R t * (f t - f s)^2
  have hsub : Icc 0 s ⊆ Ico 0 T := fun _ hx => ⟨hx.1, hx.2.trans_lt hs.2⟩
  have hder (t : ℝ) (ht : t ∈ Icc 0 s) :
      HasDerivAt g (deriv θ t * (f t - f s)^2 +
        θ t * (2 * (f t - f s) * deriv f t)) t := by
    have hv := ((hf.differentiable (by norm_num) t).hasDerivAt.sub_const (f s)).pow 2
    simpa [g, Pi.pow_apply] using! (hθ t (hsub ht)).1.hasDerivAt.mul hv
  have hp : ContinuousOn p (Icc 0 s) := by
    exact (continuousOn_const.mul ((hf.continuous_deriv le_rfl).continuousOn.pow 2)).sub
      ((hR.mono (Icc_subset_Icc_right hs.2.le)).mul
        ((hf.continuous.continuousOn.sub continuousOn_const).pow 2))
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g := g) (g' := fun t => deriv θ t * (f t - f s)^2 + θ t * (2 * (f t - f s) * deriv f t))
    hs.1 (fun _ ht => (hder _ ht).continuousAt.continuousWithinAt)
    (fun _ ht => (hder _ (Ioo_subset_Icc_self ht)).hasDerivWithinAt)
    (hp.integrableOn_Icc) (fun t ht => complete_square (hθ t (hsub (Ioo_subset_Icc_self ht))).2)
  simpa [p, g, neg_le_iff_add_nonneg] using h

/-- A traced Riccati supersolution in the focusing sign convention controls
the scalar form for all C¹ profiles, even if the terminal time is focal.
No convergence sign on R is needed. -/
theorem tracedIndexForm_nonneg_of_riccati (hT : 0 ≤ T) (hR : ContinuousOn R (Icc 0 T))
    (hθ : ∀ t ∈ Ico 0 T, DifferentiableAt ℝ θ t ∧ deriv θ t ≤ -(θ t)^2 / 2 - R t)
    (hf : ContDiff ℝ 1 f) (hz : f T = 0) :
    0 ≤ tracedIndexForm R T (θ 0) f := by
  rcases hT.eq_or_lt with he | ht
  · subst T
    simp [tracedIndexForm, hz]
  let c (t : ℝ) := max 0 (min T t)
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hmaps : MapsTo c univ (Icc 0 T) :=
    fun t _ => ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hRc : Continuous (R ∘ c) :=
    continuousOn_univ.mp (hR.comp hc.continuousOn hmaps)
  let p (s t : ℝ) := 2 * (deriv f t)^2 - R (c t) * (f t - f s)^2
  have hp : Continuous (Function.uncurry p) := by
    exact (continuous_const.mul (((hf.continuous_deriv le_rfl).comp continuous_snd).pow 2)).sub
      ((hRc.comp continuous_snd).mul
        (((hf.continuous.comp continuous_snd).sub (hf.continuous.comp continuous_fst)).pow 2))
  let q (s : ℝ) := (∫ t in (0 : ℝ)..s, p s t) + θ 0 * (f 0 - f s)^2
  have hq : Continuous q :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := p) (a₀ := 0) (μ := MeasureTheory.volume) hp continuous_id).add
        (continuous_const.mul ((continuous_const.sub hf.continuous).pow 2))
  have heq (s : ℝ) (hs : s ∈ Icc 0 T) :
      q s = (∫ t in (0 : ℝ)..s, 2 * (deriv f t)^2 - R t * (f t - f s)^2) +
        θ 0 * (f 0 - f s)^2 := by
    unfold q
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.1]
    intro t ht'
    have hc' : c t = t := by simp only [c, min_eq_right (ht'.2.trans hs.2), max_eq_right ht'.1]
    simp only [p, hc']
  have nonneg : 0 ≤ q T := by
    apply ge_of_tendsto (hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Tendsto q (𝓝[<] T) _)
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    rw [heq s (Ioo_subset_Icc_self hs)]
    exact prefix_index ⟨hs.1.le, hs.2⟩ hR hθ hf
  rw [heq T ⟨hT, le_rfl⟩] at nonneg
  simpa only [hz, sub_zero, tracedIndexForm] using nonneg

end PseudoRiemannian.Penrose
