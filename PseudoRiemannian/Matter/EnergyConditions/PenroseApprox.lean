import PseudoRiemannian.Matter.EnergyConditions.PenroseFocalMatrix
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Smooth one-corner tests suffice for the screen index

Approximate each velocity by a polynomial, integrate and apply a constant
slope correction. The correction preserves the two endpoints of each
piece, hence the common value at the corner and the initial shape term.
-/

namespace PseudoRiemannian.Penrose

open Set Filter MeasureTheory
open scoped ContDiff Topology Matrix Polynomial

local notation "V₂" => (Fin 2 → ℝ)
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

variable {a b : ℝ}

private theorem polynomial_smooth (P : ℝ[X]) :
    ContDiff ℝ ∞ (fun t => P.eval t) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact hp.add hq
  | monomial n r => simp only [Polynomial.eval_monomial]; fun_prop

/-- Endpoint-preserving scalar approximation with simultaneous error
bounds for position and velocity. -/
theorem smooth_jet_approx (hab : a < b) {f v : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (v t) t) (hc : ContinuousOn v (Icc a b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g a = f a ∧ g b = f b ∧
      ∀ t ∈ Icc a b, ‖g t - f t‖ ≤ 2 * ε * (b - a) ∧ ‖deriv g t - v t‖ ≤ 2 * ε := by
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn a b v hc ε hε
  let w : ℝ → ℝ := fun t => P.eval t
  have hw : ContDiff ℝ ∞ w := polynomial_smooth P
  let F := fun t => f a + ∫ u in a..t, w u
  have hF (t : ℝ) : HasDerivAt F (w t) t := by
    have h := intervalIntegral.integral_hasDerivAt_right
      (hw.continuous.intervalIntegrable a t) hw.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      hw.continuous.continuousAt
    simpa [F] using h.const_add (f a)
  have hs : ContDiff ℝ ∞ F := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hF t).differentiableAt, ?_⟩
    rwa [show deriv F = w from funext fun t => (hF t).deriv]

  have hFa : F a = f a := by simp [F]
  have herror (t : ℝ) (ht : t ∈ Icc a b) : ‖F t - f t‖ ≤ ε * (t - a) := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t => F t - f t)
      (f' := fun t => w t - v t) (a := a) (b := b) (C := ε)
      (fun x hx => ((hF x).sub (hd x hx)).hasDerivWithinAt)
      (fun x hx => (hP x (Ico_subset_Icc_self hx)).le) t ht
    simpa only [hFa, sub_self, sub_zero] using h
  let c := (f b - F b) / (b - a)
  have hc' : ‖c‖ ≤ ε := by
    unfold c
    rw [norm_div, Real.norm_of_nonneg (sub_pos.mpr hab).le, norm_sub_rev]
    exact (div_le_iff₀ (sub_pos.mpr hab)).mpr (herror b (right_mem_Icc.mpr hab.le))
  let g := fun t => F t + (t - a) * c
  refine ⟨g, hs.add (by fun_prop), ?_, ?_, ?_⟩
  · simp [g, hFa]
  · unfold g c
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
    ring
  intro t ht
  constructor
  · unfold g
    rw [add_sub_right_comm]
    apply (norm_add_le _ _).trans
    rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr ht.1)]
    have h := mul_le_mul_of_nonneg_left hc' (sub_nonneg.mpr ht.1)
    nlinarith [herror t ht, mul_nonneg hε.le (sub_nonneg.mpr ht.2)]
  · have hg : HasDerivAt g (w t + 1 * c) t :=
      (hF t).add (((hasDerivAt_id' t).sub_const a).mul_const c)
    rw [hg.deriv, one_mul, add_sub_right_comm]
    apply (norm_add_le _ _).trans
    have h : ‖w t - v t‖ ≤ ε := (hP t ht).le
    linarith

/-- The restricted maps converge in the sup norm. Using continuous maps
makes products in the quadratic density continuous operations. -/
private def UniformOn (a b : ℝ) (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (G : ℕ → C(Icc a b, ℝ)) (g : C(Icc a b, ℝ)), Tendsto G atTop (𝓝 g) ∧
    (∀ n t, G n t = F n t) ∧ (∀ t, g t = f t)

namespace UniformOn

variable {F G : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}

private theorem of_bound (hF : ∀ n, ContinuousOn (F n) (Icc a b))
    (hf : ContinuousOn f (Icc a b)) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 ≤ δ n) (hz : Tendsto δ atTop (𝓝 0))
    (h : ∀ n t, t ∈ Icc a b → ‖F n t - f t‖ ≤ δ n) : UniformOn a b F f := by
  let X : ℕ → C(Icc a b, ℝ) := fun n =>
    ⟨_, continuousOn_iff_continuous_domRestrict.mp (hF n)⟩
  let x : C(Icc a b, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hf⟩
  refine ⟨X, x, ?_, fun _ _ => rfl, fun _ => rfl⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ((X n - x).norm_le (hδ n)).mpr fun t => h n t t.property) hz

private theorem const (hf : ContinuousOn f (Icc a b)) : UniformOn a b (fun _ => f) f := by
  let x : C(Icc a b, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hf⟩
  exact ⟨fun _ => x, x, tendsto_const_nhds, fun _ _ => rfl, fun _ => rfl⟩

private theorem add (h : UniformOn a b F f) (k : UniformOn a b G g) :
    UniformOn a b (fun n t => F n t + G n t) (fun t => f t + g t) := by
  obtain ⟨X, x, hx, hX, he⟩ := h
  obtain ⟨Y, y, hy, hY, hf⟩ := k
  refine ⟨_, _, hx.add hy, ?_, ?_⟩
  · intro n t
    change X n t + Y n t = _
    rw [hX, hY]
  · intro t
    change x t + y t = _
    rw [he, hf]

private theorem sub (h : UniformOn a b F f) (k : UniformOn a b G g) :
    UniformOn a b (fun n t => F n t - G n t) (fun t => f t - g t) := by
  obtain ⟨X, x, hx, hX, he⟩ := h
  obtain ⟨Y, y, hy, hY, hf⟩ := k
  refine ⟨_, _, hx.sub hy, ?_, ?_⟩
  · intro n t
    change X n t - Y n t = _
    rw [hX, hY]
  · intro t
    change x t - y t = _
    rw [he, hf]

private theorem mul (h : UniformOn a b F f) (k : UniformOn a b G g) :
    UniformOn a b (fun n t => F n t * G n t) (fun t => f t * g t) := by
  obtain ⟨X, x, hx, hX, he⟩ := h
  obtain ⟨Y, y, hy, hY, hf⟩ := k
  refine ⟨_, _, hx.mul hy, ?_, ?_⟩
  · intro n t
    change X n t * Y n t = _
    rw [hX, hY]
  · intro t
    change x t * y t = _
    rw [he, hf]

private theorem integral (hab : a ≤ b) (h : UniformOn a b F f) :
    Tendsto (fun n => ∫ x in a..b, F n x) atTop (𝓝 (∫ x in a..b, f x)) := by
  obtain ⟨X, x, hx, hX, he⟩ := h
  have hF (n : ℕ) : ContinuousOn (F n) (Icc a b) :=
    continuousOn_iff_continuous_domRestrict.mpr ((X n).continuous.congr (hX n))
  have hf : ContinuousOn f (Icc a b) :=
    continuousOn_iff_continuous_domRestrict.mpr (x.continuous.congr he)
  have hlim : Tendsto (fun n => ‖X n - x‖ * |b - a|) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hx).mul_const |b - a|
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  rw [← intervalIntegral.integral_sub ((hF n).intervalIntegrable_of_Icc hab)
    (hf.intervalIntegrable_of_Icc hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [uIoc_of_le hab] at ht
  let r : Icc a b := ⟨t, Ioc_subset_Icc_self ht⟩
  have hb : ‖X n r - x r‖ ≤ ‖X n - x‖ := (X n - x).norm_coe_le_norm r
  rw [hX, he] at hb
  exact hb

end UniformOn

private theorem smooth_piece (hab : a < b) {f v : ℝ → V₂}
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (v t) t) (hc : ContinuousOn v (Icc a b)) :
    ∃ F D : ℕ → ℝ → V₂,
      (∀ n, ContDiff ℝ ∞ (F n) ∧ F n a = f a ∧ F n b = f b ∧
        (∀ t, HasDerivAt (F n) (D n t) t) ∧ Continuous (D n)) ∧
      (∀ i, UniformOn a b (fun n t => F n t i) (fun t => f t i)) ∧
      ∀ i, UniformOn a b (fun n t => D n t i) (fun t => v t i) := by
  obtain ⟨ε, _, hp, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hv (i : Fin 2) : ContinuousOn (fun t => v t i) (Icc a b) :=
    (continuous_apply i).comp_continuousOn hc
  have hd' (i : Fin 2) (t : ℝ) (ht : t ∈ Icc a b) := hasDerivAt_pi.mp (hd t ht) i
  choose g hg hga hgb hb using fun (n : ℕ) (i : Fin 2) =>
    smooth_jet_approx hab (hd' i) (hv i) (hp n)
  let F := fun n t (i : Fin 2) => g n i t
  let D := fun n t (i : Fin 2) => deriv (g n i) t
  have hD (n i) : Continuous (deriv (g n i)) :=
    (contDiff_infty_iff_deriv.mp (hg n i)).2.continuous
  refine ⟨F, D, ?_, ?_, ?_⟩
  · intro n
    exact ⟨contDiff_pi.mpr (hg n), funext (hga n), funext (hgb n),
      fun t => hasDerivAt_pi.mpr fun i =>
        ((contDiff_infty_iff_deriv.mp (hg n i)).1 t).hasDerivAt, continuous_pi (hD n)⟩
  · intro i
    have hl : Tendsto (fun n => 2 * ε n * (b - a)) atTop (𝓝 0) := by
      simpa using (hz.const_mul 2).mul_const (b - a)
    exact UniformOn.of_bound (fun n => (hg n i).continuous.continuousOn)
      (fun t ht => (hd' i t ht).continuousAt.continuousWithinAt)
      (fun n => mul_nonneg (mul_nonneg zero_le_two (hp n).le) (sub_nonneg.mpr hab.le))
      hl (fun n t ht => (hb n i t ht).1)
  · intro i
    have hl : Tendsto (fun n => 2 * ε n) atTop (𝓝 0) := by simpa using hz.const_mul 2
    exact UniformOn.of_bound (fun n => (hD n i).continuousOn) (hv i)
      (fun n => mul_nonneg zero_le_two (hp n).le) hl (fun n t ht => (hb n i t ht).2)

private theorem density_limit {R : ℝ → M₂}
    (hR : ∀ i j, ContinuousOn (fun t => R t i j) (Icc a b))
    {F D : ℕ → ℝ → V₂} {f v : ℝ → V₂}
    (h : ∀ i, UniformOn a b (fun n t => F n t i) (fun t => f t i))
    (hv : ∀ i, UniformOn a b (fun n t => D n t i) (fun t => v t i)) :
    UniformOn a b (fun n t => screenDensity (R t) (F n t) (D n t))
      (fun t => screenDensity (R t) (f t) (v t)) := by
  have hr (i j : Fin 2) := UniformOn.const (hR i j)
  have hy (i : Fin 2) := ((hr i 0).mul (h 0)).add ((hr i 1).mul (h 1))
  simp only [screenDensity, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact (((hv 0).mul (hv 0)).add ((hv 1).mul (hv 1))).sub
    (((hy 0).mul (h 0)).add ((hy 1).mul (h 1)))

/-- Every one-corner C¹ trial has smooth-sided approximants with the same
initial, joint and terminal values. Their full index forms converge. -/
theorem ScreenTrial.smooth_approx {s T : ℝ} (W : ScreenTrial s T) (S : M₂)
    {R : ℝ → M₂} (hR : TidalOn R T) (hs : s ∈ Ioo 0 T) :
    ∃ Y : ℕ → ScreenTrial s T,
      (∀ n, ContDiff ℝ ∞ (Y n).left ∧ ContDiff ℝ ∞ (Y n).right ∧
        (Y n).left 0 = W.left 0 ∧ (Y n).left s = W.left s) ∧
      Tendsto (fun n => (Y n).index S R) atTop (𝓝 (W.index S R)) := by
  obtain ⟨L, DL, hL, hL₀, hL₁⟩ := smooth_piece hs.1 W.dleft W.cleft
  obtain ⟨U, DU, hU, hU₀, hU₁⟩ := smooth_piece hs.2 W.dright W.cright
  let Y : ℕ → ScreenTrial s T := fun n =>
    { left := L n
      right := U n
      dl := DL n
      dr := DU n
      dleft := fun t _ => (hL n).2.2.2.1 t
      dright := fun t _ => (hU n).2.2.2.1 t
      cleft := (hL n).2.2.2.2.continuousOn
      cright := (hU n).2.2.2.2.continuousOn
      joint := (hL n).2.2.1.trans (W.joint.trans (hU n).2.1.symm)
      terminal := (hU n).2.2.1.trans W.terminal }
  refine ⟨Y, fun n => ⟨(hL n).1, (hU n).1, (hL n).2.1, (hL n).2.2.1⟩, ?_⟩
  have hl := (density_limit (R := R)
    (fun i j => (hR.continuous i j).mono (Icc_subset_Icc_right hs.2.le)) hL₀ hL₁).integral hs.1.le
  have hu := (density_limit (R := R)
    (fun i j => (hR.continuous i j).mono (Icc_subset_Icc_left hs.1.le)) hU₀ hU₁).integral hs.2.le
  have hb : Tendsto (fun n => (S *ᵥ L n 0) ⬝ᵥ L n 0) atTop
      (𝓝 ((S *ᵥ W.left 0) ⬝ᵥ W.left 0)) := by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n =>
      congrArg (fun v : V₂ => (S *ᵥ v) ⬝ᵥ v) (hL n).2.1.symm
  exact (hb.add hl).add hu

/-- It suffices to check the sign on trials with globally smooth sides.
No uniform smoothness assumption on the original trial is needed. -/
theorem nonnegativeScreenIndex_of_smooth {S : M₂} {R : ℝ → M₂} {T : ℝ}
    (hR : TidalOn R T)
    (h : ∀ s ∈ Ioo 0 T, ∀ W : ScreenTrial s T, ContDiff ℝ ∞ W.left →
      ContDiff ℝ ∞ W.right → 0 ≤ W.index S R) : NonnegativeScreenIndex S R T := by
  intro s hs W
  obtain ⟨Y, hY, hy⟩ := W.smooth_approx S hR hs
  exact ge_of_tendsto hy (Eventually.of_forall fun n => h s hs (Y n) (hY n).1 (hY n).2.1)

end PseudoRiemannian.Penrose
