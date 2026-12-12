import PseudoRiemannian.Matter.EnergyConditions.PenroseGlobalFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A strict focal point gives a negative two-component index test

Cut a nonzero Jacobi field off at its zero s. Perturb both pieces by
ε times Z(t) = (t − T) Y'(s). Integration by parts leaves the linear
term 2 ε (s − T) |Y'(s)|², strictly negative for positive ε when s < T.
The scalar (traced) index form would lose the direction of this test.
-/

namespace PseudoRiemannian.Penrose

open Set MeasureTheory
open scoped Matrix

local notation "V₂" => (Fin 2 → ℝ)
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

/-- A continuous symmetric tidal matrix in a Euclidean screen. -/
structure TidalOn (R : ℝ → M₂) (T : ℝ) : Prop where
  continuous : ∀ i j, ContinuousOn (fun t => R t i j) (Icc 0 T)
  symmetric : ∀ t ∈ Icc 0 T, (R t)ᵀ = R t

/-- Admissible test with one possible corner. The two velocities are
actual one-sided jets of the two regular pieces. -/
structure ScreenTrial (s T : ℝ) where
  left : ℝ → V₂
  right : ℝ → V₂
  dl : ℝ → V₂
  dr : ℝ → V₂
  dleft : ∀ t ∈ Icc 0 s, HasDerivAt left (dl t) t
  dright : ∀ t ∈ Icc s T, HasDerivAt right (dr t) t
  cleft : ContinuousOn dl (Icc 0 s)
  cright : ContinuousOn dr (Icc s T)
  joint : left s = right s
  terminal : right T = 0

/-- Jacobi equation with the initial second fundamental form S. -/
structure FocalField (S : M₂) (R : ℝ → M₂) (s : ℝ) where
  Y : ℝ → V₂
  P : ℝ → V₂
  velocity : ∀ t ∈ Icc 0 s, HasDerivAt Y (P t) t
  equation : ∀ t ∈ Icc 0 s, HasDerivAt P (-(R t *ᵥ Y t)) t
  initial : P 0 = S *ᵥ Y 0
  focal : Y s = 0
  regular : P s ≠ 0

variable {S : M₂} {R : ℝ → M₂} {s T : ℝ}

noncomputable def screenDensity (B : M₂) (y v : V₂) : ℝ :=
  v ⬝ᵥ v - (B *ᵥ y) ⬝ᵥ y

/-- Index form in a parallel screen, including the initial shape term. -/
noncomputable def ScreenTrial.index (W : ScreenTrial s T) (S : M₂) (R : ℝ → M₂) : ℝ :=
  (S *ᵥ W.left 0) ⬝ᵥ W.left 0 +
    (∫ t in (0 : ℝ)..s, screenDensity (R t) (W.left t) (W.dl t)) +
    (∫ t in s..T, screenDensity (R t) (W.right t) (W.dr t))

private theorem symmetric_pair (A : M₂) (h : Aᵀ = A) (x y : V₂) :
    (A *ᵥ x) ⬝ᵥ y = (A *ᵥ y) ⬝ᵥ x := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h]

private theorem quadratic_expand (A : M₂) (h : Aᵀ = A) (x z : V₂) (ε : ℝ) :
    (A *ᵥ (x + ε • z)) ⬝ᵥ (x + ε • z) =
      (A *ᵥ x) ⬝ᵥ (x + (2 * ε) • z) + ε^2 * ((A *ᵥ z) ⬝ᵥ z) := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, symmetric_pair A h z x]
  ring

private theorem density_expand (A : M₂) (h : Aᵀ = A) (x v z w : V₂) (ε : ℝ) :
    screenDensity A (x + ε • z) (v + ε • w) =
      ((-(A *ᵥ x)) ⬝ᵥ (x + (2 * ε) • z) + v ⬝ᵥ (v + (2 * ε) • w)) +
        ε^2 * screenDensity A z w := by
  unfold screenDensity
  rw [quadratic_expand A h]
  have hv := quadratic_expand 1 (by simp) v w ε
  simp only [Matrix.one_mulVec] at hv
  rw [hv, neg_dotProduct]
  ring

private theorem dot_deriv {f g : ℝ → V₂} {u v : V₂} {t : ℝ}
    (hf : HasDerivAt f u t) (hg : HasDerivAt g v t) :
    HasDerivAt (fun x => f x ⬝ᵥ g x) (u ⬝ᵥ g t + f t ⬝ᵥ v) t := by
  simp only [dotProduct, Fin.sum_univ_two]
  have hd (i : Fin 2) := (hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i)
  convert (hd 0).add (hd 1) using 1
  ring

private theorem density_continuous {D : Set ℝ} {f v : ℝ → V₂}
    (hR : ∀ i j, ContinuousOn (fun t => R t i j) D)
    (hf : ContinuousOn f D) (hv : ContinuousOn v D) :
    ContinuousOn (fun t => screenDensity (R t) (f t) (v t)) D := by
  have c (i : Fin 2) : ContinuousOn (fun t => f t i) D := (continuous_apply i).comp_continuousOn hf
  have d (i : Fin 2) : ContinuousOn (fun t => v t i) D := (continuous_apply i).comp_continuousOn hv
  have e (i : Fin 2) : ContinuousOn (fun t => (R t *ᵥ f t) i) D := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ((hR i 0).mul (c 0)).add ((hR i 1).mul (c 1))
  simp only [screenDensity, dotProduct, Fin.sum_univ_two]
  exact (((d 0).mul (d 0)).add ((d 1).mul (d 1))).sub
    (((e 0).mul (c 0)).add ((e 1).mul (c 1)))

namespace FocalField

variable (F : FocalField S R s)

noncomputable def correction (T t : ℝ) : V₂ := (t - T) • F.P s

private theorem diff_correction (T t : ℝ) :
    HasDerivAt (F.correction T) (F.P s) t := by
  simpa [correction] using! ((hasDerivAt_id' t).sub_const T).smul_const (F.P s)

/-- Perturb the cut-off Jacobi field, keeping the final endpoint fixed. -/
noncomputable def trial (T ε : ℝ) : ScreenTrial s T where
  left t := F.Y t + ε • F.correction T t
  right t := ε • F.correction T t
  dl t := F.P t + ε • F.P s
  dr _ := ε • F.P s
  dleft t ht := (F.velocity t ht).fun_add ((F.diff_correction T t).const_smul ε)
  dright t _ := (F.diff_correction T t).const_smul ε
  cleft := ContinuousOn.add (fun _ ht => (F.equation _ ht).continuousAt.continuousWithinAt)
    continuousOn_const
  cright := continuousOn_const
  joint := by rw [F.focal, zero_add]
  terminal := by simp [correction]

private noncomputable def boundary (T ε t : ℝ) : ℝ :=
  F.P t ⬝ᵥ (F.Y t + (2 * ε) • F.correction T t)

private noncomputable def correctionDensity (T t : ℝ) : ℝ :=
  screenDensity (R t) (F.correction T t) (F.P s)

private theorem density_identity (hR : TidalOn R T) (hs : s ≤ T)
    (ε t : ℝ) (ht : t ∈ Icc 0 s) :
    HasDerivAt (F.boundary T ε)
      (screenDensity (R t) ((F.trial T ε).left t) ((F.trial T ε).dl t) -
        ε^2 * F.correctionDensity T t) t := by
  simp only [trial, correctionDensity, density_expand _ (hR.symmetric t
    (Icc_subset_Icc_right hs ht)), add_sub_cancel_right]
  exact dot_deriv (F.equation t ht) ((F.velocity t ht).fun_add
    ((F.diff_correction T t).const_smul (2 * ε)))


private theorem left_formula (hS : Sᵀ = S) (hR : TidalOn R T) (hs : s ∈ Ico 0 T)
    (ε : ℝ) :
    (S *ᵥ (F.trial T ε).left 0) ⬝ᵥ (F.trial T ε).left 0 +
      (∫ t in (0 : ℝ)..s, screenDensity (R t) ((F.trial T ε).left t) ((F.trial T ε).dl t)) =
    (2 * ε) * ((s - T) * (F.P s ⬝ᵥ F.P s)) +
      ε ^ 2 * ((S *ᵥ F.correction T 0) ⬝ᵥ F.correction T 0 +
        (∫ t in (0 : ℝ)..s, F.correctionDensity T t)) := by
  have hR' (i j : Fin 2) := (hR.continuous i j).mono (Icc_subset_Icc_right hs.2.le)
  have hl := (density_continuous hR'
    (f := (F.trial T ε).left) (v := (F.trial T ε).dl)
    (fun t ht => ((F.trial T ε).dleft t ht).continuousAt.continuousWithinAt)
    (F.trial T ε).cleft).intervalIntegrable_of_Icc (μ := volume) hs.1
  have hc : IntervalIntegrable (F.correctionDensity T) volume 0 s :=
    (density_continuous hR' (f := F.correction T) (v := fun _ => F.P s)
      (fun t _ => (F.diff_correction T t).continuousAt.continuousWithinAt)
      continuousOn_const).intervalIntegrable_of_Icc hs.1
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := F.boundary T ε) hs.1
    (fun t ht => (F.density_identity hR hs.2.le ε t ht).continuousAt.continuousWithinAt)
    (fun t ht => F.density_identity hR hs.2.le ε t (Ioo_subset_Icc_self ht))
    (hl.sub (hc.const_mul (ε ^ 2)))
  rw [intervalIntegral.integral_sub hl (hc.const_mul (ε ^ 2)),
    intervalIntegral.integral_const_mul] at hft
  have h0 : (S *ᵥ (F.trial T ε).left 0) ⬝ᵥ (F.trial T ε).left 0 =
      F.boundary T ε 0 + ε ^ 2 * ((S *ᵥ F.correction T 0) ⬝ᵥ F.correction T 0) := by
    unfold boundary
    rw [F.initial]
    exact quadratic_expand S hS _ _ _
  have hend : F.boundary T ε s = (2 * ε) * ((s-T) * (F.P s ⬝ᵥ F.P s)) := by
    simp only [boundary, F.focal, zero_add, correction, dotProduct_smul, smul_eq_mul]
  rw [hend] at hft
  rw [h0]
  linarith only [hft]

private theorem right_formula (T ε : ℝ) :
    (∫ t in s..T, screenDensity (R t) ((F.trial T ε).right t) ((F.trial T ε).dr t)) =
      ε ^ 2 * (∫ t in s..T, F.correctionDensity T t) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [trial, correctionDensity, screenDensity, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

/-- Quadratic remainder for the test perturbation. Its sign is immaterial. -/
noncomputable def cost (T : ℝ) : ℝ :=
  (S *ᵥ F.correction T 0) ⬝ᵥ F.correction T 0 +
    (∫ t in (0 : ℝ)..s, F.correctionDensity T t) +
    (∫ t in s..T, F.correctionDensity T t)

theorem index_trial (hS : Sᵀ = S) (hR : TidalOn R T) (hs : s ∈ Ico 0 T)
    (ε : ℝ) : (F.trial T ε).index S R =
      (2 * ε) * ((s - T) * (F.P s ⬝ᵥ F.P s)) + ε^2 * F.cost T := by
  rw [ScreenTrial.index, F.left_formula hS hR hs, F.right_formula, cost]
  ring

private theorem exists_negative_quadratic {a : ℝ} (ha : a < 0) (b : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ 2 * ε * a + ε ^ 2 * b < 0 := by
  let ε := -a / (|b| + 1)
  have he : 0 < ε := div_pos (neg_pos.mpr ha) (by positivity)
  have h : ε * (|b| + 1) = -a := div_mul_cancel₀ _ (by positivity)
  have hh := mul_le_mul_of_nonneg_left (le_abs_self b) he.le
  have hd : 2 * a + ε * b < 0 := by linarith
  refine ⟨ε, he, ?_⟩
  linarith only [mul_neg_of_pos_of_neg he hd]

include F in
/-- A focal point strictly before T rules out nonnegativity on all
continuous, piecewise C¹ transverse test fields vanishing at T. -/
theorem exists_negative_trial (hS : Sᵀ = S) (hR : TidalOn R T) (hs : s ∈ Ico 0 T) :
    ∃ W : ScreenTrial s T, W.index S R < 0 := by
  have hp : 0 < F.P s ⬝ᵥ F.P s := by
    have hn : 0 ≤ F.P s ⬝ᵥ F.P s :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact lt_of_le_of_ne hn (Ne.symm (mt dotProduct_self_eq_zero.mp F.regular))
  obtain ⟨ε, _, hε⟩ := exists_negative_quadratic
    (mul_neg_of_neg_of_pos (sub_neg.mpr hs.2) hp) (F.cost T)
  exact ⟨F.trial T ε, by rwa [F.index_trial hS hR hs]⟩

end FocalField
end PseudoRiemannian.Penrose
