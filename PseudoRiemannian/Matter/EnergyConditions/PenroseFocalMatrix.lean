import PseudoRiemannian.Matter.EnergyConditions.PenroseFocal

/-!
# A singular Jacobi matrix forces a negative transverse test

A kernel vector at a focal point determines a Jacobi field. Reversing time
and applying Grönwall to its phase state rules out simultaneous vanishing
of position and velocity, including when the kernel has dimension two.
-/

namespace PseudoRiemannian.Penrose

open Set
open scoped Matrix

local notation "V₂" => (Fin 2 → ℝ)
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

variable {R J V : ℝ → M₂} {s T : ℝ}

/-- The transverse comparison uses arbitrary piecewise C¹ vector fields.
This differs from the traced scalar index condition. -/
def NonnegativeScreenIndex (S : M₂) (R : ℝ → M₂) (T : ℝ) : Prop :=
  ∀ s ∈ Ioo 0 T, ∀ W : ScreenTrial s T, 0 ≤ W.index S R

/-- Matrix Jacobi system in parallel screen coordinates. No nonfocality
or absence of conjugate points is assumed. -/
structure JacobiSystem (R J V : ℝ → M₂) (T : ℝ) : Prop where
  initial : J 0 = 1
  shape : (V 0)ᵀ = V 0
  velocity : ∀ t ∈ Ico 0 T, ∀ i j, HasDerivAt (fun u => J u i j) (V t i j) t
  equation : ∀ t ∈ Ico 0 T, ∀ i j, HasDerivAt (fun u => V u i j) (-((R t * J t) i j)) t

private theorem mulVec_deriv {F : ℝ → M₂} {G : M₂} {t : ℝ}
    (hd : ∀ i j, HasDerivAt (fun u => F u i j) (G i j) t) (v : V₂) :
    HasDerivAt (fun u => F u *ᵥ v) (G *ᵥ v) t := by
  refine hasDerivAt_pi.mpr ?_
  intro i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ((hd i 0).mul_const _).fun_add ((hd i 1).mul_const _)

private noncomputable def phase (Y P : ℝ → V₂) (s t : ℝ) := (Y (s - t), P (s - t))

private noncomputable def revVel (R : ℝ → M₂) (Y P : ℝ → V₂) (s t : ℝ) :=
  (-P (s-t), R (s-t) *ᵥ Y (s-t))

private theorem phase_deriv {Y P : ℝ → V₂} {t : ℝ}
    (hY : HasDerivAt Y (P (s-t)) (s-t))
    (hP : HasDerivAt P (-(R (s-t) *ᵥ Y (s-t))) (s-t)) :
    HasDerivAt (phase Y P s) (revVel R Y P s t) t := by
  have hl := (hasDerivAt_id' t).const_sub s
  have hd := (hY.scomp t hl).prodMk (hP.scomp t hl)
  simpa [phase, revVel, Function.comp_def] using! hd

private theorem bounded_operator (hR : TidalOn R T) :
    ∃ K : ℝ, ∀ t ∈ Icc 0 T, ∀ y p : V₂, ‖(-p, R t *ᵥ y)‖ ≤ K * ‖(y,p)‖ := by
  have hrow (i : Fin 2) : ContinuousOn (fun t => ‖R t i 0‖ + ‖R t i 1‖) (Icc 0 T) :=
    (hR.continuous i 0).norm.add (hR.continuous i 1).norm
  obtain ⟨M, hm⟩ := isCompact_Icc.bddAbove_image ((hrow 0).add (hrow 1))
  let K := max 1 M
  refine ⟨K, fun t ht y p => ?_⟩
  have hM : (‖R t 0 0‖ + ‖R t 0 1‖) + (‖R t 1 0‖ + ‖R t 1 1‖) ≤ M :=
    hm ⟨t, ht, rfl⟩
  have hK : 1 ≤ K := le_max_left _ _
  have hk (i : Fin 2) : ‖R t i 0‖ + ‖R t i 1‖ ≤ K := by
    fin_cases i
    · exact (le_add_of_nonneg_right (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans
        (hM.trans (le_max_right _ _))
    · exact (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans
        (hM.trans (le_max_right _ _))
  simp only [Prod.norm_def, norm_neg]
  apply max_le ((le_max_right _ _).trans (le_mul_of_one_le_left
    (le_trans (norm_nonneg y) (le_max_left _ _)) hK))
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (zero_le_one.trans hK)
    ((norm_nonneg y).trans (le_max_left _ _)))).mpr
  intro i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc
    _ ≤ ‖R t i 0‖ * ‖y‖ + ‖R t i 1‖ * ‖y‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_le_pi_norm y _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm y _) (norm_nonneg _))
    _ ≤ K * max ‖y‖ ‖p‖ := by
      rw [← add_mul]
      exact mul_le_mul (hk i) (le_max_left _ _) (norm_nonneg _) (zero_le_one.trans hK)

private theorem nonzero_jet (hR : TidalOn R T) (hs : s ∈ Ioo 0 T)
    {Y P : ℝ → V₂} (hY : ∀ t ∈ Icc 0 s, HasDerivAt Y (P t) t)
    (hP : ∀ t ∈ Icc 0 s, HasDerivAt P (-(R t *ᵥ Y t)) t)
    (hi : Y 0 ≠ 0) (hz : Y s = 0) : P s ≠ 0 := by
  intro hp
  obtain ⟨K, hK⟩ := bounded_operator hR
  have hr (t : ℝ) (ht : t ∈ Icc 0 s) : s - t ∈ Icc 0 s :=
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have hd (t : ℝ) (ht : t ∈ Icc 0 s) : HasDerivAt (phase Y P s) (revVel R Y P s t) t :=
    phase_deriv (hY _ (hr t ht)) (hP _ (hr t ht))
  have h0 : phase Y P s 0 = 0 := by simp [phase, hz, hp]
  have he := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := phase Y P s) (f' := revVel R Y P s) (K := K)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    h0 (fun t ht => hK (s - t)
      (Icc_subset_Icc_right hs.2.le (hr t (Ico_subset_Icc_self ht))) _ _) s ⟨hs.1.le, le_rfl⟩
  exact hi (by simpa [phase] using congrArg Prod.fst he)

namespace JacobiSystem

variable (H : JacobiSystem R J V T)

include H in
/-- A singular projection yields a Jacobi field with zero value and
nonzero derivative there. No assumption on multiplicity is required. -/
theorem focalField (hR : TidalOn R T) (hs : s ∈ Ioo 0 T) (hd : (J s).det = 0) :
    Nonempty (FocalField (V 0) R s) := by
  obtain ⟨v, hv, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  let Y (t : ℝ) := J t *ᵥ v
  let P (t : ℝ) := V t *ᵥ v
  have hsub : Icc 0 s ⊆ Ico 0 T := fun _ ht => ⟨ht.1, ht.2.trans_lt hs.2⟩
  have hY (t : ℝ) (ht : t ∈ Icc 0 s) : HasDerivAt Y (P t) t :=
    mulVec_deriv (H.velocity t (hsub ht)) v
  have hP (t : ℝ) (ht : t ∈ Icc 0 s) : HasDerivAt P (-(R t *ᵥ Y t)) t := by
    have h := mulVec_deriv (F := V) (G := -(R t * J t)) (H.equation t (hsub ht)) v
    simpa only [P, Y, Matrix.neg_mulVec, Matrix.mulVec_mulVec] using h
  have h0 : Y 0 = v := by simp [Y, H.initial]
  exact ⟨⟨Y, P, hY, hP, by rw [h0], hker,
    nonzero_jet hR hs hY hP (h0.symm ▸ hv) hker⟩⟩

include H in
theorem negative_index_of_focal (hR : TidalOn R T) (hs : s ∈ Ioo 0 T)
    (hd : (J s).det = 0) : ∃ W : ScreenTrial s T, W.index (V 0) R < 0 := by
  obtain ⟨F⟩ := H.focalField hR hs hd
  exact F.exists_negative_trial H.shape hR ⟨hs.1.le, hs.2⟩

include H in
theorem det_ne_zero_of_nonnegative (hR : TidalOn R T)
    (hi : NonnegativeScreenIndex (V 0) R T) (hs : s ∈ Ico 0 T) : (J s).det ≠ 0 := by
  rcases hs.1.eq_or_lt with he | h
  · subst s
    simp [H.initial]
  intro hd
  obtain ⟨W, hw⟩ := H.negative_index_of_focal hR ⟨h, hs.2⟩ hd
  exact hw.not_ge (hi s ⟨h, hs.2⟩ W)

end JacobiSystem
end PseudoRiemannian.Penrose
