import PseudoRiemannian.Matter.EnergyConditions.PenroseJacobiIVPCompact
import PseudoRiemannian.Matter.EnergyConditions.PenroseFocalMatrix
import PseudoRiemannian.Matter.EnergyConditions.PenroseJacobi

/-!
# Optical comparison from a prescribed screen curvature

The screen equation is solved on the whole given interval from its
continuous tidal matrix and symmetric initial shape. A negative-index
argument excludes interior focal points, after which the determinant
comparison applies. No variation through geodesics is supplied here.
-/

namespace PseudoRiemannian.Penrose

open Set Metric
open scoped NNReal Matrix

local notation "V₂" => (Fin 2 → ℝ)
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ
local notation "P₂" => V₂ × V₂

variable {T : ℝ} {B : ℝ → M₂} {S : M₂}

private noncomputable def rhs (B : ℝ → M₂) (t : ℝ) (p : P₂) : P₂ :=
  (p.2, -(B t *ᵥ p.1))

private theorem rhs_continuous (hB : TidalOn B T) :
    ContinuousOn (fun p : ℝ × P₂ => rhs B p.1 p.2) (Icc 0 T ×ˢ (univ : Set P₂)) := by
  refine ContinuousOn.prodMk continuous_snd.snd.continuousOn ?_
  apply ContinuousOn.neg
  apply continuousOn_pi.mpr
  intro i
  have hb (j : Fin 2) := (hB.continuous i j).comp
    (continuous_fst.continuousOn : ContinuousOn (@Prod.fst ℝ P₂) (Icc 0 T ×ˢ univ))
    (fun _ hp => hp.1)
  have hc (j : Fin 2) := (continuous_apply j).comp
    (continuous_snd.fst : Continuous fun p : ℝ × P₂ => p.2.1)
  change ContinuousOn (fun p : ℝ × P₂ => (B p.1 *ᵥ p.2.1) i) (Icc 0 T ×ˢ univ)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ((hb 0).mul (hc 0).continuousOn).add ((hb 1).mul (hc 1).continuousOn)

private theorem rhs_lipschitz (hB : TidalOn B T) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzWith K (rhs B t) := by
  have hs := (isCompact_Icc (a := 0) (b := T)).prod (isCompact_closedBall (0 : P₂) 1)
  obtain ⟨M, hm⟩ := hs.bddAbove_image
    ((rhs_continuous hB).norm.mono (prod_mono (Subset.refl _) (subset_univ _)))
  let K := Real.toNNReal M
  have hbound (t : ℝ) (ht : t ∈ Icc 0 T) (p : P₂) : ‖rhs B t p‖ ≤ K * ‖p‖ := by
    by_cases hp : p = 0
    · simp [hp, rhs]
    have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    let q := ‖p‖⁻¹ • p
    have hq : q ∈ closedBall (0 : P₂) 1 := by
      rw [mem_closedBall, dist_zero_right]
      simp only [q, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne', le_refl]
    have hM : ‖rhs B t q‖ ≤ M := hm ⟨(t, q), ⟨ht, hq⟩, rfl⟩
    have he : rhs B t q = ‖p‖⁻¹ • rhs B t p := by
      simp [rhs, q, Matrix.mulVec_smul, Prod.smul_mk]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      ← div_eq_inv_mul, div_le_iff₀ hpos] at hM
    exact hM.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal M) hpos.le)
  refine ⟨K, fun t ht => LipschitzWith.of_dist_le_mul ?_⟩
  intro p q
  have hdiff : rhs B t p - rhs B t q = rhs B t (p - q) := by
    ext i <;> simp [rhs, Matrix.mulVec_sub]
    abel
  rw [dist_eq_norm, dist_eq_norm, hdiff]
  exact hbound t ht _

private theorem column_solution (hB : TidalOn B T) (hT : 0 ≤ T) (p : P₂) :
    ∃ z : ℝ → P₂, z 0 = p ∧ ∀ t ∈ Icc 0 T, HasDerivAt z (rhs B t (z t)) t := by
  obtain ⟨K, hK⟩ := rhs_lipschitz hB
  apply exists_solution_of_uniform_lipschitz hT hK _ _ p
  · intro x
    exact (rhs_continuous hB).comp
      (continuous_id.prodMk (continuous_const (y := x))).continuousOn
      (fun _ ht => ⟨ht, mem_univ _⟩)
  · intro t _
    simp [rhs]

/-- The screen Jacobi equation admits normalized matrix solutions on every
finite positive interval, with any prescribed symmetric initial shape. -/
theorem TidalOn.exists_jacobiSystem (hB : TidalOn B T) (hT : 0 < T) (hS : Sᵀ = S) :
    ∃ J V, JacobiSystem B J V T ∧ V 0 = S := by
  let p (j : Fin 2) : P₂ := (fun i => (1 : M₂) i j, fun i => S i j)
  choose z hz hd using fun j => column_solution hB hT.le (p j)
  let J (t : ℝ) : M₂ := Matrix.of fun i j => (z j t).1 i
  let V (t : ℝ) : M₂ := Matrix.of fun i j => (z j t).2 i
  have h₀ : J 0 = 1 := by
    ext i j
    simp only [J, Matrix.of_apply, hz, p]
  have h₁ : V 0 = S := by
    ext i j
    simp only [V, Matrix.of_apply, hz, p]
  refine ⟨J, V, ⟨h₀, by rwa [h₁], ?_, ?_⟩, h₁⟩
  · intro t ht i j
    have h := (ContinuousLinearMap.fst ℝ V₂ V₂).hasFDerivAt.comp_hasDerivAt t
      (hd j t (Ico_subset_Icc_self ht))
    exact hasDerivAt_pi.mp h i
  · intro t ht i j
    have h := (ContinuousLinearMap.snd ℝ V₂ V₂).hasFDerivAt.comp_hasDerivAt t
      (hd j t (Ico_subset_Icc_self ht))
    exact hasDerivAt_pi.mp h i

/-- A nonnegative one-corner screen index rules out an interior focal
point for the solution constructed from the curvature and initial shape.
No endpoint invertibility is necessary. -/
theorem TidalOn.exists_screenJacobi (hB : TidalOn B T) (hT : 0 < T) (hS : Sᵀ = S)
    (hi : NonnegativeScreenIndex S B T) {θ₀ : ℝ} (hθ : S 0 0 + S 1 1 = θ₀) :
    Nonempty (ScreenJacobi (fun t => B t 0 0 + B t 1 1) T θ₀) := by
  obtain ⟨J, V, H, hV⟩ := hB.exists_jacobiSystem hT hS
  have hs : V 0 0 1 = V 0 1 0 := congrArg (fun A : M₂ => A 1 0) H.shape
  have hb (t : ℝ) (ht : t ∈ Ico 0 T) : B t 0 1 = B t 1 0 :=
    congrArg (fun A : M₂ => A 1 0) (hB.symmetric t (Ico_subset_Icc_self ht))
  rw [← hV] at hθ hi
  exact ⟨⟨J, V, B, H.initial, hs, hθ, hb, fun _ _ => rfl, H.velocity, H.equation,
    fun _ ht => H.det_ne_zero_of_nonnegative hB hi ht⟩⟩

/-- The affine length bound from a continuous tidal matrix, symmetric
initial shape and the transverse variational inequality. -/
theorem time_le_of_screenIndex (hB : TidalOn B T) (hT : 0 < T) (hS : Sᵀ = S)
    (hi : NonnegativeScreenIndex S B T) {θ₀ : ℝ} (hθ : S 0 0 + S 1 1 = θ₀)
    (hneg : θ₀ < 0) (hn : ∀ t ∈ Ico 0 T, 0 ≤ B t 0 0 + B t 1 1) :
    T ≤ -2 / θ₀ := by
  obtain ⟨D⟩ := hB.exists_screenJacobi hT hS hi hθ
  exact D.time_le hneg hn

end PseudoRiemannian.Penrose
