import PseudoRiemannian.Matter.EnergyConditions.PenroseJacobiIVPCompact
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Parallel transport for continuous time-dependent linear systems

Solve column by column from the left endpoint. Backwards uniqueness makes
every transition matrix invertible, even without any a priori determinant
bound. -/

namespace PseudoRiemannian.Penrose

open Set Metric
open scoped NNReal Matrix

variable {n : ℕ}

variable {a b : ℝ} {B : ℝ → (Matrix (Fin n) (Fin n) ℝ)}

/-- Compact time intervals give a common Lipschitz constant for the
whole family of matrix-vector products. -/
theorem uniform_matrix_lipschitz
    (hc : ∀ i j, ContinuousOn (fun t => B t i j) (Icc a b)) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc a b, LipschitzWith K (B t).mulVec := by
  have hsum : ContinuousOn (fun t => ∑ i, ∑ j, ‖B t i j‖) (Icc a b) := by
    exact continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => (hc i j).norm
  obtain ⟨L,hL⟩ := isCompact_Icc.bddAbove_image hsum
  refine ⟨Real.toNNReal L,fun t ht => LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  rw [dist_eq_norm, dist_eq_norm, ← Matrix.mulVec_sub]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hi : (∑ j, ‖B t i j‖) ≤ Real.toNNReal L := by
    have hu : (∑ i, ∑ j, ‖B t i j‖) ≤ L := hL ⟨t,ht,rfl⟩
    refine le_trans ?_ (hu.trans (Real.le_coe_toNNReal L))
    exact Finset.single_le_sum (f := fun i => ∑ j, ‖B t i j‖)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  simp only [Matrix.mulVec, dotProduct]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (u - v) j) (norm_nonneg _))

theorem solve_matrix_column (hab : a ≤ b)
    (hc : ∀ i j, ContinuousOn (fun t => B t i j) (Icc a b)) (v : (Fin n → ℝ)) :
    ∃ z : ℝ → (Fin n → ℝ), z a = v ∧ ∀ t ∈ Icc a b, HasDerivAt z (B t *ᵥ z t) t := by
  let F (r : ℝ) (x : (Fin n → ℝ)) := B (r + a) *ᵥ x
  have hsub : MapsTo (fun r => r + a) (Icc 0 (b-a)) (Icc a b) := by
    intro r hr
    dsimp only
    constructor <;> linarith [hr.1, hr.2]
  obtain ⟨K,hK⟩ := uniform_matrix_lipschitz hc
  have hd (x : (Fin n → ℝ)) : ContinuousOn (fun t => B t *ᵥ x) (Icc a b) := by
    apply continuousOn_pi.mpr
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum _ fun j _ => (hc i j).mul (continuousOn_const (c := x j))
  obtain ⟨z,hz,hz'⟩ := exists_solution_of_uniform_lipschitz (f := F) (K := K)
    (sub_nonneg.mpr hab) (fun _ hr => hK _ (hsub hr))
    (fun x => (hd x).comp (continuous_id.add continuous_const).continuousOn hsub)
    (fun _ _ => Matrix.mulVec_zero _) v
  refine ⟨fun t => z (t-a), by simpa using hz, ?_⟩
  intro t ht
  have hr : t-a ∈ Icc 0 (b-a) := ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 a⟩
  have h := (hz' _ hr).scomp t ((hasDerivAt_id' t).sub_const a)
  simpa [Function.comp_def,F] using h

theorem matrix_solution_unique
    (hc : ∀ i j, ContinuousOn (fun t => B t i j) (Icc a b))
    {f g : ℝ → (Fin n → ℝ)}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (B t *ᵥ f t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (B t *ᵥ g t) t)
    {r : ℝ} (hr : r ∈ Icc a b) (he : f r = g r) : EqOn f g (Icc a b) := by
  obtain ⟨K,hK⟩ := uniform_matrix_lipschitz hc
  have hf' : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hg' : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  rw [← Icc_union_Icc_eq_Icc hr.1 hr.2]
  apply EqOn.union
  · have hs : Icc a r ⊆ Icc a b := Icc_subset_Icc le_rfl hr.2
    have hd : Ioc a r ⊆ Icc a b := Ioc_subset_Icc_self.trans hs
    exact ODE_solution_unique_of_mem_Icc_left (v := fun t => (B t).mulVec)
      (s := fun _ => univ) (fun _ h => (hK _ (hd h)).lipschitzOnWith)
      (hf'.mono hs) (fun t ht => (hf t (hd ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (hg'.mono hs) (fun t ht => (hg t (hd ht)).hasDerivWithinAt) (fun _ _ => mem_univ _) he
  · have hs : Icc r b ⊆ Icc a b := Icc_subset_Icc hr.1 le_rfl
    have hd : Ico r b ⊆ Icc a b := Ico_subset_Icc_self.trans hs
    exact ODE_solution_unique_of_mem_Icc_right (v := fun t => (B t).mulVec)
      (s := fun _ => univ) (fun _ h => (hK _ (hd h)).lipschitzOnWith)
      (hf'.mono hs) (fun t ht => (hf t (hd ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (hg'.mono hs) (fun t ht => (hg t (hd ht)).hasDerivWithinAt) (fun _ _ => mem_univ _) he

end PseudoRiemannian.Penrose
