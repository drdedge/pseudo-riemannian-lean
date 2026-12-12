import PseudoRiemannian.Matter.EnergyConditions.PenroseTubeFrameODE

/-! # A parallel frame with one prescribed solution as its first column -/

namespace PseudoRiemannian.Penrose

open Set
open scoped Matrix

variable {n : ℕ}

variable {a b : ℝ} {B : ℝ → (Matrix (Fin n) (Fin n) ℝ)}

private theorem transport_vector {Z : ℝ → (Matrix (Fin n) (Fin n) ℝ)}
    (hd : ∀ t ∈ Icc a b, ∀ i j, HasDerivAt (fun u => Z u i j) ((B t * Z t) i j) t)
    (v : (Fin n → ℝ)) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivAt (fun u => Z u *ᵥ v) (B t *ᵥ (Z t *ᵥ v)) t := by
  rw [Matrix.mulVec_mulVec]
  apply hasDerivAt_pi.mpr
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ => (hd t ht i j).mul_const (v j)

/-- An invertible matrix of initial data at any time produces a frame
throughout the interval. The proof uses uniqueness in either time direction. -/
theorem exists_fundamental_matrix {r : ℝ} (hr : r ∈ Icc a b)
    (hc : ∀ i j, ContinuousOn (fun t => B t i j) (Icc a b))
    {E₀ : (Matrix (Fin n) (Fin n) ℝ)} (he : E₀.det ≠ 0) :
    ∃ E : ℝ → (Matrix (Fin n) (Fin n) ℝ), E r = E₀ ∧ (∀ t ∈ Icc a b, (E t).det ≠ 0) ∧
      ∀ t ∈ Icc a b, ∀ i j, HasDerivAt (fun u => E u i j) ((B t * E t) i j) t := by
  have hab : a ≤ b := hr.1.trans hr.2
  choose z hz hd using fun j : Fin n => solve_matrix_column hab hc (Pi.single j 1)
  let F (t : ℝ) : (Matrix (Fin n) (Fin n) ℝ) := Matrix.of fun i j => z j t i
  have hF : F a = 1 := by
    ext i j
    simp [F,hz,Matrix.one_apply,Pi.single_apply]
  have hD (t) (ht : t ∈ Icc a b) (i j) :
      HasDerivAt (fun u => F u i j) ((B t * F t) i j) t :=
    hasDerivAt_pi.mp (hd j t ht) i
  have hinv (t) (ht : t ∈ Icc a b) : IsUnit (F t).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro v w heq
    have h := matrix_solution_unique hc (transport_vector hD v)
      (transport_vector hD w) ht heq (show a ∈ Icc a b from ⟨le_rfl,hab⟩)
    simpa [hF] using h
  let D := (F r)⁻¹ * E₀
  refine ⟨fun t => F t * D, ?_, ?_, ?_⟩
  · exact Matrix.mul_nonsing_inv_cancel_left _ _ (hinv r hr)
  · intro t ht
    simp only [D, Matrix.det_mul]
    exact mul_ne_zero (hinv t ht).ne_zero
      (mul_ne_zero ((F r).isUnit_nonsing_inv_det (hinv r hr)).ne_zero he)
  · intro t ht i j
    rw [← Matrix.mul_assoc]
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun k _ => (hD t ht i k).mul_const (D k j)

/-- If the first prescribed column is the curve velocity and that velocity
solves the same transport equation, the first column stays equal to it. -/
theorem exists_parallel_matrix [NeZero n] {v : ℝ → (Fin n → ℝ)} {E₀ : (Matrix (Fin n) (Fin n) ℝ)} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hc : ∀ i j, ContinuousOn (fun t => B t i j) (Icc a b))
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (B t *ᵥ v t) t)
    (he : E₀.det ≠ 0) (h0 : ∀ i, E₀ i 0 = v 0 i) :
    ∃ E : ℝ → (Matrix (Fin n) (Fin n) ℝ), E 0 = E₀ ∧ (∀ t ∈ Icc a b, (E t).det ≠ 0) ∧
      (∀ t ∈ Icc a b, ∀ i, E t i 0 = v t i) ∧
      ∀ t ∈ Icc a b, ∀ i j, HasDerivAt (fun u => E u i j) ((B t * E t) i j) t := by
  have hz : (0 : ℝ) ∈ Icc a b := ⟨ha,hb⟩
  obtain ⟨E,hE,hinv,hD⟩ := exists_fundamental_matrix hz hc he
  refine ⟨E,hE,hinv,?_,hD⟩
  have hcol (t) (ht : t ∈ Icc a b) :
      HasDerivAt (fun u => (E u).col 0) (B t *ᵥ (E t).col 0) t :=
    hasDerivAt_pi.mpr fun i => hD t ht i 0
  have hstart : (E 0).col 0 = v 0 := by rw [hE]; exact funext h0
  intro t ht i
  exact congrFun (matrix_solution_unique hc hcol hv hz hstart ht) i

end PseudoRiemannian.Penrose
