import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneCausal

/-! # Equivalence of the quotient criterion and a future causal displacement upstairs -/

namespace PseudoRiemannian.Penrose.Milne

open Real

/-- The closed Minkowski future cone, including its vertex. -/
def Cone (t x y z : ℝ) : Prop := 0 ≤ t ∧ x^2 + y^2 + z^2 ≤ t^2

/-- Use an initial lift with rapidity and axial circle coordinate zero.
The covering map has time coordinate `−τ cosh y` and boost coordinate `τ sinh y`. -/
def Lifted (p q : Event) (y z : ℝ) : Prop :=
  Cone (tau p - tau q * cosh y) (q.2.1 - p.2.1) (tau q * sinh y) z

theorem lifted_iff (p q : Event) (y z : ℝ) :
    Lifted p q y z ↔ tau q ≤ tau p ∧ cost p q y z ≤ (tau p - tau q)^2 := by
  have hsq : (tau p - tau q * cosh y)^2 -
      ((q.2.1 - p.2.1)^2 + (tau q * sinh y)^2 + z^2) =
      (tau p - tau q)^2 - cost p q y z := by
    unfold cost
    rw [mul_pow, sinh_sq]
    ring
  constructor
  · rintro ⟨ht, hspace⟩
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left (one_le_cosh y) (tau_pos q).le],
      by linarith⟩
  · rintro ⟨ht, hcost⟩
    refine ⟨?_, by linarith⟩
    apply nonneg_of_mul_nonneg_right _ (tau_pos p)
    unfold cost at hcost
    nlinarith [sq_nonneg (q.2.1 - p.2.1), sq_nonneg z,
      pow_le_pow_left₀ (tau_pos q).le ht 2]

theorem shortest_lift (a : AddCircle (1 : ℝ)) :
    ∃ u : ℝ, (u : AddCircle (1 : ℝ)) = a ∧ |u| = ‖a‖ := by
  obtain ⟨x⟩ := a
  change ∃ u : ℝ, (u : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) ∧
    |u| = ‖(x : AddCircle (1 : ℝ))‖
  refine ⟨x - round x • (1 : ℝ), ?_, ?_⟩
  · rw [AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]
  · rw [zsmul_eq_mul, mul_one, UnitAddCircle.norm_eq]

theorem norm_le_lift (u : ℝ) : ‖(u : AddCircle (1 : ℝ))‖ ≤ |u| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le u 0

/-- The minimum-distance formula is exact, including the case of antipodal
lifts on either circle. -/
theorem causal_iff_lifted (p q : Event) :
    Causal p q ↔ ∃ y z : ℝ, (y : AddCircle (1 : ℝ)) = q.2.2.1 - p.2.2.1 ∧
      (z : AddCircle (1 : ℝ)) = q.2.2.2 - p.2.2.2 ∧ Lifted p q y z := by
  unfold Causal
  rw [dist_eq_norm, dist_eq_norm]
  constructor
  · rintro ⟨ht,h⟩
    obtain ⟨y,hy,hy'⟩ := shortest_lift (q.2.2.1 - p.2.2.1)
    obtain ⟨z,hz,hz'⟩ := shortest_lift (q.2.2.2 - p.2.2.2)
    refine ⟨y,z,hy,hz,(lifted_iff p q y z).mpr ⟨ht,?_⟩⟩
    rw [← hy', ← hz'] at h
    unfold cost at h ⊢
    simpa only [sq_abs, cosh_abs] using h
  · rintro ⟨y,z,hy,hz,h⟩
    obtain ⟨ht,hcost⟩ := (lifted_iff p q y z).mp h
    refine ⟨ht,le_trans ?_ hcost⟩
    rw [← hy, ← hz]
    unfold cost
    have hcosh : cosh ‖(y : AddCircle (1 : ℝ))‖ ≤ cosh y :=
      cosh_le_cosh.mpr (by rw [abs_norm]; exact norm_le_lift y)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_le_lift z) 2
    rw [sq_abs] at hsq
    exact add_le_add (add_le_add le_rfl hsq) (mul_le_mul_of_nonneg_left
      (sub_le_sub hcosh le_rfl)
      (mul_nonneg (mul_nonneg (by norm_num) (tau_pos p).le) (tau_pos q).le))

end PseudoRiemannian.Penrose.Milne
