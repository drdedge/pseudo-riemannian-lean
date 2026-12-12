import PseudoRiemannian.Matter.Horndeski.LaguerreQuartic

/-!
# Angular determinant on the timelike stealth Schwarzschild–de Sitter branch

The field equations and the slicing criterion are inputs. Here σ = 1/3 + μ/(Λ r³),
v = X² Π/(F Φ), s = Λ X² Φ Π/(Ψ U²), t = F/U. We prove the sign and location of
the transition for the normalized angular matrix, including the equality case.
The final lemma applies the F-11 Laguerre test to a line through a crossing of
the two diagonal entries, with nonzero angular mixing.
-/

namespace PseudoRiemannian.Horndeski

noncomputable section

/-- Upper root of the reduced determinant. -/
def stealthCut (v : ℝ) : ℝ := (4 + 3*v + 4*Real.sqrt (1 + v)) / (8 + 9*v)

/-- Determinant of W after kinetic normalization. The second term is W₁₂². -/
def stealthAngularDet (s t v σ : ℝ) : ℝ :=
  (s * (1 - σ) / 2) * t - s*t*v*(3*σ - 1)^2 / (16*σ)

theorem stealthCut_mem {v : ℝ} (hv : 0 < v) :
    1/3 < stealthCut v ∧ stealthCut v < 1 := by
  have hd : 0 < 8 + 9*v := by positivity
  have hs := Real.sq_sqrt (show 0 ≤ 1 + v by positivity)
  have hn := Real.sqrt_nonneg (1 + v)
  unfold stealthCut
  constructor
  · rw [lt_div_iff₀ hd]
    linarith
  · rw [div_lt_iff₀ hd]
    nlinarith [sq_nonneg (Real.sqrt (1 + v) - 1)]

/-- On the positive-mass branch the lower root is excluded. -/
theorem stealthAngularDet_neg_iff {s t v σ : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hv : 0 < v) (hσ : 1/3 < σ) :
    stealthAngularDet s t v σ < 0 ↔ stealthCut v < σ := by
  have hx : 0 < σ := by linarith
  have hd : 0 < 8 + 9*v := by positivity
  have hr := Real.sq_sqrt (show 0 ≤ 1 + v by positivity)
  have hu : 1 ≤ Real.sqrt (1 + v) := by
    nlinarith [Real.sqrt_nonneg (1 + v)]
  have hlo : 0 < (8 + 9*v)*σ - (4 + 3*v - 4*Real.sqrt (1 + v)) := by
    linarith [mul_lt_mul_of_pos_left hσ hd]
  have heq : (16*σ*(8 + 9*v)) * stealthAngularDet s t v σ =
      (s*t*((8 + 9*v)*σ - (4 + 3*v - 4*Real.sqrt (1 + v)))) *
      (4 + 3*v + 4*Real.sqrt (1 + v) - σ*(8 + 9*v)) := by
    unfold stealthAngularDet
    field_simp
    ring_nf
    rw [hr]
    ring
  have neg_mul {a b : ℝ} (ha : 0 < a) : a*b < 0 ↔ b < 0 := by
    simpa using (mul_lt_mul_iff_right₀ ha : a*b < a*0 ↔ b < 0)
  rw [← neg_mul (show 0 < 16*σ*(8+9*v) by positivity), heq,
      neg_mul (mul_pos (mul_pos hs ht) hlo), sub_neg, stealthCut,
      div_lt_iff₀ hd]

/-- The determinant is negative inside the transition radius, in cubed coordinates. -/
theorem stealthAngularDet_radius {s t v μ Λ r : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hv : 0 < v) (hμ : 0 < μ) (hΛ : 0 < Λ) (hr : 0 < r) :
    stealthAngularDet s t v (1/3 + μ/(Λ*r^3)) < 0 ↔
      r^3 < μ / (Λ * (stealthCut v - 1/3)) := by
  have hcut := sub_pos.mpr (stealthCut_mem hv).1
  rw [stealthAngularDet_neg_iff hs ht hv (by exact lt_add_of_pos_right _ (by positivity)),
      add_comm (1/3 : ℝ), ← sub_lt_iff_lt_add, lt_div_iff₀ (by positivity),
      lt_div_iff₀ (by positivity)]
  ring_nf

open Polynomial

/-- At a crossing the diagonal entries are αᵢ x + bᵢ x². A positive squared
mixing term and opposite linear slopes exclude real splitting along this line. -/
theorem stealth_crossing_not_rooted (a b c d w : ℝ) (hw : 0 < w) (hac : a*c < 0) :
    ¬ ∃ k r₁ r₂ r₃ r₄ : ℝ,
      (C a * X + C b * X^2) * (C c * X + C d * X^2) - C w =
      rootedQuartic k r₁ r₂ r₃ r₄ := by
  apply not_rootedQuartic_of_neg_local_max
  · simpa using hw
  · simp [derivative_mul]
  · simp [derivative_mul]
    nlinarith

end
end PseudoRiemannian.Horndeski
