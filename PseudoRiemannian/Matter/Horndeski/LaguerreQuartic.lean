import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# Laguerre's inequality for a real-rooted quartic

Programme F (research branch).

Hyperbolicity of a principal symbol along a line `s ↦ P(ξ + s τ)` requires the restricted
polynomial to be real-rooted. A real-rooted polynomial cannot have a negative local maximum, which
is Laguerre's inequality `p'² - p p'' ≥ 0`. This file proves that inequality for every real-rooted
quartic and the resulting obstruction.

* `laguerre_rootedQuartic`: for `p = c (X - r₁)(X - r₂)(X - r₃)(X - r₄)` with real `c, rᵢ`,
  `p'(x)² - p(x) p''(x) = c² Σᵢ Πⱼ≠ᵢ (x - rⱼ)² ≥ 0` for every real `x`.
* `not_rootedQuartic_of_neg_local_max`: a polynomial with `p(0) < 0`, `p'(0) = 0` and
  `p''(0) < 0` is not of that form, i.e. it has a non-real root.
-/

namespace PseudoRiemannian.Horndeski

open Polynomial

/-- The real-rooted quartic `c (X - r₁)(X - r₂)(X - r₃)(X - r₄)`. -/
noncomputable def rootedQuartic (c r₁ r₂ r₃ r₄ : ℝ) : ℝ[X] :=
  C c * (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄)

/-- The Laguerre expression `p'² - p p''` of a real-rooted quartic is the explicit sum of squares
`c² Σᵢ Πⱼ≠ᵢ (x - rⱼ)²`. -/
theorem laguerre_rootedQuartic_eq (c r₁ r₂ r₃ r₄ x : ℝ) :
    ((derivative (rootedQuartic c r₁ r₂ r₃ r₄)).eval x) ^ 2
        - (rootedQuartic c r₁ r₂ r₃ r₄).eval x
          * (derivative (derivative (rootedQuartic c r₁ r₂ r₃ r₄))).eval x
      = c ^ 2 * (((x - r₂) * (x - r₃) * (x - r₄)) ^ 2 + ((x - r₁) * (x - r₃) * (x - r₄)) ^ 2
          + ((x - r₁) * (x - r₂) * (x - r₄)) ^ 2 + ((x - r₁) * (x - r₂) * (x - r₃)) ^ 2) := by
  simp only [rootedQuartic, derivative_mul, derivative_C, derivative_sub, derivative_X,
    derivative_add, zero_mul, zero_add, sub_zero, eval_mul, eval_add, eval_sub, eval_C, eval_X,
    mul_one]
  ring

/-- **Laguerre's inequality** for a real-rooted quartic: `p'(x)² - p(x) p''(x) ≥ 0`. -/
theorem laguerre_rootedQuartic (c r₁ r₂ r₃ r₄ x : ℝ) :
    0 ≤ ((derivative (rootedQuartic c r₁ r₂ r₃ r₄)).eval x) ^ 2
        - (rootedQuartic c r₁ r₂ r₃ r₄).eval x
          * (derivative (derivative (rootedQuartic c r₁ r₂ r₃ r₄))).eval x := by
  rw [laguerre_rootedQuartic_eq]
  positivity

/-- **A negative local maximum obstructs real-rootedness.** If `p(0) < 0`, `p'(0) = 0` and
`p''(0) < 0`, then `p` is not `c (X - r₁)(X - r₂)(X - r₃)(X - r₄)` for any real `c, rᵢ`. -/
theorem not_rootedQuartic_of_neg_local_max (p : ℝ[X]) (h0 : p.eval 0 < 0)
    (h1 : (derivative p).eval 0 = 0) (h2 : (derivative (derivative p)).eval 0 < 0) :
    ¬ ∃ c r₁ r₂ r₃ r₄ : ℝ, p = rootedQuartic c r₁ r₂ r₃ r₄ := by
  rintro ⟨c, r₁, r₂, r₃, r₄, rfl⟩
  have hL := laguerre_rootedQuartic c r₁ r₂ r₃ r₄ 0
  rw [h1] at hL
  nlinarith [mul_pos_of_neg_of_neg h0 h2]

end PseudoRiemannian.Horndeski
