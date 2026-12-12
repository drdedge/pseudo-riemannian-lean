import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneCausalOrder
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Sqrt

/-! # Straight displacement of a future causal arc in a flat chart -/

namespace PseudoRiemannian.Penrose.Milne

open Set Real

local notation "V" => (Fin 4 → ℝ)

private theorem support {t x y z T X Y Z : ℝ} (h : Cone t x y z) (H : Cone T X Y Z) :
    0 ≤ T*t - X*x - Y*y - Z*z := by
  have hd : X*x + Y*y + Z*z ≤ T*t := by
    apply le_of_sq_le_sq _ (mul_nonneg H.1 h.1)
    have hm := mul_le_mul H.2 h.2 (by positivity) (sq_nonneg _)
    nlinarith only [hm, sq_nonneg (X*y - Y*x), sq_nonneg (X*z - Z*x),
      sq_nonneg (Y*z - Z*y)]
  linarith

private theorem cone_of_support {t x y z : ℝ}
    (h : ∀ T X Y Z, Cone T X Y Z → 0 ≤ T*t - X*x - Y*y - Z*z) :
    Cone t x y z := by
  have ht : 0 ≤ t := by simpa using h 1 0 0 0 (by norm_num [Cone])
  let L := √(x^2 + y^2 + z^2)
  have hl : 0 ≤ L := sqrt_nonneg _
  have he : L^2 = x^2 + y^2 + z^2 := sq_sqrt (by positivity)
  have hv := h L x y z ⟨hl,he.ge⟩
  have hle : L ≤ t := by
    rcases hl.eq_or_lt with hzero|hpos
    · exact hzero ▸ ht
    exact le_of_mul_le_mul_left (by nlinarith only [hv,he]) hpos
  exact ⟨ht,he.ge.trans (pow_le_pow_left₀ hl hle 2)⟩

/-- The cone is cut out by its supporting linear inequalities. Each
corresponding scalar function on the curve has nonnegative derivative. -/
theorem cone_chord {c : ℝ → V} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ s ∈ Icc a b, DifferentiableAt ℝ c s)
    (hc : ∀ s ∈ Icc a b, Cone (deriv c s 0) (deriv c s 1) (deriv c s 2) (deriv c s 3)) :
    Cone (c b 0 - c a 0) (c b 1 - c a 1) (c b 2 - c a 2) (c b 3 - c a 3) := by
  apply cone_of_support
  intro T X Y Z h
  let f := fun s => T * c s 0 - X * c s 1 - Y * c s 2 - Z * c s 3
  have hf (s) (hs : s ∈ Icc a b) : HasDerivAt f
      (T * deriv c s 0 - X * deriv c s 1 - Y * deriv c s 2 - Z * deriv c s 3) s := by
    have h' := hasDerivAt_pi.mp (hd s hs).hasDerivAt
    exact ((((h' 0).const_mul T).sub ((h' 1).const_mul X)).sub
      ((h' 2).const_mul Y)).sub ((h' 3).const_mul Z)
  have hm : MonotoneOn f (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hf s (interior_subset hs)).deriv]
        exact support (hc s (interior_subset hs)) h)
  have hle := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  unfold f at hle
  linarith only [hle]

end PseudoRiemannian.Penrose.Milne
