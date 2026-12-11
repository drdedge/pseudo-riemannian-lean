import PseudoRiemannian.Matter.EnergyConditions.PenroseVectorFormula

/-!
# Matching the explicit variations at an interior break

The right-hand profile can be extended to zero arbitrarily. Shifting
the auxiliary edge by its change of initial slope preserves the nonlinear
remainder and the second derivative. Thus the two formulas agree at the
break for every variation parameter, not merely to low order there.
-/

namespace PseudoRiemannian.Penrose

local notation "V" => (Fin 4 → ℝ)

/-- Change the initial slope from v to w, keeping the same remainder. -/
noncomputable def edgeShift (p : ℝ → V) (v w : V) (u : ℝ) : V := p u + u • (w-v)

variable {v w acc : V} {p : ℝ → V}

theorem edgeShift_zero (p : ℝ → V) (v w : V) : edgeShift p v w 0 = p 0 := by
  simp [edgeShift]

theorem edgeShift_smooth (v w : V) (hp : ContDiff ℝ 3 p) : ContDiff ℝ 3 (edgeShift p v w) := by
  unfold edgeShift
  fun_prop

theorem edgeShift_first (w : V) (he : HasDerivAt p v 0) :
    HasDerivAt (edgeShift p v w) w 0 := by
  have h := he.add ((hasDerivAt_id' (0 : ℝ)).smul_const (w-v))
  rw [one_smul, show v + (w - v) = w by abel] at h
  exact h

theorem edgeShift_second (v w : V) (hp : ContDiff ℝ 3 p)
    (ha : HasDerivAt (deriv p) acc 0) : HasDerivAt (deriv (edgeShift p v w)) acc 0 := by
  have hd : deriv (edgeShift p v w) = fun u => deriv p u + (w-v) := by
    funext u
    have h := ((hp.differentiable (by norm_num) u).hasDerivAt).add
      ((hasDerivAt_id' u).smul_const (w-v))
    rw [one_smul] at h
    exact h.deriv
  rw [hd]
  exact ha.add_const _

theorem vectorMap_joint (x k n : V) (T : ℝ) (p : ℝ → V)
    {s : ℝ} {W₁ W₂ : ℝ → V} {b₁ b₂ : ℝ → ℝ}
    (hW : W₁ s = W₂ s) (hb : b₁ s = b₂ s) (u : ℝ) :
    vectorMap x k n T p W₁ b₁ ![s,u] =
      vectorMap x k n T (edgeShift p (W₁ 0) (W₂ 0)) W₂ b₂ ![s,u] := by
  have he : edgeShift p (W₁ 0) (W₂ 0) u - x - u • W₂ 0 = p u - x - u • W₁ 0 := by
    unfold edgeShift
    rw [smul_sub]
    abel
  simp only [vectorMap, Matrix.cons_val_zero, Matrix.cons_val_one, he, hb, hW]

end PseudoRiemannian.Penrose
