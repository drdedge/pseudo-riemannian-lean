import PseudoRiemannian.Matter.EnergyConditions.PenroseTransport

/-!
# Transport of the initial acceleration and its metric pairing
-/

namespace PseudoRiemannian.ChartTransition

open Set Filter Topology
open scoped ContDiff Matrix

variable {n : ℕ} {g g' : MetricField n} (e : ChartTransition g g')
  {c d : ℝ → (Fin n → ℝ)} {s : ℝ}

private theorem acc_deriv (hd : ContDiffAt ℝ 2 d s) (a : Fin n) :
    deriv (deriv d) s a = curveAcc d a s := by
  have h₁ : ContDiffAt ℝ 1 (deriv d) s :=
    (hd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const
  have he : curveVel d a =ᶠ[𝓝 s] fun t => deriv d t a := by
    filter_upwards [hd.eventually (by simp)] with t ht
    exact (hasDerivAt_pi.mp (ht.differentiableAt (by norm_num)).hasDerivAt a).deriv
  have h := (hasDerivAt_pi.mp (h₁.differentiableAt one_ne_zero).hasDerivAt a).congr_of_eventuallyEq he
  rw [show curveAcc d a s = deriv (curveVel d a) s by
    simp only [curveAcc, iteratedDeriv_succ, iteratedDeriv_zero]; rfl]
  exact h.deriv.symm

/-- In coordinates where Γ vanishes, the ordinary acceleration is the
Jacobian image of the original covariant acceleration. -/
theorem acceleration_in_normal_coordinates (hg : g'.IsSmooth 1) (hc : ContDiffAt ℝ 2 c s)
    (hx : c s ∈ e.overlap) (he : d =ᶠ[𝓝 s] e.toFun ∘ c)
    (hz : ∀ α μ ν, g'.christoffel α μ ν (e.toFun (c s)) = 0) :
    deriv (deriv d) s = jacobian e.toFun (c s) *ᵥ
      (fun l => curveAcc c l s + ∑ i, ∑ j, g.christoffel l i j (c s) *
        curveVel c i s * curveVel c j s) := by
  have hd : ContDiffAt ℝ 2 d s :=
    (((e.smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (e.isOpen_overlap.mem_nhds hx)).comp s hc).congr_of_eventuallyEq he
  ext a
  let J := jacobian e.toFun (c s)
  let v := fun j => curveVel c j s
  have h :
      (∑ l, J a l * curveAcc c l s) +
      (∑ i, ∑ j, (∑ l, J a l * g.christoffel l i j (c s)) * v i * v j) =
      ∑ l, J a l * (curveAcc c l s +
          ∑ i, ∑ j, g.christoffel l i j (c s) * v i * v j) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    conv_lhs =>
      enter [2, i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  unfold J at h
  simp only [e.jacobian_christoffel hx hg, hz, mul_zero, Finset.sum_const_zero, zero_add] at h
  rw [acc_deriv hd, e.chartAccel hc hx he a, add_comm]
  exact h

/-- The transition Jacobian preserves the inner product on the overlap. -/
theorem inner_pushforward {x : Fin n → ℝ} (hx : x ∈ e.overlap) (u v : Fin n → ℝ) :
    g'.inner (e.toFun x) (jacobian e.toFun x *ᵥ u) (jacobian e.toFun x *ᵥ v) =
      g.inner x u v := by
  unfold MetricField.inner
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    enter [2, a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs =>
    enter [2, a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e.val_eq_pullback hx]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end PseudoRiemannian.ChartTransition
