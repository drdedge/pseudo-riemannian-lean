import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneCausalLift

/-! # Composition of lifted causal displacements on the Milne quotient -/

namespace PseudoRiemannian.Penrose.Milne

open Real

theorem Cone.add {t x y z t' x' y' z' : ℝ}
    (h : Cone t x y z) (h' : Cone t' x' y' z') :
    Cone (t + t') (x + x') (y + y') (z + z') := by
  obtain ⟨ht, hv⟩ := h
  obtain ⟨ht', hv'⟩ := h'
  have hdot : x*x' + y*y' + z*z' ≤ t*t' := by
    apply le_of_sq_le_sq _ (mul_nonneg ht ht')
    have hmul := mul_le_mul hv hv' (by positivity) (sq_nonneg _)
    nlinarith only [hmul, sq_nonneg (x*y' - y*x'), sq_nonneg (x*z' - z*x'),
      sq_nonneg (y*z' - z*y')]
  exact ⟨add_nonneg ht ht', by nlinarith only [hdot,hv,hv']⟩

theorem Cone.boost {t x y z : ℝ} (h : Cone t x y z) (a : ℝ) :
    Cone (cosh a * t - sinh a * y) x (cosh a * y - sinh a * t) z := by
  obtain ⟨ht, hspace⟩ := h
  have hnorm : (cosh a * t - sinh a * y)^2 - (cosh a * y - sinh a * t)^2 =
      t^2 - y^2 := by
    linear_combination (t^2 - y^2) * (cosh_sq_sub_sinh_sq a)
  refine ⟨sub_nonneg.mpr ?_, by linarith⟩
  apply le_of_sq_le_sq _ (mul_nonneg (cosh_pos a).le ht)
  rw [mul_pow, mul_pow, cosh_sq]
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (by nlinarith [sq_nonneg x, sq_nonneg z]) (sq_nonneg _) (by positivity)

theorem Lifted.trans {p q r : Event} {a b c d : ℝ}
    (hp : Lifted p q a b) (hq : Lifted q r c d) : Lifted p r (a+c) (b+d) := by
  have h := Cone.add hp (Cone.boost hq a)
  unfold Lifted
  rw [cosh_add, sinh_add]
  convert h using 1 <;> ring

theorem Causal.trans {p q r : Event} (hp : Causal p q) (hq : Causal q r) :
    Causal p r := by
  obtain ⟨a,b,ha,hb,h⟩ := (causal_iff_lifted p q).mp hp
  obtain ⟨c,d,hc,hd,h'⟩ := (causal_iff_lifted q r).mp hq
  refine (causal_iff_lifted p r).mpr ⟨a+c,b+d,?_,?_,h.trans h'⟩
  · rw [AddCircle.coe_add, ha, hc]
    abel
  · rw [AddCircle.coe_add, hb, hd]
    abel

theorem Causal.eq_of_time_eq {p q : Event} (h : Causal p q) (he : p.1 = q.1) :
    p = q := by
  obtain ⟨a,b,ha,hb,hl⟩ := (causal_iff_lifted p q).mp h
  have ht : tau p = tau q := by rw [tau, tau, he]
  have hcos : cosh a ≤ cosh 0 := by
    rw [cosh_zero]
    apply le_of_mul_le_mul_left _ (tau_pos q)
    have h0 := hl.1
    rw [ht] at h0
    linarith
  have ha0 : a = 0 := by simpa using cosh_le_cosh.mp hcos
  have hv := hl.2
  rw [ht, ha0, cosh_zero, sinh_zero, mul_zero, mul_one, sub_self] at hv
  have hb0 : b = 0 := by nlinarith [sq_nonneg (q.2.1 - p.2.1)]
  have hx : q.2.1 = p.2.1 := by nlinarith [sq_nonneg b]
  rw [ha0, AddCircle.coe_zero] at ha
  rw [hb0, AddCircle.coe_zero] at hb
  exact Prod.ext he (Prod.ext hx.symm (Prod.ext (sub_eq_zero.mp ha.symm).symm
    (sub_eq_zero.mp hb.symm).symm))

theorem Causal.antisymm {p q : Event} (h : Causal p q) (h' : Causal q p) :
    p = q := h.eq_of_time_eq (le_antisymm h.time_le h'.time_le)

end PseudoRiemannian.Penrose.Milne
