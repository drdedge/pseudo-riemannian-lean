import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.Compact

/-!
# The causal diamonds of a contracting Milne cylinder times a circle

The flat covering metric is `−dτ² + dx² + τ² dy² + dz²` with remaining
proper time `τ = exp (−t)`. The two circular factors have unit coordinate
periods. Their distances select the shortest boost and translation lifts.
No lower bound on the spatial injectivity radius as τ tends to zero is needed.
-/

namespace PseudoRiemannian.Penrose.Milne

open Set

abbrev Space := ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)
abbrev Event := ℝ × Space

noncomputable def tau (p : Event) : ℝ := Real.exp (-p.1)

theorem tau_pos (p : Event) : 0 < tau p := Real.exp_pos _

theorem tau_continuous : Continuous tau := Real.continuous_exp.comp continuous_fst.neg

theorem tau_le_iff {p q : Event} : tau q ≤ tau p ↔ p.1 ≤ q.1 := by
  rw [tau, tau, Real.exp_le_exp, neg_le_neg_iff]

/-- The squared spatial contribution in the covering interval formula
for a specified lift displacement `(y,z)`. -/
noncomputable def cost (p q : Event) (y z : ℝ) : ℝ :=
  (q.2.1 - p.2.1)^2 + z^2 + 2 * tau p * tau q * (Real.cosh y - 1)

/-- The future causal relation in terms of the shortest circle distances. -/
def Causal (p q : Event) : Prop :=
  tau q ≤ tau p ∧
  cost p q (dist q.2.2.1 p.2.2.1) (dist q.2.2.2 p.2.2.2) ≤ (tau p - tau q)^2

theorem Causal.refl (p : Event) : Causal p p := by
  simp [Causal, cost]

theorem causal_closed : IsClosed {a : Event × Event | Causal a.1 a.2} := by
  have hp : Continuous (fun a : Event × Event => tau a.1) := tau_continuous.comp continuous_fst
  have hq : Continuous (fun a : Event × Event => tau a.2) := tau_continuous.comp continuous_snd
  refine (isClosed_le hq hp).inter (isClosed_le ?_ ((hp.sub hq).pow 2))
  unfold cost
  fun_prop

theorem Causal.time_le {p q : Event} (h : Causal p q) : p.1 ≤ q.1 := tau_le_iff.mp h.1

theorem Causal.space_bound {p q : Event} (h : Causal p q) :
    |q.2.1 - p.2.1| ≤ tau p - tau q := by
  have hterm := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (tau_pos p).le) (tau_pos q).le)
    (sub_nonneg.mpr (Real.one_le_cosh (dist q.2.2.1 p.2.2.1)))
  have hsq := h.2
  unfold cost at hsq
  exact le_of_sq_le_sq (by rw [sq_abs]; linarith [sq_nonneg (dist q.2.2.2 p.2.2.2)])
    (sub_nonneg.mpr h.1)

/-- Compactness on the quotient. The two time bounds keep every fixed
diamond away from the contracted end. -/
theorem compact_diamonds (p q : Event) :
    IsCompact {r | Causal p r ∧ Causal r q} := by
  have hp : IsClosed {r | Causal p r} :=
    causal_closed.preimage (continuous_const.prodMk continuous_id)
  have hq : IsClosed {r | Causal r q} :=
    causal_closed.preimage (continuous_id.prodMk continuous_const)
  have htorus : IsCompact (univ : Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))) :=
    isCompact_univ
  refine ((isCompact_Icc (a := p.1) (b := q.1)).prod
    ((isCompact_Icc (a := p.2.1 - tau p) (b := p.2.1 + tau p)).prod
      htorus)).of_isClosed_subset (hp.inter hq) ?_
  intro r hr
  change Causal p r ∧ Causal r q at hr
  obtain ⟨hl,hu⟩ := abs_le.mp hr.1.space_bound
  refine ⟨⟨hr.1.time_le, hr.2.time_le⟩, ⟨?_, ?_⟩, mem_univ _⟩ <;> linarith [tau_pos r]

end PseudoRiemannian.Penrose.Milne
