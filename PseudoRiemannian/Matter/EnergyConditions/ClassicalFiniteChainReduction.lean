import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find

/-!
# Reducing a chain with finitely many labels

From each index, jump to the final occurrence of its label, then take one
ordinary step if the chain continues. That label is absent from the remaining
suffix, so at most two steps per label suffice.
-/

namespace PseudoRiemannian.Penrose

variable {α : Type*}

private def ChainWithin (label : ℕ → α) (a b k : ℕ) : Prop :=
  ∃ m ≤ k, ∃ s : ℕ → ℕ, s 0 = a ∧ s m = b ∧
    ∀ i < m, s i < s (i + 1) ∧ (s (i + 1) = s i + 1 ∨ label (s i) = label (s (i + 1)))

/-- Allow a jump of length zero, omitting it from the selected indices. -/
private theorem ChainWithin.prepend {label : ℕ → α} {a c b k : ℕ}
    (hac : a ≤ c) (step : c = a + 1 ∨ label a = label c)
    (tail : ChainWithin label c b k) : ChainWithin label a b (k + 1) := by
  obtain ⟨m, hm, s, hs, hb, hstep⟩ := tail
  rcases hac.eq_or_lt with h | h
  · exact ⟨m, Nat.le_succ_of_le hm, s, hs.trans h.symm, hb, hstep⟩
  let t : ℕ → ℕ
    | 0 => a
    | i + 1 => s i
  refine ⟨m + 1, Nat.succ_le_succ hm, t, rfl, hb, ?_⟩
  rintro (_ | i) hi
  · change a < s 0 ∧ (s 0 = a + 1 ∨ label a = label (s 0))
    rw [hs]
    exact ⟨h, step⟩
  · exact hstep i (Nat.lt_of_succ_lt_succ hi)

private theorem reduce_chain_on (label : ℕ → α) (n : ℕ) (S : Finset α)
    (a : ℕ) (ha : a ≤ n) (hS : ∀ i, a ≤ i → i ≤ n → label i ∈ S) :
    ChainWithin label a n (2 * S.card) := by
  classical
  induction S using Finset.eraseInduction generalizing a with
  | H S ih =>
    have hmem := hS a le_rfl ha
    let p := fun i => label a = label i
    let j := Nat.findGreatest p n
    have haj : a ≤ j := Nat.le_findGreatest (P := p) ha rfl
    have hjn : j ≤ n := Nat.findGreatest_le n
    have hj : label a = label j := Nat.findGreatest_spec (P := p) ha rfl
    rw [← Finset.card_erase_add_one hmem, Nat.mul_succ]
    refine ChainWithin.prepend haj (.inr hj) ?_
    rcases hjn.eq_or_lt with h | h
    · exact ⟨0, Nat.zero_le _, fun _ => j, rfl, h, fun i hi => (Nat.not_lt_zero i hi).elim⟩
    refine ChainWithin.prepend (Nat.le_succ j) (.inl rfl) (ih _ hmem (j + 1) h ?_)
    intro i hi hin
    exact Finset.mem_erase.mpr ⟨fun heq =>
      Nat.findGreatest_is_greatest (P := p) hi hin heq.symm,
      hS i (haj.trans ((Nat.le_succ j).trans hi)) hin⟩

/-- Select at most twice as many steps as labels. Each selected step is
either an original step or a jump between endpoints with the same label. -/
theorem finite_chain_reduction [Fintype α] (n : ℕ) (label : ℕ → α) :
    ∃ m ≤ 2 * Fintype.card α, ∃ s : ℕ → ℕ, s 0 = 0 ∧ s m = n ∧
      ∀ i < m, s i < s (i + 1) ∧ (s (i + 1) = s i + 1 ∨ label (s i) = label (s (i + 1))) :=
  reduce_chain_on label n Finset.univ 0 (Nat.zero_le n) fun _ _ _ => Finset.mem_univ _

end PseudoRiemannian.Penrose
