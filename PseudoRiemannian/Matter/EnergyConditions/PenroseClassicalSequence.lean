import PseudoRiemannian.Matter.EnergyConditions.PenroseNextCausalFlow

/-!
# A timelike chain approaching two indistinguishable events

Distinct events with the same chronological past admit an increasing
sequence in that past with no endpoint. The sequence alternates between
neighbourhoods with disjoint closures. The construction also applies
in the reverse time orientation.
-/

namespace PseudoRiemannian.Penrose

open Set Filter Topology

variable {M : Type*} [TopologicalSpace M]

/-- A strictly ordered sequence cannot converge if every neighbouring pair
meets both members of a separated pair of sets. -/
private theorem oscillation {u v : Set M} (hd : Disjoint (closure u) (closure v))
    (x : ℕ → M) (hx : ∀ n, x n ∈ u ∨ x (n+1) ∈ u)
    (hy : ∀ n, x n ∈ v ∨ x (n+1) ∈ v) (z : M) : ¬ Tendsto x atTop (𝓝 z) := by
  intro h
  have mem (w : Set M) (hw : ∀ n, x n ∈ w ∨ x (n+1) ∈ w) : z ∈ closure w := by
    apply mem_closure_iff_nhds.mpr
    intro s hs
    have h' := h.comp (tendsto_add_atTop_nat 1)
    obtain ⟨n, h₀, h₁⟩ := ((h.eventually hs).and (h'.eventually hs)).exists
    rcases hw n with h₂ | h₂
    · exact ⟨_,h₀,h₂⟩
    · exact ⟨_,h₁,h₂⟩
  exact Set.disjoint_left.mp hd (mem u hx) (mem v hy)

/-- Extend an initial point by successive strictly ordered moves, each
inside the prescribed past, without converging at the future end. -/
theorem indistinguishable_sequence [T25Space M] (R : M → M → Prop)
    (hf : ∀ a, IsOpen {b | R a b}) (hp : ∀ a, a ∈ closure {b | R b a})
    {p q : M} (hne : p ≠ q) (he : ∀ a, R a p ↔ R a q) {a : M} (ha : R a p) :
    ∃ x : ℕ → M, x 0 = a ∧ (∀ n, R (x n) (x (n+1))) ∧ (∀ n, R (x n) p) ∧
      ∀ z, ¬ Tendsto x atTop (𝓝 z) := by
  classical
  obtain ⟨u,hu,v,hv,hd⟩ := exists_nhds_disjoint_closure hne
  let P := {b : M // R b p}
  have step (b : P) : ∃ c : P, R b.val c.val ∧
      (b.val ∈ u → c.val ∈ v) ∧ (b.val ∉ u → c.val ∈ u) := by
    by_cases hb : b.val ∈ u
    · obtain ⟨c,⟨hcv,hbc⟩,hc⟩ := mem_closure_iff_nhds.mp (hp q) _
        (inter_mem hv ((hf b.val).mem_nhds ((he _).mp b.property)))
      exact ⟨⟨c,(he c).mpr hc⟩,hbc,fun _ => hcv,fun h => (h hb).elim⟩
    · obtain ⟨c,⟨hcu,hbc⟩,hc⟩ := mem_closure_iff_nhds.mp (hp p) _
        (inter_mem hu ((hf b.val).mem_nhds b.property))
      exact ⟨⟨c,hc⟩,hbc,fun h => (hb h).elim,fun _ => hcu⟩
  choose next hnext using step
  let y : ℕ → P := Nat.rec ⟨a,ha⟩ (fun _ b => next b)
  let x (n : ℕ) := (y n).val
  have h (n : ℕ) : R (x n) (x (n+1)) ∧
      (x n ∈ u → x (n+1) ∈ v) ∧ (x n ∉ u → x (n+1) ∈ u) := hnext (y n)
  refine ⟨x,rfl,fun n => (h n).1,fun n => (y n).property,?_⟩
  intro z hz
  have hz' : Tendsto (fun n : ℕ => x (n+1)) atTop (𝓝 z) :=
    hz.comp (tendsto_add_atTop_nat 1)
  apply oscillation hd _ _ _ z hz'
  · exact fun n => or_iff_not_imp_left.mpr (h (n+1)).2.2
  · intro n
    by_cases hm : x n ∈ u
    · exact Or.inl ((h n).2.1 hm)
    · exact Or.inr ((h (n+1)).2.1 ((h n).2.2 hm))

end PseudoRiemannian.Penrose
