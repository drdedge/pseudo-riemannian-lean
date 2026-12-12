import PseudoRiemannian.Matter.EnergyConditions.PenroseChronology

/-! # A directed null arc cannot revisit an event in a causal spacetime -/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology ContDiff

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S}

namespace SplitAtlas

theorem NullArc.injOn_of_antisymm {γ : ℝ → ℝ × X} {T : ℝ} (h : A.NullArc γ 0 T)
    (ha : ∀ p q, A.Reaches p q → A.Reaches q p → p = q) :
    InjOn γ (Icc 0 T) := by
  have hlt (r s : ℝ) (hr : r ∈ Icc 0 T) (hs : s ∈ Icc 0 T)
      (hrs : r < s) (he : γ r = γ s) : False := by
    obtain ⟨t,hrt,hts⟩ := exists_between hrs
    obtain ⟨i,hi⟩ := A.cover (γ t)
    have hf := ((h t ⟨hr.1.trans hrt.le, hts.le.trans hs.2⟩).2 i hi).2.2.2
    have hc : (A.coord i ∘ γ) =ᶠ[𝓝 t] fun _ => A.coord i (γ r) := by
      filter_upwards [Ioo_mem_nhds hrt hts] with u hu
      apply congrArg (A.coord i)
      apply ha
      · rw [he]
        exact h.reaches (hr.1.trans hu.1.le) hu.2.le hs.2
      · exact h.reaches hr.1 hu.1.le (hu.2.le.trans hs.2)
    have hz : deriv (A.coord i ∘ γ) t = 0 :=
      hc.deriv_eq.trans (deriv_const _ _)
    unfold OrthonormalCoframe.IsFutureDirected at hf
    simp [hz] at hf
  intro r hr s hs he
  exact le_antisymm (le_of_not_gt fun hsr => hlt s r hs hr hsr he.symm)
    (le_of_not_gt fun hrs => hlt r s hr hs hrs he)

end SplitAtlas
end PseudoRiemannian.Penrose
