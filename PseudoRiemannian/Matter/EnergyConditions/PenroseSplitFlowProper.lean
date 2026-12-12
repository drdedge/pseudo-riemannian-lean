import PseudoRiemannian.Matter.EnergyConditions.PenroseGlobal

/-! # Properness of chronological futures without a prescribed time function -/

namespace PseudoRiemannian.Penrose

open Set

variable {M : Type*} [TopologicalSpace M]

/-- A nonempty compact set contains a point that cannot be reached from
any other point of that set by a timelike path. Otherwise finitely many
chronological futures of its own points cover it. Each centre would belong
to another centre's future, and transitivity would make the first redundant. -/
theorem exists_chronological_minimal (R : M → M → Prop)
    (ht : ∀ {p q r}, R p q → R q r → R p r) (hi : ∀ p, ¬ R p p)
    (ho : ∀ p, IsOpen {q | R p q}) {S : Set M} (hc : IsCompact S) (hn : S.Nonempty) :
    ∃ p ∈ S, ∀ q ∈ S, ¬ R q p := by
  by_contra! h
  let U (p : M) := {q | R p q}
  have hcov : S ⊆ ⋃ p ∈ S, U p := by
    intro x hx
    obtain ⟨q,hq,hqx⟩ := h x hx
    exact mem_biUnion hq hqx
  obtain ⟨B,hsub,hB,hcover⟩ := hc.elim_finite_subcover_image (fun p _ => ho p) hcov
  have hsmall : ∀ x ∈ S, ∃ q ∈ B, R q x := by
    intro x hx
    obtain ⟨q,hq,hqx⟩ := mem_iUnion₂.mp (hcover hx)
    exact ⟨q,hq,hqx⟩
  clear hcover
  induction B, hB using Set.Finite.induction_on with
  | empty =>
    obtain ⟨p,hp⟩ := hn
    obtain ⟨q,hq,_⟩ := hsmall p hp
    exact hq
  | @insert p B _ _ ih =>
    apply ih ((subset_insert _ _).trans hsub)
    obtain ⟨q,hq,hqp⟩ := hsmall p (hsub (mem_insert p B))
    have hq' : q ∈ B := (mem_insert_iff.mp hq).resolve_left (fun he => hi p (he ▸ hqp))
    intro x hx
    obtain ⟨y,hy,hyx⟩ := hsmall x hx
    rcases mem_insert_iff.mp hy with rfl|hy
    · exact ⟨q,hq',ht hqp hyx⟩
    · exact ⟨y,hy,hyx⟩

theorem chronological_future_proper (R : M → M → Prop)
    (ht : ∀ {p q r}, R p q → R q r → R p r) (hi : ∀ p, ¬ R p p)
    (ho : ∀ p, IsOpen {q | R p q}) {S : Set M} (hc : IsCompact S) (hn : S.Nonempty) :
    {q | ∃ p ∈ S, R p q} ≠ Set.univ := by
  obtain ⟨p,_,hmin⟩ := exists_chronological_minimal R ht hi ho hc hn
  refine (Set.ne_univ_iff_exists_notMem _).mpr ⟨p, ?_⟩
  rintro ⟨q,hq,hqp⟩
  exact hmin q hq hqp

end PseudoRiemannian.Penrose
