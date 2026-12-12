import PseudoRiemannian.Matter.EnergyConditions.PenroseGlobal
import Mathlib.Dynamics.Flow
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Splitting along a complete timelike flow

The ambient space has no given product presentation. The chronological past
and future of each point are open. An achronal set meeting each flow orbit
then gives a global section. The inverse time coordinate is continuous
because its strict sublevel and superlevel sets are chronological preimages.

This is a topological splitting. It presupposes a flow and a section, and
does not construct a temporal function with timelike gradient.
-/

namespace PseudoRiemannian.Penrose

open Set

variable {M : Type*} [TopologicalSpace M]

/-- The flow need not preserve the chronological relation. The crossing
condition requires existence only, and only for the orbits of this flow. -/
structure FlowSection (φ : Flow ℝ M) (R : M → M → Prop) (C : Set M) : Prop where
  transitive : ∀ {p q r}, R p q → R q r → R p r
  future_open : ∀ p, IsOpen {q | R p q}
  past_open : ∀ q, IsOpen {p | R p q}
  timelike : ∀ p s t, s < t → R (φ s p) (φ t p)
  achronal : ∀ p ∈ C, ∀ q ∈ C, ¬ R p q
  meets : ∀ p, ∃ t, φ t p ∈ C

namespace FlowSection

variable {φ : Flow ℝ M} {R : M → M → Prop} {C : Set M} (H : FlowSection φ R C)

/-- Signed flow time from the given event to its crossing. -/
noncomputable def hit (p : M) : ℝ := (H.meets p).choose

theorem hit_mem (p : M) : φ (H.hit p) p ∈ C := (H.meets p).choose_spec

theorem hit_eq {p : M} {t : ℝ} (h : φ t p ∈ C) : H.hit p = t := by
  rcases lt_trichotomy (H.hit p) t with hlt|he|hgt
  · exact (H.achronal _ (H.hit_mem p) _ h (H.timelike p _ _ hlt)).elim
  · exact he
  · exact (H.achronal _ h _ (H.hit_mem p) (H.timelike p _ _ hgt)).elim

theorem hit_shift (p : M) (s : ℝ) : H.hit (φ s p) = H.hit p - s := by
  apply H.hit_eq
  rw [← φ.map_add, sub_add_cancel]
  exact H.hit_mem p

theorem hit_zero_iff (p : M) : H.hit p = 0 ↔ p ∈ C := by
  constructor
  · intro h
    simpa only [h, φ.map_zero_apply] using H.hit_mem p
  · intro h
    exact H.hit_eq (by simpa only [φ.map_zero_apply])

theorem lt_hit_iff (p : M) (t : ℝ) :
    t < H.hit p ↔ ∃ q ∈ C, R (φ t p) q := by
  refine ⟨fun h => ⟨_, H.hit_mem p, H.timelike p _ _ h⟩, ?_⟩
  rintro ⟨q,hq,h⟩
  by_contra! hle
  apply H.achronal _ (H.hit_mem p) _ hq
  rcases hle.eq_or_lt with he|hlt
  · rw [he]
    exact h
  · exact H.transitive (H.timelike p _ _ hlt) h

theorem hit_lt_iff (p : M) (t : ℝ) :
    H.hit p < t ↔ ∃ q ∈ C, R q (φ t p) := by
  refine ⟨fun h => ⟨_, H.hit_mem p, H.timelike p _ _ h⟩, ?_⟩
  rintro ⟨q,hq,h⟩
  by_contra! hle
  apply H.achronal _ hq _ (H.hit_mem p)
  rcases hle.eq_or_lt with he|hlt
  · rw [← he]
    exact h
  · exact H.transitive h (H.timelike p _ _ hlt)

theorem continuous_hit : Continuous H.hit := by
  rw [OrderTopology.continuous_iff]
  intro t
  have hf : Continuous (φ t) := φ.continuous continuous_const continuous_id
  constructor
  · rw [show H.hit ⁻¹' Ioi t = ⋃ q ∈ C, φ t ⁻¹' {p | R p q} from by
      ext p
      simp only [mem_preimage, mem_Ioi, H.lt_hit_iff, mem_iUnion, mem_ofPred_eq, exists_prop]]
    exact isOpen_iUnion fun q => isOpen_iUnion fun _ => (H.past_open q).preimage hf
  · rw [show H.hit ⁻¹' Iio t = ⋃ q ∈ C, φ t ⁻¹' {p | R q p} from by
      ext p
      simp only [mem_preimage, mem_Iio, H.hit_lt_iff, mem_iUnion, mem_ofPred_eq, exists_prop]]
    exact isOpen_iUnion fun q => isOpen_iUnion fun _ => (H.future_open q).preimage hf

include H in
theorem closed_section : IsClosed C := by
  rw [show C = {p | H.hit p = 0} from Set.ext fun p => (H.hit_zero_iff p).symm]
  exact isClosed_eq H.continuous_hit continuous_const

/-- The first coordinate is time elapsed since crossing the section. -/
noncomputable def split : (ℝ × C) ≃ₜ M where
  toFun z := φ z.1 z.2
  invFun p := (-H.hit p, ⟨φ (H.hit p) p, H.hit_mem p⟩)
  left_inv := by
    rintro ⟨t,p⟩
    have he : H.hit p.val = 0 := (H.hit_zero_iff _).2 p.property
    apply Prod.ext
    · change -H.hit (φ t p.val) = t
      rw [H.hit_shift, he, zero_sub, neg_neg]
    · apply Subtype.ext
      change φ (H.hit (φ t p.val)) (φ t p.val) = p.val
      rw [H.hit_shift, ← φ.map_add, sub_add_cancel, he, φ.map_zero_apply]
  right_inv p := by
    change φ (-H.hit p) (φ (H.hit p) p) = p
    rw [← φ.map_add, neg_add_cancel, φ.map_zero_apply]
  continuous_toFun := φ.continuous continuous_fst (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := H.continuous_hit.neg.prodMk
    ((φ.continuous H.continuous_hit continuous_id).subtype_mk H.hit_mem)

theorem split_apply (t : ℝ) (x : C) : H.split (t,x) = φ t x := rfl

theorem split_symm_fst (p : M) : (H.split.symm p).1 = -H.hit p := rfl

theorem split_symm_snd (p : M) : ((H.split.symm p).2 : M) = φ (H.hit p) p := rfl

include H in
theorem frontier_not_compact [PreconnectedSpace C] [NoncompactSpace C] {U : Set M}
    (hf : ∀ p ∈ U, ∀ q, R p q → q ∈ U) (hne : U.Nonempty) (hproper : U ≠ univ) :
    ¬ IsCompact (frontier U) := by
  have hv : VerticalFuture (H.split ⁻¹' U) := by
    intro x t s hts hp
    exact hf _ hp _ (H.timelike x t s hts)
  have hn := H.split.surjective.nonempty_preimage.mpr hne
  have hpr : H.split ⁻¹' U ≠ univ := by
    obtain ⟨q,hq⟩ := Set.ne_univ_iff_exists_notMem U |>.mp hproper
    exact (ne_univ_iff_exists_notMem _).mpr ⟨H.split.symm q, by simpa only
      [mem_preimage, Homeomorph.apply_symm_apply] using hq⟩
  intro hc
  apply Penrose.frontier_not_compact hv hn hpr
  rw [← H.split.preimage_frontier]
  exact H.split.isCompact_preimage.mpr hc

end FlowSection
end PseudoRiemannian.Penrose
