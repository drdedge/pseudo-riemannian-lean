import PseudoRiemannian.Matter.EnergyConditions.PenroseOrder
import Mathlib.Topology.UnitInterval

/-!
# Saturating a compact set by finitely many local causal relations

For a transitive relation R, restrict its graph to the squares of
finitely many patches. If these graphs are compact, the points accessible
from a compact set by any finite succession of local moves form a compact
set. In the inductive step all visits to the new patch can be replaced by
one move from the first entry to the last exit.
-/

namespace PseudoRiemannian.Penrose

open Set

variable {M : Type*} [TopologicalSpace M] [T2Space M] {ι : Type*}
  (R : M → M → Prop) (P : ι → Set M)

/-- Compactness of a local graph includes its diagonal when R is reflexive. -/
def CompactGraphOn (U : Set M) : Prop :=
  IsCompact {z : M × M | z.1 ∈ U ∧ z.2 ∈ U ∧ R z.1 z.2}

omit [T2Space M] in
private theorem short_step {U : Set M} (h : CompactGraphOn R U)
    {C : Set M} (hc : IsClosed C) :
    IsCompact {y | ∃ x ∈ C, x ∈ U ∧ y ∈ U ∧ R x y} := by
  have he : {y | ∃ x ∈ C, x ∈ U ∧ y ∈ U ∧ R x y} =
      Prod.snd '' ({z : M × M | z.1 ∈ U ∧ z.2 ∈ U ∧ R z.1 z.2} ∩ Prod.fst ⁻¹' C) := by
    ext y
    constructor
    · rintro ⟨x,hx,hu⟩
      exact ⟨(x,y),⟨hu,hx⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,⟨hu,hx⟩,rfl⟩
      exact ⟨x,hx,hu⟩
  rw [he]
  exact (IsCompact.inter_right h (hc.preimage continuous_fst)).image continuous_snd

theorem compact_saturation (hr : ∀ x, R x x) (ht : ∀ {x y z}, R x y → R y z → R x z)
    (hp : ∀ i, CompactGraphOn R (P i)) (s : Finset ι) {C : Set M} (hc : IsCompact C) :
    ∃ D : Set M, IsCompact D ∧ C ⊆ D ∧
      (∀ y ∈ D, ∃ x ∈ C, R x y) ∧
      ∀ i ∈ s, ∀ x ∈ D, x ∈ P i → ∀ y ∈ P i, R x y → y ∈ D := by
  classical
  induction s using Finset.induction_on generalizing C with
  | empty =>
    exact ⟨C,hc,Subset.rfl,fun x hx => ⟨x,hx,hr x⟩,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨B,hB,hCB,hBC,hBs⟩ := ih hc
    let E := {y | ∃ x ∈ B, x ∈ P i ∧ y ∈ P i ∧ R x y}
    have hE : IsCompact E := short_step R (hp i) hB.isClosed
    obtain ⟨D,hD,hED,hDE,hDs⟩ := ih hE
    refine ⟨B ∪ D, hB.union hD, hCB.trans subset_union_left, ?_, ?_⟩
    · rintro y (hy|hy)
      · exact hBC y hy
      obtain ⟨z,⟨x,hx,_,_,hxz⟩,hzy⟩ := hDE y hy
      obtain ⟨c,hc',hcx⟩ := hBC x hx
      exact ⟨c,hc',ht hcx (ht hxz hzy)⟩
    · intro j hj x hx hxj y hyj hxy
      rcases Finset.mem_insert.mp hj with rfl|hjs
      · right
        apply hED
        rcases hx with hx|hx
        · exact ⟨x,hx,hxj,hyj,hxy⟩
        obtain ⟨z,⟨w,hw,hwj,_,hwz⟩,hzx⟩ := hDE x hx
        exact ⟨w,hw,hwj,hyj,ht hwz (ht hzx hxy)⟩
      · exact hx.imp (fun h => hBs j hjs x h hxj y hyj hxy)
          (fun h => hDs j hjs x h hxj y hyj hxy)

omit [T2Space M] in
/-- Propagate membership along a curve using any one open patch at a time. -/
theorem along_open_cover {U : ι → Set M} (ho : ∀ i, IsOpen (U i)) {a b : ℝ}
    (hab : a ≤ b) {γ : ℝ → M} (hc : ContinuousOn γ (Icc a b))
    (hcov : ∀ t ∈ Icc a b, ∃ i, γ t ∈ U i)
    {D : Set M} (ha : γ a ∈ D)
    (hstep : ∀ i, ∀ u ∈ Icc a b, ∀ v ∈ Icc u b, MapsTo γ (Icc u v) (U i) →
      γ u ∈ D → γ v ∈ D) : γ b ∈ D := by
  let W (i : ι) : Set (Icc a b) := (Icc a b).domRestrict γ ⁻¹' U i
  have hw (i) : IsOpen (W i) := (ho i).preimage (continuousOn_iff_continuous_domRestrict.mp hc)
  have hall : univ ⊆ ⋃ i, W i := by
    intro t _
    obtain ⟨i,hi⟩ := hcov t t.property
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨t,h0,hm,⟨m,hem⟩,hs⟩ := exists_monotone_Icc_subset_open_cover_Icc hab hw hall
  have hind (n) : γ (t n) ∈ D := by
    induction n with
    | zero => rwa [h0]
    | succ n ih =>
      obtain ⟨i,hi⟩ := hs n
      refine hstep i (t n) (t n).property (t (n+1))
        ⟨hm n.le_succ, (t (n+1)).property.2⟩ ?_ ih
      intro x hx
      exact hi (show (⟨x, (t n).property.1.trans hx.1, hx.2.trans (t (n+1)).property.2⟩ :
        Icc a b) ∈ Icc (t n) (t (n+1)) from ⟨hx.1,hx.2⟩)
  simpa only [hem m le_rfl] using hind m

end PseudoRiemannian.Penrose
