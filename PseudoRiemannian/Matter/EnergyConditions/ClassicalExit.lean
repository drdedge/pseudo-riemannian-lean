import PseudoRiemannian.Matter.EnergyConditions.ClassicalConfinement

/-! # Splitting a limiting chronological pair at a compact boundary -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

/-- An endpoint pair approximated by timelike chains and not joined by
a finite causal chain. -/
def BadPair (p q : M) : Prop :=
  (p,q) ∈ closure {z : M × M | A.Before z.1 z.2} ∧ ¬ A.Reaches p q

variable {p q : M} {U K : Set M}

private theorem first_exit_step (hK : IsClosed K) (hp : p ∈ interior K)
    (h : A.TimelikeStep p q) (hn : ¬ A.TimelikeStepIn K p q) :
    ∃ x ∈ K \ interior K, A.TimelikeStepIn K p x ∧ A.TimelikeStep x q := by
  obtain ⟨γ,a,b,hab,rfl,rfl,hγ⟩ := h
  have hnot : ¬ MapsTo γ (Icc a b) K := fun hm => hn ⟨γ,a,b,hab,rfl,rfl,hm,hγ⟩
  unfold MapsTo at hnot
  push Not at hnot
  obtain ⟨s,hs,hout⟩ := hnot
  have hc : ContinuousOn γ (Icc a b) := fun t ht => (hγ t ht).1.continuousWithinAt
  let E := Icc a b ∩ γ ⁻¹' (interior K)ᶜ
  have hE : IsCompact E := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isOpen_interior.isClosed_compl)
    inter_subset_left
  have hsE : s ∈ E := ⟨hs, fun hh => hout (interior_subset hh)⟩
  obtain ⟨t,⟨ht,ht'⟩,hmin⟩ := hE.exists_isLeast ⟨s,hsE⟩
  have hat : a < t := ht.1.lt_of_ne fun he => ht' (he ▸ hp)
  have hbefore (r : ℝ) (hr : r ∈ Ico a t) : γ r ∈ K := by
    apply interior_subset
    by_contra h
    exact hr.2.not_ge (hmin ⟨⟨hr.1,hr.2.le.trans ht.2⟩,h⟩)
  have hmem : γ t ∈ K := by
    apply hK.mem_of_tendsto ((hγ t ht).1.continuousWithinAt (s := Iio t)).tendsto
    filter_upwards [Ico_mem_nhdsLT hat] with r hr using hbefore r hr
  have htb : t < b := ((hmin hsE).lt_of_ne fun he => hout (he ▸ hmem)).trans_le hs.2
  refine ⟨γ t,⟨hmem,ht'⟩,⟨γ,a,t,hat,rfl,rfl,?_,fun r hr => hγ r
    ⟨hr.1,hr.2.trans ht.2⟩⟩,⟨γ,t,b,htb,rfl,rfl,fun r hr => hγ r
    ⟨ht.1.trans hr.1,hr.2⟩⟩⟩
  intro r hr
  rcases hr.2.eq_or_lt with rfl|hlt
  · exact hmem
  · exact hbefore r ⟨hr.1,hlt⟩

private theorem last_entry_step (hK : IsClosed K) (hq : q ∈ interior K)
    (h : A.TimelikeStep p q) (hn : ¬ A.TimelikeStepIn K p q) :
    ∃ x ∈ K \ interior K, A.TimelikeStep p x ∧ A.TimelikeStepIn K x q := by
  obtain ⟨γ,a,b,hab,rfl,rfl,hγ⟩ := h
  have hnot : ¬ MapsTo γ (Icc a b) K := fun hm => hn ⟨γ,a,b,hab,rfl,rfl,hm,hγ⟩
  unfold MapsTo at hnot
  push Not at hnot
  obtain ⟨s,hs,hout⟩ := hnot
  have hc : ContinuousOn γ (Icc a b) := fun t ht => (hγ t ht).1.continuousWithinAt
  let E := Icc a b ∩ γ ⁻¹' (interior K)ᶜ
  have hE : IsCompact E := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isOpen_interior.isClosed_compl)
    inter_subset_left
  have hsE : s ∈ E := ⟨hs, fun hh => hout (interior_subset hh)⟩
  obtain ⟨t,⟨ht,ht'⟩,hmax⟩ := hE.exists_isGreatest ⟨s,hsE⟩
  have htb : t < b := ht.2.lt_of_ne fun he => ht' (he.symm ▸ hq)
  have hafter (r : ℝ) (hr : r ∈ Ioc t b) : γ r ∈ K := by
    apply interior_subset
    by_contra h
    exact hr.1.not_ge (hmax ⟨⟨ht.1.trans hr.1.le,hr.2⟩,h⟩)
  have hmem : γ t ∈ K := by
    apply hK.mem_of_tendsto ((hγ t ht).1.continuousWithinAt (s := Ioi t)).tendsto
    filter_upwards [Ioc_mem_nhdsGT htb] with r hr using hafter r hr
  have hat : a < t := hs.1.trans_lt ((hmax hsE).lt_of_ne fun he => hout (he.symm ▸ hmem))
  refine ⟨γ t,⟨hmem,ht'⟩,⟨γ,a,t,hat,rfl,rfl,fun r hr => hγ r
    ⟨hr.1,hr.2.trans ht.2⟩⟩,⟨γ,t,b,htb,rfl,rfl,?_,fun r hr => hγ r
    ⟨ht.1.trans hr.1,hr.2⟩⟩⟩
  intro r hr
  rcases hr.1.eq_or_lt with rfl|hlt
  · exact hmem
  · exact hafter r ⟨hlt,hr.2⟩

private theorem confined_ends (h : Relation.TransGen (A.TimelikeStepIn K) p q) :
    p ∈ K ∧ q ∈ K := by
  have he {x y : M} (hxy : A.TimelikeStepIn K x y) : x ∈ K ∧ y ∈ K := by
    obtain ⟨γ,a,b,hab,rfl,rfl,hm,_⟩ := hxy
    exact ⟨hm (left_mem_Icc.mpr hab.le),hm (right_mem_Icc.mpr hab.le)⟩
  induction h with
  | single h => exact he h
  | tail _ h ih => exact ⟨ih.1,(he h).2⟩

private theorem first_exit_chain (hK : IsClosed K) (hp : p ∈ interior K)
    (h : A.Before p q) (hn : ¬ Relation.TransGen (A.TimelikeStepIn K) p q) :
    ∃ x ∈ K \ interior K, Relation.TransGen (A.TimelikeStepIn K) p x ∧ A.Before x q := by
  induction h with
  | single h =>
    obtain ⟨x,hx,hpx,hxq⟩ := A.first_exit_step hK hp h (fun hh => hn (.single hh))
    exact ⟨x,hx,.single hpx,.single hxq⟩
  | @tail u v hu huv ih =>
    by_cases hpu : Relation.TransGen (A.TimelikeStepIn K) p u
    · by_cases hUi : u ∈ interior K
      · obtain ⟨x,hx,hux,hxv⟩ := A.first_exit_step hK hUi huv (fun hh => hn (.tail hpu hh))
        exact ⟨x,hx,.tail hpu hux,.single hxv⟩
      exact ⟨u,⟨(A.confined_ends hpu).2,hUi⟩,hpu,.single huv⟩
    obtain ⟨x,hx,hpx,hxu⟩ := ih hpu
    exact ⟨x,hx,hpx,.tail hxu huv⟩

private theorem last_entry_chain (hK : IsClosed K) (hq : q ∈ interior K)
    (h : A.Before p q) (hn : ¬ Relation.TransGen (A.TimelikeStepIn K) p q) :
    ∃ x ∈ K \ interior K, A.Before p x ∧ Relation.TransGen (A.TimelikeStepIn K) x q := by
  induction h using Relation.TransGen.head_induction_on with
  | single h =>
    obtain ⟨x,hx,hpx,hxq⟩ := A.last_entry_step hK hq h (fun hh => hn (.single hh))
    exact ⟨x,hx,.single hpx,.single hxq⟩
  | @head u v huv hv ih =>
    by_cases hvq : Relation.TransGen (A.TimelikeStepIn K) v q
    · by_cases hVi : v ∈ interior K
      · obtain ⟨x,hx,hux,hxv⟩ := A.last_entry_step hK hVi huv (fun hh => hn (.head hh hvq))
        exact ⟨x,hx,.single hux,.head hxv hvq⟩
      exact ⟨v,⟨(A.confined_ends hvq).1,hVi⟩,.single huv,hvq⟩
    obtain ⟨x,hx,hvx,hxq⟩ := ih hvq
    exact ⟨x,hx,.head huv hvx,hxq⟩

/-- A boundary point can be retained while taking an endpoint limit. -/
private theorem compact_witness {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {S : Set Y} {C : Set (X × Y)} (hS : IsCompact S) (hC : IsClosed C)
    (hf : ∀ V ∈ 𝓝 x, ∃ u ∈ V, ∃ y ∈ S, (u,y) ∈ C) : ∃ y ∈ S, (x,y) ∈ C := by
  by_contra! hn
  have hsub : {x} ×ˢ S ⊆ Cᶜ := by
    rintro ⟨u,y⟩ ⟨hu,hy⟩
    obtain rfl : u = x := hu
    exact hn y hy
  obtain ⟨V,W,hV,_,hx,hW,hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hS hC.isOpen_compl hsub
  obtain ⟨u,hu,y,hy,huy⟩ := hf V (hV.mem_nhds (hx rfl))
  exact hVW (show (u,y) ∈ V ×ˢ W from ⟨hu,hW hy⟩) huy

variable [T2Space M]

/-- Extract an initial causal segment to the boundary. If the remaining pair
were causally connected, transitivity would connect the original endpoints. -/
theorem badPair_exit_left (hbad : A.BadPair p q)
    (hlocal : ∀ L : Set M, IsCompact L → L ⊆ U →
      closure {z : M × M | Relation.TransGen (A.TimelikeStepIn L) z.1 z.2} ⊆
        {z : M × M | A.Reaches z.1 z.2})
    (hK : IsCompact K) (hKU : K ⊆ U) (hp : p ∈ interior K) :
    ∃ x ∈ K \ interior K, A.Reaches p x ∧ A.BadPair x q := by
  let F := closure {z : M × M | Relation.TransGen (A.TimelikeStepIn K) z.1 z.2}
  let B := closure {z : M × M | A.Before z.1 z.2}
  have hF : IsClosed F := isClosed_closure
  have hB : IsClosed B := isClosed_closure
  have hn : (p,q) ∉ F := fun h => hbad.2 (hlocal K hK hKU h)
  let C := {w : (M × M) × M | (w.1.1,w.2) ∈ F ∧ (w.2,w.1.2) ∈ B}
  have hC : IsClosed C :=
    (hF.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
      (hB.preimage (continuous_snd.prodMk continuous_fst.snd))
  suffices hex : ∃ x ∈ K \ interior K, ((p,q),x) ∈ C by
    obtain ⟨x,hx,hpx,hxq⟩ := hex
    have h := hlocal K hK hKU hpx
    exact ⟨x,hx,h,hxq,fun k => hbad.2 (Relation.ReflTransGen.trans h k)⟩
  apply compact_witness (hK.diff isOpen_interior) hC
  intro V hV
  have hi : Prod.fst ⁻¹' interior K ∈ 𝓝 (p,q) :=
    continuous_fst.continuousAt (isOpen_interior.mem_nhds hp)
  obtain ⟨⟨a,b⟩,⟨ha,hout,hi'⟩,hab⟩ := mem_closure_iff_nhds.mp hbad.1 _
    (inter_mem hV (inter_mem (hF.isOpen_compl.mem_nhds hn) hi))
  obtain ⟨x,hx,hax,hxb⟩ := A.first_exit_chain hK.isClosed hi' hab
    (fun h => hout (subset_closure h))
  exact ⟨(a,b),ha,x,hx,subset_closure hax,subset_closure hxb⟩

/-- The time-reversed boundary split, keeping the first endpoint fixed. -/
theorem badPair_exit_right (hbad : A.BadPair p q)
    (hlocal : ∀ L : Set M, IsCompact L → L ⊆ U →
      closure {z : M × M | Relation.TransGen (A.TimelikeStepIn L) z.1 z.2} ⊆
        {z : M × M | A.Reaches z.1 z.2})
    (hK : IsCompact K) (hKU : K ⊆ U) (hq : q ∈ interior K) :
    ∃ x ∈ K \ interior K, A.Reaches x q ∧ A.BadPair p x := by
  let F := closure {z : M × M | Relation.TransGen (A.TimelikeStepIn K) z.1 z.2}
  let B := closure {z : M × M | A.Before z.1 z.2}
  have hF : IsClosed F := isClosed_closure
  have hB : IsClosed B := isClosed_closure
  have hn : (p,q) ∉ F := fun h => hbad.2 (hlocal K hK hKU h)
  let C := {w : (M × M) × M | (w.1.1,w.2) ∈ B ∧ (w.2,w.1.2) ∈ F}
  have hC : IsClosed C :=
    (hB.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
      (hF.preimage (continuous_snd.prodMk continuous_fst.snd))
  suffices hex : ∃ x ∈ K \ interior K, ((p,q),x) ∈ C by
    obtain ⟨x,hx,hpx,hxq⟩ := hex
    have h := hlocal K hK hKU hxq
    exact ⟨x,hx,h,hpx,fun k => hbad.2 (Relation.ReflTransGen.trans k h)⟩
  apply compact_witness (hK.diff isOpen_interior) hC
  intro V hV
  have hi : Prod.snd ⁻¹' interior K ∈ 𝓝 (p,q) :=
    continuous_snd.continuousAt (isOpen_interior.mem_nhds hq)
  obtain ⟨⟨a,b⟩,⟨ha,hout,hi'⟩,hab⟩ := mem_closure_iff_nhds.mp hbad.1 _
    (inter_mem hV (inter_mem (hF.isOpen_compl.mem_nhds hn) hi))
  obtain ⟨x,hx,hax,hxb⟩ := A.last_entry_chain hK.isClosed hi' hab
    (fun h => hout (subset_closure h))
  exact ⟨(a,b),ha,x,hx,subset_closure hax,subset_closure hxb⟩

theorem badPair_step_left (hl : A.LocalTimelikeClosure) (q : M) :
    ∀ z : M, ∃ U ∈ 𝓝 z, ∀ K : Set M, IsCompact K → K ⊆ U →
      ∀ x ∈ interior K, A.BadPair x q →
        ∃ y, y ∉ interior K ∧ A.Reaches x y ∧ A.BadPair y q := by
  intro z
  obtain ⟨U,hU,hlocal⟩ := hl z
  refine ⟨U,hU,?_⟩
  intro K hK hKU x hx hbad
  obtain ⟨y,hy,hxy,hyq⟩ := A.badPair_exit_left hbad hlocal hK hKU hx
  exact ⟨y,hy.2,hxy,hyq⟩

theorem badPair_step_right (hl : A.LocalTimelikeClosure) (p : M) :
    ∀ z : M, ∃ U ∈ 𝓝 z, ∀ K : Set M, IsCompact K → K ⊆ U →
      ∀ x ∈ interior K, A.BadPair p x →
        ∃ y, y ∉ interior K ∧ A.Reaches y x ∧ A.BadPair p y := by
  intro z
  obtain ⟨U,hU,hlocal⟩ := hl z
  refine ⟨U,hU,?_⟩
  intro K hK hKU x hx hbad
  obtain ⟨y,hy,hyx,hpy⟩ := A.badPair_exit_right hbad hlocal hK hKU hx
  exact ⟨y,hy.2,hyx,hpy⟩

end PseudoRiemannian.Penrose.SpacetimeAtlas
