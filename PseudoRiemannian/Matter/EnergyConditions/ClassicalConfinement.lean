import PseudoRiemannian.Matter.EnergyConditions.ClassicalCausal
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextCausalFlow

/-!
# Compact causal diamonds from confinement and a local endpoint theorem

The larger relation is used only to confine paths. Its push-up property
is never required. The local input concerns finite timelike chains whose
entire images lie in a compact subset of one neighbourhood. No global
closedness of the smaller causal relation is assumed.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

/-- One timelike arc with its entire image in K. -/
def TimelikeStepIn (K : Set M) (p q : M) : Prop :=
  ∃ (γ : ℝ → M) (a b : ℝ), a < b ∧ γ a = p ∧ γ b = q ∧
    MapsTo γ (Icc a b) K ∧ ∀ t ∈ Icc a b, A.FutureTimelikeAt γ t

/-- Local endpoint input. In a convex normal neighbourhood one would
prove it by the local light cone characterization of chronology. The
limiting chain need not remain in K. -/
def LocalTimelikeClosure : Prop :=
  ∀ x : M, ∃ U ∈ 𝓝 x, ∀ K : Set M, IsCompact K → K ⊆ U →
    closure {z : M × M | Relation.TransGen (A.TimelikeStepIn K) z.1 z.2} ⊆
      {z : M × M | A.Reaches z.1 z.2}

private theorem before_confined {K : Set M} {p q : M} (h : A.Before p q)
    (hK : ∀ z, A.Reaches p z → A.Reaches z q → z ∈ K) :
    Relation.TransGen (A.TimelikeStepIn K) p q := by
  have step {u v : M} (huv : A.TimelikeStep u v)
      (hk : ∀ z, A.Reaches u z → A.Reaches z v → z ∈ K) :
      A.TimelikeStepIn K u v := by
    obtain ⟨γ,a,b,hab,rfl,rfl,hγ⟩ := huv
    refine ⟨γ,a,b,hab,rfl,rfl,?_,hγ⟩
    intro t ht
    apply hk
    · rcases ht.1.eq_or_lt with rfl | h
      · exact .refl
      exact .single (.inl ⟨γ,a,t,h,rfl,rfl,fun s hs => hγ s ⟨hs.1, hs.2.trans ht.2⟩⟩)
    · rcases ht.2.eq_or_lt with rfl | h
      · exact .refl
      exact .single (.inl ⟨γ,t,b,h,rfl,rfl,fun s hs => hγ s ⟨ht.1.trans hs.1,hs.2⟩⟩)
  induction h with
  | single huv => exact .single (step huv hK)
  | tail hu huv ih =>
    exact .tail (ih fun z hz hzu => hK z hz (.tail hzu (.inl huv)))
      (step huv fun z hz hzv => hK z ((A.reaches_before hu).trans hz) hzv)

/- The finite-patch saturation argument is the event-space version of
`SplitAtlas.compact_diamond_of_enclosure`. -/
private theorem leg_path {x y : M} (h : A.CausalLeg x y) :
    ∃ (γ : ℝ → M) (a b : ℝ), a ≤ b ∧ γ a = x ∧ γ b = y ∧
      ContinuousOn γ (Icc a b) ∧
      ∀ u ∈ Icc a b, ∀ v ∈ Icc u b, A.Reaches (γ u) (γ v) := by
  rcases h with ⟨γ,a,b,hab,rfl,rfl,h⟩|⟨γ,a,b,hab,rfl,rfl,h⟩
  · refine ⟨γ,a,b,hab.le,rfl,rfl,fun u hu => (h u hu).1.continuousWithinAt,?_⟩
    intro u hu v hv
    rcases hv.1.eq_or_lt with rfl|huv
    · exact .refl
    exact Relation.ReflTransGen.single (.inl ⟨γ,u,v,huv,rfl,rfl,
      fun t ht => h t ⟨hu.1.trans ht.1,ht.2.trans hv.2⟩⟩)
  · refine ⟨γ,a,b,hab.le,rfl,rfl,fun u hu => (h u hu).1.continuousWithinAt,?_⟩
    intro u hu v hv
    rcases hv.1.eq_or_lt with rfl|huv
    · exact .refl
    exact Relation.ReflTransGen.single (.inr ⟨γ,u,v,huv,rfl,rfl,
      fun t ht => h t ⟨hu.1.trans ht.1,ht.2.trans hv.2⟩⟩)

private theorem chain_propagation {κ : Type*} {P : κ → Set (M)} {p q : M}
    (hc : ∀ z, A.Reaches p z → A.Reaches z q → ∃ i, z ∈ interior (P i))
    {D : Set (M)} (hD : ∀ i, ∀ x ∈ D, x ∈ P i → ∀ y ∈ P i, A.Reaches x y → y ∈ D)
    {x y : M} (hx : A.Reaches p x) (h : A.Reaches x y)
    (hy : A.Reaches y q) (hxD : x ∈ D) : y ∈ D := by
  induction h with
  | refl => exact hxD
  | @tail z w hz hw ih =>
    have hzD := ih (Relation.ReflTransGen.head hw hy)
    obtain ⟨γ,a,b,hab,ha,hb,hcγ,hγ⟩ := A.leg_path hw
    rw [← hb]
    apply along_open_cover (U := fun i => interior (P i)) (fun _ => isOpen_interior)
      hab hcγ _ (ha.symm ▸ hzD : γ a ∈ D)
    · intro i u hu v hv hmap huD
      exact hD i _ huD (interior_subset (hmap (left_mem_Icc.mpr hv.1))) _
        (interior_subset (hmap (right_mem_Icc.mpr hv.1))) (hγ u hu v hv)
    · intro t ht
      have hzt := hγ a (left_mem_Icc.mpr hab) t ht
      have htw := hγ t ht b (right_mem_Icc.mpr ht.2)
      rw [ha] at hzt
      rw [hb] at htw
      exact hc _ ((hx.trans hz).trans hzt) (htw.trans hy)

variable [T2Space M]

/-- A compact enclosure suffices for one specified diamond. -/
theorem compact_diamond_of_enclosure
    (hl : ∀ x, ∃ P, x ∈ interior P ∧ CompactGraphOn A.Reaches P)
    (p q : M) {K : Set (M)} (hK : IsCompact K)
    (hsub : {z | A.Reaches p z ∧ A.Reaches z q} ⊆ K) :
    IsCompact {z | A.Reaches p z ∧ A.Reaches z q} := by
  choose P hi hp using hl
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun x => interior (P x))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x,hi x⟩)
  have hc (z) (hz : A.Reaches p z) (hz' : A.Reaches z q) :
      ∃ i : s, z ∈ interior (P i.val) := by
    obtain ⟨i,hsi,hzi⟩ := mem_iUnion₂.mp (hs (hsub (show z ∈ _ from ⟨hz,hz'⟩)))
    exact ⟨⟨i,hsi⟩,hzi⟩
  obtain ⟨F,hF,hpF,hFp,hFs⟩ := compact_saturation A.Reaches P
    (fun _ => .refl) (fun h k => h.trans k) hp s (isCompact_singleton (x := p))
  let B := fun x y => A.Reaches y x
  have hb (i) : CompactGraphOn B (P i) := by
    have he : {z : (M) × (M) | z.1 ∈ P i ∧ z.2 ∈ P i ∧ B z.1 z.2} =
        Prod.swap '' {z : (M) × (M) | z.1 ∈ P i ∧ z.2 ∈ P i ∧ A.Reaches z.1 z.2} := by
      ext ⟨x,y⟩
      constructor
      · rintro ⟨hx,hy,h⟩
        exact ⟨(y,x),⟨hy,hx,h⟩,rfl⟩
      · rintro ⟨⟨u,v⟩,⟨hu,hv,h⟩,he⟩
        change (v,u) = (x,y) at he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact ⟨hv,hu,h⟩
    unfold CompactGraphOn
    rw [he]
    exact IsCompact.image (hp i) continuous_swap
  obtain ⟨G,hG,hqG,hGq,hGs⟩ := compact_saturation B P
    (fun _ => .refl) (fun h k => Relation.ReflTransGen.trans k h) hb s
    (isCompact_singleton (x := q))
  have he : {z | A.Reaches p z ∧ A.Reaches z q} = F ∩ G := by
    ext z
    constructor
    · rintro ⟨hpz,hzq⟩
      refine ⟨A.chain_propagation (P := fun i : s => P i.val) hc
        (fun i => hFs i.val i.property) .refl hpz hzq (hpF rfl), ?_⟩
      let D := {x | x ∈ G → z ∈ G}
      have hD : ∀ i : s, ∀ x ∈ D, x ∈ P i.val → ∀ y ∈ P i.val, A.Reaches x y → y ∈ D := by
        intro i x hx hxi y hyi hxy hy
        exact hx (hGs i.val i.property y hy hyi x hxi hxy)
      exact A.chain_propagation (P := fun i : s => P i.val) hc hD hpz hzq .refl
        (fun h => h) (hqG rfl)
    · rintro ⟨hf,hg⟩
      obtain ⟨_,rfl,hp'⟩ := hFp z hf
      obtain ⟨_,rfl,hq'⟩ := hGq z hg
      exact ⟨hp',hq'⟩
  rw [he]
  exact hF.inter hG

variable (φ : Flow ℝ M) (hφ : ∀ p r, A.FutureTimelikeAt (fun t => φ t p) r)
  (ho : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
  (hd : ∀ p q, IsCompact {z | A.LipschitzReaches p z ∧ A.LipschitzReaches z q})
  (ha : ∀ p q, A.LipschitzReaches p q → A.LipschitzReaches q p → p = q)

omit [T2Space M] in
private theorem lipschitz_before {p q : M} (h : A.Before p q) : A.LipschitzReaches p q :=
  A.lipschitzReaches_of_reaches (A.reaches_before h)

omit [T2Space M] in
include A in
private theorem compact_patch {x : M} {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ K, IsCompact K ∧ x ∈ interior K ∧ K ⊆ U := by
  obtain ⟨i,hi⟩ := A.cover x
  let e := A.coord i
  have ht : e x ∈ e.target := e.map_source hi
  have hmem : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds ht)
      (e.continuousAt_symm ht (by rwa [e.left_inv hi]))
  obtain ⟨V,hV,hVo,hxV⟩ := mem_nhds_iff.mp hmem
  obtain ⟨K,hK,hx,hKV⟩ := exists_compact_subset hVo hxV
  have hsub := hKV.trans hV
  refine ⟨e.symm '' K,hK.image_of_continuousOn
    (e.continuousOn_symm.mono (hsub.trans inter_subset_left)),?_,?_⟩
  · apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [e.open_source.mem_nhds hi,
      e.continuousAt hi (mem_interior_iff_mem_nhds.mp hx)] with y hy hy'
    exact ⟨_,hy',e.left_inv hy⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (hsub hy).2

include hφ ho hc hd

/-- Compact Lipschitz diamonds close the graph of Lipschitz reachability
without using the finite-chain closed-graph theorem. -/
theorem closed_lipschitzReaches_of_diamonds :
    IsClosed {z : M × M | A.LipschitzReaches z.1 z.2} := by
  apply isClosed_of_closure_subset
  rintro ⟨x,y⟩ hlim
  have h₁ (p : M) (hp : A.Before p x) : A.LipschitzReaches p y := by
    let q := φ 1 y
    have hq : A.Before y q := by
      simpa only [φ.map_zero_apply] using A.before_flow φ hφ y 0 1 zero_lt_one
    let D := {z | A.LipschitzReaches p z ∧ A.LipschitzReaches z q}
    have hD : IsClosed D := (hd p q).isClosed
    suffices hy : y ∈ D from hy.1
    by_contra hy
    have hU := (A.future_open ho hc p).prod ((A.isOpen_past ho hc q).inter hD.isOpen_compl)
    obtain ⟨⟨u,v⟩, ⟨hpu,hvq,hv⟩,huv⟩ := mem_closure_iff.mp hlim _ hU ⟨hp,hq,hy⟩
    exact hv ⟨(A.lipschitz_before hpu).trans A huv, A.lipschitz_before hvq⟩
  have hcont : Continuous (fun t => φ t x) := φ.continuous continuous_id continuous_const
  have hx : Tendsto (fun t => φ t x) (𝓝[<] (0 : ℝ)) (𝓝 x) := by
    simpa only [φ.map_zero_apply] using
      (hcont.continuousWithinAt (x := (0 : ℝ)) (s := Iio 0)).tendsto
  have he : ∀ᶠ t in 𝓝[<] (0 : ℝ),
      A.LipschitzReaches (φ (-1) x) (φ t x) ∧ A.LipschitzReaches (φ t x) y := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with t ht
    exact ⟨A.lipschitz_before (A.before_flow φ hφ x _ _ ht.1),
      h₁ _ (by simpa only [φ.map_zero_apply] using A.before_flow φ hφ x t 0 ht.2)⟩
  exact ((hd (φ (-1) x) y).isClosed.mem_of_tendsto hx he).2

include ha

/-- Every neighbourhood contains a compact neighbourhood K and a smaller
open neighbourhood V such that any causal chain with endpoints in V is
contained in K. The exclusion of return paths uses antisymmetry of the
larger relation. -/
theorem compact_confinement (x : M) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧ ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
      ∀ p ∈ V, ∀ q ∈ V, ∀ z, A.LipschitzReaches p z → A.LipschitzReaches z q → z ∈ K := by
  obtain ⟨K,hK,hx,hKU⟩ := A.compact_patch hU
  let W := interior K
  have hW : IsOpen W := isOpen_interior
  let a := φ (-1) x
  let b := φ 1 x
  have hax : A.Before a x := by
    simpa only [φ.map_zero_apply] using A.before_flow φ hφ x (-1) 0 (by norm_num)
  have hxb : A.Before x b := by
    simpa only [φ.map_zero_apply] using A.before_flow φ hφ x 0 1 zero_lt_one
  let D := {z | A.LipschitzReaches a z ∧ A.LipschitzReaches z b}
  let B := {w : (M × M) × M |
    A.LipschitzReaches w.1.1 w.2 ∧ A.LipschitzReaches w.2 w.1.2}
  have hJ := A.closed_lipschitzReaches_of_diamonds φ hφ ho hc hd
  have hB : IsClosed B :=
    (hJ.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
      (hJ.preimage (continuous_snd.prodMk continuous_fst.snd))
  have hsub : {(x,x)} ×ˢ (D \ W) ⊆ Bᶜ := by
    rintro ⟨⟨p,q⟩,z⟩ ⟨hp,hz⟩ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (p,q) = (x,x) from hp)
    exact hz.2 (ha _ _ h.1 h.2 ▸ hx)
  obtain ⟨T,L,hT,_,hxT,hL,hTL⟩ := generalized_tube_lemma isCompact_singleton
    ((hd a b).diff hW) hB.isOpen_compl hsub
  have htx : (x,x) ∈ T := hxT rfl
  let V := {p : M | A.Before a p} ∩ {p : M | A.Before p b}
  have hV := (A.future_open ho hc a).inter (A.isOpen_past ho hc b)
  obtain ⟨S,hS,R,hR,hSR⟩ := mem_nhds_prod_iff.mp (hT.mem_nhds htx)
  refine ⟨K,hK,hKU,V ∩ (interior S ∩ interior R),
    hV.inter (isOpen_interior.inter isOpen_interior),
    ⟨⟨hax,hxb⟩,mem_interior_iff_mem_nhds.mpr hS,mem_interior_iff_mem_nhds.mpr hR⟩,?_⟩
  · intro p hp q hq z hpz hzq
    have hz : z ∈ D := ⟨(A.lipschitz_before hp.1.1).trans A hpz,
      hzq.trans A (A.lipschitz_before hq.1.2)⟩
    apply interior_subset
    by_contra hn
    have hpq : (p,q) ∈ T := hSR ⟨interior_subset hp.2.1,interior_subset hq.2.2⟩
    exact hTL (show ((p,q),z) ∈ T ×ˢ L from ⟨hpq,hL ⟨hz,hn⟩⟩) ⟨hpz,hzq⟩

/-- The graph in a neighbourhood is compact for the unrestricted relation,
including chains a priori allowed to leave the neighbourhood. -/
theorem compact_graph_of_local_timelike_closure (hl : A.LocalTimelikeClosure) (x : M) :
    ∃ P, x ∈ interior P ∧ CompactGraphOn A.Reaches P := by
  obtain ⟨U,hU,hlocal⟩ := hl x
  obtain ⟨K,hK,hKU,V,hV,hx,hconf⟩ := A.compact_confinement φ hφ ho hc hd ha x hU
  obtain ⟨P,hP,hxP,hPV⟩ := A.compact_patch (hV.mem_nhds hx)
  refine ⟨P,hxP,?_⟩
  let B := {z : M × M | Relation.TransGen (A.TimelikeStepIn K) z.1 z.2}
  have he : {z : M × M | z.1 ∈ P ∧ z.2 ∈ P ∧ A.Reaches z.1 z.2} =
      (P ×ˢ P) ∩ closure B := by
    ext ⟨p,q⟩
    constructor
    · rintro ⟨hp,hq,hpq⟩
      refine ⟨⟨hp,hq⟩,mem_closure_iff_nhds.mpr ?_⟩
      intro N hN
      obtain ⟨S,hS,T,hT,hST⟩ := mem_nhds_prod_iff.mp hN
      obtain ⟨r,⟨hrS,hrV⟩,hrp⟩ :=
        mem_closure_iff_nhds.mp (A.mem_closure_chronological_past ho hc p) _
          (inter_mem hS (hV.mem_nhds (hPV hp)))
      refine ⟨(r,q),hST ⟨hrS,mem_of_mem_nhds hT⟩,?_⟩
      exact A.before_confined (A.push_right ho hc hrp hpq) fun z hrz hzq =>
        hconf r hrV q (hPV hq) z (A.lipschitzReaches_of_reaches hrz)
          (A.lipschitzReaches_of_reaches hzq)
    · rintro ⟨⟨hp,hq⟩,h⟩
      exact ⟨hp,hq,hlocal K hK hKU h⟩
  unfold CompactGraphOn
  rw [he]
  exact (hP.prod hP).inter_right isClosed_closure

/-- Compactness transfers from Lipschitz to finite-chain diamonds with
only the local endpoint input. -/
theorem chain_diamonds_of_lipschitz_diamonds (hl : A.LocalTimelikeClosure)
    (p q : M) : IsCompact {z | A.Reaches p z ∧ A.Reaches z q} :=
  A.compact_diamond_of_enclosure (A.compact_graph_of_local_timelike_closure φ hφ ho hc hd ha hl)
    p q (hd p q) fun _ h =>
      ⟨A.lipschitzReaches_of_reaches h.1,A.lipschitzReaches_of_reaches h.2⟩

end PseudoRiemannian.Penrose.SpacetimeAtlas
