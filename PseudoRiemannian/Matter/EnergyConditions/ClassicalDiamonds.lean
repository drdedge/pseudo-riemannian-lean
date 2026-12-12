import PseudoRiemannian.Matter.EnergyConditions.ClassicalEscape
import PseudoRiemannian.Matter.EnergyConditions.PenroseClassicalLimit
import PseudoRiemannian.Matter.EnergyConditions.ClassicalExit

/-! # Compact diamonds from timelike crossing and closed causality

A noncompact closed diamond would contain events escaping every compact
set. Perturb both endpoints slightly in time. Each resulting timelike
chain crosses the boundary of a compact neighbourhood of its initial point.
Passing to a cluster point advances that endpoint and preserves escape.
After Cauchy crossing, freeze the advanced endpoint and repeat in reverse.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M]

/-- The two endpoints tend to p and q while the middle event leaves every
compact set. The index type suffices to vary the three events independently. -/
private def escaping (R : M → M → Prop) (p q : M) : Prop :=
  ∃ (F : Filter (M × M × M)) (u v z : M × M × M → M), F.NeBot ∧
    Tendsto u F (𝓝 p) ∧ Tendsto v F (𝓝 q) ∧ Tendsto z F (cocompact M) ∧
    ∀ᶠ i in F, R (u i) (z i) ∧ R (z i) (v i)

private theorem escaping_swap {R : M → M → Prop} {p q : M} (h : escaping R p q) :
    escaping (fun a b => R b a) q p := by
  obtain ⟨F,u,v,z,hF,hu,hv,hz,he⟩ := h
  exact ⟨F,v,u,z,hF,hv,hu,hz,he.mono fun _ hh => hh.symm⟩


private theorem escaping_exit {R J : M → M → Prop}
    (hclosed : IsClosed {z : M × M | J z.1 z.2})
    (split : ∀ K : Set M, IsCompact K → ∀ a ∈ interior K, ∀ b ∉ K, R a b →
      ∃ x ∈ K \ interior K, J a x ∧ R x b)
    {p q : M} (h : escaping R p q) {K : Set M} (hK : IsCompact K) (hp : p ∈ interior K) :
    ∃ x, x ∉ interior K ∧ J p x ∧ escaping R x q := by
  classical
  obtain ⟨F,u,v,z,hF,hu,hv,hz,he⟩ := h
  have pick (i) : ∃ w : M, (u i ∈ interior K ∧ z i ∉ K ∧ R (u i) (z i)) →
      w ∈ K \ interior K ∧ J (u i) w ∧ R w (z i) := by
    by_cases ht : u i ∈ interior K ∧ z i ∉ K ∧ R (u i) (z i)
    · obtain ⟨w,hw⟩ := split K hK _ ht.1 _ ht.2.1 ht.2.2
      exact ⟨w,fun _ => hw⟩
    exact ⟨p,fun h => (ht h).elim⟩
  choose w hw using pick
  have hgood : ∀ᶠ i in F, w i ∈ K \ interior K ∧ J (u i) (w i) ∧ R (w i) (z i) := by
    filter_upwards [hu (isOpen_interior.mem_nhds hp), hz hK.compl_mem_cocompact,
      he] with i hi hj hk using hw i ⟨hi,hj,hk.1⟩
  obtain ⟨x,hx,hcluster⟩ := (hK.diff isOpen_interior).exists_mapClusterPt (u := w)
    (f := F) (le_principal_iff.mpr (hgood.mono fun _ h => h.1))
  let G := F ⊓ comap w (𝓝 x)
  have hG : G.NeBot := by
    constructor
    intro heq
    have hmem : ∅ ∈ G := heq.symm ▸ (show ∅ ∈ (⊥ : Filter (M × M × M)) from by simp)
    obtain ⟨S,hS,T,hT,hsub⟩ := mem_inf_iff.mp hmem
    obtain ⟨W,hW,hWT⟩ := mem_comap.mp hT
    obtain ⟨i,hi,hwi⟩ := frequently_iff.mp (mapClusterPt_iff_frequently.mp hcluster W hW) hS
    have hiT : i ∈ S ∩ T := ⟨hi,hWT hwi⟩
    rw [← hsub] at hiT
    exact hiT
  have hGF : G ≤ F := inf_le_left
  have hwx : Tendsto w G (𝓝 x) := tendsto_iff_comap.mpr inf_le_right
  refine ⟨x,hx.2,?_,G,w,v,z,hG,hwx,hv.mono_left hGF,hz.mono_left hGF,?_⟩
  · exact hclosed.mem_of_tendsto ((hu.mono_left hGF).prodMk_nhds hwx)
      ((hgood.filter_mono hGF).mono fun i hi => hi.2.1)
  · exact ((hgood.and he).filter_mono hGF).mono fun i hi => ⟨hi.1.2.2,hi.2.2⟩

variable {ι : Type*} (A : SpacetimeAtlas M ι) (φ : Flow ℝ M)
  (hφ : ∀ p r, A.FutureTimelikeAt (fun t => φ t p) r)

include hφ in
private theorem boundary_between {K : Set M} (hK : IsClosed K)
    {a b : M} (h : A.Before a b) (hin : a ∈ interior K ∨ b ∈ interior K)
    (hout : a ∉ K ∨ b ∉ K) :
    ∃ x ∈ K \ interior K, A.Before a x ∧ A.Before x b := by
  obtain ⟨f,hf,rfl,rfl,_,_⟩ := A.exists_piecewiseTimelike_with_orbit_tails φ hφ h
  let S := f '' Icc (0 : ℝ) 1
  have h0 : f 0 ∈ S := ⟨0,left_mem_Icc.mpr zero_le_one,rfl⟩
  have h1 : f 1 ∈ S := ⟨1,right_mem_Icc.mpr zero_le_one,rfl⟩
  have hS : IsPreconnected S := isPreconnected_Icc.image f hf.1.continuousOn
  have hsi : (S ∩ interior K).Nonempty := hin.elim (fun h => ⟨_,h0,h⟩) (fun h => ⟨_,h1,h⟩)
  have hso : (S ∩ Kᶜ).Nonempty := hout.elim (fun h => ⟨_,h0,h⟩) (fun h => ⟨_,h1,h⟩)
  have hex : (S ∩ (K \ interior K)).Nonempty := by
    by_contra hn
    have hsub : S ⊆ interior K ∪ Kᶜ := by
      intro x hx
      by_cases hk : x ∈ K
      · exact Or.inl (by_contra fun h => hn ⟨x,hx,hk,h⟩)
      exact Or.inr hk
    obtain ⟨x,_,hi,ho⟩ := hS _ _ isOpen_interior hK.isOpen_compl hsub hsi hso
    exact ho (interior_subset hi)
  obtain ⟨_,⟨t,ht,rfl⟩,hk⟩ := hex
  have hne (x : M) (hx : x ∈ K \ interior K) (hy : x ∈ interior K ∨ x ∉ K) :
      False := hy.elim hx.2 (fun h => h hx.1)
  have ha : 0 < t := ht.1.lt_of_ne (by
    rintro rfl
    exact hne _ hk (hin.imp_right fun hi => hout.resolve_right (not_not.mpr (interior_subset hi))))
  have hb : t < 1 := ht.2.lt_of_ne (by
    rintro rfl
    exact hne _ hk (hin.symm.imp_right fun hi => hout.resolve_left (not_not.mpr (interior_subset hi))))
  exact ⟨f t,hk,hf.before A _ _ ha,hf.before A _ _ hb⟩

variable [T2Space M] (ho : A.ConsistentTimeOrientation) (ht : A.ContinuousTimeCoframe)
  (hj : IsClosed {z : M × M | A.Reaches z.1 z.2})

omit [T2Space M] in
include hφ ho ht hj in
private theorem escaping_of_noncompact {p q : M}
    (hn : ¬ IsCompact {z | A.Reaches p z ∧ A.Reaches z q}) : escaping A.Before p q := by
  let D := {z | A.Reaches p z ∧ A.Reaches z q}
  have hD : IsClosed D :=
    (hj.preimage (continuous_const.prodMk continuous_id)).inter
      (hj.preimage (continuous_id.prodMk continuous_const))
  let F := 𝓝[{x | A.Before x p}] p
  let G := 𝓝[{y | A.Before q y}] q
  let H := cocompact M ⊓ 𝓟 D
  have hF : F.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (A.mem_closure_chronological_past ho ht p)
  have hG : G.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (A.mem_closure_future φ hφ q)
  have hH : H.NeBot := by
    apply (frequently_iff_neBot (p := fun x => x ∈ D)).mp
    intro he
    obtain ⟨K,hK,hsub⟩ := mem_cocompact.mp he
    exact hn (hK.of_isClosed_subset hD fun x hx => by_contra fun h => hsub h hx)
  let L := F ×ˢ G ×ˢ H
  have hu : Tendsto Prod.fst L F := tendsto_fst
  have hv : Tendsto (fun i : M × M × M => i.2.1) L G := tendsto_fst.comp tendsto_snd
  have hz : Tendsto (fun i : M × M × M => i.2.2) L H := tendsto_snd.comp tendsto_snd
  refine ⟨L,_,_,_,inferInstance,hu.mono_right nhdsWithin_le_nhds,
    hv.mono_right nhdsWithin_le_nhds,hz.mono_right inf_le_left,?_⟩
  have hmem : D ∈ H := mem_of_superset (mem_inf_of_right (mem_principal_self D)) Subset.rfl
  filter_upwards [hu self_mem_nhdsWithin,hv self_mem_nhdsWithin,hz hmem] with i h₁ h₂ h₃
  exact ⟨A.push_right ho ht h₁ h₃.1,A.push_left ho ht h₃.2 h₂⟩

include hφ ho ht in
/-- Closed finite-chain causality and timelike Cauchy crossing suffice for
compact causal diamonds. -/
theorem chain_diamonds_of_closed_cauchy [LocallyCompactSpace M] [SecondCountableTopology M]
    {C : Set M} (hC : A.TimelikeCauchy C) (hj : IsClosed {z : M × M | A.Reaches z.1 z.2}) (p q : M) :
    IsCompact {z | A.Reaches p z ∧ A.Reaches z q} := by
  by_contra hn
  have hesc := A.escaping_of_noncompact φ hφ ho ht hj hn
  have hs (K : Set M) (hK : IsCompact K) (a : M) (ha : a ∈ interior K)
      (b : M) (hb : b ∉ K) (h : A.Before a b) :
      ∃ w ∈ K \ interior K, A.Reaches a w ∧ A.Before w b := by
    obtain ⟨w,hw,haw,hwb⟩ := A.boundary_between φ hφ hK.isClosed h (.inl ha) (.inr hb)
    exact ⟨w,hw,A.reaches_before haw,hwb⟩
  obtain ⟨x,u,_,hxu,hu,hue⟩ := escape_sequence A.Before A.Reaches (fun z => escaping A.Before z q)
    (A.future_open ho ht) (A.mem_closure_chronological_past ho ht)
    (fun _ _ _ => A.push_right ho ht)
    (fun _ => ⟨univ,univ_mem,fun _ hK _ _ hp h => escaping_exit hj hs h hK hp⟩) hesc
  obtain ⟨c,hc,n,hn⟩ := A.crossing_before_sample φ hφ hC u hu hue
  have hcx := hn.trans (hxu n).2
  have hj' : IsClosed {z : M × M | A.Reaches z.2 z.1} := hj.preimage continuous_swap
  have hs' (K : Set M) (hK : IsCompact K) (a : M) (ha : a ∈ interior K)
      (b : M) (hb : b ∉ K) (h : A.Before b a) :
      ∃ w ∈ K \ interior K, A.Reaches w a ∧ A.Before b w := by
    obtain ⟨w,hw,hbw,hwa⟩ := A.boundary_between φ hφ hK.isClosed h (.inr ha) (.inl hb)
    exact ⟨w,hw,A.reaches_before hwa,hbw⟩
  let R := fun a b => A.Before b a
  let J := fun a b => A.Reaches b a
  obtain ⟨y,v,_,hyv,hv,hve⟩ := escape_sequence R J (fun z => escaping R z (x n))
    (A.isOpen_past ho ht) (A.mem_closure_future φ hφ)
    (fun _ _ _ h₁ h₂ => A.push_left ho ht h₂ h₁)
    (fun _ => ⟨univ,univ_mem,fun _ hK _ _ hp h =>
      escaping_exit (R := R) (J := J) hj' hs' h hK hp⟩)
    (escaping_swap (hxu n).1)
  obtain ⟨d,hd,m,hm⟩ := A.crossing_after_sample φ hφ hC v hv hve
  have hyd := (hyv m).2.trans hm
  obtain ⟨F,a,b,z,hF,ha,hb,_,he⟩ := escaping_swap (hyv m).1
  have hlim : (x n,y m) ∈ closure {w : M × M | A.Before w.1 w.2} :=
    mem_closure_of_tendsto (ha.prodMk_nhds hb) (he.mono fun _ h => h.1.trans h.2)
  exact A.achronal_of_timelikeCauchy φ hφ (A.orbit_endless_unconditional φ hφ) hC c hc d hd
    (A.before_of_sandwich ho ht hcx hyd hlim)

/-- In regular piecewise C¹ causality, compact diamonds follow from a
closed causal graph in the presence of a timelike Cauchy set. -/
theorem curve_diamonds_of_closed_cauchy [ChartedSpace (Fin 4 → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin 4 → ℝ) ∞ M] [SecondCountableTopology M]
    (hs : A.SmoothCover) (ho : A.ConsistentTimeOrientation) (ht : A.ContinuousTimeCoframe)
    {C : Set M} (hC : A.TimelikeCauchy C)
    (hc : IsClosed {w : M × M | A.CurveReaches w.1 w.2}) (p q : M) :
    IsCompact {z | A.CurveReaches p z ∧ A.CurveReaches z q} := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin 4 → ℝ) M
  obtain ⟨φ,hφ⟩ := A.exists_complete_timelike_flow_of_cover hs ho ht
  simp only [A.curveReaches_iff_of_orientation ho ht] at hc ⊢
  exact A.chain_diamonds_of_closed_cauchy φ hφ ho ht hC hc p q

/-- The equivalence here concerns the regular piecewise C¹ relation. -/
theorem curve_diamonds_iff_closed_cauchy [ChartedSpace (Fin 4 → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin 4 → ℝ) ∞ M] [SecondCountableTopology M]
    (hs : A.SmoothCover) (ho : A.ConsistentTimeOrientation) (ht : A.ContinuousTimeCoframe)
    {C : Set M} (hC : A.TimelikeCauchy C) :
    (∀ p q, IsCompact {z | A.CurveReaches p z ∧ A.CurveReaches z q}) ↔
      IsClosed {w : M × M | A.CurveReaches w.1 w.2} :=
  ⟨A.closed_curve_graph_of_diamonds hs ho ht, A.curve_diamonds_of_closed_cauchy hs ho ht hC⟩

end PseudoRiemannian.Penrose.SpacetimeAtlas
