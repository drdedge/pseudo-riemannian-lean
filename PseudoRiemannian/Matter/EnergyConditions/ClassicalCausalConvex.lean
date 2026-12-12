import PseudoRiemannian.Matter.EnergyConditions.ClassicalCauchyGeometry
import PseudoRiemannian.Matter.EnergyConditions.ClassicalLipschitz

/-!
# Strong causality and the chronological diamond basis

A short segment of a timelike orbit places the event inside a compact
causal diamond. Outside the chosen neighbourhood, the compact remainder
cannot contain a point causally between the event and itself. The tube
lemma extends this exclusion to all nearby pairs of endpoints.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

/-- The intersection of the chronological future of a and past of b. -/
def chronologicalDiamond (a b : M) : Set M :=
  {z | A.Before a z ∧ A.Before z b}

variable (ho : A.ConsistentTimeOrientation) (ht : A.ContinuousTimeCoframe)

include ho ht in
theorem isOpen_chronologicalDiamond (a b : M) : IsOpen (A.chronologicalDiamond a b) :=
  (A.future_open ho ht a).inter (A.isOpen_past ho ht b)

include ho ht in
theorem chronologicalDiamond_causallyConvex {a b x y z : M}
    (hx : x ∈ A.chronologicalDiamond a b) (hy : y ∈ A.chronologicalDiamond a b)
    (hxz : A.CurveReaches x z) (hzy : A.CurveReaches z y) :
    z ∈ A.chronologicalDiamond a b :=
  ⟨A.push_right_curveReaches ho ht hx.1 hxz, A.push_left_curveReaches ho ht hzy hy.2⟩

/-- Exclude intermediate points in a fixed compact set missing p. -/
private theorem exclude_compact_between
    (hj : IsClosed {w : M × M | A.CurveReaches w.1 w.2})
    (ha : ∀ x y, A.CurveReaches x y → A.CurveReaches y x → x = y)
    {p : M} {K : Set M} (hK : IsCompact K) (hp : p ∉ K) :
    ∃ W ∈ 𝓝 p, ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ K, A.CurveReaches x z → ¬ A.CurveReaches z y := by
  let B := {w : (M × M) × M | A.CurveReaches w.1.1 w.2 ∧ A.CurveReaches w.2 w.1.2}
  have hB : IsClosed B :=
    (hj.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
      (hj.preimage (continuous_snd.prodMk continuous_fst.snd))
  have hsub : {(p,p)} ×ˢ K ⊆ Bᶜ := by
    rintro ⟨⟨x,y⟩,z⟩ ⟨he,hz⟩ h
    change (x,y) = (p,p) at he
    cases he
    exact hp ((ha p z h.1 h.2).symm ▸ hz)
  obtain ⟨S,T,hS,_,hpS,hKT,hST⟩ :=
    generalized_tube_lemma isCompact_singleton hK hB.isOpen_compl hsub
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (hS.mem_nhds (hpS (mem_singleton _)))
  refine ⟨U ∩ V,inter_mem hU hV,?_⟩
  intro x hx y hy z hz hxz hzy
  have hxy : (x,y) ∈ S := hUV ⟨hx.1,hy.2⟩
  exact hST (show ((x,y),z) ∈ S ×ˢ T from ⟨hxy,hKT hz⟩) ⟨hxz,hzy⟩

section Flow

variable (φ : Flow ℝ M) (hφ : ∀ p r, A.FutureTimelikeAt (fun t => φ t p) r)
  (hj : IsClosed {w : M × M | A.CurveReaches w.1 w.2})
  (ha : ∀ x y, A.CurveReaches x y → A.CurveReaches y x → x = y)
  (hd : ∀ a b, IsCompact {z | A.CurveReaches a z ∧ A.CurveReaches z b})

include ho ht hφ hj ha hd

/-- Endpoints sufficiently close to p force every intermediate causal
event to lie in any prescribed neighbourhood of p. -/
theorem strongCausality_of_compact_diamonds (p : M) (U : Set M) (hU : U ∈ 𝓝 p) :
    ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ y ∈ V, ∀ z, A.CurveReaches x z → A.CurveReaches z y → z ∈ U := by
  let a := φ (-1) p
  let b := φ 1 p
  have h₁ : A.Before a p := by
    simpa only [φ.map_zero_apply] using A.before_flow φ hφ p (-1) 0 (by norm_num)
  have h₂ : A.Before p b := by
    simpa only [φ.map_zero_apply] using A.before_flow φ hφ p 0 1 zero_lt_one
  have hn := (A.isOpen_chronologicalDiamond ho ht a b).mem_nhds
    (show p ∈ A.chronologicalDiamond a b from ⟨h₁,h₂⟩)
  obtain ⟨W,hW,hw⟩ := A.exclude_compact_between hj ha ((hd a b).diff isOpen_interior)
    (p := p) (fun h => h.2 (mem_interior_iff_mem_nhds.mpr hU))
  refine ⟨W ∩ A.chronologicalDiamond a b, inter_mem hW hn, ?_⟩
  intro x hx y hy z hxz hzy
  have hz := A.chronologicalDiamond_causallyConvex ho ht hx.2 hy.2 hxz hzy
  by_contra h
  exact hw x hx.1 y hy.1 z ⟨⟨A.curveReaches_of_reaches (A.reaches_before hz.1),
    A.curveReaches_of_reaches (A.reaches_before hz.2)⟩,fun hi => h (interior_subset hi)⟩ hxz hzy

/-- Both vertices can be chosen in the neighbourhood, with even their
closed causal diamond contained in it. -/
theorem exists_chronologicalDiamond_of_compact_diamonds (p : M) (U : Set M) (hU : U ∈ 𝓝 p) :
    ∃ a b, p ∈ A.chronologicalDiamond a b ∧
      {z | A.CurveReaches a z ∧ A.CurveReaches z b} ⊆ U := by
  obtain ⟨V,hV,hsub⟩ := A.strongCausality_of_compact_diamonds ho ht φ hφ hj ha hd p U hU
  obtain ⟨a,haV,hap⟩ :=
    mem_closure_iff_nhds.mp (A.mem_closure_chronological_past ho ht p) V hV
  obtain ⟨b,hbV,hpb⟩ :=
    mem_closure_iff_nhds.mp (A.mem_closure_future φ hφ p) V hV
  exact ⟨a,b,⟨hap,hpb⟩,fun z hz => hsub a haV b hbV z hz.1 hz.2⟩

/-- The chronological diamonds form a basis of the given topology. -/
theorem chronologicalDiamond_basis_of_compact_diamonds :
    TopologicalSpace.IsTopologicalBasis {D : Set M | ∃ a b, D = A.chronologicalDiamond a b} := by
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨a,b,rfl⟩
    exact A.isOpen_chronologicalDiamond ho ht a b
  intro p U hp hU
  obtain ⟨a,b,hab,hsub⟩ := A.exists_chronologicalDiamond_of_compact_diamonds
    ho ht φ hφ hj ha hd p U (hU.mem_nhds hp)
  refine ⟨A.chronologicalDiamond a b,⟨a,b,rfl⟩,hab,?_⟩
  intro z hz
  exact hsub ⟨A.curveReaches_of_reaches (A.reaches_before hz.1),
    A.curveReaches_of_reaches (A.reaches_before hz.2)⟩

end Flow

section Cauchy

variable [T2Space M] [ChartedSpace (Fin 4 → ℝ) M] [IsManifold 𝓘(ℝ, Fin 4 → ℝ) ∞ M]
  [SecondCountableTopology M] (hs : A.SmoothCover) (hm : A.MetricCover)
  {C : Set M} (hC : A.TimelikeCauchy C)

include ho ht hs hm hC

omit hs hm [IsManifold 𝓘(ℝ, Fin 4 → ℝ) ∞ M] in
private theorem curve_antisymm_of_timelikeCauchy (φ : Flow ℝ M)
    (hφ : ∀ p r, A.FutureTimelikeAt (fun t => φ t p) r) :
    ∀ x y, A.CurveReaches x y → A.CurveReaches y x → x = y := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin 4 → ℝ) M
  simp only [A.curveReaches_iff_of_orientation ho ht]
  exact A.reaches_antisymm_of_timelikeCauchy φ hφ hC ho ht

/-- Timelike Cauchy crossing implies strong causality. -/
theorem strongCausality_of_timelikeCauchy (p : M) (U : Set M) (hU : U ∈ 𝓝 p) :
    ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ y ∈ V, ∀ z, A.CurveReaches x z → A.CurveReaches z y → z ∈ U := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin 4 → ℝ) M
  obtain ⟨φ,hφ⟩ := A.exists_complete_timelike_flow_of_cover hs ho ht
  exact A.strongCausality_of_compact_diamonds ho ht φ hφ
    (A.closed_curve_graph_of_timelikeCauchy hs hm ho ht hC)
    (A.curve_antisymm_of_timelikeCauchy ho ht hC φ hφ)
    (A.curve_diamonds_of_timelikeCauchy hs hm ho ht hC) p U hU

/-- The same neighbourhoods work for locally Lipschitz causal curves. -/
theorem lipschitz_strongCausality_of_timelikeCauchy (p : M) (U : Set M) (hU : U ∈ 𝓝 p) :
    ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ y ∈ V, ∀ z,
      A.LipschitzReaches x z → A.LipschitzReaches z y → z ∈ U := by
  simp only [A.lipschitzReaches_iff_curveReaches ho ht hm]
  exact A.strongCausality_of_timelikeCauchy ho ht hs hm hC p U hU

/-- The basis can be shrunk so its closure is compact and still lies
inside the prescribed neighbourhood. -/
theorem exists_chronologicalDiamond_of_timelikeCauchy (p : M) (U : Set M) (hU : U ∈ 𝓝 p) :
    ∃ a b, p ∈ A.chronologicalDiamond a b ∧
      IsCompact (closure (A.chronologicalDiamond a b)) ∧ closure (A.chronologicalDiamond a b) ⊆ U := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin 4 → ℝ) M
  obtain ⟨φ,hφ⟩ := A.exists_complete_timelike_flow_of_cover hs ho ht
  have hd := A.curve_diamonds_of_timelikeCauchy hs hm ho ht hC
  obtain ⟨a,b,hp,hsub⟩ := A.exists_chronologicalDiamond_of_compact_diamonds ho ht φ hφ
    (A.closed_curve_graph_of_timelikeCauchy hs hm ho ht hC)
    (A.curve_antisymm_of_timelikeCauchy ho ht hC φ hφ) hd p U hU
  have hcl : closure (A.chronologicalDiamond a b) ⊆
      {z | A.CurveReaches a z ∧ A.CurveReaches z b} := by
    refine closure_minimal ?_ (hd a b).isClosed
    intro z hz
    exact ⟨A.curveReaches_of_reaches (A.reaches_before hz.1),
      A.curveReaches_of_reaches (A.reaches_before hz.2)⟩
  exact ⟨a,b,hp,(hd a b).of_isClosed_subset isClosed_closure hcl,hcl.trans hsub⟩

theorem chronologicalDiamond_basis_of_timelikeCauchy :
    TopologicalSpace.IsTopologicalBasis {D : Set M | ∃ a b, D = A.chronologicalDiamond a b} := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin 4 → ℝ) M
  obtain ⟨φ,hφ⟩ := A.exists_complete_timelike_flow_of_cover hs ho ht
  exact A.chronologicalDiamond_basis_of_compact_diamonds ho ht φ hφ
    (A.closed_curve_graph_of_timelikeCauchy hs hm ho ht hC)
    (A.curve_antisymm_of_timelikeCauchy ho ht hC φ hφ)
    (A.curve_diamonds_of_timelikeCauchy hs hm ho ht hC)

end Cauchy

end PseudoRiemannian.Penrose.SpacetimeAtlas
