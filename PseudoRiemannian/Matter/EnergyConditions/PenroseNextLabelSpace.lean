import PseudoRiemannian.Matter.EnergyConditions.PenroseNextLocalLabels

/-! # The compact space of locally ordered initial normal labels -/

namespace PseudoRiemannian.Penrose.NullData

open Set Filter Topology
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S]

/-- The elements of the supplied enumeration, equipped separately with the topology
given by the local orders. -/
structure Label (S : Type*) where
  val : S × Bool

theorem Label.val_injective : Function.Injective (Label.val : Label S → S × Bool) := by
  rintro ⟨x⟩ ⟨y⟩ h
  exact congrArg Label.mk h

/-- A finite family of compact local patches supplies a compact topology on the
whole set of labels. The local initial velocities and expansion descend to it. -/
theorem LocalPairs.exists_compact_label_topology [CompactSpace S]
    {N : NullData A (S × Bool)} {θ : S × Bool → ℝ} (h : N.LocalPairs θ) :
    ∃ τ : TopologicalSpace (Label S), letI := τ
      CompactSpace (Label S) ∧ (N.reindex Label.val).ContinuousInitial ∧
        Continuous (θ ∘ Label.val) := by
  classical
  choose U hU hcompact σ hinit hθ using h
  let B (s : S) := U s × Bool
  let order (s : S) (z : B s) : S × Bool := (z.1.val, σ s z.1 z.2)
  let π : (Σ s, B s) → Label S := fun z => ⟨order z.1 z.2⟩
  let τ := TopologicalSpace.coinduced π inferInstance
  letI : TopologicalSpace (Label S) := τ
  have hπ : Function.Surjective π := by
    rintro ⟨s, b⟩
    let y : U s := ⟨s, mem_of_mem_nhds (hU s)⟩
    refine ⟨⟨s, (y, (σ s y).symm b)⟩, ?_⟩
    exact congrArg Label.mk (Prod.ext rfl ((σ s y).apply_symm_apply b))
  have hq : IsQuotientMap π := ⟨⟨rfl⟩, hπ⟩
  refine ⟨τ, ?_, ?_, ?_⟩
  · constructor
    obtain ⟨J, _, hcov⟩ := (isCompact_univ : IsCompact (univ : Set S)).elim_nhds_subcover
      U (fun s _ => hU s)
    let D (s : S) : Set (Label S) := range (π ∘ Sigma.mk s)
    have hD (s : S) : IsCompact (D s) := by
      letI : CompactSpace (U s) := isCompact_iff_compactSpace.mp (hcompact s)
      exact isCompact_range (hq.continuous.comp continuous_sigmaMk)
    have heq : (⋃ s ∈ J, D s) = univ := by
      refine eq_univ_of_forall ?_
      rintro ⟨s, b⟩
      obtain ⟨s', hs', hmem⟩ := mem_iUnion₂.mp (hcov (mem_univ s))
      let y : U s' := ⟨s, hmem⟩
      exact mem_iUnion₂.mpr ⟨s', hs', (y, (σ s' y).symm b),
        congrArg Label.mk (Prod.ext rfl ((σ s' y).apply_symm_apply b))⟩
    rw [← heq]
    exact J.isCompact_biUnion (fun s _ => hD s)
  · let R := N.reindex (Label.val : Label S → S × Bool)
    have hstart : Continuous R.start := hq.continuous_iff.mpr <|
      continuous_sigma_iff.mpr fun s => (hinit s).1
    refine ⟨hstart, fun i => ?_⟩
    let W := R.start ⁻¹' (A.coord i).source
    have hW : IsOpen W := (A.coord i).open_source.preimage hstart
    apply (hq.continuousOn_isOpen_iff hW).mpr
    rintro ⟨s, z⟩ hz
    have hopen : IsOpen (π ⁻¹' W) := hW.preimage hq.continuous
    rw [continuousWithinAt_iff_continuousAt (hopen.mem_nhds hz)]
    apply Topology.IsOpenEmbedding.sigmaMk.continuousAt_iff.mp
    have hlocal : ContinuousOn ((N.reindex (order s)).initialVelocity i)
        ((N.reindex (order s)).start ⁻¹' (A.coord i).source) := (hinit s).2 i
    exact (hlocal z hz).continuousAt
      ((((A.coord i).open_source.preimage (hinit s).1).mem_nhds hz))
  · exact hq.continuous_iff.mpr (continuous_sigma_iff.mpr fun s => hθ s)


/-- Hausdorff separation follows from distinct events or distinct velocities in a
chart covering their common event. -/
theorem t2Space_of_continuousInitial [T2Space X] {K : Type*} [TopologicalSpace K]
    {N : NullData A K} (h : N.ContinuousInitial)
    (hsep : ∀ {x y : K}, x ≠ y → N.start x = N.start y →
      ∃ i, N.start x ∈ (A.coord i).source ∧ N.initialVelocity i x ≠ N.initialVelocity i y) :
    T2Space K := by
  constructor
  intro x y hxy
  by_cases he : N.start x = N.start y
  · obtain ⟨i, hx, hv⟩ := hsep hxy he
    have hy : N.start y ∈ (A.coord i).source := he ▸ hx
    let W := N.start ⁻¹' (A.coord i).source
    have hW : IsOpen W := (A.coord i).open_source.preimage h.1
    obtain ⟨U, V, hU, hV, hu, hv', hd⟩ := t2_separation hv
    refine ⟨W ∩ N.initialVelocity i ⁻¹' U, W ∩ N.initialVelocity i ⁻¹' V,
      (h.2 i).isOpen_inter_preimage hW hU, (h.2 i).isOpen_inter_preimage hW hV,
      ⟨hx, hu⟩, ⟨hy, hv'⟩, ?_⟩
    exact Set.disjoint_left.mpr fun _ hz hw => Set.disjoint_left.mp hd hz.2 hw.2
  · obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := t2_separation he
    refine ⟨N.start ⁻¹' U, N.start ⁻¹' V, hU.preimage h.1, hV.preimage h.1, hx, hy, ?_⟩
    exact Set.disjoint_left.mpr fun _ hz hw => Set.disjoint_left.mp hd hz hw

end PseudoRiemannian.Penrose.NullData

namespace PseudoRiemannian.Penrose.Surface.InitialNormals

open Set Filter Topology
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S}

private theorem initialVelocity_centre (I : L.InitialNormals) (s : S) (b : Bool) :
    I.data.initialVelocity (L.index s) (s, b) = I.field s b s := by
  let i := L.index s
  let p := L.embed s
  have hs : p ∈ (A.coord i).source := I.data.source (s, b)
  have he : (A.atlas.transition i i).toFun =ᶠ[𝓝 (A.coord i p)] id := by
    filter_upwards [(A.coord i).open_target.mem_nhds ((A.coord i).map_source hs)] with x hx
    have hsource := (A.coord i).map_target hx
    rw [← (A.coord i).right_inv hx]
    exact A.change i i _ hsource hsource
  change fderiv ℝ (A.atlas.transition i i).toFun (A.coord i p) (I.field s b s) = _
  rw [he.fderiv_eq, fderiv_id]
  rfl

/-- The two transverse null directions on an embedded surface are separated by
their local phase coordinates, so the topology constructed from local orders is
compact Hausdorff. -/
theorem exists_compact_hausdorff_label_topology [T2Space X] [CompactSpace S]
    (I : L.InitialNormals) {θ : S × Bool → ℝ} (h : I.data.LocalPairs θ) :
    ∃ τ : TopologicalSpace (NullData.Label S), letI := τ
      CompactSpace (NullData.Label S) ∧ T2Space (NullData.Label S) ∧
        (I.data.reindex NullData.Label.val).ContinuousInitial ∧
        Continuous (θ ∘ NullData.Label.val) := by
  obtain ⟨τ, hc, hi, hθ⟩ := h.exists_compact_label_topology
  letI : TopologicalSpace (NullData.Label S) := τ
  refine ⟨τ, hc, NullData.t2Space_of_continuousInitial hi ?_, hi, hθ⟩
  rintro ⟨s, b⟩ ⟨t, c⟩ hne he
  have hst : s = t := L.embedding.injective he
  subst t
  have hbc : b ≠ c := by
    intro hb
    subst c
    exact hne rfl
  have hc' : c = !b := by cases b <;> cases c <;> simp_all
  subst c
  refine ⟨L.index s, I.data.source (s, b), ?_⟩
  change I.data.initialVelocity (L.index s) (s, b) ≠
    I.data.initialVelocity (L.index s) (s, !b)
  rw [initialVelocity_centre, initialVelocity_centre]
  intro hv
  have htr := I.transverse s b
  rw [← hv] at htr
  exact htr.ne (I.null s b s (L.centre s))
end PseudoRiemannian.Penrose.Surface.InitialNormals
