import PseudoRiemannian.Matter.EnergyConditions.PenroseChronology

/-!
# Compactness with locally paired null normals

An arbitrary enumeration of the two normal directions need not be continuous.
Only the initial velocity and the corresponding expansion in each *local*
enumeration enter the compactness argument. Different patches need not agree
on the order of the pair.
-/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology ContDiff

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S}

namespace NullData

variable {K J : Type*}

/-- Pull back initial conditions along a map of labels. -/
def reindex (N : NullData A K) (π : J → K) : NullData A J where
  start j := N.start (π j)
  index j := N.index (π j)
  vel j := N.vel (π j)
  source j := N.source (π j)
  nonzero j := N.nonzero (π j)
  future j := N.future (π j)
  null j := N.null (π j)

theorem reindex_continuous [TopologicalSpace K] [TopologicalSpace J]
    (N : NullData A K) (h : N.ContinuousInitial) {π : J → K} (hπ : Continuous π) :
    (N.reindex π).ContinuousInitial :=
  ⟨h.1.comp hπ, fun i => (h.2 i).comp hπ.continuousOn (fun _ hx => hx)⟩

theorem compact_endpoints [T2Space X] [TopologicalSpace K] [CompactSpace K]
    (N : NullData A K) (hi : N.ContinuousInitial) (b : K → ℝ) (hbc : Continuous b)
    (hall : ∀ a, ∃ γ, N.Segment a γ (b a)) :
    ∃ D : Set (ℝ × X), IsCompact D ∧
      ∀ a γ t, t ∈ Icc 0 (b a) → N.Segment a γ t → γ t ∈ D := by
  obtain ⟨F,hflow,heval⟩ := exists_continuous_atlas_flow N hi
  let B := {p : K × ℝ | p.2 ∈ Icc 0 (b p.1)}
  have hsub : B ⊆ N.flowDomain := by
    intro p hp
    obtain ⟨γ,hγ⟩ := hall p.1
    exact ⟨hp.1,γ,hγ.restrict hp.2⟩
  exact ⟨F '' B, (isCompact_timeSlab hbc).image_of_continuousOn (hflow.mono hsub),
    fun a γ t ht hs => ⟨(a,t),ht,heval a γ t ht.1 hs⟩⟩

variable (N : NullData A (S × Bool)) (θ : S × Bool → ℝ)

/-- Continuity in a local ordering of each pair. The permutation from the
supplied enumeration to the local one can vary discontinuously. -/
def LocalPairs : Prop :=
  ∀ s : S, ∃ U : Set S, U ∈ 𝓝 s ∧ IsCompact U ∧ ∃ e : U → Equiv.Perm Bool,
    (N.reindex (fun z : U × Bool => (z.1.val,e z.1 z.2))).ContinuousInitial ∧
      Continuous (fun z : U × Bool => θ (z.1.val,e z.1 z.2))

theorem localPairs_of_continuous [CompactSpace S] (hi : N.ContinuousInitial)
    (hθ : Continuous θ) : N.LocalPairs θ := by
  intro s
  have hπ : Continuous (fun z : ↥(univ : Set S) × Bool => (z.1.val,z.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  exact ⟨univ,univ_mem,isCompact_univ,fun _ => Equiv.refl Bool,
    N.reindex_continuous hi hπ,hθ.comp hπ⟩

/-- Arbitrary pointwise swaps preserve the hypothesis. -/
theorem LocalPairs.permute (h : N.LocalPairs θ) (σ : S → Equiv.Perm Bool) :
    (N.reindex (fun z => (z.1,σ z.1 z.2))).LocalPairs
      (fun z => θ (z.1,σ z.1 z.2)) := by
  intro s
  obtain ⟨U,hu,hc,e,hi,he⟩ := h s
  refine ⟨U,hu,hc,fun x => (e x).trans (σ x.val).symm,?_⟩
  have hπ : (fun z : U × Bool => (z.1.val,σ z.1.val (((e z.1).trans
      (σ z.1.val).symm) z.2))) = (fun z : U × Bool => (z.1.val,e z.1 z.2)) := by
    funext z
    simp
  change (N.reindex (fun z : U × Bool => (z.1.val,σ z.1.val (((e z.1).trans
    (σ z.1.val).symm) z.2)))).ContinuousInitial ∧ Continuous
      (θ ∘ fun z : U × Bool => (z.1.val,σ z.1.val (((e z.1).trans (σ z.1.val).symm) z.2)))
  rw [hπ]
  exact ⟨hi,he⟩

theorem compact_paired_endpoints [CompactSpace S] [T2Space X]
    (hpairs : N.LocalPairs θ) (hneg : ∀ a, θ a < 0)
    (hall : ∀ a, ∃ γ, N.Segment a γ (-2 / θ a)) :
    ∃ D : Set (ℝ × X), IsCompact D ∧
      ∀ a γ t, t ∈ Icc 0 (-2 / θ a) → N.Segment a γ t → γ t ∈ D := by
  have hlocal : ∀ s : S, ∃ (U : Set S) (D : Set (ℝ × X)), U ∈ 𝓝 s ∧ IsCompact D ∧
      ∀ a γ t, a.1 ∈ U → t ∈ Icc 0 (-2 / θ a) → N.Segment a γ t → γ t ∈ D := by
    intro s
    obtain ⟨U,hu,hc,e,hi,he⟩ := hpairs s
    let _ : CompactSpace U := isCompact_iff_compactSpace.mp hc
    let π : U × Bool → S × Bool := fun z => (z.1.val,e z.1 z.2)
    have hb : Continuous (fun z => -2 / θ (π z)) :=
      continuous_const.div he (fun z => (hneg (π z)).ne)
    obtain ⟨D,hd,hm⟩ := (N.reindex π).compact_endpoints hi _ hb (fun z => hall (π z))
    refine ⟨U,D,hu,hd,?_⟩
    rintro ⟨s',j⟩ γ t hs ht hg
    let x : U := ⟨s',hs⟩
    have heq : π (x,(e x).symm j) = (s',j) := Prod.ext rfl ((e x).apply_symm_apply j)
    have hh : ∀ a, t ∈ Icc 0 (-2 / θ (π a)) → N.Segment (π a) γ t → γ t ∈ D :=
      fun a => hm a γ t
    have hz := hh (x,(e x).symm j)
    rw [heq] at hz
    exact hz ht hg
  choose U D hU hD hm using hlocal
  obtain ⟨J,_,hcov⟩ := (isCompact_univ : IsCompact (univ : Set S)).elim_nhds_subcover
    U (fun s _ => hU s)
  refine ⟨⋃ s ∈ J, D s,J.isCompact_biUnion (fun s _ => hD s),?_⟩
  intro a γ t ht hg
  obtain ⟨s,hs,hmu⟩ := mem_iUnion₂.mp (hcov (mem_univ a.1))
  exact mem_iUnion₂.mpr ⟨s,hs,hm s a γ t hmu ht hg⟩

end NullData

namespace Surface.InitialNormals

variable (I : L.InitialNormals)

/-- Reorder the two fields separately at every centre, keeping each field
fixed as a germ. No continuity is required of the choice of order. -/
def reorder (σ : S → Equiv.Perm Bool) : L.InitialNormals where
  field s b := I.field s (σ s b)
  diff s b := I.diff s (σ s b)
  null s b := I.null s (σ s b)
  future s b := I.future s (σ s b)
  nonzero s b := I.nonzero s (σ s b)
  transverse s b := by
    have h : σ s (!b) = !(σ s b) := by
      have hn : σ s (!b) ≠ σ s b := (σ s).injective.ne (by cases b <;> decide)
      exact (show ∀ a c : Bool, a ≠ c → a = !c by decide) _ _ hn
    rw [h]
    exact I.transverse s (σ s b)
  normal s b := I.normal s (σ s b)

theorem localPairs_reorder (h : I.data.LocalPairs I.expansion) (σ : S → Equiv.Perm Bool) :
    (I.reorder σ).data.LocalPairs (I.reorder σ).expansion :=
  NullData.LocalPairs.permute I.data I.expansion h σ

variable [CompactSpace S] [Nonempty S] [T2Space X] [PreconnectedSpace X] [NoncompactSpace X]

theorem finite_lifetime_of_localPairs (H : A.CausalLaws)
    (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (hpast : A.future (range L.embed) ≠ univ)
    (θ : S × Bool → ℝ) (hpairs : I.data.LocalPairs θ)
    (hneg : ∀ a, θ a < 0) (hb : I.OutsideBound (fun a => -2 / θ a)) : I.FiniteLifetime θ := by
  have hp (a) : 0 < -2 / θ a := div_pos_of_neg_of_neg (by norm_num) (hneg a)
  have hmiss : ∃ a, ∀ γ, ¬ I.data.Segment a γ (-2 / θ a) := by
    by_contra! hall
    obtain ⟨D,hd,hm⟩ := I.data.compact_paired_endpoints θ hpairs hneg hall
    apply frontier_not_compact (A.future_vertical ht _)
      (A.future_nonempty ht (range_nonempty L.embed)) hpast
    apply hd.of_isClosed_subset isClosed_frontier
    intro q hq
    obtain ⟨a,γ,t,htm,hseg,heq⟩ := I.cover_of_survival H ht hc _ hp hb hall hq
    exact heq ▸ hm a γ t htm hseg
  obtain ⟨a,ha⟩ := hmiss
  obtain ⟨T,hT,γ,hγ,hno,huniq⟩ := I.data.maximal_ray a (hp a) ha
  exact ⟨a,T,hT,γ,fun t h => ⟨hγ t h,(hγ t h).nullArc ht hc⟩,hno,huniq⟩

theorem penrose_of_localPairs
    (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (hch : ∀ p, ¬ Relation.TransGen A.TimelikeStep p p)
    (hd : ∀ p q : ℝ × X, IsCompact {z | A.Reaches p z ∧ A.Reaches z q})
    (hf : I.NormalCharts) (hn : A.NullConvergence) (hL : L.RegularThree)
    (θ : S × Bool → ℝ) (hθ : θ = I.expansion)
    (hpairs : I.data.LocalPairs θ) (hneg : ∀ a, θ a < 0) : I.FiniteLifetime θ := by
  have H := A.causalLaws_of_diamonds ht hc hd
  have hp := SplitAtlas.proper_of_chronology ht hc hch
    (isCompact_range L.embedding.continuous) (range_nonempty L.embed)
  refine I.finite_lifetime_of_localPairs H ht hc hp θ hpairs hneg ?_
  intro a γ T h hT hnot
  obtain ⟨F⟩ := I.fermi_of_adapted hL h hT.le (hf a γ T h hT hnot)
  exact I.generator_bound_of_fermi ht hc hn h hT (congrFun hθ a) (hneg a) hnot F

theorem penrose_optical_of_localPairs
    (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (hch : ∀ p, ¬ Relation.TransGen A.TimelikeStep p p)
    (hd : ∀ p q : ℝ × X, IsCompact {z | A.Reaches p z ∧ A.Reaches z q})
    (hf : I.NormalCharts) (hn : A.NullConvergence) (hL : L.RegularThree)
    (θ : S × Bool → ℝ) (hθ : θ = I.expansion)
    (hpairs : I.data.LocalPairs θ) (hneg : ∀ a, θ a < 0) : I.FiniteLifetime θ := by
  have H := A.causalLaws_of_diamonds ht hc hd
  have hp := SplitAtlas.proper_of_chronology ht hc hch
    (isCompact_range L.embedding.continuous) (range_nonempty L.embed)
  refine I.finite_lifetime_of_localPairs H ht hc hp θ hpairs hneg ?_
  intro a γ T h hT hnot
  obtain ⟨F,M,hM,htr,hb⟩ := I.vectorBoundary_of_adapted hL h hT.le (hf a γ T h hT hnot)
  have hidx := F.nonnegative_screen_index ht hc hT h hnot hb
  exact time_le_of_screenIndex F.tidal_on hT hM hidx
    (htr.trans (congrFun hθ a).symm) (hneg a) (F.trace_nonneg h hT hn)

end Surface.InitialNormals
end PseudoRiemannian.Penrose
