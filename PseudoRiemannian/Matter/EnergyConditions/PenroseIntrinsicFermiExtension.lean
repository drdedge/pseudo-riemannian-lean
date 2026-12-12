import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicSingle

/-!
# Comparison inside a temporary extension

The atlas used for the second variation can vary with the segment. The
geodesic is transported by chart covariance and the chronological exclusion
is inherited by restriction. No compactness or Cauchy data are transported.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set
open scoped ContDiff

universe u

variable {M : Type*} [TopologicalSpace M] {ι : Type u} {κ : Type*}
  {X : Type*} [TopologicalSpace X] {S : Type*} [TopologicalSpace S]
  (A : SpacetimeAtlas M ι) (B : SpacetimeAtlas M κ)

/-- A larger family of charts with unchanged coordinates, metric and
future cone on the original charts. -/
structure Inclusion where
  idx : ι ↪ κ
  coord : ∀ i, B.coord (idx i) = A.coord i
  metric : ∀ i, B.atlas.chart (idx i) = A.atlas.chart i
  future : ∀ i x v, (B.coframe (idx i)).IsFutureDirected x v ↔
    (A.coframe i).IsFutureDirected x v

variable {A B} (e : (ℝ × X) ≃ₜ M)

namespace Inclusion

variable (E : A.Inclusion B) {L : Surface (A.pullback e) S} (I : L.InitialNormals)

theorem coords (i : ι) : (B.pullback e).coord (E.idx i) = (A.pullback e).coord i :=
  congrArg (fun c => e.transOpenPartialHomeomorph c) (E.coord i)

theorem metrics (i : ι) : (B.pullback e).atlas.chart (E.idx i) =
    (A.pullback e).atlas.chart i := E.metric i

noncomputable def surface (L : Surface (A.pullback e) S) : Surface (B.pullback e) S where
  embed := L.embed
  embedding := L.embedding
  index s := E.idx (L.index s)
  patch := L.patch
  centre := L.centre
  inside s := by rw [E.coords e]; exact L.inside s
  regular s := by rw [E.coords e]; exact L.regular s
  orthonormal s := by rw [E.coords e, E.metrics e]; exact L.orthonormal s

theorem regular (hL : L.RegularThree) : (E.surface e L).RegularThree := by
  intro s
  simp only [surface, E.coords e]
  exact hL s

noncomputable def normals : (E.surface e L).InitialNormals where
  field := I.field
  diff := I.diff
  nonzero := I.nonzero
  null s b y hy := by
    simp only [surface, E.coords e, E.metrics e]
    exact I.null s b y hy
  future s b := by
    apply (E.future (L.index s) _ _).mpr
    simp only [Surface.point, surface, E.coords e]
    exact I.future s b
  transverse s b := by
    simp only [Surface.point, surface, E.coords e, E.metrics e]
    exact I.transverse s b
  normal s b y hy i := by
    simp only [Surface.tangent, surface, E.coords e, E.metrics e]
    exact I.normal s b y hy i

theorem expansion : (E.normals e I).expansion = I.expansion := by
  funext a
  have halong (i : Fin 2) : (E.normals e I).along a i = I.along a i := by
    funext ρ
    simp only [Surface.InitialNormals.along, Surface.point, Surface.tangent, normals, surface,
      E.coords e, E.metrics e]
  unfold Surface.InitialNormals.expansion
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [halong]
  simp only [Surface.point, Surface.tangent, surface, E.coords e, E.metrics e]

variable {e I} {a : S × Bool} {γ : ℝ → ℝ × X} {T : ℝ}

theorem segment (h : I.data.Segment a γ T) : (E.normals e I).data.Segment a γ T := by
  refine ⟨h.1,?_,?_⟩
  · simp only [Surface.InitialNormals.data, normals, surface, E.coords e]
    exact h.2.1
  intro t ht
  obtain ⟨hc,hall⟩ := h.2.2 t ht
  refine ⟨hc,fun j hj => ?_⟩
  obtain ⟨i,hi⟩ := (A.pullback e).cover (γ t)
  obtain ⟨hd,hg,hn,hv⟩ := hall i hi
  apply (B.pullback e).transport (i := E.idx i) hc _ hj
  all_goals simp only [E.coords e, E.metrics e]
  all_goals assumption

include E in
theorem step {p q : ℝ × X} (h : (B.pullback e).TimelikeStep p q) :
    (A.pullback e).TimelikeStep p q := by
  obtain ⟨δ,u,v,hu,hp,hq,hd⟩ := h
  refine ⟨δ,u,v,hu,hp,hq,fun t ht => ⟨(hd t ht).1,fun i hi => ?_⟩⟩
  obtain ⟨hc,htm,hf⟩ := (hd t ht).2 (E.idx i) (by rw [E.coords e]; exact hi)
  rw [E.coords e] at hc htm hf
  rw [E.metrics e] at htm
  exact ⟨hc,htm,(E.future i _ _).mp hf⟩

include E in
theorem outside (h : γ T ∉ (A.pullback e).future (range L.embed)) :
    γ T ∉ (B.pullback e).future (range (E.surface e L).embed) := by
  rintro ⟨p,hp,hq⟩
  exact h ⟨p,hp,Relation.TransGen.lift (p := (A.pullback e).TimelikeStep) id
    (fun _ _ => E.step) _ _ hq⟩

open scoped Matrix

private theorem contract_change (J : Matrix (Fin 4) (Fin 4) ℝ) (R : Fin 4 → Fin 4 → ℝ)
    (v : Fin 4 → ℝ) :
    (∑ i, ∑ j, (∑ α, ∑ β, J α i * J β j * R α β) * v i * v j) =
      ∑ α, ∑ β, R α β * (J *ᵥ v) α * (J *ᵥ v) β := by
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  conv_lhs =>
    arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem nec_change {g g' : MetricField 4} (τ : ChartTransition g g')
    {x} (hx : x ∈ τ.overlap) (hg : g'.IsSmooth 2)
    (hn : g'.SatisfiesNEC g'.einstein (τ.toFun x)) :
    g.SatisfiesNEC g.einstein x := by
  intro v hv
  have hnull : g'.IsNull (τ.toFun x) (jacobian τ.toFun x *ᵥ v) :=
    (SplitAtlas.inner_mulVec_transition τ hx v v).trans hv
  unfold MetricField.contract02
  simp_rw [τ.einstein_eq hx hg]
  rw [contract_change _ (fun a b => g'.einstein a b (τ.toFun x)) v]
  exact hn _ hnull

include E in
theorem convergence (hn : (A.pullback e).NullConvergence) :
    (B.pullback e).NullConvergence := by
  intro j y hy
  have htar : y ∈ (B.coord j).target := by rw [B.target]; exact hy
  obtain ⟨i,hi⟩ := A.cover ((B.coord j).symm y)
  have hi' : (B.coord j).symm y ∈ (B.coord (E.idx i)).source := by
    rw [E.coord i]
    exact hi
  let τ := B.atlas.transition j (E.idx i)
  have hx : y ∈ τ.overlap := by
    have hh := B.overlap j _ _ ((B.coord j).map_target htar) hi'
    rw [(B.coord j).right_inv htar] at hh
    exact hh
  apply nec_change τ hx (B.atlas.smooth_chart _)
  have hm := τ.mapsTo hx
  generalize τ.toFun y = z at hm ⊢
  rw [E.metric i] at hm ⊢
  exact hn i _ hm

end Inclusion

variable {e} {L : Surface (A.pullback e) S} (I : L.InitialNormals)

/-- A single extra index suffices. The atlas and all of its witnesses
may be chosen independently for each competing segment. -/
def TemporaryCharts : Prop :=
  ∀ a γ T, I.data.Segment a γ T → 0 < T →
    γ T ∉ (A.pullback e).future (range L.embed) →
    ∃ (κ : Type u) (B : SpacetimeAtlas M κ), Nonempty (A.Inclusion B) ∧
      (B.pullback e).TimelikeLines ∧ (B.pullback e).ContinuousTimeCoframe ∧
      ((B.pullback e).NullArc γ 0 T → (B.pullback e).Adapted γ T)

theorem temporaryCharts_of_normalCharts (hr : I.NormalCharts)
    (ht : (A.pullback e).TimelikeLines) (hc : (A.pullback e).ContinuousTimeCoframe) :
    TemporaryCharts I := by
  intro a γ T h hT hnot
  exact ⟨ι,A,⟨⟨Function.Embedding.refl ι,fun _ => rfl,fun _ => rfl,
    fun _ _ _ => Iff.rfl⟩⟩,ht,hc,fun _ => hr a γ T h hT hnot⟩

/-- To pass from ordinary chart coverage to a temporary comparison it
suffices to extend by the computed coordinate map. Metric agreement on
its overlap is automatic. -/
theorem temporaryCharts_of_extension (ht : (A.pullback e).TimelikeLines)
    (hc : (A.pullback e).ContinuousTimeCoframe)
    (ha : ∀ p q, (A.pullback e).Reaches p q → (A.pullback e).Reaches q p → p = q)
    (hext : ∀ a γ T, I.data.Segment a γ T → 0 < T →
      γ T ∉ (A.pullback e).future (range L.embed) →
      ∃ i, (A.atlas.chart i).IsSmooth 4 ∧
        (∀ t ∈ Icc 0 T, e (γ t) ∈ (A.coord i).source) ∧
        ∀ (F : FermiJet (A.atlas.chart i)), EqOn F.c (A.coord i ∘ e ∘ γ) (Icc 0 T) →
          ∀ (P : F.Tube T), ∃ (B : SpacetimeAtlas M (Option ι)) (E : A.Inclusion B),
            (B.pullback e).TimelikeLines ∧ (B.pullback e).ContinuousTimeCoframe ∧
            ∀ y ∈ P.e.source, ∃ p ∈ (B.coord (E.idx i)).source, p ∈ (B.coord none).source ∧
              B.coord (E.idx i) p = F.tube y ∧ B.coord none p = y) :
    TemporaryCharts I := by
  intro a γ T h hT hnot
  obtain ⟨i,hg,hi,hadd⟩ := hext a γ T h hT hnot
  have hn := h.nullArc ht hc
  have hinj := hn.injOn_of_antisymm ha
  have hh (t) (ht' : t ∈ Icc 0 T) := (hn t ht').2 i (hi t ht')
  have hgeo : (A.atlas.chart i).IsGeodesic (A.coord i ∘ e ∘ γ) (Icc 0 T) := by
    intro t ht'
    refine ⟨?_,(hh t ht').2.1⟩
    rw [← A.target]
    exact (A.coord i).map_source (hi t ht')
  obtain ⟨F,hc',hs⟩ := FermiJet.exists_of_geodesic hg hT (fun t hu => (hh t hu).1)
    hgeo (hh 0 ⟨le_rfl,hT.le⟩).2.2.2.ne_zero
  have hj : InjOn F.c (Icc 0 T) := by
    intro s hs' t ht' he
    rw [hc' hs',hc' ht'] at he
    exact hinj hs' ht' (e.injective ((A.coord i).injOn (hi _ hs') (hi _ ht') he))
  obtain ⟨P⟩ := F.exists_tube hs hj
  obtain ⟨B,E,ht',hc'',hr⟩ := hadd F hc' P
  refine ⟨_,B,⟨E⟩,ht',hc'',fun hγ => ?_⟩
  refine HasTube.adapted (A := B) (δ := γ) (e := e) ?_ hT hγ
  refine ⟨E.idx i,none,?_⟩
  rw [E.metric i]
  refine ⟨F,P,?_,hr⟩
  rw [E.coord i]
  exact fun t hu => ⟨hi _ hu,(hc' hu).symm⟩

private theorem transfer_bound (hr : TemporaryCharts I) (hL : L.RegularThree)
    (hn : (A.pullback e).NullConvergence)
    (θ : S × Bool → ℝ) (hθ : θ = I.expansion) (hneg : ∀ a, θ a < 0)
    (comparison : ∀ {κ : Type u} {B : SplitAtlas X κ} {D : Surface B S}
      (J : D.InitialNormals) {a γ T}, B.TimelikeLines →
      B.ContinuousTimeCoframe → B.NullConvergence →
      D.RegularThree → J.data.Segment a γ T → 0 < T →
      γ T ∉ B.future (range D.embed) → B.Adapted γ T →
      θ a = J.expansion a → θ a < 0 → T ≤ -2 / θ a) :
    I.OutsideBound (fun a => -2 / θ a) := by
  intro a γ T h hT hnot
  obtain ⟨κ,B,⟨E⟩,ht,hc,hb⟩ := hr a γ T h hT hnot
  have hs := E.segment (L := L) (I := I) (a := a) (γ := γ) (T := T) h
  have had := hb (hs.nullArc ht hc)
  exact comparison (B := B.pullback e) (D := E.surface e L) (E.normals e I) (a := a) (γ := γ) (T := T)
    ht hc (E.convergence hn) (E.regular e hL) hs hT
    (E.outside (L := L) (γ := γ) (T := T) hnot) had
    (congrFun (hθ.trans (E.expansion e I).symm) a) (hneg a)

theorem outsideBound_direct (hr : TemporaryCharts I) (hL : L.RegularThree)
    (hn : (A.pullback e).NullConvergence)
    (θ : S × Bool → ℝ) (hθ : θ = I.expansion) (hneg : ∀ a, θ a < 0) : I.OutsideBound (fun a => -2 / θ a) := by
  refine transfer_bound I hr hL hn θ hθ hneg ?_
  intro κ B D J a γ T ht hc hn hd hs hT hnot had he hneg'
  obtain ⟨F⟩ := J.fermi_of_adapted hd hs hT.le had
  exact J.generator_bound_of_fermi ht hc hn hs hT he hneg' hnot F

theorem outsideBound_optical (hr : TemporaryCharts I) (hL : L.RegularThree)
    (hn : (A.pullback e).NullConvergence)
    (θ : S × Bool → ℝ) (hθ : θ = I.expansion) (hneg : ∀ a, θ a < 0) : I.OutsideBound (fun a => -2 / θ a) := by
  refine transfer_bound I hr hL hn θ hθ hneg ?_
  intro κ B D J a γ T ht hc hn hd hs hT hnot had he hneg'
  obtain ⟨F,R,hR,htr,hb⟩ := J.vectorBoundary_of_adapted hd hs hT.le had
  have hidx := F.nonnegative_screen_index ht hc hT hs hnot hb
  exact time_le_of_screenIndex F.tidal_on hT hR hidx (htr.trans he.symm) hneg' (F.trace_nonneg hs hT hn)

end PseudoRiemannian.Penrose.SpacetimeAtlas
