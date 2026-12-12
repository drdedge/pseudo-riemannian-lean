import PseudoRiemannian.Matter.EnergyConditions.PenroseNextLocalLabels
import PseudoRiemannian.Matter.EnergyConditions.PenroseSpacetime

/-!
# Trapped-surface data before splitting the spacetime

The initial vector fields are expressed in the coordinates of each patch.
Only the map to the event space is pulled back by the splitting. Its chart
representatives, tangents and expansions are unchanged, even if the
splitting is merely a homeomorphism.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter
open scoped Topology ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*}
  {X : Type*} [TopologicalSpace X] {S : Type*} [TopologicalSpace S]
  (A : SpacetimeAtlas M ι)

/-- The current single-chart regularity hypothesis on achronal null segments.
The coordinate family must also realize regular reparametrizations there. -/
def RegularArcCharts : Prop :=
  ∀ γ T, 0 < T → A.NullArc γ 0 T →
    (∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, ¬ A.Before (γ u) (γ v)) →
    ∃ i, (∀ (e : OpenPartialHomeomorph V V) (h : MetricField 4)
      (τ : ChartTransition h (A.atlas.chart i)), τ.toFun = ⇑e → τ.overlap = e.source →
      h.domain = e.source → ContDiffOn ℝ 3 e.symm e.target →
      ∃ j, (∀ y ∈ e.source, (A.atlas.chart j).val y = h.val y) ∧
        ∀ p ∈ (A.coord i).source, A.coord i p ∈ e.target →
        p ∈ (A.coord j).source ∧ A.coord j p = e.symm (A.coord i p)) ∧
      (A.atlas.chart i).IsSmooth 4 ∧ ∀ t ∈ Icc 0 T, γ t ∈ (A.coord i).source

theorem regularArcCharts_pullback (hr : A.RegularArcCharts) (e : (ℝ × X) ≃ₜ M) :
    (A.pullback e).RegularArcCharts := by
  intro γ T hT hn ha
  obtain ⟨i,hi,hg,hc⟩ := hr (e ∘ γ) T hT ((A.nullArc_iff e γ 0 T).mp hn)
    (fun u hu v hv h => ha u hu v hv ((A.chronological_iff e _ _).mpr h))
  refine ⟨i,?_,hg,hc⟩
  intro f g τ hf ho hd hs
  obtain ⟨j,hj,hp⟩ := hi f g τ hf ho hd hs
  exact ⟨j,hj,fun p => hp (e p)⟩

/-- Surface in event coordinates with an orthonormal parameter basis at
each centre. The full patch is C² and its germ at the centre is C³. -/
structure EventSurface (S : Type*) [TopologicalSpace S] where
  embed : S → M
  embedding : Topology.IsEmbedding embed
  index : S → ι
  patch : S → OpenPartialHomeomorph S B
  centre : ∀ s, s ∈ (patch s).source
  inside : ∀ s, MapsTo embed (patch s).source (A.coord (index s)).source
  regular : ∀ s, ContDiffOn ℝ 2 (A.coord (index s) ∘ embed ∘ (patch s).symm) (patch s).target
  regularThree : ∀ s, ContDiffAt ℝ 3 (A.coord (index s) ∘ embed ∘ (patch s).symm) (patch s s)
  orthonormal : ∀ s,
    let v := fun i : Fin 2 =>
      fderiv ℝ (A.coord (index s) ∘ embed ∘ (patch s).symm) (patch s s) (Pi.single i 1)
    ∀ i j, (A.atlas.chart (index s)).inner (A.coord (index s) (embed s)) (v i) (v j) =
      if i = j then 1 else 0

namespace EventSurface

variable {A} (L : A.EventSurface S) (e : (ℝ × X) ≃ₜ M)

private theorem coord_eq (s y : S) :
    (A.pullback e).coord (L.index s) ((e.symm ∘ L.embed) y) =
      A.coord (L.index s) (L.embed y) :=
  congrArg (A.coord (L.index s)) (e.apply_symm_apply _)

private theorem repr_eq (s : S) :
    (A.pullback e).coord (L.index s) ∘ (e.symm ∘ L.embed) ∘ (L.patch s).symm =
    A.coord (L.index s) ∘ L.embed ∘ (L.patch s).symm :=
  funext fun _ => L.coord_eq e s _

noncomputable def pull : Surface (A.pullback e) S where
  embed := e.symm ∘ L.embed
  embedding := e.symm.isEmbedding.comp L.embedding
  index := L.index
  patch := L.patch
  centre := L.centre
  inside s y hy := by
    change e (e.symm (L.embed y)) ∈ (A.coord (L.index s)).source
    rw [e.apply_symm_apply]
    exact L.inside s hy
  regular s := by rw [L.repr_eq e]; exact L.regular s
  orthonormal s := by rw [L.repr_eq e, L.coord_eq e]; exact L.orthonormal s

theorem pull_regular : (L.pull e).RegularThree := by
  intro s
  rw [show (A.pullback e).coord ((L.pull e).index s) ∘ (L.pull e).embed ∘
    ((L.pull e).patch s).symm = _ from L.repr_eq e s]
  exact L.regularThree s

noncomputable def point (s : S) := A.coord (L.index s) (L.embed s)

noncomputable def tangent (s y : S) (i : Fin 2) : V :=
  fderiv ℝ (A.coord (L.index s) ∘ L.embed ∘ (L.patch s).symm)
    (L.patch s y) (Pi.single i 1)

theorem pull_tangent (s y : S) (i : Fin 2) :
    (L.pull e).tangent s y i = L.tangent s y i :=
  congrArg (fun f : B → V => fderiv ℝ f (L.patch s y) (Pi.single i 1)) (L.repr_eq e s)

/-- Two normal germs at each centre, with no choice of a global ordering. -/
structure NormalGerms where
  field : S → Bool → S → V
  diff : ∀ s b ρ, DifferentiableAt ℝ
    (fun u => field s b ((L.patch s).symm u) ρ) (L.patch s s)
  null : ∀ s b y, y ∈ (L.patch s).source →
    (A.atlas.chart (L.index s)).IsNull (A.coord (L.index s) (L.embed y)) (field s b y)
  future : ∀ s b, (A.coframe (L.index s)).IsFutureDirected (L.point s) (field s b s)
  nonzero : ∀ s b, field s b s ≠ 0
  transverse : ∀ s b, (A.atlas.chart (L.index s)).inner (L.point s)
    (field s b s) (field s (!b) s) < 0
  normal : ∀ s b y, y ∈ (L.patch s).source → ∀ i,
    (A.atlas.chart (L.index s)).inner (A.coord (L.index s) (L.embed y))
      (field s b y) (L.tangent s y i) = 0

namespace NormalGerms

variable {L} (N : L.NormalGerms)

noncomputable def pull : (L.pull e).InitialNormals where
  field := N.field
  diff := N.diff
  null s b y hy := by
    change (A.atlas.chart (L.index s)).IsNull
      ((A.pullback e).coord (L.index s) ((e.symm ∘ L.embed) y)) _
    rw [L.coord_eq e]
    exact N.null s b y hy
  future s b := by
    rw [show (L.pull e).point s = L.point s from L.coord_eq e s s]
    exact N.future s b
  nonzero := N.nonzero
  transverse s b := by
    rw [show (L.pull e).point s = L.point s from L.coord_eq e s s]
    exact N.transverse s b
  normal s b y hy i := by
    change (A.atlas.chart (L.index s)).inner
      ((A.pullback e).coord (L.index s) ((e.symm ∘ L.embed) y)) _ ((L.pull e).tangent s y i) = 0
    rw [L.coord_eq e, L.pull_tangent e]
    exact N.normal s b y hy i

noncomputable def along (a : S × Bool) (i : Fin 2) (ρ : Fin 4) : ℝ :=
  partialDeriv i (fun u => N.field a.1 a.2 ((L.patch a.1).symm u) ρ) (L.patch a.1 a.1) +
    ∑ μ : Fin 4, L.tangent a.1 a.1 i μ *
      ∑ σ : Fin 4, (A.atlas.chart (L.index a.1)).christoffel ρ μ σ (L.point a.1) *
        N.field a.1 a.2 a.1 σ

noncomputable def expansion (a : S × Bool) : ℝ :=
  ∑ i : Fin 2, (A.atlas.chart (L.index a.1)).inner (L.point a.1)
    (N.along a i) (L.tangent a.1 a.1 i)

theorem pull_expansion : (N.pull e).expansion = N.expansion := by
  funext a
  have hp : (L.pull e).point a.1 = L.point a.1 := L.coord_eq e _ _
  have ha (i : Fin 2) : (N.pull e).along a i = N.along a i := by
    funext ρ
    unfold Surface.InitialNormals.along
    simp only [L.pull_tangent e, hp]
    rfl
  unfold Surface.InitialNormals.expansion
  simp only [L.pull_tangent e, hp, ha]
  rfl

/-- The velocity in every destination chart and the trace vary continuously
in a local ordering. No reference to the splitting occurs in this condition. -/
def LocalPairs : Prop :=
  ∀ s : S, ∃ U : Set S, U ∈ 𝓝 s ∧ IsCompact U ∧ ∃ σ : U → Equiv.Perm Bool,
    (∀ i, ContinuousOn (fun z : U × Bool =>
      fderiv ℝ (A.atlas.transition (L.index z.1.val) i).toFun (L.point z.1.val)
        (N.field z.1.val (σ z.1 z.2) z.1.val))
      {z | L.embed z.1.val ∈ (A.coord i).source}) ∧
    Continuous (fun z : U × Bool => N.expansion (z.1.val,σ z.1 z.2))

theorem pull_pairs (h : N.LocalPairs) :
    (N.pull e).data.LocalPairs (N.pull e).expansion := by
  rw [N.pull_expansion e]
  intro s
  obtain ⟨U,hu,hc,σ,hv,he⟩ := h s
  refine ⟨U,hu,hc,σ,⟨?_,?_⟩,he⟩
  · exact (e.symm.continuous.comp L.embedding.continuous).comp
      (continuous_subtype_val.comp continuous_fst)
  · intro i
    let π : U × Bool → S × Bool := fun z => (z.1.val,σ z.1 z.2)
    let D := (N.pull e).data.reindex π
    have hdom : D.start ⁻¹' ((A.pullback e).coord i).source =
        {z | L.embed z.1.val ∈ (A.coord i).source} := by
      ext z
      change e (e.symm (L.embed z.1.val)) ∈ (A.coord i).source ↔ _
      rw [e.apply_symm_apply]
      rfl
    change ContinuousOn (D.initialVelocity i) _
    rw [hdom]
    refine (hv i).congr ?_
    intro z _
    change fderiv ℝ (A.atlas.transition (L.index z.1.val) i).toFun
      ((A.pullback e).coord (L.index z.1.val) ((e.symm ∘ L.embed) z.1.val)) _ = _
    rw [L.coord_eq e]
    rfl

end NormalGerms
end EventSurface
end PseudoRiemannian.Penrose.SpacetimeAtlas
