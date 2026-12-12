import PseudoRiemannian.Matter.EnergyConditions.PenroseOptical
import PseudoRiemannian.Matter.EnergyConditions.PenroseSplitFlowProper

/-!
# Penrose with chronology and adapted charts only along the relevant normals

A time coordinate increasing on every timelike curve is unnecessary.
Compactness of the initial surface and absence of closed timelike chains
suffice for properness of the chronological future. The adapted coordinates
are needed only on normal segments ending outside this future.
-/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology ContDiff

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S}


namespace SplitAtlas

theorem chronology_of_antisymm (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (ha : ∀ p q, A.Reaches p q → A.Reaches q p → p = q) :
    ∀ p, ¬ Relation.TransGen A.TimelikeStep p p := by
  rintro ⟨t,x⟩ hp
  have hmem : (t,x) ∈ A.future {(t,x)} := ⟨_, rfl, hp⟩
  have ho := (A.isOpen_future ht hc _).mem_nhds hmem
  have hv : Continuous (fun u : ℝ => (u,x)) := continuous_id.prodMk continuous_const
  have hb : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
  have he : ∀ᶠ s in 𝓝 t, (s,x) ∈ A.future {(t,x)} := hv.continuousAt ho
  obtain ⟨s,hs,hm⟩ := (hb.and (he.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨p,hp',hps⟩ := hm
  have he : p = (t,x) := hp'
  subst p
  have heq := ha (s,x) (t,x) (reaches_of_timelike (.single (A.vertical_step ht x hs)))
    (reaches_of_timelike hps)
  exact hs.ne (congrArg Prod.fst heq)

theorem proper_of_chronology (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (hch : ∀ p, ¬ Relation.TransGen A.TimelikeStep p p)
    {D : Set (ℝ × X)} (hd : IsCompact D) (hne : D.Nonempty) :
    A.future D ≠ univ := by
  refine chronological_future_proper _ (fun h k => h.trans k) hch ?_ hd hne
  intro p
  simpa [future] using A.isOpen_future ht hc {p}

end SplitAtlas

namespace Surface.InitialNormals

variable (I : L.InitialNormals)

def NormalCharts : Prop :=
  ∀ a γ T, I.data.Segment a γ T → 0 < T → γ T ∉ A.future (range L.embed) → A.Adapted γ T

theorem normalCharts_of_fermi (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (H : A.CausalLaws) (hf : A.HasNullFermiCharts) : I.NormalCharts := by
  intro a γ T h hT hnot
  have hdir := h.nullArc ht hc
  have h0 : γ 0 ∈ range L.embed := ⟨a.1,h.1.symm⟩
  exact hf γ T hT hdir (SplitAtlas.achronal_of_outside H hdir h0 hnot)

variable [CompactSpace S] [Nonempty S] [T2Space X] [PreconnectedSpace X] [NoncompactSpace X]

theorem penrose_of_chronology
    (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (hch : ∀ p, ¬ Relation.TransGen A.TimelikeStep p p)
    (hd : ∀ p q : ℝ × X, IsCompact {z | A.Reaches p z ∧ A.Reaches z q})
    (hf : I.NormalCharts) (hn : A.NullConvergence) (hL : L.RegularThree)
    (hi : I.data.ContinuousInitial) (θ : S × Bool → ℝ) (hθ : θ = I.expansion)
    (hcont : Continuous θ) (hneg : ∀ a, θ a < 0) : I.FiniteLifetime θ := by
  have H := A.causalLaws_of_diamonds ht hc hd
  have hp := SplitAtlas.proper_of_chronology ht hc hch
    (isCompact_range L.embedding.continuous) (range_nonempty L.embed)
  refine I.finite_lifetime_of_proper H ht hc hp hi θ hcont hneg ?_
  intro a γ T h hT hnot
  obtain ⟨F⟩ := I.fermi_of_adapted hL h hT.le (hf a γ T h hT hnot)
  exact I.generator_bound_of_fermi ht hc hn h hT (congrFun hθ a) (hneg a) hnot F

theorem penrose_optical_of_chronology
    (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (hch : ∀ p, ¬ Relation.TransGen A.TimelikeStep p p)
    (hd : ∀ p q : ℝ × X, IsCompact {z | A.Reaches p z ∧ A.Reaches z q})
    (hf : I.NormalCharts) (hn : A.NullConvergence) (hL : L.RegularThree)
    (hi : I.data.ContinuousInitial) (θ : S × Bool → ℝ) (hθ : θ = I.expansion)
    (hcont : Continuous θ) (hneg : ∀ a, θ a < 0) : I.FiniteLifetime θ := by
  have H := A.causalLaws_of_diamonds ht hc hd
  have hp := SplitAtlas.proper_of_chronology ht hc hch
    (isCompact_range L.embedding.continuous) (range_nonempty L.embed)
  refine I.finite_lifetime_of_proper H ht hc hp hi θ hcont hneg ?_
  intro a γ T h hT hnot
  obtain ⟨F,M,hM,htr,hb⟩ := I.vectorBoundary_of_adapted hL h hT.le (hf a γ T h hT hnot)
  have hidx := F.nonnegative_screen_index ht hc hT h hnot hb
  exact time_le_of_screenIndex F.tidal_on hT hM hidx
    (htr.trans (congrFun hθ a).symm) (hneg a) (F.trace_nonneg h hT hn)

end Surface.InitialNormals
end PseudoRiemannian.Penrose
