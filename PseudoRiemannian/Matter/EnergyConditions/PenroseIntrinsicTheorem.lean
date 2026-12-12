import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicSection
import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicLocalPairs
import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicPairExistence
import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicPairTrapped
import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicObserver
import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicFermi

/-!
# Two comparisons from an event-space trapped surface

The observer, ordered normal germs and local continuity data are constructed
internally. Both the hypothesis on competing segments and the conclusion use
ordinary initial vectors at points of the surface, with no label space.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Function
open scoped Manifold ContDiff

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*}
  {A : SpacetimeAtlas M ι} {S : Type*} [TopologicalSpace S]

namespace EventSurface

variable (L : A.EventSurface S)

def FutureNormal (s : S) (v : V) : Prop :=
  (A.atlas.chart (L.index s)).IsNull (L.point s) v ∧
  (A.coframe (L.index s)).IsFutureDirected (L.point s) v ∧
  ∀ i, (A.atlas.chart (L.index s)).inner (L.point s) v (L.tangent s s i) = 0

/-- Only test injective achronal arcs starting normally that have not
entered the chronological future of the surface at the final time. -/
def TubeCondition : Prop :=
  ∀ s v, L.FutureNormal s v →
    ∀ (γ : ℝ → M) (T : ℝ), 0 < T → A.NullArc γ 0 T →
    γ 0 = L.embed s → HasDerivAt (A.coord (L.index s) ∘ γ) v 0 →
    γ T ∉ A.future (range L.embed) → InjOn γ (Icc 0 T) →
    (∀ u ∈ Icc 0 T, ∀ w ∈ Icc 0 T, ¬ A.Before (γ u) (γ w)) → A.RealizedTube γ T

theorem tubeCondition_of_regular (hr : A.RegularArcCharts) : L.TubeCondition :=
  fun _ _ _ _ _ hT hn _ _ _ hi ha => (hr.hasTube hT hn ha hi).spliced

/-- A specific future null normal with a bounded positive affine lifetime. -/
def BoundedIncompleteness : Prop :=
  ∃ s v, L.FutureNormal s v ∧ v ≠ 0 ∧
    ∃ θ : ℝ, θ = L.expansionIn s v ∧ θ < 0 ∧
    ∃ T ∈ Ioc 0 (-2 / θ), A.IncompleteFrom (L.embed s) (L.index s) v T

variable {L} (N : L.NormalGerms)

theorem NormalGerms.futureNormal (a : S × Bool) : L.FutureNormal a.1 (N.field a.1 a.2 a.1) := by
  have hf := N.future a.1 a.2
  unfold FutureNormal EventSurface.point
  unfold EventSurface.point at hf
  exact ⟨N.null a.1 a.2 a.1 (L.centre a.1), hf, N.normal a.1 a.2 a.1 (L.centre a.1)⟩

theorem NormalGerms.normalTubes (h : L.TubeCondition) : N.NormalTubes :=
  fun a => h _ _ (N.futureNormal a)

end EventSurface

namespace CauchyData

variable [T2Space M] {C : Set M} (G : A.CauchyData C)
  [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] [SecondCountableTopology M]
  {L : A.EventSurface S}

/-- The once-only crossing property forces achronality. Thus a separate
proof of achronality is unnecessary in either comparison. -/
theorem of_section (hc : A.SmoothCover) (ho : A.ConsistentTimeOrientation)
    (ht : A.ContinuousTimeCoframe)
    (hd : ∀ p q, IsCompact {z | A.Reaches p z ∧ A.Reaches z q})
    (ha : ∀ p q, A.Reaches p q → A.Reaches q p → p = q)
    (hs : CauchySection A.Before C)
    (hn : ∀ i, ∀ y ∈ (A.atlas.chart i).domain,
      (A.atlas.chart i).SatisfiesNEC (A.atlas.chart i).einstein y) : A.CauchyData C :=
  ⟨ho,ht,hd,ha,A.achronal_of_cauchy hc ho ht ha hs,hs,hn⟩

variable [CompactSpace S]

include G in
private theorem intrinsic_comparison (hc : A.SmoothCover)
    (hr : L.TubeCondition) (h : L.Trapped)
    (compare : ∀ N : L.NormalGerms, N.NormalTubes → N.LocalPairs →
      ∀ θ : S × Bool → ℝ, θ = N.expansion → (∀ a, θ a < 0) →
      ∃ a, ∃ T ∈ Ioc 0 (-2 / θ a), A.IncompleteFrom (L.embed a.1)
        (L.index a.1) (N.field a.1 a.2 a.1) T) :
    L.BoundedIncompleteness := by
  obtain ⟨W⟩ := A.exists_observer hc G.oriented G.continuousTime
  obtain ⟨N,hN⟩ := L.exists_ordered W
  obtain ⟨_,_,_,⟨e⟩⟩ := G.exists_splitting hc
  obtain ⟨θ,hθ⟩ : ∃ θ, θ = N.expansion := ⟨_,rfl⟩
  have hn : ∀ a, θ a < 0 := h.expansion_neg e N θ hθ
  obtain ⟨a,T,hT,hinc⟩ := compare N (N.normalTubes hr) hN.localPairs θ hθ hn
  have he := (congrFun hθ a).trans (N.expansion_eq e a)
  exact ⟨a.1,N.field a.1 a.2 a.1,N.futureNormal a,N.nonzero a.1 a.2,θ a,he,hn a,T,hT,hinc⟩

variable [NoncompactSpace C] [PreconnectedSpace M] [Nonempty S]

include G in
theorem penrose_intrinsic_direct (hc : A.SmoothCover) (hr : L.TubeCondition)
    (h : L.Trapped) : L.BoundedIncompleteness :=
  G.intrinsic_comparison hc hr h (fun N => G.penrose_direct_of_tubes hc N)

include G in
theorem penrose_intrinsic_optical (hc : A.SmoothCover) (hr : L.TubeCondition)
    (h : L.Trapped) : L.BoundedIncompleteness :=
  G.intrinsic_comparison hc hr h (fun N => G.penrose_optical_of_tubes hc N)

end CauchyData
end PseudoRiemannian.Penrose.SpacetimeAtlas
