import PseudoRiemannian.Matter.EnergyConditions.PenroseLocalComparison
import PseudoRiemannian.Matter.EnergyConditions.PenroseLocalRegular
import PseudoRiemannian.Matter.EnergyConditions.PenroseLocalMetric
import PseudoRiemannian.Matter.EnergyConditions.PenroseLocalLines
import PseudoRiemannian.Matter.EnergyConditions.PenroseLocalTime
import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicCurveSection

/-!
# Two Penrose comparisons from local metric regularity

Construct a separate comparison atlas for each injective affine null arc.
A temporary chart contains the entire axis. The original atlas needs only
a pointwise cover by C⁴ metric charts and the smooth cover for the flow.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology FermiJet
open scoped ContDiff Matrix Manifold

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A : SpacetimeAtlas M ι}

variable {X : Type*} [TopologicalSpace X] {d : (ℝ × X) ≃ₜ M}

namespace RegularChart

variable (D : A.RegularChart) (H : D.ChartMetric) (K : D.ChartTime H)

theorem adjoin_spliced {γ : ℝ → M} {T : ℝ} (h : A.SplicedTube γ T D.e) :
    (D.adjoin H K).SplicedTube γ T D.e := by
  refine ⟨h.1,fun t ht => ?_⟩
  filter_upwards [h.2 t ht] with u hu
  obtain ⟨hu,i,F,hI,hi,hj⟩ := hu
  exact ⟨hu,some i,F,hI,hi,hj⟩

theorem adjoin_adapted {γ : ℝ → ℝ × X} {T : ℝ}
    (h : A.SplicedTube (d ∘ γ) T D.e) (ht : 0 < T)
    (hn : ((D.adjoin H K).pullback d).NullArc γ 0 T) :
    ((D.adjoin H K).pullback d).Adapted γ T := by
  apply (D.adjoin_spliced H K h).adapted ht hn none
  intro y hy
  exact ⟨D.e.map_source hy,D.e.left_inv hy⟩

end RegularChart

/-- Regularity of the metric on a covering family of charts. Other charts
may retain the C² regularity of the ambient metric atlas. -/
def MetricCover (A : SpacetimeAtlas M ι) : Prop :=
  ∀ p : M, ∃ i, (A.atlas.chart i).IsSmooth 4 ∧ p ∈ (A.coord i).source

theorem MetricCover.arcExtensions [T2Space M] (hm : A.MetricCover)
    (hc : A.ContinuousTimeCoframe) (W : A.TimelikeField)
    (ht : (A.pullback d).TimelikeLines) : A.ArcExtensions d := by
  intro γ T hT hn hi
  have hγ := (A.nullArc_iff d γ 0 T).mp hn
  have he : InjOn (d ∘ γ) (Icc 0 T) := fun _ hu _ hv h => hi hu hv (d.injective h)
  obtain ⟨e,hs,hr⟩ := hγ.exists_regular_tube hT he (fun t _ => hm _)
  obtain ⟨D,hD⟩ := hs.regularChart hr
  obtain ⟨H⟩ := D.exists_chartMetric
  obtain ⟨K⟩ := D.exists_chartTime H W
  exact ⟨D.adjoin H K,⟨D.inclusion H K⟩,D.timelikeLines H K ht,
    D.continuousTime H K hc,D.adjoin_adapted H K hD hT⟩

namespace CauchyData

variable [T2Space M] {C : Set M} (G : A.CauchyData C)
  [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] [SecondCountableTopology M]
  [NoncompactSpace C] [PreconnectedSpace M] {S : Type*} [TopologicalSpace S]
  [Nonempty S] [CompactSpace S] {L : A.EventSurface S}

include G in
theorem penrose_local_direct (hs : A.SmoothCover) (hm : A.MetricCover)
    (h : L.Trapped) : L.BoundedIncompleteness :=
  G.using_arc_extensions hs (fun W _ ht => hm.arcExtensions G.continuousTime W ht) h
    (fun d N => outsideBound_direct (N.pull d))

include G in
theorem penrose_local_optical (hs : A.SmoothCover) (hm : A.MetricCover)
    (h : L.Trapped) : L.BoundedIncompleteness :=
  G.using_arc_extensions hs (fun W _ ht => hm.arcExtensions G.continuousTime W ht) h
    (fun d N => outsideBound_optical (N.pull d))

end CauchyData

/-- Both causal assumptions can use finite piecewise C¹ future causal
curves. The supplied Cauchy set has no separate achronality premise. -/
theorem penrose_curves_direct {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] [SecondCountableTopology M]
    [PreconnectedSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)
    {C : Set M} [NoncompactSpace C] {S : Type*} [TopologicalSpace S]
    [Nonempty S] [CompactSpace S] (L : A.EventSurface S)
    (hs : A.SmoothCover) (hm : A.MetricCover)
    (ho : A.ConsistentTimeOrientation) (ht : A.ContinuousTimeCoframe)
    (hd : ∀ p q, IsCompact {z | A.CurveReaches p z ∧ A.CurveReaches z q})
    (ha : ∀ p q, A.CurveReaches p q → A.CurveReaches q p → p = q)
    (hC : CauchySection A.Before C)
    (hn : ∀ i, ∀ y ∈ (A.atlas.chart i).domain,
      (A.atlas.chart i).SatisfiesNEC (A.atlas.chart i).einstein y)
    (h : L.Trapped) : L.BoundedIncompleteness :=
  (CauchyData.of_curve_section hs ho ht hd ha hC hn).penrose_local_direct hs hm h

/-- Both causal assumptions can use finite piecewise C¹ future causal
curves. The supplied Cauchy set has no separate achronality premise. -/
theorem penrose_curves_optical {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] [SecondCountableTopology M]
    [PreconnectedSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)
    {C : Set M} [NoncompactSpace C] {S : Type*} [TopologicalSpace S]
    [Nonempty S] [CompactSpace S] (L : A.EventSurface S)
    (hs : A.SmoothCover) (hm : A.MetricCover)
    (ho : A.ConsistentTimeOrientation) (ht : A.ContinuousTimeCoframe)
    (hd : ∀ p q, IsCompact {z | A.CurveReaches p z ∧ A.CurveReaches z q})
    (ha : ∀ p q, A.CurveReaches p q → A.CurveReaches q p → p = q)
    (hC : CauchySection A.Before C)
    (hn : ∀ i, ∀ y ∈ (A.atlas.chart i).domain,
      (A.atlas.chart i).SatisfiesNEC (A.atlas.chart i).einstein y)
    (h : L.Trapped) : L.BoundedIncompleteness :=
  (CauchyData.of_curve_section hs ho ht hd ha hC hn).penrose_local_optical hs hm h

end PseudoRiemannian.Penrose.SpacetimeAtlas
