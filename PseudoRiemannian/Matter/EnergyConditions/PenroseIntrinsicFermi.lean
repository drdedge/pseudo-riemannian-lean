import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicSpliceSingle

/-! # Comparison charts from a realized tube built in one or more patches -/

namespace PseudoRiemannian.Penrose

open Set Filter Topology FermiJet
open scoped ContDiff Matrix Manifold

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*}
  {X : Type*} [TopologicalSpace X] {S : Type*} [TopologicalSpace S]

namespace SpacetimeAtlas

variable {A : SpacetimeAtlas M ι}

/-- The local jets may lie in different charts. The final coordinate map
must be realized by one chart of the spacetime atlas. -/
def RealizedTube (A : SpacetimeAtlas M ι) (γ : ℝ → M) (T : ℝ) : Prop :=
  ∃ e, A.SplicedTube γ T e ∧
    ∃ j, ∀ y ∈ e.source, e y ∈ (A.coord j).source ∧ A.coord j (e y) = y

theorem RealizedTube.adapted {d : (ℝ × X) ≃ₜ M} {δ : ℝ → ℝ × X} {T : ℝ}
    (hs : A.RealizedTube (d ∘ δ) T) (hT : 0 < T) (h : (A.pullback d).NullArc δ 0 T) :
    (A.pullback d).Adapted δ T := by
  obtain ⟨e,he,j,hj⟩ := hs
  exact he.adapted hT h j hj

namespace EventSurface.NormalGerms

variable {L : A.EventSurface S} (N : L.NormalGerms)

/-- Only normal arcs ending outside the chronological future are tested.
The chart indices and the tube may depend on the arc and its duration. -/
def NormalTubes : Prop :=
  ∀ (a : S × Bool) (γ : ℝ → M) (T : ℝ), 0 < T → A.NullArc γ 0 T →
    γ 0 = L.embed a.1 → HasDerivAt (A.coord (L.index a.1) ∘ γ) (N.field a.1 a.2 a.1) 0 →
    γ T ∉ A.future (range L.embed) → InjOn γ (Icc 0 T) →
    (∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, ¬ A.Before (γ u) (γ v)) → A.RealizedTube γ T

theorem normalTubes_of_regular (hr : A.RegularArcCharts) : N.NormalTubes :=
  fun _ _ _ hT h _ _ _ hi ha => (hr.hasTube hT h ha hi).spliced

theorem normalCharts_of_tubes (hr : N.NormalTubes) (e : (ℝ × X) ≃ₜ M)
    (ht : (A.pullback e).TimelikeLines) (hc : (A.pullback e).ContinuousTimeCoframe)
    (H : (A.pullback e).CausalLaws)
    (ha : ∀ p q, (A.pullback e).Reaches p q → (A.pullback e).Reaches q p → p = q) :
    (N.pull e).NormalCharts := by
  intro a γ T h hT hnot
  have hn := h.nullArc ht hc
  have h0 : γ 0 ∈ range (L.pull e).embed := ⟨a.1,h.1.symm⟩
  have hac := SplitAtlas.achronal_of_outside H hn h0 hnot
  have hstart : γ 0 = e.symm (L.embed a.1) := h.1
  refine RealizedTube.adapted (hr a (e ∘ γ) T hT ((A.nullArc_iff e γ 0 T).mp hn)
    ((congrArg e hstart).trans (e.apply_symm_apply _)) h.2.1 ?_ ?_ ?_) hT hn
  · rintro ⟨p,⟨s,rfl⟩,hp⟩
    apply hnot
    refine ⟨e.symm (L.embed s),⟨s,rfl⟩,(A.chronological_iff e _ _).mpr ?_⟩
    rw [e.apply_symm_apply]
    exact hp
  · exact fun _ hx _ hy he => hn.injOn_of_antisymm ha hx hy (e.injective he)
  · exact fun u hu v hv hb => hac u hu v hv ((A.chronological_iff e _ _).mpr hb)

end EventSurface.NormalGerms

namespace CauchyData

variable [T2Space M] {C : Set M} (G : A.CauchyData C)
  [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] [SecondCountableTopology M]
  [NoncompactSpace C] [PreconnectedSpace M] [Nonempty S] [CompactSpace S]

include G in
theorem penrose_direct_of_tubes (hchart : A.SmoothCover)
    {L : A.EventSurface S} (N : L.NormalGerms) (hr : N.NormalTubes)
    (hpairs : N.LocalPairs) (θ : S × Bool → ℝ) (hθ : θ = N.expansion)
    (hneg : ∀ a, θ a < 0) :
    ∃ a, ∃ T ∈ Ioc 0 (-2 / θ a), A.IncompleteFrom (L.embed a.1)
      (L.index a.1) (N.field a.1 a.2 a.1) T := by
  obtain ⟨φ,hφ⟩ := A.exists_complete_timelike_flow_of_cover hchart G.oriented G.continuousTime
  let D := G.sectionOfFlow hφ
  have ht := A.timelike_lines D hφ
  obtain ⟨hc,_,hd,ha⟩ := G.comparisonInputs D.split
  have hn := N.normalCharts_of_tubes hr D.split ht hc
    ((A.pullback D.split).causalLaws_of_diamonds ht hc hd) ha
  have hp := N.pull_pairs D.split hpairs
  rw [N.pull_expansion, ← hθ] at hp
  obtain ⟨a,T,hT,hit⟩ := G.incomplete_direct hφ D (N.pull D.split) (L.pull_regular D.split)
    hn θ (hθ.trans (N.pull_expansion D.split).symm) hp hneg
  refine ⟨a,T,hT,?_⟩
  rw [← D.split.apply_symm_apply (L.embed a.1)]
  exact hit

include G in
theorem penrose_optical_of_tubes (hchart : A.SmoothCover)
    {L : A.EventSurface S} (N : L.NormalGerms) (hr : N.NormalTubes)
    (hpairs : N.LocalPairs) (θ : S × Bool → ℝ) (hθ : θ = N.expansion)
    (hneg : ∀ a, θ a < 0) :
    ∃ a, ∃ T ∈ Ioc 0 (-2 / θ a), A.IncompleteFrom (L.embed a.1)
      (L.index a.1) (N.field a.1 a.2 a.1) T := by
  obtain ⟨φ,hφ⟩ := A.exists_complete_timelike_flow_of_cover hchart G.oriented G.continuousTime
  let D := G.sectionOfFlow hφ
  have ht := A.timelike_lines D hφ
  obtain ⟨hc,_,hd,ha⟩ := G.comparisonInputs D.split
  have hn := N.normalCharts_of_tubes hr D.split ht hc
    ((A.pullback D.split).causalLaws_of_diamonds ht hc hd) ha
  have hp := N.pull_pairs D.split hpairs
  rw [N.pull_expansion, ← hθ] at hp
  obtain ⟨a,T,hT,hit⟩ := G.incomplete_optical hφ D (N.pull D.split) (L.pull_regular D.split)
    hn θ (hθ.trans (N.pull_expansion D.split).symm) hp hneg
  refine ⟨a,T,hT,?_⟩
  rw [← D.split.apply_symm_apply (L.embed a.1)]
  exact hit

end CauchyData
end SpacetimeAtlas
end PseudoRiemannian.Penrose
