import PseudoRiemannian.Matter.EnergyConditions.PenroseLocalData

/-!
# Two estimates with segment-dependent chart extensions

Only the index estimate uses an extension. The compactness and maximal
geodesic arguments take place entirely in the original spacetime atlas.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set
open scoped Manifold ContDiff

universe u

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type u} {A : SpacetimeAtlas M ι}
  {X : Type*} [TopologicalSpace X] {S : Type*} [TopologicalSpace S]

def ArcExtensions (A : SpacetimeAtlas M ι) (d : (ℝ × X) ≃ₜ M) : Prop :=
  ∀ (γ : ℝ → ℝ × X) (T : ℝ), 0 < T → (A.pullback d).NullArc γ 0 T →
    InjOn γ (Icc 0 T) →
    ∃ B : SpacetimeAtlas M (Option ι), Nonempty (A.Inclusion B) ∧
      (B.pullback d).TimelikeLines ∧ (B.pullback d).ContinuousTimeCoframe ∧
      ((B.pullback d).NullArc γ 0 T → (B.pullback d).Adapted γ T)

theorem ArcExtensions.temporary {d : (ℝ × X) ≃ₜ M} (h : A.ArcExtensions d)
    (ht : (A.pullback d).TimelikeLines) (hc : (A.pullback d).ContinuousTimeCoframe)
    (ha : ∀ p q, (A.pullback d).Reaches p q → (A.pullback d).Reaches q p → p = q)
    {L : Surface (A.pullback d) S} (I : L.InitialNormals) : TemporaryCharts I := by
  intro a γ T hseg hT _
  have hn := hseg.nullArc ht hc
  obtain ⟨B,hB⟩ := h γ T hT hn (hn.injOn_of_antisymm ha)
  exact ⟨Option ι,B,hB⟩

namespace CauchyData

variable [T2Space M] {C : Set M} (G : A.CauchyData C)
  [NoncompactSpace C] [PreconnectedSpace M] [Nonempty S] [CompactSpace S]
  {L : A.EventSurface S}

/-- Only the closed causal graph is needed for the generator and lifetime step. -/
theorem finish_estimate_of_closed {φ : Flow ℝ M}
    (hφ : ∀ p r, A.FutureTimelikeAt (fun t => φ t p) r)
    (D : FlowSection φ A.Before C) (hc : (A.pullback D.split).ContinuousTimeCoframe)
    (hclosed : IsClosed {z : (ℝ × C) × (ℝ × C) | (A.pullback D.split).Reaches z.1 z.2})
    (ha : ∀ p q, (A.pullback D.split).Reaches p q → (A.pullback D.split).Reaches q p → p = q)
    (N : L.NormalGerms)
    (θ : S × Bool → ℝ) (hθ : θ = N.expansion) (hpairs : N.LocalPairs)
    (hneg : ∀ a, θ a < 0)
    (hb : (N.pull D.split).OutsideBound (fun a => -2 / θ a)) :
    L.BoundedIncompleteness := by
  let _ : PreconnectedSpace C := D.preconnected
  have ht := A.timelike_lines D hφ
  have H := (A.pullback D.split).causalLaws_of_closed ht hc hclosed
  have hch := SplitAtlas.chronology_of_antisymm ht hc ha
  have hproper := SplitAtlas.proper_of_chronology ht hc hch
    (isCompact_range (L.pull D.split).embedding.continuous) (range_nonempty (L.pull D.split).embed)
  have hp := N.pull_pairs D.split hpairs
  rw [N.pull_expansion, ← hθ] at hp
  have hfin := (N.pull D.split).finite_lifetime_of_localPairs H ht hc hproper θ hp hneg hb
  obtain ⟨a,T,hT,hit⟩ := A.incomplete_from_lifetime D.split (N.pull D.split) hfin
  have he := (congrFun hθ a).trans (N.expansion_eq D.split a)
  refine ⟨a.1,N.field a.1 a.2 a.1,N.futureNormal a,N.nonzero a.1 a.2,θ a,he,hneg a,T,hT,?_⟩
  rw [← D.split.apply_symm_apply (L.embed a.1)]
  exact hit

variable [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] [SecondCountableTopology M]

include G in
theorem using_arc_extensions (hs : A.SmoothCover)
    (hext : ∀ (_W : A.TimelikeField) (d : (ℝ × C) ≃ₜ M),
      (A.pullback d).TimelikeLines → A.ArcExtensions d)
    (h : L.Trapped)
    (estimate : ∀ (d : (ℝ × C) ≃ₜ M) (N : L.NormalGerms),
      TemporaryCharts (N.pull d) → (L.pull d).RegularThree → (A.pullback d).NullConvergence →
      ∀ θ : S × Bool → ℝ, θ = (N.pull d).expansion → (∀ a, θ a < 0) →
      (N.pull d).OutsideBound (fun a => -2 / θ a)) :
    L.BoundedIncompleteness := by
  obtain ⟨W⟩ := A.exists_observer hs G.oriented G.continuousTime
  obtain ⟨N,hN⟩ := L.exists_ordered W
  obtain ⟨φ,hφ⟩ := A.exists_complete_timelike_flow_of_cover hs G.oriented G.continuousTime
  let D := G.sectionOfFlow hφ
  have ht := A.timelike_lines D hφ
  obtain ⟨hc,hn,hd,ha⟩ := G.comparisonInputs D.split
  have htemp := (hext W D.split ht).temporary ht hc ha (N.pull D.split)
  obtain ⟨θ,hθ⟩ : ∃ θ, θ = N.expansion := ⟨_,rfl⟩
  have hneg := h.expansion_neg D.split N θ hθ
  exact finish_estimate_of_closed hφ D hc
    ((A.pullback D.split).closed_reaches_of_diamonds ht hc hd) ha N θ hθ hN.localPairs hneg
    (estimate D.split N htemp (L.pull_regular D.split) hn θ
      (hθ.trans (N.pull_expansion D.split).symm) hneg)

end CauchyData
end PseudoRiemannian.Penrose.SpacetimeAtlas
