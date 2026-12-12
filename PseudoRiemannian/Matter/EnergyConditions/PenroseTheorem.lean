import PseudoRiemannian.Matter.EnergyConditions.PenroseGenerator
import PseudoRiemannian.Matter.EnergyConditions.PenroseDiamonds
import PseudoRiemannian.Matter.EnergyConditions.PenroseAtlasFlowMaximal
import PseudoRiemannian.Matter.EnergyConditions.PenroseFocalComparison
import PseudoRiemannian.Matter.EnergyConditions.PenroseAdaptedSurface
import PseudoRiemannian.Matter.EnergyConditions.PenroseVariationFermi

/-!
# Penrose null incompleteness in a split spacetime with null Fermi charts

The main theorem uses a supplied timelike product presentation and an
atlas containing adapted charts on compact achronal null segments. It does
not construct that presentation from an abstract globally hyperbolic
Lorentzian manifold. The second proof exposes the alternative Jacobi and
vector index hypotheses. Both conclusions exhibit a future-incomplete
null geodesic. No endpoint map, generator theorem or focusing bound is assumed.
-/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S}


/-- No two events on this interval are chronologically related. -/
def SplitAtlas.AchronalArc (A : SplitAtlas X ι) (γ : ℝ → ℝ × X) (T : ℝ) : Prop :=
  ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, ¬ Relation.TransGen A.TimelikeStep (γ u) (γ v)

/-- Coordinate regularity of the spacetime presentation, independent of
any surface or chosen normal field. Only achronal arcs need one adapted chart. -/
def SplitAtlas.HasNullFermiCharts (A : SplitAtlas X ι) : Prop :=
  ∀ γ T, 0 < T → A.NullArc γ 0 T → A.AchronalArc γ T → A.Adapted γ T

theorem SplitAtlas.achronal_of_outside {γ : ℝ → ℝ × X} {T : ℝ} {C : Set (ℝ × X)}
    (H : A.CausalLaws) (ha : A.NullArc γ 0 T) (h0 : γ 0 ∈ C)
    (hnot : γ T ∉ A.future C) : A.AchronalArc γ T := by
  intro u hu v hv huv
  exact hnot ⟨_,h0,H.push_right
    (H.push_left (ha.reaches le_rfl hu.1 hu.2) huv) (ha.reaches hv.1 hv.2 le_rfl)⟩

namespace Surface.InitialNormals

variable (I : L.InitialNormals)

/-- A future-directed maximal affine null geodesic, with a quantitative upper
bound on its positive lifetime and uniqueness on every common prefix. -/
def FiniteLifetime (θ : S × Bool → ℝ) : Prop :=
  ∃ a, ∃ T ∈ Ioc 0 (-2 / θ a), ∃ γ,
    (∀ t ∈ Ico 0 T, I.data.Segment a γ t ∧ A.NullArc γ 0 t) ∧
    (∀ t ≥ T, ∀ η, ¬I.data.Segment a η t) ∧
    ∀ t η, I.data.Segment a η t → ∀ r ∈ Ico 0 T, r ≤ t → γ r = η r

variable [CompactSpace S] [Nonempty S] [T2Space X] [PreconnectedSpace X] [NoncompactSpace X]

theorem finite_lifetime_of_proper (H : A.CausalLaws)
    (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (hpast : A.future (range L.embed) ≠ univ)
    (hi : I.data.ContinuousInitial) (θ : S × Bool → ℝ) (hcont : Continuous θ)
    (hneg : ∀ a, θ a < 0) (hb : I.OutsideBound (fun a => -2 / θ a)) : I.FiniteLifetime θ := by
  have hp (a) : 0 < -2 / θ a := div_pos_of_neg_of_neg (by norm_num) (hneg a)
  have hbc : Continuous (fun a => -2 / θ a) := continuous_const.div hcont
    (fun a => (hneg a).ne)
  obtain ⟨a,ha⟩ := I.missing_segment_of_proper H ht hc hpast hi _ hp hbc hb
  obtain ⟨T,hT,γ,hγ,hno,huniq⟩ := I.data.maximal_ray a (hp a) ha
  exact ⟨a,T,hT,γ,fun t h => ⟨hγ t h,(hγ t h).nullArc ht hc⟩,hno,huniq⟩

theorem finite_lifetime_of_bound (H : A.CausalLaws)
    (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe) (htime : A.Temporal)
    (hi : I.data.ContinuousInitial) (θ : S × Bool → ℝ) (hcont : Continuous θ)
    (hneg : ∀ a, θ a < 0) (hb : I.OutsideBound (fun a => -2 / θ a)) : I.FiniteLifetime θ := by
  exact I.finite_lifetime_of_proper H ht hc
    (A.future_proper htime (isCompact_range L.embedding.continuous) (range_nonempty L.embed))
    hi θ hcont hneg hb

/-- **Penrose theorem for an atlas with null Fermi charts.**
A nonempty compact embedded C³ spacelike surface with a continuous pair of
future normal data and strictly negative continuous expansions forces a
future-incomplete null geodesic. The product splitting, compact causal
diamonds and adapted chart property are hypotheses on the spacetime. -/
theorem penrose_of_null_fermi_charts
    (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe) (htime : A.Temporal)
    (hd : ∀ p q : ℝ × X, IsCompact {z | A.Reaches p z ∧ A.Reaches z q})
    (hf : A.HasNullFermiCharts) (hn : A.NullConvergence) (hL : L.RegularThree)
    (hi : I.data.ContinuousInitial) (θ : S × Bool → ℝ) (hθ : θ = I.expansion)
    (hcont : Continuous θ) (hneg : ∀ a, θ a < 0) : I.FiniteLifetime θ := by
  have H := A.causalLaws_of_diamonds ht hc hd
  refine I.finite_lifetime_of_bound H ht hc htime hi θ hcont hneg ?_
  intro a γ T h hT hnot
  have hdir := h.nullArc ht hc
  have h0 : γ 0 ∈ range L.embed := ⟨a.1,h.1.symm⟩
  have had := hf γ T hT hdir (SplitAtlas.achronal_of_outside H hdir h0 hnot)
  obtain ⟨F⟩ := I.fermi_of_adapted hL h hT.le had
  exact I.generator_bound_of_fermi ht hc hn h hT (congrFun hθ a) (hneg a) hnot F

/-- Alternative optical comparison. On each competing null segment,
compatible Jacobi variations and nonnegative one-corner vector index
replace the Fermi chart condition. Nonfocality is derived. -/
theorem penrose_of_screen_index
    (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe) (htime : A.Temporal)
    (hd : ∀ p q : ℝ × X, IsCompact {z | A.Reaches p z ∧ A.Reaches z q})
    (hn : A.NullConvergence) (hi : I.data.ContinuousInitial)
    (θ : S × Bool → ℝ) (hθ : θ = I.expansion) (hcont : Continuous θ)
    (hneg : ∀ a, θ a < 0)
    (hv : ∀ a γ T, I.data.Segment a γ T → 0 < T → γ T ∉ A.future (range L.embed) →
      A.HasScreenIndexVariation γ T (I.expansion a)) : I.FiniteLifetime θ := by
  refine I.finite_lifetime_of_bound (A.causalLaws_of_diamonds ht hc hd)
    ht hc htime hi θ hcont hneg ?_
  intro a γ T h hT hnot
  refine generator_bound_of_index hn h hT.le (hneg a) ?_
  rw [hθ]
  exact h.nonnegativeIndex_of_screenIndex hT.le (hv a γ T h hT hnot)

end Surface.InitialNormals
end PseudoRiemannian.Penrose
