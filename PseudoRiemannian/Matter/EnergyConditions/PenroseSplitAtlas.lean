import PseudoRiemannian.Matter.EnergyConditions.PenroseSplitFlow
import PseudoRiemannian.Matter.EnergyConditions.PenroseSplitFlowProper
import PseudoRiemannian.Matter.EnergyConditions.PenroseOrder
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Transport of a Lorentzian metric atlas to a flow splitting

The spatial section need not carry separate differentiable data. Charts
on the product come directly from the ambient spacetime. In these charts
the coordinate representatives of corresponding curves are identical, so
their affine parameters, derivatives and cone tests are unchanged.
-/

namespace PseudoRiemannian.Penrose

open Set
open scoped ContDiff

local notation "V" => (Fin 4 → ℝ)

/-- A covering metric atlas on a spacetime whose underlying type is arbitrary. -/
structure SpacetimeAtlas (M : Type*) [TopologicalSpace M] (ι : Type*) where
  atlas : MetricAtlas ι 4
  coord : ι → OpenPartialHomeomorph M V
  cover : ∀ p, ∃ i, p ∈ (coord i).source
  target : ∀ i, (coord i).target = (atlas.chart i).domain
  overlap : ∀ i j p, p ∈ (coord i).source → p ∈ (coord j).source →
    coord i p ∈ (atlas.transition i j).overlap
  change : ∀ i j p, p ∈ (coord i).source → p ∈ (coord j).source →
    (atlas.transition i j).toFun (coord i p) = coord j p
  coframe : ∀ i, OrthonormalCoframe 3 (atlas.chart i) (-1)

namespace SpacetimeAtlas

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)
  {X : Type*} [TopologicalSpace X] (e : (ℝ × X) ≃ₜ M)

/-- Pull back the chart domains and keep all metric and transition data. -/
noncomputable def pullback : SplitAtlas X ι where
  atlas := A.atlas
  coord i := e.transOpenPartialHomeomorph (A.coord i)
  cover p := A.cover (e p)
  target := A.target
  overlap i j p := A.overlap i j (e p)
  change i j p := A.change i j (e p)
  coframe := A.coframe

def FutureTimelikeAt (γ : ℝ → M) (t : ℝ) : Prop :=
  ContinuousAt γ t ∧ ∀ i, γ t ∈ (A.coord i).source →
    let c := A.coord i ∘ γ
    ContDiffAt ℝ 1 c t ∧ (A.atlas.chart i).IsTimelike (c t) (deriv c t) ∧
      (A.coframe i).IsFutureDirected (c t) (deriv c t)

def TimelikeStep (p q : M) : Prop :=
  ∃ (γ : ℝ → M) (u v : ℝ), u < v ∧ γ u = p ∧ γ v = q ∧
    ∀ t ∈ Icc u v, A.FutureTimelikeAt γ t

def NullArc (γ : ℝ → M) (u v : ℝ) : Prop :=
  ∀ t ∈ Icc u v, ContinuousAt γ t ∧ ∀ i, γ t ∈ (A.coord i).source →
    let c := A.coord i ∘ γ
    ContDiffAt ℝ 2 c t ∧ (A.atlas.chart i).IsGeodesicAt c t ∧
      (A.atlas.chart i).IsNull (c t) (deriv c t) ∧
      (A.coframe i).IsFutureDirected (c t) (deriv c t)

def CausalLeg (p q : M) : Prop :=
  A.TimelikeStep p q ∨ ∃ γ u v, u < v ∧ γ u = p ∧ γ v = q ∧ A.NullArc γ u v

def Reaches : M → M → Prop := Relation.ReflTransGen A.CausalLeg

private theorem continuous_curve_iff (γ : ℝ → ℝ × X) (t : ℝ) :
    ContinuousAt γ t ↔ ContinuousAt (e ∘ γ) t := by
  refine ⟨fun h => e.continuous.continuousAt.comp h, fun h => ?_⟩
  have he : e.symm ∘ (e ∘ γ) = γ := funext fun _ => e.symm_apply_apply _
  rw [← he]
  exact e.symm.continuous.continuousAt.comp h

theorem timelike_iff (γ : ℝ → ℝ × X) (t : ℝ) :
    (A.pullback e).FutureTimelikeAt γ t ↔ A.FutureTimelikeAt (e ∘ γ) t :=
  and_congr (continuous_curve_iff e γ t) Iff.rfl

theorem nullArc_iff (γ : ℝ → ℝ × X) (u v : ℝ) :
    (A.pullback e).NullArc γ u v ↔ A.NullArc (e ∘ γ) u v :=
  forall_congr' fun t => forall_congr' fun _ =>
    and_congr (continuous_curve_iff e γ t) Iff.rfl

theorem step_iff (p q : ℝ × X) :
    (A.pullback e).TimelikeStep p q ↔ A.TimelikeStep (e p) (e q) := by
  constructor
  · rintro ⟨γ,u,v,hu,hp,hq,hγ⟩
    exact ⟨e ∘ γ,u,v,hu,congrArg e hp,congrArg e hq,
      fun t ht => (A.timelike_iff e γ t).mp (hγ t ht)⟩
  · rintro ⟨γ,u,v,hu,hp,hq,hγ⟩
    refine ⟨e.symm ∘ γ,u,v,hu,?_,?_,fun t ht => ?_⟩
    · exact (congrArg e.symm hp).trans (e.symm_apply_apply p)
    · exact (congrArg e.symm hq).trans (e.symm_apply_apply q)
    rw [A.timelike_iff, show e ∘ (e.symm ∘ γ) = γ from funext fun _ => e.apply_symm_apply _]
    exact hγ t ht

theorem chronological_iff (p q : ℝ × X) :
    Relation.TransGen (A.pullback e).TimelikeStep p q ↔
      Relation.TransGen A.TimelikeStep (e p) (e q) := by
  constructor
  · exact Relation.TransGen.lift (p := A.TimelikeStep) e
      (fun a b => (A.step_iff e a b).mp) p q
  · intro h
    have hback (a b : M) (h' : A.TimelikeStep a b) :
        (A.pullback e).TimelikeStep (e.symm a) (e.symm b) := by
      rwa [A.step_iff, e.apply_symm_apply, e.apply_symm_apply]
    have h' : Relation.TransGen (A.pullback e).TimelikeStep (e.symm (e p)) (e.symm (e q)) :=
      Relation.TransGen.lift (p := (A.pullback e).TimelikeStep) e.symm hback _ _ h
    simpa only [e.symm_apply_apply] using h'

theorem leg_iff (p q : ℝ × X) :
    (A.pullback e).CausalLeg p q ↔ A.CausalLeg (e p) (e q) := by
  refine or_congr (A.step_iff e p q) ?_
  constructor
  · rintro ⟨γ,u,v,hu,hp,hq,hγ⟩
    exact ⟨e ∘ γ,u,v,hu,congrArg e hp,congrArg e hq,(A.nullArc_iff e γ u v).mp hγ⟩
  · rintro ⟨γ,u,v,hu,hp,hq,hγ⟩
    refine ⟨e.symm ∘ γ,u,v,hu,?_,?_,?_⟩
    · exact (congrArg e.symm hp).trans (e.symm_apply_apply p)
    · exact (congrArg e.symm hq).trans (e.symm_apply_apply q)
    rw [A.nullArc_iff, show e ∘ (e.symm ∘ γ) = γ from funext fun _ => e.apply_symm_apply _]
    exact hγ

theorem reaches_iff (p q : ℝ × X) :
    (A.pullback e).Reaches p q ↔ A.Reaches (e p) (e q) := by
  constructor
  · exact Relation.ReflTransGen.lift (p := A.CausalLeg) e
      (fun a b => (A.leg_iff e a b).mp) p q
  · intro h
    have hback (a b : M) (h' : A.CausalLeg a b) :
        (A.pullback e).CausalLeg (e.symm a) (e.symm b) := by
      rwa [A.leg_iff, e.apply_symm_apply, e.apply_symm_apply]
    have h' : Relation.ReflTransGen (A.pullback e).CausalLeg (e.symm (e p)) (e.symm (e q)) :=
      Relation.ReflTransGen.lift (p := (A.pullback e).CausalLeg) e.symm hback _ _ h
    simpa only [SplitAtlas.Reaches, e.symm_apply_apply] using h'

theorem compact_diamonds (hd : ∀ p q : M, IsCompact {z | A.Reaches p z ∧ A.Reaches z q}) :
    ∀ p q, IsCompact {z | (A.pullback e).Reaches p z ∧ (A.pullback e).Reaches z q} := by
  intro p q
  have he : {z | (A.pullback e).Reaches p z ∧ (A.pullback e).Reaches z q} =
      e ⁻¹' {z | A.Reaches (e p) z ∧ A.Reaches z (e q)} :=
    Set.ext fun z => and_congr (A.reaches_iff e p z) (A.reaches_iff e z q)
  rw [he]
  exact e.isCompact_preimage.mpr (hd _ _)

theorem timelike_lines {φ : Flow ℝ M} {R : M → M → Prop} {C : Set M}
    (H : FlowSection φ R C) (h : ∀ p r, A.FutureTimelikeAt (fun t => φ t p) r) :
    (A.pullback H.split).TimelikeLines := by
  intro x r
  exact (A.timelike_iff H.split (fun t => (t,x)) r).mpr (h x r)

end SpacetimeAtlas
end PseudoRiemannian.Penrose
