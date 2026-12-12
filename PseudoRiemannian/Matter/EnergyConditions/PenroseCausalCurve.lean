import PseudoRiemannian.Matter.EnergyConditions.PenroseCausalCurveCompact

/-! # Comparing finite-chain causality with piecewise C¹ future causal curves -/

namespace PseudoRiemannian.Penrose.SplitAtlas

open Set

variable {X : Type*} [TopologicalSpace X] {ι : Type*} (A : SplitAtlas X ι)

def FutureCausalAt (γ : ℝ → ℝ × X) (t : ℝ) : Prop :=
  ContinuousAt γ t ∧ ∀ i, γ t ∈ (A.coord i).source →
    let c := A.coord i ∘ γ
    ContDiffAt ℝ 1 c t ∧ (A.atlas.chart i).IsCausal (c t) (deriv c t) ∧
      (A.coframe i).IsFutureDirected (c t) (deriv c t)

def CurvePiece (p q : ℝ × X) : Prop :=
  ∃ (γ : ℝ → ℝ × X) (a b : ℝ), a < b ∧ γ a = p ∧ γ b = q ∧
    ∀ t ∈ Icc a b, A.FutureCausalAt γ t

def CurveReaches : (ℝ × X) → (ℝ × X) → Prop := Relation.ReflTransGen A.CurvePiece

theorem curveReaches_of_reaches {p q} (h : A.Reaches p q) : A.CurveReaches p q := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    apply Relation.ReflTransGen.tail ih
    rcases h with ⟨γ,a,b,hab,hx,hy,hγ⟩|⟨γ,a,b,hab,hx,hy,hγ⟩
    · refine ⟨γ,a,b,hab,hx,hy,fun t ht => ⟨(hγ t ht).1,fun i hi => ?_⟩⟩
      obtain ⟨hc,htm,hf⟩ := (hγ t ht).2 i hi
      exact ⟨hc,htm.isCausal,hf⟩
    · refine ⟨γ,a,b,hab,hx,hy,fun t ht => ⟨(hγ t ht).1,fun i hi => ?_⟩⟩
      obtain ⟨hc,_,hn,hf⟩ := (hγ t ht).2 i hi
      exact ⟨hc.of_le (by norm_num),hn.isCausal,hf⟩

theorem relation_of_curveReaches {J : (ℝ × X) → (ℝ × X) → Prop}
    (hr : ∀ x, J x x) (ht : ∀ {x y z}, J x y → J y z → J x z)
    (hl : ∀ i (γ : ℝ → ℝ × X) (a b : ℝ), a < b →
      MapsTo γ (Icc a b) (A.coord i).source →
      (∀ t ∈ Icc a b, A.FutureCausalAt γ t) → J (γ a) (γ b))
    {p q} (h : A.CurveReaches p q) : J p q := by
  induction h with
  | refl => exact hr _
  | tail _ h ih =>
    obtain ⟨γ,a,b,hab,rfl,rfl,hγ⟩ := h
    refine along_open_cover (U := fun i => (A.coord i).source)
      (fun i => (A.coord i).open_source) hab.le
      (fun t ht => (hγ t ht).1.continuousWithinAt) (fun t _ => A.cover (γ t))
      (D := {x | J p x}) ih ?_
    intro i u hu v hv hm hpu
    rcases hv.1.eq_or_lt with rfl|huv
    · exact hpu
    exact ht hpu (hl i γ u v huv hm (fun t h => hγ t ⟨hu.1.trans h.1,h.2.trans hv.2⟩))

theorem relation_of_reaches {J : (ℝ × X) → (ℝ × X) → Prop}
    (hr : ∀ x, J x x) (ht : ∀ {x y z}, J x y → J y z → J x z)
    (hl : ∀ i (γ : ℝ → ℝ × X) (a b : ℝ), a < b →
      MapsTo γ (Icc a b) (A.coord i).source →
      (∀ t ∈ Icc a b, A.FutureCausalAt γ t) → J (γ a) (γ b))
    {p q} (h : A.Reaches p q) : J p q :=
  A.relation_of_curveReaches hr ht hl (A.curveReaches_of_reaches h)

/-- A geodesic replacement on individual chart pieces is enough. -/
theorem curveReaches_iff_of_replacement
    (hl : ∀ i (γ : ℝ → ℝ × X) (a b : ℝ), a < b →
      MapsTo γ (Icc a b) (A.coord i).source →
      (∀ t ∈ Icc a b, A.FutureCausalAt γ t) → A.Reaches (γ a) (γ b))
    {p q} : A.CurveReaches p q ↔ A.Reaches p q :=
  ⟨A.relation_of_curveReaches (fun _ => .refl) (fun h k => h.trans k) hl,
    A.curveReaches_of_reaches⟩

/-- Only local compactness, without assuming geodesic replacement. -/
theorem compact_diamonds_of_curveReaches [T2Space X] (hl : A.LocalCompactGraphs)
    (hd : ∀ p q, IsCompact {z | A.CurveReaches p z ∧ A.CurveReaches z q}) (p q : ℝ × X) :
    IsCompact {z | A.Reaches p z ∧ A.Reaches z q} :=
  A.compact_diamonds_of_larger hl (fun _ _ h => A.curveReaches_of_reaches h) hd p q

end PseudoRiemannian.Penrose.SplitAtlas
