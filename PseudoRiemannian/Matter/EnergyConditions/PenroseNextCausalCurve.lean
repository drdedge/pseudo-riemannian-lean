import PseudoRiemannian.Matter.EnergyConditions.PenroseNextCausal
import PseudoRiemannian.Matter.EnergyConditions.PenroseCausalCurveFinite

/-! # Finite-chain and piecewise C¹ causal reachability on the event space -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

def CurvePiece (p q : M) : Prop :=
  ∃ (γ : ℝ → M) (a b : ℝ), a < b ∧ γ a = p ∧ γ b = q ∧
    ∀ t ∈ Icc a b, A.FutureCausalAt γ t

def CurveReaches : (M) → (M) → Prop := Relation.ReflTransGen A.CurvePiece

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

/-- The local replacement step only has to hold on a covering family of
open neighbourhoods. The curves in this relation are finite concatenations
of future causal C¹ pieces, with positive time component at every parameter. -/
theorem relation_of_curveReaches {κ : Type*} {U : κ → Set M}
    (ho : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    {J : M → M → Prop} (hr : ∀ x, J x x) (ht : ∀ {x y z}, J x y → J y z → J x z)
    (hl : ∀ i (γ : ℝ → M) (a b : ℝ), a < b →
      MapsTo γ (Icc a b) (U i) →
      (∀ t ∈ Icc a b, A.FutureCausalAt γ t) → J (γ a) (γ b))
    {p q} (h : A.CurveReaches p q) : J p q := by
  induction h with
  | refl => exact hr _
  | tail _ h ih =>
    obtain ⟨γ,a,b,hab,rfl,rfl,hγ⟩ := h
    refine along_open_cover ho hab.le
      (fun t ht => (hγ t ht).1.continuousWithinAt) (fun t _ => hcov (γ t))
      (D := {x | J p x}) ih ?_
    intro i u hu v hv hm hpu
    rcases hv.1.eq_or_lt with rfl|huv
    · exact hpu
    exact ht hpu (hl i γ u v huv hm (fun t h => hγ t ⟨hu.1.trans h.1,h.2.trans hv.2⟩))

/-- Local replacement implies equality of the two reachability relations. -/
theorem curveReaches_iff_of_replacement {κ : Type*} {U : κ → Set M}
    (ho : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (hl : ∀ i (γ : ℝ → M) (a b : ℝ), a < b →
      MapsTo γ (Icc a b) (U i) →
      (∀ t ∈ Icc a b, A.FutureCausalAt γ t) → A.Reaches (γ a) (γ b))
    {p q} : A.CurveReaches p q ↔ A.Reaches p q :=
  ⟨A.relation_of_curveReaches ho hcov (fun _ => .refl) (fun h k => h.trans k) hl,
    A.curveReaches_of_reaches⟩

/-- Compactness of diamonds passes to the finite-chain relation when an
open cover admits causal replacement. -/
theorem compact_diamonds_of_replacement {κ : Type*} {U : κ → Set M}
    (ho : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (hl : ∀ i (γ : ℝ → M) (a b : ℝ), a < b →
      MapsTo γ (Icc a b) (U i) →
      (∀ t ∈ Icc a b, A.FutureCausalAt γ t) → A.Reaches (γ a) (γ b))
    (hd : ∀ p q, IsCompact {z | A.CurveReaches p z ∧ A.CurveReaches z q})
    (p q : M) : IsCompact {z | A.Reaches p z ∧ A.Reaches z q} := by
  convert hd p q using 1
  ext z
  exact and_congr (A.curveReaches_iff_of_replacement ho hcov hl).symm
    (A.curveReaches_iff_of_replacement ho hcov hl).symm

/-- Antisymmetry passes to finite chains by inclusion of the curve classes. -/
theorem reaches_antisymm_of_curveReaches
    (ha : ∀ p q, A.CurveReaches p q → A.CurveReaches q p → p = q)
    (p q : M) (hpq : A.Reaches p q) (hqp : A.Reaches q p) : p = q :=
  ha p q (A.curveReaches_of_reaches hpq) (A.curveReaches_of_reaches hqp)

/-- A chronological chain absorbs any finite piecewise C¹ causal chain. -/
theorem push_right_curveReaches (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    {p q r : M} (hpq : Relation.TransGen A.TimelikeStep p q) (hqr : A.CurveReaches q r) :
    Relation.TransGen A.TimelikeStep p r := by
  induction hqr with
  | refl => exact hpq
  | tail _ leg ih =>
    obtain ⟨γ,a,b,hab,rfl,rfl,hγ⟩ := leg
    exact A.push_right_causal_arc ht hc hγ hab.le ih

/-- A finite piecewise C¹ causal chain followed by chronology is chronological. -/
theorem push_left_curveReaches (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    {p q r : M} (hpq : A.CurveReaches p q) (hqr : Relation.TransGen A.TimelikeStep q r) :
    Relation.TransGen A.TimelikeStep p r := by
  induction hpq with
  | refl => exact hqr
  | tail _ leg ih =>
    apply ih
    obtain ⟨γ,a,b,hab,rfl,rfl,hγ⟩ := leg
    exact A.push_left_causal_arc ht hc hγ hab.le hqr

/-- Each starting point of a piecewise C¹ causal chain is a limit of points
chronologically preceding the same destination. -/
theorem mem_closure_past_of_curveReaches (ht : A.ConsistentTimeOrientation)
    (hc : A.ContinuousTimeCoframe) {p q : M} (h : A.CurveReaches p q) :
    p ∈ closure {x | Relation.TransGen A.TimelikeStep x q} :=
  closure_mono (fun _ hx => A.push_right_curveReaches ht hc hx h)
    (A.mem_closure_chronological_past ht hc p)

/-- Closedness of the finite-chain graph yields causal replacement by push-up.
This applies to finite concatenations of future causal C¹ pieces with
strictly positive temporal coframe component. -/
theorem reaches_of_curveReaches_of_closed (ht : A.ConsistentTimeOrientation)
    (hc : A.ContinuousTimeCoframe)
    (hclosed : IsClosed {z : M × M | A.Reaches z.1 z.2})
    {p q : M} (h : A.CurveReaches p q) : A.Reaches p q := by
  have hslice : IsClosed {x | A.Reaches x q} :=
    hclosed.preimage (continuous_id.prodMk continuous_const)
  have hsub : {x | Relation.TransGen A.TimelikeStep x q} ⊆ {x | A.Reaches x q} := by
    intro x hx
    exact (Relation.TransGen.mono (p := A.CausalLeg) (fun _ _ step => Or.inl step) x q hx).to_reflTransGen
  exact closure_minimal hsub hslice (A.mem_closure_past_of_curveReaches ht hc h)

end PseudoRiemannian.Penrose.SpacetimeAtlas
