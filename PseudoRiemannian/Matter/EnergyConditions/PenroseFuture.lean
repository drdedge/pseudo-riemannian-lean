import PseudoRiemannian.Matter.EnergyConditions.PenroseGlobal
import PseudoRiemannian.Matter.EnergyConditions.CausalStructure

/-!
# The future of a compact surface in a timelike splitting

We use finite chains of future timelike curves with arbitrary parameters.
We require both future timelike verticals and positive time derivative on future timelike curves.
The latter implies that every timelike step increases the time coordinate. They do not construct a
temporal splitting from global hyperbolicity.
-/

namespace PseudoRiemannian.Penrose

open Set
open scoped ContDiff

variable {X : Type*} [TopologicalSpace X] {ι : Type*} (A : SplitAtlas X ι)

/-- Future timelikeness of a curve at a parameter value, in every chart at
that point, with the time orientation specified by the chart coframes. -/
def SplitAtlas.FutureTimelikeAt (γ : ℝ → ℝ × X) (r : ℝ) : Prop :=
  ContinuousAt γ r ∧ ∀ i, γ r ∈ (A.coord i).source →
    let c := A.coord i ∘ γ
    ContDiffAt ℝ 1 c r ∧ (A.atlas.chart i).IsTimelike (c r) (deriv c r) ∧
      (A.coframe i).IsFutureDirected (c r) (deriv c r)

/-- Lines with constant spatial coordinates are future timelike. -/
def SplitAtlas.TimelikeLines : Prop :=
  ∀ (x : X) (r : ℝ), A.FutureTimelikeAt (fun t => (t, x)) r

/-- Positivity of the time derivative along all future timelike curves.
This is a separate assumption from timelikeness of vertical lines. -/
def SplitAtlas.Temporal : Prop :=
  ∀ (γ : ℝ → ℝ × X) (r : ℝ), A.FutureTimelikeAt γ r →
    0 < deriv (fun t => (γ t).1) r

/-- One future timelike piece, with any increasing parameter interval. -/
def SplitAtlas.TimelikeStep (p q : ℝ × X) : Prop :=
  ∃ (γ : ℝ → ℝ × X) (u v : ℝ), u < v ∧ γ u = p ∧ γ v = q ∧
    ∀ r ∈ Icc u v, A.FutureTimelikeAt γ r

theorem SplitAtlas.step_time_lt (htime : A.Temporal) {p q : ℝ × X}
    (h : A.TimelikeStep p q) : p.1 < q.1 := by
  rcases h with ⟨γ, u, v, huv, rfl, rfl, hγ⟩
  have hm : StrictMonoOn (fun t => (γ t).1) (Icc u v) :=
    strictMonoOn_of_deriv_pos (convex_Icc u v)
      (fun t ht => (hγ t ht).1.fst.continuousWithinAt)
      (fun t ht => htime γ t (hγ t (interior_subset ht)))
  exact hm (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv

/-- The future reached by a nonempty finite chain of timelike pieces. -/
def SplitAtlas.future (S : Set (ℝ × X)) : Set (ℝ × X) :=
  {q | ∃ p ∈ S, Relation.TransGen A.TimelikeStep p q}

theorem SplitAtlas.time_lt (htime : A.Temporal) {p q : ℝ × X} (h : Relation.TransGen A.TimelikeStep p q) :
    p.1 < q.1 := by
  induction h with
  | single h => exact A.step_time_lt htime h
  | tail _ h ih => exact ih.trans (A.step_time_lt htime h)

theorem SplitAtlas.vertical_step (ht : A.TimelikeLines) (x : X) {r s : ℝ} (h : r < s) :
    A.TimelikeStep (r, x) (s, x) :=
  ⟨fun t => (t, x), r, s, h, rfl, rfl, fun t _ => ht x t⟩

theorem SplitAtlas.future_vertical (ht : A.TimelikeLines) (S : Set (ℝ × X)) :
    VerticalFuture (A.future S) := by
  rintro x t s hts ⟨p, hp, h⟩
  exact ⟨p, hp, h.tail (A.vertical_step ht x hts)⟩

theorem SplitAtlas.future_nonempty (ht : A.TimelikeLines) {S : Set (ℝ × X)}
    (hs : S.Nonempty) : (A.future S).Nonempty := by
  obtain ⟨⟨t, x⟩, hx⟩ := hs
  exact ⟨(t + 1, x), (t, x), hx, .single (A.vertical_step ht x (lt_add_one t))⟩

/-- An earliest point of a nonempty compact set lies outside its strict future. -/
theorem SplitAtlas.future_proper (htime : A.Temporal) {S : Set (ℝ × X)} (hc : IsCompact S) (hs : S.Nonempty) :
    A.future S ≠ univ := by
  obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn hs continuous_fst.continuousOn
  intro he
  obtain ⟨q, hq, hqp⟩ := (show p ∈ A.future S by rw [he]; trivial)
  exact (A.time_lt htime hqp).not_ge (hmin hq)

/-- The future boundary of every nonempty compact set is noncompact. -/
theorem SplitAtlas.future_frontier_not_compact [PreconnectedSpace X] [NoncompactSpace X]
    (ht : A.TimelikeLines) (htime : A.Temporal) {S : Set (ℝ × X)} (hc : IsCompact S) (hs : S.Nonempty) :
    ¬ IsCompact (frontier (A.future S)) :=
  frontier_not_compact (A.future_vertical ht S) (A.future_nonempty ht hs)
    (A.future_proper htime hc hs)

end PseudoRiemannian.Penrose
