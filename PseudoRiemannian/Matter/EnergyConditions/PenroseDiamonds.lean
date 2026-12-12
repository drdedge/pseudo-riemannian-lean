import PseudoRiemannian.Matter.EnergyConditions.PenrosePushUp

/-!
# Compact causal diamonds imply a closed causal relation

We use the chronological future and past to localize pairs near a given
limit pair. Closedness of fixed diamonds then lets us pass to the limit
in the two endpoints separately. No limit-curve theorem is assumed.
Diamonds refer to the library's relation of finite causal chains.
-/

namespace PseudoRiemannian.Penrose.SplitAtlas

open Set Filter Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X] {ι : Type*} (A : SplitAtlas X ι)

private theorem reaches_of_limit_pair (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (hd : ∀ p q : ℝ × X, IsCompact {z | A.Reaches p z ∧ A.Reaches z q})
    {x y p : ℝ × X}
    (hlim : (x,y) ∈ closure {z : (ℝ × X) × (ℝ × X) | A.Reaches z.1 z.2})
    (hp : A.TimelikeStep p x) : A.Reaches p y := by
  let q := (y.1 + 1, y.2)
  have hq : A.TimelikeStep y q := A.vertical_step ht y.2 (lt_add_one _)
  let D := {z | A.Reaches p z ∧ A.Reaches z q}
  have hD : IsClosed D := (hd p q).isClosed
  suffices hy : y ∈ D from hy.1
  by_contra hy
  have ho := (A.isOpen_future ht hc {p}).prod ((A.isOpen_past ht hc q).inter hD.isOpen_compl)
  obtain ⟨⟨u,v⟩, ⟨⟨p',hp',hpu⟩, hupper, hv⟩, huv⟩ :=
    mem_closure_iff.mp hlim _ ho ⟨⟨p,rfl,.single hp⟩, .single hq, hy⟩
  obtain rfl : p' = p := hp'
  exact hv ⟨Relation.ReflTransGen.trans (reaches_of_timelike hpu) huv,
    reaches_of_timelike hupper⟩

/-- Compactness of all finite-chain diamonds gives closedness even as
both endpoints vary. This argument uses transitivity but no push-up. -/
theorem closed_reaches_of_diamonds (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (hd : ∀ p q : ℝ × X, IsCompact {z | A.Reaches p z ∧ A.Reaches z q}) :
    IsClosed {z : (ℝ × X) × (ℝ × X) | A.Reaches z.1 z.2} := by
  apply isClosed_of_closure_subset
  rintro ⟨x,y⟩ hlim
  let p := (x.1 - 1, x.2)
  have hcont : Tendsto (fun t : ℝ => (t, x.2)) (𝓝[<] x.1) (𝓝 x) :=
    (show ContinuousAt (fun t : ℝ => (t, x.2)) x.1 from
      (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
  have he : ∀ᶠ t in 𝓝[<] x.1, A.Reaches p (t, x.2) ∧ A.Reaches (t, x.2) y := by
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self x.1 zero_lt_one)] with t ht'
    exact ⟨reaches_of_timelike (.single (A.vertical_step ht x.2 ht'.1)),
      A.reaches_of_limit_pair ht hc hd hlim (A.vertical_step ht x.2 ht'.2)⟩
  exact ((hd p y).isClosed.mem_of_tendsto hcont he).2

/-- No separate assumption of closedness or push-up is required. -/
theorem causalLaws_of_diamonds (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (hd : ∀ p q : ℝ × X, IsCompact {z | A.Reaches p z ∧ A.Reaches z q}) :
    A.CausalLaws :=
  A.causalLaws_of_closed ht hc (A.closed_reaches_of_diamonds ht hc hd)

end PseudoRiemannian.Penrose.SplitAtlas
