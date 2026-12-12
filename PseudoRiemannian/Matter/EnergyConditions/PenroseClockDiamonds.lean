import PseudoRiemannian.Matter.EnergyConditions.PenroseSplitFlowOrder

/-! # Constructing clock data from the causal geometry before choosing a section -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology

variable {M : Type*} [TopologicalSpace M] {ι : Type*}
  (A : SpacetimeAtlas M ι) (φ : Flow ℝ M)

abbrev Before := Relation.TransGen A.TimelikeStep

theorem reaches_before {p q : M} (h : A.Before p q) : A.Reaches p q := by
  induction h with
  | single h => exact Relation.ReflTransGen.single (.inl h)
  | tail _ h ih => exact Relation.ReflTransGen.tail ih (.inl h)

variable (ht : ∀ p r, A.FutureTimelikeAt (fun t => φ t p) r)
  (hf : ∀ p, IsOpen {q | A.Before p q}) (hb : ∀ q, IsOpen {p | A.Before p q})
  (hd : ∀ p q, IsCompact {z | A.Reaches p z ∧ A.Reaches z q})
  (ha : ∀ p q, A.Reaches p q → A.Reaches q p → p = q)

include ht

theorem before_flow (p : M) (s t : ℝ) (h : s < t) :
    A.Before (φ s p) (φ t p) :=
  .single ⟨fun u => φ u p, s, t, h, rfl, rfl, fun r _ => ht p r⟩

include hf hb

include ha in
theorem before_irrefl (p : M) : ¬ A.Before p p := by
  intro h
  have he : (fun t => φ t p) =ᶠ[𝓝 (0 : ℝ)] fun _ => p := by
    have hc : Continuous (fun t => φ t p) := φ.continuous continuous_id continuous_const
    have hs : ∀ᶠ t in 𝓝 (0 : ℝ), φ t p ∈ {q | A.Before p q} ∩ {q | A.Before q p} :=
      hc.continuousAt (((hf p).inter (hb p)).mem_nhds (by rw [φ.map_zero_apply]; exact ⟨h,h⟩))
    filter_upwards [hs] with t ht'
    exact ha _ _ (A.reaches_before ht'.2) (A.reaches_before ht'.1)
  obtain ⟨i,hi⟩ := A.cover (φ 0 p)
  have hp := ((ht p 0).2 i hi).2.2
  have hv : (A.coord i ∘ fun t => φ t p) =ᶠ[𝓝 (0 : ℝ)] fun _ => A.coord i p :=
    he.fun_comp (A.coord i)
  have hz := hv.deriv_eq.trans (deriv_const _ _)
  unfold OrthonormalCoframe.IsFutureDirected at hp
  simp [hz] at hp

variable [T2Space M]

include hd

theorem closed_of_diamonds :
    IsClosed {z : M × M | A.Reaches z.1 z.2} := by
  apply isClosed_of_closure_subset
  rintro ⟨x,y⟩ hlim
  have h₁ (p : M) (hp : A.Before p x) : A.Reaches p y := by
    let q := φ 1 y
    have hq : A.Before y q := by
      simpa only [φ.map_zero_apply] using A.before_flow φ ht y 0 1 zero_lt_one
    let D := {z | A.Reaches p z ∧ A.Reaches z q}
    have hD : IsClosed D := (hd p q).isClosed
    suffices hy : y ∈ D from hy.1
    by_contra hy
    have ho := (hf p).prod ((hb q).inter hD.isOpen_compl)
    obtain ⟨⟨u,v⟩, ⟨hpu,hvq,hv⟩,huv⟩ := mem_closure_iff.mp hlim _ ho ⟨hp,hq,hy⟩
    exact hv ⟨Relation.ReflTransGen.trans (A.reaches_before hpu) huv, A.reaches_before hvq⟩
  have hc : Continuous (fun t => φ t x) := φ.continuous continuous_id continuous_const
  have hx : Tendsto (fun t => φ t x) (𝓝[<] (0 : ℝ)) (𝓝 x) := by
    simpa only [φ.map_zero_apply] using
      (hc.continuousWithinAt (x := (0 : ℝ)) (s := Iio 0)).tendsto
  have he : ∀ᶠ t in 𝓝[<] (0 : ℝ), A.Reaches (φ (-1) x) (φ t x) ∧ A.Reaches (φ t x) y := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with t ht'
    exact ⟨A.reaches_before (A.before_flow φ ht x _ _ ht'.1),
      h₁ _ (by simpa only [φ.map_zero_apply] using A.before_flow φ ht x t 0 ht'.2)⟩
  exact ((hd (φ (-1) x) y).isClosed.mem_of_tendsto hx he).2

include ha

theorem clockData
    (hl : ∀ {p q r}, A.Reaches p q → A.Before q r → A.Before p r)
    (hr : ∀ {p q r}, A.Before p q → A.Reaches q r → A.Before p r) :
    ClockData φ A.Before A.Reaches where
  closed := A.closed_of_diamonds φ ht hf hb hd
  future_open := hf
  past_open := hb
  irreflexive := A.before_irrefl φ ht hf hb ha
  causal := A.reaches_before
  push_left := hl
  push_right := hr
  diamonds := hd
  timelike := A.before_flow φ ht

end PseudoRiemannian.Penrose.SpacetimeAtlas
