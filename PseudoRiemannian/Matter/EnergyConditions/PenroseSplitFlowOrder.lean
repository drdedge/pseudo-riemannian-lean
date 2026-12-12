import PseudoRiemannian.Matter.EnergyConditions.PenroseSplitAtlas

/-! # A complete timelike flow escapes compact causal diamonds -/

namespace PseudoRiemannian.Penrose

open Set Filter Topology

variable {M : Type*} [TopologicalSpace M]

/-- Causal and chronological data on the original spacetime.
Here R denotes chronological precedence and J causal precedence. -/
structure ClockData (φ : Flow ℝ M) (R J : M → M → Prop) : Prop where
  closed : IsClosed {z : M × M | J z.1 z.2}
  future_open : ∀ p, IsOpen {q | R p q}
  past_open : ∀ q, IsOpen {p | R p q}
  irreflexive : ∀ p, ¬ R p p
  causal : ∀ {p q}, R p q → J p q
  push_left : ∀ {p q r}, J p q → R q r → R p r
  push_right : ∀ {p q r}, R p q → J q r → R p r
  diamonds : ∀ p q, IsCompact {z | J p z ∧ J z q}
  timelike : ∀ p s t, s < t → R (φ s p) (φ t p)

namespace ClockData

variable {φ : Flow ℝ M} {R J : M → M → Prop} (H : ClockData φ R J)

include H in
theorem reverse : ClockData φ.reverse (flip R) (flip J) where
  closed := H.closed.preimage (continuous_snd.prodMk continuous_fst)
  future_open := H.past_open
  past_open := H.future_open
  irreflexive := H.irreflexive
  causal h := H.causal h
  push_left h k := H.push_right k h
  push_right h k := H.push_left k h
  diamonds p q := by
    have he : {z | flip J p z ∧ flip J z q} = {z | J q z ∧ J z p} :=
      Set.ext fun _ => and_comm
    rw [he]
    exact H.diamonds q p
  timelike p s t h := H.timelike p (-t) (-s) (neg_lt_neg h)

include H

theorem transitive {p q r : M} (h : R p q) (k : R q r) : R p r :=
  H.push_left (H.causal h) k

/-- A point cannot causally precede an entire past flow ray. Otherwise
a past tail is trapped in a compact diamond. Near a cluster point, two
visits separated by more than one time unit contradict closedness of J. -/
theorem escape (x p : M) : ∃ t : ℝ, ¬ J x (φ t p) := by
  by_contra! h
  have he : ∀ᶠ t in atBot, φ t p ∈ {z | J x z ∧ J z p} := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    exact ⟨h t,H.causal (by simpa only [φ.map_zero_apply] using H.timelike p t 0 ht)⟩
  obtain ⟨y,_,hy⟩ := (H.diamonds x p).exists_mapClusterPt (u := fun t => φ t p)
    (f := atBot) (le_principal_iff.mpr he)
  have hny : ¬ J (φ 1 y) y := by
    have hfy : R y (φ 1 y) := by simpa only [φ.map_zero_apply] using H.timelike y 0 1 zero_lt_one
    exact fun h' => H.irreflexive y (H.push_right hfy h')
  have hc : Continuous (fun z : M × M => (φ 1 z.1, z.2)) :=
    (φ.continuous continuous_const continuous_fst).prodMk continuous_snd
  have hnb : ∀ᶠ z : M × M in 𝓝 (y,y), ¬ J (φ 1 z.1) z.2 :=
    hc.continuousAt (H.closed.isOpen_compl.mem_nhds hny)
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp hnb
  obtain ⟨s,hs⟩ := (hy.frequently (p := fun z => z ∈ V) hV).exists
  obtain ⟨t,ht,hts⟩ := ((hy.frequently (p := fun z => z ∈ U) hU).and_eventually
    (eventually_lt_atBot (s - 1))).exists
  have hno : ¬ J (φ 1 (φ t p)) (φ s p) := hsub (show (φ t p,φ s p) ∈ U ×ˢ V from ⟨ht,hs⟩)
  rw [← φ.map_add] at hno
  exact hno (H.causal (H.timelike p _ _ (by linarith)))

end ClockData
end PseudoRiemannian.Penrose
