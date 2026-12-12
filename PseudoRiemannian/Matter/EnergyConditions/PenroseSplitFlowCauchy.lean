import PseudoRiemannian.Matter.EnergyConditions.PenroseSplitFlowClock

/-!
# The balanced section meets every endless chronological curve

A continuous curve with neither a past nor a future endpoint cannot stay
in a compact causal diamond towards either end. Closedness of the causal
graph and antisymmetry give uniqueness of any tail cluster point. The same
two scores used for flow orbits then cross on this curve.
-/

namespace PseudoRiemannian.Penrose

open Set Filter Topology

variable {M : Type*} [TopologicalSpace M]

/-- Crossing once by every continuous strictly chronological real-parametrized
curve without a limit in the spacetime at either end. -/
def CauchySection (R : M → M → Prop) (C : Set M) : Prop :=
  ∀ γ : ℝ → M, Continuous γ → (∀ s t, s < t → R (γ s) (γ t)) →
    (∀ x : M, ¬ Tendsto γ atBot (𝓝 x)) → (∀ x : M, ¬ Tendsto γ atTop (𝓝 x)) →
    ∃! t, γ t ∈ C

namespace ClockData

variable {φ : Flow ℝ M} {R J : M → M → Prop} (H : ClockData φ R J)
  {γ : ℝ → M} {d : ℕ → M}

include H

private theorem cluster_order (hγ : ∀ s t, s < t → R (γ s) (γ t))
    {x y : M} (hx : MapClusterPt x atBot γ) (hy : MapClusterPt y atBot γ) : J x y := by
  by_contra hn
  have hnb : ∀ᶠ z : M × M in 𝓝 (x,y), ¬ J z.1 z.2 :=
    H.closed.isOpen_compl.mem_nhds hn
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp hnb
  obtain ⟨s,hs⟩ := (hy.frequently (p := fun z => z ∈ V) hV).exists
  obtain ⟨t,ht,hts⟩ := ((hx.frequently (p := fun z => z ∈ U) hU).and_eventually
    (eventually_lt_atBot s)).exists
  exact hsub (show (γ t,γ s) ∈ U ×ˢ V from ⟨ht,hs⟩) (H.causal (hγ t s hts))

theorem escape_of_no_endpoint (ha : ∀ p q, J p q → J q p → p = q)
    (hγ : ∀ s t, s < t → R (γ s) (γ t))
    (hpast : ∀ x : M, ¬ Tendsto γ atBot (𝓝 x)) (x : M) : ∃ t : ℝ, ¬ J x (γ t) := by
  by_contra! h
  have he : ∀ᶠ t in atBot, γ t ∈ {z | J x z ∧ J z (γ 0)} := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    exact ⟨h t,H.causal (hγ t 0 ht)⟩
  have hd := H.diamonds x (γ 0)
  obtain ⟨y,_,hy⟩ := hd.exists_mapClusterPt_of_frequently he.frequently
  apply hpast y
  exact hd.tendsto_nhds_of_unique_mapClusterPt he fun z _ hz =>
    ha z y (H.cluster_order hγ hz hy) (H.cluster_order hγ hy hz)

theorem score_past_curve (ha : ∀ p q, J p q → J q p → p = q)
    (hγ : ∀ s t, s < t → R (γ s) (γ t))
    (hpast : ∀ x : M, ¬ Tendsto γ atBot (𝓝 x)) (d : ℕ → M) :
    Tendsto (fun t => score φ J d (γ t)) atBot (𝓝 0) := by
  have hsum : Summable (fun n : ℕ => (1/2 : ℝ)^n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hlim (n : ℕ) : Tendsto (fun t => (1/2 : ℝ)^n * threshold φ J (d n) (γ t))
      atBot (𝓝 0) := by
    obtain ⟨s,hs⟩ := H.escape_of_no_endpoint ha hγ hpast (d n)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot s] with t ht
    have hz : threshold φ J (d n) (γ t) ≤ 0 :=
      le_of_not_gt fun h => hs (H.causal (H.transitive ((H.threshold_pos _ _).mp h) (hγ t s ht)))
    rw [le_antisymm hz (threshold_nonneg _ _ _ _), mul_zero]
  have hbound (t : ℝ) (n : ℕ) :
      ‖(1/2 : ℝ)^n * threshold φ J (d n) (γ t)‖ ≤ (1/2 : ℝ)^n := by
    have hw : 0 ≤ (1/2 : ℝ)^n := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg hw (threshold_nonneg _ _ _ _))]
    exact mul_le_of_le_one_right hw (threshold_le_one _ _ _ _)
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun (t : ℝ) (n : ℕ) => (1/2 : ℝ)^n * threshold φ J (d n) (γ t))
    (g := fun _ => (0 : ℝ)) (𝓕 := atBot) hsum hlim (Eventually.of_forall hbound)
  simpa only [tsum_zero,score] using h

theorem balanced_curve (ha : ∀ p q, J p q → J q p → p = q) (hd : DenseRange d)
    (hc : Continuous γ) (hγ : ∀ s t, s < t → R (γ s) (γ t))
    (hpast : ∀ x : M, ¬ Tendsto γ atBot (𝓝 x))
    (hfut : ∀ x : M, ¬ Tendsto γ atTop (𝓝 x)) :
    ∃ t, score φ J d (γ t) = score φ.reverse (flip J) d (γ t) := by
  have hf : ∀ x : M, ¬ Tendsto (fun t => γ (-t)) atBot (𝓝 x) := by
    intro x hx
    apply hfut x
    simpa only [Function.comp_def,neg_neg] using hx.comp tendsto_neg_atTop_atBot
  have hrev := H.reverse.score_past_curve (γ := fun t => γ (-t))
    (fun p q h k => ha p q k h) (fun s t h => hγ (-t) (-s) (neg_lt_neg h)) hf d
  obtain ⟨s,h₁,hs⟩ := (((H.score_past_curve ha hγ hpast d).eventually
    (Iio_mem_nhds (H.reverse.score_pos hd (γ 0)))).and (eventually_lt_atBot 0)).exists
  obtain ⟨t,h₂,ht⟩ := ((hrev.eventually
    (Iio_mem_nhds (H.score_pos hd (γ 0)))).and (eventually_lt_atBot 0)).exists
  exact intermediate_value_univ₂ (a := s) (b := -t)
    ((H.continuous_score d).comp hc) ((H.reverse.continuous_score d).comp hc)
    (le_trans (le_of_lt h₁) (H.reverse.score_lt (p := γ 0) (q := γ s) hd (hγ s 0 hs)).le)
    (le_trans (le_of_lt h₂) (H.score_lt hd (hγ 0 (-t) (neg_pos.mpr ht))).le)

theorem exists_cauchy [TopologicalSpace.SeparableSpace M] [Nonempty M]
    (ha : ∀ p q, J p q → J q p → p = q) : ∃ C : Set M, FlowSection φ R C ∧ CauchySection R C := by
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq M
  let C := {p | score φ J d p = score φ.reverse (flip J) d p}
  have hac : ∀ p ∈ C, ∀ q ∈ C, ¬ R p q := by
    intro p hp q hq hpq
    change score φ J d p = score φ.reverse (flip J) d p at hp
    change score φ J d q = score φ.reverse (flip J) d q at hq
    have h := H.score_lt hd hpq
    rw [hp,hq] at h
    exact h.not_ge (H.reverse.score_lt (p := q) (q := p) hd hpq).le
  refine ⟨C,⟨H.transitive,H.future_open,H.past_open,H.timelike,hac,H.balanced hd⟩,?_⟩
  intro γ hc hγ hp hf
  obtain ⟨t,ht⟩ := H.balanced_curve ha hd hc hγ hp hf
  refine ⟨t,ht,?_⟩
  intro s hs
  rcases lt_trichotomy s t with h|h|h
  · exact (hac _ hs _ ht (hγ s t h)).elim
  · exact h
  · exact (hac _ ht _ hs (hγ t s h)).elim

end ClockData
end PseudoRiemannian.Penrose
