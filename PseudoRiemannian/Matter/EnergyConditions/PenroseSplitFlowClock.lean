import PseudoRiemannian.Matter.EnergyConditions.PenroseSplitFlowThreshold
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Order.IntermediateValue

/-!
# A section constructed from countably many reference orbits

The past score of an event is the geometrically weighted sum of its
thresholds on a dense sequence of reference orbits. It is continuous,
strictly increasing along chronological pairs, positive, and tends to zero
on each orbit towards the past. Time reversal produces a future score.
Their equality defines an achronal section meeting every orbit.

This argument avoids measures and boundary regularity assumptions. It
requires a complete timelike flow and produces a topological splitting.
-/

namespace PseudoRiemannian.Penrose

open Set Filter Topology

variable {M : Type*} [TopologicalSpace M]

namespace ClockData

variable (φ : Flow ℝ M) (J : M → M → Prop) (d : ℕ → M)

noncomputable def score (p : M) : ℝ :=
  ∑' n : ℕ, (1/2 : ℝ)^n * threshold φ J (d n) p

private theorem geometric : Summable (fun n : ℕ => (1/2 : ℝ)^n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem weighted_norm (p : M) (n : ℕ) :
    ‖(1/2 : ℝ)^n * threshold φ J (d n) p‖ ≤ (1/2 : ℝ)^n := by
  have hw : 0 ≤ (1/2 : ℝ)^n := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg hw (threshold_nonneg _ _ _ _))]
  exact mul_le_of_le_one_right hw (threshold_le_one _ _ _ _)

private theorem score_summable (p : M) :
    Summable (fun n => (1/2 : ℝ)^n * threshold φ J (d n) p) :=
  geometric.of_norm_bounded (weighted_norm _ _ _ _)

theorem score_nonneg (p : M) : 0 ≤ score φ J d p :=
  tsum_nonneg fun _ => mul_nonneg (by positivity) (threshold_nonneg _ _ _ _)

variable {φ J d} {R : M → M → Prop} (H : ClockData φ R J)
include H

theorem continuous_score (d : ℕ → M) : Continuous (score φ J d) := by
  unfold score
  exact continuous_tsum (fun n => continuous_const.mul (H.continuous_threshold (d n)))
    geometric (fun n p => weighted_norm _ _ _ p n)

theorem score_past (d : ℕ → M) (p : M) :
    Tendsto (fun t => score φ J d (φ t p)) atBot (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun (t : ℝ) (n : ℕ) => (1/2 : ℝ)^n * threshold φ J (d n) (φ t p))
    (g := fun _ => (0 : ℝ)) (𝓕 := atBot) geometric
    (fun n => tendsto_const_nhds.congr' (by
      filter_upwards [H.threshold_past (d n) p] with t ht
      simp only [ht,mul_zero]))
    (Eventually.of_forall fun t n => weighted_norm _ _ _ _ n)
  simpa only [tsum_zero,score] using h

theorem score_lt (hd : DenseRange d) {p q : M} (hpq : R p q) :
    score φ J d p < score φ J d q := by
  have hpos : 0 < threshold φ J p q := (H.threshold_pos _ _).mpr hpq
  obtain ⟨s,hs,hlt⟩ := exists_between hpos
  have hps : R p (φ s p) := by simpa only [φ.map_zero_apply] using H.timelike p 0 s hs
  have hsq : R (φ s p) q := ((H.threshold_gt hs.le).mp hlt).2
  obtain ⟨i,hi,hj⟩ := hd.exists_mem_open ((H.future_open p).inter (H.past_open q))
    ⟨φ s p,hps,hsq⟩
  have hzero : threshold φ J (d i) p ≤ 0 :=
    le_of_not_gt fun h => H.irreflexive p (H.transitive hi ((H.threshold_pos _ _).mp h))
  have hlt' := hzero.trans_lt ((H.threshold_pos _ _).mpr hj)
  exact Summable.tsum_lt_tsum
    (fun n => mul_le_mul_of_nonneg_left (H.threshold_mono hpq (d n)) (by positivity))
    (mul_lt_mul_of_pos_left hlt' (by positivity : 0 < (1/2 : ℝ)^i))
    (score_summable _ _ _ _) (score_summable _ _ _ _)

theorem score_pos (hd : DenseRange d) (p : M) : 0 < score φ J d p := by
  have hp : R (φ (-1) p) p := by
    simpa only [φ.map_zero_apply] using H.timelike p (-1) 0 (by norm_num)
  exact (score_nonneg _ _ _ _).trans_lt (H.score_lt hd hp)

theorem balanced (hd : DenseRange d) (p : M) :
    ∃ t, score φ J d (φ t p) = score φ.reverse (flip J) d (φ t p) := by
  have hc : Continuous (fun t => φ t p) := φ.continuous continuous_id continuous_const
  obtain ⟨s,h₁,hs⟩ := (((H.score_past d p).eventually
    (Iio_mem_nhds (H.reverse.score_pos hd p))).and (eventually_lt_atBot 0)).exists
  obtain ⟨t,h₂,ht⟩ := (((H.reverse.score_past d p).eventually
    (Iio_mem_nhds (H.score_pos hd p))).and (eventually_lt_atBot 0)).exists
  have hsp : R (φ s p) p := by simpa only [φ.map_zero_apply] using H.timelike p s 0 hs
  have hpt : R p (φ (-t) p) := by
    simpa only [φ.map_zero_apply] using H.timelike p 0 (-t) (neg_pos.mpr ht)
  exact intermediate_value_univ₂ (a := s) (b := -t)
    ((H.continuous_score d).comp hc) ((H.reverse.continuous_score d).comp hc)
    (le_trans (le_of_lt h₁) (H.reverse.score_lt (p := p) (q := φ s p) hd hsp).le)
    (le_trans (le_of_lt h₂) (H.score_lt hd hpt).le)

theorem exists_section [TopologicalSpace.SeparableSpace M] [Nonempty M] :
    ∃ C : Set M, FlowSection φ R C := by
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq M
  refine ⟨{p | score φ J d p = score φ.reverse (flip J) d p},
    H.transitive, H.future_open, H.past_open, H.timelike, ?_, H.balanced hd⟩
  intro p hp q hq hpq
  change score φ J d p = score φ.reverse (flip J) d p at hp
  change score φ J d q = score φ.reverse (flip J) d q at hq
  have h := H.score_lt hd hpq
  rw [hp,hq] at h
  exact h.not_ge (H.reverse.score_lt (p := q) (q := p) hd hpq).le


end ClockData

namespace FlowSection

variable {φ : Flow ℝ M} {R : M → M → Prop} {C : Set M} (H : FlowSection φ R C)

include H

theorem preconnected [PreconnectedSpace M] : PreconnectedSpace C := by
  have hsurj : Function.Surjective (fun p => (H.split.symm p).2) := by
    intro x
    exact ⟨H.split (0,x), by simp only [H.split.symm_apply_apply]⟩
  exact hsurj.denseRange.preconnectedSpace H.split.symm.continuous.snd

/-- A section is noncompact exactly when no compact set meets every orbit. -/
theorem noncompact_iff :
    NoncompactSpace C ↔ ∀ K : Set M, IsCompact K → ∃ p, ∀ t, φ t p ∉ K := by
  constructor
  · intro h K hK
    by_contra! hall
    apply (hK.image H.split.symm.continuous.snd).ne_univ
    apply eq_univ_of_forall
    intro x
    obtain ⟨t,ht⟩ := hall x
    exact ⟨H.split (t,x),ht,by simp only [H.split.symm_apply_apply]⟩
  · intro h
    constructor
    intro hc
    obtain ⟨p,hp⟩ := h C (isCompact_iff_compactSpace.mpr ⟨hc⟩)
    exact hp (H.hit p) (H.hit_mem p)

end FlowSection
end PseudoRiemannian.Penrose
