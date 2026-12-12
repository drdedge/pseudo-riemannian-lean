import PseudoRiemannian.Matter.EnergyConditions.PenroseSplitFlowOrder

/-!
# Continuous causal thresholds

For each reference event x, measure how much of the next unit of its
timelike orbit lies causally before p. Truncating at zero and one avoids
any assumption that the reference orbit meets every chronological past.
-/

namespace PseudoRiemannian.Penrose

open Set Filter Topology

variable {M : Type*} [TopologicalSpace M]

namespace ClockData

variable (φ : Flow ℝ M) (J : M → M → Prop)

private def samples (x p : M) := insert (0 : ℝ) {s ∈ Icc (0 : ℝ) 1 | J (φ s x) p}

noncomputable def threshold (x p : M) : ℝ := sSup (samples φ J x p)

private theorem samples_bounded (x p : M) : 1 ∈ upperBounds (samples φ J x p) := by
  rintro t (rfl|ht)
  · exact zero_le_one
  · exact ht.1.2

theorem threshold_nonneg (x p : M) : 0 ≤ threshold φ J x p :=
  le_csSup ⟨1,samples_bounded φ J x p⟩ (mem_insert _ _)

theorem threshold_le_one (x p : M) : threshold φ J x p ≤ 1 :=
  csSup_le ⟨0,mem_insert _ _⟩ (samples_bounded φ J x p)

variable {φ J} {R : M → M → Prop} (H : ClockData φ R J)
include H

theorem threshold_gt {x p : M} {t : ℝ} (ht : 0 ≤ t) :
    t < threshold φ J x p ↔ t < 1 ∧ R (φ t x) p := by
  constructor
  · intro h
    refine ⟨h.trans_le (threshold_le_one _ _ _ _), ?_⟩
    by_contra hn
    apply h.not_ge
    apply csSup_le ⟨0,mem_insert _ _⟩
    rintro s (rfl|hs)
    · exact ht
    · exact le_of_not_gt fun hts => hn (H.push_right (H.timelike x t s hts) hs.2)
  · rintro ⟨ht1,h⟩
    have hcont : Continuous (fun s => φ s x) := φ.continuous continuous_id continuous_const
    have hn : ∀ᶠ s in 𝓝[>] t, R (φ s x) p :=
      (hcont.continuousWithinAt (x := t) (s := Ioi t)) ((H.past_open p).mem_nhds h)
    have hu : ∀ᶠ s in 𝓝[>] t, s < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht1)
    obtain ⟨s,hs,h1,h2⟩ := (hn.and (hu.and eventually_mem_nhdsWithin)).exists
    change t < s at h2
    exact h2.trans_le (le_csSup ⟨1,samples_bounded φ J x p⟩
      (mem_insert_of_mem _ (show s ∈ {s ∈ Icc (0 : ℝ) 1 | J (φ s x) p} from
        ⟨⟨ht.trans h2.le,h1.le⟩,H.causal hs⟩)))

theorem threshold_pos (x p : M) : 0 < threshold φ J x p ↔ R x p := by
  rw [H.threshold_gt le_rfl, φ.map_zero_apply, and_iff_right zero_lt_one]

theorem threshold_mono {p q : M} (h : R p q) (x : M) :
    threshold φ J x p ≤ threshold φ J x q := by
  by_contra! hlt
  obtain ⟨h1,h2⟩ := (H.threshold_gt (threshold_nonneg φ J x q)).mp hlt
  exact (lt_irrefl _) ((H.threshold_gt (threshold_nonneg φ J x q)).mpr ⟨h1,H.transitive h2 h⟩)

theorem continuous_threshold (x : M) : Continuous (threshold φ J x) := by
  rw [OrderTopology.continuous_iff]
  intro a
  constructor
  · by_cases ha : a < 0
    · rw [eq_univ_of_forall (fun p => show p ∈ threshold φ J x ⁻¹' Ioi a from
        ha.trans_le (threshold_nonneg φ J x p))]
      exact isOpen_univ
    rw [show threshold φ J x ⁻¹' Ioi a = {p | a < 1} ∩ {p | R (φ a x) p} from
      Set.ext fun _ => H.threshold_gt (not_lt.mp ha)]
    exact isOpen_const.inter (H.future_open _)
  · apply isOpen_iff_mem_nhds.mpr
    intro p hp
    change threshold φ J x p < a at hp
    obtain ⟨s,hs,hsa⟩ := exists_between hp
    have hs0 : 0 ≤ s := (threshold_nonneg φ J x p).trans hs.le
    by_cases hs1 : s ≤ 1
    · have hn : ¬ J (φ s x) p := by
        intro h
        exact hs.not_ge (le_csSup ⟨1,samples_bounded φ J x p⟩
          (mem_insert_of_mem _ (show s ∈ {s ∈ Icc (0 : ℝ) 1 | J (φ s x) p} from
            ⟨⟨hs0,hs1⟩,h⟩)))
      have hcl : IsClosed {q | J (φ s x) q} :=
        H.closed.preimage (continuous_const.prodMk continuous_id)
      filter_upwards [hcl.isOpen_compl.mem_nhds hn] with q hq
      have hle : threshold φ J x q ≤ s :=
        le_of_not_gt fun h => hq (H.causal ((H.threshold_gt hs0).mp h).2)
      exact hle.trans_lt hsa
    · exact Filter.Eventually.of_forall fun q =>
        (threshold_le_one φ J x q).trans_lt ((not_le.mp hs1).trans hsa)

theorem threshold_past (x p : M) :
    ∀ᶠ t in atBot, threshold φ J x (φ t p) = 0 := by
  obtain ⟨s,hs⟩ := H.escape x p
  filter_upwards [eventually_lt_atBot s] with t ht
  refine le_antisymm (le_of_not_gt ?_) (threshold_nonneg _ _ _ _)
  exact fun h => hs (H.causal (H.transitive ((H.threshold_pos _ _).mp h) (H.timelike p t s ht)))

end ClockData
end PseudoRiemannian.Penrose
