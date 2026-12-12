import PseudoRiemannian.Matter.EnergyConditions.PenroseFuture
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# From a negative integrated second variation to a timelike competitor

For an uncorrected second derivative Q of half the squared speed, introduce
a longitudinal acceleration with pairing b. Choosing b' = average(Q) − Q
preserves both endpoints and makes the corrected derivative constant.
Compactness then supplies a *single* positive variation parameter giving
a timelike curve on the entire closed segment. The geometric realization
of the prescribed jets by actual families is an explicit input.
-/

namespace PseudoRiemannian.Penrose

open Set Filter Topology

variable {T : ℝ} {Q : ℝ → ℝ}

/-- Redistribute the second variation without moving either endpoint. -/
theorem exists_longitudinal_correction (hT : 0 < T) (hQ : ContinuousOn Q (Icc 0 T)) :
    ∃ b : ℝ → ℝ, ContDiff ℝ 1 b ∧ b 0 = 0 ∧ b T = 0 ∧
      ∀ t ∈ Icc 0 T, Q t + deriv b t = (∫ s in (0 : ℝ)..T, Q s) / T := by
  let m := (∫ s in (0 : ℝ)..T, Q s) / T
  let R : ℝ → ℝ := fun t => Q (max 0 (min T t))
  have hc : Continuous R :=
    hQ.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      (fun t => ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩)
  have hR (t : ℝ) (ht : t ∈ Icc 0 T) : R t = Q t := by
    simp only [R, min_eq_right ht.2, max_eq_right ht.1]
  let b (t : ℝ) := m * t - ∫ s in (0 : ℝ)..t, R s
  have hb (t : ℝ) : HasDerivAt b (m - R t) t := by
    have hd : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, R s) (R t) t :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    have h := ((hasDerivAt_id' t).const_mul m).sub hd
    rw [mul_one] at h
    exact h
  refine ⟨b, contDiff_one_iff_deriv.mpr ⟨fun t => (hb t).differentiableAt, ?_⟩,
    by simp [b], ?_, ?_⟩
  · exact (continuous_const.sub hc).congr fun t => (hb t).deriv.symm
  · have he : EqOn R Q (uIcc 0 T) := by
      rw [uIcc_of_le hT.le]; exact fun t ht => hR t ht
    unfold b m
    rw [intervalIntegral.integral_congr he, div_mul_cancel₀ _ hT.ne', sub_self]
  · intro t ht
    rw [(hb t).deriv, hR t ht]
    change Q t + (m - Q t) = m
    ring

/-- Compactness converts local conditions near each (0,t) into a uniform
interval of variation parameters. -/
theorem uniform_variation_parameter {P : ℝ × ℝ → Prop}
    (h : ∀ t ∈ Icc 0 T, ∀ᶠ p in 𝓝 ((0 : ℝ), t), P p) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 T, P (ε,t) := by
  have he : ({0} : Set ℝ) ×ˢ Icc 0 T ⊆ interior {p | P p} := by
    rintro ⟨ε,t⟩ ⟨hε,ht⟩
    obtain rfl : ε = 0 := hε
    exact mem_interior_iff_mem_nhds.mpr (h t ht)
  obtain ⟨u, v, hu, _, hu0, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior he
  filter_upwards [hu.mem_nhds (hu0 (mem_singleton 0))] with ε hε t ht
  exact interior_subset (huv ⟨hε, hv ht⟩)

/-- For fixed t, a strictly negative second derivative on an interval
forces a strict local maximum at the stationary left endpoint. -/
private theorem negative_on_segment {f : ℝ → ℝ} {u : ℝ}
    (hu : 0 < u) (h0 : f 0 = 0) (h1 : HasDerivAt f 0 0)
    (h2 : ∀ z ∈ Icc 0 u, deriv (deriv f) z < 0) : f u < 0 := by
  have hanti : StrictAntiOn (deriv f) (Icc 0 u) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun z hz => (differentiableAt_of_deriv_ne_zero
        (h2 z hz).ne).continuousAt.continuousWithinAt)
      (fun z hz => h2 z (interior_subset hz))
  have hneg (z : ℝ) (hz : z ∈ Icc 0 u) (hp : 0 < z) : deriv f z < 0 :=
    (hanti (left_mem_Icc.mpr hu.le) hz hp).trans_eq h1.deriv
  have hc : ContinuousOn f (Icc 0 u) := by
    intro z hz
    rcases hz.1.eq_or_lt with rfl | hp
    · exact h1.continuousAt.continuousWithinAt
    exact (differentiableAt_of_deriv_ne_zero (hneg z hz hp).ne).continuousAt.continuousWithinAt
  have ha := strictAntiOn_of_deriv_neg (convex_Icc _ _) hc (fun z hz =>
    hneg z (interior_subset hz) (by rw [interior_Icc] at hz; exact hz.1))
  exact (ha (left_mem_Icc.mpr hu.le) (right_mem_Icc.mpr hu.le) hu).trans_eq h0

/-- A second jet in the variation parameter, uniformly controlled by
joint continuity of the second derivative along the unvaried curve. -/
structure EnergyJet (T : ℝ) (Q : ℝ → ℝ) (E : ℝ → ℝ → ℝ) : Prop where
  value : ∀ t ∈ Icc 0 T, E 0 t = 0
  first : ∀ t ∈ Icc 0 T, HasDerivAt (fun ε => E ε t) 0 0
  second : ∀ t ∈ Icc 0 T, HasDerivAt (deriv (fun ε => E ε t)) (Q t) 0
  continuous : ∀ t ∈ Icc 0 T, ContinuousAt
    (fun p : ℝ × ℝ => deriv (deriv (fun ε => E ε p.2)) p.1) (0,t)

/-- Compactness is essential here. All points of the deformed segment
use the same small positive variation parameter. -/
theorem EnergyJet.uniform_neg {E : ℝ → ℝ → ℝ} (h : EnergyJet T Q E)
    (hneg : ∀ t ∈ Icc 0 T, Q t < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T, E ε t < 0 := by
  have hn : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 T,
      deriv (deriv (fun u => E u t)) ε < 0 := by
    apply uniform_variation_parameter (P := fun p =>
      deriv (deriv (fun u => E u p.2)) p.1 < 0)
    intro t ht
    exact (h.continuous t ht).eventually_lt continuousAt_const
      ((h.second t ht).deriv.trans_lt (hneg t ht))
  obtain ⟨⟨a,b⟩, ⟨ha,hb⟩, hi⟩ := (nhds_basis_Ioo (0 : ℝ)).mem_iff.mp hn
  filter_upwards [Ioo_mem_nhdsGT hb] with ε hε t ht
  exact negative_on_segment (f := fun u => E u t) hε.1 (h.value t ht) (h.first t ht)
    (fun z hz => hi ⟨ha.trans_le hz.1, hz.2.trans_lt hε.2⟩ t ht)

namespace SplitAtlas

variable {X : Type*} [TopologicalSpace X] {ι : Type*} (A : SplitAtlas X ι)
  {S : Set (ℝ × X)} {q : ℝ × X}

/-- Families starting on S and ending at q, with half squared speed E
measured in the covering atlas. Only timelike tangents must be future
directed since a spacelike vector need not agree in sign across charts. -/
structure VariationFamily (S : Set (ℝ × X)) (q : ℝ × X) (T : ℝ)
    (c : ℝ → ℝ → ℝ × X) (E : ℝ → ℝ → ℝ) : Prop where
  endpoints : ∀ᶠ ε in 𝓝 (0 : ℝ), c ε 0 ∈ S ∧ c ε T = q
  regular : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 T, ContinuousAt (c ε) t ∧
    ∀ i, c ε t ∈ (A.coord i).source →
      let z := A.coord i ∘ c ε
      ContDiffAt ℝ 1 z t ∧ (E ε t < 0 → (A.coframe i).IsFutureDirected (z t) (deriv z t)) ∧
        E ε t = (A.atlas.chart i).inner (z t) (deriv z t) (deriv z t) / 2

/-- Realizability of the second variation Q by a fixed-endpoint family. -/
def Competitor (S : Set (ℝ × X)) (q : ℝ × X) (T : ℝ) (Q : ℝ → ℝ) : Prop :=
  ∃ c E, A.VariationFamily S q T c E ∧ EnergyJet T Q E

theorem future_of_negative_jet (hT : 0 < T) (hc : A.Competitor S q T Q)
    (hneg : ∀ t ∈ Icc 0 T, Q t < 0) : q ∈ A.future S := by
  obtain ⟨c, E, hv, he⟩ := hc
  obtain ⟨ε, ⟨h0,hend⟩, hreg, hn⟩ := ((hv.endpoints.filter_mono nhdsWithin_le_nhds).and
    ((hv.regular.filter_mono nhdsWithin_le_nhds).and (he.uniform_neg hneg))).exists
  refine ⟨c ε 0, h0, .single ⟨c ε, 0, T, hT, rfl, hend, ?_⟩⟩
  intro t ht
  obtain ⟨hc, hs⟩ := hreg t ht
  refine ⟨hc, fun i hi => ?_⟩
  obtain ⟨hd, hf, heq⟩ := hs i hi
  refine ⟨hd, ?_, hf (hn t ht)⟩
  have h := hn t ht
  rw [heq] at h
  unfold MetricField.IsTimelike
  linarith only [h]

/-- A negative integrated second variation produces a timelike competitor
if longitudinal corrections can be realized by variations of the curve. -/
theorem future_of_integral_neg (hT : 0 < T) (hQ : ContinuousOn Q (Icc 0 T))
    (hvar : ∀ b : ℝ → ℝ, ContDiff ℝ 1 b → b 0 = 0 → b T = 0 →
      A.Competitor S q T (fun t => Q t + deriv b t))
    (hneg : (∫ t in (0 : ℝ)..T, Q t) < 0) : q ∈ A.future S := by
  obtain ⟨b, hb, h0, hend, hcorr⟩ := exists_longitudinal_correction hT hQ
  apply A.future_of_negative_jet hT (hvar b hb h0 hend)
  intro t ht
  exact (hcorr t ht).trans_lt (div_neg_of_neg_of_pos hneg hT)

/-- Achronality forces a nonnegative integrated second variation. -/
theorem integral_nonneg_of_competitors (hT : 0 < T) (hq : q ∉ A.future S)
    (hQ : ContinuousOn Q (Icc 0 T))
    (hvar : ∀ b : ℝ → ℝ, ContDiff ℝ 1 b → b 0 = 0 → b T = 0 →
      A.Competitor S q T (fun t => Q t + deriv b t)) :
    0 ≤ ∫ t in (0 : ℝ)..T, Q t :=
  not_lt.mp fun hn => hq (A.future_of_integral_neg hT hQ hvar hn)

end SplitAtlas
end PseudoRiemannian.Penrose
