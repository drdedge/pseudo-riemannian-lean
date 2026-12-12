import PseudoRiemannian.Matter.EnergyConditions.PenroseNextCausalCurve
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Locally Lipschitz causal curves on the event space -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

/-- At a differentiability point, the velocity is future causal or zero in
every chart containing the event. Zero velocity allows a pause. -/
def LipschitzCausalVelocity (γ : ℝ → M) (t : ℝ) : Prop :=
  ∀ i, γ t ∈ (A.coord i).source →
    let c := A.coord i ∘ γ
    DifferentiableAt ℝ c t ∧
      (deriv c t = 0 ∨
        (A.atlas.chart i).IsCausal (c t) (deriv c t) ∧
          (A.coframe i).IsFutureDirected (c t) (deriv c t))

/-- A continuous arc whose coordinate representatives are locally Lipschitz
on the parameter interval and whose velocity is future causal almost
everywhere. The velocity test uses only interior points of the interval. -/
structure LipschitzCausalArc (γ : ℝ → M) (a b : ℝ) : Prop where
  continuousOn : ContinuousOn γ (Icc a b)
  locallyLipschitz : ∀ t ∈ Icc a b, ∀ i, γ t ∈ (A.coord i).source →
    ∃ K, ∃ U ∈ 𝓝 t, LipschitzOnWith K (A.coord i ∘ γ) (Icc a b ∩ U)
  velocity : ∀ᵐ t : ℝ ∂volume, t ∈ Ioo a b → A.LipschitzCausalVelocity γ t

/-- The causal relation defined by a single locally Lipschitz arc. -/
def LipschitzReaches (p q : M) : Prop :=
  ∃ (γ : ℝ → M) (a b : ℝ), a ≤ b ∧ γ a = p ∧ γ b = q ∧
    A.LipschitzCausalArc γ a b

theorem LipschitzCausalArc.locallyLipschitzOn_chart {γ : ℝ → M} {a b : ℝ}
    (h : A.LipschitzCausalArc γ a b) (i : ι) :
    LocallyLipschitzOn (Icc a b ∩ γ ⁻¹' (A.coord i).source) (A.coord i ∘ γ) := by
  intro t ht
  obtain ⟨K, U, hU, hL⟩ := h.locallyLipschitz t ht.1 i ht.2
  refine ⟨K, Icc a b ∩ U, ?_, hL⟩
  exact mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hU))
    (fun _ hx => ⟨hx.1.1, hx.2⟩)

theorem lipschitzCausalArc_of_futureCausalAt {γ : ℝ → M} {a b : ℝ}
    (h : ∀ t ∈ Icc a b, A.FutureCausalAt γ t) : A.LipschitzCausalArc γ a b := by
  refine ⟨fun t ht => (h t ht).1.continuousWithinAt, ?_, ?_⟩
  · intro t ht i hi
    obtain ⟨K, U, hU, hL⟩ := ((h t ht).2 i hi).1.exists_lipschitzOnWith
    exact ⟨K, U, hU, hL.mono inter_subset_right⟩
  · exact Eventually.of_forall fun t ht i hi => by
      obtain ⟨hc, hn, hf⟩ := (h t ⟨ht.1.le, ht.2.le⟩).2 i hi
      exact ⟨hc.differentiableAt one_ne_zero, Or.inr ⟨hn, hf⟩⟩

theorem lipschitzReaches_refl (p : M) : A.LipschitzReaches p p := by
  refine ⟨fun _ => p, 0, 0, le_rfl, rfl, rfl, continuousOn_const, ?_, ?_⟩
  · intro t _ i _
    exact ⟨0, univ, univ_mem, LipschitzOnWith.of_dist_le_mul (by simp)⟩
  · simp

private theorem velocity_congr {γ δ : ℝ → M} {t : ℝ} (h : γ =ᶠ[𝓝 t] δ)
    (hδ : A.LipschitzCausalVelocity δ t) : A.LipschitzCausalVelocity γ t := by
  intro i hi
  have he := h.eq_of_nhds
  have hc : A.coord i ∘ γ =ᶠ[𝓝 t] A.coord i ∘ δ := h.fun_comp (A.coord i)
  have hv := hδ i (he ▸ hi)
  have hd := hv.1.hasDerivAt.congr_of_eventuallyEq hc
  exact ⟨hd.differentiableAt, by simpa only [hc.eq_of_nhds, hd.deriv] using hv.2⟩

theorem LipschitzCausalArc.translate {γ : ℝ → M} {a b : ℝ}
    (h : A.LipschitzCausalArc γ a b) (s : ℝ) :
    A.LipschitzCausalArc (fun t => γ (t + s)) (a - s) (b - s) := by
  have hmap : MapsTo (fun t => t + s) (Icc (a - s) (b - s)) (Icc a b) := by
    intro t ht
    exact ⟨sub_le_iff_le_add.mp ht.1, le_sub_iff_add_le.mp ht.2⟩
  have hcon : Continuous (fun t : ℝ => t + s) := continuous_id.add continuous_const
  refine ⟨h.continuousOn.comp hcon.continuousOn hmap, ?_, ?_⟩
  · intro t ht i hi
    obtain ⟨K, U, hU, hL⟩ := h.locallyLipschitz (t + s) (hmap ht) i hi
    refine ⟨K, (fun r => r + s) ⁻¹' U, hcon.continuousAt hU, ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simpa only [Function.comp_apply, Real.dist_eq, add_sub_add_right_eq_sub] using
      hL.dist_le_mul (x + s) ⟨hmap hx.1, hx.2⟩ (y + s) ⟨hmap hy.1, hy.2⟩
  · have hp : MeasurePreserving (fun t : ℝ => t + s) volume volume :=
      measurePreserving_add_right volume s
    filter_upwards [hp.quasiMeasurePreserving.ae h.velocity] with t ht
    intro htab i hi
    have hti : t + s ∈ Ioo a b :=
      ⟨sub_lt_iff_lt_add.mp htab.1, lt_sub_iff_add_lt.mp htab.2⟩
    have hv := ht hti i hi
    have hd : HasDerivAt (A.coord i ∘ (fun u => γ (u + s)))
        (deriv (A.coord i ∘ γ) (t + s)) t := by
      have hd := hv.1.hasDerivAt.scomp t ((hasDerivAt_id' t).add_const s)
      rw [one_smul] at hd
      exact hd
    exact ⟨hd.differentiableAt, by simpa only [hd.deriv, Function.comp_apply] using hv.2⟩

private theorem interval_union {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Icc a b ∪ Icc b c = Icc a c := by
  ext x
  constructor
  · rintro (hx | hx)
    · exact ⟨hx.1, hx.2.trans hbc⟩
    · exact ⟨hab.trans hx.1, hx.2⟩
  · intro hx
    rcases le_total x b with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨h, hx.2⟩

private theorem lipschitzOnWith_interval_union {E : Type*} [PseudoMetricSpace E]
    {f : ℝ → E} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {U : Set ℝ} (hb : b ∈ U) {K : ℝ≥0}
    (hl : LipschitzOnWith K f (Icc a b ∩ U))
    (hr : LipschitzOnWith K f (Icc b c ∩ U)) :
    LipschitzOnWith K f (Icc a c ∩ U) := by
  have hcross (x) (hx : x ∈ Icc a b ∩ U) (y) (hy : y ∈ Icc b c ∩ U) :
      dist (f x) (f y) ≤ K * dist x y := by
    have hd : dist x b + dist b y = dist x y := by
      simp only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.1.2),
        abs_of_nonpos (sub_nonpos.mpr hy.1.1),
        abs_of_nonpos (sub_nonpos.mpr (hx.1.2.trans hy.1.1))]
      ring
    calc
      dist (f x) (f y) ≤ dist (f x) (f b) + dist (f b) (f y) := dist_triangle _ _ _
      _ ≤ K * dist x b + K * dist b y := add_le_add
        (hl.dist_le_mul x hx b ⟨⟨hab, le_rfl⟩, hb⟩)
        (hr.dist_le_mul b ⟨⟨le_rfl, hbc⟩, hb⟩ y hy)
      _ = K * dist x y := by rw [← mul_add, hd]
  rw [← interval_union hab hbc, union_inter_distrib_right]
  refine LipschitzOnWith.of_dist_le_mul ?_
  rintro x (hx | hx) y (hy | hy)
  · exact hl.dist_le_mul x hx y hy
  · exact hcross x hx y hy
  · rw [dist_comm (f x) (f y), dist_comm x y]
    exact hcross y hy x hx
  · exact hr.dist_le_mul x hx y hy

/-- Concatenation at a common parameter creates no requirement on the
one-sided velocities at the joining point. -/
theorem LipschitzCausalArc.append {γ δ : ℝ → M} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hγ : A.LipschitzCausalArc γ a b)
    (hδ : A.LipschitzCausalArc δ b c) (he : γ b = δ b) :
    A.LipschitzCausalArc (fun t => if t ≤ b then γ t else δ t) a c := by
  let f (t : ℝ) := if t ≤ b then γ t else δ t
  have el : EqOn f γ (Icc a b) := fun _ ht => ite_eq_left ht.2
  have er : EqOn f δ (Icc b c) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h
    · simpa only [f, ite_eq_left le_rfl] using he
    · exact ite_eq_right h.not_ge
  refine ⟨?_, ?_, ?_⟩
  · rw [← interval_union hab hbc]
    exact (hγ.continuousOn.congr el).union_of_isClosed (hδ.continuousOn.congr er)
      isClosed_Icc isClosed_Icc
  · intro t ht i hi
    have local_on {u v : ℝ} {g : ℝ → M} (hg : A.LipschitzCausalArc g u v)
        (hfg : EqOn f g (Icc u v)) (ht' : t ∈ Icc u v) :
        ∃ K, ∃ U ∈ 𝓝 t, LipschitzOnWith K (A.coord i ∘ f) (Icc u v ∩ U) := by
      obtain ⟨K, U, hU, hL⟩ := hg.locallyLipschitz t ht' i (hfg ht' ▸ hi)
      refine ⟨K, U, hU, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
      simpa only [Function.comp_apply, hfg hx.1, hfg hy.1] using hL.dist_le_mul x hx y hy
    rcases lt_trichotomy t b with h | rfl | h
    · obtain ⟨K, U, hU, hL⟩ := local_on hγ el ⟨ht.1, h.le⟩
      exact ⟨K, U ∩ Iio b, inter_mem hU (Iio_mem_nhds h),
        hL.mono fun _ hx => ⟨⟨hx.1.1, hx.2.2.le⟩, hx.2.1⟩⟩
    · obtain ⟨K, U, hU, hL⟩ := local_on hγ el ⟨hab, le_rfl⟩
      obtain ⟨J, V, hV, hR⟩ := local_on hδ er ⟨le_rfl, hbc⟩
      have hw := inter_mem hU hV
      refine ⟨max K J, U ∩ V, hw, lipschitzOnWith_interval_union hab hbc
        (f := A.coord i ∘ f) (mem_of_mem_nhds hw) ?_ ?_⟩
      · exact (hL.mono (s := Icc a t ∩ (U ∩ V)) fun _ hx => ⟨hx.1, hx.2.1⟩).weaken
          (le_max_left _ _)
      · exact (hR.mono (s := Icc t c ∩ (U ∩ V)) fun _ hx => ⟨hx.1, hx.2.2⟩).weaken
          (le_max_right _ _)
    · obtain ⟨K, U, hU, hL⟩ := local_on hδ er ⟨h.le, ht.2⟩
      exact ⟨K, U ∩ Ioi b, inter_mem hU (Ioi_mem_nhds h),
        hL.mono fun _ hx => ⟨⟨hx.2.2.le, hx.1.2⟩, hx.2.1⟩⟩
  · have hb : ∀ᵐ t : ℝ ∂volume, t ≠ b := by
      rw [ae_iff]
      simp
    filter_upwards [hγ.velocity, hδ.velocity, hb] with t hl hr hne
    intro ht
    rcases lt_or_gt_of_ne hne with h | h
    · apply A.velocity_congr (δ := γ) _ (hl ⟨ht.1, h⟩)
      filter_upwards [Iio_mem_nhds h] with x hx using ite_eq_left (mem_Iio.mp hx).le
    · apply A.velocity_congr (δ := δ) _ (hr ⟨h, ht.2⟩)
      filter_upwards [Ioi_mem_nhds h] with x hx using ite_eq_right (mem_Ioi.mp hx).not_ge

theorem LipschitzReaches.trans {p q r : M}
    (hpq : A.LipschitzReaches p q) (hqr : A.LipschitzReaches q r) :
    A.LipschitzReaches p r := by
  obtain ⟨γ, a, b, hab, hpa, hqb, hγ⟩ := hpq
  obtain ⟨δ, c, d, hcd, hqc, hrd, hδ⟩ := hqr
  let s := c - b
  have hc : c - s = b := by dsimp [s]; ring
  have he : γ b = δ (b + s) := by
    rw [hqb, ← hqc, show b + s = c by dsimp [s]; ring]
  have hd : b ≤ d - s := hc ▸ sub_le_sub_right hcd s
  have ht := hδ.translate A s
  rw [hc] at ht
  refine ⟨fun t => if t ≤ b then γ t else δ (t + s), a, d - s, hab.trans hd,
    by simpa only [ite_eq_left hab] using hpa, ?_, hγ.append A hab hd ht he⟩
  change (if d - s ≤ b then γ (d - s) else δ (d - s + s)) = r
  rcases hd.eq_or_lt with h | h
  · rw [← h, ite_eq_left le_rfl, he, h, sub_add_cancel, hrd]
  · rw [ite_eq_right h.not_ge, sub_add_cancel, hrd]

/-- A finite piecewise C¹ causal chain is represented by one locally
Lipschitz causal curve, even at its corners. -/
theorem lipschitzReaches_of_curveReaches {p q : M} (h : A.CurveReaches p q) :
    A.LipschitzReaches p q := by
  induction h with
  | refl => exact A.lipschitzReaches_refl _
  | tail _ hp ih =>
    obtain ⟨γ, a, b, hab, ha, hb, hγ⟩ := hp
    exact ih.trans A ⟨γ, a, b, hab.le, ha, hb, A.lipschitzCausalArc_of_futureCausalAt hγ⟩

theorem lipschitzReaches_of_reaches {p q : M} (h : A.Reaches p q) :
    A.LipschitzReaches p q :=
  A.lipschitzReaches_of_curveReaches (A.curveReaches_of_reaches h)

theorem reaches_antisymm_of_lipschitzReaches
    (h : ∀ p q, A.LipschitzReaches p q → A.LipschitzReaches q p → p = q)
    (p q : M) (hpq : A.Reaches p q) (hqp : A.Reaches q p) : p = q :=
  h p q (A.lipschitzReaches_of_reaches hpq) (A.lipschitzReaches_of_reaches hqp)

end PseudoRiemannian.Penrose.SpacetimeAtlas
