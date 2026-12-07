import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bang-to-crunch ODE solutions and time-of-flight change of variables

This file constructs `C^2` bang-to-crunch solutions of the Friedmann-type ODE
`a(t)^2 * (a'(t))^2 = P(a(t))` on `(0, 2 * t_m)` and proves the associated
change-of-variables integral formula:

* `intervalIntegrable_div_sqrt_of_simple_zeros`: integrability of `x ↦ x / √(P x)` on `[0, a_m]`
  when `P` has a simple zero at `a_m` (`P a_m = 0`, `P' a_m < 0`) and either `P 0 > 0` or a
  simple zero at `0` (`P 0 = 0`, `P' 0 > 0`).
* `timeOfFlight`, `halfPeriod`: the time-of-flight map `T(u) = ∫ x in 0..u, x / √(P x)` and
  half-period `t_m = T(a_m)`, together with positivity, strict monotonicity, continuity, and
  differentiability (`halfPeriod_pos`, `strictMonoOn_timeOfFlight`, `continuousOn_timeOfFlight`,
  `hasDerivAt_timeOfFlight`).
* `risingScaleFactor`, `bangToCrunchScaleFactor`, `exists_bang_to_crunch_solution`,
  `exists_bang_to_crunch_solution_of_simple_zeros`: existence of a symmetric `C^2` bang-to-crunch
  solution `a` on `(0, 2 * t_m)` satisfying `a^2 (a')^2 = P(a)`, with `a(0) = a(2 t_m) = 0`,
  `a(t_m) = a_m`, `a' > 0` on `(0, t_m)`, `a'(t_m) = 0`, `a' < 0` on `(t_m, 2 t_m)`.
* `bang_to_crunch_integral_change_of_vars`: for `f` continuous on `[0, a_m]`,
  `∫ t in 0..(2 * t_m), f (a t) = 2 * ∫ u in 0..a_m, f u * u / √(P u)`.
-/

open MeasureTheory Set Filter Topology
open scoped Interval

namespace PseudoRiemannian.Analysis

/-! ### Part 1: Integrability at simple-zero endpoints -/

private lemma continuousOn_div_sqrt_Ioo {a_m : ℝ} {P : ℝ → ℝ}
    (hP_cont : ContinuousOn P (Set.Icc 0 a_m))
    (hP_pos : ∀ x ∈ Set.Ioo 0 a_m, 0 < P x) :
    ContinuousOn (fun x => x / Real.sqrt (P x)) (Set.Ioo 0 a_m) := by
  refine continuousOn_id.div ?_ ?_
  · exact Real.continuous_sqrt.comp_continuousOn (hP_cont.mono Set.Ioo_subset_Icc_self)
  · intro x hx
    exact (Real.sqrt_pos.mpr (hP_pos x hx)).ne'

private lemma aestronglyMeasurable_div_sqrt_Ioc {a_m b c : ℝ} {P : ℝ → ℝ}
    (hP_cont : ContinuousOn P (Set.Icc 0 a_m))
    (hP_pos : ∀ x ∈ Set.Ioo 0 a_m, 0 < P x)
    (hb : 0 ≤ b) (hc : c ≤ a_m) :
    AEStronglyMeasurable (fun x => x / Real.sqrt (P x)) (volume.restrict (Set.Ioc b c)) := by
  have hcont : ContinuousOn (fun x => x / Real.sqrt (P x)) (Set.Ioo b c) :=
    (continuousOn_div_sqrt_Ioo hP_cont hP_pos).mono fun x hx =>
      ⟨lt_of_le_of_lt hb hx.1, lt_of_lt_of_le hx.2 hc⟩
  have hm : AEStronglyMeasurable (fun x => x / Real.sqrt (P x)) (volume.restrict (Set.Ioo b c)) :=
    hcont.aestronglyMeasurable measurableSet_Ioo
  have hEq : volume.restrict (Set.Ioc b c) = volume.restrict (Set.Ioo b c) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  rwa [hEq]

/-- If `P` is continuous on `[0, a_m]`, strictly positive on `(0, a_m)`, has a simple zero at
`a_m` (`P a_m = 0` with left derivative `d_m < 0`), and near `0` either `P 0 > 0` or `P` has a
simple zero at `0` (`P 0 = 0` with right derivative `d₀ > 0`), then `x ↦ x / √(P x)` is
interval-integrable on `[0, a_m]`. -/
theorem intervalIntegrable_div_sqrt_of_simple_zeros {a_m d_m : ℝ} {P : ℝ → ℝ}
    (ha_m : 0 < a_m)
    (hP_cont : ContinuousOn P (Set.Icc 0 a_m))
    (hP_pos : ∀ x ∈ Set.Ioo 0 a_m, 0 < P x)
    (hP_am : P a_m = 0)
    (hd_m : d_m < 0)
    (hP_am_deriv : HasDerivWithinAt P d_m (Set.Iic a_m) a_m)
    (h0 : 0 < P 0 ∨ (P 0 = 0 ∧ ∃ d₀ : ℝ, 0 < d₀ ∧ HasDerivWithinAt P d₀ (Set.Ici 0) 0)) :
    IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume 0 a_m := by
  -- Step 1: Find `δ₂ ∈ (0, a_m)` such that `P x ≥ (-d_m / 2) * (a_m - x)` on `(δ₂, a_m)`.
  have hslope_am : Tendsto (fun x => (P x - P a_m) / (x - a_m)) (𝓝[Set.Iio a_m] a_m) (𝓝 d_m) := by
    have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hP_am_deriv
    have hsub : Set.Iio a_m ⊆ Set.Iic a_m \ {a_m} := fun _ hx =>
      ⟨le_of_lt (Set.mem_Iio.mp hx), ne_of_lt (Set.mem_Iio.mp hx)⟩
    exact (h1.mono_left (nhdsWithin_mono a_m hsub)).congr fun x => by
      simp [slope_def_field]
  have h_ev_am : ∀ᶠ x in 𝓝[Set.Iio a_m] a_m, (P x - P a_m) / (x - a_m) < d_m / 2 :=
    hslope_am.eventually (Iio_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev_am
  rcases h_ev_am with ⟨r₂, hr₂_pos, hr₂⟩
  set δ₂ : ℝ := max (a_m / 2) (a_m - r₂ / 2)
  have hδ₂_pos : 0 < δ₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hδ₂_lt : δ₂ < a_m := max_lt (by linarith) (by linarith)
  have hP_lb_am : ∀ x ∈ Set.Ioo δ₂ a_m, (-d_m / 2) * (a_m - x) ≤ P x := by
    intro x hx
    have hdist : dist x a_m < r₂ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
      have h1 : a_m - r₂ / 2 < x := lt_of_le_of_lt (le_max_right _ _) hx.1
      linarith
    have hlt := hr₂ hdist hx.2
    rw [hP_am, sub_zero] at hlt
    have hneg : x - a_m < 0 := sub_neg.mpr hx.2
    have hmul : P x > (d_m / 2) * (x - a_m) := (div_lt_iff_of_neg hneg).mp hlt
    linarith
  -- Step 2: Integrability on `[δ₂, a_m]` by comparison with `C * (a_m - x) ^ (-1/2)`.
  have hInt_right : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume δ₂ a_m := by
    let c_m : ℝ := -d_m / 2
    have hc_m : 0 < c_m := by dsimp only [c_m]; linarith
    set C : ℝ := a_m / Real.sqrt c_m
    have hdom_rpow : IntervalIntegrable (fun x => (a_m - x) ^ (-(1 / 2 : ℝ))) volume δ₂ a_m := by
      have h1 : IntervalIntegrable (fun y : ℝ => y ^ (-(1 / 2 : ℝ))) volume (a_m - a_m) (a_m - δ₂) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      simpa using (h1.comp_sub_left a_m).symm
    have hdom : IntervalIntegrable (fun x => C * (a_m - x) ^ (-(1 / 2 : ℝ))) volume δ₂ a_m :=
      hdom_rpow.const_mul C
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ₂_lt.le] at hdom ⊢
    refine hdom.mono' (aestronglyMeasurable_div_sqrt_Ioc hP_cont hP_pos hδ₂_pos.le le_rfl) ?_
    have hae : ∀ᵐ x ∂(volume.restrict (Set.Ioc δ₂ a_m)), x ∈ Set.Ioo δ₂ a_m := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton a_m)] with x hx hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 (Set.mem_compl_singleton_iff.mp hx)⟩
    filter_upwards [hae] with x hx
    have hx_pos : 0 < x := lt_trans hδ₂_pos hx.1
    have hax_pos : 0 < a_m - x := sub_pos.mpr hx.2
    rw [Real.norm_of_nonneg (div_nonneg hx_pos.le (Real.sqrt_nonneg _))]
    have hlb : Real.sqrt (c_m * (a_m - x)) ≤ Real.sqrt (P x) :=
      Real.sqrt_le_sqrt (hP_lb_am x hx)
    have h1 : x / Real.sqrt (P x) ≤ a_m / Real.sqrt (c_m * (a_m - x)) := by
      calc x / Real.sqrt (P x)
          ≤ a_m / Real.sqrt (P x) :=
            div_le_div_of_nonneg_right hx.2.le (Real.sqrt_nonneg _)
        _ ≤ a_m / Real.sqrt (c_m * (a_m - x)) :=
            div_le_div_of_nonneg_left ha_m.le (Real.sqrt_pos.mpr (mul_pos hc_m hax_pos)) hlb
    have h2 : a_m / Real.sqrt (c_m * (a_m - x)) = C * (a_m - x) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_mul hc_m.le, ← div_div, Real.rpow_neg hax_pos.le, ← Real.sqrt_eq_rpow,
        div_eq_mul_inv]
    linarith
  -- Step 3: Integrability on `[0, δ₂]`.
  have hInt_left : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume 0 δ₂ := by
    rcases h0 with hP0_pos | ⟨hP0_zero, d₀, hd₀_pos, hP0_deriv⟩
    · -- Case A: `P 0 > 0`, so integrand is continuous on `[0, δ₂]`.
      have hcont : ContinuousOn (fun x => x / Real.sqrt (P x)) (Set.Icc 0 δ₂) := by
        refine continuousOn_id.div ?_ ?_
        · exact Real.continuous_sqrt.comp_continuousOn
            (hP_cont.mono (Set.Icc_subset_Icc_right hδ₂_lt.le))
        · intro x hx
          rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
          · exact (Real.sqrt_pos.mpr hP0_pos).ne'
          · exact (Real.sqrt_pos.mpr (hP_pos x ⟨hx_pos, lt_of_le_of_lt hx.2 hδ₂_lt⟩)).ne'
      exact hcont.intervalIntegrable_of_Icc hδ₂_pos.le
    · -- Case B: `P 0 = 0` and `P'(0+) = d₀ > 0`, so `x / √(P x)` is bounded on `(0, δ₁]`.
      have hslope_0 : Tendsto (fun x => (P x - P 0) / (x - 0)) (𝓝[Set.Ioi 0] 0) (𝓝 d₀) := by
        have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hP0_deriv
        have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ici 0 \ {0} := fun _ hx =>
          ⟨le_of_lt (Set.mem_Ioi.mp hx), ne_of_gt (Set.mem_Ioi.mp hx)⟩
        exact (h1.mono_left (nhdsWithin_mono 0 hsub)).congr fun x => by
          simp [slope_def_field]
      have h_ev_0 : ∀ᶠ x in 𝓝[Set.Ioi 0] 0, d₀ / 2 < (P x - P 0) / (x - 0) :=
        hslope_0.eventually (Ioi_mem_nhds (by linarith))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev_0
      rcases h_ev_0 with ⟨r₁, hr₁_pos, hr₁⟩
      set δ₁ : ℝ := min (δ₂ / 2) (r₁ / 2)
      have hδ₁_pos : 0 < δ₁ := lt_min (by linarith) (by linarith)
      have hδ₁_lt : δ₁ < δ₂ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hInt_0_δ₁ : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume 0 δ₁ := by
        set M : ℝ := Real.sqrt δ₁ / Real.sqrt (d₀ / 2)
        have hdom : IntervalIntegrable (fun _ : ℝ => M) volume 0 δ₁ := intervalIntegrable_const
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ₁_pos.le] at hdom ⊢
        refine hdom.mono'
          (aestronglyMeasurable_div_sqrt_Ioc hP_cont hP_pos le_rfl (hδ₁_lt.trans hδ₂_lt).le) ?_
        rw [ae_restrict_iff' measurableSet_Ioc]
        refine Filter.Eventually.of_forall fun x hx => ?_
        have hx_pos : 0 < x := hx.1
        have hdist : dist x 0 < r₁ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
          have h1 : x ≤ r₁ / 2 := le_trans hx.2 (min_le_right _ _)
          linarith
        have hgt := hr₁ hdist hx_pos
        rw [hP0_zero, sub_zero, sub_zero] at hgt
        have hP_lb : (d₀ / 2) * x ≤ P x := le_of_lt ((lt_div_iff₀ hx_pos).mp hgt)
        rw [Real.norm_of_nonneg (div_nonneg hx_pos.le (Real.sqrt_nonneg _))]
        have hsqrt_lb : Real.sqrt ((d₀ / 2) * x) ≤ Real.sqrt (P x) := Real.sqrt_le_sqrt hP_lb
        have hden_pos : 0 < Real.sqrt ((d₀ / 2) * x) :=
          Real.sqrt_pos.mpr (mul_pos (by positivity) hx_pos)
        calc x / Real.sqrt (P x)
            ≤ x / Real.sqrt ((d₀ / 2) * x) :=
              div_le_div_of_nonneg_left hx_pos.le hden_pos hsqrt_lb
          _ = Real.sqrt x / Real.sqrt (d₀ / 2) := by
              rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ d₀ / 2)]
              have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
              have hsx_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
              have hsd_ne : Real.sqrt (d₀ / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
              field_simp [hsx_ne, hsd_ne]
              linarith [hsq]
          _ ≤ M := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hx.2) (Real.sqrt_nonneg _)
      have hInt_δ₁_δ₂ : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume δ₁ δ₂ := by
        have hcont : ContinuousOn (fun x => x / Real.sqrt (P x)) (Set.Icc δ₁ δ₂) :=
          (continuousOn_div_sqrt_Ioo hP_cont hP_pos).mono fun x hx =>
            ⟨lt_of_lt_of_le hδ₁_pos hx.1, lt_of_le_of_lt hx.2 hδ₂_lt⟩
        exact hcont.intervalIntegrable_of_Icc hδ₁_lt.le
      exact hInt_0_δ₁.trans hInt_δ₁_δ₂
  exact hInt_left.trans hInt_right

/-! ### Part 2: Time-of-flight map -/

/-- The time-of-flight map `T(u) = ∫ x in 0..u, x / √(P x)`. -/
noncomputable def timeOfFlight (P : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..u, x / Real.sqrt (P x)

/-- The half-period `t_m = T(a_m)` from the big bang (`a = 0`) to turnaround (`a = a_m`). -/
noncomputable def halfPeriod (P : ℝ → ℝ) (a_m : ℝ) : ℝ :=
  timeOfFlight P a_m

@[simp]
lemma timeOfFlight_zero (P : ℝ → ℝ) : timeOfFlight P 0 = 0 :=
  intervalIntegral.integral_same

/-- `timeOfFlight P` is strictly increasing on `[0, a_m]`. -/
theorem strictMonoOn_timeOfFlight {a_m : ℝ} {P : ℝ → ℝ}
    (hP_cont : ContinuousOn P (Set.Icc 0 a_m))
    (hP_pos : ∀ x ∈ Set.Ioo 0 a_m, 0 < P x)
    (hInt : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume 0 a_m) :
    StrictMonoOn (timeOfFlight P) (Set.Icc 0 a_m) := by
  intro u hu v hv huv
  have hInt_uv : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume u v :=
    hInt.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hu.1 hu.2) (Set.mem_uIcc_of_le hv.1 hv.2))
  have hInt_0u : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume 0 u :=
    hInt.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hu.1 hu.2))
  have hdiff : timeOfFlight P v - timeOfFlight P u = ∫ x in u..v, x / Real.sqrt (P x) := by
    unfold timeOfFlight
    linarith [intervalIntegral.integral_add_adjacent_intervals hInt_0u hInt_uv]
  suffices hpos : 0 < ∫ x in u..v, x / Real.sqrt (P x) by linarith
  let c₁ : ℝ := (2 * u + v) / 3
  let c₂ : ℝ := (u + 2 * v) / 3
  have huc₁ : u < c₁ := by dsimp only [c₁]; linarith
  have hc₁c₂ : c₁ < c₂ := by dsimp only [c₁, c₂]; linarith
  have hc₂v : c₂ < v := by dsimp only [c₂]; linarith
  have hInt_uc₁ : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume u c₁ :=
    hInt_uv.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc_of_le huc₁.le (hc₁c₂.trans hc₂v).le))
  have hInt_c₁c₂ : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume c₁ c₂ :=
    hInt_uv.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc_of_le huc₁.le (hc₁c₂.trans hc₂v).le)
      (Set.mem_uIcc_of_le (huc₁.trans hc₁c₂).le hc₂v.le))
  have hInt_c₂v : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume c₂ v :=
    hInt_uv.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc_of_le (huc₁.trans hc₁c₂).le hc₂v.le) Set.right_mem_uIcc)
  have hsplit : ∫ x in u..v, x / Real.sqrt (P x) =
      (∫ x in u..c₁, x / Real.sqrt (P x)) +
      (∫ x in c₁..c₂, x / Real.sqrt (P x)) +
      (∫ x in c₂..v, x / Real.sqrt (P x)) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals hInt_uc₁ hInt_c₁c₂
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hInt_uc₁.trans hInt_c₁c₂) hInt_c₂v
    linarith
  have hnonneg_uc₁ : 0 ≤ ∫ x in u..c₁, x / Real.sqrt (P x) :=
    intervalIntegral.integral_nonneg huc₁.le fun x hx =>
      div_nonneg (le_trans hu.1 hx.1) (Real.sqrt_nonneg _)
  have hnonneg_c₂v : 0 ≤ ∫ x in c₂..v, x / Real.sqrt (P x) :=
    intervalIntegral.integral_nonneg hc₂v.le fun x hx =>
      div_nonneg (le_trans hu.1 (le_trans (huc₁.trans hc₁c₂).le hx.1)) (Real.sqrt_nonneg _)
  have hpos_c₁c₂ : 0 < ∫ x in c₁..c₂, x / Real.sqrt (P x) := by
    have hsub : Set.Icc c₁ c₂ ⊆ Set.Ioo 0 a_m := fun x hx =>
      ⟨lt_of_le_of_lt hu.1 (lt_of_lt_of_le huc₁ hx.1),
       lt_of_le_of_lt hx.2 (lt_of_lt_of_le hc₂v hv.2)⟩
    have hcont : ContinuousOn (fun x => x / Real.sqrt (P x)) (Set.Icc c₁ c₂) :=
      (continuousOn_div_sqrt_Ioo hP_cont hP_pos).mono hsub
    refine intervalIntegral.integral_pos hc₁c₂ hcont (fun x hx => ?_)
      ⟨c₁, Set.left_mem_Icc.mpr hc₁c₂.le, ?_⟩
    · have hx_ioo := hsub ⟨hx.1.le, hx.2⟩
      exact div_nonneg hx_ioo.1.le (Real.sqrt_nonneg _)
    · have hc₁_ioo := hsub (Set.left_mem_Icc.mpr hc₁c₂.le)
      exact div_pos hc₁_ioo.1 (Real.sqrt_pos.mpr (hP_pos c₁ hc₁_ioo))
  linarith

/-- The half-period `t_m = halfPeriod P a_m` is strictly positive. -/
theorem halfPeriod_pos {a_m : ℝ} {P : ℝ → ℝ}
    (ha_m : 0 < a_m)
    (hP_cont : ContinuousOn P (Set.Icc 0 a_m))
    (hP_pos : ∀ x ∈ Set.Ioo 0 a_m, 0 < P x)
    (hInt : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume 0 a_m) :
    0 < halfPeriod P a_m := by
  have hmono := strictMonoOn_timeOfFlight hP_cont hP_pos hInt
  have hlt := hmono (Set.left_mem_Icc.mpr ha_m.le) (Set.right_mem_Icc.mpr ha_m.le) ha_m
  simpa [halfPeriod] using hlt

/-- `timeOfFlight P` is continuous on `[0, a_m]`. -/
theorem continuousOn_timeOfFlight {a_m : ℝ} {P : ℝ → ℝ}
    (ha_m : 0 ≤ a_m)
    (hInt : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume 0 a_m) :
    ContinuousOn (timeOfFlight P) (Set.Icc 0 a_m) := by
  have hIntOn : IntegrableOn (fun x => x / Real.sqrt (P x)) [[(0 : ℝ), a_m]] volume := by
    rw [Set.uIcc_of_le ha_m]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ha_m).mp hInt
  have h := intervalIntegral.continuousOn_primitive_interval hIntOn
  rw [Set.uIcc_of_le ha_m] at h
  exact h

/-- At any interior point `u ∈ (0, a_m)`, `timeOfFlight P` has derivative `u / √(P u)`. -/
theorem hasDerivAt_timeOfFlight {a_m u : ℝ} {P : ℝ → ℝ}
    (hP_cont : ContinuousOn P (Set.Icc 0 a_m))
    (hP_pos : ∀ x ∈ Set.Ioo 0 a_m, 0 < P x)
    (hInt : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume 0 a_m)
    (hu : u ∈ Set.Ioo 0 a_m) :
    HasDerivAt (timeOfFlight P) (u / Real.sqrt (P u)) u := by
  have hInt_0u : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume 0 u :=
    hInt.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hu.1.le hu.2.le))
  have hcont_Ioo := continuousOn_div_sqrt_Ioo hP_cont hP_pos
  have hcont_at : ContinuousAt (fun x => x / Real.sqrt (P x)) u :=
    hcont_Ioo.continuousAt (isOpen_Ioo.mem_nhds hu)
  have hmeas : StronglyMeasurableAtFilter (fun x => x / Real.sqrt (P x)) (𝓝 u) volume :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
      (fun x hx => hcont_Ioo.continuousAt (isOpen_Ioo.mem_nhds hx)) u hu
  exact intervalIntegral.integral_hasDerivAt_right hInt_0u hmeas hcont_at

/-! ### Part 3: Existence of a `C^2` bang-to-crunch solution -/

/-- The rising branch of the scale factor on `[0, t_m]`, defined as the inverse of
`timeOfFlight P` on `[0, a_m]`. -/
noncomputable def risingScaleFactor (P : ℝ → ℝ) (a_m : ℝ) : ℝ → ℝ :=
  Function.invFunOn (timeOfFlight P) (Set.Icc 0 a_m)

/-- The symmetrized bang-to-crunch scale factor on `[0, 2 * t_m]`. -/
noncomputable def bangToCrunchScaleFactor (P : ℝ → ℝ) (a_m : ℝ) : ℝ → ℝ :=
  fun t =>
    if t ≤ halfPeriod P a_m then risingScaleFactor P a_m t
    else risingScaleFactor P a_m (2 * halfPeriod P a_m - t)

private lemma image_timeOfFlight_Icc {a_m : ℝ} {P : ℝ → ℝ}
    (ha_m : 0 < a_m)
    (hP_cont : ContinuousOn P (Set.Icc 0 a_m))
    (hP_pos : ∀ x ∈ Set.Ioo 0 a_m, 0 < P x)
    (hInt : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume 0 a_m) :
    timeOfFlight P '' Set.Icc 0 a_m = Set.Icc 0 (halfPeriod P a_m) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    have hmono := (strictMonoOn_timeOfFlight hP_cont hP_pos hInt).monotoneOn
    refine ⟨?_, hmono hu (Set.right_mem_Icc.mpr ha_m.le) hu.2⟩
    simpa using hmono (Set.left_mem_Icc.mpr ha_m.le) hu hu.1
  · have hiv := intermediate_value_Icc ha_m.le (continuousOn_timeOfFlight ha_m.le hInt)
    simpa [halfPeriod] using hiv

lemma risingScaleFactor_mem_Icc {a_m t : ℝ} {P : ℝ → ℝ}
    (ha_m : 0 < a_m)
    (hP_cont : ContinuousOn P (Set.Icc 0 a_m))
    (hP_pos : ∀ x ∈ Set.Ioo 0 a_m, 0 < P x)
    (hInt : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume 0 a_m)
    (ht : t ∈ Set.Icc 0 (halfPeriod P a_m)) :
    risingScaleFactor P a_m t ∈ Set.Icc 0 a_m := by
  have ht_img : t ∈ timeOfFlight P '' Set.Icc 0 a_m := by
    rwa [image_timeOfFlight_Icc ha_m hP_cont hP_pos hInt]
  exact Function.invFunOn_mem ht_img

lemma timeOfFlight_risingScaleFactor {a_m t : ℝ} {P : ℝ → ℝ}
    (ha_m : 0 < a_m)
    (hP_cont : ContinuousOn P (Set.Icc 0 a_m))
    (hP_pos : ∀ x ∈ Set.Ioo 0 a_m, 0 < P x)
    (hInt : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume 0 a_m)
    (ht : t ∈ Set.Icc 0 (halfPeriod P a_m)) :
    timeOfFlight P (risingScaleFactor P a_m t) = t := by
  have ht_img : t ∈ timeOfFlight P '' Set.Icc 0 a_m := by
    rwa [image_timeOfFlight_Icc ha_m hP_cont hP_pos hInt]
  exact Function.invFunOn_eq ht_img

lemma risingScaleFactor_timeOfFlight {a_m u : ℝ} {P : ℝ → ℝ}
    (ha_m : 0 < a_m)
    (hP_cont : ContinuousOn P (Set.Icc 0 a_m))
    (hP_pos : ∀ x ∈ Set.Ioo 0 a_m, 0 < P x)
    (hInt : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume 0 a_m)
    (hu : u ∈ Set.Icc 0 a_m) :
    risingScaleFactor P a_m (timeOfFlight P u) = u := by
  have hmono := strictMonoOn_timeOfFlight hP_cont hP_pos hInt
  have hTu : timeOfFlight P u ∈ Set.Icc 0 (halfPeriod P a_m) := by
    rw [← image_timeOfFlight_Icc ha_m hP_cont hP_pos hInt]
    exact ⟨u, hu, rfl⟩
  exact hmono.injOn (risingScaleFactor_mem_Icc ha_m hP_cont hP_pos hInt hTu) hu
    (timeOfFlight_risingScaleFactor ha_m hP_cont hP_pos hInt hTu)

lemma risingScaleFactor_zero {a_m : ℝ} {P : ℝ → ℝ}
    (ha_m : 0 < a_m)
    (hP_cont : ContinuousOn P (Set.Icc 0 a_m))
    (hP_pos : ∀ x ∈ Set.Ioo 0 a_m, 0 < P x)
    (hInt : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume 0 a_m) :
    risingScaleFactor P a_m 0 = 0 := by
  simpa using risingScaleFactor_timeOfFlight ha_m hP_cont hP_pos hInt (Set.left_mem_Icc.mpr ha_m.le)

lemma risingScaleFactor_halfPeriod {a_m : ℝ} {P : ℝ → ℝ}
    (ha_m : 0 < a_m)
    (hP_cont : ContinuousOn P (Set.Icc 0 a_m))
    (hP_pos : ∀ x ∈ Set.Ioo 0 a_m, 0 < P x)
    (hInt : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume 0 a_m) :
    risingScaleFactor P a_m (halfPeriod P a_m) = a_m :=
  risingScaleFactor_timeOfFlight ha_m hP_cont hP_pos hInt (Set.right_mem_Icc.mpr ha_m.le)

lemma strictMonoOn_risingScaleFactor {a_m : ℝ} {P : ℝ → ℝ}
    (ha_m : 0 < a_m)
    (hP_cont : ContinuousOn P (Set.Icc 0 a_m))
    (hP_pos : ∀ x ∈ Set.Ioo 0 a_m, 0 < P x)
    (hInt : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume 0 a_m) :
    StrictMonoOn (risingScaleFactor P a_m) (Set.Icc 0 (halfPeriod P a_m)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  by_contra hle
  push Not at hle
  have hmono := (strictMonoOn_timeOfFlight hP_cont hP_pos hInt).monotoneOn
  have h1 := hmono (risingScaleFactor_mem_Icc ha_m hP_cont hP_pos hInt ht₂)
    (risingScaleFactor_mem_Icc ha_m hP_cont hP_pos hInt ht₁) hle
  rw [timeOfFlight_risingScaleFactor ha_m hP_cont hP_pos hInt ht₂,
      timeOfFlight_risingScaleFactor ha_m hP_cont hP_pos hInt ht₁] at h1
  linarith

lemma risingScaleFactor_mem_Ioo {a_m t : ℝ} {P : ℝ → ℝ}
    (ha_m : 0 < a_m)
    (hP_cont : ContinuousOn P (Set.Icc 0 a_m))
    (hP_pos : ∀ x ∈ Set.Ioo 0 a_m, 0 < P x)
    (hInt : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume 0 a_m)
    (ht : t ∈ Set.Ioo 0 (halfPeriod P a_m)) :
    risingScaleFactor P a_m t ∈ Set.Ioo 0 a_m := by
  have hmono := strictMonoOn_risingScaleFactor ha_m hP_cont hP_pos hInt
  have htm_pos := halfPeriod_pos ha_m hP_cont hP_pos hInt
  constructor
  · have h1 := hmono (Set.left_mem_Icc.mpr htm_pos.le) ⟨ht.1.le, ht.2.le⟩ ht.1
    rwa [risingScaleFactor_zero ha_m hP_cont hP_pos hInt] at h1
  · have h2 := hmono ⟨ht.1.le, ht.2.le⟩ (Set.right_mem_Icc.mpr htm_pos.le) ht.2
    rwa [risingScaleFactor_halfPeriod ha_m hP_cont hP_pos hInt] at h2

lemma continuousOn_risingScaleFactor {a_m : ℝ} {P : ℝ → ℝ}
    (ha_m : 0 < a_m)
    (hP_cont : ContinuousOn P (Set.Icc 0 a_m))
    (hP_pos : ∀ x ∈ Set.Ioo 0 a_m, 0 < P x)
    (hInt : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume 0 a_m) :
    ContinuousOn (risingScaleFactor P a_m) (Set.Icc 0 (halfPeriod P a_m)) := by
  set t_m := halfPeriod P a_m
  let e : Set.Icc (0 : ℝ) a_m ≃ Set.Icc (0 : ℝ) t_m :=
    { toFun := fun u => ⟨timeOfFlight P u.1, by
        rw [← image_timeOfFlight_Icc ha_m hP_cont hP_pos hInt]
        exact ⟨u.1, u.2, rfl⟩⟩
      invFun := fun t => ⟨risingScaleFactor P a_m t.1,
        risingScaleFactor_mem_Icc ha_m hP_cont hP_pos hInt t.2⟩
      left_inv := fun u => Subtype.ext (risingScaleFactor_timeOfFlight ha_m hP_cont hP_pos hInt u.2)
      right_inv := fun t => Subtype.ext (timeOfFlight_risingScaleFactor ha_m hP_cont hP_pos hInt t.2) }
  have he_cont : Continuous e := by
    refine Continuous.subtype_mk ?_ _
    exact (continuousOn_timeOfFlight ha_m.le hInt).comp_continuous continuous_subtype_val fun u => u.2
  have : CompactSpace (Set.Icc (0 : ℝ) a_m) := isCompact_iff_compactSpace.mp isCompact_Icc
  let hHomeo := he_cont.homeoOfEquivCompactToT2
  have hinv_cont : Continuous (fun t : Set.Icc (0 : ℝ) t_m => risingScaleFactor P a_m t.1) :=
    continuous_subtype_val.comp hHomeo.symm.continuous
  exact continuousOn_iff_continuous_domRestrict.mpr hinv_cont

lemma hasDerivAt_risingScaleFactor {a_m t : ℝ} {P : ℝ → ℝ}
    (ha_m : 0 < a_m)
    (hP_cont : ContinuousOn P (Set.Icc 0 a_m))
    (hP_pos : ∀ x ∈ Set.Ioo 0 a_m, 0 < P x)
    (hInt : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume 0 a_m)
    (ht : t ∈ Set.Ioo 0 (halfPeriod P a_m)) :
    HasDerivAt (risingScaleFactor P a_m)
      (Real.sqrt (P (risingScaleFactor P a_m t)) / risingScaleFactor P a_m t) t := by
  have hu : risingScaleFactor P a_m t ∈ Set.Ioo 0 a_m :=
    risingScaleFactor_mem_Ioo ha_m hP_cont hP_pos hInt ht
  have hT_deriv : HasDerivAt (timeOfFlight P)
      (risingScaleFactor P a_m t / Real.sqrt (P (risingScaleFactor P a_m t)))
      (risingScaleFactor P a_m t) :=
    hasDerivAt_timeOfFlight hP_cont hP_pos hInt hu
  have hT'_ne : risingScaleFactor P a_m t / Real.sqrt (P (risingScaleFactor P a_m t)) ≠ 0 :=
    (div_pos hu.1 (Real.sqrt_pos.mpr (hP_pos _ hu))).ne'
  have hcont_at : ContinuousAt (risingScaleFactor P a_m) t :=
    ((continuousOn_risingScaleFactor ha_m hP_cont hP_pos hInt).mono Set.Ioo_subset_Icc_self).continuousAt
      (isOpen_Ioo.mem_nhds ht)
  have hlocal_inv : ∀ᶠ y in 𝓝 t, timeOfFlight P (risingScaleFactor P a_m y) = y := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
    exact timeOfFlight_risingScaleFactor ha_m hP_cont hP_pos hInt ⟨hy.1.le, hy.2.le⟩
  have hderiv := hT_deriv.of_local_left_inverse hcont_at hT'_ne hlocal_inv
  rwa [inv_div] at hderiv

/-- Symmetry of `bangToCrunchScaleFactor`: `a (2 * t_m - t) = a t` for all `t : ℝ`. -/
lemma bangToCrunchScaleFactor_symm (P : ℝ → ℝ) (a_m t : ℝ) :
    bangToCrunchScaleFactor P a_m (2 * halfPeriod P a_m - t) = bangToCrunchScaleFactor P a_m t := by
  unfold bangToCrunchScaleFactor
  rcases lt_trichotomy t (halfPeriod P a_m) with hlt | heq | hgt
  · have h1 : ¬ (2 * halfPeriod P a_m - t ≤ halfPeriod P a_m) := by linarith
    have h2 : t ≤ halfPeriod P a_m := hlt.le
    simp only [h1, h2, ↓reduceIte]
    ring_nf
  · subst heq
    have h1 : 2 * halfPeriod P a_m - halfPeriod P a_m = halfPeriod P a_m := by ring
    simp [h1]
  · have h1 : 2 * halfPeriod P a_m - t ≤ halfPeriod P a_m := by linarith
    have h2 : ¬ (t ≤ halfPeriod P a_m) := not_le.mpr hgt
    simp only [h1, h2, ↓reduceIte]

/-- Continuity of `bangToCrunchScaleFactor P a_m` on `[0, 2 * t_m]`. -/
lemma continuousOn_bangToCrunchScaleFactor {a_m : ℝ} {P : ℝ → ℝ}
    (ha_m : 0 < a_m)
    (hP_cont : ContinuousOn P (Set.Icc 0 a_m))
    (hP_pos : ∀ x ∈ Set.Ioo 0 a_m, 0 < P x)
    (hInt : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume 0 a_m) :
    ContinuousOn (bangToCrunchScaleFactor P a_m) (Set.Icc 0 (2 * halfPeriod P a_m)) := by
  have htm_pos : 0 < halfPeriod P a_m := halfPeriod_pos ha_m hP_cont hP_pos hInt
  have ha_rise_cont := continuousOn_risingScaleFactor ha_m hP_cont hP_pos hInt
  have hunion : Set.Icc (0 : ℝ) (2 * halfPeriod P a_m) =
      Set.Icc 0 (halfPeriod P a_m) ∪ Set.Icc (halfPeriod P a_m) (2 * halfPeriod P a_m) :=
    (Set.Icc_union_Icc_eq_Icc htm_pos.le (by linarith)).symm
  rw [hunion]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · exact ha_rise_cont.congr fun t ht => by
      simp only [bangToCrunchScaleFactor, ht.2, ↓reduceIte]
  · have hcont_right : ContinuousOn (fun t => risingScaleFactor P a_m (2 * halfPeriod P a_m - t))
        (Set.Icc (halfPeriod P a_m) (2 * halfPeriod P a_m)) :=
      ha_rise_cont.comp (continuousOn_const.sub continuousOn_id) fun t ht =>
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine hcont_right.congr fun t ht => ?_
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · simp only [bangToCrunchScaleFactor, le_rfl, ↓reduceIte]
      rw [show 2 * halfPeriod P a_m - halfPeriod P a_m = halfPeriod P a_m by ring]
    · simp only [bangToCrunchScaleFactor, not_le.mpr hgt, ↓reduceIte]

/-- MVT-based derivative at an interior gluing point `t_m` where the derivative on both sides
has the same limit `L`. -/
private lemma hasDerivAt_of_tendsto_deriv_left_right {f f' : ℝ → ℝ} {t_m L : ℝ}
    (htm_pos : 0 < t_m)
    (hf_cont : ContinuousOn f (Set.Ioo 0 (2 * t_m)))
    (hf_left : ∀ t ∈ Set.Ioo 0 t_m, HasDerivAt f (f' t) t)
    (hf_right : ∀ t ∈ Set.Ioo t_m (2 * t_m), HasDerivAt f (f' t) t)
    (hlim_left : Tendsto f' (𝓝[<] t_m) (𝓝 L))
    (hlim_right : Tendsto f' (𝓝[>] t_m) (𝓝 L)) :
    HasDerivAt f L t_m := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcompl : ({t_m}ᶜ : Set ℝ) = Set.Iio t_m ∪ Set.Ioi t_m := Set.Iio_union_Ioi.symm
  rw [hcompl, nhdsWithin_union, tendsto_sup]
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have h_ev := hlim_left.eventually (Metric.ball_mem_nhds L hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
    rcases h_ev with ⟨r, hr_pos, hr⟩
    set δ := min r t_m
    have hδ_pos : 0 < δ := lt_min hr_pos htm_pos
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ_pos, fun t ht_dist ht_lt => ?_⟩
    have ht_dist' : t_m - t < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)] at ht_dist
      linarith
    have ht_pos : 0 < t := by
      have : t_m - t < t_m := lt_of_lt_of_le ht_dist' (min_le_right _ _)
      linarith
    have hsub : Set.Icc t t_m ⊆ Set.Ioo 0 (2 * t_m) := fun x hx =>
      ⟨lt_of_lt_of_le ht_pos hx.1, lt_of_le_of_lt hx.2 (by linarith)⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' ht_lt
      (hf_cont.mono hsub) (fun x hx => hf_left x ⟨lt_trans ht_pos hx.1, hx.2⟩)
    have hc_dist : dist c t_m < r := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
      have : t_m - t < r := lt_of_lt_of_le ht_dist' (min_le_left _ _)
      linarith [hc.1]
    have hfc := hr hc_dist hc.2
    have hslope_eq : slope f t_m t = f' c := by
      rw [slope_def_field, hslope]
      have hne : t - t_m ≠ 0 := sub_ne_zero.mpr (ne_of_lt ht_lt)
      have hne' : t_m - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht_lt)
      field_simp [hne, hne']
      ring
    rw [hslope_eq]
    exact hfc
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have h_ev := hlim_right.eventually (Metric.ball_mem_nhds L hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
    rcases h_ev with ⟨r, hr_pos, hr⟩
    set δ := min r t_m
    have hδ_pos : 0 < δ := lt_min hr_pos htm_pos
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ_pos, fun t ht_dist ht_gt => ?_⟩
    have ht_dist' : t - t_m < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt)] at ht_dist
      linarith
    have ht_lt2 : t < 2 * t_m := by
      have : t - t_m < t_m := lt_of_lt_of_le ht_dist' (min_le_right _ _)
      linarith
    have hsub : Set.Icc t_m t ⊆ Set.Ioo 0 (2 * t_m) := fun x hx =>
      ⟨lt_of_lt_of_le htm_pos hx.1, lt_of_le_of_lt hx.2 ht_lt2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' ht_gt
      (hf_cont.mono hsub) (fun x hx => hf_right x ⟨hx.1, lt_trans hx.2 ht_lt2⟩)
    have hc_dist : dist c t_m < r := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
      have : t - t_m < r := lt_of_lt_of_le ht_dist' (min_le_left _ _)
      linarith [hc.2]
    have hfc := hr hc_dist hc.1
    have hslope_eq : slope f t_m t = f' c := by
      rw [slope_def_field, hslope]
    rw [hslope_eq]
    exact hfc

/-- Helper: on an open set `s ⊆ ℝ`, if `f` has derivative `f'` at every point of `s` and `f'` is
`C^n` on `s`, then `f` is `C^{n+1}` on `s`. -/
private lemma contDiffOn_succ_of_hasDerivAt {s : Set ℝ} {f f' : ℝ → ℝ} {n : ℕ}
    (hs : IsOpen s)
    (hf : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hf' : ContDiffOn ℝ n f' s) :
    ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) f s := by
  rw [contDiffOn_succ_iff_deriv_of_isOpen hs]
  refine ⟨fun x hx => (hf x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact hf'.congr fun x hx => (hf x hx).deriv

/-- Existence of a symmetric `C^2` bang-to-crunch solution of `a(t)^2 * (a'(t))^2 = P(a(t))`. -/
theorem exists_bang_to_crunch_solution {a_m d_m : ℝ} {P : ℝ → ℝ}
    (ha_m : 0 < a_m)
    (hP_cont : ContinuousOn P (Set.Icc 0 a_m))
    (hP_pos : ∀ x ∈ Set.Ioo 0 a_m, 0 < P x)
    (hP_C1 : ContDiffOn ℝ 1 P (Set.Ioo 0 a_m))
    (hP_am : P a_m = 0)
    (hd_m : d_m < 0)
    (hP_am_deriv : HasDerivAt P d_m a_m)
    (hP_deriv_cont_am : ContinuousWithinAt (deriv P) (Set.Iic a_m) a_m)
    (hInt : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume 0 a_m) :
    ∃ (t_m : ℝ) (a : ℝ → ℝ),
      0 < t_m ∧
      t_m = halfPeriod P a_m ∧
      a 0 = 0 ∧
      a t_m = a_m ∧
      a (2 * t_m) = 0 ∧
      (∀ t ∈ Set.Ioo 0 (2 * t_m), 0 < a t ∧ a t ≤ a_m) ∧
      (∀ t ∈ Set.Ioo 0 t_m, 0 < deriv a t) ∧
      (∀ t ∈ Set.Ioo t_m (2 * t_m), deriv a t < 0) ∧
      deriv a t_m = 0 ∧
      (∀ t ∈ Set.Ioo 0 (2 * t_m), a t ^ 2 * deriv a t ^ 2 = P (a t)) ∧
      ContDiffOn ℝ 2 a (Set.Ioo 0 (2 * t_m)) ∧
      ContinuousOn a (Set.Icc 0 (2 * t_m)) ∧
      (∀ t ∈ Set.Icc 0 (2 * t_m), a (2 * t_m - t) = a t) := by
  let _ := hd_m
  let _ := hP_am_deriv
  let t_m := halfPeriod P a_m
  let a := bangToCrunchScaleFactor P a_m
  have htm_pos : 0 < t_m := halfPeriod_pos ha_m hP_cont hP_pos hInt
  -- Endpoint values
  have ha0 : a 0 = 0 := by
    change (if 0 ≤ t_m then risingScaleFactor P a_m 0
      else risingScaleFactor P a_m (2 * t_m - 0)) = 0
    simp only [htm_pos.le, ↓reduceIte]
    exact risingScaleFactor_zero ha_m hP_cont hP_pos hInt
  have hatm : a t_m = a_m := by
    change (if t_m ≤ t_m then risingScaleFactor P a_m t_m
      else risingScaleFactor P a_m (2 * t_m - t_m)) = a_m
    simp only [le_rfl, ↓reduceIte]
    exact risingScaleFactor_halfPeriod ha_m hP_cont hP_pos hInt
  have ha2tm : a (2 * t_m) = 0 := by
    have hnot : ¬ (2 * t_m ≤ t_m) := by linarith
    change (if 2 * t_m ≤ t_m then risingScaleFactor P a_m (2 * t_m)
      else risingScaleFactor P a_m (2 * t_m - 2 * t_m)) = 0
    simp only [hnot, ↓reduceIte, show 2 * t_m - 2 * t_m = 0 by ring]
    exact risingScaleFactor_zero ha_m hP_cont hP_pos hInt
  -- Symmetry & Continuity on `[0, 2 * t_m]`
  have hsymm : ∀ t ∈ Set.Icc 0 (2 * t_m), a (2 * t_m - t) = a t := fun t _ =>
    bangToCrunchScaleFactor_symm P a_m t
  have ha_cont : ContinuousOn a (Set.Icc 0 (2 * t_m)) :=
    continuousOn_bangToCrunchScaleFactor ha_m hP_cont hP_pos hInt
  -- Interior range: `0 < a t ≤ a_m` on `(0, 2 * t_m)`, and `a t ∈ (0, a_m)` for `t ≠ t_m`
  have ha_eq_left : ∀ t, t ≤ t_m → a t = risingScaleFactor P a_m t := fun t ht => by
    change (if t ≤ t_m then risingScaleFactor P a_m t
      else risingScaleFactor P a_m (2 * t_m - t)) = risingScaleFactor P a_m t
    simp only [ht, ↓reduceIte]
  have ha_eq_right : ∀ t, t_m < t → a t = risingScaleFactor P a_m (2 * t_m - t) := fun t ht => by
    change (if t ≤ t_m then risingScaleFactor P a_m t
      else risingScaleFactor P a_m (2 * t_m - t)) = risingScaleFactor P a_m (2 * t_m - t)
    simp only [not_le.mpr ht, ↓reduceIte]
  have ha_ioo_left : ∀ t ∈ Set.Ioo 0 t_m, a t ∈ Set.Ioo 0 a_m := fun t ht => by
    rw [ha_eq_left t ht.2.le]
    exact risingScaleFactor_mem_Ioo ha_m hP_cont hP_pos hInt ht
  have ha_ioo_right : ∀ t ∈ Set.Ioo t_m (2 * t_m), a t ∈ Set.Ioo 0 a_m := fun t ht => by
    rw [ha_eq_right t ht.1]
    exact risingScaleFactor_mem_Ioo ha_m hP_cont hP_pos hInt ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have ha_range : ∀ t ∈ Set.Ioo 0 (2 * t_m), 0 < a t ∧ a t ≤ a_m := by
    intro t ht
    rcases lt_trichotomy t t_m with hlt | rfl | hgt
    · have h := ha_ioo_left t ⟨ht.1, hlt⟩
      exact ⟨h.1, h.2.le⟩
    · rw [hatm]; exact ⟨ha_m, le_rfl⟩
    · have h := ha_ioo_right t ⟨hgt, ht.2⟩
      exact ⟨h.1, h.2.le⟩
  -- Velocity `v`
  let v : ℝ → ℝ := fun t =>
    if t < t_m then Real.sqrt (P (a t)) / a t else -(Real.sqrt (P (a t)) / a t)
  have hv_tm : v t_m = 0 := by
    simp [v, hatm, hP_am]
  -- `HasDerivAt a (v t) t` on `(0, t_m)` and `(t_m, 2 * t_m)`
  have ha_deriv_left : ∀ t ∈ Set.Ioo 0 t_m, HasDerivAt a (v t) t := by
    intro t ht
    have h_ev : a =ᶠ[𝓝 t] risingScaleFactor P a_m := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
      exact ha_eq_left y hy.2.le
    have hd := (hasDerivAt_risingScaleFactor ha_m hP_cont hP_pos hInt ht).congr_of_eventuallyEq h_ev
    have hv_eq : v t = Real.sqrt (P (risingScaleFactor P a_m t)) / risingScaleFactor P a_m t := by
      simp only [v, ht.2, ↓reduceIte, ha_eq_left t ht.2.le]
    rwa [← hv_eq] at hd
  have ha_deriv_right : ∀ t ∈ Set.Ioo t_m (2 * t_m), HasDerivAt a (v t) t := by
    intro t ht
    have h_ev : a =ᶠ[𝓝 t] (fun y => risingScaleFactor P a_m (2 * t_m - y)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
      exact ha_eq_right y hy.1
    have hs : 2 * t_m - t ∈ Set.Ioo 0 t_m := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hinner : HasDerivAt (fun y => 2 * t_m - y) (-1) t := by
      simpa using (hasDerivAt_const t (2 * t_m)).fun_sub (hasDerivAt_id t)
    have hcomp := (hasDerivAt_risingScaleFactor ha_m hP_cont hP_pos hInt hs).comp t hinner
    have hd := hcomp.congr_of_eventuallyEq h_ev
    have hv_eq : v t =
        (Real.sqrt (P (risingScaleFactor P a_m (2 * t_m - t))) /
          risingScaleFactor P a_m (2 * t_m - t)) * (-1) := by
      simp only [v, not_lt.mpr ht.1.le, ↓reduceIte, ha_eq_right t ht.1]
      ring
    rwa [← hv_eq] at hd
  -- Limit of `v t` as `t → t_m` from left and right
  have ha_tendsto_tm : Tendsto a (𝓝 t_m) (𝓝 a_m) := by
    have hcont_at : ContinuousAt a t_m :=
      ha_cont.continuousAt (Icc_mem_nhds htm_pos (by linarith))
    simpa [hatm] using hcont_at.tendsto
  have hPa_tendsto_0 : Tendsto (fun t => P (a t)) (𝓝 t_m) (𝓝 0) := by
    have htm_ioo : t_m ∈ Set.Ioo 0 (2 * t_m) := ⟨htm_pos, by linarith⟩
    have hmaps : ∀ᶠ t in 𝓝 t_m, a t ∈ Set.Icc 0 a_m := by
      filter_upwards [isOpen_Ioo.mem_nhds htm_ioo] with t ht
      have hr := ha_range t ht
      exact ⟨hr.1.le, hr.2⟩
    have ht_within : Tendsto a (𝓝 t_m) (𝓝[Set.Icc 0 a_m] a_m) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a ha_tendsto_tm hmaps
    have hP_at := hP_cont a_m (Set.right_mem_Icc.mpr ha_m.le)
    have hcomp : Tendsto (P ∘ a) (𝓝 t_m) (𝓝 (P a_m)) := hP_at.tendsto.comp ht_within
    rw [hP_am] at hcomp
    exact hcomp
  have hratio_tendsto_0 : Tendsto (fun t => Real.sqrt (P (a t)) / a t) (𝓝 t_m) (𝓝 0) := by
    have hnum : Tendsto (fun t => Real.sqrt (P (a t))) (𝓝 t_m) (𝓝 0) := by
      have h1 : Tendsto (Real.sqrt ∘ fun t => P (a t)) (𝓝 t_m) (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp hPa_tendsto_0
      simpa [Function.comp_def] using h1
    have hdiv : Tendsto (fun t => Real.sqrt (P (a t)) / a t) (𝓝 t_m) (𝓝 (0 / a_m)) :=
      hnum.div ha_tendsto_tm ha_m.ne'
    simpa [zero_div] using hdiv
  have hv_lim_left : Tendsto v (𝓝[<] t_m) (𝓝 0) := by
    refine (hratio_tendsto_0.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [v, Set.mem_Iio.mp ht, ↓reduceIte]
  have hv_lim_right : Tendsto v (𝓝[>] t_m) (𝓝 0) := by
    have hneg : Tendsto (fun t => -(Real.sqrt (P (a t)) / a t)) (𝓝[>] t_m) (𝓝 0) := by
      simpa using (hratio_tendsto_0.mono_left nhdsWithin_le_nhds).neg
    refine hneg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [v, not_lt.mpr (le_of_lt (Set.mem_Ioi.mp ht)), ↓reduceIte]
  -- `HasDerivAt a (v t) t` at `t_m` and on all of `(0, 2 * t_m)`
  have ha_deriv_tm : HasDerivAt a 0 t_m :=
    hasDerivAt_of_tendsto_deriv_left_right htm_pos
      (ha_cont.mono Set.Ioo_subset_Icc_self) ha_deriv_left ha_deriv_right hv_lim_left hv_lim_right
  have ha_deriv : ∀ t ∈ Set.Ioo 0 (2 * t_m), HasDerivAt a (v t) t := by
    intro t ht
    rcases lt_trichotomy t t_m with hlt | rfl | hgt
    · exact ha_deriv_left t ⟨ht.1, hlt⟩
    · rwa [hv_tm]
    · exact ha_deriv_right t ⟨hgt, ht.2⟩
  -- Continuity of `v` on `(0, 2 * t_m)`
  have hv_cont : ContinuousOn v (Set.Ioo 0 (2 * t_m)) := by
    intro t ht
    rcases lt_trichotomy t t_m with hlt | rfl | hgt
    · have hcont_ratio : ContinuousAt (fun y => Real.sqrt (P (a y)) / a y) t := by
        have ha_at : ContinuousAt a t :=
          (ha_cont.mono Set.Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds ht)
        have hP_at : ContinuousAt P (a t) :=
          (hP_cont.mono Set.Ioo_subset_Icc_self).continuousAt
            (isOpen_Ioo.mem_nhds (ha_ioo_left t ⟨ht.1, hlt⟩))
        exact (Real.continuous_sqrt.continuousAt.comp (hP_at.comp ha_at)).div ha_at
          (ha_range t ht).1.ne'
      have h_ev : v =ᶠ[𝓝 t] fun y => Real.sqrt (P (a y)) / a y := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        simp only [v, Set.mem_Iio.mp hy, ↓reduceIte]
      exact (hcont_ratio.congr h_ev.symm).continuousWithinAt
    · have hv_ne : ContinuousWithinAt v ({t_m}ᶜ : Set ℝ) t_m := by
        rw [ContinuousWithinAt, hv_tm, Set.Iio_union_Ioi.symm, nhdsWithin_union, tendsto_sup]
        exact ⟨hv_lim_left, hv_lim_right⟩
      exact (continuousWithinAt_compl_self.mp hv_ne).continuousWithinAt
    · have hcont_ratio : ContinuousAt (fun y => -(Real.sqrt (P (a y)) / a y)) t := by
        have ha_at : ContinuousAt a t :=
          (ha_cont.mono Set.Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds ht)
        have hP_at : ContinuousAt P (a t) :=
          (hP_cont.mono Set.Ioo_subset_Icc_self).continuousAt
            (isOpen_Ioo.mem_nhds (ha_ioo_right t ⟨hgt, ht.2⟩))
        exact ((Real.continuous_sqrt.continuousAt.comp (hP_at.comp ha_at)).div ha_at
          (ha_range t ht).1.ne').neg
      have h_ev : v =ᶠ[𝓝 t] fun y => -(Real.sqrt (P (a y)) / a y) := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        simp only [v, not_lt.mpr (le_of_lt (Set.mem_Ioi.mp hy)), ↓reduceIte]
      exact (hcont_ratio.congr h_ev.symm).continuousWithinAt
  -- Acceleration `w` and `HasDerivAt v (w t) t` on `(0, 2 * t_m)`
  let w : ℝ → ℝ := fun t => (deriv P (a t) - 2 * a t * v t ^ 2) / (2 * a t ^ 2)
  have hP_diff_Ioo : ∀ x ∈ Set.Ioo 0 a_m, HasDerivAt P (deriv P x) x := fun x hx =>
    ((hP_C1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have hv_deriv_left : ∀ t ∈ Set.Ioo 0 t_m, HasDerivAt v (w t) t := by
    intro t ht
    have ht_ioo : t ∈ Set.Ioo 0 (2 * t_m) := ⟨ht.1, by linarith [ht.2]⟩
    have hat_ioo := ha_ioo_left t ht
    have hat_pos : 0 < a t := hat_ioo.1
    have hPat_pos : 0 < P (a t) := hP_pos (a t) hat_ioo
    have hsqrt_pos : 0 < Real.sqrt (P (a t)) := Real.sqrt_pos.mpr hPat_pos
    have hv_eq : v t = Real.sqrt (P (a t)) / a t := by simp only [v, ht.2, ↓reduceIte]
    have hPa_deriv : HasDerivAt (fun y => P (a y)) (deriv P (a t) * v t) t :=
      (hP_diff_Ioo (a t) hat_ioo).comp t (ha_deriv t ht_ioo)
    have hsqrt_deriv : HasDerivAt (fun y => Real.sqrt (P (a y)))
        (deriv P (a t) * v t / (2 * Real.sqrt (P (a t)))) t := by
      have h1 := (Real.hasDerivAt_sqrt hPat_pos.ne').comp t hPa_deriv
      refine h1.congr_deriv ?_
      ring
    have hdiv_deriv := hsqrt_deriv.div (ha_deriv t ht_ioo) hat_pos.ne'
    have h_ev : v =ᶠ[𝓝 t] fun y => Real.sqrt (P (a y)) / a y := by
      filter_upwards [Iio_mem_nhds ht.2] with y hy
      simp only [v, Set.mem_Iio.mp hy, ↓reduceIte]
    refine (hdiv_deriv.congr_of_eventuallyEq h_ev).congr_deriv ?_
    dsimp only [w]
    rw [hv_eq]
    field_simp [hat_pos.ne', hsqrt_pos.ne']
  have hv_deriv_right : ∀ t ∈ Set.Ioo t_m (2 * t_m), HasDerivAt v (w t) t := by
    intro t ht
    have ht_ioo : t ∈ Set.Ioo 0 (2 * t_m) := ⟨lt_trans htm_pos ht.1, ht.2⟩
    have hat_ioo := ha_ioo_right t ht
    have hat_pos : 0 < a t := hat_ioo.1
    have hPat_pos : 0 < P (a t) := hP_pos (a t) hat_ioo
    have hsqrt_pos : 0 < Real.sqrt (P (a t)) := Real.sqrt_pos.mpr hPat_pos
    have hv_eq : v t = -(Real.sqrt (P (a t)) / a t) := by
      simp only [v, not_lt.mpr ht.1.le, ↓reduceIte]
    have hPa_deriv : HasDerivAt (fun y => P (a y)) (deriv P (a t) * v t) t :=
      (hP_diff_Ioo (a t) hat_ioo).comp t (ha_deriv t ht_ioo)
    have hsqrt_deriv : HasDerivAt (fun y => Real.sqrt (P (a y)))
        (deriv P (a t) * v t / (2 * Real.sqrt (P (a t)))) t := by
      have h1 := (Real.hasDerivAt_sqrt hPat_pos.ne').comp t hPa_deriv
      refine h1.congr_deriv ?_
      ring
    have hdiv_deriv := (hsqrt_deriv.div (ha_deriv t ht_ioo) hat_pos.ne').neg
    have h_ev : v =ᶠ[𝓝 t] fun y => -(Real.sqrt (P (a y)) / a y) := by
      filter_upwards [Ioi_mem_nhds ht.1] with y hy
      simp only [v, not_lt.mpr (le_of_lt (Set.mem_Ioi.mp hy)), ↓reduceIte]
    refine (hdiv_deriv.congr_of_eventuallyEq h_ev).congr_deriv ?_
    dsimp only [w]
    rw [hv_eq]
    field_simp [hat_pos.ne', hsqrt_pos.ne']
    ring
  -- Continuity of `w` on `(0, 2 * t_m)` (which also gives the left/right limits at `t_m`)
  have hw_cont : ContinuousOn w (Set.Ioo 0 (2 * t_m)) := by
    have hderivP_cont_Ioo : ContinuousOn (deriv P) (Set.Ioo 0 a_m) := by
      have h := (contDiffOn_succ_iff_deriv_of_isOpen (n := (0 : WithTop ℕ∞)) isOpen_Ioo).mp hP_C1
      exact contDiffOn_zero.mp h.2.2
    have hderivP_comp : ContinuousOn (fun t => deriv P (a t)) (Set.Ioo 0 (2 * t_m)) := by
      intro t ht
      rcases lt_trichotomy t t_m with hlt | rfl | hgt
      · have ha_at : ContinuousAt a t :=
          (ha_cont.mono Set.Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds ht)
        have hdP_at : ContinuousAt (deriv P) (a t) :=
          hderivP_cont_Ioo.continuousAt (isOpen_Ioo.mem_nhds (ha_ioo_left t ⟨ht.1, hlt⟩))
        exact (hdP_at.comp ha_at).continuousWithinAt
      · have ha_at : ContinuousWithinAt a (Set.Ioo 0 (2 * t_m)) t_m :=
          (ha_cont.mono Set.Ioo_subset_Icc_self) t_m ht
        have hmaps : Set.MapsTo a (Set.Ioo 0 (2 * t_m)) (Set.Iic (a t_m)) := fun y hy => by
          rw [hatm]; exact (ha_range y hy).2
        have hP_at : ContinuousWithinAt (deriv P) (Set.Iic (a t_m)) (a t_m) := by
          rwa [hatm]
        exact hP_at.comp ha_at hmaps
      · have ha_at : ContinuousAt a t :=
          (ha_cont.mono Set.Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds ht)
        have hdP_at : ContinuousAt (deriv P) (a t) :=
          hderivP_cont_Ioo.continuousAt (isOpen_Ioo.mem_nhds (ha_ioo_right t ⟨hgt, ht.2⟩))
        exact (hdP_at.comp ha_at).continuousWithinAt
    have ha_cont_ioo : ContinuousOn a (Set.Ioo 0 (2 * t_m)) := ha_cont.mono Set.Ioo_subset_Icc_self
    refine (hderivP_comp.sub ((continuousOn_const.mul ha_cont_ioo).mul (hv_cont.pow 2))).div
      (continuousOn_const.mul (ha_cont_ioo.pow 2)) ?_
    intro t ht
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (ha_range t ht).1.ne')
  have hw_at_tm : ContinuousAt w t_m :=
    hw_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨htm_pos, by linarith⟩)
  have hv_deriv_tm : HasDerivAt v (w t_m) t_m :=
    hasDerivAt_of_tendsto_deriv_left_right htm_pos hv_cont hv_deriv_left hv_deriv_right
      (hw_at_tm.tendsto.mono_left nhdsWithin_le_nhds)
      (hw_at_tm.tendsto.mono_left nhdsWithin_le_nhds)
  have hv_deriv : ∀ t ∈ Set.Ioo 0 (2 * t_m), HasDerivAt v (w t) t := by
    intro t ht
    rcases lt_trichotomy t t_m with hlt | rfl | hgt
    · exact hv_deriv_left t ⟨ht.1, hlt⟩
    · exact hv_deriv_tm
    · exact hv_deriv_right t ⟨hgt, ht.2⟩
  -- `ContDiffOn ℝ 2 a (Set.Ioo 0 (2 * t_m))`
  have ha_C2 : ContDiffOn ℝ 2 a (Set.Ioo 0 (2 * t_m)) := by
    have hw_C0 : ContDiffOn ℝ (0 : ℕ) w (Set.Ioo 0 (2 * t_m)) := contDiffOn_zero.mpr hw_cont
    have hv_C1 : ContDiffOn ℝ (1 : ℕ) v (Set.Ioo 0 (2 * t_m)) := by
      simpa using contDiffOn_succ_of_hasDerivAt isOpen_Ioo hv_deriv hw_C0
    have h2 : ((1 : ℕ) : WithTop ℕ∞) + 1 = 2 := by decide
    rw [← h2]
    exact contDiffOn_succ_of_hasDerivAt isOpen_Ioo ha_deriv hv_C1
  -- Assemble all conclusions
  refine ⟨t_m, a, htm_pos, rfl, ha0, hatm, ha2tm, ha_range, ?_, ?_, ?_, ?_, ha_C2, ha_cont, hsymm⟩
  · intro t ht
    rw [(ha_deriv t ⟨ht.1, by linarith [ht.2]⟩).deriv]
    simp only [v, ht.2, ↓reduceIte]
    exact div_pos (Real.sqrt_pos.mpr (hP_pos (a t) (ha_ioo_left t ht))) (ha_ioo_left t ht).1
  · intro t ht
    rw [(ha_deriv t ⟨lt_trans htm_pos ht.1, ht.2⟩).deriv]
    simp only [v, not_lt.mpr ht.1.le, ↓reduceIte]
    exact neg_lt_zero.mpr (div_pos (Real.sqrt_pos.mpr (hP_pos (a t) (ha_ioo_right t ht)))
      (ha_ioo_right t ht).1)
  · exact ha_deriv_tm.deriv
  · intro t ht
    rw [(ha_deriv t ht).deriv]
    rcases lt_trichotomy t t_m with hlt | rfl | hgt
    · simp only [v, hlt, ↓reduceIte]
      have hat_ioo := ha_ioo_left t ⟨ht.1, hlt⟩
      rw [div_pow, Real.sq_sqrt (hP_pos (a t) hat_ioo).le]
      field_simp [hat_ioo.1.ne']
    · rw [hv_tm, hatm, hP_am]
      ring
    · simp only [v, not_lt.mpr hgt.le, ↓reduceIte]
      have hat_ioo := ha_ioo_right t ⟨hgt, ht.2⟩
      rw [neg_sq, div_pow, Real.sq_sqrt (hP_pos (a t) hat_ioo).le]
      field_simp [hat_ioo.1.ne']

/-- Direct corollary of `exists_bang_to_crunch_solution` and
`intervalIntegrable_div_sqrt_of_simple_zeros` when `P` has simple-zero endpoint behavior. -/
theorem exists_bang_to_crunch_solution_of_simple_zeros {a_m d_m : ℝ} {P : ℝ → ℝ}
    (ha_m : 0 < a_m)
    (hP_cont : ContinuousOn P (Set.Icc 0 a_m))
    (hP_pos : ∀ x ∈ Set.Ioo 0 a_m, 0 < P x)
    (hP_C1 : ContDiffOn ℝ 1 P (Set.Ioo 0 a_m))
    (hP_am : P a_m = 0)
    (hd_m : d_m < 0)
    (hP_am_deriv : HasDerivAt P d_m a_m)
    (hP_deriv_cont_am : ContinuousWithinAt (deriv P) (Set.Iic a_m) a_m)
    (h0 : 0 < P 0 ∨ (P 0 = 0 ∧ ∃ d₀ : ℝ, 0 < d₀ ∧ HasDerivWithinAt P d₀ (Set.Ici 0) 0)) :
    ∃ (t_m : ℝ) (a : ℝ → ℝ),
      0 < t_m ∧
      t_m = halfPeriod P a_m ∧
      a 0 = 0 ∧
      a t_m = a_m ∧
      a (2 * t_m) = 0 ∧
      (∀ t ∈ Set.Ioo 0 (2 * t_m), 0 < a t ∧ a t ≤ a_m) ∧
      (∀ t ∈ Set.Ioo 0 t_m, 0 < deriv a t) ∧
      (∀ t ∈ Set.Ioo t_m (2 * t_m), deriv a t < 0) ∧
      deriv a t_m = 0 ∧
      (∀ t ∈ Set.Ioo 0 (2 * t_m), a t ^ 2 * deriv a t ^ 2 = P (a t)) ∧
      ContDiffOn ℝ 2 a (Set.Ioo 0 (2 * t_m)) ∧
      ContinuousOn a (Set.Icc 0 (2 * t_m)) ∧
      (∀ t ∈ Set.Icc 0 (2 * t_m), a (2 * t_m - t) = a t) :=
  exists_bang_to_crunch_solution ha_m hP_cont hP_pos hP_C1 hP_am hd_m hP_am_deriv hP_deriv_cont_am
    (intervalIntegrable_div_sqrt_of_simple_zeros ha_m hP_cont hP_pos hP_am hd_m
      hP_am_deriv.hasDerivWithinAt h0)

/-! ### Part 4: Change-of-variables integral formula -/

private lemma intervalIntegrable_mul_div_sqrt {a_m : ℝ} {P f : ℝ → ℝ}
    (ha_m : 0 < a_m)
    (hP_cont : ContinuousOn P (Set.Icc 0 a_m))
    (hP_pos : ∀ x ∈ Set.Ioo 0 a_m, 0 < P x)
    (hInt : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume 0 a_m)
    (hf : ContinuousOn f (Set.Icc 0 a_m)) :
    IntervalIntegrable (fun u => f u * u / Real.sqrt (P u)) volume 0 a_m := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hdom : IntervalIntegrable (fun u => M * (u / Real.sqrt (P u))) volume 0 a_m :=
    hInt.const_mul M
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha_m.le] at hdom ⊢
  have hmeas_f : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 a_m)) :=
    (hf.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hmeas_g : AEStronglyMeasurable (fun u => u / Real.sqrt (P u))
      (volume.restrict (Set.Ioc 0 a_m)) :=
    aestronglyMeasurable_div_sqrt_Ioc hP_cont hP_pos le_rfl le_rfl
  have hmeas : AEStronglyMeasurable (fun u => f u * u / Real.sqrt (P u))
      (volume.restrict (Set.Ioc 0 a_m)) := by
    have hEq : (fun u => f u * u / Real.sqrt (P u)) = f * (fun u => u / Real.sqrt (P u)) := by
      ext u; simp [mul_div_assoc]
    rw [hEq]
    exact hmeas_f.mul hmeas_g
  refine hdom.mono' hmeas ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Filter.Eventually.of_forall fun u hu => ?_
  rw [mul_div_assoc, norm_mul, Real.norm_of_nonneg (div_nonneg hu.1.le (Real.sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hM u ⟨hu.1.le, hu.2⟩) (div_nonneg hu.1.le (Real.sqrt_nonneg _))

private lemma integral_risingScaleFactor_eq {a_m : ℝ} {P f : ℝ → ℝ}
    (ha_m : 0 < a_m)
    (hP_cont : ContinuousOn P (Set.Icc 0 a_m))
    (hP_pos : ∀ x ∈ Set.Ioo 0 a_m, 0 < P x)
    (hInt : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume 0 a_m)
    (hf : ContinuousOn f (Set.Icc 0 a_m)) :
    ∫ t in (0 : ℝ)..(halfPeriod P a_m), f (risingScaleFactor P a_m t) =
      ∫ u in (0 : ℝ)..a_m, f u * u / Real.sqrt (P u) := by
  have htm_pos : 0 < halfPeriod P a_m := halfPeriod_pos ha_m hP_cont hP_pos hInt
  have hfr_cont : ContinuousOn (fun t => f (risingScaleFactor P a_m t))
      (Set.Icc 0 (halfPeriod P a_m)) :=
    hf.comp (continuousOn_risingScaleFactor ha_m hP_cont hP_pos hInt) fun t ht =>
      risingScaleFactor_mem_Icc ha_m hP_cont hP_pos hInt ht
  have hfr_int : IntervalIntegrable (fun t => f (risingScaleFactor P a_m t)) volume
      0 (halfPeriod P a_m) :=
    hfr_cont.intervalIntegrable_of_Icc htm_pos.le
  have hf_int := intervalIntegrable_mul_div_sqrt ha_m hP_cont hP_pos hInt hf
  let ε : ℕ → ℝ := fun n => a_m / ((n : ℝ) + 3)
  let δ : ℕ → ℝ := fun n => a_m * (1 - 1 / ((n : ℝ) + 3))
  have h_eq_n : ∀ n : ℕ,
      ∫ t in (timeOfFlight P (ε n))..(timeOfFlight P (δ n)), f (risingScaleFactor P a_m t) =
        ∫ u in (ε n)..(δ n), f u * u / Real.sqrt (P u) := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have hε_pos : 0 < ε n := div_pos ha_m hn_pos
    have hδ_lt : δ n < a_m := by
      dsimp only [δ]
      have : 0 < 1 / ((n : ℝ) + 3) := by positivity
      nlinarith
    have hε_lt_δ : ε n < δ n := by
      dsimp only [ε, δ]
      have h1 : (2 : ℝ) < (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : 1 / ((n : ℝ) + 3) < 1 - 1 / ((n : ℝ) + 3) := by
        rw [lt_sub_iff_add_lt]
        have hdiv : 2 / ((n : ℝ) + 3) < 1 := (div_lt_one hn_pos).mpr h1
        have hadd : 1 / ((n : ℝ) + 3) + 1 / ((n : ℝ) + 3) = 2 / ((n : ℝ) + 3) := by ring
        linarith
      rw [div_eq_mul_one_div]
      exact mul_lt_mul_of_pos_left h2 ha_m
    have hsub_ioo : Set.uIcc (ε n) (δ n) ⊆ Set.Ioo 0 a_m := by
      rw [Set.uIcc_of_le hε_lt_δ.le]
      exact fun u hu => ⟨lt_of_lt_of_le hε_pos hu.1, lt_of_le_of_lt hu.2 hδ_lt⟩
    have hT_deriv : ∀ u ∈ Set.uIcc (ε n) (δ n),
        HasDerivAt (timeOfFlight P) (u / Real.sqrt (P u)) u := fun u hu =>
      hasDerivAt_timeOfFlight hP_cont hP_pos hInt (hsub_ioo hu)
    have hT'_cont : ContinuousOn (fun u => u / Real.sqrt (P u)) (Set.uIcc (ε n) (δ n)) :=
      (continuousOn_div_sqrt_Ioo hP_cont hP_pos).mono hsub_ioo
    have hfr_cont_img : ContinuousOn (fun t => f (risingScaleFactor P a_m t))
        (timeOfFlight P '' Set.uIcc (ε n) (δ n)) := by
      refine hfr_cont.mono ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [← image_timeOfFlight_Icc ha_m hP_cont hP_pos hInt]
      exact ⟨u, Set.Ioo_subset_Icc_self (hsub_ioo hu), rfl⟩
    have hcov := intervalIntegral.integral_comp_mul_deriv' hT_deriv hT'_cont hfr_cont_img
    rw [← hcov]
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu_icc : u ∈ Set.Icc 0 a_m := Set.Ioo_subset_Icc_self (hsub_ioo hu)
    simp only [Function.comp_apply, risingScaleFactor_timeOfFlight ha_m hP_cont hP_pos hInt hu_icc,
      mul_div_assoc]
  have hinv_tendsto : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 3)) atTop (𝓝 0) := by
    refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).congr fun n => ?_
    simp only [Function.comp_apply]
    push_cast
    ring
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    have : (fun n : ℕ => a_m * (1 / ((n : ℝ) + 3))) = ε := by ext n; simp [ε, div_eq_mul_inv]
    rw [← this]; simpa using hinv_tendsto.const_mul a_m
  have hδ_tendsto : Tendsto δ atTop (𝓝 a_m) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_tendsto).const_mul a_m
    simpa [δ] using h1
  have hε_mem : ∀ n : ℕ, ε n ∈ Set.Icc 0 a_m := fun n => by
    have hn : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    exact ⟨(div_pos ha_m hn).le, div_le_self ha_m.le (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hδ_mem : ∀ n : ℕ, δ n ∈ Set.Icc 0 a_m := fun n => by
    have hn : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have h1 : 1 / ((n : ℝ) + 3) ≤ 1 := (div_le_one hn).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨mul_nonneg ha_m.le (by linarith), by nlinarith [div_pos one_pos hn]⟩
  have hT_cont := continuousOn_timeOfFlight ha_m.le hInt
  have hTε_tendsto : Tendsto (fun n => timeOfFlight P (ε n)) atTop (𝓝 0) := by
    have h1 := (hT_cont 0 (Set.left_mem_Icc.mpr ha_m.le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ε hε_tendsto
        (Filter.Eventually.of_forall hε_mem))
    simpa [Function.comp_def] using h1
  have hTδ_tendsto : Tendsto (fun n => timeOfFlight P (δ n)) atTop (𝓝 (halfPeriod P a_m)) := by
    have h1 := (hT_cont a_m (Set.right_mem_Icc.mpr ha_m.le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within δ hδ_tendsto
        (Filter.Eventually.of_forall hδ_mem))
    simpa [Function.comp_def, halfPeriod] using h1
  have hprim_L : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, f (risingScaleFactor P a_m s))
      (Set.Icc 0 (halfPeriod P a_m)) := by
    have hIntOn : IntegrableOn (fun s => f (risingScaleFactor P a_m s))
        [[(0 : ℝ), halfPeriod P a_m]] volume := by
      rw [Set.uIcc_of_le htm_pos.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le htm_pos.le).mp hfr_int
    have h := intervalIntegral.continuousOn_primitive_interval hIntOn
    rwa [Set.uIcc_of_le htm_pos.le] at h
  have hprim_R : ContinuousOn (fun u => ∫ x in (0 : ℝ)..u, f x * x / Real.sqrt (P x))
      (Set.Icc 0 a_m) := by
    have hIntOn : IntegrableOn (fun x => f x * x / Real.sqrt (P x)) [[(0 : ℝ), a_m]] volume := by
      rw [Set.uIcc_of_le ha_m.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le ha_m.le).mp hf_int
    have h := intervalIntegral.continuousOn_primitive_interval hIntOn
    rwa [Set.uIcc_of_le ha_m.le] at h
  have hLHS_tendsto : Tendsto
      (fun n => ∫ t in (timeOfFlight P (ε n))..(timeOfFlight P (δ n)),
        f (risingScaleFactor P a_m t))
      atTop (𝓝 (∫ t in (0 : ℝ)..(halfPeriod P a_m), f (risingScaleFactor P a_m t))) := by
    have hTε_mem : ∀ n, timeOfFlight P (ε n) ∈ Set.Icc 0 (halfPeriod P a_m) := fun n => by
      rw [← image_timeOfFlight_Icc ha_m hP_cont hP_pos hInt]
      exact ⟨ε n, hε_mem n, rfl⟩
    have hTδ_mem : ∀ n, timeOfFlight P (δ n) ∈ Set.Icc 0 (halfPeriod P a_m) := fun n => by
      rw [← image_timeOfFlight_Icc ha_m hP_cont hP_pos hInt]
      exact ⟨δ n, hδ_mem n, rfl⟩
    have h1 := (hprim_L (halfPeriod P a_m) (Set.right_mem_Icc.mpr htm_pos.le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hTδ_tendsto
        (Filter.Eventually.of_forall hTδ_mem))
    have h2 := (hprim_L 0 (Set.left_mem_Icc.mpr htm_pos.le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hTε_tendsto
        (Filter.Eventually.of_forall hTε_mem))
    have hsub := h1.sub h2
    simp only [intervalIntegral.integral_same, sub_zero] at hsub
    refine hsub.congr fun n => ?_
    simp only [Function.comp_apply]
    have hi1 : IntervalIntegrable (fun t => f (risingScaleFactor P a_m t)) volume
        0 (timeOfFlight P (ε n)) :=
      hfr_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc_of_le (hTε_mem n).1 (hTε_mem n).2))
    have hi2 : IntervalIntegrable (fun t => f (risingScaleFactor P a_m t)) volume
        (timeOfFlight P (ε n)) (timeOfFlight P (δ n)) :=
      hfr_int.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc_of_le (hTε_mem n).1 (hTε_mem n).2)
        (Set.mem_uIcc_of_le (hTδ_mem n).1 (hTδ_mem n).2))
    linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hRHS_tendsto : Tendsto
      (fun n => ∫ u in (ε n)..(δ n), f u * u / Real.sqrt (P u))
      atTop (𝓝 (∫ u in (0 : ℝ)..a_m, f u * u / Real.sqrt (P u))) := by
    have h1 := (hprim_R a_m (Set.right_mem_Icc.mpr ha_m.le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ_tendsto
        (Filter.Eventually.of_forall hδ_mem))
    have h2 := (hprim_R 0 (Set.left_mem_Icc.mpr ha_m.le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_tendsto
        (Filter.Eventually.of_forall hε_mem))
    have hsub := h1.sub h2
    simp only [intervalIntegral.integral_same, sub_zero] at hsub
    refine hsub.congr fun n => ?_
    simp only [Function.comp_apply]
    have hi1 : IntervalIntegrable (fun u => f u * u / Real.sqrt (P u)) volume 0 (ε n) :=
      hf_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc_of_le (hε_mem n).1 (hε_mem n).2))
    have hi2 : IntervalIntegrable (fun u => f u * u / Real.sqrt (P u)) volume (ε n) (δ n) :=
      hf_int.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc_of_le (hε_mem n).1 (hε_mem n).2)
        (Set.mem_uIcc_of_le (hδ_mem n).1 (hδ_mem n).2))
    linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  exact tendsto_nhds_unique hLHS_tendsto (hRHS_tendsto.congr fun n => (h_eq_n n).symm)

/-- Change-of-variables integral formula for the bang-to-crunch solution:
for any `f` continuous on `[0, a_m]`,
`∫ t in 0..(2 * t_m), f (a t) = 2 * ∫ u in 0..a_m, f u * u / √(P u)`. -/
theorem bang_to_crunch_integral_change_of_vars {a_m : ℝ} {P f : ℝ → ℝ}
    (ha_m : 0 < a_m)
    (hP_cont : ContinuousOn P (Set.Icc 0 a_m))
    (hP_pos : ∀ x ∈ Set.Ioo 0 a_m, 0 < P x)
    (hInt : IntervalIntegrable (fun x => x / Real.sqrt (P x)) volume 0 a_m)
    (hf : ContinuousOn f (Set.Icc 0 a_m)) :
    ∫ t in (0 : ℝ)..(2 * halfPeriod P a_m), f (bangToCrunchScaleFactor P a_m t) =
      2 * ∫ u in (0 : ℝ)..a_m, f u * u / Real.sqrt (P u) := by
  have htm_pos : 0 < halfPeriod P a_m := halfPeriod_pos ha_m hP_cont hP_pos hInt
  have ha_cont := continuousOn_bangToCrunchScaleFactor ha_m hP_cont hP_pos hInt
  have ha_maps : Set.MapsTo (bangToCrunchScaleFactor P a_m)
      (Set.Icc 0 (2 * halfPeriod P a_m)) (Set.Icc 0 a_m) := by
    intro t ht
    unfold bangToCrunchScaleFactor
    by_cases h : t ≤ halfPeriod P a_m
    · simp only [h, ↓reduceIte]
      exact risingScaleFactor_mem_Icc ha_m hP_cont hP_pos hInt ⟨ht.1, h⟩
    · simp only [h, ↓reduceIte]
      exact risingScaleFactor_mem_Icc ha_m hP_cont hP_pos hInt ⟨by linarith [ht.2], by linarith⟩
  have hfa_cont : ContinuousOn (fun t => f (bangToCrunchScaleFactor P a_m t))
      (Set.Icc 0 (2 * halfPeriod P a_m)) :=
    hf.comp ha_cont ha_maps
  have hfa_int_left : IntervalIntegrable (fun t => f (bangToCrunchScaleFactor P a_m t)) volume
      0 (halfPeriod P a_m) :=
    (hfa_cont.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc htm_pos.le
  have hfa_int_right : IntervalIntegrable (fun t => f (bangToCrunchScaleFactor P a_m t)) volume
      (halfPeriod P a_m) (2 * halfPeriod P a_m) :=
    (hfa_cont.mono (Set.Icc_subset_Icc_left htm_pos.le)).intervalIntegrable_of_Icc (by linarith)
  have h1 := intervalIntegral.integral_add_adjacent_intervals hfa_int_left hfa_int_right
  have h2 : ∫ t in (halfPeriod P a_m)..(2 * halfPeriod P a_m),
      f (bangToCrunchScaleFactor P a_m t) =
      ∫ t in (0 : ℝ)..(halfPeriod P a_m), f (bangToCrunchScaleFactor P a_m t) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t => f (bangToCrunchScaleFactor P a_m t)) (2 * halfPeriod P a_m)
      (a := (0 : ℝ)) (b := halfPeriod P a_m)
    have hsub1 : 2 * halfPeriod P a_m - halfPeriod P a_m = halfPeriod P a_m := by ring
    have hsub2 : 2 * halfPeriod P a_m - 0 = 2 * halfPeriod P a_m := by ring
    rw [hsub1, hsub2] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact congrArg f (bangToCrunchScaleFactor_symm P a_m t)
  have h3 : ∫ t in (0 : ℝ)..(halfPeriod P a_m), f (bangToCrunchScaleFactor P a_m t) =
      ∫ t in (0 : ℝ)..(halfPeriod P a_m), f (risingScaleFactor P a_m t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le htm_pos.le] at ht
    simp only [bangToCrunchScaleFactor, ht.2, ↓reduceIte]
  have h4 := integral_risingScaleFactor_eq ha_m hP_cont hP_pos hInt hf
  linarith

end PseudoRiemannian.Analysis
