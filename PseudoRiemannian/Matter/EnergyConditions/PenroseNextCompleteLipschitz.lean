import PseudoRiemannian.Matter.EnergyConditions.PenroseNextCompleteManifold
import Mathlib.Analysis.ODE.ExistUnique

/-! # Compact-tail continuation for locally Lipschitz vector fields -/

open Set Filter Function Metric Bundle
open scoped Topology Manifold NNReal

namespace PseudoRiemannian.Penrose

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]

/-- Each extended chart centered at an initial point has a neighborhood
on which the coordinate vector field is Lipschitz. -/
def ManifoldLocallyLipschitz (v : (x : M) → TangentSpace I x) : Prop :=
  ∀ x, ∃ K : ℝ≥0, ∃ s ∈ 𝓝 (extChartAt I x x), LipschitzOnWith K (integralChartField v x) s

private theorem local_picard_of_lipschitz {f : E → E} {x : E} {K : ℝ≥0} {s : Set E}
    (hs : s ∈ 𝓝 x) (hK : LipschitzOnWith K f s) :
    ∃ (ε : ℝ) (hε : 0 < ε) (a r L : ℝ≥0) (_ : 0 < r),
      IsPicardLindelof (fun _ ↦ f) (tmin := 0 - ε) (tmax := 0 + ε)
        ⟨0, by simp [hε.le]⟩ x a r L K := by
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.mp hs
  let a : ℝ≥0 := ⟨δ / 2, by positivity⟩
  let r : ℝ≥0 := ⟨δ / 4, by positivity⟩
  let L : ℝ≥0 := K * a + ‖f x‖₊ + 1
  let ε : ℝ := ((a : ℝ) - r) / ((L : ℝ) + 1)
  have hr : 0 < r := by
    apply NNReal.coe_pos.mp
    change 0 < δ / 4
    linarith
  have har : (r : ℝ) < a := by change δ / 4 < δ / 2; linarith
  have hL : 0 < (L : ℝ) + 1 := by positivity
  have hε : 0 < ε := div_pos (sub_pos.mpr har) hL
  have hball : closedBall x a ⊆ s :=
    (closedBall_subset_ball (half_lt_self hδ)).trans hδs
  refine ⟨ε, hε, a, r, L, hr, IsPicardLindelof.of_time_independent ?_ (hK.mono hball) ?_⟩
  · intro y hy
    have hn : ‖y - x‖ ≤ a := mem_closedBall_iff_norm.mp hy
    have h := hK.norm_sub_le (hball hy) (mem_of_mem_nhds hs)
    calc
      ‖f y‖ ≤ ‖f y - f x‖ + ‖f x‖ := norm_le_norm_sub_add _ _
      _ ≤ K * (a : ℝ) + ‖f x‖ :=
        add_le_add_left (h.trans (mul_le_mul_of_nonneg_left hn K.coe_nonneg)) _
      _ ≤ L := by dsimp [L]; push_cast; linarith
  · simp only [zero_add, sub_zero, sub_sub_cancel, max_self]
    dsimp only [ε]
    rw [← mul_div_assoc, div_le_iff₀ hL]
    nlinarith [sub_nonneg.mpr har.le]

/-- A locally Lipschitz manifold field supplies uniform local existence and
continuous dependence. -/
theorem local_manifold_flow_of_lipschitz [BoundarylessManifold I M]
    {v : (x : M) → TangentSpace I x} (hv : ManifoldLocallyLipschitz v) (x : M) :
    ∃ ε > (0 : ℝ), ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ F : ℝ → M → M,
      ContinuousOn (uncurry F) (Ioo (-ε) ε ×ˢ U) ∧
      ∀ y ∈ U, F 0 y = y ∧ IsMIntegralCurveOn (fun t => F t y) v (Ioo (-ε) ε) := by
  obtain ⟨K, s, hs, hK⟩ := hv x
  obtain ⟨ε, hε, a, r, L, hr, hp⟩ := local_picard_of_lipschitz hs hK
  exact local_manifold_flow_of_picard v x hε hr hp

private theorem integral_eq_near {v : (x : M) → TangentSpace I x}
    (hv : ManifoldLocallyLipschitz v) {f g : ℝ → M} {t : ℝ}
    (hf : IsMIntegralCurveAt f v t) (hg : IsMIntegralCurveAt g v t) (h : f t = g t) :
    f =ᶠ[𝓝 t] g := by
  let e := extChartAt I (f t)
  let w := integralChartField v (f t)
  obtain ⟨K, s, hs, hlip⟩ := hv (f t)
  have hsrc {c : ℝ → M} (hc : IsMIntegralCurveAt c v t) (hc' : f t = c t) :
      ∀ᶠ u in 𝓝 t, c u ∈ e.source := by
    apply hc.continuousAt
    have h : c t ∈ e.source := hc' ▸ mem_extChartAt_source (I := I) (f t)
    exact isOpen_extChartAt_source (f t) |>.mem_nhds h
  have hd {c : ℝ → M} (hc : IsMIntegralCurveAt c v t) (hc' : f t = c t) :
      ∀ᶠ u in 𝓝 t, HasDerivAt (e ∘ c) (w ((e ∘ c) u)) u ∧ (e ∘ c) u ∈ s := by
    have hce : ContinuousAt e (c t) :=
      continuousAt_extChartAt' (I := I) (hsrc hc hc').self_of_nhds
    have hc_cont : ContinuousAt (e ∘ c) t := hce.comp hc.continuousAt
    have hs' : ∀ᶠ u in 𝓝 t, (e ∘ c) u ∈ s :=
      hc_cont (by rw [Function.comp_apply, ← hc']; exact hs)
    have hder := hc.eventually_hasDerivAt
    filter_upwards [hsrc hc hc', hder, hs'] with u hu hder hu'
    refine ⟨?_, hu'⟩
    rw [← hc'] at hder
    change HasDerivAt (e ∘ c)
      (tangentCoordChange I (e.symm (e (c u))) (f t) (e.symm (e (c u)))
        (v (e.symm (e (c u))))) u
    rw [e.left_inv hu]
    exact hder
  have heq : e ∘ f =ᶠ[𝓝 t] e ∘ g := ODE_solution_unique_of_eventually
    (v := fun _ => w) (s := fun _ => s) (.of_forall fun _ => hlip)
    (hd hf rfl) (hd hg h) (congrArg e h)
  filter_upwards [heq, hsrc hf rfl, hsrc hg h] with u hu hfu hgu
  exact e.injOn hfu hgu hu

/-- Local manifold solutions suitable for compact-tail continuation. -/
def lipschitzManifoldLocalSolution [BoundarylessManifold I M] [T2Space M]
    {v : (x : M) → TangentSpace I x} (hv : ManifoldLocallyLipschitz v) : LocalSolution M where
  atTime f t := IsMIntegralCurveAt f v t
  germ := by
    intro f g t h hf
    filter_upwards [hf, h.eventuallyEq_nhds] with r hr he
    rw [← he.eq_of_nhds]
    exact hr.congr_of_eventuallyEq he.symm
  local_exists x := by
    obtain ⟨ε, hε, U, hU, hxU, F, _, hF⟩ := local_manifold_flow_of_lipschitz hv x
    refine ⟨ε, hε, U, hU.mem_nhds hxU, fun y hy t => ?_⟩
    let f : ℝ → M := (fun s => F s y) ∘ (· - t)
    refine ⟨f, by simpa [f] using (hF y hy).1, ?_⟩
    have hODE : IsMIntegralCurveOn f v {s | s - t ∈ Ioo (-ε) ε} :=
      isMIntegralCurveOn_comp_sub.mpr (hF y hy).2
    intro r hr
    apply hODE.isMIntegralCurveAt
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) (fun s hs => ?_)
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  unique := by
    intro f g a b t ht he hf hg
    let D := Ioo a b
    let E₀ : Set D := {s | f s = g s}
    have hc₁ : Continuous (fun s : D => f s) := continuous_iff_continuousAt.mpr
      (fun s => (hf s s.property).continuousAt.comp continuousAt_subtype_val)
    have hc₂ : Continuous (fun s : D => g s) := continuous_iff_continuousAt.mpr
      (fun s => (hg s s.property).continuousAt.comp continuousAt_subtype_val)
    have hc : IsClosed E₀ := isClosed_eq hc₁ hc₂
    have ho : IsOpen E₀ := isOpen_iff_mem_nhds.mpr fun s hs =>
      (continuousAt_subtype_val :
        ContinuousAt ((↑) : D → ℝ) s) (integral_eq_near hv (hf s s.property) (hg s s.property) hs)
    let _ : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
    have hall : E₀ = univ := IsClopen.eq_univ ⟨hc, ho⟩ ⟨⟨t, ht⟩, he⟩
    intro r hr
    exact show (⟨r, hr⟩ : D) ∈ E₀ by rw [hall]; exact mem_univ _

end PseudoRiemannian.Penrose
