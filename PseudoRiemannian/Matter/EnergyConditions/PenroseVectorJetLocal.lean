import PseudoRiemannian.Matter.EnergyConditions.PenroseFermi
import PseudoRiemannian.Matter.EnergyConditions.PenroseVariationJet
import PseudoRiemannian.Matter.EnergyConditions.PenroseOrientation

/-!
# Local energy and time orientation for vector screen variations

We work with an arbitrary regular two-parameter variation with straight
central ray. Its half squared speed is measured in the Fermi chart.
Whenever a nearby tangent is timelike there, it must be future directed
in every chart, even at the two ends of the parameter interval.
-/

namespace PseudoRiemannian.Penrose

open Set Filter Topology
open scoped ContDiff

namespace Variation

variable (G : Variation 2 4) {t u : ℝ}

private def params (p : ℝ × ℝ) : Fin 2 → ℝ := ![p.2,p.1]

private theorem params_cont : Continuous params := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_snd
  · exact continuous_fst

/-- Half the squared speed, with the variation parameter listed first. -/
noncomputable def halfSpeed (u t : ℝ) : ℝ := G.energy 0 ![t,u]

private theorem line_u (t u : ℝ) :
    HasDerivAt (fun v : ℝ => (![t,v] : Fin 2 → ℝ)) (Pi.single 1 1) u := by
  refine hasDerivAt_pi.mpr ?_
  intro i
  fin_cases i
  · simpa [Pi.single_apply] using hasDerivAt_const u t
  · simpa [Pi.single_apply] using hasDerivAt_id' u

private theorem line_t (t u : ℝ) :
    HasDerivAt (fun v : ℝ => (![v,u] : Fin 2 → ℝ)) (Pi.single 0 1) t := by
  refine hasDerivAt_pi.mpr ?_
  intro i
  fin_cases i
  · simpa [Pi.single_apply] using hasDerivAt_id' t
  · simpa [Pi.single_apply] using hasDerivAt_const t u

/-- The second derivative of the speed in the variation parameter is
jointly continuous at every point of the central interval. -/
theorem halfSpeed_cont (hp : ![t,0] ∈ G.domain) (hg : G.ambient.IsSmooth 2)
    (hG : G.Regular 3) :
    ContinuousAt (fun p : ℝ × ℝ => deriv (deriv (fun v => G.halfSpeed v p.2)) p.1)
      (0,t) := by
  have h0 : ContDiffOn ℝ 2 (G.energy 0) G.domain := by
    unfold energy pair MetricField.inner
    refine contDiffOn_const.mul (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_)
    exact (((hg μ ν).comp (G.contDiffOn_point (hG.of_le (by norm_num))) G.maps).mul
      (G.vel_reg hG 0 μ)).mul (G.vel_reg hG 0 ν)
  have h1 : ContDiffOn ℝ 1 (partialDeriv 1 (G.energy 0)) G.domain :=
    contDiffOn_partialDeriv 1 G.isOpen_domain h0
  have h2 : ContDiffOn ℝ 0 (partialDeriv 1 (partialDeriv 1 (G.energy 0))) G.domain :=
    contDiffOn_partialDeriv 1 G.isOpen_domain h1
  have hc := (h2.continuousOn.continuousAt (G.isOpen_domain.mem_nhds hp)).comp
    (f := params) (x := ((0 : ℝ),t)) params_cont.continuousAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [params_cont.continuousAt (x := ((0 : ℝ),t))
    (G.isOpen_domain.mem_nhds hp)] with p h
  have hd := differentiableAt_partialDeriv 1 G.isOpen_domain h le_rfl h0
  have he := hd.hasFDerivAt.comp_hasDerivAt p.1 (line_u p.2 p.1)
  apply HasDerivAt.deriv
  apply he.congr_of_eventuallyEq
  filter_upwards [(line_u p.2 p.1).continuousAt (G.isOpen_domain.mem_nhds h)] with v hv
  exact ((differentiableAt_of_contDiffOn G.isOpen_domain hv (by norm_num) h0).hasFDerivAt.comp_hasDerivAt
    v (line_u p.2 v)).deriv

end Variation

namespace Surface.InitialNormals.Fermi

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S} {D : L.InitialNormals}
  {a : S × Bool} {γ : ℝ → ℝ × X} {T : ℝ} (F : D.Fermi a γ T)

open Variation

/-- Map a coordinate variation back into the spacetime. -/
noncomputable def worldCurve (G : Variation 2 4) (u t : ℝ) : ℝ × X :=
  (A.coord F.i).symm (G.point ![t,u])

private theorem worldCurve_timelike (ht : A.TimelikeLines) (G : Variation 2 4)
    (hg : G.ambient = A.atlas.chart F.i) (hs : G.Regular 3)
    {u t : ℝ} (hm : ![t,u] ∈ G.domain)
    (hf : (A.coframe F.i).IsFutureDirected (G.point ![t,u]) (G.vel 0 ![t,u]))
    (hn : G.halfSpeed u t < 0) : A.FutureTimelikeAt (F.worldCurve G u) t := by
  let e := A.coord F.i
  let line (v : ℝ) : Fin 2 → ℝ := ![v,u]
  have hline : ContDiff ℝ 1 line := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_id
    · exact contDiff_const
  have hmap {v : ℝ} (hv : line v ∈ G.domain) : G.point (line v) ∈ e.target := by
    unfold e
    rw [A.target, ← hg]
    exact G.maps hv
  have hl : ContDiffAt ℝ 1 (G.point ∘ line) t :=
    ((G.contDiffOn_point (hs.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3))).contDiffAt
      (G.isOpen_domain.mem_nhds hm)).comp t (f := line) hline.contDiffAt
  have he : A.coord F.i ∘ F.worldCurve G u =ᶠ[𝓝 t] G.point ∘ line := by
    filter_upwards [hline.continuous.continuousAt (x := t) (G.isOpen_domain.mem_nhds hm)] with v hv
    exact e.right_inv (hmap hv)
  have hv : deriv (A.coord F.i ∘ F.worldCurve G u) t = G.vel 0 ![t,u] := by
    rw [he.deriv_eq]
    apply HasDerivAt.deriv
    apply hasDerivAt_pi.mpr
    intro μ
    exact (differentiableAt_of_contDiffOn G.isOpen_domain hm (by norm_num)
      (hs μ)).hasFDerivAt.comp_hasDerivAt t (line_t t u)
  have hct : ContinuousAt (F.worldCurve G u) t :=
    (e.continuousAt_symm (hmap (v := t) hm)).comp (f := G.point ∘ line) hl.continuousAt
  have hsrc : F.worldCurve G u t ∈ e.source := e.map_target (hmap (v := t) hm)
  refine A.futureTimelikeAt_of_chart ht hct (i := F.i) hsrc (hl.congr_of_eventuallyEq he) ?_ ?_
  · rw [hv, show A.coord F.i _ = G.point ![t,u] from he.eq_of_nhds]
    unfold halfSpeed energy pair at hn
    rw [hg] at hn
    unfold MetricField.IsTimelike
    linarith only [hn]
  · rw [hv, show A.coord F.i _ = G.point ![t,u] from he.eq_of_nhds]
    exact hf

private theorem future_k (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (hT : 0 < T) (h : D.data.Segment a γ T) {t : ℝ} (hr : t ∈ Icc 0 T) :
    (A.coframe F.i).IsFutureDirected (F.x + t • F.k) F.k := by
  have hγ := ((h.2.2 t hr).2 F.i (F.inside t hr)).1.differentiableAt (by norm_num)
  have hd : HasDerivAt (fun u : ℝ => F.x + u • F.k) F.k t := by
    have h₁ := ((hasDerivAt_id' t).smul_const F.k).const_add F.x
    rw [one_smul] at h₁
    exact h₁
  have hv : deriv (A.coord F.i ∘ γ) t = F.k :=
    (uniqueDiffOn_Icc hT t hr).eq_deriv _ hγ.hasDerivAt.hasDerivWithinAt
      (hd.hasDerivWithinAt.congr F.straight (F.straight _ hr))
  have hf := A.segment_future ht hc _ _ _ _ h t hr F.i (F.inside t hr)
  rwa [F.straight t hr, hv] at hf

/-- Uniform future orientation follows from the original geodesic's
initial direction and continuity of the variation. -/
theorem worldCurve_piece (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (hT : 0 < T) (h : D.data.Segment a γ T) (G : Variation 2 4)
    (hg : G.ambient = A.atlas.chart F.i) (hs : G.Regular 3)
    (hm : ∀ t ∈ Icc 0 T, ![t,0] ∈ G.domain)
    (hx : ∀ t : ℝ, G.point ![t,0] = F.x + t • F.k)
    (hv : ∀ t : ℝ, G.vel 0 ![t,0] = F.k) :
    ∀ᶠ u in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 T, G.halfSpeed u t < 0 →
      A.FutureTimelikeAt (F.worldCurve G u) t := by
  apply uniform_variation_parameter (P := fun p => G.halfSpeed p.1 p.2 < 0 →
    A.FutureTimelikeAt (F.worldCurve G p.1) p.2)
  intro t hr
  let w (p : ℝ × ℝ) := ∑ μ, (A.coframe F.i).coframe (G.point (params p)) 0 μ * G.vel 0 (params p) μ
  have hmem := hm t hr
  have hdom : G.point ![t,0] ∈ (A.atlas.chart F.i).domain := hg ▸ G.maps hmem
  have hw : ContinuousAt w ((0 : ℝ),t) := by
    have hpt := (G.differentiableAt_point hmem (by norm_num) hs).continuousAt
    refine tendsto_finsetSum _ fun μ _ => ?_
    have hrow := ((hc F.i μ).continuousAt ((A.atlas.chart F.i).isOpen_domain.mem_nhds hdom)).comp hpt
    have hvel := (G.differentiableAt_tangent hmem (by norm_num) hs 0 μ).continuousAt
    exact (hrow.mul hvel).comp (f := params) (x := ((0 : ℝ),t)) params_cont.continuousAt
  have hw0 : 0 < w (0,t) := by
    have hf := F.future_k ht hc hT h hr
    rw [← hx t, ← hv t] at hf
    exact hf
  have he : ∀ᶠ p in 𝓝 ((0 : ℝ),t), params p ∈ G.domain :=
    params_cont.continuousAt (G.isOpen_domain.mem_nhds hmem)
  filter_upwards [he, continuousAt_const.eventually_lt hw hw0] with p hp hp'
  exact F.worldCurve_timelike ht G hg hs hp hp'

end Surface.InitialNormals.Fermi
end PseudoRiemannian.Penrose
