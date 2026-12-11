import PseudoRiemannian.Matter.EnergyConditions.PenroseGlobalSpray
import PseudoRiemannian.Matter.EnergyConditions.PenroseTransport

/-! # Short null geodesics in a covering atlas via Picard–Lindelöf -/

namespace PseudoRiemannian.Penrose

open Set Filter Topology
open scoped ContDiff

local notation "V" => (Fin 4 → ℝ)

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {K : Type*}


private theorem phase_velocity {z : ℝ → V × V} {r : ℝ} {w : V × V}
    (hz : HasDerivAt z w r) : HasDerivAt (fun u => (z u).2) w.2 r :=
  (ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp_hasDerivAt r hz

private theorem phase_position {z : ℝ → V × V} {r : ℝ} {w : V × V}
    (hz : HasDerivAt z w r) : HasDerivAt (fun u => (z u).1) w.1 r :=
  (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivAt r hz

/-- On an open interval, the coordinate curve of a phase solution is C². -/
private theorem regular_curve {g : MetricField 4} {I : Set ℝ} (hI : IsOpen I)
    (hg : g.IsSmooth 2) (z : ℝ → V × V) (c : ℝ → V)
    (hz : ∀ r ∈ I, HasDerivAt z (chartSpray g (z r)) r)
    (hx : ∀ r ∈ I, (z r).1 ∈ g.domain)
    (hc : ∀ r ∈ I, HasDerivAt c (z r).2 r) :
    ContDiffOn ℝ 2 c I := by
  have hfield : ContinuousOn (chartSpray g ∘ z) I := fun r hr =>
    ((chartSpray_smooth hg (hx r hr)).continuousAt.comp (hz r hr).continuousAt).continuousWithinAt
  have hv (r : ℝ) (hr : r ∈ I) :
      HasDerivAt (fun t => (z t).2) (chartSpray g (z r)).2 r :=
    phase_velocity (hz r hr)
  have hvel : ContDiffOn ℝ 1 (fun r => (z r).2) I := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hI]
    refine ⟨fun r hr => (hv r hr).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr ?_⟩
    exact hfield.snd.congr (fun r hr => (hv r hr).deriv)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hI]
  exact ⟨fun r hr => (hc r hr).differentiableAt.differentiableWithinAt, by simp,
    hvel.congr (fun r hr => (hc r hr).deriv)⟩

private theorem phase_geodesic {g : MetricField 4} {I : Set ℝ} (hI : IsOpen I)
    (z : ℝ → V × V) (c : ℝ → V)
    (hz : ∀ r ∈ I, HasDerivAt z (chartSpray g (z r)) r)
    (he : ∀ r ∈ I, c r = (z r).1)
    (hc : ∀ r ∈ I, HasDerivAt c (z r).2 r) (r : ℝ) (hr : r ∈ I) :
    g.IsGeodesicAt c r := by
  have hvel (j : Fin 4) : curveVel c j =ᶠ[𝓝 r] fun t => (z t).2 j := by
    filter_upwards [hI.mem_nhds hr] with t ht
    exact (hasDerivAt_pi.mp (hc t ht) j).deriv
  have hv : HasDerivAt (fun t => (z t).2) (chartSpray g (z r)).2 r :=
    phase_velocity (hz r hr)
  intro i
  have heq : curveAcc c i r = (chartSpray g (z r)).2 i := by
    have h := ((hasDerivAt_pi.mp hv i).congr_of_eventuallyEq (hvel i)).deriv
    simp only [curveAcc, iteratedDeriv_succ, iteratedDeriv_zero]
    exact h
  rw [heq, he r hr]
  simp_rw [fun j => (hvel j).eq_of_nhds]
  exact neg_add_cancel _


/-- A regular affine null ray at one parameter, in all charts through its event. -/
def SplitAtlas.RegularNullAt (A : SplitAtlas X ι) (γ : ℝ → ℝ × X) (r : ℝ) : Prop :=
  ContinuousAt γ r ∧ ∀ i, γ r ∈ (A.coord i).source →
    let c := A.coord i ∘ γ
    ContDiffAt ℝ 2 c r ∧ (A.atlas.chart i).IsGeodesicAt c r ∧
      (A.atlas.chart i).IsNull (c r) (deriv c r) ∧ deriv c r ≠ 0

/-- Local two-sided null geodesic existence at an arbitrary affine time.
The tangent may have either orientation in the chosen chart. -/
theorem exists_local_null_geodesic (A : SplitAtlas X ι) (i : ι) (u : ℝ)
    (x : ℝ × X) (hx : x ∈ (A.coord i).source)
    (w : V) (hw : w ≠ 0) (hn : (A.atlas.chart i).IsNull (A.coord i x) w) :
    ∃ γ : ℝ → ℝ × X, γ u = x ∧ HasDerivAt (A.coord i ∘ γ) w u ∧
      ∀ᶠ t in 𝓝 u, A.RegularNullAt γ t := by
  let e := A.coord i
  let g := A.atlas.chart i
  let p : V × V := (e x, w)
  have hp : p.1 ∈ g.domain := by
    change e x ∈ (A.atlas.chart i).domain
    rw [← A.target i]
    exact e.map_source hx
  have hg : g.IsSmooth 2 := A.atlas.smooth_chart i
  obtain ⟨z, hz0, ε, hε, hz⟩ :=
    (chartSpray_smooth (p := p) hg hp).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ u
  have h0 : u ∈ Ioo (u-ε) (u+ε) := ⟨by linarith, by linarith⟩
  have hC := (hz u h0).continuousAt
  have hp₀ : (z u).1 ∈ g.domain := by rwa [hz0]
  have hv₀ : (z u).2 ≠ 0 := by rw [hz0]; exact hw
  let I := Ioo (u-ε) (u+ε) ∩ {t | (z t).1 ∈ g.domain ∧ (z t).2 ≠ 0}
  have hf : ∀ᶠ t in 𝓝 u, (z t).1 ∈ g.domain :=
    hC.fst (g.isOpen_domain.mem_nhds hp₀)
  have hI : I ∈ 𝓝 u := inter_mem (isOpen_Ioo.mem_nhds h0)
    (hf.and (hC.snd.eventually_ne hv₀))
  obtain ⟨d,hd,hdI⟩ := Metric.mem_nhds_iff.mp hI
  let J := Metric.ball u d
  have ho : IsOpen J := Metric.isOpen_ball
  have hinit : u ∈ J := Metric.mem_ball_self hd
  have hzs : ∀ t ∈ J, HasDerivAt z (chartSpray g (z t)) t := fun t ht => hz t (hdI ht).1
  have hdom : ∀ t ∈ J, (z t).1 ∈ g.domain := fun _ ht => (hdI ht).2.1
  have htar : ∀ t ∈ J, (z t).1 ∈ e.target := by
    intro t ht
    change _ ∈ (A.coord i).target
    rw [A.target]
    exact hdom t ht
  let γ (t : ℝ) := e.symm (z t).1
  let c := e ∘ γ
  have he : ∀ t ∈ J, c t = (z t).1 := fun t ht => e.right_inv (htar t ht)
  have hc : ∀ t ∈ J, HasDerivAt c (z t).2 t := by
    intro t ht
    have h : HasDerivAt (fun u => (z u).1) (z t).2 t := phase_position (hzs t ht)
    exact h.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (ho.mem_nhds ht) (fun u hu => he u hu))
  have hr := regular_curve ho hg z c hzs hdom hc
  have hgeo : g.IsGeodesic c J := by
    intro t ht
    exact ⟨by rw [he t ht]; exact hdom t ht, phase_geodesic ho z c hzs he hc t ht⟩
  have hnorm (t : ℝ) (ht : t ∈ J) :
      g.curveNormSq c t = g.inner (c t) (deriv c t) (deriv c t) := by
    have hv (j : Fin 4) : curveVel c j t = deriv c t j := by
      rw [(hc t ht).deriv]
      exact (hasDerivAt_pi.mp (hc t ht) j).deriv
    simp only [MetricField.curveNormSq, MetricField.inner, hv]
  have hnull : g.curveNormSq c u = 0 := by
    rw [hnorm u hinit, (hc u hinit).deriv, he u hinit, hz0]
    exact hn
  refine ⟨γ, ?_, ?_, ?_⟩
  · unfold γ
    rw [hz0]
    exact e.left_inv hx
  · have h := hc u hinit
    rw [hz0] at h
    exact h
  · filter_upwards [ho.mem_nhds hinit] with t h
    have hγ : ContinuousAt γ t :=
      (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (htar t h))).comp
        (f := fun u => (z u).1) (hzs t h).continuousAt.fst
    refine ⟨hγ, fun j hj => A.transport (i := i) (j := j) hγ
      (e.map_target (htar t h)) hj (hr.contDiffAt (ho.mem_nhds h)) (hgeo t h).2 ?_ ?_⟩
    · have hh := g.geodesic_normSq_const (convex_ball _ _) (fun j k => (hg j k).of_le (by norm_num))
        (fun r hr' μ => contDiffAt_pi.mp (hr.contDiffAt (ho.mem_nhds hr')) μ) hgeo h hinit
      rw [hnorm t h, hnull] at hh
      exact hh
    · change deriv c t ≠ 0
      rw [(hc t h).deriv]
      exact (hdI h).2.2

/-- Picard–Lindelöf gives a local null segment from every datum in a
covering atlas. The geodesic tangent norm is conserved in the initial
chart. Transport through chart changes gives the affine geodesic equation
and a nonzero null tangent in every chart containing the point. -/
theorem exists_short_null_segment (N : NullData A K) (a : K) :
    ∃ s > 0, ∃ γ, N.Segment a γ s := by
  obtain ⟨γ, hγ, hd, hr⟩ := exists_local_null_geodesic A (N.index a) 0 (N.start a)
    (N.source a) (N.vel a) (N.nonzero a) (N.null a)
  obtain ⟨d, hd', hsub⟩ := Metric.mem_nhds_iff.mp hr
  refine ⟨d / 2, half_pos hd', γ, hγ, hd, fun t ht => hsub ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  exact ht.2.trans_lt (half_lt_self hd')

variable [TopologicalSpace K] [CompactSpace K] {U : Set (ℝ × X)}

/-- Single-chart version with both ODE inputs discharged. -/
theorem null_geodesic_incompleteness_one_chart [Subsingleton ι] [PreconnectedSpace X] [NoncompactSpace X]
    (N : NullData A K) (hfut : VerticalFuture U) (hne : U.Nonempty) (hproper : U ≠ univ)
    (hn : A.NullConvergence) (θ₀ : K → ℝ) (hcont : Continuous θ₀)
    (hneg : ∀ a, θ₀ a < 0)
    (i : ι) (hs : Continuous N.start) (hv : Continuous N.vel)
    (hgen : ∀ q ∈ frontier U, ∃ a γ t θ, 0 ≤ t ∧ N.Segment a γ t ∧ γ t = q ∧
      θ 0 = θ₀ a ∧ ∀ r ∈ Ico 0 t, A.RegularOpticsAt γ θ r) :
    ∃ a, (∃ s > 0, ∃ γ, N.Segment a γ s) ∧
      ∀ η, ¬N.Segment a η (-2 / θ₀ a) := by
  have hstay : ∀ a γ t, 0 ≤ t → N.Segment a γ t → ∀ r ∈ Icc 0 t, γ r ∈ (A.coord i).source := by
    intro a γ t _ _ r _
    obtain ⟨j,hj⟩ := A.cover (γ r)
    rwa [Subsingleton.elim i j]
  obtain ⟨F,hflow,heval⟩ := exists_continuous_chart_flow N i (fun _ => Subsingleton.elim _ _) hs hv hstay
  exact null_geodesic_incompleteness N hfut hne hproper hn θ₀ hcont hneg
    (exists_short_null_segment N) F hflow heval hgen


end PseudoRiemannian.Penrose
