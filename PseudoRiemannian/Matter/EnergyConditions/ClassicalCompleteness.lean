import PseudoRiemannian.Matter.EnergyConditions.ClassicalNormalizedTheorem

/-!
# Failure of future null completeness as an initial value statement

Two future null affine geodesics with the same initial position and tangent agree over
their common interval. Local uniqueness for the spray propagates through
overlapping charts. This converts nonextension of one ray into failure of
existence through its lifetime for all solutions with those initial data.
-/

namespace PseudoRiemannian.Penrose.C4Metric

open Set Filter Topology
open scoped Manifold ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "Iₘ" => 𝓘(ℝ, V)
local notation "Iₛ" => 𝓘(ℝ, B)
local notation "Iᵣ" => 𝓘(ℝ, ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold Iₘ ∞ M]
  (g : C4Metric M) (W : g.TimeOrientation)
  {γ η : ℝ → M} {t : ℝ}

private def sameData (γ η : ℝ → M) (t : ℝ) : Prop :=
  γ t = η t ∧ mfderiv Iᵣ Iₘ γ t (1 : ℝ) = mfderiv Iᵣ Iₘ η t (1 : ℝ)

variable (e : OpenPartialHomeomorph M V) (he : e ∈ IsManifold.maximalAtlas Iₘ ∞ M)

private theorem phase_info (h : g.FutureNullGeodesicAt W γ t) (hs : γ t ∈ e.source) :
    let x := phaseCurve (e ∘ γ)
    HasDerivAt x (chartSpray (g.chart e he) (x t)) t ∧
    coordinateLift e (e (γ t)) (x t).2 = mfderiv Iᵣ Iₘ γ t (1 : ℝ) := by
  intro x
  have hc : ContMDiffAt Iₘ Iₘ 2 e (γ t) :=
    (contMDiffAt_of_mem_maximalAtlas he hs).of_le (by simp)
  have hd : ContDiffAt ℝ 2 (e ∘ γ) t := (hc.comp t h.1).contDiffAt
  refine ⟨phaseCurve_hasDerivAt hd (h.2.2.2 e he hs), ?_⟩
  have hv : (x t).2 = mfderiv Iᵣ Iₘ (e ∘ γ) t (1 : ℝ) := by
    rw [mfderiv_eq_fderiv]
    funext i
    exact (hasDerivAt_pi.mp (hd.differentiableAt (by norm_num)).hasDerivAt i).deriv
  rw [hv, mfderiv_comp t (hc.mdifferentiableAt (by norm_num))
    (h.1.mdifferentiableAt (by norm_num))]
  exact coordinateLift_chart_mfderiv e he hs _

include he in
private theorem phase_iff (h : g.FutureNullGeodesicAt W γ t)
    (k : g.FutureNullGeodesicAt W η t) (hs : γ t ∈ e.source) (hu : η t ∈ e.source) :
    phaseCurve (e ∘ γ) t = phaseCurve (e ∘ η) t ↔ sameData γ η t := by
  have hx := (g.phase_info W e he h hs).2
  have hy := (g.phase_info W e he k hu).2
  unfold sameData
  rw [← hx, ← hy]
  constructor
  · intro eq
    have hp := e.injOn hs hu (congrArg Prod.fst eq)
    exact ⟨hp, by rw [hp,eq]⟩
  rintro ⟨hp,hv⟩
  refine Prod.ext (congrArg e hp) ?_
  rw [← hp] at hv
  exact (coordinateLiftEquiv e he (e.map_source hs)).injective hv

private theorem spray_agreement {x y : ℝ → V × V} {v : V × V → V × V}
    {a b : ℝ} {D : Set (V × V)} {K : NNReal} (hl : LipschitzOnWith K v D)
    (hx : ∀ r ∈ Icc a b, HasDerivAt x (v (x r)) r ∧ x r ∈ D)
    (hy : ∀ r ∈ Icc a b, HasDerivAt y (v (y r)) r ∧ y r ∈ D)
    (hab : a ≤ b) : x a = y a ↔ x b = y b := by
  have cx : ContinuousOn x (Icc a b) := fun r hr => (hx r hr).1.continuousAt.continuousWithinAt
  have cy : ContinuousOn y (Icc a b) := fun r hr => (hy r hr).1.continuousAt.continuousWithinAt
  constructor
  · intro h
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => v) (s := fun _ => D)
      (fun _ _ => hl) cx (fun r hr => (hx r (Ico_subset_Icc_self hr)).1.hasDerivWithinAt)
      (fun r hr => (hx r (Ico_subset_Icc_self hr)).2) cy
      (fun r hr => (hy r (Ico_subset_Icc_self hr)).1.hasDerivWithinAt)
      (fun r hr => (hy r (Ico_subset_Icc_self hr)).2) h (right_mem_Icc.mpr hab)
  intro h
  exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => v) (s := fun _ => D)
    (fun _ _ => hl) cx (fun r hr => (hx r (Ioc_subset_Icc_self hr)).1.hasDerivWithinAt)
    (fun r hr => (hx r (Ioc_subset_Icc_self hr)).2) cy
    (fun r hr => (hy r (Ioc_subset_Icc_self hr)).1.hasDerivWithinAt)
    (fun r hr => (hy r (Ioc_subset_Icc_self hr)).2) h (left_mem_Icc.mpr hab)

variable [T2Space M] {T : ℝ}

private theorem local_agreement (hγ : ∀ r ∈ Ico 0 T, g.FutureNullGeodesicAt W γ r)
    (hη : ∀ r ∈ Ico 0 T, g.FutureNullGeodesicAt W η r) (ht : t ∈ Ico 0 T) :
    ∀ᶠ r in 𝓝[Ico 0 T] t, sameData γ η t ↔ sameData γ η r := by
  have h := hγ t ht
  have k := hη t ht
  by_cases hp : γ t = η t
  case neg =>
    filter_upwards [((h.1.continuousAt.ne_iff_eventually_ne k.1.continuousAt).mp hp).filter_mono
      nhdsWithin_le_nhds] with r hr
    exact iff_of_false (fun z => hp z.1) (fun z => hr z.1)
  let c := chartAt V (γ t)
  have hc : c ∈ IsManifold.maximalAtlas Iₘ ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hs : γ t ∈ c.source := mem_chart_source V _
  have hu : η t ∈ c.source := hp ▸ hs
  let x := phaseCurve (c ∘ γ)
  let y := phaseCurve (c ∘ η)
  have hx : ContinuousAt x t := (g.phase_info W c hc h hs).1.continuousAt
  have hy : ContinuousAt y t := (g.phase_info W c hc k hu).1.continuousAt
  have sources : ∀ᶠ r in 𝓝 t, γ r ∈ c.source ∧ η r ∈ c.source :=
    by filter_upwards [h.1.continuousAt (c.open_source.mem_nhds hs),
         k.1.continuousAt (c.open_source.mem_nhds hu)] with r hr hr' using ⟨hr,hr'⟩
  rw [← g.phase_iff W c hc h k hs hu]
  by_cases eq : x t = y t
  case neg =>
    filter_upwards [self_mem_nhdsWithin, (sources.and ((hx.ne_iff_eventually_ne hy).mp eq)).filter_mono
      nhdsWithin_le_nhds] with r hr hr'
    rw [← g.phase_iff W c hc (hγ r hr) (hη r hr) hr'.1.1 hr'.1.2]
    exact iff_of_false eq hr'.2
  have hm : (x t).1 ∈ (g.chart c hc).domain := c.map_source hs
  obtain ⟨K,D,hD,hL⟩ := (chartSpray_smooth (p := x t)
    (MetricField.IsSmooth.of_le _ (g.chart_smooth c hc) (by decide)) hm).exists_lipschitzOnWith
  have near : ∀ᶠ r in 𝓝 t, (γ r ∈ c.source ∧ η r ∈ c.source) ∧ x r ∈ D ∧ y r ∈ D :=
    by
      have hD' : D ∈ 𝓝 (y t) := eq ▸ hD
      filter_upwards [sources,hx hD,hy hD'] with r hr hr' hr'' using ⟨hr,hr',hr''⟩
  obtain ⟨l,u,hlu,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  have pair (a b : ℝ) (ha : a ∈ Ico 0 T) (hb : b ∈ Ico 0 T) (hl : l < a) (hu' : b < u)
      (hab : a ≤ b) : x a = y a ↔ x b = y b := by
    have hs' (r : ℝ) (hr : r ∈ Icc a b) := hsub
      (show r ∈ Ioo l u from ⟨hl.trans_le hr.1, hr.2.trans_lt hu'⟩)
    have hi (r : ℝ) (hr : r ∈ Icc a b) : r ∈ Ico 0 T := ⟨ha.1.trans hr.1, hr.2.trans_lt hb.2⟩
    exact spray_agreement hL
      (fun r hr => ⟨(g.phase_info W c hc (hγ r (hi r hr)) (hs' r hr).1.1).1, (hs' r hr).2.1⟩)
      (fun r hr => ⟨(g.phase_info W c hc (hη r (hi r hr)) (hs' r hr).1.2).1, (hs' r hr).2.2⟩) hab
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hlu)]
    with r hr hr'
  rw [← g.phase_iff W c hc (hγ r hr) (hη r hr) (hsub hr').1.1 (hsub hr').1.2]
  rcases le_total t r with ht'|ht'
  · exact pair t r ht hr hlu.1 hr'.2 ht'
  exact (pair r t hr ht hr'.1 hlu.2 ht').symm

/-- Initial position and velocity fix an affine null ray on the common interval. -/
theorem futureNull_unique (hγ : ∀ r ∈ Ico 0 T, g.FutureNullGeodesicAt W γ r)
    (hη : ∀ r ∈ Ico 0 T, g.FutureNullGeodesicAt W η r)
    (hp : γ 0 = η 0) (hv : mfderiv Iᵣ Iₘ γ 0 (1 : ℝ) = mfderiv Iᵣ Iₘ η 0 (1 : ℝ)) :
    EqOn γ η (Ico 0 T) := by
  intro r hr
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hr.1.trans_lt hr.2⟩
  have h := isPreconnected_Ico.induction₂' (fun s t => sameData γ η s → sameData γ η t)
    (fun t ht => (g.local_agreement W hγ hη ht).mono fun _ hh => ⟨hh.mp,hh.mpr⟩)
    (fun _ _ _ _ _ _ h₁ h₂ => h₂ ∘ h₁) h0 hr
  exact (h ⟨hp,hv⟩).1

/-- Every future null initial tangent produces an affine geodesic defined
for every nonnegative parameter. No particular initial surface is specified. -/
def FutureNullComplete : Prop :=
  ∀ (p : M) (u : TangentSpace Iₘ p), g.form p u u = 0 → g.form p u (W.field p) < 0 →
    ∃ γ : ℝ → M, γ 0 = p ∧ mfderiv Iᵣ Iₘ γ 0 (1 : ℝ) = u ∧
      ∀ r ≥ 0, g.FutureNullGeodesicAt W γ r

/-- Nonextension of a ray excludes even a solution through T specified
only by the initial data. No agreement on a positive interval is assumed. -/
theorem no_solution_through_of_nonextension
    (hγ : ∀ r ∈ Ico 0 T, g.FutureNullGeodesicAt W γ r)
    (hmax : ¬ ∃ η : ℝ → M, (∀ r ∈ Icc 0 T, g.FutureNullGeodesicAt W η r) ∧
      EqOn η γ (Ico 0 T)) :
    ¬ ∃ η : ℝ → M, η 0 = γ 0 ∧ mfderiv Iᵣ Iₘ η 0 (1 : ℝ) = mfderiv Iᵣ Iₘ γ 0 (1 : ℝ) ∧
      ∀ r ∈ Icc 0 T, g.FutureNullGeodesicAt W η r := by
  rintro ⟨η,hp,hv,hη⟩
  exact hmax ⟨η,hη,g.futureNull_unique W (fun r hr => hη r (Ico_subset_Icc_self hr)) hγ hp hv⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace B S] [IsManifold Iₛ 3 S]
  (hg : LorentzSignature g.form)
  (embed : S → M) (he : Topology.IsEmbedding embed) (hr : ContMDiff Iₛ Iₘ 3 embed)
  (hpos : g.Spacelike embed)

/-- The bounded conclusion contradicts the usual initial value formulation
of future null completeness. -/
theorem not_futureNullComplete_of_tangent
    (hi : g.TangentNullIncompleteness hg W embed he hr hpos) : ¬ g.FutureNullComplete W := by
  rintro hc
  obtain ⟨s,u,_,hn,hf,_,_,_,_,T,_,γ,hp,hv,hγ,hmax⟩ := hi
  obtain ⟨η,hq,hw,hη⟩ := hc (embed s) u hn hf
  exact g.no_solution_through_of_nonextension W hγ hmax
    ⟨η,hq.trans hp.symm, hw.trans hv.symm, fun r hr' => hη r hr'.1⟩

variable [SecondCountableTopology M] [PreconnectedSpace M]
  [Nonempty S] [CompactSpace S] {C : Set M} [NoncompactSpace C]
  (hC : g.TimelikeCauchy W C)
  (hn : g.NullRicciConvergence)
  (htrap : g.NegativeNormalizedExpansions hg W embed he hr hpos)

include hC hn htrap

/-- Penrose's theorem, in the initial value formulation, by direct comparison. -/
theorem penrose_not_complete_direct : ¬ g.FutureNullComplete W :=
  g.not_futureNullComplete_of_tangent W hg embed he hr hpos
    (g.penrose_direct hg W embed he hr hpos hC hn
      ((g.normalizedExpansions_iff_past hg W embed he hr hpos).mp htrap))

/-- Penrose's theorem, in the initial value formulation, by optical comparison. -/
theorem penrose_not_complete_optical : ¬ g.FutureNullComplete W :=
  g.not_futureNullComplete_of_tangent W hg embed he hr hpos
    (g.penrose_optical hg W embed he hr hpos hC hn
      ((g.normalizedExpansions_iff_past hg W embed he hr hpos).mp htrap))

end PseudoRiemannian.Penrose.C4Metric
