import PseudoRiemannian.Matter.EnergyConditions.PenroseGlobal
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Thickening

/-!
# A sufficient ODE input for the Penrose argument

A representation by a single autonomous C¹ spray on an open phase domain
implies uniqueness of endpoints and joint continuity on the *actual* domain
of the flow. We prove this on a compact tube around each reference solution
by a first-exit argument and Grönwall's inequality. Normalizing each segment
to unit time handles variable endpoint times, including time zero.

This alternative to an assumed continuous flow requires a compatible
phase-space representation, not a global Lipschitz bound, a common
existence interval or a prior compact bound on all solutions.
-/

namespace PseudoRiemannian.Penrose

open Set Filter Metric
open scoped Topology ContDiff NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {Ω : Set E} {v : E → E}

/-- A trajectory in a phase domain with autonomous velocity v. -/
def Trajectory (Ω : Set E) (v : E → E) (x : ℝ → E) (T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, x t ∈ Ω ∧ HasDerivAt x (v (x t)) t

omit [ProperSpace E] in
theorem Trajectory.continuousOn {x : ℝ → E} {T : ℝ} (hx : Trajectory Ω v x T) :
    ContinuousOn x (Icc 0 T) :=
  fun t ht => (hx t ht).2.continuousAt.continuousWithinAt

/-- Local stability at a single reference trajectory. There is no a priori
assumption that nearby trajectories stay inside a common compact set. -/
theorem trajectory_endpoint_stability (ho : IsOpen Ω)
    (hv : ∀ p ∈ Ω, ContDiffAt ℝ 1 v p)
    {x : ℝ → E} (hx : Trajectory Ω v x 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ y : ℝ → E, Trajectory Ω v y 1 →
      dist (y 0) (x 0) < η → dist (y 1) (x 1) < ε := by
  let S := x '' Icc (0 : ℝ) 1
  have hs : IsCompact S := isCompact_Icc.image_of_continuousOn hx.continuousOn
  have hsub : S ⊆ Ω := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hx t ht).1
  obtain ⟨δ, hδ, hball⟩ := hs.exists_cthickening_subset_open ho hsub
  let B := cthickening δ S
  have hl : LocallyLipschitzOn Ω v := by
    intro p hp
    obtain ⟨L, D, hD, hl⟩ := (hv p hp).exists_lipschitzOnWith
    exact ⟨L, D, mem_nhdsWithin_of_mem_nhds hD, hl⟩
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (show IsCompact B from hs.cthickening) (hl.mono hball)
  let ρ := min δ ε
  have hρ : 0 < ρ := lt_min hδ hε
  refine ⟨ρ / Real.exp L, div_pos hρ (Real.exp_pos _), ?_⟩
  intro y hy hclose
  by_contra! hfar
  let d : ℝ → ℝ := fun t => dist (y t) (x t)
  have hd : ContinuousOn d (Icc 0 1) := continuous_dist.comp_continuousOn (hy.continuousOn.prodMk hx.continuousOn)
  have hc : IsCompact (Icc 0 1 ∩ d ⁻¹' Ici ρ) :=
    isCompact_Icc.of_isClosed_subset
      (hd.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  have h1 : 1 ∈ Icc 0 1 ∩ d ⁻¹' Ici ρ :=
    ⟨⟨zero_le_one, le_rfl⟩, (min_le_right δ ε).trans hfar⟩
  obtain ⟨t, ht, hfirst⟩ := hc.exists_isLeast ⟨1, h1⟩
  have hle : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.1.2
  have hpre : ∀ r ∈ Ico 0 t, y r ∈ B := by
    intro r hr
    have hr' := hle (Ico_subset_Icc_self hr)
    have hlt : d r < ρ := lt_of_not_ge fun h => hr.2.not_ge (hfirst ⟨hr', h⟩)
    exact mem_cthickening_of_dist_le _ (x r) _ S ⟨r, hr', rfl⟩
      (hlt.le.trans (min_le_left _ _))
  have hb := dist_le_of_trajectories_ODE_of_mem (v := fun _ => v) (s := fun _ => B)
    (fun _ _ => hL) (hy.continuousOn.mono hle)
    (fun r hr => (hy r (hle (Ico_subset_Icc_self hr))).2.hasDerivWithinAt) hpre
    (hx.continuousOn.mono hle)
    (fun r hr => (hx r (hle (Ico_subset_Icc_self hr))).2.hasDerivWithinAt)
    (fun r hr => self_subset_cthickening S
      (show x r ∈ S from ⟨r, hle (Ico_subset_Icc_self hr), rfl⟩))
    (le_refl _) t (right_mem_Icc.mpr ht.1.1)
  have he : Real.exp ((L : ℝ) * (t - 0)) ≤ Real.exp L :=
    Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonneg_left ht.1.2 L.coe_nonneg)
  have hlt : d t < ρ := lt_of_le_of_lt
    (hb.trans (mul_le_mul_of_nonneg_left he dist_nonneg))
    ((lt_div_iff₀ (Real.exp_pos _)).mp hclose)
  exact hlt.not_ge ht.2

/-- Equal initial phase states give equal endpoints, even for independently
chosen trajectories. -/
theorem trajectory_endpoint_unique (ho : IsOpen Ω)
    (hv : ∀ p ∈ Ω, ContDiffAt ℝ 1 v p)
    {x y : ℝ → E} (hx : Trajectory Ω v x 1) (hy : Trajectory Ω v y 1)
    (h : y 0 = x 0) : y 1 = x 1 := by
  by_contra hne
  obtain ⟨η, hη, hs⟩ := trajectory_endpoint_stability ho hv hx (dist_pos.mpr hne)
  exact (lt_irrefl _ <| hs y hy (by simpa [h] using hη))


/-- Joint continuity of the endpoint for a family of unit-time trajectories.
Only the initial conditions depend continuously on the labels by hypothesis. -/
theorem continuous_trajectory_endpoint {J : Type*} [TopologicalSpace J]
    (ho : IsOpen Ω) (hv : ∀ p ∈ Ω, ContDiffAt ℝ 1 v p)
    (c : J → ℝ → E) (hc : ∀ j, Trajectory Ω v (c j) 1)
    (hinit : Continuous (fun j => c j 0)) :
    Continuous (fun j => c j 1) := by
  refine continuous_iff_continuousAt.mpr fun j => Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨η, hη, hs⟩ := trajectory_endpoint_stability ho hv (hc j) hε
  filter_upwards [Metric.tendsto_nhds.mp (hinit.tendsto j) η hη] with i hi
  exact hs (c i) (hc i) hi

/-- Adjoin the requested integration time as a constant state coordinate. -/
private def scaledSpray (v : E → E) (p : ℝ × E) : ℝ × E := (0, p.1 • v p.2)

omit [ProperSpace E] in
private theorem scaledSpray_smooth (hv : ∀ p ∈ Ω, ContDiffAt ℝ 1 v p) :
    ∀ q ∈ (univ : Set ℝ) ×ˢ Ω, ContDiffAt ℝ 1 (scaledSpray v) q := by
  intro q hq
  exact contDiffAt_const.prodMk (contDiffAt_fst.smul ((hv q.2 hq.2).comp q contDiffAt_snd))

omit [ProperSpace E] in
private theorem scaled_trajectory {x : ℝ → E} {T : ℝ}
    (hT : 0 ≤ T) (hx : Trajectory Ω v x T) :
    Trajectory ((univ : Set ℝ) ×ˢ Ω) (scaledSpray v)
      (fun r => (T, x (T * r))) 1 := by
  intro r hr
  have htime : T * r ∈ Icc 0 T :=
    ⟨mul_nonneg hT hr.1, by simpa using mul_le_mul_of_nonneg_left hr.2 hT⟩
  have hd : HasDerivAt (fun s => T * s) T r := by
    simpa using (hasDerivAt_id' r).const_mul T
  refine ⟨⟨mem_univ _, (hx _ htime).1⟩, ?_⟩
  exact (hasDerivAt_const r T).prodMk ((hx _ htime).2.scomp r hd)

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {K : Type*} [TopologicalSpace K] {N : NullData A K}

/-- Representation of the geodesic IVP in a common phase space. Typical
states are position and tangent velocity. Only lifting individual solutions
is required. Neither uniqueness nor continuous dependence on the data is
assumed. The projection need be continuous only inside the phase domain. -/
structure SprayLift (N : NullData A K) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  domain : Set E
  isOpen_domain : IsOpen domain
  spray : E → E
  smooth : ∀ p ∈ domain, ContDiffAt ℝ 1 spray p
  start : K → E
  continuous_start : Continuous start
  base : E → ℝ × X
  continuous_base : ContinuousOn base domain
  lift : ∀ a γ t, 0 ≤ t → N.Segment a γ t →
    ∃ x : ℝ → E, x 0 = start a ∧ Trajectory domain spray x t ∧ base (x t) = γ t

/-- Unique endpoints vary jointly continuously with the label and time, on
the possibly nonrectangular domain of definition of the geodesics. -/
theorem SprayLift.exists_continuous_flow (L : SprayLift N E) :
    ∃ F : K × ℝ → ℝ × X, ContinuousOn F N.flowDomain ∧
      ∀ a γ t, 0 ≤ t → N.Segment a γ t → F (a, t) = γ t := by
  classical
  have hex (p : N.flowDomain) :
      ∃ x : ℝ → E, x 0 = L.start p.val.1 ∧ Trajectory L.domain L.spray x p.val.2 := by
    obtain ⟨γ, hγ⟩ := p.property.2
    obtain ⟨x, h0, hx, _⟩ := L.lift _ _ _ p.property.1 hγ
    exact ⟨x, h0, hx⟩
  choose c hc0 hc using hex
  let w (p : N.flowDomain) (r : ℝ) := (p.val.2, c p (p.val.2 * r))
  have hw (p : N.flowDomain) :
      Trajectory ((univ : Set ℝ) ×ˢ L.domain) (scaledSpray L.spray) (w p) 1 :=
    scaled_trajectory p.property.1 (hc p)
  have hstart : Continuous (fun p : N.flowDomain => w p 0) := by
    simp only [w, mul_zero, hc0]
    exact continuous_subtype_val.snd.prodMk
      (L.continuous_start.comp continuous_subtype_val.fst)
  have hcont := continuous_trajectory_endpoint (isOpen_univ.prod L.isOpen_domain)
    (scaledSpray_smooth L.smooth) w hw hstart
  have hbase : Continuous (fun p : N.flowDomain => L.base (w p 1).2) :=
    L.continuous_base.comp_continuous hcont.snd
      (fun p => ((hw p) 1 ⟨zero_le_one, le_rfl⟩).1.2)
  let F : K × ℝ → ℝ × X := fun p =>
    if h : p ∈ N.flowDomain then L.base (w ⟨p, h⟩ 1).2 else N.start p.1
  refine ⟨F, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hbase.congr fun p => by simp [F, p.property]
  · intro a γ t ht hγ
    have hp : (a, t) ∈ N.flowDomain := ⟨ht, γ, hγ⟩
    let p : N.flowDomain := ⟨(a, t), hp⟩
    obtain ⟨y, h0, hy, hπ⟩ := L.lift a γ t ht hγ
    have hsame : w p 1 = (t, y (t * 1)) := by
      apply trajectory_endpoint_unique (isOpen_univ.prod L.isOpen_domain)
        (scaledSpray_smooth L.smooth) (scaled_trajectory ht hy) (hw p)
      simp only [w, mul_zero, hc0, h0]
      rfl
    unfold F
    rw [dite_eq_left hp]
    change L.base (w p 1).2 = γ t
    rw [hsame, mul_one]
    exact hπ

end PseudoRiemannian.Penrose
