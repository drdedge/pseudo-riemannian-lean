import PseudoRiemannian.Matter.EnergyConditions.PenroseGlobalSpray
import Mathlib.Topology.UnitInterval

/-!
# Continuous dependence along a finite sequence of charts

No common normed-space lift of the spray is required. We propagate convergence
along the reference geodesic, covering its parameter interval by charts. In
each chart compact phase tubes have closed inverse images in the time
interval, even though the coordinate functions need only be continuous
inside that chart. This permits a first-exit comparison without assuming in
advance that nearby segments follow the same chart itinerary.
-/

namespace PseudoRiemannian.Penrose

open Set Filter Metric
open scoped Topology ContDiff NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {Ω : Set E} {v : E → E} {a b : ℝ}

/-- Stability of an ODE on a chart with possible exits. The closedness
condition is checked only for compact subsets of the open phase domain. -/
theorem stability_before_exit (hab : a ≤ b) (ho : IsOpen Ω)
    (hv : ∀ p ∈ Ω, ContDiffAt ℝ 1 v p)
    {x : ℝ → E} (hx : ∀ t ∈ Icc a b, x t ∈ Ω ∧ HasDerivAt x (v (x t)) t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (y : ℝ → E) (D : Set ℝ), a ∈ D →
      (∀ t ∈ Icc a b, t ∈ D → D ∈ 𝓝 t ∧ HasDerivAt y (v (y t)) t) →
      (∀ B : Set E, IsCompact B → B ⊆ Ω → IsClosed ((D ∩ y ⁻¹' B) ∩ Icc a b)) →
      dist (y a) (x a) < η → b ∈ D ∧ dist (y b) (x b) < ε := by
  let S := x '' Icc a b
  have hxc : ContinuousOn x (Icc a b) :=
    fun t ht => (hx t ht).2.continuousAt.continuousWithinAt
  have hs : IsCompact S := isCompact_Icc.image_of_continuousOn hxc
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
  refine ⟨ρ / Real.exp (L * (b - a)), div_pos hρ (Real.exp_pos _), ?_⟩
  intro y D ha hy hcl hd
  have h0 := (lt_div_iff₀ (Real.exp_pos _)).mp hd
  have hclose (t : ℝ) (ht : t ∈ Icc a b) (hp : Icc a t ⊆ D ∩ y ⁻¹' B) :
      dist (y t) (x t) < ρ := by
    have hle : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hh (r : ℝ) (hr : r ∈ Icc a t) := (hy r (hle hr) (hp hr).1).2
    have hb := dist_le_of_trajectories_ODE_of_mem (v := fun _ => v) (s := fun _ => B)
      (fun _ _ => hL)
      (show ContinuousOn y (Icc a t) from
        fun r hr => (hh r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hh r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
      (fun _ hr => (hp (Ico_subset_Icc_self hr)).2)
      (hxc.mono hle)
      (fun r hr => (hx r (hle (Ico_subset_Icc_self hr))).2.hasDerivWithinAt)
      (fun r hr => self_subset_cthickening S
        (show x r ∈ S from ⟨r, hle (Ico_subset_Icc_self hr), rfl⟩))
      (le_refl _) t (right_mem_Icc.mpr ht.1)
    exact lt_of_le_of_lt (hb.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a)
        L.coe_nonneg)) dist_nonneg)) h0
  have hinside (t : ℝ) (ht : t ∈ Icc a b) (hdist : dist (y t) (x t) < ρ) :
      B ∈ 𝓝 (y t) :=
    mem_of_superset (isOpen_ball.mem_nhds (show y t ∈ ball (x t) δ from
      hdist.trans_le (min_le_left _ _))) (fun z hz =>
        mem_cthickening_of_dist_le _ (x t) _ S ⟨t, ht, rfl⟩ (mem_ball.mp hz).le)
  have hda : dist (y a) (x a) < ρ := by
    exact lt_of_le_of_lt (le_mul_of_one_le_right dist_nonneg (Real.one_le_exp
      (mul_nonneg L.coe_nonneg (sub_nonneg.mpr hab)))) h0
  have hall : Icc a b ⊆ D ∩ y ⁻¹' B := by
    refine (hcl B hs.cthickening hball).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
      ⟨ha, show y a ∈ B from mem_of_mem_nhds (hinside a (left_mem_Icc.mpr hab) hda)⟩ ?_
    intro t ht hp
    have ht' := Ico_subset_Icc_self ht
    obtain ⟨hD, hdy⟩ := hy t ht' (hp (right_mem_Icc.mpr ht.1)).1
    exact mem_nhdsWithin_of_mem_nhds (inter_mem hD
      (hdy.continuousAt (hinside t ht' (hclose t ht' hp))))
  exact ⟨(hall (right_mem_Icc.mpr hab)).1, (hclose b (right_mem_Icc.mpr hab) hall).trans_le
    (min_le_right _ _)⟩

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {K : Type*} {N : NullData A K}

local notation "V" => (Fin 4 → ℝ)
local notation "P" => (ℝ × V × V)

namespace NullData

/-- Velocity transported from the chosen initial chart into chart i.
Only used on the preimage of the source of i. -/
noncomputable def initialVelocity (N : NullData A K) (i : ι) (k : K) : V :=
  fderiv ℝ (A.atlas.transition (N.index k) i).toFun
    (A.coord (N.index k) (N.start k)) (N.vel k)

/-- Continuity of the initial data in local phase coordinates. The chart
selected at a label need not be locally constant as a function of the label. -/
def ContinuousInitial [TopologicalSpace K] (N : NullData A K) : Prop :=
  Continuous N.start ∧ ∀ i, ContinuousOn (N.initialVelocity i)
    (N.start ⁻¹' (A.coord i).source)

/-- An actual segment with its label and nonnegative duration. -/
structure Ray (N : NullData A K) where
  label : K
  duration : ℝ
  nonneg : 0 ≤ duration
  curve : ℝ → ℝ × X
  seg : N.Segment label curve duration

namespace Ray

variable (p : N.Ray)

/-- Normalize all parameter intervals to [0,1], even those of duration zero. -/
def pos (t : ℝ) := p.curve (p.duration * t)

noncomputable def phase (i : ι) (t : ℝ) : P :=
  (p.duration, phaseCurve (A.coord i ∘ p.curve) (p.duration * t))

private theorem time_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    p.duration * t ∈ Icc 0 p.duration :=
  ⟨mul_nonneg p.nonneg ht.1, by simpa using mul_le_mul_of_nonneg_left ht.2 p.nonneg⟩

private theorem pos_cont {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ContinuousAt p.pos t :=
  (p.seg.2.2 _ (p.time_mem ht)).1.comp (f := fun u => p.duration * u)
    (continuousAt_const.mul continuousAt_id)

private noncomputable def spray (g : MetricField 4) (q : P) : P :=
  (0, q.1 • chartSpray g q.2)

private theorem phase_deriv {i : ι} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hi : p.pos t ∈ (A.coord i).source) :
    HasDerivAt (p.phase i) (spray (A.atlas.chart i) (p.phase i t)) t := by
  have h := (p.seg.2.2 _ (p.time_mem ht)).2 i hi
  have hd : HasDerivAt (fun u => p.duration * u) p.duration t := by
    simpa using (hasDerivAt_id' t).const_mul p.duration
  exact (hasDerivAt_const t p.duration).prodMk
    ((phaseCurve_hasDerivAt h.1 h.2.1).scomp t hd)

private theorem closed_tube [T2Space X] {i : ι} (hab : Icc a b ⊆ Icc (0 : ℝ) 1)
    (B : Set P) (hB : IsCompact B)
    (hsub : B ⊆ {q : P | q.2.1 ∈ (A.atlas.chart i).domain}) :
    IsClosed (((p.pos ⁻¹' (A.coord i).source) ∩ p.phase i ⁻¹' B) ∩ Icc a b) := by
  let π : P → ℝ × X := fun q => (A.coord i).symm q.2.1
  have htarget (q : P) (hq : q ∈ B) : q.2.1 ∈ (A.coord i).target := by
    rw [A.target]
    exact hsub hq
  have hπ : ContinuousOn π B :=
    (A.coord i).continuousOn_symm.comp continuous_snd.fst.continuousOn htarget
  let F := Icc a b ∩ p.pos ⁻¹' (π '' B)
  have hF : IsClosed F :=
    (show ContinuousOn p.pos (Icc a b) from
      fun _ ht => (p.pos_cont (hab ht)).continuousWithinAt).preimage_isClosed_of_isClosed
        isClosed_Icc (hB.image_of_continuousOn hπ).isClosed
  have hin (t : ℝ) (ht : t ∈ F) : p.pos t ∈ (A.coord i).source := by
    obtain ⟨q, hq, hq'⟩ := ht.2
    rw [← hq']
    exact (A.coord i).map_target (htarget q hq)
  have hc : ContinuousOn (p.phase i) F :=
    fun t ht => (p.phase_deriv (hab ht.1) (hin t ht)).continuousAt.continuousWithinAt
  have he : ((p.pos ⁻¹' (A.coord i).source) ∩ p.phase i ⁻¹' B) ∩ Icc a b =
      F ∩ p.phase i ⁻¹' B := by
    ext t
    constructor
    · rintro ⟨⟨hi, hq⟩, ht⟩
      exact ⟨⟨ht, _, hq, (A.coord i).left_inv hi⟩, hq⟩
    · rintro ⟨ht, hq⟩
      exact ⟨⟨hin t ht, hq⟩, ht.1⟩
  rw [he]
  exact hc.preimage_isClosed_of_isClosed hF hB.isClosed

private theorem chart_step [T2Space X] {i : ι} (hle : a ≤ b)
    (hab : Icc a b ⊆ Icc (0 : ℝ) 1)
    (hi : ∀ t ∈ Icc a b, p.pos t ∈ (A.coord i).source)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ q : N.Ray, q.pos a ∈ (A.coord i).source →
      dist (q.phase i a) (p.phase i a) < η →
        q.pos b ∈ (A.coord i).source ∧ dist (q.phase i b) (p.phase i b) < ε := by
  let g := A.atlas.chart i
  let Ω := {q : P | q.2.1 ∈ g.domain}
  have ho : IsOpen Ω := g.isOpen_domain.preimage (continuous_snd.fst)
  have hv : ∀ q ∈ Ω, ContDiffAt ℝ 1 (spray g) q := by
    intro q hq
    exact contDiffAt_const.prodMk (contDiffAt_fst.smul
      ((chartSpray_smooth (A.atlas.smooth_chart i) (p := q.2) hq).comp q contDiffAt_snd))
  have hx (t : ℝ) (ht : t ∈ Icc a b) : p.phase i t ∈ Ω ∧
      HasDerivAt (p.phase i) (spray g (p.phase i t)) t := by
    refine ⟨?_, p.phase_deriv (hab ht) (hi t ht)⟩
    change A.coord i (p.pos t) ∈ (A.atlas.chart i).domain
    rw [← A.target]
    exact (A.coord i).map_source (hi t ht)
  obtain ⟨η, hη, hs⟩ := stability_before_exit hle ho hv hx hε
  refine ⟨η, hη, fun q hq => hs (q.phase i) (q.pos ⁻¹' (A.coord i).source) hq ?_
    (q.closed_tube (i := i) hab)⟩
  intro t ht ht'
  exact ⟨(q.pos_cont (hab ht)) ((A.coord i).open_source.mem_nhds ht'),
    q.phase_deriv (hab ht) ht'⟩

private noncomputable def phaseChange (A : SplitAtlas X ι) (i j : ι) (q : P) : P :=
  let Φ := (A.atlas.transition i j).toFun
  (q.1, Φ q.2.1, fderiv ℝ Φ q.2.1 q.2.2)

private theorem change_cont (i j : ι) (q : P)
    (hx : q.2.1 ∈ (A.atlas.transition i j).overlap) :
    ContinuousAt (phaseChange A i j) q := by
  let e := A.atlas.transition i j
  have he := e.smooth.contDiffAt (e.isOpen_overlap.mem_nhds hx)
  exact continuousAt_fst.prodMk
    ((he.continuousAt.comp (f := fun w : P => w.2.1) continuousAt_snd.fst).prodMk
      (((he.continuousAt_fderiv (by norm_num)).comp (f := fun w : P => w.2.1)
        continuousAt_snd.fst).clm_apply continuousAt_snd.snd))

private theorem change {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {i j : ι}
    (hi : p.pos t ∈ (A.coord i).source) (hj : p.pos t ∈ (A.coord j).source) :
    phaseChange A i j (p.phase i t) = p.phase j t := by
  let e := A.atlas.transition i j
  let r := p.duration * t
  let c := A.coord i ∘ p.curve
  let d := A.coord j ∘ p.curve
  have hx : c r ∈ e.overlap := A.overlap i j _ hi hj
  obtain ⟨hc, hgeo⟩ := p.seg.2.2 _ (p.time_mem ht)
  have heq : d =ᶠ[𝓝 r] e.toFun ∘ c := by
    filter_upwards [hc ((A.coord i).open_source.mem_nhds hi),
      hc ((A.coord j).open_source.mem_nhds hj)] with s hs hs'
    exact (A.change i j _ hs hs').symm
  have hder : HasDerivAt c (p.phase i t).2.2 r := by
    exact hasDerivAt_pi.mpr fun μ =>
      ((contDiffAt_pi.mp (hgeo i hi).1 μ).differentiableAt (by norm_num)).hasDerivAt
  have hΦ := ((e.smooth.contDiffAt (e.isOpen_overlap.mem_nhds hx)).differentiableAt
    (by norm_num)).hasFDerivAt
  have hvel := (hΦ.comp_hasDerivAt r hder).congr_of_eventuallyEq heq
  refine Prod.ext rfl (Prod.ext (A.change i j _ hi hj) ?_)
  exact funext fun μ => (hasDerivAt_pi.mp hvel μ).deriv.symm

private theorem initial_phase (i : ι) (hi : N.start p.label ∈ (A.coord i).source) :
    p.phase i 0 = (p.duration, A.coord i (N.start p.label), N.initialVelocity i p.label) := by
  have hv : p.phase (N.index p.label) 0 =
      (p.duration, A.coord (N.index p.label) (N.start p.label), N.vel p.label) := by
    unfold phase
    rw [mul_zero]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change A.coord _ (p.curve 0) = _
      rw [p.seg.1]
    · exact funext fun j => (hasDerivAt_pi.mp p.seg.2.1 j).deriv
  have h0 : p.pos 0 = N.start p.label := by simp [pos, p.seg.1]
  rw [← p.change (left_mem_Icc.mpr zero_le_one)
    (show p.pos 0 ∈ (A.coord (N.index p.label)).source by rw [h0]; exact N.source _)
    (show p.pos 0 ∈ (A.coord i).source by rwa [h0]), hv]
  exact Prod.ext rfl (Prod.ext (A.change _ _ _ (N.source _) hi) rfl)

variable {J : Type*} {l : Filter J} {q : J → N.Ray}

private def Follows (p : N.Ray) (q : J → N.Ray) (l : Filter J) (t : ℝ) : Prop :=
  Tendsto (fun j => (q j).pos t) l (𝓝 (p.pos t)) ∧
    ∀ i, p.pos t ∈ (A.coord i).source →
      Tendsto (fun j => (q j).phase i t) l (𝓝 (p.phase i t))

private theorem follows_of_phase {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {i : ι} (hi : p.pos t ∈ (A.coord i).source)
    (hq : ∀ᶠ j in l, (q j).pos t ∈ (A.coord i).source)
    (hp : Tendsto (fun j => (q j).phase i t) l (𝓝 (p.phase i t))) :
    Follows p q l t := by
  have hc : Tendsto (fun j => (q j).pos t) l (𝓝 (p.pos t)) := by
    have h := ((A.coord i).continuousAt_symm ((A.coord i).map_source hi)).tendsto.comp
      (show Tendsto (fun j => A.coord i ((q j).pos t)) l (𝓝 (A.coord i (p.pos t))) from
        (continuous_snd.fst.tendsto (p.phase i t)).comp hp)
    rw [(A.coord i).left_inv hi] at h
    exact h.congr' (hq.mono fun _ hj => (A.coord i).left_inv hj)
  refine ⟨hc, fun k hk => ?_⟩
  have htr := (change_cont i k (p.phase i t) (A.overlap _ _ _ hi hk)).tendsto.comp hp
  rw [p.change ht hi hk] at htr
  apply htr.congr'
  filter_upwards [hq, hc ((A.coord k).open_source.mem_nhds hk)] with j hj hj'
  exact (q j).change ht hj hj'

private theorem follow_step [T2Space X] {i : ι} (hle : a ≤ b)
    (hab : Icc a b ⊆ Icc (0 : ℝ) 1)
    (hi : ∀ t ∈ Icc a b, p.pos t ∈ (A.coord i).source)
    (ha : Follows p q l a) : Follows p q l b := by
  have ha' := hi _ (left_mem_Icc.mpr hle)
  have hb := hi _ (right_mem_Icc.mpr hle)
  have hcomp (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ j in l, (q j).pos b ∈ (A.coord i).source ∧
        dist ((q j).phase i b) (p.phase i b) < ε := by
    obtain ⟨η, hη, hs⟩ := p.chart_step hle hab hi hε
    filter_upwards [ha.1 ((A.coord i).open_source.mem_nhds ha'),
      Metric.tendsto_nhds.mp (ha.2 i ha') η hη] with j hj hj'
    exact hs (q j) hj hj'
  exact p.follows_of_phase (hab (right_mem_Icc.mpr hle)) hb
    ((hcomp 1 zero_lt_one).mono fun _ h => h.1)
    (Metric.tendsto_nhds.mpr fun ε hε => (hcomp ε hε).mono fun _ h => h.2)

private theorem follow_full [T2Space X] (h : Follows p q l 0) : Follows p q l 1 := by
  let U : ι → Set unitInterval := fun i => {r | p.pos r ∈ (A.coord i).source}
  have hc : Continuous (fun r : unitInterval => p.pos r) := by
    exact (show ContinuousOn p.pos (Icc (0 : ℝ) 1) from
      fun _ ht => (p.pos_cont ht).continuousWithinAt).comp_continuous
        continuous_subtype_val (fun r => r.property)
  have ho (i : ι) : IsOpen (U i) := (A.coord i).open_source.preimage hc
  have hu : univ ⊆ ⋃ i, U i := by
    intro r _
    obtain ⟨i, hi⟩ := A.cover (p.pos r)
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨t, h0, hmono, ⟨m, hm⟩, hcov⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval ho hu
  have hall (n : ℕ) : Follows p q l (t n) := by
    induction n with
    | zero => rw [h0]; exact h
    | succ n ih =>
      obtain ⟨i, hi⟩ := hcov n
      have hle : (t n : ℝ) ≤ t (n + 1) := hmono (Nat.le_succ n)
      have hsub : Icc (t n : ℝ) (t (n + 1)) ⊆ Icc (0 : ℝ) 1 :=
        Icc_subset_Icc (t n).property.1 (t (n + 1)).property.2
      exact p.follow_step (i := i) hle hsub
        (fun r hr => hi (show (⟨r, hsub hr⟩ : unitInterval) ∈ Icc (t n) (t (n + 1))
          from ⟨hr.1, hr.2⟩)) ih
  have hm' := hall m
  rw [hm m le_rfl] at hm'
  exact hm'

/-- Endpoint dependence in an arbitrary covering atlas, formulated for
families of actual segments converging in label and duration. -/
theorem tendsto_endpoint [T2Space X] [TopologicalSpace K]
    (hi : N.ContinuousInitial)
    (hk : Tendsto (fun j => (q j).label) l (𝓝 p.label))
    (ht : Tendsto (fun j => (q j).duration) l (𝓝 p.duration)) :
    Tendsto (fun j => (q j).curve (q j).duration) l (𝓝 (p.curve p.duration)) := by
  have hstart (y : N.Ray) : y.pos 0 = N.start y.label := by simp [pos, y.seg.1]
  have hs := (hi.1.tendsto p.label).comp hk
  have h0 : Follows p q l 0 := by
    refine ⟨by simp only [hstart]; exact hs, fun i hmem => ?_⟩
    rw [hstart] at hmem
    have hev : ∀ᶠ j in l, N.start (q j).label ∈ (A.coord i).source :=
      hs ((A.coord i).open_source.mem_nhds hmem)
    have hc := ((A.coord i).continuousAt hmem).tendsto.comp hs
    have hv := (hi.2 i p.label hmem).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hk, hev⟩)
    rw [p.initial_phase i hmem]
    exact (ht.prodMk_nhds (hc.prodMk_nhds hv)).congr'
      (hev.mono fun j hj => ((q j).initial_phase i hj).symm)
  simpa only [pos, mul_one] using (p.follow_full h0).1

/-- The terminal point is independent of which segment was chosen. -/
theorem endpoint_unique [T2Space X] [TopologicalSpace K] (hi : N.ContinuousInitial)
    (y : N.Ray) (hk : y.label = p.label) (ht : y.duration = p.duration) :
    y.curve y.duration = p.curve p.duration := by
  have h := p.tendsto_endpoint (q := fun _ : Unit => y) (l := 𝓝 ()) hi
    (by rw [← hk]; exact tendsto_const_nhds)
    (by rw [← ht]; exact tendsto_const_nhds)
  exact tendsto_nhds_unique tendsto_const_nhds h

end Ray
end NullData

/-- Continuous geodesic endpoints on the actual domain of existence,
derived from the metric charts and continuity of the initial data alone.
Neither a single global chart nor a common ambient spray is required. -/
theorem exists_continuous_atlas_flow [T2Space X] [TopologicalSpace K]
    (N : NullData A K) (hi : N.ContinuousInitial) :
    ∃ F : K × ℝ → ℝ × X, ContinuousOn F N.flowDomain ∧
      ∀ a γ t, 0 ≤ t → N.Segment a γ t → F (a, t) = γ t := by
  classical
  let r : N.flowDomain → N.Ray := fun p =>
    ⟨p.val.1, p.val.2, p.property.1, p.property.2.choose, p.property.2.choose_spec⟩
  let F (p : K × ℝ) := if h : p ∈ N.flowDomain then (r ⟨p,h⟩).curve p.2 else N.start p.1
  refine ⟨F, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun p : N.flowDomain => (r p).curve p.val.2) :=
      continuous_iff_continuousAt.mpr fun p =>
        (r p).tendsto_endpoint (q := r) hi
          (continuous_subtype_val.fst.tendsto p) (continuous_subtype_val.snd.tendsto p)
    exact hc.congr fun p => by simp [F, p.property]
  · intro k γ t ht hg
    have hp : (k,t) ∈ N.flowDomain := ⟨ht, γ, hg⟩
    let p : N.Ray := ⟨k,t,ht,γ,hg⟩
    unfold F
    rw [dite_eq_left hp]
    exact p.endpoint_unique hi (r ⟨(k,t),hp⟩) rfl rfl


end PseudoRiemannian.Penrose
