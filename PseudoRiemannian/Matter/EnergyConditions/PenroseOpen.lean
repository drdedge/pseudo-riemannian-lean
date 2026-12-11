import PseudoRiemannian.Matter.EnergyConditions.PenroseOpenTransport

/-!
# Openness of chronological futures and infinitesimal timelike chords

If the difference of two initial velocities is future timelike, straight chords
joining sufficiently nearby pairs of points are future timelike. Keeping the
result stable under perturbations of both endpoints proves that the future
and past are open and that future boundaries are achronal.
-/

namespace PseudoRiemannian.Penrose.SplitAtlas

open Set Filter Topology
open scoped ContDiff

local notation "V" => (Fin 4 → ℝ)

variable {X : Type*} [TopologicalSpace X] {ι : Type*} (A : SplitAtlas X ι)

private theorem inner_cont {Z : Type*} [TopologicalSpace Z] {z : Z} (g : MetricField 4)
    (hg : g.IsSmooth 2) {f k : Z → V} (h0 : f z ∈ g.domain)
    (hf : ContinuousAt f z) (hk : ContinuousAt k z) :
    ContinuousAt (fun q => g.inner (f q) (k q) (k q)) z := by
  have hv (μ : Fin 4) : ContinuousAt (fun q => k q μ) z :=
    (continuous_apply μ).continuousAt.comp hk
  unfold MetricField.inner ContinuousAt
  refine tendsto_finsetSum _ fun μ _ => tendsto_finsetSum _ fun ν _ => ?_
  have h := (hg μ ν).continuousOn.continuousAt (g.isOpen_domain.mem_nhds h0)
  exact ((h.comp hf).mul (hv μ)).mul (hv ν)

private theorem coord_cont {Z : Type*} [TopologicalSpace Z] {z : Z} (hc : A.ContinuousTimeCoframe)
    {i : ι} {f k : Z → V} (h0 : f z ∈ (A.atlas.chart i).domain)
    (hf : ContinuousAt f z) (hk : ContinuousAt k z) :
    ContinuousAt (fun q => ∑ μ, (A.coframe i).coframe (f q) 0 μ * k q μ) z := by
  have hv (μ : Fin 4) : ContinuousAt (fun q => k q μ) z :=
    (continuous_apply μ).continuousAt.comp hk
  unfold ContinuousAt
  refine tendsto_finsetSum _ fun μ _ => ?_
  have h := (hc i μ).continuousAt ((A.atlas.chart i).isOpen_domain.mem_nhds h0)
  exact (h.comp hf).mul (hv μ)

/-- In a small ball about the initial point, an entire neighbourhood of the
given future timelike velocity remains future timelike. -/
theorem future_cone_nhds (hc : A.ContinuousTimeCoframe) {i : ι} {x v : V}
    (hx : x ∈ (A.coord i).target)
    (hn : (A.atlas.chart i).IsTimelike x v) (hf : (A.coframe i).IsFutureDirected x v) :
    ∃ ε > 0, ∃ U : Set V, IsOpen U ∧ v ∈ U ∧ ∀ y ∈ Metric.ball x ε, ∀ w ∈ U,
      y ∈ (A.coord i).target ∧ (A.atlas.chart i).IsTimelike y w ∧
        (A.coframe i).IsFutureDirected y w := by
  let g := A.atlas.chart i
  let e := A.coframe i
  have hdom : x ∈ g.domain := by rw [A.target] at hx; exact hx
  have h1 := inner_cont (z := (x,v)) g (A.atlas.smooth_chart i) (f := Prod.fst) (k := Prod.snd)
    hdom continuousAt_fst continuousAt_snd
  have h2 := A.coord_cont (z := (x,v)) hc (i := i) (f := Prod.fst) (k := Prod.snd)
    hdom continuousAt_fst continuousAt_snd
  have h : ∀ᶠ z : V × V in 𝓝 (x,v), z.1 ∈ (A.coord i).target ∧
      g.IsTimelike z.1 z.2 ∧ e.IsFutureDirected z.1 z.2 := by
    exact (show ∀ᶠ z : V × V in 𝓝 (x,v), z.1 ∈ (A.coord i).target from
      continuousAt_fst (p := (x,v)) ((A.coord i).open_target.mem_nhds hx)).and
      ((h1.eventually_lt (show ContinuousAt (fun _ : V × V => (0:ℝ)) (x,v) from continuousAt_const) hn).and ((show ContinuousAt (fun _ : V × V => (0:ℝ)) (x,v) from continuousAt_const).eventually_lt h2 hf))
  obtain ⟨B, hB, W, hW, hsub⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨ε,hε,hB'⟩ := Metric.mem_nhds_iff.mp hB
  exact ⟨ε,hε, interior W, isOpen_interior, mem_interior_iff_mem_nhds.mpr hW,
    fun y hy w hw => hsub (show (y,w) ∈ B ×ˢ W from ⟨hB' hy, interior_subset hw⟩)⟩

private theorem straight_step (ht : A.TimelikeLines) {i : ι} {p q : ℝ × X}
    (hp : p ∈ (A.coord i).source) (hq : q ∈ (A.coord i).source)
    (hseg : ∀ x ∈ segment ℝ (A.coord i p) (A.coord i q),
      x ∈ (A.coord i).target ∧ (A.atlas.chart i).IsTimelike x (A.coord i q - A.coord i p) ∧
      (A.coframe i).IsFutureDirected x (A.coord i q - A.coord i p)) :
    A.TimelikeStep p q := by
  let e := A.coord i
  let v := e q - e p
  let c (r : ℝ) := e p + r • v
  have h0 : c 0 = e p := by simp [c]
  have h1 : c 1 = e q := by simp [c, v]
  have hs : ContDiff ℝ 1 c := contDiff_const.add (contDiff_id.smul contDiff_const)
  refine ⟨e.symm ∘ c, 0, 1, zero_lt_one, by rw [Function.comp_apply, h0, e.left_inv hp],
    by rw [Function.comp_apply, h1, e.left_inv hq], ?_⟩
  intro r hr
  have hx : c r ∈ segment ℝ (e p) (e q) := by
    rw [segment_eq_image']
    exact ⟨r,hr,rfl⟩
  obtain ⟨hdom, hneg, hf⟩ := hseg _ hx
  have hcont := (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hdom)).comp
    (hs.continuous.continuousAt (x := r))
  have he : e ∘ (e.symm ∘ c) =ᶠ[𝓝 r] c := by
    filter_upwards [hs.continuous.continuousAt (x := r) (e.open_target.mem_nhds hdom)]
      with t ht'
    exact e.right_inv ht'
  have hd : HasDerivAt c v r := by
    simpa only [one_smul] using (((hasDerivAt_id' r).smul_const v).const_add (e p))
  refine A.futureTimelikeAt_of_chart ht hcont (e.map_target hdom)
    (hs.contDiffAt.congr_of_eventuallyEq he) ?_ ?_
  · rw [show A.coord i ((e.symm ∘ c) r) = c r from he.eq_of_nhds, (hd.congr_of_eventuallyEq he).deriv]
    exact hneg
  · rw [show A.coord i ((e.symm ∘ c) r) = c r from he.eq_of_nhds, (hd.congr_of_eventuallyEq he).deriv]
    exact hf

private theorem chord_nhds_aux {Y : Type*} [TopologicalSpace Y] (f : Y → V)
    {p q : Y} {D : Set Y} (hp : D ∈ 𝓝 p) (hq : D ∈ 𝓝 q)
    (hf : ContinuousAt f p) (hg : ContinuousAt f q)
    {B U : Set V} (hb : B ∈ 𝓝 (f p)) (hb' : B ∈ 𝓝 (f q))
    {c : ℝ} (hw : U ∈ 𝓝 (c • (f q - f p))) :
    ∀ᶠ z : Y × Y in 𝓝 (p,q), z.1 ∈ D ∧ z.2 ∈ D ∧ f z.1 ∈ B ∧
      f z.2 ∈ B ∧ c • (f z.2 - f z.1) ∈ U := by
  have h1 := hf.comp (continuousAt_fst (p := (p,q)))
  have h2 := hg.comp (continuousAt_snd (p := (p,q)))
  have h3 := (h2.sub h1).const_smul c
  have h4 : ∀ᶠ z : Y × Y in 𝓝 (p,q), z.1 ∈ D := continuousAt_fst (p := (p,q)) hp
  have h5 : ∀ᶠ z : Y × Y in 𝓝 (p,q), z.2 ∈ D := continuousAt_snd (p := (p,q)) hq
  have h6 : ∀ᶠ z : Y × Y in 𝓝 (p,q), f z.1 ∈ B := h1 hb
  have h7 : ∀ᶠ z : Y × Y in 𝓝 (p,q), f z.2 ∈ B := h2 hb'
  have h8 : ∀ᶠ z : Y × Y in 𝓝 (p,q), c • (f z.2 - f z.1) ∈ U := h3 hw
  exact h4.and (h5.and (h6.and (h7.and h8)))

private theorem stable_step (ht : A.TimelikeLines) {i : ι} {p q : ℝ × X}
    (hp : p ∈ (A.coord i).source) (hq : q ∈ (A.coord i).source)
    {x : V} {ε t : ℝ} (ht' : 0 < t) {U : Set V} (ho : IsOpen U)
    (hcone : ∀ y ∈ Metric.ball x ε, ∀ w ∈ U,
      y ∈ (A.coord i).target ∧ (A.atlas.chart i).IsTimelike y w ∧
        (A.coframe i).IsFutureDirected y w)
    (hb : A.coord i p ∈ Metric.ball x ε) (hb' : A.coord i q ∈ Metric.ball x ε)
    (hw : t⁻¹ • (A.coord i q - A.coord i p) ∈ U) :
    ∀ᶠ z : (ℝ × X) × (ℝ × X) in 𝓝 (p,q), A.TimelikeStep z.1 z.2 := by
  let e := A.coord i
  have hh := chord_nhds_aux e (e.open_source.mem_nhds hp) (e.open_source.mem_nhds hq)
    (e.continuousOn.continuousAt (e.open_source.mem_nhds hp))
    (e.continuousOn.continuousAt (e.open_source.mem_nhds hq))
    (Metric.isOpen_ball.mem_nhds hb) (Metric.isOpen_ball.mem_nhds hb')
    (c := t⁻¹) (ho.mem_nhds hw)
  refine hh.mono ?_
  rintro z ⟨hz,hz',hy,hy',hv⟩
  apply A.straight_step ht (i := i) hz hz'
  intro y hseg
  obtain ⟨hm, hvn, hvf⟩ := hcone y ((convex_ball x ε).segment_subset hy hy' hseg) (t⁻¹ • (e z.2 - e z.1)) hv
  have hn : (A.atlas.chart i).IsTimelike y (t • t⁻¹ • (e z.2 - e z.1)) :=
    hvn.smul (c := t) ht'.ne'
  have hf : (A.coframe i).IsFutureDirected y (t • t⁻¹ • (e z.2 - e z.1)) :=
    hvf.smul (c := t) ht'
  rw [smul_inv_smul₀ ht'.ne'] at hn hf
  exact ⟨hm,hn,hf⟩


/-- A timelike initial velocity difference produces future timelike chords
between the two curves, robust under perturbations of both endpoints. -/
theorem timelike_chord_nhds (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    {c d : ℝ → ℝ × X} {i : ι} (h0 : c 0 = d 0) (hi : c 0 ∈ (A.coord i).source)
    (hcc : ContinuousAt c 0) (hdc : ContinuousAt d 0) {u v : V}
    (hcu : HasDerivAt (A.coord i ∘ c) u 0) (hdv : HasDerivAt (A.coord i ∘ d) v 0)
    (hn : (A.atlas.chart i).IsTimelike (A.coord i (c 0)) (v - u))
    (hf : (A.coframe i).IsFutureDirected (A.coord i (c 0)) (v - u)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ z : (ℝ × X) × (ℝ × X) in 𝓝 (c t, d t),
      A.TimelikeStep z.1 z.2 := by
  obtain ⟨ε, hε, U, ho, hw, hcone⟩ :=
    A.future_cone_nhds hc (i := i) ((A.coord i).map_source hi) hn hf
  have hdiff : Tendsto (fun t : ℝ => t⁻¹ • (A.coord i (d t) - A.coord i (c t)))
      (𝓝[>] 0) (𝓝 (v - u)) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp (hdv.sub hcu)).mono_left
      (nhdsGT_le_nhdsNE _)
    simpa only [Pi.sub_apply, Function.comp_apply, zero_add, h0, sub_self, sub_zero] using h
  have hi' : d 0 ∈ (A.coord i).source := h0 ▸ hi
  have hb := Metric.ball_mem_nhds (A.coord i (c 0)) hε
  have hb' : Metric.ball (A.coord i (c 0)) ε ∈ 𝓝 (A.coord i (d 0)) := by rw [← h0]; exact hb
  filter_upwards [eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (hcc ((A.coord i).open_source.mem_nhds hi)),
    nhdsWithin_le_nhds (hdc ((A.coord i).open_source.mem_nhds hi')),
    nhdsWithin_le_nhds (hcu.continuousAt hb), nhdsWithin_le_nhds (hdv.continuousAt hb'),
    hdiff (ho.mem_nhds hw)] with t hpos hp hq hy hy' hv
  exact A.stable_step ht (i := i) hp hq hpos ho hcone hy hy' hv

/-- A pointwise differentiability criterion for short future chords. -/
theorem timelike_chord (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    {c d : ℝ → ℝ × X} {i : ι} (h0 : c 0 = d 0) (hi : c 0 ∈ (A.coord i).source)
    (hcc : ContinuousAt c 0) (hdc : ContinuousAt d 0) {u v : V}
    (hcu : HasDerivAt (A.coord i ∘ c) u 0) (hdv : HasDerivAt (A.coord i ∘ d) v 0)
    (hn : (A.atlas.chart i).IsTimelike (A.coord i (c 0)) (v - u))
    (hf : (A.coframe i).IsFutureDirected (A.coord i (c 0)) (v - u)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), A.TimelikeStep (c t) (d t) :=
  (A.timelike_chord_nhds ht hc h0 hi hcc hdc hcu hdv hn hf).mono fun _ h => h.self_of_nhds


private theorem past_end {γ : ℝ → ℝ × X} {s : ℝ} (ht : A.TimelikeLines)
    (hc : A.ContinuousTimeCoframe) (hγ : A.FutureTimelikeAt γ s) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ q in 𝓝 (γ s), A.TimelikeStep (γ (s - t)) q := by
  obtain ⟨i,hi⟩ := A.cover (γ s)
  let c := fun t => γ (s - t)
  let v := deriv (A.coord i ∘ γ) s
  have h0 : c 0 = γ s := by simp [c]
  have h' := hγ.2 i hi
  have hs : HasDerivAt (fun t => s - t) (-1) (0 : ℝ) := (hasDerivAt_id' _).const_sub s
  have hd : HasDerivAt (A.coord i ∘ γ) v (s - 0) := by
    rw [sub_zero]; exact (h'.1.differentiableAt (by norm_num)).hasDerivAt
  have hcu : HasDerivAt (A.coord i ∘ c) (-v) 0 := by
    have h := hd.scomp _ hs
    rw [neg_one_smul] at h
    exact h
  have hcc : ContinuousAt c 0 := (show ContinuousAt γ (s - 0) by simpa using hγ.1).comp hs.continuousAt
  have h0' : c 0 ∈ (A.coord i).source := by rw [h0]; exact hi
  have hdv : HasDerivAt (A.coord i ∘ (fun _ : ℝ => γ s)) 0 0 := hasDerivAt_const _ _
  have h := A.timelike_chord_nhds ht hc h0 h0' hcc continuousAt_const hcu hdv
    (by rw [h0, zero_sub, neg_neg]; exact h'.2.1)
    (by rw [h0, zero_sub, neg_neg]; exact h'.2.2)
  filter_upwards [h] with t hstep
  obtain ⟨B,hB,C,hC,hsub⟩ := mem_nhds_prod_iff.mp hstep
  filter_upwards [hC] with q hq
  exact hsub (show (c t,q) ∈ B ×ˢ C from ⟨mem_of_mem_nhds hB,hq⟩)


private theorem future_end {γ : ℝ → ℝ × X} {s : ℝ} (ht : A.TimelikeLines)
    (hc : A.ContinuousTimeCoframe) (hγ : A.FutureTimelikeAt γ s) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ p in 𝓝 (γ s), A.TimelikeStep p (γ (s + t)) := by
  obtain ⟨i,hi⟩ := A.cover (γ s)
  let d := fun t => γ (s + t)
  let v := deriv (A.coord i ∘ γ) s
  have h0 : γ s = d 0 := by simp [d]
  have h' := hγ.2 i hi
  have hs : HasDerivAt (fun t => s + t) 1 (0 : ℝ) := (hasDerivAt_id' _).const_add s
  have hd : HasDerivAt (A.coord i ∘ γ) v (s + 0) := by
    rw [add_zero]; exact (h'.1.differentiableAt (by norm_num)).hasDerivAt
  have hdv : HasDerivAt (A.coord i ∘ d) v 0 := by
    have h := hd.scomp _ hs
    rw [one_smul] at h
    exact h
  have hdc : ContinuousAt d 0 := (show ContinuousAt γ (s + 0) by simpa using hγ.1).comp hs.continuousAt
  have hcu : HasDerivAt (A.coord i ∘ (fun _ : ℝ => γ s)) 0 0 := hasDerivAt_const _ _
  have h := A.timelike_chord_nhds ht hc h0 hi continuousAt_const hdc hcu hdv
    (by rw [sub_zero]; exact h'.2.1)
    (by rw [sub_zero]; exact h'.2.2)
  filter_upwards [h] with t hstep
  obtain ⟨B,hB,C,hC,hsub⟩ := mem_nhds_prod_iff.mp hstep
  filter_upwards [hB] with p hp
  exact hsub (show (p,d t) ∈ B ×ˢ C from ⟨hp,mem_of_mem_nhds hC⟩)

private theorem step_nhds_right (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    {p q : ℝ × X} (h : A.TimelikeStep p q) :
    ∀ᶠ q' in 𝓝 q, Relation.TransGen A.TimelikeStep p q' := by
  obtain ⟨γ,u,v,hu,rfl,rfl,hγ⟩ := h
  obtain ⟨t,hstep,hpos,hlt⟩ := ((A.past_end ht hc (hγ v ⟨hu.le,le_rfl⟩)).and
    (eventually_mem_nhdsWithin.and ((eventually_lt_nhds (sub_pos.mpr hu)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))))).exists
  have hfirst : A.TimelikeStep (γ u) (γ (v - t)) :=
    ⟨γ,u,v - t,by linarith,rfl,rfl,fun r hr =>
      hγ r ⟨hr.1,hr.2.trans (sub_le_self v (le_of_lt (mem_Ioi.mp hpos)))⟩⟩
  exact hstep.mono fun _ h' => (Relation.TransGen.single hfirst).tail h'

private theorem step_nhds_left (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    {p q : ℝ × X} (h : A.TimelikeStep p q) :
    ∀ᶠ p' in 𝓝 p, Relation.TransGen A.TimelikeStep p' q := by
  obtain ⟨γ,u,v,hu,rfl,rfl,hγ⟩ := h
  obtain ⟨t,hstep,hpos,hlt⟩ := ((A.future_end ht hc (hγ u ⟨le_rfl,hu.le⟩)).and
    (eventually_mem_nhdsWithin.and ((eventually_lt_nhds (sub_pos.mpr hu)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))))).exists
  have hlast : A.TimelikeStep (γ (u + t)) (γ v) :=
    ⟨γ,u + t,v,by linarith,rfl,rfl,fun r hr =>
      hγ r ⟨(le_add_of_nonneg_right (le_of_lt (mem_Ioi.mp hpos))).trans hr.1,hr.2⟩⟩
  exact hstep.mono fun _ h' => (Relation.TransGen.single h').tail hlast


/-- The chronological future is open for arbitrary starting sets. -/
theorem isOpen_future (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (S : Set (ℝ × X)) : IsOpen (A.future S) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro q ⟨p,hp,h⟩
  cases h with
  | single step =>
      exact (A.step_nhds_right ht hc step).mono fun _ h' => ⟨p,hp,h'⟩
  | tail h step =>
      exact (A.step_nhds_right ht hc step).mono fun _ h' => ⟨p,hp,h.trans h'⟩

/-- No timelike chain from the starting set can reach its future frontier. -/
theorem notMem_future_of_mem_frontier (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    {S : Set (ℝ × X)} {q : ℝ × X} (hq : q ∈ frontier (A.future S)) :
    q ∉ A.future S := by
  rw [frontier, (A.isOpen_future ht hc S).interior_eq] at hq
  exact hq.2

/-- Every point chronologically before q has a neighbourhood of points
chronologically before q. -/
theorem isOpen_past (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (q : ℝ × X) : IsOpen {p | Relation.TransGen A.TimelikeStep p q} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p h
  change Relation.TransGen A.TimelikeStep p q at h
  change ∀ᶠ p' in 𝓝 p, Relation.TransGen A.TimelikeStep p' q
  induction h with
  | single step => exact A.step_nhds_left ht hc step
  | tail _ step ih => exact ih.mono fun _ h' => h'.tail step

/-- A timelike chain starting in the closure of a chronological future
ends strictly inside that future. -/
theorem future_of_closure_step (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    {S : Set (ℝ × X)} {p q : ℝ × X} (hp : p ∈ closure (A.future S))
    (h : Relation.TransGen A.TimelikeStep p q) : q ∈ A.future S := by
  obtain ⟨y,hy,a,ha,h'⟩ := mem_closure_iff.mp hp _ (A.isOpen_past ht hc q) h
  exact ⟨a, ha, h'.trans hy⟩

/-- The frontier of the chronological future is achronal. -/
theorem frontier_achronal (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    {S : Set (ℝ × X)} {p q : ℝ × X} (hp : p ∈ frontier (A.future S))
    (hq : q ∈ frontier (A.future S)) : ¬Relation.TransGen A.TimelikeStep p q :=
  fun h => A.notMem_future_of_mem_frontier ht hc hq (A.future_of_closure_step ht hc hp.1 h)

end PseudoRiemannian.Penrose.SplitAtlas
