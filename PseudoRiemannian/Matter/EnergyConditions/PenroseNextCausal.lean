import PseudoRiemannian.Matter.EnergyConditions.PenroseNextField
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Chronology and push-up on a spacetime atlas

The chartwise deformation arguments extend to any event space. A compatible
time orientation suffices to check the direction of a timelike perturbation
in a single chart.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology
open scoped ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

/-- Continuity of the time row suffices to make the future cone open. -/
def ContinuousTimeCoframe : Prop :=
  ∀ i (μ : Fin 4), ContinuousOn (fun x => (A.coframe i).coframe x 0 μ) (A.atlas.chart i).domain

/-- First derivatives of curves transform by the Jacobian of the transition. -/
theorem change_velocity {γ : ℝ → M} {s : ℝ} {i j : ι}
    (hγ : ContinuousAt γ s) (hi : γ s ∈ (A.coord i).source)
    (hj : γ s ∈ (A.coord j).source) (hc : ContDiffAt ℝ 1 (A.coord i ∘ γ) s) :
    let c := A.coord i ∘ γ
    let d := A.coord j ∘ γ
    ContDiffAt ℝ 1 d s ∧ deriv d s =
      jacobian (A.atlas.transition i j).toFun (c s) *ᵥ deriv c s := by
  intro c d
  let e := A.atlas.transition i j
  have he : d =ᶠ[𝓝 s] e.toFun ∘ c := by
    filter_upwards [hγ ((A.coord i).open_source.mem_nhds hi),
      hγ ((A.coord j).open_source.mem_nhds hj)] with t hti htj
    exact (A.change i j _ hti htj).symm
  have hx : c s ∈ e.overlap := A.overlap i j _ hi hj
  have hd : ContDiffAt ℝ 1 d s :=
    (((e.smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (e.isOpen_overlap.mem_nhds hx)).comp s hc).congr_of_eventuallyEq he
  refine ⟨hd, ?_⟩
  ext a
  have hd' : DifferentiableAt ℝ c s := hc.differentiableAt (by norm_num)
  have hΦ : DifferentiableAt ℝ (fun y => e.toFun y a) (c s) :=
    ((contDiffOn_pi.mp e.smooth a).contDiffAt (e.isOpen_overlap.mem_nhds hx)).differentiableAt
      (by norm_num)
  have hcomp := hΦ.hasFDerivAt.comp_hasDerivAt s hd'.hasDerivAt
  have hae : (fun t => d t a) =ᶠ[𝓝 s] (fun y => e.toFun y a) ∘ c :=
    he.mono fun t ht => congrFun ht a
  have hdd : DifferentiableAt ℝ d s := hd.differentiableAt (by norm_num)
  have hdv : deriv (fun t => d t a) s = deriv d s a := (hasDerivAt_pi.mp hdd.hasDerivAt a).deriv
  rw [← hdv,
    (hcomp.congr_of_eventuallyEq hae).deriv]
  have hv : deriv c s = ∑ μ, deriv c s μ • Pi.single μ (1 : ℝ) := by
    ext μ
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun μ _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl


/-- Compatible chart orientations allow future timelikeness to be checked in
any one chart. -/
theorem futureTimelikeAt_of_chart (ht : A.ConsistentTimeOrientation)
    {γ : ℝ → M} {s : ℝ} {i : ι} (hγ : ContinuousAt γ s)
    (hi : γ s ∈ (A.coord i).source) (hc : ContDiffAt ℝ 1 (A.coord i ∘ γ) s)
    (hneg : (A.atlas.chart i).IsTimelike (A.coord i (γ s)) (deriv (A.coord i ∘ γ) s))
    (hf : (A.coframe i).IsFutureDirected (A.coord i (γ s)) (deriv (A.coord i ∘ γ) s)) :
    A.FutureTimelikeAt γ s := by
  refine ⟨hγ, ?_⟩
  intro j hj
  obtain ⟨hd, hdv⟩ := A.change_velocity hγ hi hj hc
  refine ⟨hd, ?_⟩
  rw [hdv]
  exact A.tangentChange_future ht hi hj hneg hf

/-- The chronological future is the set reached by a nonempty timelike chain
starting in the given set. -/
def future (S : Set M) : Set M :=
  {q | ∃ p ∈ S, Relation.TransGen A.TimelikeStep p q}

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

private theorem straight_step (ht : A.ConsistentTimeOrientation) {i : ι} {p q : M}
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

private theorem stable_step (ht : A.ConsistentTimeOrientation) {i : ι} {p q : M}
    (hp : p ∈ (A.coord i).source) (hq : q ∈ (A.coord i).source)
    {x : V} {ε t : ℝ} (ht' : 0 < t) {U : Set V} (ho : IsOpen U)
    (hcone : ∀ y ∈ Metric.ball x ε, ∀ w ∈ U,
      y ∈ (A.coord i).target ∧ (A.atlas.chart i).IsTimelike y w ∧
        (A.coframe i).IsFutureDirected y w)
    (hb : A.coord i p ∈ Metric.ball x ε) (hb' : A.coord i q ∈ Metric.ball x ε)
    (hw : t⁻¹ • (A.coord i q - A.coord i p) ∈ U) :
    ∀ᶠ z : (M) × (M) in 𝓝 (p,q), A.TimelikeStep z.1 z.2 := by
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
theorem timelike_chord_nhds (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    {c d : ℝ → M} {i : ι} (h0 : c 0 = d 0) (hi : c 0 ∈ (A.coord i).source)
    (hcc : ContinuousAt c 0) (hdc : ContinuousAt d 0) {u v : V}
    (hcu : HasDerivAt (A.coord i ∘ c) u 0) (hdv : HasDerivAt (A.coord i ∘ d) v 0)
    (hn : (A.atlas.chart i).IsTimelike (A.coord i (c 0)) (v - u))
    (hf : (A.coframe i).IsFutureDirected (A.coord i (c 0)) (v - u)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ z : (M) × (M) in 𝓝 (c t, d t),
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
theorem timelike_chord (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    {c d : ℝ → M} {i : ι} (h0 : c 0 = d 0) (hi : c 0 ∈ (A.coord i).source)
    (hcc : ContinuousAt c 0) (hdc : ContinuousAt d 0) {u v : V}
    (hcu : HasDerivAt (A.coord i ∘ c) u 0) (hdv : HasDerivAt (A.coord i ∘ d) v 0)
    (hn : (A.atlas.chart i).IsTimelike (A.coord i (c 0)) (v - u))
    (hf : (A.coframe i).IsFutureDirected (A.coord i (c 0)) (v - u)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), A.TimelikeStep (c t) (d t) :=
  (A.timelike_chord_nhds ht hc h0 hi hcc hdc hcu hdv hn hf).mono fun _ h => h.self_of_nhds


private theorem past_end {γ : ℝ → M} {s : ℝ} (ht : A.ConsistentTimeOrientation)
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


private theorem future_end {γ : ℝ → M} {s : ℝ} (ht : A.ConsistentTimeOrientation)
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

private theorem step_nhds_right (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    {p q : M} (h : A.TimelikeStep p q) :
    ∀ᶠ q' in 𝓝 q, Relation.TransGen A.TimelikeStep p q' := by
  obtain ⟨γ,u,v,hu,rfl,rfl,hγ⟩ := h
  obtain ⟨t,hstep,hpos,hlt⟩ := ((A.past_end ht hc (hγ v ⟨hu.le,le_rfl⟩)).and
    (eventually_mem_nhdsWithin.and ((eventually_lt_nhds (sub_pos.mpr hu)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))))).exists
  have hfirst : A.TimelikeStep (γ u) (γ (v - t)) :=
    ⟨γ,u,v - t,by linarith,rfl,rfl,fun r hr =>
      hγ r ⟨hr.1,hr.2.trans (sub_le_self v (le_of_lt (mem_Ioi.mp hpos)))⟩⟩
  exact hstep.mono fun _ h' => (Relation.TransGen.single hfirst).tail h'

private theorem step_nhds_left (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    {p q : M} (h : A.TimelikeStep p q) :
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
theorem isOpen_future (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    (S : Set (M)) : IsOpen (A.future S) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro q ⟨p,hp,h⟩
  cases h with
  | single step =>
      exact (A.step_nhds_right ht hc step).mono fun _ h' => ⟨p,hp,h'⟩
  | tail h step =>
      exact (A.step_nhds_right ht hc step).mono fun _ h' => ⟨p,hp,h.trans h'⟩

/-- No timelike chain from the starting set can reach its future frontier. -/
theorem notMem_future_of_mem_frontier (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    {S : Set (M)} {q : M} (hq : q ∈ frontier (A.future S)) :
    q ∉ A.future S := by
  rw [frontier, (A.isOpen_future ht hc S).interior_eq] at hq
  exact hq.2

/-- Every point chronologically before q has a neighbourhood of points
chronologically before q. -/
theorem isOpen_past (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    (q : M) : IsOpen {p | Relation.TransGen A.TimelikeStep p q} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p h
  change Relation.TransGen A.TimelikeStep p q at h
  change ∀ᶠ p' in 𝓝 p, Relation.TransGen A.TimelikeStep p' q
  induction h with
  | single step => exact A.step_nhds_left ht hc step
  | tail _ step ih => exact ih.mono fun _ h' => h'.tail step

/-- The chronological past is open for arbitrary destination sets. -/
theorem isOpen_past_set (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    (S : Set M) : IsOpen {p | ∃ q ∈ S, Relation.TransGen A.TimelikeStep p q} := by
  have h : {p | ∃ q ∈ S, Relation.TransGen A.TimelikeStep p q} =
      ⋃ q ∈ S, {p | Relation.TransGen A.TimelikeStep p q} := by
    ext p
    simp
  rw [h]
  exact isOpen_iUnion fun q => isOpen_iUnion fun _ => A.isOpen_past ht hc q

/-- A timelike chain starting in the closure of a chronological future
ends strictly inside that future. -/
theorem future_of_closure_step (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    {S : Set (M)} {p q : M} (hp : p ∈ closure (A.future S))
    (h : Relation.TransGen A.TimelikeStep p q) : q ∈ A.future S := by
  obtain ⟨y,hy,a,ha,h'⟩ := mem_closure_iff.mp hp _ (A.isOpen_past ht hc q) h
  exact ⟨a, ha, h'.trans hy⟩

/-- The frontier of the chronological future is achronal. -/
theorem frontier_achronal (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    {S : Set (M)} {p q : M} (hp : p ∈ frontier (A.future S))
    (hq : q ∈ frontier (A.future S)) : ¬Relation.TransGen A.TimelikeStep p q :=
  fun h => A.notMem_future_of_mem_frontier ht hc hq (A.future_of_closure_step ht hc hp.1 h)


def FutureCausalAt (γ : ℝ → M) (t : ℝ) : Prop :=
  ContinuousAt γ t ∧ ∀ i, γ t ∈ (A.coord i).source →
    let c := A.coord i ∘ γ
    ContDiffAt ℝ 1 c t ∧ (A.atlas.chart i).IsCausal (c t) (deriv c t) ∧
      (A.coframe i).IsFutureDirected (c t) (deriv c t)

theorem NullArc.futureCausalAt {γ : ℝ → M} {a b : ℝ}
    (ha : A.NullArc γ a b) {t : ℝ} (ht : t ∈ Icc a b) : A.FutureCausalAt γ t := by
  refine ⟨(ha t ht).1, fun i hi => ?_⟩
  obtain ⟨hc, _, hn, hf⟩ := (ha t ht).2 i hi
  exact ⟨hc.of_le (by norm_num), hn.isCausal, hf⟩

private theorem uniform_decrease {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℝ → ℝ} {r : E} {d : ℝ}
    (hf : ContDiffAt ℝ 1 f (r,0)) (hd : HasDerivAt (fun u => f (r,u)) d 0)
    (hn : d < 0) :
    ∀ᶠ z : E × ℝ in 𝓝 (r,0), 0 < z.2 → f z < f (z.1,0) := by
  let D := fderiv ℝ f (r,0)
  have hF : HasFDerivAt f D (r,0) := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have he : D (0,1) = d :=
    (hF.comp_hasDerivAt 0 ((hasDerivAt_const (0:ℝ) r).prodMk (hasDerivAt_id' 0))).unique hd
  have h := (hf.hasStrictFDerivAt hF (by norm_num)).isLittleO.def
    (show 0 < -d / 2 by linarith)
  have hj : ContinuousAt (fun z : E × ℝ => (z,(z.1,(0:ℝ)))) (r,0) :=
    continuousAt_id.prodMk_nhds (continuousAt_fst.prodMk_nhds continuousAt_const)
  filter_upwards [hj h] with z hz
  intro hpos
  change ‖f z - f (z.1,0) - D (z - (z.1,0))‖ ≤ -d / 2 * ‖z - (z.1,0)‖ at hz
  have hs : z - (z.1,0) = z.2 • ((0,1) : E × ℝ) := by apply Prod.ext <;> simp
  rw [hs, map_smul, he, smul_eq_mul, norm_smul, Prod.norm_def, norm_zero, norm_one,
    max_eq_right zero_le_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hpos] at hz
  nlinarith [(le_abs_self _).trans hz]

private theorem smooth_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : MetricField 4} (hg : g.IsSmooth 2)
    {x v : E → V} {z : E} (hx : x z ∈ g.domain)
    (h1 : ContDiffAt ℝ 1 x z) (h2 : ContDiffAt ℝ 1 v z) :
    ContDiffAt ℝ 1 (fun p => g.inner (x p) (v p) (v p)) z := by
  have hv (μ : Fin 4) : ContDiffAt ℝ 1 (fun p => v p μ) z := contDiffAt_pi.mp h2 μ
  unfold MetricField.inner
  refine ContDiffAt.sum fun μ _ => ContDiffAt.sum fun ν _ => ?_
  have h := ((hg μ ν).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
    (g.isOpen_domain.mem_nhds hx)
  exact ((h.comp _ h1).mul (hv μ)).mul (hv ν)

private theorem velocity_variation {g : MetricField 4} {x : V}
    (hx : x ∈ g.domain) (w v : V) :
    HasDerivAt (fun u : ℝ => g.inner x (v + u • w) (v + u • w))
      (2 * g.inner x w v) 0 := by
  have h : HasDerivAt (fun u : ℝ =>
      (g.inner x v v + u * g.inner x v w) + u * (g.inner x w v + u * g.inner x w w))
      (2 * g.inner x w v) 0 := by
    convert (((hasDerivAt_id' (0:ℝ)).mul_const (g.inner x v w)).const_add (g.inner x v v)).add
      ((hasDerivAt_id' 0).mul (((hasDerivAt_id' (0:ℝ)).mul_const
        (g.inner x w w)).const_add (g.inner x w v))) using 1
    rw [g.inner_symm hx v w]
    ring
  convert h using 1
  ext u
  change g.inner x (fun i => v i + u * w i) (fun i => v i + u * w i) = _
  rw [g.inner_add_left, g.inner_add_right, g.inner_smul_left,
    g.inner_add_right, g.inner_smul_right, g.inner_smul_right]

private theorem deriv_continuousAt {c : ℝ → V} {r : ℝ} (hc : ContDiffAt ℝ 1 c r) :
    ContinuousAt (deriv c) r := by
  exact ((hc.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply
    (contDiffAt_const (c := (1 : ℝ)))).continuousAt

private theorem pushed_speed {g : MetricField 4} (hg : g.IsSmooth 2)
    {r : ℝ} {c : ℝ → V} {w : V} (hc : ContDiffAt ℝ 1 c r) (hx : c r ∈ g.domain)
    (hw : g.inner (c r) w (deriv c r) < 0) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (r,0), 0 < z.2 → g.IsCausal (c z.1) (deriv c z.1) →
      g.IsTimelike (c z.1 + ((z.1 - r) * z.2) • w) (deriv c z.1 + z.2 • w) := by

  let base : ℝ × V × V := (r, c r, deriv c r)
  let x (z : (ℝ × V × V) × ℝ) := z.1.2.1 + ((z.1.1 - r) * z.2) • w
  let v (z : (ℝ × V × V) × ℝ) := z.1.2.2 + z.2 • w
  let f (z : (ℝ × V × V) × ℝ) := g.inner (x z) (v z) (v z)
  have hs : ContDiffAt ℝ 1 x (base,0) := by
    unfold x
    fun_prop
  have hv : ContDiffAt ℝ 1 v (base,0) := by
    unfold v
    fun_prop
  have hf : ContDiffAt ℝ 1 f (base,0) :=
    smooth_norm hg (by simpa [x,base] using hx) hs hv
  have hd : HasDerivAt (fun u => f (base,u)) (2 * g.inner (c r) w (deriv c r)) 0 := by
    simpa [f,x,v,base] using velocity_variation hx w (deriv c r)
  let j (z : ℝ × ℝ) : (ℝ × V × V) × ℝ := ((z.1, c z.1, deriv c z.1), z.2)
  have ht : ContinuousAt Prod.fst (r,(0 : ℝ)) := continuousAt_fst
  have hx' : ContinuousAt (fun z : ℝ × ℝ => c z.1) (r,0) := hc.continuousAt.comp ht
  have hd' : ContinuousAt (deriv c) r := deriv_continuousAt hc
  have hv' : ContinuousAt ((deriv c) ∘ Prod.fst) (r,(0 : ℝ)) :=
    ContinuousAt.comp hd' ht
  have hj : ContinuousAt j (r,0) := by
    unfold ContinuousAt j
    exact (ht.prodMk_nhds (hx'.prodMk_nhds hv')).prodMk_nhds continuousAt_snd
  filter_upwards [hj (uniform_decrease hf hd (by linarith))] with z hz
  intro hp hcausal
  have h0 : f ((j z).1,0) ≤ 0 := by simpa [f,x,v,j,MetricField.IsCausal] using hcausal
  exact (hz hp).trans_le h0

private theorem lift_pushed (ht : A.ConsistentTimeOrientation) {i : ι} {r t u : ℝ}
    {c : ℝ → V} {w : V} (h1 : ContDiffAt ℝ 1 c t)
    (hx : c t + ((t - r) * u) • w ∈ (A.coord i).target)
    (hn : (A.atlas.chart i).IsTimelike (c t + ((t - r) * u) • w) (deriv c t + u • w))
    (hf : (A.coframe i).IsFutureDirected (c t + ((t - r) * u) • w) (deriv c t + u • w)) :
    A.FutureTimelikeAt (fun s => (A.coord i).symm (c s + ((s - r) * u) • w)) t := by
  let e := A.coord i
  let d (s : ℝ) := c s + ((s - r) * u) • w
  have hs : ContDiffAt ℝ 1 d t :=
    h1.add
      (((contDiffAt_id.sub contDiffAt_const).mul contDiffAt_const).smul contDiffAt_const)
  have hγ : ContinuousAt (e.symm ∘ d) t :=
    (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hx)).comp (f := d) hs.continuousAt
  have he : e ∘ (e.symm ∘ d) =ᶠ[𝓝 t] d := by
    filter_upwards [hs.continuousAt (e.open_target.mem_nhds hx)] with s hm
    exact e.right_inv hm
  have hd : HasDerivAt d (deriv c t + u • w) t := by
    have h := ((hasDerivAt_id' t).sub_const r).mul_const u
    rw [one_mul] at h
    exact (h1.differentiableAt (by norm_num)).hasDerivAt.add (h.smul_const w)
  refine A.futureTimelikeAt_of_chart ht (γ := e.symm ∘ d) hγ (e.map_target hx)
    (hs.congr_of_eventuallyEq he) ?_ ?_
  · rw [show A.coord i ((e.symm ∘ d) t) = d t from he.eq_of_nhds, (hd.congr_of_eventuallyEq he).deriv]
    exact hn
  · rw [show A.coord i ((e.symm ∘ d) t) = d t from he.eq_of_nhds, (hd.congr_of_eventuallyEq he).deriv]
    exact hf

private theorem pushed_future (hc : A.ContinuousTimeCoframe) {i : ι}
    {r : ℝ} {c : ℝ → V} (w : V) (h1 : ContDiffAt ℝ 1 c r)
    (hx : c r ∈ (A.coord i).target) (hf : (A.coframe i).IsFutureDirected (c r) (deriv c r)) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (r,0),
      c z.1 + ((z.1 - r) * z.2) • w ∈ (A.coord i).target ∧
      (A.coframe i).IsFutureDirected (c z.1 + ((z.1 - r) * z.2) • w)
        (deriv c z.1 + z.2 • w) := by
  let x (z : ℝ × ℝ) := c z.1 + ((z.1 - r) * z.2) • w
  let v (z : ℝ × ℝ) := deriv c z.1 + z.2 • w
  have ht : ContinuousAt Prod.fst (r,(0 : ℝ)) := continuousAt_fst
  have hu : ContinuousAt Prod.snd (r,(0 : ℝ)) := continuousAt_snd
  have hpos : ContinuousAt (c ∘ Prod.fst) (r,(0 : ℝ)) :=
    ContinuousAt.comp h1.continuousAt ht
  have hderiv : ContinuousAt (deriv c) r := deriv_continuousAt h1
  have hvel : ContinuousAt ((deriv c) ∘ Prod.fst) (r,(0 : ℝ)) :=
    ContinuousAt.comp hderiv ht
  have hconst : ContinuousAt (fun _ : ℝ × ℝ => w) (r,(0 : ℝ)) := continuousAt_const
  have hs : ContinuousAt x (r,(0 : ℝ)) :=
    hpos.add (((ht.sub continuousAt_const).mul hu).smul hconst)
  have hv : ContinuousAt v (r,(0 : ℝ)) :=
    hvel.add (hu.smul hconst)
  have hxm : x (r,0) ∈ (A.coord i).target := by simpa [x] using hx
  have hm := hxm
  rw [A.target] at hm
  have hf' := A.coord_cont hc (i := i) (f := x) (k := v) (z := (r,0)) hm
    hs hv
  have hp : 0 < ∑ μ, (A.coframe i).coframe (x (r,0)) 0 μ * v (r,0) μ := by
    simpa [x,v,OrthonormalCoframe.IsFutureDirected] using hf
  exact (show ∀ᶠ z in 𝓝 (r,(0:ℝ)), x z ∈ (A.coord i).target from
    hs ((A.coord i).open_target.mem_nhds hxm)).and
    ((show ContinuousAt (fun _ : ℝ × ℝ => (0:ℝ)) (r,0) from continuousAt_const).eventually_lt hf' hp)

/-- A small perturbation fixing r is future timelike on a common interval
of the original arc. At each parameter it converges to the original point. -/
theorem local_push_causal (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    {γ : ℝ → M} {a b r : ℝ} (ha : ∀ t ∈ Icc a b, A.FutureCausalAt γ t) (hr : r ∈ Icc a b) :
    ∃ δ > 0, ∃ F : ℝ → ℝ → M, (∀ u, F u r = γ r) ∧
      ∀ t ∈ Icc a b, |t - r| < δ →
        Tendsto (fun u => F u t) (𝓝 0) (𝓝 (γ t)) ∧
        ∀ u ∈ Ioo 0 δ, A.FutureTimelikeAt (F u) t := by
  obtain ⟨i,hi⟩ := A.cover (γ r)
  let e := A.coord i
  let c := e ∘ γ
  let g := A.atlas.chart i
  let w : V := fun μ => (A.coframe i).frame (c r) μ 0
  let F (u t : ℝ) := e.symm (c t + ((t - r) * u) • w)
  have hx : c r ∈ (A.coord i).target := e.map_source hi
  have hm : c r ∈ g.domain := by rw [A.target] at hx; exact hx
  have hr' := (ha r hr).2 i hi
  have hw : g.inner (c r) w (deriv c r) < 0 :=
    ((A.coframe i).isFutureDirected_iff_inner_frame_zero_neg hm _).mp hr'.2.2
  have hn := pushed_speed (A.atlas.smooth_chart i) (c := c) hr'.1 hm hw
  have hf := A.pushed_future hc (c := c) w hr'.1 hx hr'.2.2
  have hsrc : ∀ᶠ z : ℝ × ℝ in 𝓝 (r,0), γ z.1 ∈ e.source :=
    ((ha r hr).1.comp (continuousAt_fst (p := (r,(0:ℝ))))) (e.open_source.mem_nhds hi)
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp (hsrc.and (hn.and hf))
  refine ⟨δ,hδ,F,fun u => by simp [F,c,e.left_inv hi],?_⟩
  intro t ht' htr
  have hball (u : ℝ) (hu : |u| < δ) : (t,u) ∈ Metric.ball (r,(0:ℝ)) δ := by
    simpa only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] using
      And.intro htr hu
  have hit : γ t ∈ e.source := (hs (hball 0 (by simpa using hδ))).1
  constructor
  · have hcont : ContinuousAt (fun u : ℝ => c t + ((t - r) * u) • w) 0 := by fun_prop
    have hc' : ContinuousAt (fun u => F u t) 0 :=
      (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds
        (by simpa [c] using e.map_source hit))).comp hcont
    have h0 : F 0 t = γ t := by simp [F,c,e.left_inv hit]
    exact h0 ▸ hc'.tendsto
  · intro u hu
    obtain ⟨_,hn',hm',hf'⟩ := hs (hball u (by rw [abs_of_pos hu.1]; exact hu.2))
    have ht'' := (ha t ht').2 i hit
    exact A.lift_pushed ht (c := c) (r := r) (w := w) (u := u) ht''.1 hm'
      (hn' hu.1 ht''.2.1) hf'


private theorem arc_compact (A : SpacetimeAtlas M ι) {γ : ℝ → M} {a b : ℝ}
    (ha : ∀ t ∈ Icc a b, A.FutureCausalAt γ t) {U : Set M} (ho : IsOpen U) :
    IsCompact (Icc a b ∩ γ ⁻¹' Uᶜ) := by
  have h : ContinuousOn γ (Icc a b) := fun t ht => (ha t ht).1.continuousWithinAt
  exact (isCompact_Icc : IsCompact (Icc a b)).of_isClosed_subset
    (h.preimage_isClosed_of_isClosed isClosed_Icc ho.isClosed_compl) inter_subset_left

/-- A chronological chain followed by a future causal arc is chronological. -/
theorem push_right_causal_arc (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    {γ : ℝ → M} {a b : ℝ} (ha : ∀ t ∈ Icc a b, A.FutureCausalAt γ t) (hab : a ≤ b)
    {p : M} (h : Relation.TransGen A.TimelikeStep p (γ a)) :
    Relation.TransGen A.TimelikeStep p (γ b) := by
  let U := A.future {p}
  have ho : IsOpen U := A.isOpen_future ht hc _
  have hpa : γ a ∈ U := ⟨p,rfl,h⟩
  suffices γ b ∈ U by
    obtain ⟨_,rfl,hb⟩ := this
    exact hb
  by_contra hpb
  obtain ⟨r, ⟨hr,hpr⟩, hmin⟩ := (arc_compact A ha ho).exists_isMinOn
    ⟨b,⟨hab,le_rfl⟩,hpb⟩ continuous_id.continuousOn
  have har : a < r := hr.1.lt_of_ne (by rintro rfl; exact hpr hpa)
  obtain ⟨δ,hδ,F,hF,hnear⟩ := A.local_push_causal ht hc ha hr
  obtain ⟨s,hs,hsr⟩ := exists_between (max_lt har (sub_lt_self r hδ))
  obtain ⟨has,hδs⟩ := max_lt_iff.mp hs
  have hs' : s ∈ Icc a b := ⟨has.le, hsr.le.trans hr.2⟩
  have hps : γ s ∈ U := by
    by_contra hps
    exact hsr.not_ge (hmin (show s ∈ Icc a b ∩ γ ⁻¹' Uᶜ from ⟨hs',hps⟩))
  have hlim := (hnear s hs' (abs_lt.mpr (by constructor <;> linarith))).1
  have he : ∀ᶠ u in 𝓝[>] (0:ℝ), F u s ∈ U :=
    (hlim.mono_left nhdsWithin_le_nhds) (ho.mem_nhds hps)
  obtain ⟨u, hu, hp, hl⟩ := (he.and (eventually_mem_nhdsWithin.and
    ((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds))).exists
  have hstep : A.TimelikeStep (F u s) (γ r) := by
    refine ⟨F u,s,r,hsr,rfl,hF u,?_⟩
    intro t hst
    exact (hnear t ⟨has.le.trans hst.1,hst.2.trans hr.2⟩
      (abs_lt.mpr (by constructor <;> linarith [hst.1,hst.2]))).2 u ⟨hp,hl⟩
  obtain ⟨z,hz,hzu⟩ := hu
  exact hpr ⟨z,hz,hzu.tail hstep⟩

/-- A future causal arc followed by a chronological chain is chronological. -/
theorem push_left_causal_arc (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    {γ : ℝ → M} {a b : ℝ} (ha : ∀ t ∈ Icc a b, A.FutureCausalAt γ t) (hab : a ≤ b)
    {p : M} (h : Relation.TransGen A.TimelikeStep (γ b) p) :
    Relation.TransGen A.TimelikeStep (γ a) p := by
  let U := {x | Relation.TransGen A.TimelikeStep x p}
  have ho : IsOpen U := A.isOpen_past ht hc _
  have hpb : γ b ∈ U := h
  change γ a ∈ U
  by_contra hpa
  obtain ⟨r, ⟨hr,hpr⟩, hmax⟩ := (arc_compact A ha ho).exists_isMaxOn
    ⟨a,⟨le_rfl,hab⟩,hpa⟩ continuous_id.continuousOn
  have hrb : r < b := hr.2.lt_of_ne (by rintro rfl; exact hpr hpb)
  obtain ⟨δ,hδ,F,hF,hnear⟩ := A.local_push_causal ht hc ha hr
  obtain ⟨s,hrs,hs⟩ := exists_between (lt_min hrb (lt_add_of_pos_right r hδ))
  obtain ⟨hsb,hsδ⟩ := lt_min_iff.mp hs
  have hs' : s ∈ Icc a b := ⟨hr.1.trans hrs.le,hsb.le⟩
  have hps : γ s ∈ U := by
    by_contra hps
    exact hrs.not_ge (hmax (show s ∈ Icc a b ∩ γ ⁻¹' Uᶜ from ⟨hs',hps⟩))
  have hlim := (hnear s hs' (abs_lt.mpr (by constructor <;> linarith))).1
  have he : ∀ᶠ u in 𝓝[>] (0:ℝ), F u s ∈ U :=
    (hlim.mono_left nhdsWithin_le_nhds) (ho.mem_nhds hps)
  obtain ⟨u, hu, hp, hl⟩ := (he.and (eventually_mem_nhdsWithin.and
    ((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds))).exists
  have hstep : A.TimelikeStep (γ r) (F u s) := by
    refine ⟨F u,r,s,hrs,hF u,rfl,?_⟩
    intro t hst
    exact (hnear t ⟨hr.1.trans hst.1,hst.2.trans hsb.le⟩
      (abs_lt.mpr (by constructor <;> linarith [hst.1,hst.2]))).2 u ⟨hp,hl⟩
  exact hpr (Relation.TransGen.head hstep hu)

/-- A causal chain can be absorbed on the right of a chronological one. -/
theorem push_right (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    {p q r : M} (h : Relation.TransGen A.TimelikeStep p q)
    (h' : A.Reaches q r) : Relation.TransGen A.TimelikeStep p r := by
  induction h' with
  | refl => exact h
  | tail _ leg ih =>
    rcases leg with step | ⟨γ,a,b,hab,he,he',ha⟩
    · exact ih.tail step
    · rw [← he] at ih
      rw [← he']
      exact A.push_right_causal_arc ht hc (fun _ h => ha.futureCausalAt A h) hab.le ih

/-- A causal chain can be absorbed on the left of a chronological one. -/
theorem push_left (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    {p q r : M} (h : A.Reaches p q) (h' : Relation.TransGen A.TimelikeStep q r) :
    Relation.TransGen A.TimelikeStep p r := by
  induction h with
  | refl => exact h'
  | tail _ leg ih =>
    apply ih
    rcases leg with step | ⟨γ,a,b,hab,he,he',ha⟩
    · exact h'.head step
    · rw [← he'] at h'
      rw [← he]
      exact A.push_left_causal_arc ht hc (fun _ h => ha.futureCausalAt A h) hab.le h'

/-- A point lies in the closure of its chronological past. -/
theorem mem_closure_chronological_past (ht : A.ConsistentTimeOrientation)
    (hc : A.ContinuousTimeCoframe) (p : M) :
    p ∈ closure {q | Relation.TransGen A.TimelikeStep q p} := by
  obtain ⟨i, hi⟩ := A.cover p
  let e := A.coord i
  let x := e p
  let w := A.localTimelike i x
  let γ (t : ℝ) := e.symm (x + ((t - 0) * 1) • w)
  have hγ0 : γ 0 = p := by simp [γ, x, e.left_inv hi]
  have hx : x ∈ e.target := e.map_source hi
  obtain ⟨hn, hf⟩ := A.localTimelike_future i (A.coord_mem_domain hi)
  have hγ : A.FutureTimelikeAt γ 0 := by
    apply A.lift_pushed ht (r := 0) (u := 1) (c := fun _ => x) (w := w)
    · exact contDiffAt_const
    · simpa using hx
    · simpa using hn
    · simpa using hf
  apply mem_closure_iff_nhds.mpr
  intro U hU
  have hcont : ContinuousAt (fun t => γ (0 - t)) 0 :=
    (show ContinuousAt γ (0 - 0) by simpa using hγ.1).comp
      (continuousAt_const.sub continuousAt_id)
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ (0 - t) ∈ U := by
    apply nhdsWithin_le_nhds
    apply hcont
    simpa only [sub_zero, hγ0] using hU
  obtain ⟨t, htU, hstep⟩ := (hnear.and (A.past_end ht hc hγ)).exists
  have hstep' := hstep.self_of_nhds
  rw [hγ0] at hstep'
  exact ⟨γ (0 - t), htU, .single hstep'⟩

end PseudoRiemannian.Penrose.SpacetimeAtlas
