import PseudoRiemannian.Matter.EnergyConditions.PenroseOpen
import PseudoRiemannian.Matter.EnergyConditions.PenroseOrder

/-!
# Local timelike perturbation of a future null arc

At a chosen parameter r fix the future timelike frame vector w. Deform the
arc in coordinates by adding (t−r) ε w. At t = r and ε = 0 the derivative
of the squared speed with respect to ε is strictly negative. Strict
differentiability gives a single neighbourhood on which the perturbed
curves are timelike for all small positive ε.
-/

namespace PseudoRiemannian.Penrose.SplitAtlas

open Set Filter Topology
open scoped ContDiff

local notation "V" => (Fin 4 → ℝ)

variable {X : Type*} [TopologicalSpace X] {ι : Type*} (A : SplitAtlas X ι)


private theorem uniform_decrease {f : ℝ × ℝ → ℝ} {r d : ℝ}
    (hf : ContDiffAt ℝ 1 f (r,0)) (hd : HasDerivAt (fun u => f (r,u)) d 0)
    (hn : d < 0) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (r,0), 0 < z.2 → f z < f (z.1,0) := by
  let D := fderiv ℝ f (r,0)
  have hF : HasFDerivAt f D (r,0) := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have he : D (0,1) = d :=
    (hF.comp_hasDerivAt 0 ((hasDerivAt_const (0:ℝ) r).prodMk (hasDerivAt_id' 0))).unique hd
  have h := (hf.hasStrictFDerivAt hF (by norm_num)).isLittleO.def
    (show 0 < -d / 2 by linarith)
  have hj : ContinuousAt (fun z : ℝ × ℝ => (z,(z.1,(0:ℝ)))) (r,0) :=
    continuousAt_id.prodMk_nhds (continuousAt_fst.prodMk_nhds continuousAt_const)
  filter_upwards [hj h] with z hz
  intro hpos
  change ‖f z - f (z.1,0) - D (z - (z.1,0))‖ ≤ -d / 2 * ‖z - (z.1,0)‖ at hz
  have hs : z - (z.1,0) = z.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp
  rw [hs, map_smul, he, smul_eq_mul, norm_smul, Prod.norm_def, norm_zero, norm_one,
    max_eq_right zero_le_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hpos] at hz
  nlinarith [(le_abs_self _).trans hz]

private theorem smooth_norm {g : MetricField 4} (hg : g.IsSmooth 2)
    {x v : ℝ × ℝ → V} {z : ℝ × ℝ} (hx : x z ∈ g.domain)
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

private theorem pushed_speed {g : MetricField 4} (hg : g.IsSmooth 2)
    {r : ℝ} {c : ℝ → V} {w : V} (hc : ContDiffAt ℝ 2 c r) (hx : c r ∈ g.domain)
    (hw : g.inner (c r) w (deriv c r) < 0) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (r,0), 0 < z.2 → g.IsNull (c z.1) (deriv c z.1) →
      g.IsTimelike (c z.1 + ((z.1 - r) * z.2) • w) (deriv c z.1 + z.2 • w) := by
  let x (z : ℝ × ℝ) := c z.1 + ((z.1 - r) * z.2) • w
  let v (z : ℝ × ℝ) := deriv c z.1 + z.2 • w
  let f (z : ℝ × ℝ) := g.inner (x z) (v z) (v z)
  have hcd : ContDiffAt ℝ 1 (deriv c) r :=
    (hc.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
      (contDiffAt_const (c := (1:ℝ)))
  have hs : ContDiffAt ℝ 1 x (r,0) :=
    ((hc.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp _ contDiffAt_fst).add
      (((contDiffAt_fst.sub contDiffAt_const).mul contDiffAt_snd).smul contDiffAt_const)
  have hv : ContDiffAt ℝ 1 v (r,0) :=
    (hcd.comp (r,(0:ℝ)) contDiffAt_fst).add (contDiffAt_snd.smul (contDiffAt_const (c := w)))
  have hf : ContDiffAt ℝ 1 f (r,0) :=
    smooth_norm hg (by simpa [x] using hx) hs hv
  have hd : HasDerivAt (fun u => f (r,u)) (2 * g.inner (c r) w (deriv c r)) 0 := by
    simpa [f,x,v] using velocity_variation hx w (deriv c r)
  filter_upwards [uniform_decrease hf hd (by linarith)] with z hz
  intro hp hnull
  have h0 : f (z.1,0) = 0 := by simpa [f,x,v,MetricField.IsNull] using hnull
  exact (hz hp).trans_eq h0

private theorem lift_pushed (ht : A.TimelikeLines) {i : ι} {r t u : ℝ}
    {c : ℝ → V} {w : V} (h1 : ContDiffAt ℝ 2 c t)
    (hx : c t + ((t - r) * u) • w ∈ (A.coord i).target)
    (hn : (A.atlas.chart i).IsTimelike (c t + ((t - r) * u) • w) (deriv c t + u • w))
    (hf : (A.coframe i).IsFutureDirected (c t + ((t - r) * u) • w) (deriv c t + u • w)) :
    A.FutureTimelikeAt (fun s => (A.coord i).symm (c s + ((s - r) * u) • w)) t := by
  let e := A.coord i
  let d (s : ℝ) := c s + ((s - r) * u) • w
  have hs : ContDiffAt ℝ 1 d t :=
    (h1.of_le (by norm_num)).add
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

private theorem coord_cont_push {Z : Type*} [TopologicalSpace Z] {z : Z} (hc : A.ContinuousTimeCoframe)
    {i : ι} {f k : Z → V} (h0 : f z ∈ (A.atlas.chart i).domain)
    (hf : ContinuousAt f z) (hk : ContinuousAt k z) :
    ContinuousAt (fun q => ∑ μ, (A.coframe i).coframe (f q) 0 μ * k q μ) z := by
  have hv (μ : Fin 4) : ContinuousAt (fun q => k q μ) z :=
    (continuous_apply μ).continuousAt.comp hk
  unfold ContinuousAt
  refine tendsto_finsetSum _ fun μ _ => ?_
  have h := (hc i μ).continuousAt ((A.atlas.chart i).isOpen_domain.mem_nhds h0)
  exact (h.comp hf).mul (hv μ)

private theorem pushed_future (hc : A.ContinuousTimeCoframe) {i : ι}
    {r : ℝ} {c : ℝ → V} (w : V) (h1 : ContDiffAt ℝ 2 c r)
    (hx : c r ∈ (A.coord i).target) (hf : (A.coframe i).IsFutureDirected (c r) (deriv c r)) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (r,0),
      c z.1 + ((z.1 - r) * z.2) • w ∈ (A.coord i).target ∧
      (A.coframe i).IsFutureDirected (c z.1 + ((z.1 - r) * z.2) • w)
        (deriv c z.1 + z.2 • w) := by
  let x (z : ℝ × ℝ) := c z.1 + ((z.1 - r) * z.2) • w
  let v (z : ℝ × ℝ) := deriv c z.1 + z.2 • w
  have hcd : ContDiffAt ℝ 1 (deriv c) r :=
    (h1.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
      (contDiffAt_const (c := (1:ℝ)))
  have hs : ContDiffAt ℝ 1 x (r,0) :=
    ((h1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp _ contDiffAt_fst).add
      (((contDiffAt_fst.sub contDiffAt_const).mul contDiffAt_snd).smul contDiffAt_const)
  have hv : ContDiffAt ℝ 1 v (r,0) :=
    (hcd.comp (r,(0:ℝ)) contDiffAt_fst).add (contDiffAt_snd.smul (contDiffAt_const (c := w)))
  have hxm : x (r,0) ∈ (A.coord i).target := by simpa [x] using hx
  have hm := hxm
  rw [A.target] at hm
  have hf' := A.coord_cont_push hc (i := i) (f := x) (k := v) (z := (r,0)) hm
    hs.continuousAt hv.continuousAt
  have hp : 0 < ∑ μ, (A.coframe i).coframe (x (r,0)) 0 μ * v (r,0) μ := by
    simpa [x,v,OrthonormalCoframe.IsFutureDirected] using hf
  exact (show ∀ᶠ z in 𝓝 (r,(0:ℝ)), x z ∈ (A.coord i).target from
    hs.continuousAt ((A.coord i).open_target.mem_nhds hxm)).and
    ((show ContinuousAt (fun _ : ℝ × ℝ => (0:ℝ)) (r,0) from continuousAt_const).eventually_lt hf' hp)

/-- A small perturbation fixing r is future timelike on a common interval
of the original arc. At each parameter it converges to the original point. -/
theorem local_push (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    {γ : ℝ → ℝ × X} {a b r : ℝ} (ha : A.NullArc γ a b) (hr : r ∈ Icc a b) :
    ∃ δ > 0, ∃ F : ℝ → ℝ → ℝ × X, (∀ u, F u r = γ r) ∧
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
    ((A.coframe i).isFutureDirected_iff_inner_frame_zero_neg hm _).mp hr'.2.2.2
  have hn := pushed_speed (A.atlas.smooth_chart i) (c := c) hr'.1 hm hw
  have hf := A.pushed_future hc (c := c) w hr'.1 hx hr'.2.2.2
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
      (hn' hu.1 ht''.2.2.1) hf'

end PseudoRiemannian.Penrose.SplitAtlas
