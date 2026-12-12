import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicCausal

/-! # First variation on a causal chart arc with only C¹ regularity -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology
open scoped ContDiff
noncomputable section

local notation "V" => (Fin 4 → ℝ)

/-- The squared velocity as a function on the chart tangent bundle. -/
def chartEnergy (g : MetricField 4) (z : V × V) : ℝ := g.inner z.1 z.2 z.2

theorem chartEnergy_smooth {g : MetricField 4} (hg : g.IsSmooth 2)
    {z : V × V} (hx : z.1 ∈ g.domain) : ContDiffAt ℝ 1 (chartEnergy g) z := by
  have hv (μ : Fin 4) : ContDiffAt ℝ 1 (fun p : V × V => p.2 μ) z :=
    contDiffAt_pi.mp contDiffAt_snd μ
  unfold chartEnergy MetricField.inner
  refine ContDiffAt.sum fun μ _ => ContDiffAt.sum fun ν _ => ?_
  have h := ((hg μ ν).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
    (g.isOpen_domain.mem_nhds hx)
  exact ((h.comp _ contDiffAt_fst).mul (hv μ)).mul (hv ν)

/-- Strict differentiability controls simultaneous changes of initial point
and direction. Neither family has to be differentiable in the arc parameter. -/
private theorem arc_decrease {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x w : ℝ → E} {r : ℝ} (hf : ContDiffAt ℝ 1 f (x r))
    (hx : ContinuousAt x r) (hw : ContinuousAt w r)
    (hn : fderiv ℝ f (x r) (w r) < 0) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (r,0), 0 < z.2 → f (x z.1 + z.2 • w z.1) < f (x z.1) := by
  let D := fderiv ℝ f (x r)
  let δ := -D (w r) / (‖w r‖ + 1)
  have hδ : 0 < δ := div_pos (neg_pos.mpr hn) (by positivity)
  have hd : HasFDerivAt f D (x r) := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have he := (hf.hasStrictFDerivAt hd (by norm_num)).isLittleO.def hδ
  have hneg : D (w r) + δ * ‖w r‖ < 0 := by
    have h : δ * (‖w r‖ + 1) = -D (w r) := div_mul_cancel₀ _ (by positivity)
    linarith
  have hcont : ContinuousAt (fun t => D (w t) + δ * ‖w t‖) r :=
    (D.continuous.continuousAt.comp hw).add (continuousAt_const.mul hw.norm)
  have h1 : ContinuousAt (fun z : ℝ × ℝ => x z.1) (r,0) := hx.comp continuousAt_fst
  have h2 : ContinuousAt (fun z : ℝ × ℝ => w z.1) (r,0) := hw.comp continuousAt_fst
  have h3 := (h1.add (continuousAt_snd.smul h2)).prodMk_nhds h1
  have h4 : Tendsto (fun z : ℝ × ℝ => (x z.1 + z.2 • w z.1,x z.1)) (𝓝 (r,0))
      (𝓝 (x r,x r)) := by simpa using h3
  filter_upwards [h4 he, (hcont.comp (continuousAt_fst (p := (r,(0:ℝ))))) (gt_mem_nhds hneg)]
    with z hz hneg'
  intro hp
  change ‖f (x z.1 + z.2 • w z.1) - f (x z.1) - D (x z.1 + z.2 • w z.1 - x z.1)‖ ≤
    δ * ‖x z.1 + z.2 • w z.1 - x z.1‖ at hz
  rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hp] at hz
  change D (w z.1) + δ * ‖w z.1‖ < 0 at hneg'
  linarith [(le_abs_self _).trans hz, mul_neg_of_pos_of_neg hp hneg']

/-- The first jet of a chart curve. -/
def arcJet (c : ℝ → V) (r : ℝ) : V × V := (c r, deriv c r)

theorem arcJet_continuousAt {c : ℝ → V} {r : ℝ} (h : ContDiffAt ℝ 1 c r) :
    ContinuousAt (arcJet c) r := by
  have hd : ContinuousAt (deriv c) r :=
    ((h.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))).continuousAt
  exact h.continuousAt.prodMk_nhds hd

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)
  (ht : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)

include ht in
private theorem lift_timelike_jet {i : ι} {c : ℝ → V} {r : ℝ} (h : ContDiffAt ℝ 1 c r)
    (hx : c r ∈ (A.coord i).target) (hn : chartEnergy (A.atlas.chart i) (arcJet c r) < 0)
    (hf : (A.coframe i).IsFutureDirected (c r) (deriv c r)) :
    A.FutureTimelikeAt ((A.coord i).symm ∘ c) r := by
  let e := A.coord i
  have hcont := (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hx)).comp h.continuousAt
  have he : e ∘ (e.symm ∘ c) =ᶠ[𝓝 r] c := by
    filter_upwards [h.continuousAt (e.open_target.mem_nhds hx)] with s hm
    exact e.right_inv hm
  refine A.futureTimelikeAt_of_chart ht hcont (e.map_target hx)
    (h.congr_of_eventuallyEq he) ?_ ?_
  · rw [show A.coord i ((e.symm ∘ c) r) = c r from he.eq_of_nhds,he.deriv_eq]
    exact hn
  · rw [show A.coord i ((e.symm ∘ c) r) = c r from he.eq_of_nhds,he.deriv_eq]
    exact hf

include hc in
private theorem arc_jet_open {i : ι} {z : V × V} (hx : z.1 ∈ (A.coord i).target)
    (hf : (A.coframe i).IsFutureDirected z.1 z.2) :
    ∀ᶠ y : V × V in 𝓝 z, y.1 ∈ (A.coord i).target ∧
      (A.coframe i).IsFutureDirected y.1 y.2 := by
  have hd : z.1 ∈ (A.atlas.chart i).domain := by rw [A.target] at hx; exact hx
  have h : ContinuousAt (fun y : V × V => ∑ μ, (A.coframe i).coframe y.1 0 μ * y.2 μ) z := by
    unfold ContinuousAt
    refine tendsto_finsetSum _ fun μ _ => ?_
    exact (((hc i μ).continuousAt ((A.atlas.chart i).isOpen_domain.mem_nhds hd)).comp
      continuousAt_fst).mul ((continuous_apply μ).continuousAt.comp continuousAt_snd)
  exact (show ∀ᶠ y : V × V in 𝓝 z, y.1 ∈ (A.coord i).target from
    continuousAt_fst ((A.coord i).open_target.mem_nhds hx)).and
    ((show ContinuousAt (fun _ : V × V => (0:ℝ)) z from continuousAt_const).eventually_lt h hf)

private theorem arc_tube {P : ℝ × ℝ → Prop} {a b : ℝ}
    (h : ∀ t ∈ Icc a b, ∀ᶠ p in 𝓝 (t,(0 : ℝ)), P p) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b, P (t,ε) := by
  have he : Icc a b ×ˢ ({0} : Set ℝ) ⊆ interior {p | P p} := by
    rintro ⟨t,ε⟩ ⟨ht,hε⟩
    obtain rfl : ε = 0 := hε
    exact mem_interior_iff_mem_nhds.mpr (h t ht)
  obtain ⟨u,v,_,hv,hu,hv0,huv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior he
  filter_upwards [hv.mem_nhds (hv0 (mem_singleton 0))] with ε hε t ht'
  exact interior_subset (huv ⟨hu ht',hε⟩)

private theorem arc_jet_tendsto {c w : ℝ → V} {r : ℝ} (h1 : ContDiffAt ℝ 1 c r)
    (hw : ContDiffAt ℝ 1 w r) :
    Tendsto (fun z : ℝ × ℝ => arcJet c z.1 + z.2 • arcJet w z.1)
        (𝓝 (r,0)) (𝓝 (arcJet c r)) := by
  have ha : ContinuousAt (arcJet c ∘ (Prod.fst : ℝ × ℝ → ℝ)) (r,0) :=
    ContinuousAt.comp (g := arcJet c) (f := Prod.fst) (arcJet_continuousAt h1) (continuousAt_fst (p := (r,(0:ℝ))))
  have hb : ContinuousAt (arcJet w ∘ (Prod.fst : ℝ × ℝ → ℝ)) (r,0) :=
    ContinuousAt.comp (g := arcJet w) (f := Prod.fst) (arcJet_continuousAt hw) (continuousAt_fst (p := (r,(0:ℝ))))
  have hc' : ContinuousAt (fun z : ℝ × ℝ => arcJet c z.1 + z.2 • arcJet w z.1) (r,0) :=
    ha.add (continuousAt_snd.smul hb)
  simpa using hc'.tendsto

private theorem arc_jet_add {c w : ℝ → V} {r : ℝ} (u : ℝ)
    (h1 : ContDiffAt ℝ 1 c r) (hw : ContDiffAt ℝ 1 w r) :
    arcJet (fun t => c t + u • w t) r = arcJet c r + u • arcJet w r := by
  refine Prod.ext rfl ?_
  exact (((h1.differentiableAt (by norm_num)).hasDerivAt).add
    ((hw.differentiableAt (by norm_num)).hasDerivAt.const_smul u)).deriv

include ht hc in
/-- A causal arc with nonchronological endpoints admits no endpoint-fixing
C¹ variation with strictly negative first energy variation everywhere. -/
theorem causal_arc_first_variation {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (ha : ∀ t ∈ Icc a b, A.FutureCausalAt γ t)
    (hn : ¬Relation.TransGen A.TimelikeStep (γ a) (γ b))
    {i : ι} (hi : MapsTo γ (Icc a b) (A.coord i).source)
    {w : ℝ → V} (hw : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 w t)
    (hwa : w a = 0) (hwb : w b = 0) :
    ∃ t ∈ Icc a b, 0 ≤ fderiv ℝ (chartEnergy (A.atlas.chart i))
      (arcJet (A.coord i ∘ γ) t) (arcJet w t) := by
  by_contra! hneg
  let e := A.coord i
  let c := e ∘ γ
  let g := A.atlas.chart i
  let d (u t : ℝ) := c t + u • w t
  have hnear : ∀ᶠ u in 𝓝 (0:ℝ), ∀ t ∈ Icc a b,
      t ∈ Icc a b → 0 < u → A.FutureTimelikeAt (e.symm ∘ d u) t := by
    apply arc_tube (P := fun z => z.1 ∈ Icc a b → 0 < z.2 → A.FutureTimelikeAt (e.symm ∘ d z.2) z.1)
    intro r hr
    obtain ⟨h1,_,hf⟩ := (ha r hr).2 i (hi hr)
    have h0 : (arcJet c r).1 ∈ e.target := e.map_source (hi hr)
    have hd : (arcJet c r).1 ∈ g.domain := A.coord_mem_domain (hi hr)
    have hdec := arc_decrease (chartEnergy_smooth (A.atlas.smooth_chart i) hd)
      (arcJet_continuousAt h1) (arcJet_continuousAt (hw r hr)) (hneg r hr)
    have hlim := arc_jet_tendsto h1 (hw r hr)
    filter_upwards [hdec,hlim (A.arc_jet_open hc (i := i) h0 hf)] with z hz hf'
    intro htz hu
    obtain ⟨hcz,hcau,_⟩ := (ha z.1 htz).2 i (hi htz)
    have hwz := hw z.1 htz
    have hdz : ContDiffAt ℝ 1 (d z.2) z.1 := hcz.add ((contDiffAt_const (c := z.2)).smul hwz)
    have he : arcJet (d z.2) z.1 = arcJet c z.1 + z.2 • arcJet w z.1 :=
      arc_jet_add z.2 hcz hwz
    change (arcJet c z.1 + z.2 • arcJet w z.1).1 ∈ e.target ∧
      (A.coframe i).IsFutureDirected (arcJet c z.1 + z.2 • arcJet w z.1).1
        (arcJet c z.1 + z.2 • arcJet w z.1).2 at hf'
    rw [← he] at hf'
    refine A.lift_timelike_jet ht (i := i) hdz hf'.1 ?_ hf'.2
    rw [he]
    exact (hz hu).trans_le (show chartEnergy g (arcJet c z.1) ≤ 0 from hcau)
  obtain ⟨u,hu,hpos⟩ := ((hnear.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).and
    eventually_mem_nhdsWithin).exists
  exact hn (.single ⟨e.symm ∘ d u,a,b,hab,
    by simp [d,c,hwa,e.left_inv (hi (left_mem_Icc.mpr hab.le))],
    by simp [d,c,hwb,e.left_inv (hi (right_mem_Icc.mpr hab.le))],fun t ht' => hu t ht' ht' hpos⟩)

end
end PseudoRiemannian.Penrose.SpacetimeAtlas
