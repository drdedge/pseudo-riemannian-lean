import PseudoRiemannian.Matter.EnergyConditions.PenroseClassicalTheorem

/-!
# The incomplete null geodesic as a curve in the spacetime manifold

The null and time-orientation tests use the tangent velocity. The affine
geodesic equation holds in every smooth chart containing the event, by
transport through the chart transition. This gives the same extension
test as the one in the canonical spacetime atlas.
-/

namespace PseudoRiemannian.Penrose.C4Metric

open Set Filter Topology
open scoped Manifold ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "Iₘ" => 𝓘(ℝ, V)
local notation "Iₛ" => 𝓘(ℝ, B)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold Iₘ ∞ M]
  (g : C4Metric M) (hg : LorentzSignature g.form) (W : g.TimeOrientation)

/-- A C² curve with future null velocity satisfying the affine geodesic
equation in every smooth chart at the event. -/
def FutureNullGeodesicAt (γ : ℝ → M) (t : ℝ) : Prop :=
  ContMDiffAt 𝓘(ℝ, ℝ) Iₘ 2 γ t ∧
    let u := mfderiv 𝓘(ℝ, ℝ) Iₘ γ t (1 : ℝ)
    g.form (γ t) u u = 0 ∧ g.form (γ t) u (W.field (γ t)) < 0 ∧
    ∀ (e : OpenPartialHomeomorph M V) (he : e ∈ IsManifold.maximalAtlas Iₘ ∞ M),
      γ t ∈ e.source → (g.chart e he).IsGeodesicAt (e ∘ γ) t

omit [IsManifold Iₘ ∞ M] in
private theorem lift_curve_deriv {γ : ℝ → M} {t : ℝ} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) Iₘ 2 γ t)
    (e : OpenPartialHomeomorph M V) (he : e ∈ IsManifold.maximalAtlas Iₘ ∞ M)
    (hs : γ t ∈ e.source) :
    coordinateLift e (e (γ t)) (deriv (e ∘ γ) t) = mfderiv 𝓘(ℝ, ℝ) Iₘ γ t (1 : ℝ) := by
  have hd := (contMDiffAt_of_mem_maximalAtlas he hs).mdifferentiableAt (by simp)
  have hv : deriv (e ∘ γ) t = mfderiv 𝓘(ℝ, ℝ) Iₘ (e ∘ γ) t (1 : ℝ) := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [hv, mfderiv_comp t hd (hγ.mdifferentiableAt (by norm_num))]
  exact coordinateLift_chart_mfderiv e he hs _

/-- Transfer the affine geodesic equation at one parameter to any other
smooth chart containing the event. Only the germ in the first chart
needs a separate regularity proof. -/
theorem geodesicAt_change_chart {γ : ℝ → M} {t : ℝ} (hγ : ContinuousAt γ t)
    (e : OpenPartialHomeomorph M V) (he : e ∈ IsManifold.maximalAtlas Iₘ ∞ M)
    (hs : γ t ∈ e.source) (hc : ContDiffAt ℝ 2 (e ∘ γ) t)
    (hgeo : (g.chart e he).IsGeodesicAt (e ∘ γ) t)
    (f : OpenPartialHomeomorph M V) (hf : f ∈ IsManifold.maximalAtlas Iₘ ∞ M)
    (ht : γ t ∈ f.source) : (g.chart f hf).IsGeodesicAt (f ∘ γ) t := by
  let τ := g.transition e he f hf
  have ho : (e ∘ γ) t ∈ τ.overlap := by
    change e (γ t) ∈ (e.symm.trans f).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨e.map_source hs, by simpa only [mem_preimage, e.left_inv hs] using ht⟩
  have hd : f ∘ γ =ᶠ[𝓝 t] τ.toFun ∘ (e ∘ γ) := by
    filter_upwards [hγ (e.open_source.mem_nhds hs)] with r hr
    exact congrArg f (e.left_inv hr).symm
  exact τ.geodesicAt (MetricField.IsSmooth.of_le _ (g.chart_smooth f hf) (by decide))
    hc ho hd hgeo

private theorem null_velocity_iff {γ : ℝ → M} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) Iₘ 2 γ t) (i : M) (hi : γ t ∈ (chartAt V i).source) :
    let A := g.canonicalSpacetimeAtlas hg W
    let p := chartAt V i (γ t)
    let v := deriv (chartAt V i ∘ γ) t
    let u := mfderiv 𝓘(ℝ, ℝ) Iₘ γ t (1 : ℝ)
    (A.atlas.chart i).IsNull p v ∧ (A.coframe i).IsFutureDirected p v ↔
      g.form (γ t) u u = 0 ∧ g.form (γ t) u (W.field (γ t)) < 0 := by
  intro A p v u
  let e := chartAt V i
  have he : e ∈ IsManifold.maximalAtlas Iₘ ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hv : coordinateLift e (e (γ t)) v = u := lift_curve_deriv hγ e he hi
  refine and_congr ?_ ((g.toSpacetimeAtlas_future_iff (chartAt V)
    (fun j => IsManifold.chart_mem_maximalAtlas j) (fun j => ⟨j, mem_chart_source V j⟩)
    hg W i (e.map_source hi) v).trans ?_)
  · change (g.chart e he).inner (e (γ t)) v v = 0 ↔ _
    erw [g.chart_inner, hv, e.left_inv hi]
  · change g.form (e.symm (e (γ t))) (coordinateLift e (e (γ t)) v)
      (W.field (e.symm (e (γ t)))) < 0 ↔ _
    erw [hv, e.left_inv hi]

/-- The equivalence applies also to a proposed continuation at its endpoints. -/
theorem nullArc_iff_futureNullGeodesicAt (γ : ℝ → M) (a b : ℝ) :
    (g.canonicalSpacetimeAtlas hg W).NullArc γ a b ↔
      ∀ t ∈ Icc a b, g.FutureNullGeodesicAt W γ t := by
  constructor
  · intro h t ht
    obtain ⟨hcont, hcharts⟩ := h t ht
    obtain ⟨hc, hgeo, hv⟩ := hcharts (γ t) (mem_chart_source V _)
    have hγ : ContMDiffAt 𝓘(ℝ, ℝ) Iₘ 2 γ t :=
      contMDiffAt_iff_target.mpr ⟨hcont, hc.contMDiffAt⟩
    obtain ⟨hn, hf⟩ := (g.null_velocity_iff hg W hγ (γ t) (mem_chart_source V _)).mp hv
    exact ⟨hγ, hn, hf, g.geodesicAt_change_chart hcont (chartAt V (γ t))
      (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source V _) hc hgeo⟩
  · intro h t ht
    obtain ⟨hγ, hn, hf, hgeo⟩ := h t ht
    refine ⟨hγ.continuousAt, fun i hi => ?_⟩
    have he : chartAt V i ∈ IsManifold.maximalAtlas Iₘ ∞ M := IsManifold.chart_mem_maximalAtlas i
    have hc : ContMDiffAt Iₘ Iₘ 2 (chartAt V i) (γ t) :=
      (contMDiffAt_of_mem_maximalAtlas he hi).of_le (by simp)
    exact ⟨(hc.comp t hγ).contDiffAt, hgeo _ he hi, (g.null_velocity_iff hg W hγ i hi).mpr ⟨hn,hf⟩⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace B S] [IsManifold Iₛ 3 S]
  (embed : S → M) (he : Topology.IsEmbedding embed) (hr : ContMDiff Iₛ Iₘ 3 embed)
  (hpos : g.Spacelike embed)

/-- A future null normal with expansion θ generates an affine geodesic
on [0,T) which admits no extension through T, where 0 < T ≤ −2/θ. -/
def TangentNullIncompleteness : Prop :=
  ∃ (s : S) (u : TangentSpace Iₘ (embed s)), u ≠ 0 ∧
    g.form (embed s) u u = 0 ∧ g.form (embed s) u (W.field (embed s)) < 0 ∧
    (∀ w : TangentSpace Iₛ s, g.form (embed s) u (mfderiv Iₛ Iₘ embed s w) = 0) ∧
    ∃ θ : ℝ, θ = -g.form (embed s) (g.embeddedMeanCurvature hg W embed he hr hpos s) u ∧
      θ < 0 ∧ ∃ T ∈ Ioc 0 (-2 / θ), ∃ γ : ℝ → M,
        γ 0 = embed s ∧ mfderiv 𝓘(ℝ, ℝ) Iₘ γ 0 (1 : ℝ) = u ∧
        (∀ t ∈ Ico 0 T, g.FutureNullGeodesicAt W γ t) ∧
        ¬ ∃ η : ℝ → M, (∀ t ∈ Icc 0 T, g.FutureNullGeodesicAt W η t) ∧ EqOn η γ (Ico 0 T)

private theorem embeddedVector_deriv (s : S) (γ : ℝ → M) (hp : γ 0 = embed s)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) Iₘ 2 γ 0) :
    let i := (g.embeddedSurface hg W embed he hr hpos).index s
    g.embeddedVector hg W embed he hr hpos s (deriv (chartAt V i ∘ γ) 0) =
      mfderiv 𝓘(ℝ, ℝ) Iₘ γ 0 (1 : ℝ) := by
  intro i
  let L := g.embeddedSurface hg W embed he hr hpos
  let e := chartAt V i
  have hs : embed s ∈ e.source := L.inside s (L.centre s)
  have hs' : γ 0 ∈ e.source := hp.symm ▸ hs
  change coordinateLift e (e (embed s)) (deriv (e ∘ γ) 0) = _
  rw [← hp]
  exact lift_curve_deriv hγ e (IsManifold.chart_mem_maximalAtlas _) hs'

/-- The affine parameter, its bound and the initial normal are unchanged
when passing between the atlas and the manifold statements. -/
theorem boundedNullIncompleteness_iff_tangent :
    g.BoundedNullIncompleteness hg W embed he hr hpos ↔
      g.TangentNullIncompleteness hg W embed he hr hpos := by
  constructor
  · rintro ⟨s,u,hu,hn,hf,ho,θ,hθ,hneg,T,hT,v,hv,γ,hp,hd,hγ,hmax⟩
    have hcurve (t : ℝ) (ht : t ∈ Ico 0 T) : g.FutureNullGeodesicAt W γ t :=
      (g.nullArc_iff_futureNullGeodesicAt hg W γ 0 t).mp (hγ t ht) t ⟨ht.1, le_rfl⟩
    refine ⟨s,u,hu,hn,hf,ho,θ,hθ,hneg,T,hT,γ,hp,?_,hcurve,?_⟩
    · have h0 := g.embeddedVector_deriv hg W embed he hr hpos s γ hp
        (hcurve 0 ⟨le_rfl, hT.1⟩).1
      exact h0.symm.trans ((congrArg (g.embeddedVector hg W embed he hr hpos s) hd.deriv).trans hv)
    · rintro ⟨η,hη,heq⟩
      exact hmax ⟨η,(g.nullArc_iff_futureNullGeodesicAt hg W η 0 T).mpr hη,heq⟩
  · rintro ⟨s,u,hu,hn,hf,ho,θ,hθ,hneg,T,hT,γ,hp,hv,hγ,hmax⟩
    let L := g.embeddedSurface hg W embed he hr hpos
    let i := L.index s
    have hz : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT.1⟩
    have ha (t : ℝ) (ht : t ∈ Ico 0 T) : (g.canonicalSpacetimeAtlas hg W).NullArc γ 0 t :=
      (g.nullArc_iff_futureNullGeodesicAt hg W γ 0 t).mpr fun r hr' =>
        hγ r ⟨hr'.1, hr'.2.trans_lt ht.2⟩
    have hi : γ 0 ∈ (chartAt V i).source := hp.symm ▸
      (show embed s ∈ (chartAt V i).source from L.inside s (L.centre s))
    have hc := ((ha 0 hz 0 ⟨le_rfl, le_rfl⟩).2 i hi).1
    refine ⟨s,u,hu,hn,hf,ho,θ,hθ,hneg,T,hT,deriv (chartAt V i ∘ γ) 0,
      (g.embeddedVector_deriv hg W embed he hr hpos s γ hp (hγ 0 hz).1).trans hv,γ,hp,
      (hc.differentiableAt (by norm_num)).hasDerivAt,ha,?_⟩
    rintro ⟨η,hη,heq⟩
    exact hmax ⟨η,(g.nullArc_iff_futureNullGeodesicAt hg W η 0 T).mp hη,heq⟩

end PseudoRiemannian.Penrose.C4Metric
