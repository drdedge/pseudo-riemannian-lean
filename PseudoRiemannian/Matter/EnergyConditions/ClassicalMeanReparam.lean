import PseudoRiemannian.Matter.EnergyConditions.ClassicalMeanInvariance
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextBundleLocal

/-! # Mean curvature under changes of surface parameters

The parameter map is only required to be continuous at the centre.
The regular, orthonormalized patches have local left inverses, which
recover both differentiability and invertibility of the differential.
Testing on extensions of normal vectors then reduces the assertion to
invariance of the scalar expansion.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface

open Filter
open scoped Topology ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A : SpacetimeAtlas M ι}
  {S : Type*} [TopologicalSpace S] (L : A.EventSurface S)

private theorem trace_term_normal (s : S) {k : B → V}
    (hk : DifferentiableAt ℝ k (L.patch s s))
    (hn : ∀ᶠ y in 𝓝 (L.patch s s), ∀ i, (A.atlas.chart (L.index s)).inner
      (L.param s y) (k y) (patchTangent (L.param s) y i) = 0) (i : Fin 2) :
    let g := A.atlas.chart (L.index s)
    let u := L.patch s s
    g.inner (L.param s u) (patchDerivative g (L.param s) k u i) (patchTangent (L.param s) u i) =
      -g.inner (L.point s) (L.patchAcceleration s i) (k u) := by
  let F := L.patchVariation s
  let u := L.patch s s
  let E := fun y ρ => F.tangent i ρ y
  have hu : u ∈ F.domain := (L.patch s).map_source (L.centre s)
  have hg : F.ambient.IsSmooth 1 := fun j l =>
    (A.atlas.smooth_chart (L.index s) j l).of_le (by norm_num)
  have hF : F.Regular 2 := contDiffOn_pi.mp (L.regular s)
  have hE : E =ᶠ[𝓝 u] fun y => patchTangent (L.param s) y i := by
    filter_upwards [(L.param_smooth (L.centre s)).eventually (by norm_num)] with y hy
    funext μ
    change fderiv ℝ (fun z => L.param s z μ) y (Pi.single i 1) =
      fderiv ℝ (L.param s) y (Pi.single i 1) μ
    rw [fderiv_pi (differentiableAt_pi.mp (hy.differentiableAt (by norm_num)))]
    rfl
  have he : (fun y => F.ambient.inner (F.point y) (k y) (E y)) =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [hE, hn] with y hy hz
    rw [hy]
    exact hz i
  have hc := F.metric_compatibility hu hg (hF.of_le (by norm_num)) (U := k)
    (differentiableAt_pi.mp hk) (F.differentiableAt_tangent hu le_rfl hF i) i
  have hp : F.point u = L.point s := L.param_apply (L.centre s)
  have hx : F.point u ∈ F.ambient.domain := F.maps hu
  have ht (μ : Fin 4) : F.tangent i μ u = patchTangent (L.param s) u i μ :=
    congrFun hE.eq_of_nhds μ
  have hD : (fun ρ => F.along k i ρ u) = patchDerivative F.ambient (L.param s) k u i := by
    ext ρ
    simp only [Variation.along, patchDerivative, ht, Finset.mul_sum]
    rw [fderiv_pi (differentiableAt_pi.mp hk)]
    refine congrArg (_ + ·) ?_
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    change F.ambient.christoffel ρ μ ν (L.param s u) * _ * _ = _
    ring
  change partialDeriv i (fun y => F.ambient.inner (F.point y) (k y) (E y)) u =
    F.ambient.inner (F.point u) (fun ρ => F.along k i ρ u) (E u) +
    F.ambient.inner (F.point u) (k u) (L.patchAcceleration s i) at hc
  rw [partialDeriv_congr_of_eventuallyEq i he, hD, hE.eq_of_nhds,
    F.ambient.inner_symm hx (k u)] at hc
  have hz : partialDeriv i (fun _ : B => (0 : ℝ)) u = 0 := by simp [partialDeriv]
  rw [hz, hp] at hc
  dsimp only
  rw [show L.param s (L.patch s s) = L.point s from hp]
  exact eq_neg_of_add_eq_zero_left hc.symm

/-- The trace of the derivative of any differentiable normal germ is
minus the pairing with the mean curvature vector at its centre. -/
theorem patchExpansion_eq_neg_inner_meanCurvatureVector (s : S) {k : B → V}
    (hk : DifferentiableAt ℝ k (L.patch s s))
    (hn : ∀ᶠ y in 𝓝 (L.patch s s), ∀ i, (A.atlas.chart (L.index s)).inner
      (L.param s y) (k y) (patchTangent (L.param s) y i) = 0) :
    patchExpansion (A.atlas.chart (L.index s)) (L.param s) k (L.patch s s) =
      -(A.atlas.chart (L.index s)).inner (L.point s) (L.meanCurvatureVector s)
        (k (L.patch s s)) := by
  have h := hn.self_of_nhds
  rw [L.param_apply (L.centre s)] at h
  rw [← L.expansionIn_eq_neg_inner_meanCurvatureVector s _ h,
    patchExpansion_eq_trace _ _ _ (L.param_ortho s)]
  simp only [L.trace_term_normal s hk hn, Finset.sum_neg_distrib, expansionIn]

private theorem add_left (g : MetricField 4) (x a b c : V) :
    g.inner x (a + b) c = g.inner x a c + g.inner x b c :=
  g.inner_add_left x a b c

private theorem add_right (g : MetricField 4) (x a b c : V) :
    g.inner x a (b + c) = g.inner x a b + g.inner x a c :=
  g.inner_add_right x a b c

private theorem smul_left (g : MetricField 4) (x : V) (r : ℝ) (a b : V) :
    g.inner x (r • a) b = r * g.inner x a b :=
  g.inner_smul_left x r a b

private theorem smul_right (g : MetricField 4) (x : V) (r : ℝ) (a b : V) :
    g.inner x a (r • b) = r * g.inner x a b :=
  g.inner_smul_right x r a b

private noncomputable def projectNormal (g : MetricField 4) (x : V) (E : Fin 2 → V) (v : V) :=
  v + ∑ i, (-g.inner x v (E i)) • E i

private theorem projectNormal_normal (g : MetricField 4) (x : V) (E : Fin 2 → V)
    (hE : ∀ i j, g.inner x (E i) (E j) = if i = j then 1 else 0) (v : V) (j : Fin 2) :
    g.inner x (projectNormal g x E v) (E j) = 0 := by
  simp only [projectNormal, Fin.sum_univ_two, add_left,
    smul_left, hE]
  fin_cases j <;> norm_num

private theorem extend_normal {g : MetricField 4} {p : B → V} {u : B}
    (hg : g.IsSmooth 1) (hp : ContDiffAt ℝ 2 p u) (hx : p u ∈ g.domain)
    (hO : ∀ i j, g.inner (p u) (patchTangent p u i) (patchTangent p u j) =
      if i = j then 1 else 0)
    (v : V) (hv : ∀ i, g.inner (p u) v (patchTangent p u i) = 0) :
    ∃ k : B → V, DifferentiableAt ℝ k u ∧ k u = v ∧
      ∀ᶠ y in 𝓝 u, ∀ i, g.inner (p y) (k y) (patchTangent p y i) = 0 := by
  let D := fun i y => patchTangent p y i
  have hD (i : Fin 2) : ContDiffAt ℝ 1 (D i) u :=
    (hp.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const
  have hp' := hp.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  obtain ⟨E, hE, h⟩ := NormalizedNull.locally_orthonormal_screen hg hp' hx hD hO
  let k := fun y => projectNormal g (p y) (fun i => E i y) v
  have hi (i : Fin 2) : ContDiffAt ℝ 1 (fun y => g.inner (p y) v (E i y)) u := by
    unfold MetricField.inner
    exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
      ((((hg a b).contDiffAt (g.isOpen_domain.mem_nhds hx)).comp u hp').mul
        contDiffAt_const).mul (contDiffAt_pi.mp (hE i) b)
  have hk : ContDiffAt ℝ 1 k u := by
    simp only [k, projectNormal, Fin.sum_univ_two]
    exact contDiffAt_const.add (((hi 0).neg.smul (hE 0)).add ((hi 1).neg.smul (hE 1)))
  refine ⟨k, hk.differentiableAt (by norm_num), ?_, ?_⟩
  · have hv' := (h.self_of_nhds.2 v).mp hv
    simp [k, projectNormal, hv']
  · filter_upwards [h] with y hy
    exact (hy.2 (k y)).mpr (projectNormal_normal g _ _ hy.1 v)

private theorem normal_apply {g : MetricField 4} {x v : V} {D : B →L[ℝ] V}
    (h : ∀ i, g.inner x v (D (Pi.single i 1)) = 0) (w : B) :
    g.inner x v (D w) = 0 := by
  have hw : w = w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 := by
    ext i
    fin_cases i <;> simp
  rw [hw, map_add, map_smul, map_smul, add_right, smul_right,
    smul_right, h, h, mul_zero, mul_zero, add_zero]

private theorem normal_ext {g : MetricField 4} (e : OrthonormalCoframe 3 g (-1))
    {x : V} (hx : x ∈ g.domain) {E : Fin 2 → V}
    (hE : ∀ i j, g.inner x (E i) (E j) = if i = j then 1 else 0)
    {a b : V} (ha : ∀ i, g.inner x a (E i) = 0) (hb : ∀ i, g.inner x b (E i) = 0)
    (h : ∀ z, (∀ i, g.inner x z (E i) = 0) → g.inner x a z = g.inner x b z) :
    a = b := by
  have he (v : V) := h _ (projectNormal_normal g x E hE v)
  simp only [projectNormal, Fin.sum_univ_two, add_right,
    smul_right, ha, hb, mul_zero, add_zero] at he
  have hd (v : V) : g.inner x (a - b) v = 0 := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ b, add_left, smul_left, he]
    ring
  by_contra hne
  have hn : g.IsNull x (a - b) := hd _
  apply SplitAtlas.null_time_ne_zero e hx hn (sub_ne_zero.mpr hne)
  exact neg_eq_zero.mp ((e.inner_frame_zero hx _).symm.trans
    ((g.inner_symm hx _ _).trans (hd _)))

variable {N : Type*} [TopologicalSpace N] {κ : Type*} {C : SpacetimeAtlas N κ}
  {T : Type*} [TopologicalSpace T] (K : C.EventSurface T)

/-- A continuous change of parameters between two regular patches
is automatically smooth through order two at the centre and has
invertible differential there. -/
theorem paramChange_regular (s : S) (t : T) {r : B → B}
    (hr : ContinuousAt r (L.patch s s)) (hv : r (L.patch s s) = K.patch t t)
    (he : L.param s =ᶠ[𝓝 (L.patch s s)] K.param t ∘ r) :
    ContDiffAt ℝ 2 r (L.patch s s) ∧ Function.Bijective (fderiv ℝ r (L.patch s s)) := by
  have ht := hr.tendsto
  rw [hv] at ht
  have hx : L.param s (L.patch s s) = K.param t (K.patch t t) := by
    rw [he.eq_of_nhds, Function.comp_apply, hv]
  obtain ⟨f, hf, hfl⟩ := K.param_recovery t
  rw [← hx] at hf
  have hd : ContDiffAt ℝ 2 r (L.patch s s) := by
    apply (hf.comp _ (L.param_smooth (L.centre s))).congr_of_eventuallyEq
    filter_upwards [he, hfl.comp_tendsto ht] with y hy hz
    rw [Function.comp_apply, hy]
    exact hz.symm
  obtain ⟨q, hq, hql⟩ := L.param_recovery s
  rw [hx] at hq
  have hd' := (hq.comp _ (K.param_smooth (K.centre t))).differentiableAt (by norm_num)
  rw [← hv] at hd'
  have hinv : (q ∘ K.param t) ∘ r =ᶠ[𝓝 (L.patch s s)] id := by
    filter_upwards [he, hql] with y hy hz
    exact (congrArg q hy.symm).trans hz
  have hl := hd'.hasFDerivAt.comp _ (hd.differentiableAt (by norm_num)).hasFDerivAt
  have hlin := hl.unique ((hasFDerivAt_id _).congr_of_eventuallyEq hinv)
  have hi : Function.Injective (fderiv ℝ r (L.patch s s)) := by
    intro v w hw
    have hm := congrArg (fderiv ℝ (q ∘ K.param t) (r (L.patch s s))) hw
    exact (DFunLike.congr_fun hlin v).symm.trans (hm.trans (DFunLike.congr_fun hlin w))
  exact ⟨hd, hi, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ r (L.patch s s)).toLinearMap)).mp hi⟩

private theorem normal_pullback {g : MetricField 4} {p q k : B → V} {u v : B} {r : B → B}
    (hr : ContDiffAt ℝ 2 r u) (hv : r u = v) (hq : ContDiffAt ℝ 2 q v)
    (he : p =ᶠ[𝓝 u] q ∘ r)
    (hn : ∀ᶠ y in 𝓝 v, ∀ i, g.inner (q y) (k y) (patchTangent q y i) = 0) :
    ∀ᶠ y in 𝓝 u, ∀ i, g.inner (p y) ((k ∘ r) y) (patchTangent p y i) = 0 := by
  subst v
  have ht := hr.continuousAt.tendsto
  filter_upwards [hr.eventually (by norm_num), ht.eventually (hq.eventually (by norm_num)),
    eventually_eventually_nhds.mpr he, ht.eventually hn] with y hy hq' he' hn' i
  change p =ᶠ[𝓝 y] q ∘ r at he'
  unfold patchTangent
  rw [he'.eq_of_nhds, he'.fderiv_eq, fderiv_comp y (hq'.differentiableAt (by norm_num))
    (hy.differentiableAt (by norm_num)), ContinuousLinearMap.comp_apply]
  exact normal_apply (D := fderiv ℝ q (r y)) hn' _

/-- The mean curvature vector is unchanged by a local change of surface
parameters in a common ambient metric chart. The two centres may use
different parameter values and need not belong to the same surface type.
Neither an orientation choice nor a prescribed derivative is required. -/
theorem meanCurvatureVector_reparam (s : S) (t : T) {r : B → B}
    (hg : A.atlas.chart (L.index s) = C.atlas.chart (K.index t))
    (hr : ContinuousAt r (L.patch s s)) (hv : r (L.patch s s) = K.patch t t)
    (he : L.param s =ᶠ[𝓝 (L.patch s s)] K.param t ∘ r) :
    L.meanCurvatureVector s = K.meanCurvatureVector t := by
  obtain ⟨hd, hb⟩ := L.paramChange_regular K s t hr hv he
  let g := C.atlas.chart (K.index t)
  let p := L.param s
  let q := K.param t
  let u := L.patch s s
  let v := K.patch t t
  have hp : p u = L.point s := L.param_apply (L.centre s)
  have hq : q v = K.point t := K.param_apply (K.centre t)
  have hx : L.point s = K.point t := by
    rw [← hp, ← hq, show p u = q (r u) from he.eq_of_nhds, hv]
  have hx' : K.point t ∈ g.domain := C.coord_mem_domain (K.inside t (K.centre t))
  have hq' := K.param_smooth (K.centre t)
  have hD : fderiv ℝ p u = (fderiv ℝ q v).comp (fderiv ℝ r u) := by
    rw [← hv] at hq'
    rw [show fderiv ℝ p u = _ from he.fderiv_eq, fderiv_comp u
      (hq'.differentiableAt (by norm_num)) (hd.differentiableAt (by norm_num)), hv]
  have ha (i : Fin 2) : g.inner (K.point t) (L.meanCurvatureVector s) (K.tangent t t i) = 0 := by
    have hn := L.meanCurvatureVector_normal s
    rw [hg, hx] at hn
    obtain ⟨w, hw⟩ := hb.2 (Pi.single i 1)
    have hz := normal_apply (D := fderiv ℝ p u) hn w
    rw [hD, ContinuousLinearMap.comp_apply, hw] at hz
    exact hz
  refine normal_ext (C.coframe (K.index t)) hx' (K.orthonormal t) ha
    (K.meanCurvatureVector_normal t) ?_
  intro z hz
  have hgs : g.IsSmooth 1 := fun i j => (C.atlas.smooth_chart (K.index t) i j).of_le (by norm_num)
  have hdom : q v ∈ g.domain := hq.symm ▸ hx'
  have hz' : ∀ i, g.inner (q v) z (patchTangent q v i) = 0 := by
    rw [hq]
    exact hz
  obtain ⟨k, hk, hkz, hn⟩ := extend_normal hgs hq' hdom (K.param_ortho t) z hz'
  have hn' := normal_pullback hd hv hq' he hn
  have hk' := hk
  rw [← hv] at hk'
  have hk'' := hk'.comp _ (hd.differentiableAt (by norm_num))
  have hL := L.patchExpansion_eq_neg_inner_meanCurvatureVector s hk''
  rw [hg, hx, Function.comp_apply, hv, hkz] at hL
  have hK := K.patchExpansion_eq_neg_inner_meanCurvatureVector t hk hn
  rw [hkz] at hK
  have hdet : patchGramDet g p u ≠ 0 := by
    have hO := L.param_ortho s
    rw [hg] at hO
    simp [patchGramDet, g, p, u, hO]
  have htr := patchExpansion_reparam (hd.differentiableAt (by norm_num)) hv
    (hq'.differentiableAt (by norm_num)) hk he (EventuallyEq.refl _ _) hdet (K.param_ortho t)
  exact neg_inj.mp ((hL hn').symm.trans (htr.trans hK))

end PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface

namespace PseudoRiemannian.Penrose.SpacetimeAtlas.EmbeddedSpacelikeSurface

open Filter
open scoped Topology

local notation "B" => (Fin 2 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A : SpacetimeAtlas M ι}
  {S : Type*} [TopologicalSpace S] (L : A.EmbeddedSpacelikeSurface S)
  {N : Type*} [TopologicalSpace N] {κ : Type*} {C : SpacetimeAtlas N κ}
  {T : Type*} [TopologicalSpace T] (K : C.EmbeddedSpacelikeSurface T)

/-- Changes in the original, possibly non-orthonormal surface parameters
do not affect the mean curvature vector after orthonormalization. -/
theorem toEventSurface_meanCurvatureVector_reparam (s : S) (t : T) {r : B → B}
    (hg : A.atlas.chart (L.index s) = C.atlas.chart (K.index t))
    (hr : ContinuousAt r (L.patch s s)) (hv : r (L.patch s s) = K.patch t t)
    (he : L.param s =ᶠ[𝓝 (L.patch s s)] K.param t ∘ r) :
    L.toEventSurface.meanCurvatureVector s = K.toEventSurface.meanCurvatureVector t := by
  let r' := (K.frameChange t).symm ∘ r ∘ L.frameChange s
  have ht := (L.frameChange s).continuous.continuousAt (x := L.toEventSurface.patch s s)
  have hu := ht.tendsto
  rw [L.frameChange_centre] at hu
  apply L.toEventSurface.meanCurvatureVector_reparam K.toEventSurface s t (r := r') hg
  · have hr' := hr
    rw [← L.frameChange_centre s] at hr'
    exact (K.frameChange t).symm.continuous.continuousAt.comp (hr'.comp ht)
  · apply (K.frameChange t).injective
    simp only [r', Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply,
      L.frameChange_centre, K.frameChange_centre, hv]
  · rw [L.toEventSurface_param, K.toEventSurface_param]
    filter_upwards [he.comp_tendsto hu] with y hy
    simpa only [r', Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using hy

end PseudoRiemannian.Penrose.SpacetimeAtlas.EmbeddedSpacelikeSurface

namespace PseudoRiemannian.Penrose.C4Metric

open Filter
open scoped Topology Manifold ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "Iₘ" => 𝓘(ℝ, V)
local notation "Iₛ" => 𝓘(ℝ, B)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold Iₘ ∞ M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace B S] [IsManifold Iₛ 3 S]
  {T : Type*} [TopologicalSpace T] [ChartedSpace B T] [IsManifold Iₛ 3 T]
  (g : C4Metric M) (hg : LorentzSignature g.form) (W : g.TimeOrientation)
  (a : S → M) (ha : Topology.IsEmbedding a) (hda : ContMDiff Iₛ Iₘ 3 a) (hpa : g.Spacelike a)
  (b : T → M) (hb : Topology.IsEmbedding b) (hdb : ContMDiff Iₛ Iₘ 3 b) (hpb : g.Spacelike b)

private theorem choose_of_iff {α : Type*} {p q : α → Prop} {h : ∃ x, p x} {k : ∃ x, q x}
    (he : ∀ i, p i ↔ q i) : h.choose = k.choose := by
  have hp : p = q := funext fun i => propext (he i)
  subst q
  rfl

private noncomputable def commonChart (x : M) : M :=
  (show ∃ i, x ∈ (chartAt V i).source from ⟨x, mem_chart_source V x⟩).choose

/-- Every ambient chart through the event satisfies the pointwise
spacelike requirement. Thus the chosen index depends only on the event. -/
private theorem embeddedSurface_index_eq (s : S) :
    (g.embeddedSurface hg W a ha hda hpa).index s = commonChart (a s) := by
  unfold embeddedSurface SpacetimeAtlas.EmbeddedSpacelikeSurface.ofManifold commonChart
  dsimp only
  apply choose_of_iff
  intro i
  let e := chartAt V i
  have hc : e ∈ IsManifold.maximalAtlas Iₘ ∞ M := IsManifold.chart_mem_maximalAtlas _
  refine ⟨fun h => h.1, fun hs => ⟨hs, hc, ?_⟩⟩
  intro w hw
  let v : V := mfderiv Iₛ Iₘ (e ∘ a) s w
  have hd := (contMDiffAt_of_mem_maximalAtlas hc hs).mdifferentiableAt (by simp)
  have hl : coordinateLift e (e (a s)) v = mfderiv Iₛ Iₘ a s w := by
    unfold v
    rw [mfderiv_comp s hd (hda.contMDiffAt.mdifferentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply]
    exact coordinateLift_chart_mfderiv e hc hs _
  change 0 < (g.chart e hc).inner (e (a s)) v v
  erw [g.chart_inner, hl, e.left_inv hs]
  exact hpa s w hw

/-- The lifted vector at a common event is unchanged by a change of
surface parameters. Agreement of the embeddings is only required locally. -/
theorem embeddedMeanCurvature_reparam (s : S) (f : S → T)
    (hf : ContinuousAt f s) (he : a =ᶠ[𝓝 s] b ∘ f) :
    g.embeddedMeanCurvature hg W a ha hda hpa s =
      g.embeddedMeanCurvature hg W b hb hdb hpb (f s) := by
  let L := g.embeddedSurface hg W a ha hda hpa
  let K := g.embeddedSurface hg W b hb hdb hpb
  let t := f s
  let r := K.patch t ∘ f ∘ (L.patch s).symm
  have ht : Tendsto (L.patch s).symm (𝓝 (L.patch s s)) (𝓝 s) := by
    have h := ((L.patch s).symm.continuousAt ((L.patch s).map_source (L.centre s))).tendsto
    rwa [(L.patch s).left_inv (L.centre s)] at h
  have hv : r (L.patch s s) = K.patch t t := by
    simp only [r, Function.comp_apply, (L.patch s).left_inv (L.centre s), t]
  have hr : ContinuousAt r (L.patch s s) := by
    rw [ContinuousAt, hv]
    exact ((K.patch t).continuousAt (K.centre t)).tendsto.comp (hf.tendsto.comp ht)
  have hi : L.index s = K.index t := by
    exact (g.embeddedSurface_index_eq hg W a ha hda hpa s).trans
      ((congrArg commonChart (show a s = b t from he.eq_of_nhds)).trans
        (g.embeddedSurface_index_eq hg W b hb hdb hpb t).symm)
  have hp : L.param s =ᶠ[𝓝 (L.patch s s)] K.param t ∘ r := by
    filter_upwards [he.comp_tendsto ht, (hf.tendsto.comp ht).eventually
      ((K.patch t).open_source.eventually_mem (K.centre t))] with y hy hz
    change chartAt V (L.index s) (a ((L.patch s).symm y)) =
      chartAt V (K.index t) (b ((K.patch t).symm (K.patch t (f ((L.patch s).symm y)))))
    change f ((L.patch s).symm y) ∈ (K.patch t).source at hz
    rw [hi, (K.patch t).left_inv hz]
    exact congrArg (chartAt V (K.index t)) hy
  have hm := L.toEventSurface_meanCurvatureVector_reparam K s t (congrArg
    (g.canonicalSpacetimeAtlas hg W).atlas.chart hi) hr hv hp
  have hx : a s = b t := he.eq_of_nhds
  change coordinateLift (chartAt V (L.index s)) (chartAt V (L.index s) (a s))
      (L.toEventSurface.meanCurvatureVector s) =
    coordinateLift (chartAt V (K.index t)) (chartAt V (K.index t) (b t))
      (K.toEventSurface.meanCurvatureVector t)
  rw [hi, hx, hm]

/-- In particular, the mean curvature vector is a property of the image:
equal embedded surfaces agree at corresponding events without specifying
a map between their parameter manifolds. -/
theorem embeddedMeanCurvature_eq_of_range_eq (s : S) (t : T)
    (h : Set.range a = Set.range b) (hx : a s = b t) :
    g.embeddedMeanCurvature hg W a ha hda hpa s =
      g.embeddedMeanCurvature hg W b hb hdb hpb t := by
  have hs (y : S) : ∃ z, b z = a y := by
    change a y ∈ Set.range b
    rw [← h]
    exact Set.mem_range_self _
  choose f hf using hs
  have he : a = b ∘ f := funext fun y => (hf y).symm
  have hc : Continuous f := hb.isInducing.continuous_iff.mpr (he ▸ ha.continuous)
  have ht : f s = t := hb.injective ((hf s).trans hx)
  rw [← ht]
  exact g.embeddedMeanCurvature_reparam hg W a ha hda hpa b hb hdb hpb s f hc.continuousAt
    (Eventually.of_forall fun y => (hf y).symm)

end PseudoRiemannian.Penrose.C4Metric
