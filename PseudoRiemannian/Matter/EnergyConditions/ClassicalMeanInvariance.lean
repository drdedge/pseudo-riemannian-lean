import PseudoRiemannian.Matter.EnergyConditions.ClassicalMeanCurvature
import PseudoRiemannian.Matter.EnergyConditions.PenroseTubeSmooth

/-! # Invariance of the mean curvature vector -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface

open Filter
open scoped Topology Matrix ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A : SpacetimeAtlas M ι}
  {S : Type*} [TopologicalSpace S] (L : A.EventSurface S)

private theorem patchTangent_smooth {p : B → V} {u : B} (hp : ContDiffAt ℝ 2 p u)
    (i : Fin 2) : DifferentiableAt ℝ (fun y => patchTangent p y i) u :=
  ((hp.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
    contDiffAt_const).differentiableAt (by norm_num)

theorem patchAcceleration_eq_patchDerivative (s : S) (i : Fin 2) :
    L.patchAcceleration s i = patchDerivative (A.atlas.chart (L.index s))
      (L.param s) (fun y => patchTangent (L.param s) y i) (L.patch s s) i := by
  let F := L.patchVariation s
  let u := L.patch s s
  let k := fun y => patchTangent (L.param s) y i
  have hp := L.param_smooth (L.centre s)
  have hk := patchTangent_smooth hp i
  have ht : (fun y μ => F.tangent i μ y) =ᶠ[𝓝 u] k := by
    filter_upwards [hp.eventually (by norm_num)] with y hy
    funext μ
    change fderiv ℝ (fun z => L.param s z μ) y (Pi.single i 1) =
      fderiv ℝ (L.param s) y (Pi.single i 1) μ
    rw [fderiv_pi (differentiableAt_pi.mp (hy.differentiableAt (by norm_num)))]
    rfl
  have he (μ : Fin 4) : F.tangent i μ u = k u μ := congrFun ht.eq_of_nhds μ
  ext ρ
  have hρ : F.tangent i ρ =ᶠ[𝓝 u] fun y => k y ρ :=
    ht.mono fun _ hy => congrFun hy ρ
  change partialDeriv i (F.tangent i ρ) u +
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        F.ambient.christoffel ρ μ ν (F.point u) * F.tangent i μ u * F.tangent i ν u =
    fderiv ℝ k u (Pi.single i 1) ρ +
      ∑ μ : Fin 4, k u μ * ∑ ν : Fin 4, F.ambient.christoffel ρ μ ν (F.point u) * k u ν
  rw [partialDeriv_congr_of_eventuallyEq i hρ, fderiv_pi (differentiableAt_pi.mp hk)]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun μ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [he, he]
  ring

private theorem patchTangent_changeChart {g g' : MetricField 4} (φ : ChartTransition g g')
    {p q : B → V} {u : B} (hx : p u ∈ φ.overlap) (hp : ContDiffAt ℝ 2 p u)
    (hc : q =ᶠ[𝓝 u] φ.toFun ∘ p) (i : Fin 2) :
    (fun y => patchTangent q y i) =ᶠ[𝓝 u]
      fun y => jacobian φ.toFun (p y) *ᵥ patchTangent p y i := by
  filter_upwards [hp.eventually (by norm_num), eventually_eventually_nhds.mpr hc,
    hp.continuousAt (φ.isOpen_overlap.mem_nhds hx)] with y hy he hxy
  have hd := (φ.smooth.contDiffAt (φ.isOpen_overlap.mem_nhds hxy)).differentiableAt
    (by norm_num)
  change q =ᶠ[𝓝 y] φ.toFun ∘ p at he
  unfold patchTangent
  rw [he.fderiv_eq, fderiv_comp y hd (hy.differentiableAt (by norm_num)),
    tube_jacobian hd, LinearMap.toMatrix'_mulVec]
  rfl

variable {N : Type*} [TopologicalSpace N] {κ : Type*} {C : SpacetimeAtlas N κ}
  {T : Type*} [TopologicalSpace T] (K : C.EventSurface T)

/-- On a fixed surface parametrization the mean curvature vector transforms
by the Jacobian of the ambient chart transition. Only the parametrization
germ at the common parameter value has to agree. -/
theorem meanCurvatureVector_changeChart (s : S) (t : T)
    (φ : ChartTransition (A.atlas.chart (L.index s)) (C.atlas.chart (K.index t)))
    (hx : L.point s ∈ φ.overlap) (hu : K.patch t t = L.patch s s)
    (hc : K.param t =ᶠ[𝓝 (L.patch s s)] φ.toFun ∘ L.param s) :
    K.meanCurvatureVector t = jacobian φ.toFun (L.point s) *ᵥ L.meanCurvatureVector s := by
  let u := L.patch s s
  let J := jacobian φ.toFun (L.point s)
  have hx' : L.param s u ∈ φ.overlap := by
    rw [L.param_apply (L.centre s)]
    exact hx
  have hp := L.param_smooth (L.centre s)
  have hq := K.param_smooth (K.centre t)
  rw [hu] at hq
  have hpu : L.param s u = L.point s := L.param_apply (L.centre s)
  have hqu : K.param t u = K.point t := by
    rw [show u = K.patch t t from hu.symm]
    exact K.param_apply (K.centre t)
  have hy : K.point t = φ.toFun (L.point s) :=
    hqu.symm.trans (hc.eq_of_nhds.trans (congrArg φ.toFun hpu))
  have ht (i : Fin 2) : K.tangent t t i = J *ᵥ L.tangent s s i := by
    change patchTangent (K.param t) (K.patch t t) i =
      J *ᵥ patchTangent (L.param s) u i
    rw [hu]
    exact (patchTangent_changeChart φ hx' hp hc i).eq_of_nhds.trans
      (congrArg (fun x => jacobian φ.toFun x *ᵥ patchTangent (L.param s) u i) hpu)
  have ha (i : Fin 2) : K.patchAcceleration t i = J *ᵥ L.patchAcceleration s i := by
    rw [K.patchAcceleration_eq_patchDerivative, L.patchAcceleration_eq_patchDerivative, hu]
    have h := patchDerivative_changeChart φ
      (fun a b => (C.atlas.smooth_chart (K.index t) a b).of_le (by norm_num))
      hx' (hp.differentiableAt (by norm_num)) (patchTangent_smooth hp i)
      (hq.differentiableAt (by norm_num)) (patchTangent_smooth hq i) hc
      (patchTangent_changeChart φ hx' hp hc i) i
    rw [hpu] at h
    exact h
  have hi (a b : V) : (C.atlas.chart (K.index t)).inner (K.point t) (J *ᵥ a) (J *ᵥ b) =
      (A.atlas.chart (L.index s)).inner (L.point s) a b := by
    rw [hy]
    exact SplitAtlas.inner_mulVec_transition φ hx a b
  change K.meanCurvatureVector t = J *ᵥ L.meanCurvatureVector s
  unfold meanCurvatureVector
  simp only [Fin.sum_univ_two, ha, ht]
  rw [← Matrix.mulVec_add J, hi, hi]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul]

theorem meanCurvatureVector_congr (s : S) (t : T)
    (hg : A.atlas.chart (L.index s) = C.atlas.chart (K.index t))
    (hu : L.patch s s = K.patch t t) (hp : L.param s = K.param t) :
    L.meanCurvatureVector s = K.meanCurvatureVector t := by
  have hx : L.point s = K.point t := by
    change A.coord (L.index s) (L.embed s) = C.coord (K.index t) (K.embed t)
    rw [← L.param_apply (L.centre s), ← K.param_apply (K.centre t), hp, hu]
  have ht (i : Fin 2) : L.tangent s s i = K.tangent t t i := by
    change patchTangent (L.param s) (L.patch s s) i = patchTangent (K.param t) (K.patch t t) i
    rw [hp, hu]
  have ha (i : Fin 2) : L.patchAcceleration s i = K.patchAcceleration t i := by
    rw [L.patchAcceleration_eq_patchDerivative, K.patchAcceleration_eq_patchDerivative, hp, hu, hg]
  simp only [meanCurvatureVector, ht, ha, hg, hx]

end PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface

namespace PseudoRiemannian.Penrose.SpacetimeAtlas.EmbeddedSpacelikeSurface

local notation "B" => (Fin 2 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A C : SpacetimeAtlas M ι}
  {S : Type*} [TopologicalSpace S] (L : A.EmbeddedSpacelikeSurface S)
  (K : C.EmbeddedSpacelikeSurface S)

private theorem choose_congr {α : Type*} {p q : α → Prop} {h : ∃ x, p x}
    {k : ∃ x, q x} (he : p = q) : h.choose = k.choose := by
  subst q
  rfl

private theorem frameChange_congr (s : S) (hi : L.induced s = K.induced s) :
    L.frameChange s = K.frameChange s := by
  unfold frameChange
  apply choose_congr
  rw [hi]

theorem toEventSurface_meanCurvatureVector_congr (s : S)
    (hg : A.atlas.chart (L.index s) = C.atlas.chart (K.index s))
    (hx : L.point s = K.point s) (hu : L.patch s s = K.patch s s) (hp : L.param s = K.param s) :
    L.toEventSurface.meanCurvatureVector s = K.toEventSurface.meanCurvatureVector s := by
  have hi : L.induced s = K.induced s := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    change (A.atlas.chart (L.index s)).inner (L.point s)
      (fderiv ℝ (L.param s) (L.patch s s) x) (fderiv ℝ (L.param s) (L.patch s s) y) =
      (C.atlas.chart (K.index s)).inner (K.point s)
      (fderiv ℝ (K.param s) (K.patch s s) x) (fderiv ℝ (K.param s) (K.patch s s) y)
    rw [hg, hx, hp, hu]
  have hf := L.frameChange_congr K s hi
  apply L.toEventSurface.meanCurvatureVector_congr K.toEventSurface s s hg
  · apply (L.frameChange s).injective
    rw [L.frameChange_centre, hf, K.frameChange_centre, hu]
  · rw [L.toEventSurface_param, K.toEventSurface_param, hp, hf]

end PseudoRiemannian.Penrose.SpacetimeAtlas.EmbeddedSpacelikeSurface

namespace PseudoRiemannian.Penrose.C4Metric

open scoped Manifold ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "Iₘ" => 𝓘(ℝ, V)
local notation "Iₛ" => 𝓘(ℝ, B)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold Iₘ ∞ M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace B S] [IsManifold Iₛ 3 S]
  (g : C4Metric M) (hg : LorentzSignature g.form) (W W' : g.TimeOrientation)
  (embed : S → M) (he : Topology.IsEmbedding embed) (hr : ContMDiff Iₛ Iₘ 3 embed)
  (hpos : g.Spacelike embed)

/-- Changing the observer, even reversing the time orientation, does not
affect the mean curvature vector. -/
theorem embeddedMeanCurvature_changeTimeOrientation (s : S) :
    g.embeddedMeanCurvature hg W embed he hr hpos s =
      g.embeddedMeanCurvature hg W' embed he hr hpos s := by
  let L := g.embeddedSurface hg W embed he hr hpos
  let K := g.embeddedSurface hg W' embed he hr hpos
  have hi : L.index s = K.index s := rfl
  have hp : L.patch s = K.patch s := rfl
  let A := g.canonicalSpacetimeAtlas hg W
  have hm : A.atlas.chart (L.index s) =
      (g.canonicalSpacetimeAtlas hg W').atlas.chart (K.index s) := by
    rw [hi]
    rfl
  have hx : L.point s = K.point s := by
    change chartAt V (L.index s) (embed s) = chartAt V (K.index s) (embed s)
    rw [hi]
  have hparam : L.param s = K.param s := by
    change chartAt V (L.index s) ∘ embed ∘ (L.patch s).symm =
      chartAt V (K.index s) ∘ embed ∘ (K.patch s).symm
    rw [hi, hp]
  have hv : g.embeddedVector hg W embed he hr hpos s =
      g.embeddedVector hg W' embed he hr hpos s := by
    ext v
    change coordinateLift (chartAt V (L.index s)) (chartAt V (L.index s) (embed s)) v =
      coordinateLift (chartAt V (K.index s)) (chartAt V (K.index s) (embed s)) v
    rw [hi]
  unfold embeddedMeanCurvature
  rw [hv]
  exact congrArg (g.embeddedVector hg W' embed he hr hpos s)
    (L.toEventSurface_meanCurvatureVector_congr K s hm hx (congrArg (fun p : OpenPartialHomeomorph S B => p s) hp) hparam)

end PseudoRiemannian.Penrose.C4Metric
