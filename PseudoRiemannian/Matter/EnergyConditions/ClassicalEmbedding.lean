import PseudoRiemannian.Matter.EnergyConditions.ClassicalSpacetime
import PseudoRiemannian.Matter.EnergyConditions.ClassicalSurface

/-! # Spacelike embeddings for a tangent-bundle metric -/

namespace PseudoRiemannian.Penrose.C4Metric

open scoped Manifold ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "Iₘ" => 𝓘(ℝ, V)
local notation "Iₛ" => 𝓘(ℝ, B)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold Iₘ ∞ M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace B S] [IsManifold Iₛ 3 S]
  (g : C4Metric M) (hg : LorentzSignature g.form) (W : g.TimeOrientation)
  (embed : S → M) (he : Topology.IsEmbedding embed) (hr : ContMDiff Iₛ Iₘ 3 embed)

/-- Positive definiteness of the pullback of the spacetime metric. -/
def Spacelike : Prop :=
  ∀ (s : S) (w : TangentSpace Iₛ s), w ≠ 0 →
    0 < g.form (embed s) (mfderiv Iₛ Iₘ embed s w) (mfderiv Iₛ Iₘ embed s w)

omit [IsManifold Iₘ ∞ M] [IsManifold Iₛ 3 S] in
include hr in
private theorem lift_embed (e : OpenPartialHomeomorph M V)
    (hc : e ∈ IsManifold.maximalAtlas Iₘ ∞ M) (s : S) (hs : embed s ∈ e.source)
    (w : TangentSpace Iₛ s) :
    coordinateLift e (e (embed s)) (mfderiv Iₛ Iₘ (e ∘ embed) s w) =
      mfderiv Iₛ Iₘ embed s w := by
  have hd := (contMDiffAt_of_mem_maximalAtlas hc hs).mdifferentiableAt (by simp)
  rw [mfderiv_comp s hd (hr.contMDiffAt.mdifferentiableAt (by norm_num)),
    ContinuousLinearMap.comp_apply]
  exact coordinateLift_chart_mfderiv e hc hs _

variable (hpos : g.Spacelike embed)

/-- Represent a spacelike C³ embedding in the canonical spacetime atlas. -/
noncomputable def embeddedSurface :
    (g.canonicalSpacetimeAtlas hg W).EmbeddedSpacelikeSurface S := by
  refine SpacetimeAtlas.EmbeddedSpacelikeSurface.ofManifold embed he hr ?_
  intro s
  let e := chartAt V (embed s)
  have hc : e ∈ IsManifold.maximalAtlas Iₘ ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hs : embed s ∈ e.source := mem_chart_source V _
  refine ⟨embed s, hs, hc, ?_⟩
  intro w hw
  let v : V := mfderiv Iₛ Iₘ (e ∘ embed) s w
  change 0 < (g.chart e hc).inner (e (embed s)) v v
  erw [g.chart_inner, show coordinateLift e (e (embed s)) v = _ from
    lift_embed embed hr e hc s hs w, e.left_inv hs]
  exact hpos s w hw

@[simp] theorem embeddedSurface_embed :
    (g.embeddedSurface hg W embed he hr hpos).embed = embed := rfl

/-- Lift a vector in the selected patch to the tangent fibre of its event. -/
noncomputable def embeddedVector (s : S) : V ≃L[ℝ] TangentSpace Iₘ (embed s) :=
  let L := g.embeddedSurface hg W embed he hr hpos
  let e := chartAt V (L.index s)
  coordinateLiftEquiv e (IsManifold.chart_mem_maximalAtlas _)
    (e.map_source (show embed s ∈ e.source from L.inside s (L.centre s)))

theorem embeddedVector_inner (s : S) (v w : V) :
    let L := g.embeddedSurface hg W embed he hr hpos
    let A := g.canonicalSpacetimeAtlas hg W
    let F := g.embeddedVector hg W embed he hr hpos s
    (A.atlas.chart (L.index s)).inner (L.point s) v w = g.form (embed s) (F v) (F w) := by
  intro L A F
  let e := chartAt V (L.index s)
  have hs : embed s ∈ e.source := L.inside s (L.centre s)
  change (g.chart e (IsManifold.chart_mem_maximalAtlas _)).inner (e (embed s)) v w = _
  erw [g.chart_inner, e.left_inv hs]
  rfl

theorem embeddedVector_future (s : S) (v : V) :
    let L := g.embeddedSurface hg W embed he hr hpos
    let A := g.canonicalSpacetimeAtlas hg W
    (A.coframe (L.index s)).IsFutureDirected (L.point s) v ↔
      g.form (embed s) (g.embeddedVector hg W embed he hr hpos s v) (W.field (embed s)) < 0 := by
  intro L A
  let e := chartAt V (L.index s)
  have hs : embed s ∈ e.source := L.inside s (L.centre s)
  refine Iff.trans (g.toSpacetimeAtlas_future_iff (chartAt V)
    (fun p => IsManifold.chart_mem_maximalAtlas p) (fun p => ⟨p, mem_chart_source V p⟩)
    hg W (L.index s) (e.map_source hs) v) ?_
  change g.form (e.symm (e (embed s))) (coordinateLift e (e (embed s)) v)
    (W.field (e.symm (e (embed s)))) < 0 ↔ _
  erw [e.left_inv hs]
  rfl

/-- A chart vector is normal to the orthonormalized patch exactly when its
lift annihilates the image of the differential of the original embedding. -/
theorem embeddedSurface_normal_iff (s : S) (v : V) :
    let L := g.embeddedSurface hg W embed he hr hpos
    let A := g.canonicalSpacetimeAtlas hg W
    (∀ i, (A.atlas.chart (L.index s)).inner (L.point s) v (L.toEventSurface.tangent s s i) = 0) ↔
      ∀ w : TangentSpace Iₛ s, g.form (embed s)
        (g.embeddedVector hg W embed he hr hpos s v) (mfderiv Iₛ Iₘ embed s w) = 0 := by
  intro L A
  let e := chartAt V (L.index s)
  have hc : e ∈ IsManifold.maximalAtlas Iₘ ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hs : embed s ∈ e.source := L.inside s (L.centre s)
  have hd := (contMDiffAt_of_mem_maximalAtlas hc hs).mdifferentiableAt (by simp)
  have hd' := (hd.comp s (hr.contMDiffAt.mdifferentiableAt (by norm_num))).hasMFDerivAt.2
  have hD : fderiv ℝ (L.param s) (L.patch s s) = mfderiv Iₛ Iₘ (e ∘ embed) s := by
    rw [modelWithCornersSelf_coe, Set.range_id, hasFDerivWithinAt_univ] at hd'
    exact hd'.fderiv
  erw [L.toEventSurface_normal_iff, hD]
  refine forall_congr' fun w => ?_
  change (g.chart e hc).inner (e (embed s)) v (mfderiv Iₛ Iₘ (e ∘ embed) s w) = 0 ↔ _
  erw [g.chart_inner, lift_embed embed hr e hc s hs w, e.left_inv hs]
  rfl

/-- The normal cone in the atlas is the future null cone orthogonal to
the image of the manifold differential. -/
theorem embeddedSurface_futureNormal_iff (s : S) (v : V) :
    let L := g.embeddedSurface hg W embed he hr hpos
    let u := g.embeddedVector hg W embed he hr hpos s v
    L.toEventSurface.FutureNormal s v ↔
      g.form (embed s) u u = 0 ∧ g.form (embed s) u (W.field (embed s)) < 0 ∧
        ∀ w : TangentSpace Iₛ s, g.form (embed s) u (mfderiv Iₛ Iₘ embed s w) = 0 := by
  exact and_congr (iff_of_eq (congrArg (· = (0 : ℝ))
      (g.embeddedVector_inner hg W embed he hr hpos s v v)))
    (and_congr (g.embeddedVector_future hg W embed he hr hpos s v)
      (g.embeddedSurface_normal_iff hg W embed he hr hpos s v))

end PseudoRiemannian.Penrose.C4Metric
