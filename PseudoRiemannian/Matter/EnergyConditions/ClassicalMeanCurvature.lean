import PseudoRiemannian.Matter.EnergyConditions.ClassicalEmbedding
import PseudoRiemannian.Matter.EnergyConditions.ClassicalExpansion

/-! # Mean curvature and future trapping in the spacetime tangent fibre -/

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
  (hpos : g.Spacelike embed)

/-- The normal projection of the unaveraged trace of the second fundamental
form, lifted from the orthonormalized surface coordinates. -/
noncomputable def embeddedMeanCurvature (s : S) : TangentSpace Iₘ (embed s) :=
  g.embeddedVector hg W embed he hr hpos s
    ((g.embeddedSurface hg W embed he hr hpos).toEventSurface.meanCurvatureVector s)

theorem embeddedMeanCurvature_normal (s : S) (w : TangentSpace Iₛ s) :
    g.form (embed s) (g.embeddedMeanCurvature hg W embed he hr hpos s)
      (mfderiv Iₛ Iₘ embed s w) = 0 :=
  (g.embeddedSurface_normal_iff hg W embed he hr hpos s _).mp
    ((g.embeddedSurface hg W embed he hr hpos).toEventSurface.meanCurvatureVector_normal s) w

/-- At a normal vector, expansion is the negative pairing with the trace. -/
theorem embeddedSurface_expansion_eq (s : S) (v : V)
    (hn : ∀ w : TangentSpace Iₛ s, g.form (embed s)
      (g.embeddedVector hg W embed he hr hpos s v) (mfderiv Iₛ Iₘ embed s w) = 0) :
    (g.embeddedSurface hg W embed he hr hpos).toEventSurface.expansionIn s v =
      -g.form (embed s) (g.embeddedMeanCurvature hg W embed he hr hpos s)
        (g.embeddedVector hg W embed he hr hpos s v) := by
  let E := (g.embeddedSurface hg W embed he hr hpos).toEventSurface
  have h := (g.embeddedSurface_normal_iff hg W embed he hr hpos s v).mpr hn
  exact (E.expansionIn_eq_neg_inner_meanCurvatureVector s v h).trans
    (congrArg Neg.neg (g.embeddedVector_inner hg W embed he hr hpos s (E.meanCurvatureVector s) v))

/-- In signature (−,+,+,+), the trace is past timelike exactly when both
future null expansions are strictly negative. -/
theorem embeddedSurface_trapped_iff :
    (g.embeddedSurface hg W embed he hr hpos).toEventSurface.Trapped ↔
      ∀ s, let H := g.embeddedMeanCurvature hg W embed he hr hpos s
           g.form (embed s) H H < 0 ∧ 0 < g.form (embed s) H (W.field (embed s)) := by
  let E := (g.embeddedSurface hg W embed he hr hpos).toEventSurface
  refine E.trapped_iff_meanCurvatureVector_pastTimelike.trans (forall_congr' fun s => ?_)
  let H := E.meanCurvatureVector s
  refine and_congr (iff_of_eq (congrArg (· < (0 : ℝ))
    (g.embeddedVector_inner hg W embed he hr hpos s H H))) ?_
  refine (g.embeddedVector_future hg W embed he hr hpos s (-H)).trans ?_
  let F := g.embeddedVector hg W embed he hr hpos s
  change g.form (embed s) (F (-H)) (W.field (embed s)) < 0 ↔
    0 < g.form (embed s) (F H) (W.field (embed s))
  rw [map_neg, map_neg, neg_apply, neg_neg_iff_pos]

end PseudoRiemannian.Penrose.C4Metric
