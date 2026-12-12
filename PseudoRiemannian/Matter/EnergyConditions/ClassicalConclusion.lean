import PseudoRiemannian.Matter.EnergyConditions.ClassicalTangentConclusion

/-! # Exact comparison of the two bounded incompleteness predicates -/

namespace PseudoRiemannian.Penrose.C4Metric

open Set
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

/-- The original event-surface conclusion and the all-chart tangent
conclusion are equivalent for the same embedding and metric. -/
theorem penrose_conclusion_iff :
    (g.embeddedSurface hg W embed he hr hpos).toEventSurface.BoundedIncompleteness ↔
      g.TangentNullIncompleteness hg W embed he hr hpos := by
  refine Iff.trans ?_ (g.boundedNullIncompleteness_iff_tangent hg W embed he hr hpos)
  refine ⟨g.lift_incomplete hg W embed he hr hpos, ?_⟩
  rintro ⟨s,u,hu,hn,hf,ho,θ,hθ,hneg,T,hT,v,hv,hinc⟩
  subst u
  have hn' := (g.embeddedSurface_futureNormal_iff hg W embed he hr hpos s v).mpr ⟨hn,hf,ho⟩
  have hne : v ≠ 0 := by
    intro hz
    apply hu
    rw [hz, map_zero]
  exact ⟨s,v,hn',hne,θ,hθ.trans (g.embeddedSurface_expansion_eq hg W embed he hr hpos s v ho).symm,
    hneg,T,hT,hinc⟩

end PseudoRiemannian.Penrose.C4Metric
