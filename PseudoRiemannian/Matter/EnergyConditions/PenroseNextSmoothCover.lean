import PseudoRiemannian.Matter.EnergyConditions.PenroseNextCompleteAtlas
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextCausal

/-!
# A smooth subcover suffices for constructing the timelike flow

The atlas used for comparison may also contain C³ coordinate changes. Only
a covering family is used to construct the auxiliary vector field on the
smooth manifold. Timelikeness then transfers to every chart by the first
derivative transformation law.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open scoped Manifold ContDiff

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)
  {κ : Type*} (i : κ → ι) (cover : ∀ p, ∃ j, p ∈ (A.coord (i j)).source)

/-- Restrict the spacetime data to any covering family, with repeated charts allowed. -/
def subatlas : SpacetimeAtlas M κ where
  atlas := {
    chart := fun j => A.atlas.chart (i j)
    smooth_chart := fun j => A.atlas.smooth_chart (i j)
    transition := fun j k => A.atlas.transition (i j) (i k) }
  coord j := A.coord (i j)
  cover := cover
  target j := A.target (i j)
  overlap j k := A.overlap (i j) (i k)
  change j k := A.change (i j) (i k)
  coframe j := A.coframe (i j)

theorem subatlas_future_iff (ho : A.ConsistentTimeOrientation) (γ : ℝ → M) (s : ℝ) :
    (A.subatlas i cover).FutureTimelikeAt γ s ↔ A.FutureTimelikeAt γ s := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := cover (γ s)
    have hc := h.2 j hj
    exact A.futureTimelikeAt_of_chart ho h.1 hj hc.1 hc.2.1 hc.2.2
  · exact fun h => ⟨h.1,fun j => h.2 (i j)⟩

variable [ChartedSpace V M]

/-- At least one of the available charts at each event is smooth in the
specified manifold structure. This imposes no maximal-atlas membership
condition on additional charts used for a comparison. -/
def SmoothCover : Prop :=
  ∀ p, ∃ j, p ∈ (A.coord j).source ∧
    A.coord j ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ M

theorem smoothCover_of_all
    (hs : ∀ j, A.coord j ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ M) : A.SmoothCover := by
  intro p
  obtain ⟨j,hj⟩ := A.cover p
  exact ⟨j,hj,hs j⟩

theorem exists_complete_timelike_flow_of_cover [T2Space M] [SecondCountableTopology M]
    [IsManifold 𝓘(ℝ, V) ∞ M] (hs : A.SmoothCover)
    (ho : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe) :
    ∃ φ : Flow ℝ M, ∀ p t, A.FutureTimelikeAt (fun s => φ s p) t := by
  choose j hj hsmooth using hs
  have hcov : ∀ p, ∃ q, p ∈ (A.coord (j q)).source := fun p => ⟨p,hj p⟩
  let B := A.subatlas j hcov
  have hb : B.ConsistentTimeOrientation := fun x y => ho (j x) (j y)
  have ht : B.ContinuousTimeCoframe := fun x => hc (j x)
  obtain ⟨φ,hφ⟩ := B.exists_complete_timelike_flow hsmooth hb ht
  exact ⟨φ,fun p t => (A.subatlas_future_iff j hcov ho _ t).mp (hφ p t)⟩

end PseudoRiemannian.Penrose.SpacetimeAtlas
