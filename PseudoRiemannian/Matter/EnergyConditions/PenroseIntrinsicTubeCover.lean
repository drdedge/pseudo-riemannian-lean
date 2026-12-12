import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicTheorem
import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicSubdivision
import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicSpliceShift

/-!
# A Fermi tube from local C⁴ metric charts

The construction uses only pointwise chart availability along an embedded
null arc. Realizing inverse coordinates in the given atlas is a separate
condition, needed only on a neighbourhood of the compact axis.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology FermiJet
open scoped ContDiff

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A : SpacetimeAtlas M ι}
  {γ : ℝ → M} {T : ℝ}

/-- No supplied subdivision, frames, local jets or global background chart. -/
theorem NullArc.exists_regular_tube [T2Space M] (h : A.NullArc γ 0 T)
    (hT : 0 < T) (hi : InjOn γ (Icc 0 T))
    (hc : ∀ t ∈ Icc 0 T, ∃ i, (A.atlas.chart i).IsSmooth 4 ∧ γ t ∈ (A.coord i).source) :
    ∃ e, A.SplicedTube γ T e ∧ A.RegularAxis T e := by
  obtain ⟨n,u,c,hu,hn,h0,ht,hw⟩ := A.double_subdivision h hT hc
  exact exists_splicedTube_of_windows c hu hn h0 ht h hi hw

/-- The chart need only realize the inverse germ along the central line. -/
theorem SplicedTube.realized {e : OpenPartialHomeomorph V M}
    (h : A.SplicedTube γ T e) (j : ι)
    (hj : ∀ t ∈ Icc 0 T, ∀ᶠ y in 𝓝 (axis t),
      e y ∈ (A.coord j).source ∧ A.coord j (e y) = y) : A.RealizedTube γ T := by
  let U := interior {y | e y ∈ (A.coord j).source ∧ A.coord j (e y) = y}
  let d := e.restr U
  have hd : d.source = e.source ∩ U := e.restr_source' U isOpen_interior
  refine ⟨d,⟨h.1,?_⟩,j,?_⟩
  · intro t ht
    have hm : axis t ∈ U := mem_interior_iff_mem_nhds.mpr (hj t ht)
    have hu : ∀ᶠ u in 𝓝 t, axis u ∈ U :=
      continuous_axis.continuousAt (isOpen_interior.mem_nhds hm)
    filter_upwards [h.2 t ht, hu] with u h₁ h₂
    refine ⟨?_,h₁.2⟩
    rw [hd]
    exact ⟨h₁.1,h₂⟩
  · intro y hy
    rw [hd] at hy
    exact interior_subset hy.2

/-- A closure property of the chart family, independent of the choice
of surface or observer. It only concerns regular Fermi tubes. -/
def RealizesRegularTubes (A : SpacetimeAtlas M ι) : Prop :=
  ∀ (γ : ℝ → M) (T : ℝ), 0 < T → A.NullArc γ 0 T → InjOn γ (Icc 0 T) →
    (∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, ¬ A.Before (γ u) (γ v)) →
    ∀ e, A.SplicedTube γ T e → A.RegularAxis T e →
      ∃ j, ∀ t ∈ Icc 0 T, ∀ᶠ y in 𝓝 (axis t),
        e y ∈ (A.coord j).source ∧ A.coord j (e y) = y

theorem EventSurface.tubeCondition_of_cover [T2Space M] {S : Type*} [TopologicalSpace S]
    (L : A.EventSurface S)
    (hc : ∀ x : M, ∃ i, (A.atlas.chart i).IsSmooth 4 ∧ x ∈ (A.coord i).source)
    (hr : A.RealizesRegularTubes) : L.TubeCondition := by
  intro s v _ γ T ht h _ _ _ hi ha
  obtain ⟨e,he,hreg⟩ := h.exists_regular_tube ht hi (fun t _ => hc (γ t))
  obtain ⟨j,hj⟩ := hr γ T ht h hi ha e he hreg
  exact he.realized j hj

end PseudoRiemannian.Penrose.SpacetimeAtlas
