import PseudoRiemannian.Matter.EnergyConditions.ClassicalLipschitzSubdivision
import PseudoRiemannian.Matter.EnergyConditions.ClassicalRadialLimit
import PseudoRiemannian.Matter.EnergyConditions.ClassicalRadialLipschitz
import PseudoRiemannian.Matter.EnergyConditions.ClassicalCauchyGeometry

/-!
# Causal reachability for locally Lipschitz and piecewise C¹ curves

The local proof perturbs the initial point into its timelike past, propagates
the strict radial cone along the Lipschitz arc, then passes to the limit in
the closed cone. Subdivision supplies a finite causal chain. No Cauchy
hypothesis or global closedness of the causal graph enters this argument.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)
  (ho : A.ConsistentTimeOrientation) (ht : A.ContinuousTimeCoframe)

include ho ht

theorem reaches_of_lipschitz (hn : A.HasNormalVariations) {p q : M}
    (h : A.LipschitzReaches p q) : A.Reaches p q := by
  refine A.reaches_of_lipschitz_of_local hn ?_ h
  intro i D F c a b hab hm hl hd
  let P := F.toNormalPatch (A.atlas.smooth_chart i)
  apply A.radial_reaches_of_push P ho ht (hm (left_mem_Icc.mpr hab)) (hm (right_mem_Icc.mpr hab))
  intro z hz hs
  exact A.radial_lipschitz F ht hz hab hm hl hd hs

/-- A covering by C³ metric charts suffices. No separation, countability
or global causal axiom is used. -/
theorem lipschitzReaches_iff_curveReaches_of_c3
    (hc : ∀ p : M, ∃ i, (A.atlas.chart i).IsSmooth 3 ∧ p ∈ (A.coord i).source)
    {p q : M} : A.LipschitzReaches p q ↔ A.CurveReaches p q :=
  ⟨fun h => A.curveReaches_of_reaches
    (A.reaches_of_lipschitz ho ht (A.hasNormalVariations_of_c3 hc) h),
    A.lipschitzReaches_of_curveReaches⟩

theorem lipschitzReaches_iff_curveReaches (hm : A.MetricCover)
    {p q : M} : A.LipschitzReaches p q ↔ A.CurveReaches p q := by
  apply A.lipschitzReaches_iff_curveReaches_of_c3 ho ht
  intro p
  obtain ⟨i,hg,hi⟩ := hm p
  exact ⟨i,MetricField.IsSmooth.of_le _ hg (by decide),hi⟩

open scoped Manifold ContDiff

/-- The timelike Cauchy test yields causality and compact diamonds for the
locally Lipschitz relation as well. -/
theorem lipschitz_global_hyperbolicity_of_timelikeCauchy [T2Space M]
    [ChartedSpace (Fin 4 → ℝ) M] [IsManifold 𝓘(ℝ, Fin 4 → ℝ) ∞ M]
    [SecondCountableTopology M] (hs : A.SmoothCover) (hm : A.MetricCover)
    {C : Set M} (hC : A.TimelikeCauchy C) :
    (∀ p q, A.LipschitzReaches p q → A.LipschitzReaches q p → p = q) ∧
    (∀ p q, IsCompact {z | A.LipschitzReaches p z ∧ A.LipschitzReaches z q}) := by
  simp only [A.lipschitzReaches_iff_curveReaches ho ht hm]
  refine ⟨?_, A.curve_diamonds_of_timelikeCauchy hs hm ho ht hC⟩
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin 4 → ℝ) M
  obtain ⟨φ,hφ⟩ := A.exists_complete_timelike_flow_of_cover hs ho ht
  simp only [A.curveReaches_iff_of_orientation ho ht]
  exact A.reaches_antisymm_of_timelikeCauchy φ hφ hC ho ht

end PseudoRiemannian.Penrose.SpacetimeAtlas
