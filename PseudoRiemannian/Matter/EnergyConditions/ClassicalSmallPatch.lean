import PseudoRiemannian.Matter.EnergyConditions.ClassicalRadialLength

/-!
# Neighbourhoods with uniformly small radial time

The radial time is continuous in both endpoints and vanishes on the
diagonal. A product neighbourhood of the diagonal point therefore gives
one neighbourhood on which every pair satisfies the prescribed bound.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

/-- Both endpoints may vary in the normal patch. -/
theorem continuousOn_radialTime {i : ι} {D : Set V} (P : NormalPatch (A.atlas.chart i) D) :
    ContinuousOn (fun z : V × V => A.radialTime P z.1 z.2) (D ×ˢ D) :=
  (A.energy_cont (i := i) continuousOn_snd P.continuous (fun _ hz => P.domain hz.2)).neg.sqrt

private theorem short_square {X : Type*} [TopologicalSpace X] {D : Set X} (hD : IsOpen D)
    (f : X × X → ℝ) (hf : ContinuousOn f (D ×ˢ D)) {u : X} (hu : u ∈ D)
    {ε : ℝ} (hε : f (u,u) < ε) :
    ∃ W ∈ 𝓝 u, W ⊆ D ∧ ∀ x ∈ W, ∀ y ∈ W, f (x,y) < ε := by
  have hcont : ContinuousAt f (u,u) := hf.continuousAt ((hD.prod hD).mem_nhds ⟨hu,hu⟩)
  have hnear : f ⁻¹' Iio ε ∈ 𝓝 (u,u) := hcont (isOpen_Iio.mem_nhds hε)
  obtain ⟨S,hS,T,hT,hST⟩ := mem_nhds_prod_iff.mp hnear
  refine ⟨D ∩ (S ∩ T),inter_mem (hD.mem_nhds hu) (inter_mem hS hT),inter_subset_left,?_⟩
  intro x hx y hy
  exact hST (show (x,y) ∈ S ×ˢ T from ⟨hx.2.1,hy.2.2⟩)

/-- Each event admits a chart neighbourhood in which radial time is
uniformly less than any prescribed positive number. -/
theorem exists_short_patch (hn : A.HasNormalNeighbourhoods) (p : M) (ε : ℝ) (hε : 0 < ε) :
    ∃ U ∈ 𝓝 p, ∃ (i : ι) (D : Set V) (P : NormalPatch (A.atlas.chart i) D),
      U ⊆ (A.coord i).source ∧ MapsTo (A.coord i) U D ∧
      ∀ x ∈ U, ∀ y ∈ U, A.radialTime P (A.coord i x) (A.coord i y) < ε := by
  obtain ⟨i,hp,D,hD,⟨P⟩⟩ := hn p
  have hz : A.radialTime P (A.coord i p) (A.coord i p) < ε := by
    rwa [radialTime, P.diagonal _ hD, MetricField.inner_zero_self, neg_zero, Real.sqrt_zero]
  obtain ⟨W,hW,hWD,hsmall⟩ := short_square P.isOpen
    (fun z : V × V => A.radialTime P z.1 z.2) (A.continuousOn_radialTime P) hD hz
  refine ⟨(A.coord i).source ∩ (A.coord i) ⁻¹' W,
    inter_mem ((A.coord i).open_source.mem_nhds hp) ((A.coord i).continuousAt hp hW),
    i,D,P,inter_subset_left,fun _ h => hWD h.2,?_⟩
  intro x hx y hy
  exact hsmall _ hx.2 _ hy.2

end PseudoRiemannian.Penrose.SpacetimeAtlas
