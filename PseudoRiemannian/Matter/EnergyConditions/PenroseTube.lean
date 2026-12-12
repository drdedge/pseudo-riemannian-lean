import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Separation.Hausdorff

/-! # A single inverse chart along a compact embedded set

A local homeomorphism need only be injective on the core of a proposed
tube. Compactness gives a common inverse on an open neighbourhood, which
can be required to lie in any given neighbourhood of the core. -/

namespace PseudoRiemannian.Penrose

open Set Filter Topology

variable {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]

theorem exists_compact_tube [Nonempty E] [T2Space Y] {f : E → Y} {K U : Set E}
    (hK : IsCompact K) (hi : InjOn f K) (hl : IsLocalHomeomorphOn f K)
    (hU : U ∈ 𝓝ˢ K) :
    ∃ e : OpenPartialHomeomorph E Y, K ⊆ e.source ∧ e.source ⊆ U ∧ ⇑e = f := by
  obtain ⟨V,ho,hKV,hV⟩ := hi.exists_isOpen_superset hK (fun _ hx => hl.continuousAt hx)
    (fun x hx => by
      obtain ⟨e,he,rfl⟩ := hl x hx
      exact ⟨e.source, e.open_source.mem_nhds he, e.injOn⟩)
  let W := {x : E | ∃ e : OpenPartialHomeomorph E Y, x ∈ e.source ∧ f = e}
  have hw : IsOpen W := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro x ⟨e,he,heq⟩
    exact mem_of_superset (e.open_source.mem_nhds he) fun _ hy => ⟨e,hy,heq⟩
  obtain ⟨D,hD,hKD,hDU⟩ := mem_nhdsSet_iff_exists.mp hU
  let B := V ∩ W ∩ D
  have hb : IsOpen B := (ho.inter hw).inter hD
  have hKB : K ⊆ B := fun x hx => ⟨⟨hKV hx,hl x hx⟩,hKD hx⟩
  have hinj : InjOn f B := hV.mono fun _ hx => hx.1.1
  have hlB : IsLocalHomeomorphOn f B := fun _ hx => hx.1.2
  have hop : IsOpenMap (B.domRestrict f) := by
    refine isOpenMap_iff_nhds_le.mpr fun x => ?_
    change 𝓝 (f x.val) ≤ map (f ∘ (Subtype.val : B → E)) (𝓝 x)
    rw [← map_map, map_nhds_subtype_val, hb.nhdsWithin_eq x.2, hlB.map_nhds_eq x.2]
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict hinj.toPartialEquiv
    hlB.continuousOn hop hb, hKB, fun _ hx => hDU hx.2, rfl⟩

end PseudoRiemannian.Penrose
