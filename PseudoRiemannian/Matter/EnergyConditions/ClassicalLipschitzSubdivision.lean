import PseudoRiemannian.Matter.EnergyConditions.ClassicalCausal
import PseudoRiemannian.Matter.EnergyConditions.ClassicalNormalVariation

/-!
# Subdivision of locally Lipschitz causal arcs in normal patches

The coordinate curve on each closed subinterval inherits the local
Lipschitz bounds and the almost-everywhere velocity test. Subdivision
requires no regularity of the velocity at a junction.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology MeasureTheory

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

/-- A local replacement theorem on each normal patch suffices to replace
an arbitrary locally Lipschitz causal arc by a finite causal chain. -/
theorem reaches_of_lipschitz_of_local (hN : A.HasNormalVariations)
    (hlocal : ∀ (i : ι) (D : Set V), NormalVariation (A.atlas.chart i) D →
      ∀ (c : ℝ → V) (a b : ℝ), a ≤ b → MapsTo c (Icc a b) D →
        LocallyLipschitzOn (Icc a b) c →
        (∀ᵐ t : ℝ ∂volume, t ∈ Ioo a b → DifferentiableAt ℝ c t ∧
          (deriv c t = 0 ∨ (A.atlas.chart i).IsCausal (c t) (deriv c t) ∧
            (A.coframe i).IsFutureDirected (c t) (deriv c t))) →
        A.Reaches ((A.coord i).symm (c a)) ((A.coord i).symm (c b)))
    {p q : M} (h : A.LipschitzReaches p q) : A.Reaches p q := by
  obtain ⟨γ,a,b,hab,rfl,rfl,hγ⟩ := h
  let J := Σ i : ι, Σ D : Set V, NormalVariation (A.atlas.chart i) D
  let U := fun j : J => interior ((A.coord j.1).source ∩ (A.coord j.1) ⁻¹' j.2.1)
  have hcov (t : ℝ) (_ : t ∈ Icc a b) : ∃ j, γ t ∈ U j := by
    obtain ⟨i,hi,D,hD,⟨N⟩⟩ := hN (γ t)
    exact ⟨⟨i,D,N⟩,mem_interior_iff_mem_nhds.mpr (inter_mem
      ((A.coord i).open_source.mem_nhds hi) ((A.coord i).continuousAt hi (N.isOpen.mem_nhds hD)))⟩
  refine along_open_cover (U := U) (fun _ => isOpen_interior) hab hγ.continuousOn hcov
    (D := {z | A.Reaches (γ a) z}) (.refl) ?_
  rintro ⟨i,D,N⟩ u hu v hv hm hprev
  have hp (t : ℝ) (ht : t ∈ Icc u v) : γ t ∈ (A.coord i).source ∧ A.coord i (γ t) ∈ D :=
    interior_subset (hm ht)
  have hsub : Icc u v ⊆ Icc a b ∩ γ ⁻¹' (A.coord i).source :=
    fun t ht => ⟨⟨hu.1.trans ht.1,ht.2.trans hv.2⟩,(hp t ht).1⟩
  have hstep := hlocal i D N (A.coord i ∘ γ) u v hv.1 (fun t ht => (hp t ht).2)
    ((hγ.locallyLipschitzOn_chart A i).mono hsub) (by
      filter_upwards [hγ.velocity] with t ht htv
      exact ht ⟨hu.1.trans_lt htv.1,htv.2.trans_le hv.2⟩ i
        (hp t ⟨htv.1.le,htv.2.le⟩).1)
  rw [Function.comp_apply,Function.comp_apply,
    (A.coord i).left_inv (hp u (left_mem_Icc.mpr hv.1)).1,
    (A.coord i).left_inv (hp v (right_mem_Icc.mpr hv.1)).1] at hstep
  exact Relation.ReflTransGen.trans hprev hstep

end PseudoRiemannian.Penrose.SpacetimeAtlas
