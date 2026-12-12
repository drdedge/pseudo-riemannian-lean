import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicSingle
import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicSplice

/-! # The single-chart case of an assembled Fermi tube -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology FermiJet

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*}
  {A : SpacetimeAtlas M ι} {γ : ℝ → M} {T : ℝ}

theorem HasTube.spliced (h : A.HasTube γ T) :
    ∃ e, A.SplicedTube γ T e ∧
      ∃ j, ∀ y ∈ e.source, e y ∈ (A.coord j).source ∧ A.coord j (e y) = y := by
  obtain ⟨i,j,F,P,hc,hr⟩ := h
  let e := P.e.trans (A.coord i).symm
  have he (y) (hy : y ∈ P.e.source) :
      y ∈ e.source ∧ e y ∈ (A.coord i).source ∧ A.coord i (e y) = F.tube y ∧
        e y ∈ (A.coord j).source ∧ A.coord j (e y) = y := by
    obtain ⟨p,hi,hj,hp,hq⟩ := hr y hy
    have heq : P.e y = A.coord i p := (congrFun P.formula _).trans hp.symm
    have hv : e y = p := (congrArg (A.coord i).symm heq).trans ((A.coord i).left_inv hi)
    have ht : P.e y ∈ (A.coord i).target := by
      rw [heq]
      exact (A.coord i).map_source hi
    refine ⟨⟨hy,ht⟩,?_⟩
    rw [hv]
    exact ⟨hi,hp,hj,hq⟩
  refine ⟨e,⟨?_,?_⟩,j,fun y hy => (he y hy.1).2.2.2⟩
  · intro t ht
    have hy := he _ (P.visit t ht)
    exact (A.coord i).injOn hy.2.1 (hc t ht).1
      (hy.2.2.1.trans ((F.tube_axis _).trans (hc t ht).2.symm))
  · intro t ht
    filter_upwards [continuous_axis.continuousAt
      (P.e.open_source.mem_nhds (P.visit t ht))] with u hu
    have hy := he _ hu
    refine ⟨hy.1,i,F,?_,hy.2.1,?_⟩
    · simpa [FermiJet.strip] using P.inStrip hu
    · have hg : A.coord i ∘ e =ᶠ[𝓝 (axis u)] F.tube := by
        filter_upwards [P.e.open_source.mem_nhds hu] with y hmem
        exact (he _ hmem).2.2.1
      exact jet_congr hg ⟨rfl,rfl,fun _ _ _ => rfl⟩

end PseudoRiemannian.Penrose.SpacetimeAtlas
