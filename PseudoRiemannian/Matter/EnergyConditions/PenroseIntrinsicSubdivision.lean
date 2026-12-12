import PseudoRiemannian.Matter.EnergyConditions.PenroseSplitAtlas

/-! # A subdivision with one smooth chart across each joint -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

/-- Each chart contains both intervals adjacent to its node. At either end
the interval is clipped to the arc, while the grid remains strictly increasing. -/
theorem double_subdivision {γ : ℝ → M} {T : ℝ}
    (hγ : A.NullArc γ 0 T) (hT : 0 < T)
    (hs : ∀ t ∈ Icc 0 T, ∃ i, (A.atlas.chart i).IsSmooth 4 ∧ γ t ∈ (A.coord i).source) :
    ∃ (n : ℕ) (u : ℕ → ℝ) (c : ℕ → ι), StrictMono u ∧ 0 < n ∧ u 0 = 0 ∧ u n = T ∧
      ∀ k ≤ n, (A.atlas.chart (c k)).IsSmooth 4 ∧
        MapsTo γ (Icc (u (k - 1)) (u (min (k + 1) n))) (A.coord (c k)).source := by
  let J := {i : ι // (A.atlas.chart i).IsSmooth 4}
  let U (i : J) := interior (γ ⁻¹' (A.coord i.val).source)
  have hcover : Icc 0 T ⊆ ⋃ i, U i := by
    intro t ht
    obtain ⟨i,hi,hm⟩ := hs t ht
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,mem_interior_iff_mem_nhds.mpr
      ((hγ t ht).1 ((A.coord i).open_source.mem_nhds hm))⟩
  obtain ⟨δ,hδ,hball⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun _ => isOpen_interior) hcover
  obtain ⟨n,hn⟩ := exists_nat_gt (T / δ)
  have hn' : 0 < (n : ℝ) := (div_pos hT hδ).trans hn
  have hstep : T / (n : ℝ) < δ := by
    apply (div_lt_iff₀ hn').mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).mp hn
  let u (k : ℕ) := (k : ℝ) * (T / n)
  have hu : StrictMono u := fun _ _ h =>
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) (div_pos hT hn')
  have hz : u 0 = 0 := by simp [u]
  have he : u n = T := by
    dsimp [u]
    rw [mul_comm,div_mul_cancel₀ _ hn'.ne']
  have hdiff (k : ℕ) : u (k + 1) - u k < δ := by
    simpa [u,add_mul] using hstep
  have hm (k : ℕ) : u (min k n) ∈ Icc 0 T :=
    ⟨hz ▸ hu.monotone (Nat.zero_le _),he ▸ hu.monotone (min_le_right _ _)⟩
  choose c hc using fun k => hball _ (hm k)
  refine ⟨n,u,fun k => (c k).val,hu,by exact_mod_cast hn',hz,he,?_⟩
  intro k hk
  refine ⟨(c k).property,?_⟩
  intro t ht
  apply interior_subset (s := γ ⁻¹' (A.coord (c k).val).source)
  apply hc k
  rw [min_eq_left hk,Metric.mem_ball,Real.dist_eq,abs_lt]
  have hlo : u k ≤ u (k - 1 + 1) := hu.monotone (by omega)
  have hhi := hu.monotone (min_le_left (k + 1) n)
  constructor
  · linarith [ht.1,hdiff (k - 1)]
  · linarith [ht.2,hdiff k]

end PseudoRiemannian.Penrose.SpacetimeAtlas
