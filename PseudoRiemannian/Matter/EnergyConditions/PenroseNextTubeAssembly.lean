import PseudoRiemannian.Matter.EnergyConditions.PenroseNextTube

/-! # Assemble a tube across one seam -/

namespace PseudoRiemannian.Penrose

open Set
open scoped ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)

/-- Away from the cutoff region, use the original event-space tubes. The splice
supplies the middle. The open left and right agreements suffice for a single
event chart on a uniform neighbourhood of the compact core. -/
theorem exists_oneSeam_eventTube {X : Type*} [TopologicalSpace X] [T2Space X] [Nonempty X]
    (L S R : OpenPartialHomeomorph V X) {K : Set V} {c : V → X} {l r : ℝ}
    (hlr : l ≤ r) (hk : IsCompact K) (hi : InjOn c K)
    (hK : K ⊆ (L.source ∩ {x | x 0 < l}) ∪ S.source ∪ (R.source ∩ {x | r < x 0}))
    (hL : EqOn L c (L.source ∩ {x | x 0 < l} ∩ K))
    (hS : EqOn S c (S.source ∩ K))
    (hR : EqOn R c (R.source ∩ {x | r < x 0} ∩ K))
    (hleft : EqOn S L (S.source ∩ {x | x 0 < l}))
    (hright : EqOn S R (S.source ∩ {x | r < x 0})) :
    ∃ e : OpenPartialHomeomorph V X, ∃ ε > 0,
      (∀ x ∈ K, Metric.ball x ε ⊆ e.source) ∧ EqOn e c K ∧
      EqOn e L (e.source ∩ (L.source ∩ {x | x 0 < l})) ∧
      EqOn e S (e.source ∩ S.source) ∧
      EqOn e R (e.source ∩ (R.source ∩ {x | r < x 0})) := by
  let A := L.restr {x | x 0 < l}
  let B := R.restr {x | r < x 0}
  have ha : A.source = L.source ∩ {x | x 0 < l} :=
    L.restr_source' _ (isOpen_lt (continuous_apply 0) continuous_const)
  have hb : B.source = R.source ∩ {x | r < x 0} :=
    R.restr_source' _ (isOpen_lt continuous_const (continuous_apply 0))
  let p : Option Bool → OpenPartialHomeomorph V X
    | none => S
    | some false => A
    | some true => B
  have hsub : K ⊆ ⋃ i, (p i).source := by
    intro x hx
    rcases hK hx with (hx | hx) | hx
    · exact mem_iUnion.mpr ⟨some false, ha.symm ▸ hx⟩
    · exact mem_iUnion.mpr ⟨none, hx⟩
    · exact mem_iUnion.mpr ⟨some true, hb.symm ▸ hx⟩
  have hAL : EqOn S A (S.source ∩ A.source) := by
    rw [ha]
    exact fun x hx => hleft ⟨hx.1, hx.2.2⟩
  have hBR : EqOn S B (S.source ∩ B.source) := by
    rw [hb]
    exact fun x hx => hright ⟨hx.1, hx.2.2⟩
  have hAB : EqOn A B (A.source ∩ B.source) := by
    intro x hx
    rw [ha, hb] at hx
    exact (lt_irrefl r ((hx.2.2.trans hx.1.2).trans_le hlr)).elim
  have heq : ∀ i j, EqOn (p i) (p j) ((p i).source ∩ (p j).source) := by
    rintro (_ | (_ | _)) (_ | (_ | _))
    · exact fun _ _ => rfl
    · exact hAL
    · exact hBR
    · exact fun _ hx => (hAL ⟨hx.2, hx.1⟩).symm
    · exact fun _ _ => rfl
    · exact hAB
    · exact fun _ hx => (hBR ⟨hx.2, hx.1⟩).symm
    · exact fun _ hx => (hAB ⟨hx.2, hx.1⟩).symm
    · exact fun _ _ => rfl
  have hc : ∀ i, EqOn (p i) c ((p i).source ∩ K) := by
    rintro (_ | (_ | _))
    · exact hS
    · change EqOn A c (A.source ∩ K)
      rw [ha]
      exact hL
    · change EqOn B c (B.source ∩ K)
      rw [hb]
      exact hR
  obtain ⟨e, ε, hε, hball, _, he, h⟩ := exists_glued_eventTube p hk hsub heq hc hi
  refine ⟨e, ε, hε, hball, he, ?_, h none, ?_⟩
  · have hh : EqOn e A (e.source ∩ A.source) := h (some false)
    rw [ha] at hh
    exact hh
  · have hh : EqOn e B (e.source ∩ B.source) := h (some true)
    rw [hb] at hh
    exact hh


/-- Any spliced coordinate representative with the reference Fermi jet
has vanishing pullback connection at that point. -/
theorem FermiJet.splice_pullback_christoffel_zero {g : MetricField 4} (F : FermiJet g)
    {f : V → V} {U : Set V} {t : ℝ} (ht : t ∈ F.I)
    (ho : IsOpen U) (hx : FermiJet.axis t ∈ U) (hg : g.IsSmooth 1)
    (hf : ContDiffOn ℝ 3 f U) (hm : MapsTo f U g.domain)
    (hd : ∀ x ∈ U, (jacobian f x).det ≠ 0)
    (hj : TubeSameJet f F.tube (FermiJet.axis t)) (a i j : Fin 4) :
    (g.pullback f U ho hm hd).christoffel a i j (FermiJet.axis t) = 0 := by
  rw [g.pullback_christoffel f U ho hm hd hx hg (hf.of_le (by norm_num))]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [show
    (∑ u, ∑ v, jacobian f (FermiJet.axis t) u i * jacobian f (FermiJet.axis t) v j *
        g.christoffel b u v (f (FermiJet.axis t))) +
      partialDeriv i (fun y => jacobian f y b j) (FermiJet.axis t) = 0 from by
      rw [hj.second b i j, hj.first, hj.value]
      apply (add_comm _ _).trans
      exact (F.tube_axis_nonsingular_covariant ht).2 b i j,
    mul_zero]

end PseudoRiemannian.Penrose
