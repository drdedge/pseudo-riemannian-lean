import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicSplice
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextTransport

/-! # A single frame comparison per Fermi overlap -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set
open scoped ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A : SpacetimeAtlas M ι}
  {γ : ℝ → M} {i j : ι} {a b r : ℝ}

private theorem RepresentsJet.parallel {F : FermiJet (A.atlas.chart i)}
    (hf : A.RepresentsJet i F γ (Icc a b)) (hab : a < b) (hγ : A.NullArc γ a b)
    (t : ℝ) (ht : t ∈ Icc a b) (k : Fin 4) :
    HasDerivAt (fun u => (F.E u).col k)
      (parallelCoeff (A.atlas.chart i) (A.coord i ∘ γ) t *ᵥ (F.E t).col k) t := by
  have hv (d : Fin 4) : curveVel (A.coord i ∘ γ) d t = F.E t d 0 := by
    have hd := (contDiffAt_pi.mp ((hγ t ht).2 i (hf.2.1 ht)).1 d).differentiableAt (by norm_num)
    exact (uniqueDiffOn_Icc hab t ht).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt
      ((F.velocity t (hf.1 ht) d).hasDerivWithinAt.congr
        (fun s hs => congrFun (hf.2.2 hs).symm d) (congrFun (hf.2.2 ht).symm d))
  apply hasDerivAt_pi.mpr
  intro d
  have he : (parallelCoeff (A.atlas.chart i) (A.coord i ∘ γ) t *ᵥ (F.E t).col k) d =
      F.H t d 0 k := by
    rw [F.connection t (hf.1 ht), hf.2.2 ht]
    simp only [parallelCoeff, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
      Finset.sum_neg_distrib, Finset.sum_mul, hv]
    rw [Finset.sum_comm]
    apply neg_inj.mpr
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ =>
      mul_assoc _ _ _ |>.trans (mul_comm _ _)
  rw [he]
  exact F.parallelFrame t (hf.1 ht) d k

/-- A common parallel frame at one time fixes the frame throughout the
shared interval, even when the jets have independent open extensions. -/
theorem RepresentsJet.frames {F : FermiJet (A.atlas.chart i)} {G : FermiJet (A.atlas.chart j)}
    (hf : A.RepresentsJet i F γ (Icc a b)) (hg : A.RepresentsJet j G γ (Icc a b))
    (hab : a < b) (hγ : A.NullArc γ a b) (hr : r ∈ Icc a b)
    (he : F.E r = A.tangentJacobian j i (γ r) * G.E r) :
    ∀ t ∈ Icc a b, F.E t = jacobian (A.atlas.transition j i).toFun (G.c t) * G.E t := by
  intro t ht
  rw [hg.2.2 ht]
  ext d k
  have h := A.parallel_overlap_unique (u := fun s => (G.E s).col k)
    (w := fun s => (F.E s).col k) hr
    (fun s hs => (hγ s hs).1) (fun s hs => hg.2.1 hs) (fun s hs => hf.2.1 hs)
    (fun s hs => ((hγ s hs).2 j (hg.2.1 hs)).1.differentiableAt (by norm_num))
    (fun s hs => ((hγ s hs).2 i (hf.2.1 hs)).1)
    (fun s hs => hg.parallel hab hγ s hs k) (fun s hs => hf.parallel hab hγ s hs k)
    (congrArg (fun B => Matrix.col B k) he.symm)
  exact congrFun (h ht).symm d

/-- Construct the tube from one frame match on each neighbouring pair.
No extensions of the given event curve outside the closed arc are needed. -/
theorem exists_splicedTube_of_switches [T2Space M] (c : ℕ → ι)
    (F : ∀ k, FermiJet (A.atlas.chart (c k))) {T : ℝ} {n : ℕ} {u : ℕ → ℝ}
    (hu : StrictMono u) (hn : 0 < n) (h0 : u 0 = 0) (hT : u n = T)
    (hγ : A.NullArc γ 0 T) (hi : InjOn γ (Icc 0 T))
    (hf : ∀ k < n, let K := Icc (u k) (u (k+1))
      A.RepresentsJet (c k) (F k) γ K ∧ A.RepresentsJet (c (k+1)) (F (k+1)) γ K ∧
      ∃ r ∈ K, (F k).E r = A.tangentJacobian (c (k+1)) (c k) (γ r) * (F (k+1)).E r) :
    ∃ e, A.SplicedTube γ T e ∧ A.RegularAxis T e := by
  have hin : InjOn γ (Icc (u 0) (u n)) := by rwa [h0,hT]
  refine exists_splicedTube c F hu hn hin h0 hT ?_
  intro k hk
  obtain ⟨hF,hG,r,hr,he⟩ := hf k hk
  refine ⟨hF,hG,hF.frames hG (hu (Nat.lt_succ_self k)) ?_ hr he⟩
  intro t ht
  exact hγ t ⟨h0.ge.trans ((hu.monotone (Nat.zero_le k)).trans ht.1),
    ht.2.trans ((hu.monotone hk).trans hT.le)⟩

end PseudoRiemannian.Penrose.SpacetimeAtlas
