import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicSpliceAlign
import PseudoRiemannian.Matter.EnergyConditions.PenroseFermiJetExistence

/-! # Fermi tubes on several local C⁴ metric charts -/

namespace PseudoRiemannian.Penrose

open Set
open scoped ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)

namespace FermiJet

variable {g : MetricField 4}

/-- Translate a local jet from a parameter starting at zero to one starting at a. -/
noncomputable def shift (F : FermiJet g) (a : ℝ) : FermiJet g where
  I := (fun t => t - a) ⁻¹' F.I
  isOpen_I := F.isOpen_I.preimage (continuous_id.sub continuous_const)
  c := fun t => F.c (t - a)
  E := fun t => F.E (t - a)
  H := fun t => F.H (t - a)
  inside := fun _ ht => F.inside ht
  regular_c := fun i => (F.regular_c i).comp
    (contDiffOn_id.sub contDiffOn_const) (fun _ ht => ht)
  regular_E := fun i j => (F.regular_E i j).comp
    (contDiffOn_id.sub contDiffOn_const) (fun _ ht => ht)
  regular_H := fun i j k => (F.regular_H i j k).comp
    (contDiffOn_id.sub contDiffOn_const) (fun _ ht => ht)
  basis := fun t ht => F.basis (t-a) ht
  velocity := by
    intro t ht i
    simpa [Function.comp_def] using
      (F.velocity (t-a) ht i).comp t ((hasDerivAt_id' t).sub_const a)
  parallelFrame := by
    intro t ht i j
    simpa [Function.comp_def] using
      (F.parallelFrame (t-a) ht i j).comp t ((hasDerivAt_id' t).sub_const a)
  connection := fun t ht => F.connection (t-a) ht

theorem exists_on_interval {c : ℝ → V} {a b : ℝ} (hg : g.IsSmooth 4) (hab : a < b)
    (hc : ∀ t ∈ Icc a b, ContDiffAt ℝ 2 c t)
    (hgeo : g.IsGeodesic c (Icc a b)) (hv : deriv c a ≠ 0) :
    ∃ F : FermiJet g, EqOn F.c c (Icc a b) ∧ Icc a b ⊆ F.I := by
  let d (t : ℝ) := c (t + a)
  have hsub (t : ℝ) (ht : t ∈ Icc 0 (b-a)) : t+a ∈ Icc a b :=
    ⟨le_add_of_nonneg_left ht.1, (le_sub_iff_add_le.mp ht.2)⟩
  have hd (t) (ht : t ∈ Icc 0 (b-a)) : ContDiffAt ℝ 2 d t :=
    (hc _ (hsub t ht)).comp t (contDiffAt_id.add contDiffAt_const)
  have hs : g.IsGeodesic d (Icc 0 (b-a)) := by
    intro t ht
    obtain ⟨htg,he⟩ := hgeo _ (hsub t ht)
    refine ⟨htg,?_⟩
    have hvel (i) : curveVel d i t = curveVel c i (t+a) :=
      deriv_comp_add_const (fun s => c s i) a t
    have hacc (i) : curveAcc d i t = curveAcc c i (t+a) :=
      congrFun (iteratedDeriv_comp_add_const 2 (fun s => c s i) a) t
    intro i
    simp only [hacc, hvel]
    exact he i
  have hv' : deriv d 0 ≠ 0 := by
    unfold d
    rw [deriv_comp_add_const, zero_add]
    exact hv
  obtain ⟨F,hF,hI⟩ := exists_of_geodesic hg (sub_pos.mpr hab) hd hs hv'
  have hmem (t) (ht : t ∈ Icc a b) : t-a ∈ Icc 0 (b-a) :=
    ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩
  refine ⟨F.shift a, ?_, fun t ht => hI (hmem t ht)⟩
  intro t ht
  exact (hF (hmem t ht)).trans (congrArg c (sub_add_cancel t a))

end FermiJet

namespace SpacetimeAtlas

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A : SpacetimeAtlas M ι}
  {γ : ℝ → M} {T : ℝ} {n : ℕ} {u : ℕ → ℝ}

private theorem jet_on_window {a b : ℝ} {i : ι}
    (hab : a < b) (hγ : A.NullArc γ a b) (hg : (A.atlas.chart i).IsSmooth 4)
    (hm : MapsTo γ (Icc a b) (A.coord i).source) :
    ∃ F, A.RepresentsJet i F γ (Icc a b) := by
  have h (t) (ht : t ∈ Icc a b) := (hγ t ht).2 i (hm ht)
  have he : (A.atlas.chart i).IsGeodesic (A.coord i ∘ γ) (Icc a b) := by
    intro t ht
    refine ⟨?_,(h t ht).2.1⟩
    rw [← A.target]
    exact (A.coord i).map_source (hm ht)
  obtain ⟨F,hc,hI⟩ := FermiJet.exists_on_interval hg hab (fun t ht => (h t ht).1)
    he (h a ⟨le_rfl,hab.le⟩).2.2.2.ne_zero
  exact ⟨F,hI,hm,hc⟩

/-- One regular metric chart on each window of two consecutive steps
suffices for a single regular event tube around the whole embedded arc. -/
theorem exists_splicedTube_of_windows [T2Space M] (c : ℕ → ι)
    (hu : StrictMono u) (hn : 0 < n) (h0 : u 0 = 0) (hT : u n = T)
    (hγ : A.NullArc γ 0 T) (hi : InjOn γ (Icc 0 T))
    (hw : ∀ k ≤ n, (A.atlas.chart (c k)).IsSmooth 4 ∧
      MapsTo γ (Icc (u (k-1)) (u (min (k+1) n))) (A.coord (c k)).source) :
    ∃ e, A.SplicedTube γ T e ∧ A.RegularAxis T e := by
  have H (k : ℕ) (hk : k ≤ n) :
      ∃ F, A.RepresentsJet (c k) F γ (Icc (u (k-1)) (u (min (k+1) n))) := by
    apply jet_on_window (hu (show k-1 < min (k+1) n by omega)) _ (hw k hk).1 (hw k hk).2
    intro s hs
    exact hγ s ⟨h0.ge.trans ((hu.monotone (Nat.zero_le _)).trans hs.1),
      hs.2.trans ((hu.monotone (min_le_right _ n)).trans hT.le)⟩
  choose F hF using H
  refine exists_splicedTube_of_jets (fun k => c (min k n))
    (fun k => F (min k n) (min_le_right k n)) hu hn h0 hT hγ hi ?_
  have sub (k m : ℕ) (hk : k < n) (hm : k ≤ m) (hm' : m ≤ k+1) :
      A.RepresentsJet (c (min m n)) (F (min m n) (min_le_right m n))
        γ (Icc (u k) (u (k+1))) := by
    have hs : Icc (u k) (u (k+1)) ⊆ Icc (u (min m n - 1)) (u (min (min m n + 1) n)) :=
      Icc_subset_Icc (hu.monotone (by omega)) (hu.monotone (by omega))
    obtain ⟨hI,hM,hC⟩ := hF (min m n) (min_le_right m n)
    exact ⟨hs.trans hI, fun _ ht => hM (hs ht), fun _ ht => hC (hs ht)⟩
  intro k hk
  exact ⟨sub k k hk le_rfl (Nat.le_succ k), sub k (k+1) hk (Nat.le_succ k) le_rfl⟩

end SpacetimeAtlas
end PseudoRiemannian.Penrose
