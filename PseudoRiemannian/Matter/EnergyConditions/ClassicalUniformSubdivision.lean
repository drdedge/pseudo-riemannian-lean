import PseudoRiemannian.Matter.EnergyConditions.ClassicalFiniteChainReduction
import PseudoRiemannian.Matter.EnergyConditions.ClassicalCausalConvex

/-!
# Uniformly bounded subdivision on compact sets

An arbitrary continuous causal path in a fixed compact set can be cut
into uniformly many pieces subordinate to any prescribed neighbourhoods.
The bound depends on the covering and compact set, not on the path or
its parametrization. Degenerate pieces are allowed.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)
  (ho : A.ConsistentTimeOrientation) (ht : A.ContinuousTimeCoframe)

include ho ht in
theorem finite_diamond_subdivision {J : Type*} [Fintype J] (u v : J → M)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → M} (hc : ContinuousOn γ (Icc a b))
    (hd : ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, r ≤ s → A.CurveReaches (γ r) (γ s))
    (hcov : ∀ t ∈ Icc a b, ∃ i, γ t ∈ A.chronologicalDiamond (u i) (v i)) :
    ∃ m ≤ 2 * Fintype.card J, ∃ s : ℕ → ℝ, s 0 = a ∧ s m = b ∧
      ∀ i < m, s i ≤ s (i+1) ∧ ∃ j,
        MapsTo γ (Icc (s i) (s (i+1))) (A.chronologicalDiamond (u j) (v j)) := by
  let W (i : J) : Set (Icc a b) :=
    (Icc a b).domRestrict γ ⁻¹' A.chronologicalDiamond (u i) (v i)
  have hw (i) : IsOpen (W i) := (A.isOpen_chronologicalDiamond ho ht _ _).preimage
    (continuousOn_iff_continuous_domRestrict.mp hc)
  have hall : univ ⊆ ⋃ i, W i := fun t _ => mem_iUnion.mpr (hcov t t.property)
  obtain ⟨t,h0,hmono,⟨n,hen⟩,hstep⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab hw hall
  choose label hl using fun i => hcov (t i) (t i).property
  obtain ⟨m,hm,k,hk0,hkm,hk⟩ := finite_chain_reduction n label
  refine ⟨m,hm,fun i => t (k i),?_,?_,?_⟩
  · simp only [hk0,h0]
  · simp only [hkm,hen n le_rfl]
  intro i hi
  obtain ⟨hlt,step⟩ := hk i hi
  refine ⟨hmono hlt.le,?_⟩
  have hsub : Icc (t (k i) : ℝ) (t (k (i+1)) : ℝ) ⊆ Icc a b :=
    Icc_subset_Icc (t (k i)).property.1 (t (k (i+1))).property.2
  rcases step with h | h
  · obtain ⟨j,hj⟩ := hstep (k i)
    refine ⟨j,fun x hx => ?_⟩
    have h' : (⟨x,hsub hx⟩ : Icc a b) ∈ Icc (t (k i)) (t (k (i+1))) := hx
    rw [h] at h'
    exact hj h'
  · refine ⟨label (k i),fun x hx => ?_⟩
    exact A.chronologicalDiamond_causallyConvex ho ht (hl (k i))
      (by rw [h]; exact hl (k (i+1)))
      (hd _ (t (k i)).property x (hsub hx) hx.1)
      (hd x (hsub hx) _ (t (k (i+1))).property hx.2)

variable [T2Space M] [ChartedSpace (Fin 4 → ℝ) M] [IsManifold 𝓘(ℝ, Fin 4 → ℝ) ∞ M]
  [SecondCountableTopology M] (hs : A.SmoothCover) (hm : A.MetricCover)
  {C : Set M} (hC : A.TimelikeCauchy C)

include ho ht hs hm hC in
theorem uniform_causal_subdivision {K : Set M} (hK : IsCompact K)
    (U : M → Set M) (hU : ∀ x, U x ∈ 𝓝 x) :
    ∃ N : ℕ, ∀ {a b : ℝ}, a ≤ b → ∀ γ : ℝ → M, ContinuousOn γ (Icc a b) →
      MapsTo γ (Icc a b) K →
      (∀ r ∈ Icc a b, ∀ s ∈ Icc a b, r ≤ s → A.CurveReaches (γ r) (γ s)) →
      ∃ m ≤ N, ∃ s : ℕ → ℝ, s 0 = a ∧ s m = b ∧
        ∀ i < m, s i ≤ s (i+1) ∧ ∃ p, MapsTo γ (Icc (s i) (s (i+1))) (U p) := by
  choose u v hp using fun x => A.exists_chronologicalDiamond_of_timelikeCauchy ho ht hs hm hC x
    (U x) (hU x)
  obtain ⟨J,hJ⟩ := hK.elim_finite_subcover (fun x => A.chronologicalDiamond (u x) (v x))
    (fun _ => A.isOpen_chronologicalDiamond ho ht _ _) (fun x _ => mem_iUnion.mpr ⟨x,(hp x).1⟩)
  refine ⟨2 * Fintype.card J,?_⟩
  intro a b hab γ hc hk hd
  have hcover (t) (ht' : t ∈ Icc a b) : ∃ j : J, γ t ∈ A.chronologicalDiamond (u j) (v j) := by
    obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp (hJ (hk ht'))
    exact ⟨⟨x,hx⟩,h⟩
  obtain ⟨m,hm',s,h0,hb,hstep⟩ := A.finite_diamond_subdivision ho ht
    (fun j : J => u j) (fun j => v j) hab hc hd hcover
  refine ⟨m,hm',s,h0,hb,fun i hi => ?_⟩
  obtain ⟨hle,j,hj⟩ := hstep i hi
  exact ⟨hle,j.val,fun _ h => (hp j.val).2.2 (subset_closure (hj h))⟩

end PseudoRiemannian.Penrose.SpacetimeAtlas
