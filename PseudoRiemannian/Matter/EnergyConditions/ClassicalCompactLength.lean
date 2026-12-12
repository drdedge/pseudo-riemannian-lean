import PseudoRiemannian.Matter.EnergyConditions.ClassicalSetDiamonds
import PseudoRiemannian.Matter.EnergyConditions.ClassicalTangentLength
import PseudoRiemannian.Matter.EnergyConditions.ClassicalSmallPatch
import PseudoRiemannian.Matter.EnergyConditions.ClassicalUniformSubdivision
import PseudoRiemannian.Matter.EnergyConditions.PenroseClassical
import PseudoRiemannian.Matter.EnergyConditions.ClassicalRadialLength

/-!
# Bounded timelike length between fixed endpoints

Choose small normal patches with radial time less than one. Every
future timelike C¹ curve contained in a compact set can be subdivided
into uniformly many pieces in these patches. The number of pieces
bounds its proper time. A timelike Cauchy set supplies the compact
diamonds needed for a bound depending only on the two endpoints.
-/

namespace PseudoRiemannian.Penrose.C4Metric

open Set MeasureTheory Filter Topology
open scoped ContDiff Manifold

local notation "V" => (Fin 4 → ℝ)
local notation "Iₘ" => 𝓘(ℝ, V)

private theorem integral_subdivision_le {a b : ℝ} {f : ℝ → ℝ} {m : ℕ} {s : ℕ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (ha : s 0 = a) (hb : s m = b)
    (hs : ∀ i < m, s i ≤ s (i+1))
    (hstep : ∀ i < m, Icc (s i) (s (i+1)) ⊆ Icc a b →
      (∫ t in s i..s (i+1), f t) ≤ 1) :
    (∫ t in a..b, f t) ≤ (m:ℝ) := by
  have monotone (i j : ℕ) (hij : i ≤ j) (hj : j ≤ m) : s i ≤ s j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (ih (by omega)).trans (hs j hj)
  have mem (i : ℕ) (hi : i ≤ m) : s i ∈ Icc a b :=
    ⟨ha.symm.trans_le (monotone 0 i (Nat.zero_le _) hi), (monotone i m hi le_rfl).trans_eq hb⟩
  have integrable (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
      IntervalIntegrable f volume x y :=
    (hf.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have hi (i : ℕ) (him : i ≤ m) : (∫ t in a..s i, f t) ≤ (i : ℝ) := by
    induction i with
    | zero => simp [ha]
    | succ i ih =>
      have h := mem i (by omega)
      have h' := mem (i+1) him
      have h0 : a ∈ Icc a b := ⟨le_rfl,h.1.trans h.2⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (integrable a (s i) h0 h) (integrable (s i) (s (i+1)) h h'), Nat.cast_succ]
      exact add_le_add (ih (by omega)) (hstep i him (Icc_subset_Icc h.1 h'.2))
  simpa only [hb] using hi m le_rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold Iₘ ∞ M]
  (g : C4Metric M) (hg : LorentzSignature g.form) (W : g.TimeOrientation)

include hg in
theorem curveReaches_of_timelike {γ : ℝ → M} {a b : ℝ}
    (h : ∀ t ∈ Icc a b, g.FutureTimelikeAt W γ t)
    (r : ℝ) (hr : r ∈ Icc a b) (s : ℝ) (hs : s ∈ Icc a b) (hrs : r ≤ s) :
    (g.canonicalSpacetimeAtlas hg W).CurveReaches (γ r) (γ s) := by
  rcases hrs.eq_or_lt with rfl | hlt
  · exact .refl
  let A := g.canonicalSpacetimeAtlas hg W
  apply A.curveReaches_of_reaches
  apply A.reaches_before
  exact .single ⟨γ,r,s,hlt,rfl,rfl,fun t ht => (g.futureTimelikeAt_iff hg W γ t).mp
    (h t ⟨hr.1.trans ht.1,ht.2.trans hs.2⟩)⟩


include hg in
theorem exists_local_length_bound (p : M) :
    ∃ U ∈ 𝓝 p, ∀ {a b : ℝ}, a ≤ b → ∀ γ : ℝ → M, MapsTo γ (Icc a b) U →
      (∀ t ∈ Icc a b, g.FutureTimelikeAt W γ t) → (∫ t in a..b, g.properSpeed γ t) < 1 := by
  let A := g.canonicalSpacetimeAtlas hg W
  obtain ⟨_,hm,_,ht⟩ := g.canonical_inputs hg W
  have hN : A.HasNormalNeighbourhoods := by
    apply SpacetimeAtlas.HasNormalVariations.hasNormalNeighbourhoods A
    apply A.hasNormalVariations_of_c3
    intro x
    obtain ⟨i,hw,hi⟩ := hm x
    exact ⟨i,MetricField.IsSmooth.of_le _ hw (by decide),hi⟩
  obtain ⟨U,hU,i,D,P,hi,hD,hshort⟩ := A.exists_short_patch hN p 1 zero_lt_one
  refine ⟨U,hU,?_⟩
  intro a b hab γ hmap h
  have hsrc : MapsTo γ (Icc a b) (chartAt V i).source := fun _ h => hi (hmap h)
  rw [g.integral_properSpeed_eq hg W h hab i hsrc]
  have hd (t) (ht' : t ∈ Icc a b) :=
    ((g.futureTimelikeAt_iff hg W γ t).mp (h t ht')).2 i (hsrc ht')
  exact (A.properTime_le_radialTime P ht hab (hD.comp hmap) hd).trans_lt
    (hshort _ (hmap (left_mem_Icc.mpr hab)) _ (hmap (right_mem_Icc.mpr hab)))

variable [T2Space M] [SecondCountableTopology M] {C : Set M} (hC : g.TimelikeCauchy W C)
include hg hC

/-- A uniform bound for the proper times of all future timelike C¹
curves contained in a given compact set. No unit-speed assumption. -/
theorem timelike_length_bounded_on_compact {K : Set M} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ {a b : ℝ}, a ≤ b → ∀ γ : ℝ → M, MapsTo γ (Icc a b) K →
      (∀ t ∈ Icc a b, g.FutureTimelikeAt W γ t) → (∫ t in a..b, g.properSpeed γ t) ≤ (N : ℝ) := by
  let A := g.canonicalSpacetimeAtlas hg W
  obtain ⟨hs,hm,ho,ht⟩ := g.canonical_inputs hg W
  have hc := (g.timelikeCauchy_iff hg W C).mp hC
  choose U hU hlocal using g.exists_local_length_bound hg W
  obtain ⟨N,hN⟩ := A.uniform_causal_subdivision ho ht hs hm hc hK U hU
  refine ⟨N,?_⟩
  intro a b hab γ hk h
  have hcont : ContinuousOn γ (Icc a b) := fun _ h' => (h _ h').1.continuousAt.continuousWithinAt
  obtain ⟨m,hM,s,h0,hb,hS⟩ := hN hab γ hcont hk (g.curveReaches_of_timelike hg W h)
  refine le_trans ?_ (Nat.cast_le.mpr hM)
  apply integral_subdivision_le (g.properSpeed_continuousOn W h) h0 hb (fun i hi => (hS i hi).1)
  intro i hi hsub
  obtain ⟨hle,p,hp⟩ := hS i hi
  exact (hlocal p hle γ hp (fun t ht' => h t (hsub ht'))).le

/-- The bound can be chosen uniformly for initial and final events
ranging independently in compact sets. -/
theorem timelike_length_bounded_between_compacts {P Q : Set M} (hP : IsCompact P) (hQ : IsCompact Q) :
    ∃ N : ℕ, ∀ {a b : ℝ}, a ≤ b → ∀ γ : ℝ → M, γ a ∈ P → γ b ∈ Q →
      (∀ t ∈ Icc a b, g.FutureTimelikeAt W γ t) → (∫ t in a..b, g.properSpeed γ t) ≤ (N : ℝ) := by
  let A := g.canonicalSpacetimeAtlas hg W
  obtain ⟨hs,hm,ho,ht⟩ := g.canonical_inputs hg W
  have hc := (g.timelikeCauchy_iff hg W C).mp hC
  obtain ⟨N,hN⟩ := g.timelike_length_bounded_on_compact hg W hC
    (A.compact_diamond_sets hs hm ho ht hc hP hQ)
  refine ⟨N,?_⟩
  intro a b hab γ hp hq h
  refine hN hab γ ?_ h
  intro t ht'
  have hu := g.curveReaches_of_timelike hg W h
  exact ⟨γ a,hp,γ b,hq,hu a (left_mem_Icc.mpr hab) t ht' ht'.1,
    hu t ht' b (right_mem_Icc.mpr hab) ht'.2⟩

/-- Future timelike C¹ curves between given endpoints have a uniform
proper-time bound. Membership in a compact set follows from crossing. -/
theorem timelike_length_bounded_between (p q : M) :
    ∃ N : ℕ, ∀ {a b : ℝ}, a ≤ b → ∀ γ : ℝ → M, γ a = p → γ b = q →
      (∀ t ∈ Icc a b, g.FutureTimelikeAt W γ t) → (∫ t in a..b, g.properSpeed γ t) ≤ (N : ℝ) := by
  obtain ⟨N,hN⟩ := g.timelike_length_bounded_between_compacts hg W hC
    (isCompact_singleton (x := p)) (isCompact_singleton (x := q))
  refine ⟨N,?_⟩
  intro a b hab γ hp hq
  exact hN hab γ hp hq

end PseudoRiemannian.Penrose.C4Metric
