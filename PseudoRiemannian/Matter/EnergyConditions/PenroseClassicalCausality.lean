import PseudoRiemannian.Matter.EnergyConditions.PenroseClassicalSequence
import PseudoRiemannian.Matter.EnergyConditions.PenroseClassicalOrbit
import PseudoRiemannian.Matter.EnergyConditions.ClassicalCauchy

/-! # Causality follows from timelike Cauchy crossing -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

private theorem cross_samples {C : Set M} (hC : A.TimelikeCauchy C)
    (x : ℤ → M) (hx : ∀ n, A.Before (x n) (x (n+1)))
    (hl : ∀ z, ¬ Tendsto (fun n : ℕ => x (-(n : ℤ))) atTop (𝓝 z))
    (hr : ∀ z, ¬ Tendsto (fun n : ℕ => x (n : ℤ)) atTop (𝓝 z)) :
    ∃ c ∈ C, (∃ n : ℕ, A.Before (x (-(n : ℤ))) c) ∧ (∃ n : ℕ, A.Before c (x n)) := by
  obtain ⟨f,hf,he⟩ := A.exists_piecewiseTimelike_interpolation x hx
  have hbot (z : M) : ¬ Tendsto f atBot (𝓝 z) := by
    intro h
    apply hl z
    apply (h.comp (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop
      (R := ℝ)))).congr'
    exact Eventually.of_forall fun n => by simpa using he (-(n : ℤ))
  have htop (z : M) : ¬ Tendsto f atTop (𝓝 z) := by
    intro h
    apply hr z
    apply (h.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
    exact Eventually.of_forall fun n => by simpa using he (n : ℤ)
  obtain ⟨t,ht,_⟩ := hC f hf hbot htop
  obtain ⟨m,hm⟩ := exists_nat_gt (-t)
  obtain ⟨n,hn⟩ := exists_nat_gt t
  refine ⟨f t,ht,⟨m,?_⟩,⟨n,?_⟩⟩
  · rw [← he]
    apply PiecewiseTimelike.before A hf
    push_cast
    linarith
  · rw [← he]
    exact PiecewiseTimelike.before A hf _ _ (by simpa using hn)

/-- Join two ordered sequences at their common starting point. -/
private theorem join_samples {a b : ℕ → M} (he : a 0 = b 0)
    (ha : ∀ n, A.Before (a (n+1)) (a n)) (hb : ∀ n, A.Before (b n) (b (n+1))) :
    ∃ x : ℤ → M, (∀ n, A.Before (x n) (x (n+1))) ∧
      (∀ n : ℕ, x (-(n : ℤ)) = a n) ∧ (∀ n : ℕ, x n = b n) := by
  let x (k : ℤ) := if k < 0 then a (-k).toNat else b k.toNat
  have hl (n : ℕ) : x (-(n : ℤ)) = a n := by
    by_cases hn : n = 0
    · simp [x,hn,he]
    · simp [x,hn]
  have hr (n : ℕ) : x n = b n := by simp [x]
  refine ⟨x,?_,hl,hr⟩
  intro k
  by_cases hk : k < 0
  · let n := (-(k+1)).toNat
    have h₁ : k = -((↑(n+1) : ℤ)) := by omega
    have h₂ : k+1 = -(n : ℤ) := by omega
    rw [h₂, h₁,hl,hl]
    exact ha n
  · let n := k.toNat
    have h₁ : k = (n : ℤ) := by omega
    rw [h₁,← Int.natCast_succ,hr,hr]
    exact hb n

variable [T2Space M] (φ : Flow ℝ M)
  (hφ : ∀ p r, A.FutureTimelikeAt (fun t => φ t p) r)
  {C : Set M} (hC : A.TimelikeCauchy C)

include hφ hC in
private theorem sampled_no_limit {s : ℝ} (hs : s ≠ 0) (p z : M) :
    ¬ Tendsto (fun n : ℕ => φ (n * s) p) atTop (𝓝 z) := by
  intro h
  have hshift := h.comp (tendsto_add_atTop_nat 1)
  have hflow : Tendsto (fun n : ℕ => φ s (φ (n * s) p)) atTop (𝓝 (φ s z)) :=
    (φ.continuous continuous_const continuous_id).continuousAt.tendsto.comp h
  have he : φ s z = z := by
    apply tendsto_nhds_unique _ hshift
    apply hflow.congr'
    filter_upwards with n
    simp only [Function.comp_apply, ← φ.map_add, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  have hend := A.orbit_endless_unconditional φ hφ z
  have hu := hC _ (A.piecewiseTimelike_orbit φ hφ z) hend.1 hend.2
  obtain ⟨t,ht⟩ := hu.exists
  have ht' : φ (t+s) z ∈ C := by rw [φ.map_add,he]; exact ht
  exact hs (by linarith [hu.unique ht' ht])


omit [T2Space M] in
include hφ in
private theorem mem_closure_future (p : M) : p ∈ closure {q | A.Before p q} := by
  have hc : Continuous (fun t => φ t p) := φ.continuous continuous_id continuous_const
  have ht : Tendsto (fun t => φ t p) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    simpa only [φ.map_zero_apply] using
      (hc.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)).tendsto
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht'
  simpa only [mem_ofPred_eq, φ.map_zero_apply] using A.before_flow φ hφ p 0 t ht'

include hφ hC in
/-- A causal cycle would have two distinct events with identical pasts
and futures. Oscillating chronological sequences on opposite sides give
two inextendible timelike curves, one entirely before and one entirely
after the cycle. Their Cauchy crossings violate achronality. -/
theorem reaches_antisymm_of_timelikeCauchy [T25Space M]
    (ho : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    (p q : M) (hpq : A.Reaches p q) (hqp : A.Reaches q p) : p = q := by
  by_contra hne
  have hp (a : M) : A.Before a p ↔ A.Before a q :=
    ⟨fun h => A.push_right ho hc h hpq,fun h => A.push_right ho hc h hqp⟩
  have hf (a : M) : A.Before p a ↔ A.Before q a :=
    ⟨fun h => A.push_left ho hc hqp h,fun h => A.push_left ho hc hpq h⟩
  let a := φ (-1) p
  let b := φ 1 p
  have ha : A.Before a p := by
    simpa only [φ.map_zero_apply] using A.before_flow φ hφ p (-1) 0 (by norm_num)
  have hb : A.Before p b := by
    simpa only [φ.map_zero_apply] using A.before_flow φ hφ p 0 1 zero_lt_one
  obtain ⟨u,hu,huo,hup,hue⟩ := indistinguishable_sequence A.Before
    (A.future_open ho hc) (A.mem_closure_chronological_past ho hc) hne hp ha
  obtain ⟨v,hv,hvo,hvp,hve⟩ := indistinguishable_sequence (fun x y => A.Before y x)
    (A.isOpen_past ho hc) (A.mem_closure_future φ hφ) hne hf hb
  let l (n : ℕ) := φ (n * (-1 : ℝ)) a
  let r (n : ℕ) := φ (n * (1 : ℝ)) b
  obtain ⟨x,hx,xl,xr⟩ := A.join_samples (a := l) (b := u)
    (by simp [l,φ.map_zero_apply,hu])
    (fun n => A.before_flow φ hφ a _ _ (by push_cast; linarith)) huo
  obtain ⟨y,hy,yl,yr⟩ := A.join_samples (a := v) (b := r)
    (by simp [r,φ.map_zero_apply,hv]) hvo
    (fun n => A.before_flow φ hφ b _ _ (by push_cast; linarith))
  obtain ⟨c,hc',_,n,hn⟩ := A.cross_samples hC x hx
    (by simp only [xl]; exact A.sampled_no_limit φ hφ hC (by norm_num : (-1 : ℝ) ≠ 0) a)
    (by simp only [xr]; exact hue)
  obtain ⟨d,hd,⟨m,hm⟩,_⟩ := A.cross_samples hC y hy
    (by simp only [yl]; exact hve)
    (by simp only [yr]; exact A.sampled_no_limit φ hφ hC one_ne_zero b)
  rw [xr] at hn
  rw [yl] at hm
  exact A.achronal_of_timelikeCauchy φ hφ (A.orbit_endless_unconditional φ hφ) hC c hc' d hd
    ((hn.trans (hup n)).trans ((hvp m).trans hm))

end PseudoRiemannian.Penrose.SpacetimeAtlas
