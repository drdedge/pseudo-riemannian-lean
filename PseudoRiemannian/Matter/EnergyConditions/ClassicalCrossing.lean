import PseudoRiemannian.Matter.EnergyConditions.PenroseClassicalCausality

/-!
# Timelike and chronological tests for Cauchy crossing

Sampling a curve at the integers can miss excursions from a neighbourhood.
Instead choose increasing sample times on each half of the curve that retain
the absence of an endpoint. Timelike interpolation then tests crossing,
and the flow section transfers the crossing to the original curve.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- An endless tail admits an increasing sequence of sample times starting
at zero whose images have no limit. If the integer samples converge, alternate
late integer samples with excursions outside a neighbourhood of their limit. -/
private theorem endless_samples (f : ℝ → M) (h : ∀ z, ¬ Tendsto f atTop (𝓝 z)) :
    ∃ s : ℕ → ℝ, s 0 = 0 ∧ (∀ n, s n < s (n+1)) ∧
      ∀ z, ¬ Tendsto (fun n => f (s n)) atTop (𝓝 z) := by
  by_cases hc : ∃ y, Tendsto (fun n : ℕ => f n) atTop (𝓝 y)
  swap
  · exact ⟨fun n => n, by simp, fun n => by simp, fun z hz => hc ⟨z,hz⟩⟩
  obtain ⟨y,hy⟩ := hc
  obtain ⟨U,hU,hout⟩ : ∃ U ∈ 𝓝 y, ¬ ∀ᶠ t in atTop, f t ∈ U := by
    by_contra! hall
    exact h y (fun U hU => hall U hU)
  have step (t : ℝ) : ∃ r : ℝ, t + 1 < r ∧
      (f t ∈ U → f r ∉ U) ∧ (f t ∉ U → f r ∈ U ∧ ∃ k : ℕ, r = k) := by
    by_cases ht : f t ∈ U
    · obtain ⟨r,hr,hr'⟩ : ∃ r, f r ∉ U ∧ t+1 < r := by
        by_contra! he
        apply hout
        filter_upwards [eventually_gt_atTop (t+1)] with r hr
        exact by_contra fun hm => hr.not_ge (he r hm)
      exact ⟨r,hr',fun _ => hr,fun hn => (hn ht).elim⟩
    · obtain ⟨k,hk,hk'⟩ := ((hy.eventually hU).and
        (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (t+1)))).exists
      exact ⟨k,hk',fun hm => (ht hm).elim,fun _ => ⟨hk,k,rfl⟩⟩
  choose next hn using step
  let s : ℕ → ℝ := Nat.rec 0 fun _ t => next t
  have hs (n : ℕ) : s n + 1 < s (n+1) ∧
      (f (s n) ∈ U → f (s (n+1)) ∉ U) ∧
      (f (s n) ∉ U → f (s (n+1)) ∈ U ∧ ∃ k : ℕ, s (n+1) = k) := hn (s n)
  have hle (n : ℕ) : (n : ℝ) ≤ s n := by
    induction n with
    | zero => simp [s]
    | succ n ih => push_cast; linarith [(hs n).1]
  refine ⟨s,rfl,fun n => by linarith [(hs n).1],?_⟩
  intro z hz
  have late (W : Set M) (hW : W ∈ 𝓝 z) (N : ℕ) :
      ∃ n ≥ N, f (s n) ∉ U ∧ f (s (n+1)) ∈ W := by
    obtain ⟨m,hm⟩ := eventually_atTop.mp (hz.eventually hW)
    let n := max m N
    by_cases hu : f (s n) ∈ U
    · exact ⟨n+1,by omega,(hs n).2.1 hu,hm (n+1+1) (by omega)⟩
    · exact ⟨n,by omega,hu,hm (n+1) (by omega)⟩
  have he : z = y := by
    by_contra hne
    obtain ⟨W,V,hW,hV,hzW,hyV,hd⟩ := t2_separation hne
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hy.eventually (hV.mem_nhds hyV))
    obtain ⟨n,hn',hu,hw⟩ := late W (hW.mem_nhds hzW) N
    obtain ⟨k,hk⟩ := ((hs n).2.2 hu).2
    have hnk : n+1 ≤ k := by exact_mod_cast (hle (n+1)).trans_eq hk
    rw [hk] at hw
    exact Set.disjoint_left.mp hd hw (hN k (by omega))
  subst z
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hz.eventually hU)
  obtain ⟨n,hn',hu,_⟩ := late U hU N
  exact hu (hN n hn')

variable {ι : Type*} (A : SpacetimeAtlas M ι)

/-- For a complete timelike flow, crossing by locally finite piecewise C¹
timelike curves is equivalent to crossing by continuous strictly chronological
curves. Neither closedness of causality nor compactness of diamonds is used. -/
theorem timelikeCauchy_iff_section_of_flow (φ : Flow ℝ M)
    (hφ : ∀ p r, A.FutureTimelikeAt (fun t => φ t p) r)
    (ho : A.ConsistentTimeOrientation) (ht : A.ContinuousTimeCoframe) {C : Set M} :
    A.TimelikeCauchy C ↔ CauchySection A.Before C := by
  refine ⟨fun hC => ?_, A.timelikeCauchy_of_cauchySection⟩
  have D := A.flowSection_of_timelikeCauchy φ hφ (A.orbit_endless_unconditional φ hφ) ho ht hC
  intro γ hc hγ hp hf
  have hrev (z : M) : ¬ Tendsto (fun t => γ (-t)) atTop (𝓝 z) := by
    intro h
    apply hp z
    simpa only [Function.comp_def, neg_neg] using h.comp tendsto_neg_atBot_atTop
  obtain ⟨a,ha,ha',ha''⟩ := endless_samples _ hrev
  obtain ⟨b,hb,hb',hb''⟩ := endless_samples _ hf
  obtain ⟨x,hx,hl,hr⟩ := A.join_samples (a := fun n => γ (-(a n))) (b := fun n => γ (b n))
    (by simp [ha,hb]) (fun n => hγ _ _ (neg_lt_neg (ha' n))) (fun n => hγ _ _ (hb' n))
  obtain ⟨c,hc',⟨m,hm⟩,⟨n,hn⟩⟩ := A.cross_samples hC x hx
    (by simp only [hl]; exact ha'') (by simp only [hr]; exact hb'')
  rw [hl] at hm
  rw [hr] at hn
  have hleft : 0 < D.hit (γ (-(a m))) := (D.lt_hit_iff _ 0).mpr
    ⟨c,hc',by simpa only [φ.map_zero_apply] using hm⟩
  have hright : D.hit (γ (b n)) < 0 := (D.hit_lt_iff _ 0).mpr
    ⟨c,hc',by simpa only [φ.map_zero_apply] using hn⟩
  have hm' : 0 ≤ a m := ha ▸ (strictMono_nat_of_lt_succ ha').monotone (Nat.zero_le m)
  have hn' : 0 ≤ b n := hb ▸ (strictMono_nat_of_lt_succ hb').monotone (Nat.zero_le n)
  obtain ⟨t,_,ht'⟩ := intermediate_value_Icc' ((neg_nonpos.mpr hm').trans hn')
    (D.continuous_hit.comp hc).continuousOn ⟨hright.le,hleft.le⟩
  have htC := (D.hit_zero_iff _).mp ht'
  refine ⟨t,htC,fun s hs => ?_⟩
  rcases lt_trichotomy s t with hst | hst | hst
  · exact (D.achronal _ hs _ htC (hγ s t hst)).elim
  · exact hst
  · exact (D.achronal _ htC _ hs (hγ t s hst)).elim

open scoped Manifold ContDiff

/-- Equivalence of the two Cauchy tests on a time-oriented smooth spacetime. -/
theorem timelikeCauchy_iff_section [ChartedSpace (Fin 4 → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin 4 → ℝ) ∞ M] [SecondCountableTopology M]
    (hs : A.SmoothCover) (ho : A.ConsistentTimeOrientation)
    (ht : A.ContinuousTimeCoframe) {C : Set M} :
    A.TimelikeCauchy C ↔ CauchySection A.Before C := by
  obtain ⟨φ,hφ⟩ := A.exists_complete_timelike_flow_of_cover hs ho ht
  exact A.timelikeCauchy_iff_section_of_flow φ hφ ho ht

end PseudoRiemannian.Penrose.SpacetimeAtlas
