import PseudoRiemannian.Matter.EnergyConditions.ClassicalCompactLength

/-!
# Proper time for piecewise timelike curves

A finite chain of timelike pieces has an intrinsic proper time integral.
Inside a normal patch, the radial time increments telescope across corners.
-/

namespace PseudoRiemannian.Penrose.C4Metric

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold Interval

local notation "V" => (Fin 4 → ℝ)
local notation "I" => 𝓘(ℝ, V)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I ∞ M]
  (g : C4Metric M) (hg : LorentzSignature g.form) (W : g.TimeOrientation)

/-- The restriction of the timelike piece relation to a finite parameter interval. -/
abbrev PiecewiseTimelikeOn (f : ℝ → M) (a b : ℝ) : Prop :=
  Relation.ReflTransGen (g.TimelikePieceOn W f) a b

include hg in
private theorem futureTimelikeAt_affine {γ : ℝ → M} {t m d : ℝ}
    (hm : 0 < m) (hγ : g.FutureTimelikeAt W γ (m * t + d)) :
    g.FutureTimelikeAt W (fun s => γ (m * s + d)) t := by
  let A := g.canonicalSpacetimeAtlas hg W
  rw [g.futureTimelikeAt_iff hg W] at hγ ⊢
  let r := fun s : ℝ => m * s + d
  have hr : ContDiffAt ℝ 1 r t := by dsimp [r]; fun_prop
  have hr' : HasDerivAt r m t := by
    simpa [r] using (((hasDerivAt_id t).const_mul m).add_const d)
  have hcont : ContinuousAt γ (r t) := hγ.1
  refine ⟨(show ContinuousAt (γ ∘ r) t from hcont.comp hr.continuousAt), fun i hi => ?_⟩
  obtain ⟨hd, htim, hfut⟩ := hγ.2 i hi
  change ContDiffAt ℝ 1 ((A.coord i ∘ γ) ∘ r) t ∧
    (A.atlas.chart i).IsTimelike ((A.coord i ∘ γ) (r t)) (deriv ((A.coord i ∘ γ) ∘ r) t) ∧
    (A.coframe i).IsFutureDirected ((A.coord i ∘ γ) (r t)) (deriv ((A.coord i ∘ γ) ∘ r) t)
  have hv := ((hd.differentiableAt one_ne_zero).hasDerivAt.scomp t hr').deriv
  rw [hv]
  exact ⟨hd.comp t hr, htim.smul hm.ne', hfut.smul hm⟩

include hg in
private theorem timelikePiece_germ {f : ℝ → M} {a b : ℝ} (h : g.TimelikePieceOn W f a b) :
    ∃ γ, EqOn f γ (Icc a b) ∧ ∀ t ∈ Icc a b, g.FutureTimelikeAt W γ t := by
  obtain ⟨_, γ, m, d, hm, hγ, he⟩ := h
  exact ⟨_, he, fun t ht => g.futureTimelikeAt_affine hg W hm (hγ t ht)⟩

private theorem timelikePiece_restrict {f : ℝ → M} {a b s t : ℝ}
    (h : g.TimelikePieceOn W f a b) (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) :
    g.TimelikePieceOn W f s t := by
  obtain ⟨_, γ, m, d, hm, hγ, he⟩ := h
  exact ⟨hst, γ, m, d, hm, fun u hu => hγ u ⟨hs.trans hu.1, hu.2.trans ht⟩,
    he.mono (Icc_subset_Icc hs ht)⟩

theorem PiecewiseTimelikeOn.le {f : ℝ → M} {a b : ℝ} (h : g.PiecewiseTimelikeOn W f a b) : a ≤ b := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans h.1.le

/-- Every closed subinterval inherits the finite timelike subdivision. -/
theorem PiecewiseTimelikeOn.restrict {f : ℝ → M} {a b s t : ℝ}
    (h : g.PiecewiseTimelikeOn W f a b) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    g.PiecewiseTimelikeOn W f s t := by
  induction h generalizing s t with
  | refl => rw [le_antisymm hst (ht.trans hs)]
  | @tail b c hab hbc ih =>
    rcases hst.eq_or_lt with rfl | hst
    · exact .refl
    rcases le_or_gt b s with hbs | hsb
    · exact .single (g.timelikePiece_restrict W hbc hbs hst ht)
    rcases le_or_gt t b with htb | hbt
    · exact ih hs hst.le htb
    exact .tail (ih hs hsb.le le_rfl) (g.timelikePiece_restrict W hbc le_rfl hbt ht)

private theorem properSpeed_eqOn_open {f γ : ℝ → M} {a b : ℝ} (he : EqOn f γ (Icc a b)) :
    EqOn (g.properSpeed f) (g.properSpeed γ) (Ioo a b) := by
  intro t ht
  have h : f =ᶠ[𝓝 t] γ :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hx => he (Ioo_subset_Icc_self hx)
  let form (p : M) : V →L[ℝ] V →L[ℝ] ℝ := g.form p
  let vf : V := mfderiv 𝓘(ℝ, ℝ) I f t (1 : ℝ)
  let vγ : V := mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)
  have hv : vf = vγ := by
    dsimp only [vf, vγ]
    rw [h.mfderiv_eq]
    rfl
  change Real.sqrt (-form (f t) vf vf) = Real.sqrt (-form (γ t) vγ vγ)
  rw [h.eq_of_nhds, hv]

include hg in
private theorem timelikePiece_integrable {f : ℝ → M} {a b : ℝ} (h : g.TimelikePieceOn W f a b) :
    IntervalIntegrable (g.properSpeed f) volume a b := by
  obtain ⟨γ, he, hγ⟩ := g.timelikePiece_germ hg W h
  have hcont := g.properSpeed_continuousOn W hγ
  rw [← uIcc_of_le h.1.le] at hcont
  apply hcont.intervalIntegrable.congr_uIoo
  rw [uIoo_of_le h.1.le]
  exact (g.properSpeed_eqOn_open he).symm

include hg in
/-- The intrinsic proper speed is interval integrable across any finite set of corners. -/
theorem PiecewiseTimelikeOn.intervalIntegrable {f : ℝ → M} {a b : ℝ}
    (h : g.PiecewiseTimelikeOn W f a b) : IntervalIntegrable (g.properSpeed f) volume a b := by
  induction h with
  | refl => exact IntervalIntegrable.refl
  | tail _ h ih => exact ih.trans (g.timelikePiece_integrable hg W h)

private theorem piecewiseTimelike_radial_comparison {f : ℝ → M} {a b : ℝ}
    (h : g.PiecewiseTimelikeOn W f a b) {i : M} {D : Set V}
    (P : SpacetimeAtlas.NormalPatch ((g.canonicalSpacetimeAtlas hg W).atlas.chart i) D)
    (hc : (g.canonicalSpacetimeAtlas hg W).ContinuousTimeCoframe)
    {z : V} (hz : z ∈ D)
    (hsrc : MapsTo f (Icc a b) (chartAt V i).source)
    (hD : MapsTo (chartAt V i ∘ f) (Icc a b) D)
    (hs : z = chartAt V i (f a) ∨ (g.canonicalSpacetimeAtlas hg W).RadialFuture P z (chartAt V i (f a))) :
    (z = chartAt V i (f b) ∨ (g.canonicalSpacetimeAtlas hg W).RadialFuture P z (chartAt V i (f b))) ∧
    (∫ t in a..b, g.properSpeed f t) ≤
      (g.canonicalSpacetimeAtlas hg W).radialTime P z (chartAt V i (f b)) -
        (g.canonicalSpacetimeAtlas hg W).radialTime P z (chartAt V i (f a)) := by
  let A := g.canonicalSpacetimeAtlas hg W
  let e := chartAt V i
  let τ (t : ℝ) := A.radialTime P z (e (f t))
  change (z = e (f b) ∨ A.RadialFuture P z (e (f b))) ∧ (∫ t in a..b, g.properSpeed f t) ≤ τ b - τ a
  induction h with
  | refl => exact ⟨hs, by simp⟩
  | @tail b c hab hbc ih =>
    have hsub : Icc a b ⊆ Icc a c := Icc_subset_Icc_right hbc.1.le
    obtain ⟨hr, hlen⟩ := ih (hsrc.mono_left hsub) (hD.mono_left hsub)
    obtain ⟨γ, he, hγ⟩ := g.timelikePiece_germ hg W hbc
    have hmem (t : ℝ) (ht : t ∈ Icc b c) : t ∈ Icc a c := ⟨(PiecewiseTimelikeOn.le g W hab).trans ht.1, ht.2⟩
    have hsrc' : MapsTo γ (Icc b c) e.source := fun t ht => he ht ▸ hsrc (hmem t ht)
    have hD' : MapsTo (e ∘ γ) (Icc b c) D := fun t ht => by
      simpa only [Function.comp_apply, ← he ht] using hD (hmem t ht)
    have hd (t : ℝ) (ht : t ∈ Icc b c) : ContDiffAt ℝ 1 (e ∘ γ) t ∧
        (A.atlas.chart i).IsTimelike (e (γ t)) (deriv (e ∘ γ) t) ∧
        (A.coframe i).IsFutureDirected (e (γ t)) (deriv (e ∘ γ) t) :=
      ((g.futureTimelikeAt_iff hg W γ t).mp (hγ t ht)).2 i (hsrc' ht)
    have hbeg := he (left_mem_Icc.mpr hbc.1.le)
    have hend := he (right_mem_Icc.mpr hbc.1.le)
    have hs' : z = e (γ b) ∨ A.RadialFuture P z (e (γ b)) := by simpa only [← hbeg] using hr
    have hrad := A.radial_step (i := i) (a := b) (b := c) (c := e ∘ γ) P hc hz hbc.1 hD'
      (fun t ht => ⟨(hd t ht).1.differentiableAt one_ne_zero, (hd t ht).2⟩) hs'
    have hstep := A.properTime_le_radialTime_sub P hc hz hbc.1.le hD' hd hs'
    have hpiece : (∫ t in b..c, g.properSpeed f t) = A.properTime i (e ∘ γ) b c :=
      (intervalIntegral.integral_congr_Ioo_of_le hbc.1.le (g.properSpeed_eqOn_open he)).trans
        (g.integral_properSpeed_eq hg W hγ hbc.1.le i hsrc')
    have hlen' : (∫ t in b..c, g.properSpeed f t) ≤ τ c - τ b := by
      rw [hpiece]
      simpa only [τ, Function.comp_apply, ← hbeg, ← hend] using hstep
    refine ⟨.inr (hend.symm ▸ hrad), ?_⟩
    calc
      (∫ t in a..c, g.properSpeed f t) =
          (∫ t in a..b, g.properSpeed f t) + (∫ t in b..c, g.properSpeed f t) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (PiecewiseTimelikeOn.intervalIntegrable g hg W hab) (g.timelikePiece_integrable hg W hbc)).symm
      _ ≤ (τ b - τ a) + (τ c - τ b) := add_le_add hlen hlen'
      _ = τ c - τ a := by abel

/-- Radial time bounds intrinsic proper time even when a timelike competitor has corners. -/
theorem piecewiseTimelike_properTime_le_radialTime {f : ℝ → M} {a b : ℝ}
    (h : g.PiecewiseTimelikeOn W f a b) {i : M} {D : Set V}
    (P : SpacetimeAtlas.NormalPatch ((g.canonicalSpacetimeAtlas hg W).atlas.chart i) D)
    (hc : (g.canonicalSpacetimeAtlas hg W).ContinuousTimeCoframe)
    (hsrc : MapsTo f (Icc a b) (chartAt V i).source)
    (hD : MapsTo (chartAt V i ∘ f) (Icc a b) D) :
    (∫ t in a..b, g.properSpeed f t) ≤ (g.canonicalSpacetimeAtlas hg W).radialTime P
      (chartAt V i (f a)) (chartAt V i (f b)) := by
  have ha : chartAt V i (f a) ∈ D := hD (left_mem_Icc.mpr (PiecewiseTimelikeOn.le g W h))
  have hlen := (g.piecewiseTimelike_radial_comparison hg W h P hc ha hsrc hD (.inl rfl)).2
  simpa only [SpacetimeAtlas.radialTime, P.diagonal _ ha, MetricField.inner_zero_self,
    neg_zero, Real.sqrt_zero, sub_zero] using hlen

include hg in
theorem PiecewiseTimelikeOn.continuousOn {f : ℝ → M} {a b : ℝ}
    (h : g.PiecewiseTimelikeOn W f a b) : ContinuousOn f (Icc a b) := by
  induction h with
  | refl => rw [Icc_self]; exact continuousOn_singleton f a
  | @tail b c hab hbc ih =>
    obtain ⟨γ, he, hγ⟩ := g.timelikePiece_germ hg W hbc
    have hcont : ContinuousOn γ (Icc b c) :=
      fun t ht => (hγ t ht).1.continuousAt.continuousWithinAt
    rw [← Icc_union_Icc_eq_Icc (PiecewiseTimelikeOn.le g W hab) hbc.1.le]
    exact ih.union_of_isClosed (hcont.congr he) isClosed_Icc isClosed_Icc

theorem PiecewiseTimelikeOn.curveReaches {f : ℝ → M} {a b : ℝ}
    (h : g.PiecewiseTimelikeOn W f a b) : (g.canonicalSpacetimeAtlas hg W).CurveReaches (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    obtain ⟨γ, he, hγ⟩ := g.timelikePiece_germ hg W hbc
    have hstep := g.curveReaches_of_timelike hg W hγ b (left_mem_Icc.mpr hbc.1.le)
      c (right_mem_Icc.mpr hbc.1.le) hbc.1.le
    rw [← he (left_mem_Icc.mpr hbc.1.le), ← he (right_mem_Icc.mpr hbc.1.le)] at hstep
    exact ih.trans hstep

include hg in
private theorem exists_piecewise_local_length_bound (p : M) :
    ∃ U ∈ 𝓝 p, ∀ {a b : ℝ} {f : ℝ → M}, g.PiecewiseTimelikeOn W f a b →
      MapsTo f (Icc a b) U → (∫ t in a..b, g.properSpeed f t) < 1 := by
  let A := g.canonicalSpacetimeAtlas hg W
  obtain ⟨_, hm, _, ht⟩ := g.canonical_inputs hg W
  have hN : A.HasNormalNeighbourhoods := by
    apply SpacetimeAtlas.HasNormalVariations.hasNormalNeighbourhoods A
    apply A.hasNormalVariations_of_c3
    intro x
    obtain ⟨i, hw, hi⟩ := hm x
    exact ⟨i, MetricField.IsSmooth.of_le _ hw (by decide), hi⟩
  obtain ⟨U, hU, i, D, P, hi, hD, hshort⟩ := A.exists_short_patch hN p 1 zero_lt_one
  refine ⟨U, hU, fun {a b f} h hmap => ?_⟩
  have hab := PiecewiseTimelikeOn.le g W h
  exact (g.piecewiseTimelike_properTime_le_radialTime hg W h P ht
      (fun _ ht' => hi (hmap ht')) (hD.comp hmap)).trans_lt
    (hshort _ (hmap (left_mem_Icc.mpr hab)) _ (hmap (right_mem_Icc.mpr hab)))

variable [T2Space M] [SecondCountableTopology M] {C : Set M} (hC : g.TimelikeCauchy W C)

include hg hC in
/-- A compact set bounds the proper time of finite piecewise timelike curves
uniformly in the number and positions of their corners. -/
theorem piecewiseTimelike_length_bounded_on_compact {K : Set M} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ {a b : ℝ} {f : ℝ → M}, g.PiecewiseTimelikeOn W f a b →
      MapsTo f (Icc a b) K → (∫ t in a..b, g.properSpeed f t) ≤ (N : ℝ) := by
  let A := g.canonicalSpacetimeAtlas hg W
  obtain ⟨hs, hm, ho, ht⟩ := g.canonical_inputs hg W
  have hc := (g.timelikeCauchy_iff hg W C).mp hC
  choose U hU hlocal using g.exists_piecewise_local_length_bound hg W
  obtain ⟨N, hN⟩ := A.uniform_causal_subdivision ho ht hs hm hc hK U hU
  refine ⟨N, fun {a b f} h hk => ?_⟩
  obtain ⟨m, hM, s, h0, hb, hS⟩ := hN (PiecewiseTimelikeOn.le g W h) f
    (PiecewiseTimelikeOn.continuousOn g hg W h) hk fun r hr t ht' hrs =>
      PiecewiseTimelikeOn.curveReaches g hg W (PiecewiseTimelikeOn.restrict g W h hr.1 hrs ht'.2)
  have hmono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ m) : s i ≤ s j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (ih (by omega)).trans (hS j hj).1
  have hmem (i : ℕ) (hi : i ≤ m) : s i ∈ Icc a b :=
    ⟨h0.symm.trans_le (hmono 0 i (Nat.zero_le _) hi), (hmono i m hi le_rfl).trans_eq hb⟩
  have hsum (i : ℕ) (hi : i ≤ m) : (∫ t in a..s i, g.properSpeed f t) ≤ (i : ℝ) := by
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      obtain ⟨hle, p, hp⟩ := hS i hi
      have hl := PiecewiseTimelikeOn.restrict g W h le_rfl (hmem i (by omega)).1 (hmem i (by omega)).2
      have hr := PiecewiseTimelikeOn.restrict g W h (hmem i (by omega)).1 hle (hmem (i+1) hi).2
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (PiecewiseTimelikeOn.intervalIntegrable g hg W hl) (PiecewiseTimelikeOn.intervalIntegrable g hg W hr),
        Nat.cast_succ]
      exact add_le_add (ih (by omega)) (hlocal p hr hp).le
  exact (by simpa only [hb] using hsum m le_rfl :
    (∫ t in a..b, g.properSpeed f t) ≤ (m : ℝ)).trans (Nat.cast_le.mpr hM)

include hg hC in
/-- A pair of compact endpoint sets bounds the proper time of every finite piecewise timelike
curve joining them. -/
theorem piecewiseTimelike_length_bounded_between_compacts {P Q : Set M}
    (hP : IsCompact P) (hQ : IsCompact Q) :
    ∃ N : ℕ, ∀ {a b : ℝ} {f : ℝ → M}, g.PiecewiseTimelikeOn W f a b →
      f a ∈ P → f b ∈ Q → (∫ t in a..b, g.properSpeed f t) ≤ (N : ℝ) := by
  let A := g.canonicalSpacetimeAtlas hg W
  obtain ⟨hs, hm, ho, ht⟩ := g.canonical_inputs hg W
  have hc := (g.timelikeCauchy_iff hg W C).mp hC
  obtain ⟨N, hN⟩ := g.piecewiseTimelike_length_bounded_on_compact hg W hC
    (A.compact_diamond_sets hs hm ho ht hc hP hQ)
  refine ⟨N, fun {a b f} h hp hq => hN h fun t ht' => ?_⟩
  have hl := PiecewiseTimelikeOn.restrict g W h le_rfl ht'.1 ht'.2
  have hr := PiecewiseTimelikeOn.restrict g W h ht'.1 ht'.2 le_rfl
  exact ⟨f a, hp, f b, hq, PiecewiseTimelikeOn.curveReaches g hg W hl,
    PiecewiseTimelikeOn.curveReaches g hg W hr⟩

end PseudoRiemannian.Penrose.C4Metric
