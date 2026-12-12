import PseudoRiemannian.Matter.EnergyConditions.PenroseGlobalExistence
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Continuation through a regular endpoint

A two-sided chart solution at the endpoint agrees with the preceding
solution to its left by local uniqueness for the spray ODE. Hence one
can continue any segment that is regular at its final time.
-/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {K : Type*} {N : NullData A K} {k : K} {f g : ℝ → ℝ × X} {t r : ℝ}

/-- The geodesic and null conditions are local in the parameter. -/
theorem SplitAtlas.RegularNullAt.congr (hf : A.RegularNullAt f r)
    (h : g =ᶠ[𝓝 r] f) : A.RegularNullAt g r := by
  obtain ⟨hc, hgeo⟩ := hf
  refine ⟨hc.congr_of_eventuallyEq h, ?_⟩
  intro i hi
  have h' := h.fun_comp (A.coord i)
  have hv (j : Fin 4) :
      curveVel (A.coord i ∘ g) j r = curveVel (A.coord i ∘ f) j r :=
    (h'.fun_comp (fun x => x j)).deriv_eq
  have ha (j : Fin 4) :
      curveAcc (A.coord i ∘ g) j r = curveAcc (A.coord i ∘ f) j r :=
    (h'.fun_comp (fun x => x j)).iteratedDeriv_eq 2
  rw [h.eq_of_nhds] at hi
  obtain ⟨hr, hg, hn, hne⟩ := hgeo i hi
  refine ⟨hr.congr_of_eventuallyEq h', ?_, ?_, ?_⟩
  · intro j
    simp only [ha, hv, h'.eq_of_nhds]
    exact hg j
  · simpa only [h'.deriv_eq, h'.eq_of_nhds] using hn
  · rwa [h'.deriv_eq]


private theorem agree_left (ht : 0 < t) (hf : ∀ r ∈ Icc 0 t, A.RegularNullAt f r)
    (hg : ∀ᶠ r in 𝓝 t, A.RegularNullAt g r)
    (i : ι) (hi : f t ∈ (A.coord i).source) (he : g t = f t)
    (hd : HasDerivAt (A.coord i ∘ g) (deriv (A.coord i ∘ f) t) t) :
    ∀ᶠ r in 𝓝 t, r ≤ t → g r = f r := by
  let e := A.coord i
  let c := e ∘ f
  let d := e ∘ g
  let x := phaseCurve c
  let y := phaseCurve d
  let v := chartSpray (A.atlas.chart i)
  have ht0 : t ∈ Icc 0 t := right_mem_Icc.mpr ht.le
  have hi' : g t ∈ e.source := by rw [he]; exact hi
  have hx := (hf t ht0).2 i hi
  have hy := hg.self_of_nhds.2 i hi'
  have hxy : y t = x t := by
    refine Prod.ext (congrArg e he) (funext fun μ => ?_)
    exact (hasDerivAt_pi.mp hd μ).deriv.trans
      (hasDerivAt_pi.mp (hx.1.differentiableAt (by norm_num)).hasDerivAt μ).deriv.symm
  have hmem : (x t).1 ∈ (A.atlas.chart i).domain := by
    rw [← A.target]; exact e.map_source hi
  obtain ⟨L, D, hD, hL⟩ :=
    (chartSpray_smooth (p := x t) (A.atlas.smooth_chart i) hmem).exists_lipschitzOnWith
  have hxc : ContinuousAt x t := (phaseCurve_hasDerivAt hx.1 hx.2.1).continuousAt
  have hyc : ContinuousAt y t := (phaseCurve_hasDerivAt hy.1 hy.2.1).continuousAt
  have hev : ∀ᶠ r in 𝓝 t, 0 < r ∧ A.RegularNullAt g r ∧ f r ∈ e.source ∧
      g r ∈ e.source ∧ x r ∈ D ∧ y r ∈ D := by
    rw [← hxy] at hD
    filter_upwards [lt_mem_nhds ht, hg, (hf t ht0).1 (e.open_source.mem_nhds hi),
      hg.self_of_nhds.1 (e.open_source.mem_nhds hi'), hxc (by rwa [← hxy]), hyc hD]
      with r hr hr' h1 h2 h3 h4
    exact ⟨hr, hr', h1, h2, h3, h4⟩
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hev
  let l := (a + t) / 2
  have hlt : l < t := by unfold l; linarith [hab.1]
  have hs (r : ℝ) (hr : r ∈ Icc l t) := hsub
    (show r ∈ Ioo a b from ⟨by unfold l at hr; linarith [hab.1,hr.1], hr.2.trans_lt hab.2⟩)
  have hx' (r : ℝ) (hr : r ∈ Icc l t) : HasDerivAt x (v (x r)) r := by
    obtain ⟨h1, h2, _⟩ := (hf r ⟨(hs r hr).1.le, hr.2⟩).2 i (hs r hr).2.2.1
    exact phaseCurve_hasDerivAt h1 h2
  have hy' (r : ℝ) (hr : r ∈ Icc l t) : HasDerivAt y (v (y r)) r := by
    obtain ⟨h1, h2, _⟩ := (hs r hr).2.1.2 i (hs r hr).2.2.2.1
    exact phaseCurve_hasDerivAt h1 h2
  have heq : EqOn y x (Icc l t) := ODE_solution_unique_of_mem_Icc_left
    (v := fun _ => v) (s := fun _ => D) (fun _ _ => hL)
    (fun r hr => (hy' r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hy' r (Ioc_subset_Icc_self hr)).hasDerivWithinAt)
    (fun r hr => (hs r (Ioc_subset_Icc_self hr)).2.2.2.2.2)
    (fun r hr => (hx' r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hx' r (Ioc_subset_Icc_self hr)).hasDerivWithinAt)
    (fun r hr => (hs r (Ioc_subset_Icc_self hr)).2.2.2.2.1) hxy
  filter_upwards [lt_mem_nhds hlt] with r hr hrt
  have hr' : r ∈ Icc l t := ⟨hr.le, hrt⟩
  exact e.injOn (hs r hr').2.2.2.1 (hs r hr').2.2.1 (congrArg Prod.fst (heq hr'))

/-- Any finite segment satisfying the equation at the endpoint can be
continued for some positive additional duration. -/
theorem NullData.Segment.extend {a : K} {γ : ℝ → ℝ × X} {T : ℝ}
    (h : N.Segment a γ T) (hT : 0 ≤ T) : ∃ U > T, ∃ η, N.Segment a η U := by
  rcases hT.eq_or_lt with rfl | ht
  · exact exists_short_null_segment N a
  obtain ⟨i, hi⟩ := A.cover (γ T)
  have hx := (h.2.2 T (right_mem_Icc.mpr ht.le)).2 i hi
  obtain ⟨g, he, hd, hg⟩ := exists_local_null_geodesic A i T (γ T) hi
    (deriv (A.coord i ∘ γ) T) hx.2.2.2 hx.2.2.1
  have hl := agree_left (A := A) ht h.2.2 hg i hi he hd
  obtain ⟨x, y, hxy, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hg
  let U := (T + y) / 2
  have hU : T < U := by unfold U; linarith [hxy.2]
  have hy : U < y := by unfold U; linarith [hxy.2]
  let η := fun r => if r < T then γ r else g r
  have hbefore (r : ℝ) (hr : r < T) : η =ᶠ[𝓝 r] γ :=
    (gt_mem_nhds hr : ∀ᶠ s in 𝓝 r, s < T).mono fun _ hs => ite_eq_left hs
  have hafter (r : ℝ) (hr : T ≤ r) : η =ᶠ[𝓝 r] g := by
    rcases hr.eq_or_lt with rfl | hrt
    · filter_upwards [hl] with u hu
      unfold η
      split
      · rename_i hu'
        exact (hu hu'.le).symm
      · rfl
    · filter_upwards [lt_mem_nhds hrt] with u hu
      exact ite_eq_right (not_lt.mpr hu.le)
  refine ⟨U, hU, η, (hbefore 0 ht).eq_of_nhds.trans h.1,
    h.2.1.congr_of_eventuallyEq ((hbefore 0 ht).fun_comp (A.coord (N.index a))), ?_⟩
  intro r hr
  rcases lt_or_ge r T with hrt | hrt
  · exact SplitAtlas.RegularNullAt.congr (A := A)
      (h.2.2 r ⟨hr.1, hrt.le⟩) (hbefore r hrt)
  · have hr' : A.RegularNullAt g r := hsub ⟨hxy.1.trans_le hrt, hr.2.trans_lt hy⟩
    exact hr'.congr (hafter r hrt)


end PseudoRiemannian.Penrose
