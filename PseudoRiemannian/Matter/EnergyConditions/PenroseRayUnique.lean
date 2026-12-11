import PseudoRiemannian.Matter.EnergyConditions.PenroseGlobalSpray

/-!
# Local uniqueness of geodesic rays

Normalize the two affine intervals to unit length. Multiplying a velocity
by the length multiplies the acceleration by its square. Thus both
normalized lifts solve the same chart spray ODE.
-/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology ContDiff

local notation "V" => (Fin 4 → ℝ)


private noncomputable def normalizedPhase (c : ℝ → V) (a s t : ℝ) : V × V :=
  (c (a + s * t), s • (phaseCurve c (a + s * t)).2)

private theorem accel_smul (g : MetricField 4) (x v : V) (s : ℝ) :
    (chartSpray g (x, s • v)).2 = s • (s • (chartSpray g (x, v)).2) := by
  funext i
  simp only [chartSpray, Pi.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum]
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem normalizedPhase_trajectory {g : MetricField 4} {c : ℝ → V}
    {a s : ℝ} (hs : 0 ≤ s)
    (h : ∀ r ∈ Icc a (a + s), c r ∈ g.domain ∧ ContDiffAt ℝ 2 c r ∧ g.IsGeodesicAt c r) :
    Trajectory (g.domain ×ˢ univ) (chartSpray g) (normalizedPhase c a s) 1 := by
  intro t ht
  have hr : a + s * t ∈ Icc a (a + s) :=
    ⟨le_add_of_nonneg_right (mul_nonneg hs ht.1),
     add_le_add_right (by simpa using mul_le_mul_of_nonneg_left ht.2 hs) a⟩
  obtain ⟨hx, hc, hg⟩ := h _ hr
  have hd : HasDerivAt (fun r => a + s * r) s t := by
    simpa using ((hasDerivAt_id' t).const_mul s).const_add a
  have hp := (phaseCurve_hasDerivAt hc hg).scomp t hd
  have hpos := (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivAt t hp
  have hvel := (ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp_hasDerivAt t hp
  have ha : (chartSpray g (normalizedPhase c a s t)).2 =
      s • (s • (chartSpray g (phaseCurve c (a + s * t))).2) :=
    accel_smul g _ _ s
  refine ⟨⟨hx, mem_univ _⟩, ?_⟩
  let q := chartSpray g (normalizedPhase c a s t)
  change HasDerivAt (normalizedPhase c a s) (q.1, (chartSpray g (normalizedPhase c a s t)).2) t
  rw [ha]
  exact hpos.prodMk (hvel.const_smul s)

private theorem normalized_start (f : ℝ → V) (t s : ℝ) (hf : ContDiffAt ℝ 2 f t) :
    normalizedPhase f t s 0 = (f t, s • deriv f t) := by
  unfold normalizedPhase
  rw [mul_zero, add_zero]
  have h : (phaseCurve f t).2 = deriv f t := by
    funext i
    exact (hasDerivAt_pi.mp (hf.differentiableAt (by norm_num)).hasDerivAt i).deriv
  rw [h]

private theorem same_chart_endpoint (g : MetricField 4) (h2 : g.IsSmooth 2)
    (f k : ℝ → V) (t u s c : ℝ) (hs : 0 < s) (hc : 0 < c)
    (hf : ∀ r ∈ Icc t (t + s), f r ∈ g.domain ∧ ContDiffAt ℝ 2 f r ∧ g.IsGeodesicAt f r)
    (hk : ∀ r ∈ Icc u (u + s * c), k r ∈ g.domain ∧ ContDiffAt ℝ 2 k r ∧ g.IsGeodesicAt k r)
    (he : f t = k u) (hv : deriv f t = c • deriv k u) :
    f (t + s) = k (u + s*c) := by
  have hs' := mul_pos hs hc
  have h0 : normalizedPhase f t s 0 = normalizedPhase k u (s * c) 0 := by
    rw [normalized_start f _ _ (hf t (left_mem_Icc.mpr (le_add_of_nonneg_right hs.le))).2.1,
      normalized_start k _ _ (hk u (left_mem_Icc.mpr (le_add_of_nonneg_right hs'.le))).2.1,
      he, hv, mul_smul]
  have h1 := trajectory_endpoint_unique (Ω := g.domain ×ˢ (univ : Set V))
    (v := chartSpray g) (g.isOpen_domain.prod isOpen_univ)
    (fun _ hp => chartSpray_smooth h2 hp.1)
    (normalizedPhase_trajectory hs'.le hk) (normalizedPhase_trajectory hs.le hf) h0
  simpa only [normalizedPhase, mul_one] using congrArg Prod.fst h1

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

private theorem short_piece (A : SplitAtlas X ι) (i : ι) (γ : ℝ → ℝ × X)
    (t T : ℝ) (ht : t < T) (hi : γ t ∈ (A.coord i).source) (hg : ContinuousAt γ t) :
    ∃ d > 0, t + d ≤ T ∧ ∀ r ∈ Icc t (t + d), γ r ∈ (A.coord i).source := by
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (hg ((A.coord i).open_source.mem_nhds hi))
  let d := min (ε / 2) (T - t)
  refine ⟨d, lt_min (half_pos hε) (sub_pos.mpr ht), ?_, ?_⟩
  · linarith [show d ≤ T - t from min_le_right _ _]
  intro r hr
  apply hsub
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
  linarith [show d ≤ ε / 2 from min_le_left _ _, hr.2]

/-- Two chart geodesics through the same event, with positively proportional
initial velocities, agree again at a positive pair of affine times. -/
theorem local_ray_match (A : SplitAtlas X ι) (i : ι) (γ η : ℝ → ℝ × X)
    (t u T U : ℝ) (ht : t < T) (hu : u < U) (he : γ t = η u)
    (hi : γ t ∈ (A.coord i).source)
    (hg : ∀ r ∈ Icc t T, ContinuousAt γ r ∧ (γ r ∈ (A.coord i).source →
      ContDiffAt ℝ 2 (A.coord i ∘ γ) r ∧ (A.atlas.chart i).IsGeodesicAt (A.coord i ∘ γ) r))
    (hh : ∀ r ∈ Icc u U, ContinuousAt η r ∧ (η r ∈ (A.coord i).source →
      ContDiffAt ℝ 2 (A.coord i ∘ η) r ∧ (A.atlas.chart i).IsGeodesicAt (A.coord i ∘ η) r))
    (c : ℝ) (hc : 0 < c) (hv : deriv (A.coord i ∘ γ) t = c • deriv (A.coord i ∘ η) u) :
    ∃ r ∈ Ioc t T, ∃ s ∈ Ioc u U, γ r = η s := by
  obtain ⟨d, hd, hT, hd'⟩ := short_piece A i γ t T ht hi (hg t (left_mem_Icc.mpr ht.le)).1
  obtain ⟨e, he', hU, he''⟩ :=
    short_piece A i η u U hu (he ▸ hi) (hh u (left_mem_Icc.mpr hu.le)).1
  let s := min d (e / c)
  have hs : 0 < s := lt_min hd (div_pos he' hc)
  have hs' := mul_pos hs hc
  have hs1 : t + s ≤ t + d := by linarith [show s ≤ d from min_le_left _ _]
  have hs2 : u + s*c ≤ u + e := by
    linarith [(le_div_iff₀ hc).mp (show s ≤ e / c from min_le_right _ _)]
  refine ⟨t + s, ⟨lt_add_of_pos_right _ hs, hs1.trans hT⟩,
    u + s*c, ⟨lt_add_of_pos_right _ hs', hs2.trans hU⟩, ?_⟩
  apply (A.coord i).injOn (hd' _ ⟨le_add_of_nonneg_right hs.le, hs1⟩)
    (he'' _ ⟨le_add_of_nonneg_right hs'.le, hs2⟩)
  refine same_chart_endpoint _ (A.atlas.smooth_chart i) (A.coord i ∘ γ) (A.coord i ∘ η)
    t u s c hs hc ?_ ?_ (congrArg (A.coord i) he) hv
  · intro r hr
    have hm := hd' r (Icc_subset_Icc_right hs1 hr)
    refine ⟨?_, (hg r (Icc_subset_Icc_right (hs1.trans hT) hr)).2 hm⟩
    rw [← A.target]
    exact (A.coord i).map_source hm
  · intro r hr
    have hm := he'' r (Icc_subset_Icc_right hs2 hr)
    refine ⟨?_, (hh r (Icc_subset_Icc_right (hs2.trans hU) hr)).2 hm⟩
    rw [← A.target]
    exact (A.coord i).map_source hm


end PseudoRiemannian.Penrose
