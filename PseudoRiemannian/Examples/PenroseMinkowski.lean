import Mathlib.Order.Monotone.Union
import PseudoRiemannian.Matter.EnergyConditions.ClassicalCompleteness
import PseudoRiemannian.Solutions.Minkowski

/-!
# A null-complete model for the intrinsic Penrose interface

The constant Lorentzian form on ℝ⁴ gives the usual Minkowski chart and the
constant future observer e₀. Affine lines solve the geodesic equation in
every smooth chart. Each constant-time slice is Cauchy for the piecewise
timelike crossing condition. The time-zero slice is noncompact.

Both Penrose comparisons therefore preclude a compact trapped surface
in this spacetime. This tests the spacetime and causal hypotheses.
The trapping hypothesis necessarily fails in this model.

Adapted from the referee's Minkowski example.
-/

noncomputable section

namespace PseudoRiemannian.Penrose.Minkowski

open C4Metric
open Bundle Set Filter Topology
open scoped ContDiff Manifold Matrix

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "I" => 𝓘(ℝ, V)
local notation "Iₛ" => 𝓘(ℝ, B)
local notation "Bilin" => (V →L[ℝ] V →L[ℝ] ℝ)
local notation "T" => TangentSpace I

/-! ## Minkowski metric and time orientation -/

/-- The Minkowski bilinear form diag(-1,1,1,1) on the model space. -/
def mink : Bilin :=
  ∑ a : Fin 4, sigDiag 3 (-1) a • (ContinuousLinearMap.proj a : V →L[ℝ] ℝ).smulRight
    (ContinuousLinearMap.proj a : V →L[ℝ] ℝ)

theorem mink_apply (v w : V) : mink v w = ∑ a, sigDiag 3 (-1) a * v a * w a := by
  simp [mink, mul_assoc, mul_comm, mul_left_comm]

theorem mink_coordinates (v w : V) : mink v w = -(v 0 * w 0) + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 := by
  rw [mink_apply, Fin.sum_univ_four]
  have h1 : sigDiag 3 (-1) 1 = 1 := sigDiag_succ 3 (-1) 0
  have h2 : sigDiag 3 (-1) 2 = 1 := sigDiag_succ 3 (-1) 1
  have h3 : sigDiag 3 (-1) 3 = 1 := sigDiag_succ 3 (-1) 2
  rw [sigDiag_zero, h1, h2, h3]
  ring

/-- The constant tangent-bundle form. -/
def minkForm (p : V) : T p →L[ℝ] T p →L[ℝ] ℝ := mink

theorem minkForm_lorentz : LorentzSignature minkForm := by
  intro p
  refine ⟨ContinuousLinearEquiv.refl ℝ V, fun v w => ?_⟩
  exact mink_apply v w

theorem minkForm_smooth : ContMDiff I (ModelWithCorners.prod I 𝓘(ℝ, Bilin)) 4
    (fun p => TotalSpace.mk' Bilin p (minkForm p)) := by
  intro x
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  convert contMDiffAt_const (c := mink) using 1
  ext y v w
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, minkForm]
  rfl

/-- Minkowski space as a `C4Metric` on the model space `Fin 4 → ℝ`. -/
def metric : C4Metric V := C4Metric.ofLorentzSignature minkForm minkForm_lorentz minkForm_smooth

theorem metric_form (p : V) (v w : T p) : metric.form p v w = mink v w := rfl

theorem minkowski_lorentz : LorentzSignature metric.form := minkForm_lorentz

/-- The unit time vector e₀. -/
def e0 : V := Pi.single 0 1

private theorem continuous_const_section (v : V) :
    Continuous (fun p : V => (⟨p, v⟩ : TangentBundle I V)) := by
  have h : ContMDiff I (ModelWithCorners.tangent I) 4
      (fun y : V => (⟨y, v⟩ : TangentBundle I V)) := fun x =>
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr (contDiffAt_const (c := v))
  exact h.continuous

/-- The time orientation W = e₀. -/
def W0 : metric.TimeOrientation where
  field _ := e0
  continuous := continuous_const_section e0
  timelike p := by
    show mink e0 e0 < 0
    rw [mink_coordinates]
    simp [e0]

/-! ## Flatness in the identity chart -/

local notation "R0" => OpenPartialHomeomorph.refl V

theorem refl_mem : (R0) ∈ IsManifold.maximalAtlas I ∞ V :=
  IsManifold.chart_mem_maximalAtlas (0 : V)

private theorem val_refl (he : (R0) ∈ IsManifold.maximalAtlas I ∞ V) (x : V) (i j : Fin 4) :
    (metric.chart (R0) he).val x i j = mink (Pi.single i 1) (Pi.single j 1) := by
  show mink (mfderiv I I (R0).symm x (Pi.single i 1)) (mfderiv I I (R0).symm x (Pi.single j 1)) = _
  have hid : (⇑((R0).symm) : V → V) = id := rfl
  rw [hid, mfderiv_id]
  rfl

/-- In standard coordinates the intrinsic metric agrees with the existing
four-dimensional Minkowski chart metric. -/
theorem chart_refl (he : (R0) ∈ IsManifold.maximalAtlas I ∞ V) :
    metric.chart (R0) he = PseudoRiemannian.minkowski 3 := by
  refine MetricField.ext rfl ?_
  funext x i j
  rw [val_refl he, mink_apply, PseudoRiemannian.minkowski, DiagonalMetric.toMetricField_val_apply]
  have hs : sigDiag 3 (-1) i = (minkowskiDiag 3).diag i x := rfl
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst j
      simp [hs]
    · simp [h]
  · intro k _ hki
    simp [Pi.single_apply, hki]
  · simp

theorem minkowski_ricciAt (p : V) (v : T p) : metric.ricciAt p v = 0 := by
  show MetricField.contract02 (metric.chart (R0) (IsManifold.chart_mem_maximalAtlas p)).ricci p
    (mfderiv I I (R0) p v) (mfderiv I I (R0) p v) = 0
  simp [MetricField.contract02, chart_refl, minkowski_ricci_zero]

/-- In particular, the null Ricci convergence hypothesis holds with equality. -/
theorem minkowski_nullRicci : metric.NullRicciConvergence := by
  intro p v _
  rw [minkowski_ricciAt]

/-! ## Future null completeness -/

/-- The straight line through `p` with velocity `u`. -/
def line (p u : V) (r : ℝ) : V := p + r • u

private theorem line_zero (p u : V) : line p u 0 = p := by simp [line]

private theorem line_hasDerivAt (p u : V) (t : ℝ) : HasDerivAt (line p u) u t := by
  have h := ((hasDerivAt_id t).smul_const u).const_add p
  rw [one_smul] at h
  exact h

private theorem line_contDiff (p u : V) : ContDiff ℝ ⊤ (line p u) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

theorem line_mfderiv (p u : V) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (line p u) t (1 : ℝ) = u := by
  have h : mfderiv 𝓘(ℝ, ℝ) I (line p u) t (1 : ℝ) = deriv (line p u) t := by
    rw [mfderiv_eq_fderiv]; rfl
  rw [h, (line_hasDerivAt p u t).deriv]

private theorem line_geodesic_refl (he : (R0) ∈ IsManifold.maximalAtlas I ∞ V) (p u : V) (t : ℝ) :
    (metric.chart (R0) he).IsGeodesicAt ((R0) ∘ line p u) t := by
  intro lam
  have hcomp : (fun s => ((R0) ∘ line p u) s lam) = fun s => p lam + s * u lam := by
    funext s
    simp [line]
  have hd : deriv (fun s : ℝ => p lam + s * u lam) = fun _ => u lam := by
    funext s
    exact (((hasDerivAt_id s).mul_const (u lam)).const_add (p lam)).deriv.trans (one_mul _)
  have hacc : curveAcc ((R0) ∘ line p u) lam t = 0 := by
    unfold curveAcc
    rw [hcomp, iteratedDeriv_succ, iteratedDeriv_one, hd]
    simp
  rw [hacc]
  simp [chart_refl, minkowski_christoffel_zero]

theorem line_geodesic (p u : V) (t : ℝ) (e : OpenPartialHomeomorph V V)
    (he : e ∈ IsManifold.maximalAtlas I ∞ V) (hs : line p u t ∈ e.source) :
    (metric.chart e he).IsGeodesicAt (e ∘ line p u) t :=
  metric.geodesicAt_change_chart (line_contDiff p u).continuous.continuousAt (R0) refl_mem
    (mem_univ _) ((line_contDiff p u).contDiffAt.of_le (by norm_cast))
    (line_geodesic_refl refl_mem p u t) e he hs

/-- Affine lines with future null velocity solve the global initial value problem. -/
theorem minkowski_futureNullComplete : metric.FutureNullComplete W0 := by
  intro p u hn hf
  refine ⟨line p u, line_zero p u, line_mfderiv p u 0, fun r _ => ?_⟩
  refine ⟨contMDiffAt_iff_contDiffAt.mpr ((line_contDiff p u).contDiffAt.of_le (by norm_cast)),
    ?_, ?_, fun e he hs => line_geodesic p u r e he hs⟩
  · erw [line_mfderiv]; exact hn
  · erw [line_mfderiv]; exact hf

/-- Every event has a normalized null tangent, so the initial value
problem in `minkowski_futureNullComplete` has actual input data. -/
theorem minkowski_exists_futureNull (p : V) :
    ∃ u : T p, metric.form p u u = 0 ∧ metric.form p u (W0.field p) = -1 := by
  let u : V := ![1, 1, 0, 0]
  refine ⟨u, ?_, ?_⟩
  · change mink u u = 0
    norm_num [mink_coordinates, u]
  · change mink u e0 = -1
    norm_num [mink_coordinates, u, e0]

/-! ## The noncompact Cauchy slice -/

/-- Through any event the time axis is an inextendible test curve for
`TimelikeCauchy`. Its time coordinate recovers the parameter up to translation. -/
theorem minkowski_timeAxis (p : V) :
    metric.PiecewiseTimelike W0 (line p e0) ∧
    (∀ x : V, ¬ Tendsto (line p e0) atBot (𝓝 x)) ∧
    (∀ x : V, ¬ Tendsto (line p e0) atTop (𝓝 x)) ∧
    Function.Injective (line p e0) := by
  have ht : ∀ t, line p e0 t 0 = p 0 + t := by simp [line, e0]
  refine ⟨⟨(line_contDiff p e0).continuous, fun n => .single ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨by linarith, line p e0, 1, 0, one_pos, fun t _ => ?_, fun t _ => by simp⟩
    refine ⟨contMDiffAt_iff_contDiffAt.mpr ((line_contDiff p e0).contDiffAt.of_le
      (by norm_cast)), ?_⟩
    dsimp only
    erw [line_mfderiv]
    exact ⟨W0.timelike _, W0.timelike _⟩
  · intro x hx
    have h := (tendsto_pi_nhds.mp hx 0).eventually (Ioi_mem_nhds (show x 0 - 1 < x 0 by linarith))
    obtain ⟨t, ht₁, ht₂⟩ := (h.and (eventually_lt_atBot (x 0 - p 0 - 1))).exists
    change x 0 - 1 < line p e0 t 0 at ht₁
    linarith [ht t]
  · intro x hx
    have h := (tendsto_pi_nhds.mp hx 0).eventually (Iio_mem_nhds (show x 0 < x 0 + 1 by linarith))
    obtain ⟨t, ht₁, ht₂⟩ := (h.and (eventually_gt_atTop (x 0 - p 0 + 1))).exists
    change line p e0 t 0 < x 0 + 1 at ht₁
    linarith [ht t]
  · intro s t h
    exact add_left_cancel ((ht s).symm.trans ((congrFun h 0).trans (ht t)))

/-- The `t = 0` slice. -/
def slice0 : Set V := {x | x 0 = 0}

/-- No constant-time slice is compact, since its spatial coordinates are unbounded. -/
theorem slice_noncompact (a : ℝ) : NoncompactSpace {x : V | x 0 = a} := by
  rw [← not_compactSpace_iff]
  intro hc
  have hK : IsCompact {x : V | x 0 = a} := isCompact_iff_compactSpace.mpr hc
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let x : V := fun i => if i = 1 then R + 1 else a
  have hx : x ∈ {y : V | y 0 = a} := by simp [x]
  have h1 : ‖x 1‖ ≤ ‖x‖ := norm_le_pi_norm x 1
  have h2 : x 1 = R + 1 := by simp [x]
  rw [h2, Real.norm_eq_abs] at h1
  linarith [hR x hx, le_abs_self (R + 1)]

instance slice0_noncompact : NoncompactSpace slice0 := slice_noncompact 0

/-- Coordinate projection. -/
private def pr (j : Fin 4) : V →L[ℝ] ℝ := ContinuousLinearMap.proj j

@[simp] private theorem pr_apply (j : Fin 4) (v : V) : pr j v = v j := rfl

/-- Linear functionals positive on future timelike vectors. -/
private def FuturePos (ℓ : V →L[ℝ] ℝ) : Prop := ∀ v : V, mink v v < 0 → mink v e0 < 0 → 0 < ℓ v

private theorem futurePos_time : FuturePos (pr 0) := by
  intro v _ h2
  rw [mink_coordinates] at h2
  simp [e0] at h2
  simpa using h2

private theorem futurePos_sub (i : Fin 3) :
    FuturePos (pr 0 - pr i.succ) := by
  intro v h1 h2
  rw [mink_coordinates] at h1 h2
  simp [e0] at h2
  show 0 < v 0 - v i.succ
  rw [sub_pos]
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]

private theorem futurePos_add (i : Fin 3) :
    FuturePos (pr 0 + pr i.succ) := by
  intro v h1 h2
  rw [mink_coordinates] at h1 h2
  simp [e0] at h2
  show 0 < v 0 + v i.succ
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]

private theorem piece_strictMono {ℓ : V →L[ℝ] ℝ} (hℓ : FuturePos ℓ) {f : ℝ → V} {a b : ℝ}
    (h : metric.TimelikePieceOn W0 f a b) : a < b ∧ StrictMonoOn (ℓ ∘ f) (Icc a b) := by
  obtain ⟨hab, γ, m, d, hm, hγ, heq⟩ := h
  refine ⟨hab, ?_⟩
  have hderiv : ∀ s ∈ Icc (m * a + d) (m * b + d),
      HasDerivAt (ℓ ∘ γ) (ℓ (deriv γ s)) s ∧ 0 < ℓ (deriv γ s) := by
    intro s hs
    have ht : (s - d) / m ∈ Icc a b := by
      constructor
      · rw [le_div_iff₀ hm]; linarith [hs.1]
      · rw [div_le_iff₀ hm]; linarith [hs.2]
    have hs' : m * ((s - d) / m) + d = s := by field_simp; ring
    have hT := hγ _ ht
    rw [hs'] at hT
    obtain ⟨hc, hv1, hv2⟩ := hT
    have hdiff : DifferentiableAt ℝ γ s :=
      (contMDiffAt_iff_contDiffAt.mp hc).differentiableAt (by norm_num)
    have hvel : mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) = deriv γ s := by
      rw [mfderiv_eq_fderiv]; rfl
    refine ⟨ℓ.hasFDerivAt.comp_hasDerivAt s hdiff.hasDerivAt, hℓ _ ?_ ?_⟩
    · have h := hv1
      erw [hvel] at h
      exact h
    · have h := hv2
      erw [hvel] at h
      exact h
  have hmono : StrictMonoOn (ℓ ∘ γ) (Icc (m * a + d) (m * b + d)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro s hs
      exact (hderiv s hs).1.continuousAt.continuousWithinAt
    · intro s hs
      have hs := interior_subset hs
      rw [(hderiv s hs).1.deriv]
      exact (hderiv s hs).2
  intro x hx y hy hxy
  have hmem (z : ℝ) (hz : z ∈ Icc a b) : m * z + d ∈ Icc (m * a + d) (m * b + d) :=
    ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
  simp only [Function.comp_apply]
  rw [heq hx, heq hy]
  exact hmono (hmem x hx) (hmem y hy) (by nlinarith)

private theorem chain_strictMono {g : ℝ → ℝ} {P : ℝ → ℝ → Prop}
    (hP : ∀ a b, P a b → a < b ∧ StrictMonoOn g (Icc a b)) {a b : ℝ}
    (h : Relation.ReflTransGen P a b) : a ≤ b ∧ StrictMonoOn g (Icc a b) := by
  induction h with
  | refl =>
    refine ⟨le_rfl, ?_⟩
    rw [Icc_self]
    exact fun x hx y hy hxy => absurd ((show x = _ from hx).trans (show y = _ from hy).symm) hxy.ne
  | tail _ hbc ih =>
    obtain ⟨hab, h1⟩ := ih
    obtain ⟨hbc', h2⟩ := hP _ _ hbc
    refine ⟨hab.trans hbc'.le, ?_⟩
    have := h1.union h2 (isGreatest_Icc hab) (isLeast_Icc hbc'.le)
    rwa [Icc_union_Icc_eq_Icc hab hbc'.le] at this

private theorem strictMono_of_unit {g : ℝ → ℝ} (h : ∀ n : ℤ, StrictMonoOn g (Icc (n : ℝ) (n + 1))) :
    StrictMono g := by
  have hk : ∀ (n : ℤ) (k : ℕ), StrictMonoOn g (Icc (n : ℝ) (n + k)) := by
    intro n k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, add_zero, Icc_self]
      exact fun x hx y hy hxy => absurd ((show x = _ from hx).trans (show y = _ from hy).symm) hxy.ne
    | succ k ih =>
      have h2 := h (n + k)
      push_cast at h2
      have hle : (n : ℝ) ≤ n + k := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have := ih.union h2 (isGreatest_Icc hle) (isLeast_Icc (by linarith))
      rw [Icc_union_Icc_eq_Icc hle (by linarith)] at this
      push_cast
      rwa [← add_assoc]
  intro x y hxy
  obtain ⟨N, hN⟩ := exists_nat_ge (max |x| |y|)
  have hx := abs_le.mp ((le_max_left _ _).trans hN)
  have hy := abs_le.mp ((le_max_right _ _).trans hN)
  have := hk (-(N : ℤ)) (2 * N)
  push_cast at this
  exact this ⟨hx.1, by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩ hxy

private theorem piecewise_strictMono {ℓ : V →L[ℝ] ℝ} (hℓ : FuturePos ℓ) {f : ℝ → V}
    (hf : metric.PiecewiseTimelike W0 f) : StrictMono (ℓ ∘ f) :=
  strictMono_of_unit fun n =>
    (chain_strictMono (fun _ _ h => piece_strictMono hℓ h) (hf.2 n)).2

/-- Convergence at `+∞` of a curve whose time and light-cone coordinates are monotone and
whose time coordinate is bounded above. -/
private theorem converges_of_bdd {F : ℝ → V}
    (h0 : Monotone (fun t => F t 0))
    (hp : ∀ i : Fin 3, Monotone (fun t => F t 0 + F t i.succ))
    (hm : ∀ i : Fin 3, Monotone (fun t => F t 0 - F t i.succ))
    (hb : BddAbove (range fun t => F t 0)) : ∃ x, Tendsto F atTop (𝓝 x) := by
  have tt := tendsto_atTop_ciSup h0 hb
  obtain ⟨Bd, hB⟩ := hb
  have hB' : ∀ t, F t 0 ≤ Bd := fun t => hB ⟨t, rfl⟩
  have hc : ∀ j, ∃ c, Tendsto (fun t => F t j) atTop (𝓝 c) := by
    intro j
    refine Fin.cases ⟨_, tt⟩ (fun i => ?_) j
    have bp : BddAbove (range fun t => F t 0 + F t i.succ) := by
      refine ⟨max (F 0 0 + F 0 i.succ) (2 * Bd - (F 0 0 - F 0 i.succ)), ?_⟩
      rintro _ ⟨t, rfl⟩
      rcases le_total t 0 with ht | ht
      · exact (hp i ht).trans (le_max_left _ _)
      · have := hm i ht
        simp only at this
        exact le_max_of_le_right (by linarith [hB' t])
    have tp := tendsto_atTop_ciSup (hp i) bp
    refine ⟨_, (tp.sub tt).congr fun t => ?_⟩
    ring
  choose c hc using hc
  exact ⟨c, tendsto_pi_nhds.mpr hc⟩

private theorem mono_of_futurePos {f : ℝ → V} (hf : metric.PiecewiseTimelike W0 f) :
    StrictMono (fun t => f t 0) ∧
      (∀ i : Fin 3, StrictMono (fun t => f t 0 + f t i.succ)) ∧
      (∀ i : Fin 3, StrictMono (fun t => f t 0 - f t i.succ)) :=
  ⟨piecewise_strictMono futurePos_time hf,
    fun i => piecewise_strictMono (futurePos_add i) hf,
    fun i => piecewise_strictMono (futurePos_sub i) hf⟩

private theorem unbounded_above {f : ℝ → V} (hf : metric.PiecewiseTimelike W0 f)
    (hend : ∀ x : V, ¬ Tendsto f atTop (𝓝 x)) : ¬ BddAbove (range fun t => f t 0) := by
  intro hb
  obtain ⟨h0, hp, hm⟩ := mono_of_futurePos hf
  obtain ⟨x, hx⟩ := converges_of_bdd h0.monotone (fun i => (hp i).monotone)
    (fun i => (hm i).monotone) hb
  exact hend x hx

private theorem unbounded_below {f : ℝ → V} (hf : metric.PiecewiseTimelike W0 f)
    (hend : ∀ x : V, ¬ Tendsto f atBot (𝓝 x)) : ¬ BddBelow (range fun t => f t 0) := by
  intro hb
  obtain ⟨h0, hp, hm⟩ := mono_of_futurePos hf
  let F : ℝ → V := fun t => -f (-t)
  have hF0 : Monotone (fun t => F t 0) := fun s t hst => by
    simp only [F, Pi.neg_apply, neg_le_neg_iff]
    exact h0.monotone (neg_le_neg hst)
  have hFp : ∀ i : Fin 3, Monotone (fun t => F t 0 + F t i.succ) := fun i s t hst => by
    have := (hp i).monotone (neg_le_neg hst)
    simp only [F, Pi.neg_apply] at this ⊢
    linarith
  have hFm : ∀ i : Fin 3, Monotone (fun t => F t 0 - F t i.succ) := fun i s t hst => by
    have := (hm i).monotone (neg_le_neg hst)
    simp only [F, Pi.neg_apply] at this ⊢
    linarith
  obtain ⟨Bd, hB⟩ := hb
  have hFb : BddAbove (range fun t => F t 0) := by
    refine ⟨-Bd, ?_⟩
    rintro _ ⟨t, rfl⟩
    have := hB ⟨-t, rfl⟩
    simp only [F, Pi.neg_apply]
    linarith
  obtain ⟨x, hx⟩ := converges_of_bdd hF0 hFp hFm hFb
  apply hend (-x)
  have h2 : Tendsto (fun t => -F (-t)) atBot (𝓝 (-x)) := (hx.comp tendsto_neg_atBot_atTop).neg
  refine h2.congr fun t => ?_
  simp [F]

/-- Every constant-time slice is crossed exactly once by each inextendible
future piecewise timelike curve. -/
theorem minkowski_timelikeCauchy_slice (a : ℝ) : metric.TimelikeCauchy W0 {p | p 0 = a} := by
  intro f hf hbot htop
  have hτ := (mono_of_futurePos hf).1
  have hcont : Continuous fun t => f t 0 := (continuous_apply 0).comp hf.1
  obtain ⟨_, ⟨tb, rfl⟩, htb⟩ := not_bddAbove_iff.mp (unbounded_above hf htop) a
  obtain ⟨_, ⟨ta, rfl⟩, hta⟩ := not_bddBelow_iff.mp (unbounded_below hf hbot) a
  have hab : ta ≤ tb := (hτ.lt_iff_lt.mp (hta.trans htb)).le
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨hta.le, htb.le⟩
  refine ⟨t, ht0, fun s hs => hτ.injective ?_⟩
  exact (show f s 0 = a from hs).trans ht0.symm

/-- In particular, the noncompact slice at time zero is a Cauchy set. -/
theorem minkowski_timelikeCauchy_slice0 : metric.TimelikeCauchy W0 slice0 :=
  minkowski_timelikeCauchy_slice 0

/-! ## Consequences for compact embedded surfaces -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace B S] [IsManifold Iₛ 3 S]
  [Nonempty S] [CompactSpace S]
  (embed : S → V) (he : Topology.IsEmbedding embed) (hr : ContMDiff Iₛ I 3 embed)
  (hpos : metric.Spacelike embed)

/-- The direct comparison rules out compact trapped surfaces in Minkowski space. -/
theorem minkowski_no_trapped_surface_direct :
    ¬ metric.NegativeNormalizedExpansions minkowski_lorentz W0 embed he hr hpos := by
  intro htrap
  exact metric.penrose_not_complete_direct W0 minkowski_lorentz embed he hr hpos
    minkowski_timelikeCauchy_slice0 minkowski_nullRicci htrap minkowski_futureNullComplete

/-- The optical comparison yields the same obstruction in Minkowski space. -/
theorem minkowski_no_trapped_surface_optical :
    ¬ metric.NegativeNormalizedExpansions minkowski_lorentz W0 embed he hr hpos := by
  intro htrap
  exact metric.penrose_not_complete_optical W0 minkowski_lorentz embed he hr hpos
    minkowski_timelikeCauchy_slice0 minkowski_nullRicci htrap minkowski_futureNullComplete

end PseudoRiemannian.Penrose.Minkowski
