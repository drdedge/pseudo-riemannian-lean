import PseudoRiemannian.Matter.EnergyConditions.PenroseInitial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Penrose comparison by a traced null index form

A boundary generator may be supplied with a nonnegative traced index form
instead of regular optical fields along its length. We derive the affine
length estimate from the linear test function. The sign of the index form
is a geometric input here, not a consequence proved from maximality.
-/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology ContDiff

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {K : Type*} {N : NullData A K} {a : K} {γ : ℝ → ℝ × X} {T r : ℝ}

local notation "V" => (Fin 4 → ℝ)

/-- Evaluate Ricci on the velocity in any chart at the given point.
On a geodesic segment the chart choice is immaterial. -/
noncomputable def SplitAtlas.ricciAlong (A : SplitAtlas X ι) (γ : ℝ → ℝ × X) (r : ℝ) : ℝ :=
  let i := (A.cover (γ r)).choose
  let c := A.coord i ∘ γ
  ∑ μ, ∑ ν, (A.atlas.chart i).ricci μ ν (c r) * deriv c r μ * deriv c r ν

private theorem contract_pullback (J : Matrix (Fin 4) (Fin 4) ℝ) (R : Fin 4 → Fin 4 → ℝ)
    (v : V) :
    (∑ i, ∑ j, (∑ α, ∑ β, J α i * J β j * R α β) * v i * v j) =
      ∑ α, ∑ β, R α β * (∑ i, v i * J α i) * (∑ j, v j * J β j) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  conv_lhs =>
    arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Ricci contracted with the tangent is invariant across a change of charts. -/
theorem NullData.Segment.ricciAlong_eq (h : N.Segment a γ T) (hr : r ∈ Icc 0 T)
    (j : ι) (hj : γ r ∈ (A.coord j).source) :
    let c := A.coord j ∘ γ
    A.ricciAlong γ r =
      ∑ μ, ∑ ν, (A.atlas.chart j).ricci μ ν (c r) * deriv c r μ * deriv c r ν := by
  intro c
  let i := (A.cover (γ r)).choose
  have hi : γ r ∈ (A.coord i).source := (A.cover (γ r)).choose_spec
  let d := A.coord i ∘ γ
  let τ := A.atlas.transition i j
  have hx : d r ∈ τ.overlap := A.overlap i j _ hi hj
  obtain ⟨hγ, hc⟩ := h.2.2 r hr
  have hv (α : Fin 4) : deriv c r α =
      ∑ μ, deriv d r μ * jacobian τ.toFun (d r) α μ := by
    have hd : DifferentiableAt ℝ d r := (hc i hi).1.differentiableAt (by norm_num)
    have hΦ : DifferentiableAt ℝ (fun y => τ.toFun y α) (d r) :=
      ((contDiffOn_pi.mp τ.smooth α).contDiffAt (τ.isOpen_overlap.mem_nhds hx)).differentiableAt
        (by norm_num)
    have hcomp := hΦ.hasFDerivAt.comp_hasDerivAt r hd.hasDerivAt
    have he : (fun t => c t α) =ᶠ[𝓝 r] (fun y => τ.toFun y α) ∘ d := by
      filter_upwards [hγ ((A.coord i).open_source.mem_nhds hi),
        hγ ((A.coord j).open_source.mem_nhds hj)] with s hsi hsj
      exact congrFun (A.change i j _ hsi hsj).symm α
    have hd' : DifferentiableAt ℝ c r := (hc j hj).1.differentiableAt (by norm_num)
    rw [← (hasDerivAt_pi.mp hd'.hasDerivAt α).deriv, (hcomp.congr_of_eventuallyEq he).deriv]
    have hv : deriv d r = ∑ μ, deriv d r μ • Pi.single μ (1 : ℝ) := by
      ext ν
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun μ _ => by rw [map_smul, smul_eq_mul]; rfl
  change (∑ μ, ∑ ν, (A.atlas.chart i).ricci μ ν (d r) * deriv d r μ * deriv d r ν) = _
  have he : τ.toFun (d r) = c r := A.change i j _ hi hj
  simp_rw [τ.ricci_eq hx (A.atlas.smooth_chart j), he, hv]
  exact contract_pullback _ (fun α β => (A.atlas.chart j).ricci α β (c r)) _

theorem NullData.Segment.continuousOn_ricciAlong (h : N.Segment a γ T) :
    ContinuousOn (A.ricciAlong γ) (Icc 0 T) := by
  intro r hr
  obtain ⟨i, hi⟩ := A.cover (γ r)
  let c := A.coord i ∘ γ
  let g := A.atlas.chart i
  have hx : c r ∈ g.domain := by
    change A.coord i (γ r) ∈ (A.atlas.chart i).domain
    rw [← A.target]
    exact (A.coord i).map_source hi
  have hc : ContDiffAt ℝ 2 c r := ((h.2.2 r hr).2 i hi).1
  have hd : ContinuousAt (deriv c) r :=
    ((hc.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))).continuousAt
  have hv (μ : Fin 4) : ContinuousAt (fun s => deriv c s μ) r :=
    (continuous_apply μ).continuousAt.comp hd
  have hR : ContinuousAt (fun s => ∑ μ, ∑ ν, g.ricci μ ν (c s) * deriv c s μ * deriv c s ν) r := by
    unfold ContinuousAt
    refine tendsto_finsetSum _ fun μ _ => tendsto_finsetSum _ fun ν _ => ?_
    have hg : g.IsSmooth (0 + 2) := by simpa using A.atlas.smooth_chart i
    have hRic := (g.contDiffOn_ricci (k := 0) hg μ ν).continuousOn.continuousAt
      (g.isOpen_domain.mem_nhds hx)
    exact ((hRic.comp hc.continuousAt).mul (hv μ)).mul (hv ν)
  apply hR.continuousWithinAt.congr_of_eventuallyEq_of_mem _ hr
  filter_upwards [self_mem_nhdsWithin,
    (h.2.2 r hr).1.continuousWithinAt ((A.coord i).open_source.mem_nhds hi)] with t ht hti
  exact h.ricciAlong_eq ht i hti

theorem NullData.Segment.ricciAlong_nonneg (h : N.Segment a γ T)
    (hn : A.NullConvergence) (hr : r ∈ Icc 0 T) : 0 ≤ A.ricciAlong γ r := by
  obtain ⟨i, hi⟩ := A.cover (γ r)
  have hx := (A.coord i).map_source hi
  rw [A.target] at hx
  rw [h.ricciAlong_eq hr i hi]
  exact (A.atlas.chart i).ricci_null_nonneg_of_nec (Λ := 0) (κ := 1)
    (fun μ ν => by simp) (hn i _ hx) ((h.2.2 r hr).2 i hi).2.2.1

/-- The two screen directions give the coefficient two. The initial
boundary term has the sign of the expansion defined by ∇k on the surface. -/
noncomputable def tracedIndexForm (R : ℝ → ℝ) (T θ₀ : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ r in (0 : ℝ)..T, 2 * (deriv f r) ^ 2 - R r * f r ^ 2) +
    θ₀ * f 0 ^ 2

private theorem tracedIndexForm_linear (R : ℝ → ℝ) (T θ₀ : ℝ) :
    tracedIndexForm R T θ₀ (fun r => T - r) =
      (∫ r in (0 : ℝ)..T, 2 - R r * (T - r) ^ 2) + θ₀ * T ^ 2 := by
  have hd (r : ℝ) : deriv (fun u => T - u) r = -1 := ((hasDerivAt_id' r).const_sub T).deriv
  simp only [tracedIndexForm, hd, neg_sq, one_pow, mul_one, sub_zero]

/-- Exact value of the linear test when Ricci vanishes on the tangent. -/
theorem tracedIndexForm_zero_linear (T θ₀ : ℝ) :
    tracedIndexForm (fun _ => 0) T θ₀ (fun r => T - r) = 2 * T + θ₀ * T ^ 2 := by
  rw [tracedIndexForm_linear]
  simp only [zero_mul, sub_zero, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem tracedIndexForm_linear_le {R : ℝ → ℝ} (hT : 0 ≤ T) (hc : ContinuousOn R (Icc 0 T))
    (hn : ∀ r ∈ Icc 0 T, 0 ≤ R r) (θ₀ : ℝ) :
    tracedIndexForm R T θ₀ (fun r => T - r) ≤ 2 * T + θ₀ * T ^ 2 := by
  have hf : ContinuousOn (fun r => 2 - R r * (T - r) ^ 2) (Icc 0 T) :=
    continuousOn_const.sub (hc.mul ((continuousOn_const.sub continuousOn_id).pow 2))
  rw [← tracedIndexForm_zero_linear, tracedIndexForm_linear, tracedIndexForm_linear]
  simp only [zero_mul, sub_zero]
  refine add_le_add_left ?_ _
  exact intervalIntegral.integral_mono_on hT (hf.intervalIntegrable_of_Icc hT)
    intervalIntegrable_const (fun _ hr => sub_le_self _ <| mul_nonneg (hn _ hr) (sq_nonneg _))

/-- The variational hypothesis tests scalar profiles vanishing at the endpoint.
No expansion field or congruence along the open segment enters this condition. -/
def SplitAtlas.NonnegativeIndex (A : SplitAtlas X ι) (γ : ℝ → ℝ × X) (T θ₀ : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → f T = 0 → 0 ≤ tracedIndexForm (A.ricciAlong γ) T θ₀ f

/-- The trial profile T − r gives 0 ≤ 2T + θ₀ T² under null convergence. -/
theorem generator_bound_of_index (hn : A.NullConvergence) (h : N.Segment a γ T)
    (hT : 0 ≤ T) {θ₀ : ℝ} (hneg : θ₀ < 0) (hi : A.NonnegativeIndex γ T θ₀) :
    T ≤ -2 / θ₀ := by
  rcases hT.eq_or_lt with rfl | ht
  · exact (div_pos_of_neg_of_neg (by norm_num) hneg).le
  have htest := hi (fun r => T - r) (contDiff_const.sub contDiff_id) (sub_self _)
  have hle := htest.trans (tracedIndexForm_linear_le ht.le h.continuousOn_ricciAlong
    (fun _ hr => h.ricciAlong_nonneg hn hr) θ₀)
  apply (le_div_iff_of_neg hneg).mpr
  apply le_of_mul_le_mul_left _ ht
  linarith only [hle]

/-- The compactness contradiction for a compact family of initial data
whose boundary generators have nonnegative traced index. -/
theorem incomplete_from_index [TopologicalSpace K] [CompactSpace K]
    [PreconnectedSpace X] [NoncompactSpace X] (ht : A.TimelikeLines) (htime : A.Temporal)
    (hn : A.NullConvergence) (N : NullData A K) (θ₀ : K → ℝ) (hc : Continuous θ₀)
    (htrap : ∀ a, θ₀ a < 0) (C : Set (ℝ × X)) (hcompact : IsCompact C) (hne : C.Nonempty)
    (hgen : ∀ q ∈ frontier (A.future C), ∃ a γ t, 0 ≤ t ∧ N.Segment a γ t ∧
      γ t = q ∧ A.NonnegativeIndex γ t (θ₀ a))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (lift : SprayLift N E) :
    ∃ a, (∃ s > 0, ∃ γ, N.Segment a γ s) ∧ ∀ η, ¬N.Segment a η (-2 / θ₀ a) := by
  obtain ⟨F, hflow, heval⟩ := lift.exists_continuous_flow
  have hb : Continuous (fun a => -2 / θ₀ a) :=
    continuous_const.div hc (fun a => (htrap a).ne)
  have hp := A.future_proper htime hcompact hne
  have hcov : ∀ q ∈ frontier (A.future C),
      ∃ a t, t ∈ Icc 0 (-2 / θ₀ a) ∧ F (a, t) = q := by
    intro q hq
    obtain ⟨a, γ, t, ht, hs, he, hi⟩ := hgen q hq
    exact ⟨a, t, ⟨ht, generator_bound_of_index hn hs ht (htrap a) hi⟩, (heval a γ t ht hs).trans he⟩
  obtain ⟨a, r, hr, hmiss⟩ := exists_missing_time (A.future_vertical ht _)
    (A.future_nonempty ht hne) hp hb hflow hcov
  exact ⟨a, exists_short_null_segment N a, fun η hη => hmiss ⟨hr.1, η, hη.restrict hr.2⟩⟩

namespace Surface.InitialNormals

variable {S : Type*} [TopologicalSpace S] {L : Surface A S} (D : L.InitialNormals)

/-- Boundary generation with a variational condition in place of regular
optics on the generator. No bound on the affine time is assumed. -/
def GeneratesBoundaryByIndex : Prop :=
  ∀ q ∈ frontier (A.future (range L.embed)), ∃ a γ t, 0 ≤ t ∧ D.data.Segment a γ t ∧
    γ t = q ∧ A.NonnegativeIndex γ t (D.expansion a)

/-- Conditional null incompleteness via the traced index form. -/
theorem incomplete_of_trapped_index [CompactSpace S] [Nonempty S]
    [PreconnectedSpace X] [NoncompactSpace X] (ht : A.TimelikeLines) (htime : A.Temporal)
    (hn : A.NullConvergence) (θ₀ : S × Bool → ℝ) (htrace : θ₀ = D.expansion)
    (hc : Continuous θ₀) (htrap : ∀ a, θ₀ a < 0) (hgen : D.GeneratesBoundaryByIndex)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (lift : SprayLift D.data E) :
    ∃ a, (∃ s > 0, ∃ γ, D.data.Segment a γ s) ∧
      ∀ η, ¬D.data.Segment a η (-2 / θ₀ a) := by
  refine incomplete_from_index ht htime hn D.data θ₀ hc htrap (range L.embed)
    (isCompact_range L.embedding.continuous) (range_nonempty L.embed) ?_ lift
  rw [htrace]
  exact hgen

end Surface.InitialNormals

end PseudoRiemannian.Penrose
