import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Pointwise composition on continuous paths

On the open set of paths valued in an open domain, composition preserves
finite differentiability. The derivative acts by pointwise evaluation of
the derivative of the original map.
-/

noncomputable section

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology
open scoped ContDiff

local notation "J" => Set.Icc (0 : ℝ) 1

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Pointwise postcomposition, extended by zero if the result is not continuous. -/
def pathOperator (f : E → F) (u : C(J, E)) : C(J, F) := by
  classical
  exact if h : Continuous (fun t => f (u t)) then ⟨_, h⟩ else 0

theorem pathOperator_apply (f : E → F) (u : C(J, E))
    (hf : Continuous (fun t => f (u t))) (t : J) : pathOperator f u t = f (u t) := by
  simp [pathOperator, hf]

private theorem isOpen_path_mem {s : Set E} (hs : IsOpen s) :
    IsOpen {u : C(J, E) | ∀ t, u t ∈ s} := by
  simpa only [range_subset_iff] using
    (ContinuousMap.isOpen_setOfPred_range_subset (X := J) hs)

theorem eventually_path_mem {s : Set E} (hs : IsOpen s) {u : C(J, E)} (hu : ∀ t, u t ∈ s) :
    ∀ᶠ v in 𝓝 u, ∀ t, v t ∈ s :=
  (isOpen_path_mem hs).mem_nhds hu

private theorem pathOperator_continuous {f : E → F} {s : Set E} (hf : ContinuousOn f s) :
    ContinuousOn (pathOperator f) {u : C(J, E) | ∀ t, u t ∈ s} := by
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  refine (hf.comp (s := {u : C(J, E) | ∀ t, u t ∈ s} ×ˢ (univ : Set J))
    (show Continuous (fun p : C(J, E) × J => p.1 p.2) from continuous_eval).continuousOn
    (fun p hp => hp.1 p.2)).congr ?_
  intro p hp
  exact pathOperator_apply _ _ (hf.comp_continuous p.1.continuous hp.1) _

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

private def pathLinear : C(J, E →L[ℝ] F) →L[ℝ] C(J, E) →L[ℝ] C(J, F) := by
  let B : C(J, E →L[ℝ] F) →ₗ[ℝ] C(J, E) →ₗ[ℝ] C(J, F) :=
    { toFun := fun A =>
        { toFun := fun v => ⟨fun t => A t (v t), A.continuous.clm_apply v.continuous⟩
          map_add' := by intros; ext; simp
          map_smul' := by intros; ext; simp }
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  refine LinearMap.mkContinuous₂ (E := C(J, E →L[ℝ] F)) (F := C(J, E)) (G := C(J, F))
    (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) B 1 ?_
  intro A v
  rw [one_mul]
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg v))).mpr fun t => ?_
  exact ((A t).le_opNorm (v t)).trans (mul_le_mul (A.norm_coe_le_norm t) (v.norm_coe_le_norm t)
    (norm_nonneg _) (norm_nonneg _))

private theorem pathOperator_deriv {f : E → F} {s : Set E} (hs : IsOpen s)
    (hf : DifferentiableOn ℝ f s) (hd : ContinuousOn (fderiv ℝ f) s)
    {u : C(J, E)} (hu : ∀ t, u t ∈ s) :
    HasFDerivAt (pathOperator f) (pathLinear (pathOperator (fderiv ℝ f) u)) u := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let D := pathOperator (fderiv ℝ f)
  have hD : ContinuousAt D u :=
    (pathOperator_continuous hd).continuousAt ((isOpen_path_mem hs).mem_nhds hu)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((eventually_path_mem hs hu).and (hD.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)))
  filter_upwards [Metric.ball_mem_nhds u hr] with v hv
  have hm : ∀ t, v t ∈ s := (hball hv).1
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg (v - u)))).mpr fun t => ?_
  change ‖pathOperator f v t - pathOperator f u t - D u t (v t - u t)‖ ≤ ε * ‖v - u‖
  rw [pathOperator_apply _ _ (hf.continuousOn.comp_continuous v.continuous hm),
    pathOperator_apply _ _ (hf.continuousOn.comp_continuous u.continuous hu)]
  have hdval : ∀ (w : C(J, E)), (∀ i, w i ∈ s) → D w t = fderiv ℝ f (w t) :=
    fun w hw => pathOperator_apply _ _ (hd.comp_continuous w.continuous hw) t
  -- Translating the whole path by x - u t places x at time t. This transfers
  -- the single radius from path space to every ball around a point of u.
  have loc : ∀ x ∈ Metric.ball (u t) r, x ∈ s ∧ ‖fderiv ℝ f x - D u t‖ ≤ ε := by
    intro x hx
    let w := u + ContinuousMap.const J (x - u t)
    have hw : w ∈ Metric.ball u r := by
      rw [Metric.mem_ball, dist_eq_norm, show w - u = ContinuousMap.const J (x - u t) by
        simp [w]]
      apply (ContinuousMap.norm_lt_iff _ hr).mpr
      intro i
      simpa only [ContinuousMap.const_apply, ← dist_eq_norm] using Metric.mem_ball.mp hx
    have hwx : w t = x := by simp [w]
    have hwmem : ∀ i, w i ∈ s := (hball hw).1
    have hwd : dist (D w) (D u) < ε := (hball hw).2
    rw [← hwx, ← hdval w hwmem, ← dist_eq_norm]
    exact ⟨hwmem t, (ContinuousMap.dist_apply_le_dist t).trans hwd.le⟩
  refine le_trans ((convex_ball (u t) r).norm_image_sub_le_of_norm_fderiv_le'
    (fun x hx => hf.differentiableAt (hs.mem_nhds (loc x hx).1))
    (fun x hx => (loc x hx).2) (Metric.mem_ball_self hr)
    ((ContinuousMap.dist_apply_le_dist t).trans_lt (Metric.mem_ball.mp hv))) ?_
  exact mul_le_mul_of_nonneg_left ((v - u).norm_coe_le_norm t) hε.le

private theorem pathOperator_succ {f : E → F} {s : Set E} (hs : IsOpen s)
    {n : ℕ∞ω} (hn : n ≠ ω) (hf : ContDiffOn ℝ (n + 1) f s)
    (ih : ContDiffOn ℝ n (pathOperator (fderiv ℝ f)) {u : C(J, E) | ∀ t, u t ∈ s}) :
    ContDiffOn ℝ (n + 1) (pathOperator f) {u : C(J, E) | ∀ t, u t ∈ s} := by
  obtain ⟨hfd, _, hd⟩ := (contDiffOn_succ_iff_fderiv_of_isOpen hs).mp hf
  have h := fun {u : C(J, E)} (hu : ∀ t, u t ∈ s) =>
    pathOperator_deriv hs hfd hd.continuousOn hu
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_path_mem hs)).mpr
  refine ⟨fun u hu => (h hu).differentiableAt.differentiableWithinAt, fun hω => (hn hω).elim, ?_⟩
  refine ContDiffOn.congr (f := fun u => pathLinear (pathOperator (fderiv ℝ f) u))
    ?_ (fun u hu => (h hu).fderiv)
  exact ContDiffOn.continuousLinearMap_comp (G := C(J, E) →L[ℝ] C(J, F))
    (F := C(J, E →L[ℝ] F)) (pathLinear (E := E) (F := F)) ih

/-- A C² map on an open set induces a C² map near every path with values in it. -/
theorem pathOperator_smooth {f : E → F} {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 2 f s) {u : C(J, E)} (hu : ∀ t, u t ∈ s) :
    ContDiffAt ℝ 2 (pathOperator f) u := by
  have hd : ContDiffOn ℝ 1 (fderiv ℝ f) s := hf.fderiv_of_isOpen hs le_rfl
  apply ContDiffOn.contDiffAt _ ((isOpen_path_mem hs).mem_nhds hu)
  apply pathOperator_succ hs (n := 1) (by simp) hf
  apply pathOperator_succ hs (n := 0) (by simp) hd
  exact contDiffOn_zero.mpr (pathOperator_continuous
    (hd.fderiv_of_isOpen hs (m := 0) (by simp)).continuousOn)

end PseudoRiemannian.Penrose.SpacetimeAtlas
