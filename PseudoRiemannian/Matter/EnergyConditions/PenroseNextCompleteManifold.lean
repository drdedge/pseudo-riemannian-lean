import PseudoRiemannian.Matter.EnergyConditions.PenroseNextComplete
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-! # Uniform local existence for vector fields on manifolds -/

open Set Filter Function Metric Bundle
open scoped Topology Manifold ContDiff NNReal

namespace PseudoRiemannian.Penrose

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I 1 M] [BoundarylessManifold I M]
  {v : (x : M) → TangentSpace I x}

/-- The vector field as expressed in the extended chart centered at x. -/
noncomputable def integralChartField
    (v : (x : M) → TangentSpace I x) (x : M) (z : E) : E :=
  let y := (extChartAt I x).symm z
  tangentCoordChange I y x y (v y)

set_option backward.isDefEq.respectTransparency false in
/-- Picard–Lindelöf solutions retain a common lifetime and joint continuity
after applying the inverse extended chart. -/
theorem local_manifold_flow_of_picard (v : (x : M) → TangentSpace I x) (x : M)
    {ε : ℝ} (hε : 0 < ε) {a r L K : ℝ≥0} (hr : 0 < r)
    (hp : IsPicardLindelof (fun _ ↦ integralChartField v x)
      (tmin := 0 - ε) (tmax := 0 + ε) ⟨0, by simp [hε.le]⟩ (extChartAt I x x) a r L K) :
    ∃ ε > (0 : ℝ), ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ F : ℝ → M → M,
      ContinuousOn (uncurry F) (Ioo (-ε) ε ×ˢ U) ∧
      ∀ y ∈ U, F 0 y = y ∧ IsMIntegralCurveOn (fun t => F t y) v (Ioo (-ε) ε) := by
  let e := extChartAt I x
  have hx : e x ∈ interior e.target := I.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint
  obtain ⟨α, hα, hcont⟩ := hp.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hcenter := (hα _ (mem_closedBall_self hr'.le)).1
  have hdom : closedBall (e x) r ×ˢ Icc (0 - ε) (0 + ε) ∈ 𝓝 (e x, (0 : ℝ)) :=
    prod_mem_nhds (closedBall_mem_nhds _ hr') (Icc_mem_nhds (by linarith) (by linarith))
  have hca : ContinuousAt α (e x, 0) := (hcont _ (mem_of_mem_nhds hdom)).continuousAt hdom
  have him : α ⁻¹' interior e.target ∈ 𝓝 (e x, (0 : ℝ)) :=
    hca (isOpen_interior.mem_nhds (hcenter.symm ▸ hx))
  have hpull := Filter.inter_mem hdom him
  rw [nhds_prod_eq] at hpull
  obtain ⟨V, hV, W, hW, hsub⟩ := Filter.mem_prod_iff.mp hpull
  obtain ⟨V', hV'V, hV'o, hxV'⟩ := _root_.mem_nhds_iff.mp hV
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.mp hW
  let η := min ε δ
  have hη : 0 < η := lt_min hε hδ
  have htime : Ioo (-η) η ⊆ W := by
    intro t ht
    apply hδW
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    exact ⟨by linarith [ht.1, min_le_right ε δ], ht.2.trans_le (min_le_right ε δ)⟩
  let U := e.source ∩ e ⁻¹' V'
  have hU : IsOpen U := (continuousOn_extChartAt (I := I) x).isOpen_inter_preimage (isOpen_extChartAt_source x) hV'o
  have hxU : x ∈ U := ⟨mem_extChartAt_source x, hxV'⟩
  have hxy {y t} (hy : y ∈ U) (ht : t ∈ Ioo (-η) η) :
      (e y, t) ∈ (closedBall (e x) r ×ˢ Icc (0 - ε) (0 + ε)) ∩ α ⁻¹' interior e.target :=
    hsub ⟨hV'V hy.2, htime ht⟩
  let F (t : ℝ) (y : M) := e.symm (α (e y, t))
  refine ⟨η, hη, U, hU, hxU, F, ?_, ?_⟩
  · have hm : MapsTo (fun z : ℝ × M => z.2) (Ioo (-η) η ×ˢ U) e.source :=
      fun _ hz => hz.2.1
    have he : ContinuousOn (fun z : ℝ × M => (e z.2, z.1)) (Ioo (-η) η ×ˢ U) :=
      ((continuousOn_extChartAt (I := I) x).comp continuous_snd.continuousOn hm).prodMk
        continuous_fst.continuousOn
    exact (continuousOn_extChartAt_symm (I := I) x).comp
      (hcont.comp he (fun _ hz => (hxy hz.2 hz.1).1))
      (fun _ hz => interior_subset (hxy hz.2 hz.1).2)
  · intro y hy
    have hzero : (0 : ℝ) ∈ Ioo (-η) η := ⟨by linarith, hη⟩
    have hyball := (hxy hy hzero).1.1
    refine ⟨by dsimp [F]; rw [(hα _ hyball).1, e.left_inv hy.1], ?_⟩
    intro t ht
    let β : ℝ → E := fun t => α (e y, t)
    let z := e.symm (β t)
    have hsrc : z ∈ e.source := e.map_target (interior_subset (hxy hy ht).2)
    have htarget : β t ∈ interior e.target := (hxy hy ht).2
    have hte : t ∈ Ioo (0 - ε) (0 + ε) := by
      refine ⟨?_, ?_⟩ <;> linarith [ht.1, ht.2, min_le_left ε δ]
    have hβ := ((hα _ hyball).2 t (Ioo_subset_Icc_self hte)).hasDerivAt
      (Icc_mem_nhds hte.1 hte.2)
    have hβ' : HasDerivAt β (tangentCoordChange I z x z (v z)) t := by
      exact hβ
    apply HasMFDerivAt.hasMFDerivWithinAt
    refine ⟨(continuousAt_extChartAt_symm'' (interior_subset htarget)).comp hβ'.continuousAt,
      HasDerivWithinAt.hasFDerivWithinAt ?_⟩
    simp only [mfld_simps]
    rw [hasDerivWithinAt_univ]
    change HasDerivAt ((extChartAt I z ∘ e.symm) ∘ β) (v z) t
    have hzsrc := mem_extChartAt_source (I := I) z
    rw [← tangentCoordChange_self (I := I) (x := z) (z := z) (v := v z) hzsrc,
      ← tangentCoordChange_comp (x := x) ⟨⟨hzsrc, hsrc⟩, hzsrc⟩]
    apply HasFDerivAt.comp_hasDerivAt _ _ hβ'
    apply HasFDerivWithinAt.hasFDerivAt (s := range I) _ <|
      _root_.mem_nhds_iff.mpr ⟨interior e.target,
        subset_trans interior_subset (extChartAt_target_subset_range ..), isOpen_interior, htarget⟩
    rw [← e.right_inv (interior_subset htarget)]
    exact hasFDerivWithinAt_tangentCoordChange ⟨hsrc, hzsrc⟩

set_option backward.isDefEq.respectTransparency false in
/-- Uniform local existence and joint continuity for a C¹ vector field. -/
theorem local_manifold_flow (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (x : M) :
    ∃ ε > (0 : ℝ), ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ F : ℝ → M → M,
      ContinuousOn (uncurry F) (Ioo (-ε) ε ×ˢ U) ∧
      ∀ y ∈ U, F 0 y = y ∧ IsMIntegralCurveOn (fun t => F t y) v (Ioo (-ε) ε) := by
  have hvx := hv.contMDiffAt (x := x)
  rw [contMDiffAt_iff] at hvx
  obtain ⟨_, hvx⟩ := hvx
  have hξ : ContDiffAt ℝ 1 (integralChartField v x) (extChartAt I x x) :=
    (hvx.contDiffAt (range_mem_nhds_isInteriorPoint
      (I := I) (x := x) BoundarylessManifold.isInteriorPoint)).snd
  obtain ⟨ε, hε, a, r, L, K, hr, hp⟩ := IsPicardLindelof.of_contDiffAt_one hξ
  exact local_manifold_flow_of_picard v x hε hr (hp 0)

/-- A continuously differentiable manifold vector field supplies the three
local inputs to compact-tail continuation. -/
def manifoldLocalSolution [T2Space M]
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) : LocalSolution M where
  atTime f t := IsMIntegralCurveAt f v t
  germ := by
    intro f g t h hf
    filter_upwards [hf, h.eventuallyEq_nhds] with r hr he
    rw [← he.eq_of_nhds]
    exact hr.congr_of_eventuallyEq he.symm
  local_exists x := by
    obtain ⟨ε, hε, U, hU, hxU, F, _, hF⟩ := local_manifold_flow hv x
    refine ⟨ε, hε, U, hU.mem_nhds hxU, fun y hy t => ?_⟩
    let f : ℝ → M := (fun s => F s y) ∘ (· - t)
    refine ⟨f, by simpa [f] using (hF y hy).1, ?_⟩
    have hODE : IsMIntegralCurveOn f v {s | s - t ∈ Ioo (-ε) ε} :=
      isMIntegralCurveOn_comp_sub.mpr (hF y hy).2
    intro r hr
    apply hODE.isMIntegralCurveAt
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) (fun s hs => ?_)
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  unique ht he hf hg := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless ht hv
    (IsMIntegralCurveAt.isMIntegralCurveOn hf) (IsMIntegralCurveAt.isMIntegralCurveOn hg) he

end PseudoRiemannian.Penrose
