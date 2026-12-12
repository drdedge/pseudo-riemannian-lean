import PseudoRiemannian.Matter.EnergyConditions.PenroseNextCompleteExhaustion
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextCompleteManifold
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextCompleteFlow
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.Algebra.Module.Basic

/-! # Completeness after a positive rescaling -/

open Set Function Bundle
open scoped Topology Manifold ContDiff

namespace PseudoRiemannian.Penrose

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] [WeaklyLocallyCompactSpace M] [FiniteDimensional ℝ E]

/-- A continuously differentiable vector field on a smooth finite-dimensional
manifold admits a positive continuously differentiable scaling with complete flow. -/
theorem exists_complete_rescaling {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) :
    ∃ a : M → ℝ, (∀ x, 0 < a x) ∧ CMDiff 1 a ∧
      ∃ Φ : Flow ℝ M, ∀ x, IsMIntegralCurve (fun t => Φ t x) (fun y => a y • v y) := by
  obtain ⟨ρ, _, hK⟩ := exists_smooth_exhaustion (M := M) I
  let u (x : M) : ℝ := mfderiv% ρ x (v x)
  have hu : CMDiff 1 u := by
    have ht := ρ.contMDiff.contMDiff_tangentMap (m := 1) (by norm_num)
    exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp (ht.comp hv)
  let a := rateScale ∘ u
  have ha : CMDiff 1 a := contDiff_rateScale.contMDiff.comp hu
  let w (x : M) : TangentSpace I x := a x • v x
  have hw : CMDiff 1 (fun x ↦ (⟨x, w x⟩ : TangentBundle I M)) := ha.smul_section hv
  let S := manifoldLocalSolution hw
  have hr : ∀ {f t}, S.atTime f t → ∃ d, HasDerivAt (ρ ∘ f) d t ∧ |d| ≤ 1 := by
    intro f t h
    have hd := (ρ.contMDiff.mdifferentiableAt (by norm_num)).hasMFDerivAt.comp t
      (IsMIntegralCurveAt.hasMFDerivAt h)
    refine ⟨a (f t) * u (f t), ?_, abs_rateScale_mul_le_one _⟩
    rw [hasDerivAt_iff_hasFDerivAt]
    refine (hasMFDerivAt_iff_hasFDerivAt.mp hd).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro z
    change ℝ at z
    change (mfderiv% ρ (f t)) (z • w (f t)) = z • (a (f t) * u (f t))
    simp only [w, u, map_smul, smul_eq_mul] <;> rfl
  obtain ⟨Φ, hΦ⟩ := S.exists_flow_of_exhaustion ρ hK hr (by
    intro f hf s t
    have hh := (isMIntegralCurve_iff_isMIntegralCurveAt.mpr hf).comp_add s
    exact hh.isMIntegralCurveAt t) (by
    intro x
    obtain ⟨ε, hε, U, hU, hxU, F, hF, h⟩ := local_manifold_flow hw x
    refine ⟨ε, hε, U, hU, hxU, F, hF, fun y hy => ⟨(h y hy).1, ?_⟩⟩
    exact (isMIntegralCurveOn_iff_isMIntegralCurveAt isOpen_Ioo).mp (h y hy).2)
  exact ⟨a, fun x => rateScale_pos _, ha, Φ,
    fun x => isMIntegralCurve_iff_isMIntegralCurveAt.mpr (hΦ x)⟩

end PseudoRiemannian.Penrose
