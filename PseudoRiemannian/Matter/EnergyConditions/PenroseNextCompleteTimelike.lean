import PseudoRiemannian.Matter.EnergyConditions.PenroseNextCompleteScaled
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextField
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Future timelike complete orbits in spacetime coordinates -/

open Set Function Bundle Filter
open scoped Topology Manifold ContDiff

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

local notation "V" => (Fin 4 → ℝ)
local notation "I" => 𝓘(ℝ, V)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [WeaklyLocallyCompactSpace M]
  {ι : Type*} {A : SpacetimeAtlas M ι}

/-- A future timelike field realized as an intrinsic tangent-bundle section
produces a jointly continuous flow whose orbits are future timelike. -/
theorem TimelikeField.exists_flow_of_tangentSection (W : A.TimelikeField)
    (hcharts : ∀ i, A.coord i ∈ IsManifold.maximalAtlas I ∞ M)
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I (ModelWithCorners.tangent I) 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hcoord : ∀ i x, x ∈ (A.coord i).source →
      mfderiv I I (A.coord i) x (v x) = W.val i (A.coord i x)) :
    ∃ Φ : Flow ℝ M, ∀ x t, A.FutureTimelikeAt (fun u => Φ u x) t := by
  obtain ⟨a, ha, haC, Φ, hΦ⟩ := exists_complete_rescaling hv
  refine ⟨Φ, fun x t => ?_⟩
  let γ : ℝ → M := fun u => Φ u x
  refine ⟨(hΦ x t).continuousAt, fun i hi => ?_⟩
  let U := γ ⁻¹' (A.coord i).source
  have hγ : Continuous γ := (hΦ x).continuous
  have hU : IsOpen U := (A.coord i).open_source.preimage hγ
  have hc : ContinuousOn (A.coord i ∘ γ) U :=
    (A.coord i).continuousOn_toFun.comp hγ.continuousOn (fun _ hs => hs)
  let d (s : ℝ) := a (γ s) • W.val i (A.coord i (γ s))
  have hd (s : ℝ) (hs : s ∈ U) : HasDerivAt (A.coord i ∘ γ) (d s) s := by
    have h := ((contMDiffAt_of_mem_maximalAtlas (hcharts i) hs).mdifferentiableAt
      (by norm_num)).hasMFDerivAt.comp s (hΦ x s)
    rw [hasDerivAt_iff_hasFDerivAt]
    refine (hasMFDerivAt_iff_hasFDerivAt.mp h).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro z
    change ℝ at z
    change mfderiv I I (A.coord i) (γ s) (z • (a (γ s) • v (γ s))) = z • d s
    simp only [map_smul, hcoord i (γ s) hs, d] <;> rfl
  have hderiv := hd t hi
  have hCd : ContinuousOn d U :=
    (haC.continuous.comp hγ).continuousOn.smul
      ((W.contDiffOn i).continuousOn.comp hc (fun _ hs => A.coord_mem_domain hs))
  have hC : ContDiffAt ℝ 1 (A.coord i ∘ γ) t :=
    contDiffAt_one_iff.mpr ⟨(ContinuousLinearMap.smulRightL ℝ ℝ V 1) ∘ d,
      U, hU.mem_nhds hi, (ContinuousLinearMap.smulRightL ℝ ℝ V 1).continuous.comp_continuousOn hCd,
      fun s hs => (hd s hs).hasFDerivAt⟩
  obtain ⟨htim, hfut⟩ := W.future i _ (A.coord_mem_domain hi)
  refine ⟨hC, ?_, ?_⟩
  · rw [hderiv.deriv]
    dsimp [d]
    unfold MetricField.IsTimelike at htim ⊢
    change (A.atlas.chart i).inner (A.coord i (γ t))
      (fun j => a (γ t) * W.val i (A.coord i (γ t)) j)
      (fun j => a (γ t) * W.val i (A.coord i (γ t)) j) < 0
    rw [MetricField.inner_smul_left, MetricField.inner_smul_right]
    exact mul_neg_of_pos_of_neg (ha _) (mul_neg_of_pos_of_neg (ha _) htim)
  · rw [hderiv.deriv]
    exact hfut.smul (ha _)

end PseudoRiemannian.Penrose.SpacetimeAtlas
