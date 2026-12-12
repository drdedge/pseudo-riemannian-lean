import PseudoRiemannian.Matter.EnergyConditions.ClassicalPathIFT
import PseudoRiemannian.Matter.EnergyConditions.ClassicalPathIntegral
import PseudoRiemannian.Matter.EnergyConditions.ClassicalPathOperator
import PseudoRiemannian.Matter.EnergyConditions.ClassicalPathRescale
import PseudoRiemannian.Matter.EnergyConditions.PenroseGlobalSpray
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Smooth dependence at an equilibrium of a C² vector field

Solve the equation on a fixed unit interval in path space, using the
elapsed time as a parameter. The derivative of the implicit equation
in the path variable at zero elapsed time is the identity. Endpoint
evaluation is continuous linear. Rescaling and uniqueness identify
its time derivative with the original vector field.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology
open scoped ContDiff NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

local notation "P" => C(unitInterval, E)

private theorem path_solution {f : E → E} {U : Set E} (hc : ContinuousOn f U)
    (y : P) (q : E) (s : ℝ) (hu : ∀ t, y t ∈ U)
    (he : y = ContinuousMap.const unitInterval q + s • pathIntegral E (pathOperator f y)) :
    y 0 = q ∧ ∀ t ∈ unitInterval, HasDerivWithinAt (IccExtend zero_le_one y)
      (s • f (IccExtend zero_le_one y t)) unitInterval t := by
  have h (r : unitInterval) : y r = q + s • pathIntegral E (pathOperator f y) r :=
    DFunLike.congr_fun he r
  refine ⟨by simpa using h 0,?_⟩
  intro t ht
  have hp := hasDerivWithinAt_pathIntegral (pathOperator f y) ht
  have hy : Continuous (fun t => f (y t)) := hc.comp_continuous y.continuous hu
  rw [pathOperator_apply f y hy] at hp
  rw [IccExtend_of_mem zero_le_one y ht]
  exact ((hp.const_smul s).const_add q).congr (fun u _ => h _) (h _)

/-- Joint C² dependence of a local solution on time and initial state
near an equilibrium. Nearby equilibria stay stationary. -/
theorem exists_flow_at_equilibrium {f : E → E} {p : E}
    (hf : ContDiffAt ℝ 2 f p) (h0 : f p = 0) :
    ∃ F : ℝ × E → E, ContDiffAt ℝ 2 F (0,p) ∧
      (∀ᶠ q in 𝓝 p, F (0,q) = q) ∧
      (∀ᶠ z in 𝓝 ((0:ℝ),p), f z.2 = 0 → F z = z.2) ∧
      ∀ᶠ z in 𝓝 ((0:ℝ),p), HasDerivAt (fun t => F (t,z.2)) (f (F z)) z.1 := by
  let C₀ : E →L[ℝ] P := ContinuousLinearMap.const ℝ unitInterval
  obtain ⟨K,T,hT,hK⟩ := (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith
  obtain ⟨U,hU,ho,hp⟩ := mem_nhds_iff.mp
    (inter_mem hT (show {q | ContDiffAt ℝ 2 f q} ∈ 𝓝 p from hf.eventually (by simp)))
  have hreg : ContDiffOn ℝ 2 f U := fun _ h => (hU h).2.contDiffWithinAt
  have hbase (t : unitInterval) : C₀ p t ∈ U := hp
  have hF := pathOperator_smooth ho hreg hbase
  have hzero (q : E) (hq : f q = 0) : pathOperator f (C₀ q) = 0 := by
    apply ContinuousMap.ext
    intro t
    exact (pathOperator_apply f (C₀ q) (show Continuous (fun _ : unitInterval => f q) from continuous_const) t).trans hq
  obtain ⟨Ψ,hΨ,hp₀,heq,hequil⟩ :=
    exists_local_path_family C₀ (pathIntegral E) (pathOperator f) p hF (hzero p h0)
  let F (z : ℝ × E) := Ψ z 1
  have hstay : ∀ᶠ z in 𝓝 ((0:ℝ),p), ∀ t, Ψ z t ∈ U := by
    have h := eventually_path_mem ho hbase
    rw [← hp₀] at h
    exact hΨ.continuousAt.eventually h
  refine ⟨F,(ContinuousMap.evalCLM ℝ (M := E) (1 : unitInterval)).contDiff.contDiffAt.comp _ hΨ,?_,?_,?_⟩
  · have ht : ContinuousAt (fun q : E => ((0 : ℝ),q)) p :=
      by fun_prop
    filter_upwards [ht.eventually heq] with q h
    have hv : Ψ (0,q) = C₀ q := by simpa using h
    exact DFunLike.congr_fun hv 1
  · filter_upwards [hequil] with z hz
    exact fun h => DFunLike.congr_fun (hz (hzero _ h)) 1
  · apply eventually_hasDerivAt_pathEnd Ψ (hK.mono (fun _ h => (hU h).1))
    filter_upwards [heq,hstay] with z hz hu
    have H := path_solution hreg.continuousOn (Ψ z) z.2 z.1 hu hz
    exact ⟨H.1,hu,H.2⟩

local notation "V" => (Fin 4 → ℝ)

/-- Three derivatives of the metric give two derivatives of the spray. -/
theorem chartSpray_c2 {g : MetricField 4} (hg : g.IsSmooth 3)
    {p : V × V} (hx : p.1 ∈ g.domain) : ContDiffAt ℝ 2 (chartSpray g) p := by
  have hvel (i : Fin 4) : ContDiffAt ℝ 2 (fun z : V × V => z.2 i) p :=
    contDiffAt_pi.mp contDiffAt_snd i
  refine contDiffAt_snd.prodMk (contDiffAt_pi.mpr (fun i => ?_))
  refine ContDiffAt.neg (ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ => ?_)
  have hΓ := (g.contDiffOn_christoffel (k := 2) hg i j k).contDiffAt
    (g.isOpen_domain.mem_nhds hx)
  exact ((hΓ.comp p contDiffAt_fst).mul (hvel j)).mul (hvel k)

end PseudoRiemannian.Penrose.SpacetimeAtlas
