import PseudoRiemannian.Matter.EnergyConditions.PenroseNextFieldExample
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextFieldGlobal
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextFieldTangent

namespace PseudoRiemannian.Penrose.Reflection

open Set
open scoped Manifold ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "I" => 𝓘(ℝ, V)

private theorem chart_mem (i : Bool) :
    reflectionAtlas.coord i ∈ IsManifold.maximalAtlas I ∞ V := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · change ContMDiffOn I I ∞ (linearChart i) _
    exact (linearChart i).contDiff.contDiffOn.contMDiffOn
  · change ContMDiffOn I I ∞ (linearChart i) _
    exact (linearChart i).contDiff.contDiffOn.contMDiffOn

example : Nonempty reflectionAtlas.TimelikeField :=
  reflectionAtlas.exists_timelikeField chart_mem reflectionConsistent
    (fun _ _ => continuousOn_const)

example (W : reflectionAtlas.TimelikeField) :
    ContMDiff I (ModelWithCorners.tangent I) 2 (fun p => (⟨p, W.toTangentSection p⟩ : TangentBundle I V)) :=
  W.contMDiff_toTangentSection chart_mem

end PseudoRiemannian.Penrose.Reflection
