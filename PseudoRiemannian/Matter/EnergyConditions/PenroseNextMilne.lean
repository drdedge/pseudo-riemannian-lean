import PseudoRiemannian.Matter.EnergyConditions.PenroseNextLocalLabels
import PseudoRiemannian.Matter.EnergyConditions.PenroseMilnePenrose

/-!
# Comparison tests with independently reordered fields on the Milne torus

Both applications quantify over all orderings, including discontinuous ones.
Neither uses the affine lifetime computed from the explicit solutions.
-/

namespace PseudoRiemannian.Penrose.Milne

local notation "C" => AddCircle (1 : ℝ)
local notation "S" => (C × C)

variable (σ : S → Equiv.Perm Bool)

theorem reordered_expansion : (trap.normals.reorder σ).expansion = fun _ => -1 :=
  funext fun a => trap.expansion_eq (a.1,σ a.1 a.2)

theorem reordered_charts : (trap.normals.reorder σ).NormalCharts :=
  fun a γ T h ht hn => adapted_normals (a.1,σ a.1 a.2) γ T h ht hn

theorem reordered_pairs : (trap.normals.reorder σ).data.LocalPairs (fun _ => -1) := by
  rw [← reordered_expansion σ]
  apply trap.normals.localPairs_reorder
  exact trap.normals.data.localPairs_of_continuous _ rayCharts.continuousInitial
    (by rw [trapped]; exact continuous_const)

theorem milne_local_direct : (trap.normals.reorder σ).FiniteLifetime (fun _ => -1) :=
  (trap.normals.reorder σ).penrose_of_localPairs rayCharts.timelikeLines continuous_clock
    chronological diamonds (reordered_charts σ) convergence trap.regularThree
    _ (reordered_expansion σ).symm (reordered_pairs σ) (fun _ => by norm_num)

theorem milne_local_optical : (trap.normals.reorder σ).FiniteLifetime (fun _ => -1) :=
  (trap.normals.reorder σ).penrose_optical_of_localPairs rayCharts.timelikeLines continuous_clock
    chronological diamonds (reordered_charts σ) convergence trap.regularThree
    _ (reordered_expansion σ).symm (reordered_pairs σ) (fun _ => by norm_num)

end PseudoRiemannian.Penrose.Milne
