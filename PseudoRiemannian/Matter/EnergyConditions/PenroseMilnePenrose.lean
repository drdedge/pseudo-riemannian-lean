import PseudoRiemannian.Matter.EnergyConditions.PenroseChronology
import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneAtlas
import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneTrapVertical
import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneCausalComparison
import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneCausalTemporal
import PseudoRiemannian.Matter.EnergyConditions.PenroseCausalCurveMilne

/-!
# A complete Penrose example with periodic rapidity and a periodic spatial direction

The quotient is locally flat. We first identify the causal relation from the
geometry of the covering wedge. The general incompleteness proof gives an
upper bound of two. The explicit normal solutions give the exact lifetime one.
-/

namespace PseudoRiemannian.Penrose.Milne

open Set Filter
open scoped Topology ContDiff
noncomputable section

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "C" => AddCircle (1 : ℝ)
local notation "S" => (C × C)


theorem reaches_iff (p q : Event) : model.Reaches p q ↔ Causal p q :=
  ⟨fun h => causal_of_reaches (A := model) coord_apply coord_source trap.metric trap.clock h,
    reaches_of_causal model coord_apply coord_source trap.metric trap.clock trap.gamma⟩

theorem curves_iff (p q : Event) : model.CurveReaches p q ↔ model.Reaches p q :=
  ⟨fun h => (reaches_iff p q).mpr
    (causal_of_curveReaches (A := model) coord_apply coord_source trap.metric trap.clock h),
    model.curveReaches_of_reaches⟩

theorem diamonds (p q : Event) : IsCompact {z | model.Reaches p z ∧ model.Reaches z q} := by
  simp only [reaches_iff]
  exact compact_diamonds p q

theorem temporal : model.Temporal :=
  milne_temporal (A := model) coord_apply trap.metric trap.clock

theorem chronological : ∀ p, ¬ Relation.TransGen model.TimelikeStep p p :=
  SplitAtlas.chronology_of_antisymm rayCharts.timelikeLines continuous_clock
    (fun p q hp hq => ((reaches_iff p q).mp hp).antisymm ((reaches_iff q p).mp hq))

theorem adapted_normals : trap.normals.NormalCharts :=
  fun _ _ _ h _ _ => rayCharts.adapted h

theorem trapped : trap.normals.expansion = fun _ => -1 :=
  funext trap.expansion_eq

/-- Apply the direct global theorem to this specific trapped torus. -/
theorem milne_penrose : trap.normals.FiniteLifetime (fun _ => -1) :=
  trap.normals.penrose_of_chronology rayCharts.timelikeLines continuous_clock
    chronological diamonds adapted_normals convergence trap.regularThree
    rayCharts.continuousInitial _ trapped.symm continuous_const (fun _ => by norm_num)

/-- Independently use the projected Jacobi equation for the comparison. -/
theorem milne_penrose_optical : trap.normals.FiniteLifetime (fun _ => -1) :=
  trap.normals.penrose_optical_of_chronology rayCharts.timelikeLines continuous_clock
    chronological diamonds adapted_normals convergence trap.regularThree
    rayCharts.continuousInitial _ trapped.symm continuous_const (fun _ => by norm_num)

/-- Every normal here has the exact same time of loss of existence. -/
theorem exact_lifetime (a : S × Bool) (T : ℝ) :
    (a,T) ∈ trap.normals.data.flowDomain ↔ T ∈ Ico 0 1 :=
  rayCharts.lifetime_iff a T


end
end PseudoRiemannian.Penrose.Milne
