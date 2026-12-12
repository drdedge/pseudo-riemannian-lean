import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneCoord
import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneMetric
import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneTrapRay
import PseudoRiemannian.Matter.EnergyConditions.PenroseOpenTransport

/-! # The contracting Milne quotient as a spacetime with a compact trapped torus -/

namespace PseudoRiemannian.Penrose.Milne

open Set Filter
open scoped Topology ContDiff
noncomputable section

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "C" => AddCircle (1 : ℝ)
local notation "S" => (C × C)


def transition (s j : S) :
    ChartTransition (flat _ (coord s).open_target) (flat _ (coord j).open_target) := by
  let e := (coord s).symm.trans (coord j)
  refine flat_transition (coord s).open_target (coord j).open_target
    (coord j ∘ (coord s).symm) e.source e.open_source (fun _ h => h.1)
    (fun _ h => (coord j).map_source h.2) ?_ ?_
  · intro v hv
    obtain ⟨b,hb⟩ := local_deck s j v hv.1 hv.2
    have hd : ContDiff ℝ 3 (deck b) := (boostLinear (b 0)).contDiff.add contDiff_const
    exact (hd.contDiffAt.congr_of_eventuallyEq hb).contDiffWithinAt
  · intro v hv u w
    obtain ⟨b,hb⟩ := local_deck s j v hv.1 hv.2
    have hd : HasFDerivAt (deck b) (boostLinear (b 0)) v :=
      (boostLinear (b 0)).hasFDerivAt.add_const _
    rw [hb.fderiv_eq, hd.fderiv]
    exact boost_inner _ _ _

def model : SplitAtlas Space S where
  atlas := {
    chart := fun s => flat _ (coord s).open_target
    smooth_chart := fun s => flat_smooth _ (coord s).open_target
    transition := transition }
  coord := coord
  cover p := ⟨p.2.2, (coord_source _ _).mpr (torusPatch_centre _)⟩
  target _ := rfl
  overlap i j p hi hj := ⟨(coord i).map_source hi, by
    change (coord i).symm (coord i p) ∈ (coord j).source
    rwa [(coord i).left_inv hi]⟩
  change i j p hi _ := congrArg (coord j) ((coord i).left_inv hi)
  coframe s := flat_coframe _ (coord s).open_target

def trap : TrapChart model where
  index := id
  patch := torusPatch
  centre := torusPatch_centre
  inside _ _ hy := (coord_source _ _).mpr hy
  lift s y _ := coord_embed s y
  metric s x _ := flat_metric _ (coord s).open_target x
  gamma s x _ := flat_gamma _ (coord s).open_target x
  clock s x _ := flat_clock _ (coord s).open_target x

theorem rayCharts : trap.RayCharts where
  idx := rfl
  source := coord_source
  formula := coord_apply

theorem convergence : model.NullConvergence :=
  fun s x _ => flat_null_convergence _ (coord s).open_target x

theorem continuous_clock : model.ContinuousTimeCoframe :=
  fun _ _ => continuousOn_const


end
end PseudoRiemannian.Penrose.Milne
