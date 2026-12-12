import PseudoRiemannian.Matter.EnergyConditions.PenroseNextField
import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneMetric

/-! # Two inertial charts related by a spatial reflection -/

namespace PseudoRiemannian.Penrose.Reflection

open Set Milne
open scoped Matrix

noncomputable section

local notation "V" => (Fin 4 → ℝ)

def reflect : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun v => ![v 0, -v 1, v 2, v 3]
    map_add' := by intro v w; ext i; fin_cases i <;> simp <;> ring
    map_smul' := by intro c v; ext i; fin_cases i <;> simp
  } : V →ₗ[ℝ] V)

private theorem reflect_reflect (v : V) : reflect (reflect v) = v := by
  ext i
  fin_cases i <;> simp [reflect]

private theorem reflect_inner (v w : V) : ηprod (reflect v) (reflect w) = ηprod v w := by
  simp [ηprod, reflect]

def linearChart (b : Bool) : V →L[ℝ] V :=
  if b then reflect else ContinuousLinearMap.id ℝ V

private theorem linearChart_inv (b : Bool) (v : V) :
    linearChart b (linearChart b v) = v := by
  cases b
  · rfl
  · exact reflect_reflect v

private theorem linearChart_inner (b : Bool) (v w : V) :
    ηprod (linearChart b v) (linearChart b w) = ηprod v w := by
  cases b
  · rfl
  · exact reflect_inner v w

private def reflectionChart (b : Bool) : OpenPartialHomeomorph V V :=
  Homeomorph.toOpenPartialHomeomorph
    { toFun := linearChart b
      invFun := linearChart b
      left_inv := linearChart_inv b
      right_inv := linearChart_inv b
      continuous_toFun := (linearChart b).continuous
      continuous_invFun := (linearChart b).continuous }

private def reflectionTransition (i j : Bool) :
    ChartTransition (Milne.flat univ isOpen_univ) (Milne.flat univ isOpen_univ) :=
  let f := (linearChart j).comp (linearChart i)
  Milne.flat_transition isOpen_univ isOpen_univ f univ isOpen_univ (subset_univ _)
    (mapsTo_univ _ _) f.contDiff.contDiffOn (by
      intro x _ v w
      rw [f.hasFDerivAt.fderiv]
      exact (linearChart_inner j _ _).trans (linearChart_inner i _ _))

def reflectionAtlas : SpacetimeAtlas V Bool where
  atlas := {
    chart := fun _ => Milne.flat univ isOpen_univ
    smooth_chart := fun _ => Milne.flat_smooth univ isOpen_univ
    transition := reflectionTransition }
  coord := reflectionChart
  cover p := ⟨false, mem_univ p⟩
  target _ := rfl
  overlap _ _ _ _ _ := mem_univ _
  change i j p _ _ := by
    change linearChart j (linearChart i (linearChart i p)) = linearChart j p
    rw [linearChart_inv]
  coframe := fun _ => Milne.flat_coframe univ isOpen_univ

theorem coord_apply (b : Bool) (p : V) :
    reflectionAtlas.coord b p = linearChart b p := rfl

theorem mem_source (b : Bool) (p : V) :
    p ∈ (reflectionAtlas.coord b).source := mem_univ p

theorem tangentChange_reflection (i j : Bool) (p v : V) :
    reflectionAtlas.tangentChange i j p v = linearChart j (linearChart i v) := by
  let f := (linearChart j).comp (linearChart i)
  change jacobian f _ *ᵥ v = f v
  rw [tube_jacobian f.differentiableAt, f.hasFDerivAt.fderiv,
    LinearMap.toMatrix'_mulVec]
  rfl

theorem reflectionConsistent : reflectionAtlas.ConsistentTimeOrientation := by
  intro i j p _ _
  change 0 < ∑ μ, (Milne.flat_coframe univ isOpen_univ).coframe _ 0 μ * _
  rw [Milne.flat_clock, tangentChange_reflection]
  have h (b : Bool) (v : V) : linearChart b v 0 = v 0 := by cases b <;> rfl
  rw [h, h]
  change 0 < (Milne.flat_coframe univ isOpen_univ).frame _ 0 0
  simp [OrthonormalCoframe.frame, Milne.flat_coframe]

example : reflectionAtlas.tangentChange false true 0 (Pi.single 1 1) ≠ Pi.single 1 1 := by
  intro h
  have h1 := congrFun h (1 : Fin 4)
  rw [tangentChange_reflection] at h1
  change -(Pi.single (M := fun _ : Fin 4 => ℝ) 1 1 1) = Pi.single (M := fun _ : Fin 4 => ℝ) 1 1 1 at h1
  norm_num at h1

/-- Both charts contribute positively. Their vectors are combined in the
second chart, after the spatial component from the first chart is reflected. -/
example :
    let v (b : Bool) : V := ![2, if b then 1 else -(1 : ℝ), 0, 0]
    let W := ∑ b : Bool, (1 : ℝ) • reflectionAtlas.tangentChange b true 0 (v b)
    (reflectionAtlas.atlas.chart true).IsTimelike 0 W ∧
      (reflectionAtlas.coframe true).IsFutureDirected 0 W := by
  intro v
  have h := reflectionAtlas.tangentChange_sum_future reflectionConsistent
    (show (0 : V) ∈ (reflectionAtlas.coord true).source from mem_univ _)
    Finset.univ id (fun _ => 1) v (by simp) (by
      intro b _ _
      refine ⟨mem_univ _, ?_, ?_⟩
      · change (Milne.flat univ isOpen_univ).IsTimelike _ (v b)
        unfold MetricField.IsTimelike
        rw [Milne.flat_metric]
        cases b <;> norm_num [v, ηprod]
      · change 0 < ∑ μ, (Milne.flat_coframe univ isOpen_univ).coframe _ 0 μ * v b μ
        rw [Milne.flat_clock]
        norm_num [v])
    ⟨true, Finset.mem_univ _, zero_lt_one⟩
  have hz : reflectionAtlas.coord true (0 : V) = 0 := (linearChart true).map_zero
  simpa only [id_eq, hz] using h

end

end PseudoRiemannian.Penrose.Reflection
