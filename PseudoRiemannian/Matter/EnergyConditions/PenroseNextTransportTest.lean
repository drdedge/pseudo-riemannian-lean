import PseudoRiemannian.Matter.EnergyConditions.PenroseNextTransport
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextFieldExample

/-! Regression for parallel transport through a spatial reflection. -/

namespace PseudoRiemannian.Penrose.TransportRegression

open Set Reflection
open scoped Matrix ContDiff

noncomputable section

local notation "V" => (Fin 4 → ℝ)

private def ray (t : ℝ) : V := t • (Pi.single 0 1 + Pi.single 1 1 : V)

private def initial : V := Pi.single 1 1

private theorem smooth_ray : ContDiff ℝ 2 ray := contDiff_id.smul contDiff_const

private theorem ray_smooth (i : Bool) : ContDiff ℝ 2 (reflectionAtlas.coord i ∘ ray) :=
  (linearChart i).contDiff.comp smooth_ray

private theorem reflected_initial (p : V) :
    reflectionAtlas.tangentJacobian false true p *ᵥ initial = -initial := by
  change reflectionAtlas.tangentChange false true p initial = -initial
  rw [tangentChange_reflection]
  ext i
  fin_cases i <;> simp [linearChart, reflect, initial]

private theorem coefficients_vanish (i : Bool) (t : ℝ) :
    parallelCoeff (reflectionAtlas.atlas.chart i) (reflectionAtlas.coord i ∘ ray) t = 0 := by
  ext a j
  change -(∑ k : Fin 4, (Milne.flat univ isOpen_univ).christoffel a k j _ * _) = 0
  simp [Milne.flat_gamma]

/-- Switching at zero or one gives the same right-chart vector at time two.
The switch is a nonidentity change of tangent coordinates. -/
theorem two_chart_switches {w z : ℝ → V}
    (hw : ∀ t ∈ Icc (0 : ℝ) 2, HasDerivAt w 0 t)
    (hz : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt z 0 t)
    (hzero : w 0 = -initial) (hone : z 1 = -initial) :
    w 2 = z 2 ∧ reflectionAtlas.tangentJacobian false true (ray 0) ≠ 1 := by
  have h := reflectionAtlas.parallel_switch_independent (γ := ray) (i := false) (j := true)
    (u := fun _ => initial) (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ 2 by norm_num)
    (fun _ _ => smooth_ray.continuous.continuousAt)
    (fun t _ => mem_source false (ray t)) (fun t _ => mem_source true (ray t))
    (fun t _ => (ray_smooth false).differentiable (by norm_num) t)
    (fun t _ => (ray_smooth true).contDiffAt)
    (fun t _ => by simpa [coefficients_vanish] using hasDerivAt_const t initial)
    (fun t ht => by simpa [coefficients_vanish] using hw t ht)
    (fun t ht => by simpa [coefficients_vanish] using hz t ht)
    ((reflected_initial _).trans hzero.symm) ((reflected_initial _).trans hone.symm)
  refine ⟨h ⟨by norm_num, le_rfl⟩, ?_⟩
  intro h'
  have hv := reflected_initial (ray 0)
  rw [h', Matrix.one_mulVec] at hv
  have h1 := congrFun hv (1 : Fin 4)
  norm_num [initial, Pi.single_apply] at h1

example :
    ∃ w z : ℝ → V,
      (∀ t ∈ Icc 0 2, HasDerivAt w 0 t) ∧ (∀ t ∈ Icc 1 2, HasDerivAt z 0 t) ∧
      w 0 = -initial ∧ z 1 = -initial ∧ w 2 = z 2 ∧
      reflectionAtlas.tangentJacobian false true (ray 0) ≠ 1 := by
  let w : ℝ → V := fun _ => -initial
  have hw (t : ℝ) : HasDerivAt w 0 t := hasDerivAt_const t (-initial)
  obtain ⟨h, hne⟩ := two_chart_switches (w := w) (z := w)
    (fun t _ => hw t) (fun t _ => hw t) rfl rfl
  exact ⟨w, w, fun t _ => hw t, fun t _ => hw t, rfl, rfl, h, hne⟩

end

end PseudoRiemannian.Penrose.TransportRegression
