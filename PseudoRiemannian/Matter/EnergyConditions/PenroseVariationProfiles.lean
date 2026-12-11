import PseudoRiemannian.Matter.EnergyConditions.PenroseVariationJet
import PseudoRiemannian.Matter.EnergyConditions.PenroseDeformSmooth

/-!
# Nonnegative integrated energy Hessian from realizable screen variations

The hypothesis is existence of surface-to-point families with specified
screen displacement and longitudinal acceleration. It contains no
positivity condition on an energy Hessian, no length bound, and no
regular optical congruence. The chartwise second variation, the uniform
timelike deformation argument and the screen trace supply those deductions.
-/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology ContDiff

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {γ : ℝ → ℝ × X} {T : ℝ}

namespace SplitAtlas

/-- Actual families in the spacetime, with a local representation in a
metric chart near each point of the segment. The chart and the unit
screen vector may depend on r. The central ray and endpoint are fixed.
The energy agreement on open patches also specifies a two-sided germ at
the two ends of the integration interval. -/
def ProfileFamily (A : SplitAtlas X ι) (C : Set (ℝ × X)) (γ : ℝ → ℝ × X)
    (T : ℝ) (R B : ℝ → ℝ) : Prop :=
  ∃ (c : ℝ → ℝ → ℝ × X) (E : ℝ → ℝ → ℝ), A.VariationFamily C (γ T) T c E ∧
    EqOn (c 0) γ (Icc 0 T) ∧
    ∀ r ∈ Icc 0 T, ∃ (i : ι) (G : Variation 2 4) (e : Fin 4 → ℝ),
      G.ambient = A.atlas.chart i ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ),r), c p.1 p.2 ∈ (A.coord i).source ∧
        G.point ![p.2,p.1] = A.coord i (c p.1 p.2)) ∧
      G.LinearProfile r T (R r) B e ∧
      (fun p : ℝ × ℝ => E p.1 p.2) =ᶠ[𝓝 ((0 : ℝ),r)]
        (fun p => G.energy 0 ![p.2,p.1])

/-- The no-timelike-competitor condition forces the sign of each
integrated second variation by redistributing it with a smooth scalar. -/
theorem integral_nonneg_of_profiles {C : Set (ℝ × X)} {R B : ℝ → ℝ}
    (hT : 0 < T) (hq : γ T ∉ A.future C)
    (hR : ContinuousOn R (Icc 0 T)) (hB : ContDiff ℝ 1 B)
    (hvar : ∀ b : ℝ → ℝ, ContDiff ℝ ∞ b → b 0 = 0 → b T = 0 →
      A.ProfileFamily C γ T R (fun t => B t + b t)) :
    0 ≤ ∫ t in (0 : ℝ)..T, 1 - (T - t)^2 * R t + deriv B t := by
  have hc : ContinuousOn (fun t => 1 - (T-t)^2 * R t + deriv B t) (Icc 0 T) :=
    (continuousOn_const.sub (((continuousOn_const.sub continuousOn_id).pow 2).mul hR)).add
      (hB.continuous_deriv le_rfl).continuousOn
  refine A.integral_nonneg_of_smooth_competitors hT hq hc ?_
  intro b hb h0 hEnd
  obtain ⟨c,E,hc',_,hpatch⟩ := hvar b hb h0 hEnd
  refine ⟨c,E,hc',?_⟩
  have he : (fun t => 1 - (T-t)^2 * R t + deriv B t + deriv b t) =
      fun t => 1 - (T-t)^2 * R t + deriv (fun u => B u + b u) t := by
    funext t
    rw [deriv_fun_add (hB.differentiable (by norm_num) t) (hb.differentiable (by simp) t),
      add_assoc]
  rw [he]
  apply energyJet_of_linear_profiles
  intro r hr
  obtain ⟨_,G,e,_,_,hp,hE⟩ := hpatch r hr
  exact ⟨G,e,hp,hE⟩

end SplitAtlas

end PseudoRiemannian.Penrose
