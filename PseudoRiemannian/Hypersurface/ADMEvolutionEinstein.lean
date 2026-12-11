import PseudoRiemannian.Hypersurface.ADMEvolution
import PseudoRiemannian.Hypersurface.ADMEvolutionProjection

/-!
# The Einstein equations and ADM evolution with general symmetric matter

We work pointwise in 3+1 dimensions. Neither the shift nor the spatial
derivatives of the lapse are restricted. We use `G + Λg = κ²T` and the
convention `K = (∂₀h − ℒ_β h)/(2N)`. The time derivative of the metric is a
kinematic identity because `K` is defined by that formula. This equivalence
does not assert local existence, uniqueness or propagation of constraints.
-/

namespace PseudoRiemannian.ADMMetric

variable (adm : ADMMetric 3 (-1)) {x : Fin 4 → ℝ}
  (Λ κ : ℝ) (T : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ)

/-- The spatial evolution equation with the cosmological constant and
trace-reversed stress tensor. All derivatives on the right are spatial,
apart from the time derivative of the metric already contained in `K`. -/
def SatisfiesExtCurvEvolution (x : Fin 4 → ℝ) : Prop :=
  ∀ i j : Fin 3,
    partialDeriv 0 (adm.extCurv i j) x =
      adm.lieDerivShiftK i j x + adm.hessianN i j x +
      adm.N x * (Λ * adm.h x i j + κ ^ 2 *
          (T i.succ j.succ x - (1 / 2 : ℝ) * adm.h x i j *
            adm.toMetricField.traceTensor02 T x) -
        (adm.sliceMetric (x 0)).ricci i j (Fin.tail x) +
        2 * (∑ k : Fin 3, adm.extCurv j k x * adm.extCurvMixed k i x) -
        adm.meanCurv x * adm.extCurv i j x)

/-- Pointwise Hamiltonian constraint, three momentum constraints and the
evolution of the spatial metric and second fundamental form. -/
def SatisfiesADM (x : Fin 4 → ℝ) : Prop :=
  (adm.sliceMetric (x 0)).scalarCurvature (Fin.tail x) +
      (adm.meanCurv x) ^ 2 - adm.extCurvNormSq x =
    2 * (Λ + κ ^ 2 * adm.normalNormal T x) ∧
  (∀ i : Fin 3,
    (adm.sliceMetric (x 0)).divTensor02
        (fun y a b => adm.extCurv a b (Fin.cons (x 0) y)) i (Fin.tail x) -
      partialDeriv i.succ adm.meanCurv x = κ ^ 2 * adm.normalSpatial T i x) ∧
  (∀ i j : Fin 3, partialDeriv 0 (fun y => adm.h y i j) x =
    adm.lieDerivShift i j x + 2 * adm.N x * adm.extCurv i j x) ∧
  adm.SatisfiesExtCurvEvolution Λ κ T x

/-- A check of the full 3+1 split in both directions. The reverse direction
uses reconstruction from the normal constraints and trace-reversed spatial
components, so there is no separate hypothesis on the ambient Ricci tensor. -/
theorem einstein_iff_adm (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 2) (hsymm : ∀ μ ν, T μ ν x = T ν μ x) :
    (∀ μ ν, adm.toMetricField.einstein μ ν x + Λ * adm.toMetricField.val x μ ν =
      κ ^ 2 * T μ ν x) ↔ adm.SatisfiesADM Λ κ T x := by
  have hf (μ ν : Fin 4) :
      adm.equationResidual Λ κ T μ ν x = adm.equationResidual Λ κ T ν μ x := by
    unfold equationResidual
    rw [adm.toMetricField.einstein_symm hx hg μ ν, adm.toMetricField.symm_apply hx μ ν,
      hsymm μ ν]
  have heq : (∀ μ ν, adm.toMetricField.einstein μ ν x + Λ * adm.toMetricField.val x μ ν =
      κ ^ 2 * T μ ν x) ↔ (∀ μ ν, adm.equationResidual Λ κ T μ ν x = 0) := by
    simp only [equationResidual, sub_eq_zero]
  rw [heq, adm.zero_iff_adm_projections hx _ hf]
  unfold SatisfiesADM
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [adm.normalNormal_equationResidual Λ κ T hx,
      ← adm.hamiltonian_constraint_lorentzian hx hg]
    unfold normalNormal
    constructor <;> intro h <;> linarith
  · refine forall_congr' fun i => ?_
    rw [adm.normalSpatial_equationResidual Λ κ T hx i, sub_eq_zero,
      ← adm.momentum_constraint hx hg i]
    rfl
  · rw [and_iff_right (adm.metric_evolution hx)]
    unfold SatisfiesExtCurvEvolution
    refine forall_congr' fun i => forall_congr' fun j => ?_
    rw [adm.reversedSpatial_equationResidual Λ κ T hx i j, sub_eq_zero,
      adm.ricci_spatial_eq_iff_evolution hx hg i j]

end PseudoRiemannian.ADMMetric
