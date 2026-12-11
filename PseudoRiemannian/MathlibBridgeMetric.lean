import PseudoRiemannian.MathlibBridge
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# A Riemannian bundle from a positive definite coordinate metric

On the full model space, the coefficient matrix defines a C¹ section of the bundle
of bilinear maps. Its unit ball is bounded in each fibre by compactness of the coordinate
unit sphere. No uniform lower bound in the base point is required.

We use Mathlib's `ContMDiffRiemannianMetric` construction. The new inner product lives
on tangent fibres only, leaving the original sup norm of the model space unchanged.
-/

noncomputable section

namespace PseudoRiemannian.MetricField

open ContinuousLinearMap
open scoped Manifold ContDiff

private theorem bounded_metric_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ v : E, v ≠ 0 → 0 < B v v) :
    Bornology.IsVonNBounded ℝ {v : E | B v v < 1} := by
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  have hcont : Continuous (fun v : E ↦ B v v) := B.continuous.clm_apply continuous_id
  obtain ⟨c, hc, hlower⟩ := (isCompact_sphere (0 : E) 1).exists_forall_le'
    hcont.continuousOn (a := 0) (fun v hv ↦ hpos v (by rintro rfl; simp at hv))
  rw [NormedSpace.isVonNBounded_iff']
  refine ⟨Real.sqrt (1 / c), fun v hv ↦ ?_⟩
  by_cases hv0 : v = 0
  · simp [hv0]
  have hn := norm_pos_iff.mpr hv0
  have hs : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul, hn.ne']
  have hl := hlower _ hs
  change c ≤ B _ _ at hl
  rw [map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hl
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hc, mul_comm]
  exact hl.trans (le_of_lt hv)

variable {n : ℕ} (g : MetricField n)

local notation "V" => (Fin n → ℝ)
local notation "I₀" => 𝓘(ℝ, V)
local notation "T" => (fun x : V ↦ TangentSpace I₀ x)

private def coordinateForm (x : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, g.val x i j •
    (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).smulRight (ContinuousLinearMap.proj j : V →L[ℝ] ℝ)

private theorem coordinateForm_apply (x v w : V) :
    g.coordinateForm x v w = ∑ i, ∑ j, g.val x i j * (v i * w j) := by
  simp [coordinateForm, _root_.sum_apply, smul_eq_mul]

private theorem coordinateForm_pos (hp : ∀ x, (g.val x).PosDef) (x v : V) (hv : v ≠ 0) :
    0 < g.coordinateForm x v v := by
  rw [coordinateForm_apply]
  simpa only [Matrix.mulVec, dotProduct, Pi.star_apply, star_trivial, Finset.mul_sum,
    mul_left_comm] using (hp x).dotProduct_mulVec_pos hv

private theorem scale_smooth {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ} (hf : ContDiff ℝ 1 f) (A : F) :
    ContDiff ℝ 1 (fun y ↦ f y • A) :=
  hf.smul_const A

private theorem coordinateForm_smooth (hu : g.domain = Set.univ) (hg : g.IsSmooth 1) :
    ContDiff ℝ 1 g.coordinateForm := by
  unfold coordinateForm
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
  have h : ContDiff ℝ 1 (fun x ↦ g.val x i j) := by
    simpa [hu, contDiffOn_univ] using hg i j
  let A : V →L[ℝ] V →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).smulRight (ContinuousLinearMap.proj j : V →L[ℝ] ℝ)
  exact scale_smooth (F := V →L[ℝ] V →L[ℝ] ℝ) h A

private theorem coordinateForm_symm (hu : g.domain = Set.univ) (x v w : V) :
    g.coordinateForm x v w = g.coordinateForm x w v := by
  rw [coordinateForm_apply, coordinateForm_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [g.symm_apply (show x ∈ g.domain by simp [hu]) i j, mul_comm (v i)]

open Bundle

private def tangentForm (x : V) : T x →L[ℝ] T x →L[ℝ] ℝ :=
  g.coordinateForm x

private theorem tangent_symm_model (x y : V) (v : V) :
    (trivializationAt V T x).symm y v = (show TangentSpace I₀ y from v) := by
  have hy : y ∈ (trivializationAt V T x).baseSet := by simp
  have h := (trivializationAt V T x).symm_apply_apply_mk hy (show TangentSpace I₀ y from v)
  rw [trivializationAt_model_space_apply] at h
  exact h

/-- The bundle metric induced by a globally defined, positive definite `C¹` matrix field. -/
def toContMDiffRiemannianMetric (hu : g.domain = Set.univ) (hg : g.IsSmooth 1)
    (hp : ∀ x, (g.val x).PosDef) :
    ContMDiffRiemannianMetric I₀ 1 V T where
  inner := g.tangentForm
  symm x v w := g.coordinateForm_symm hu x v w
  pos x v hv := g.coordinateForm_pos hp x v hv
  isVonNBounded x := bounded_metric_ball (g.coordinateForm x) (g.coordinateForm_pos hp x)
  contMDiff x := by
    rw [contMDiffAt_section_iff]
    convert! ((g.coordinateForm_smooth hu hg).contDiffAt (x := x)).contMDiffAt using 1
    funext y
    ext v w
    rw [hom_trivializationAt_apply]
    have hy : y ∈ (trivializationAt V T x).baseSet := by simp
    rw [inCoordinates_apply_eq₂ hy hy (Set.mem_univ _), tangent_symm_model,
      tangent_symm_model]
    simp [tangentForm]
    rfl

/-- Install the induced inner product locally with `letI := g.toRiemannianBundle hu hg hp`. -/
abbrev toRiemannianBundle (hu : g.domain = Set.univ) (hg : g.IsSmooth 1)
    (hp : ∀ x, (g.val x).PosDef) :
    RiemannianBundle T :=
  ⟨(g.toContMDiffRiemannianMetric hu hg hp).toRiemannianMetric⟩

/-- The metric on the tangent bundle is `C¹`. -/
theorem isContMDiffRiemannianBundle (hu : g.domain = Set.univ) (hg : g.IsSmooth 1)
    (hp : ∀ x, (g.val x).PosDef) :
    letI := g.toRiemannianBundle hu hg hp
    IsContMDiffRiemannianBundle I₀ 1 V T := by
  let _ := g.toRiemannianBundle hu hg hp
  exact ⟨_, (g.toContMDiffRiemannianMetric hu hg hp).contMDiff, fun _ _ _ ↦ rfl⟩

/-- Recover the original metric coefficients by pairing the coordinate vectors. -/
theorem inner_coord_eq_val (hu : g.domain = Set.univ) (hg : g.IsSmooth 1)
    (hp : ∀ x, (g.val x).PosDef)
    (x : V) (i j : Fin n) :
    letI := g.toRiemannianBundle hu hg hp
    inner ℝ (show TangentSpace I₀ x from (Pi.single i 1 : V))
      (show TangentSpace I₀ x from (Pi.single j 1 : V)) = g.val x i j := by
  change g.coordinateForm x (Pi.single i 1) (Pi.single j 1) = g.val x i j
  simp [coordinateForm_apply, Pi.single_apply]

/-- For every global positive definite C¹ metric, the induced Mathlib Levi-Civita
connection agrees with the library's Christoffel symbols, without any auxiliary
bundle hypotheses. -/
theorem induced_leviCivitaConnection_eq_christoffel (hu : g.domain = Set.univ)
    (hg : g.IsSmooth 1) (hp : ∀ x, (g.val x).PosDef) (x : V) (ρ μ ν : Fin n) :
    letI := g.toRiemannianBundle hu hg hp
    letI := g.isContMDiffRiemannianBundle hu hg hp
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x
      (CovariantDerivative.leviCivitaConnection I₀ V
        (coordinateField ν) x (coordinateField μ x)) ρ =
      g.christoffel ρ μ ν x := by
  let _ := g.toRiemannianBundle hu hg hp
  let _ := g.isContMDiffRiemannianBundle hu hg hp
  exact g.leviCivitaConnection_eq_christoffel
    (fun y _ i j ↦ g.inner_coord_eq_val hu hg hp y i j) (by simp [hu]) ρ μ ν

/-- For the same induced metric the two derivatives agree on any vector field
whose components are differentiable at the point of interest. -/
theorem induced_leviCivitaConnection_eq_covDerivVector (hu : g.domain = Set.univ)
    (hg : g.IsSmooth 1) (hp : ∀ x, (g.val x).PosDef) (x : V) (W : V → V)
    (hW : ∀ i, DifferentiableAt ℝ (fun y ↦ W y i) x) (μ ρ : Fin n) :
    letI := g.toRiemannianBundle hu hg hp
    letI := g.isContMDiffRiemannianBundle hu hg hp
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x
      (CovariantDerivative.leviCivitaConnection I₀ V
        (fun y ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (W y))
        x (coordinateField μ x)) ρ = g.covDerivVector W μ ρ x := by
  let _ := g.toRiemannianBundle hu hg hp
  let _ := g.isContMDiffRiemannianBundle hu hg hp
  exact g.leviCivitaConnection_eq_covDerivVector
    (fun y _ i j ↦ g.inner_coord_eq_val hu hg hp y i j) (by simp [hu]) W hW μ ρ

end PseudoRiemannian.MetricField
