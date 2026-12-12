import PseudoRiemannian.Matter.EnergyConditions.ClassicalSpacetime

/-!
# Intrinsic null Ricci convergence

The Ricci contraction of a tangent vector can be computed in any smooth
chart. On null vectors the scalar curvature term in the Einstein tensor
vanishes, giving the chartwise energy condition used in the Penrose theorem.
-/

noncomputable section

namespace PseudoRiemannian.Penrose.C4Metric

open Set MetricField
open scoped ContDiff Manifold Matrix

local notation "V" => (Fin 4 → ℝ)
local notation "I" => 𝓘(ℝ, V)

private theorem ricci_transition {g₁ g₂ : MetricField 4} (τ : ChartTransition g₁ g₂)
    {x : V} (hx : x ∈ τ.overlap) (hs : g₂.IsSmooth 2) (v : V) :
    contract02 g₁.ricci x v v =
      contract02 g₂.ricci (τ.toFun x) (jacobian τ.toFun x *ᵥ v) (jacobian τ.toFun x *ᵥ v) := by
  unfold contract02
  simp_rw [τ.ricci_eq hx hs, Finset.sum_mul]
  conv_lhs =>
    arg 2; ext μ
    rw [Finset.sum_comm]
    arg 2; ext α
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  conv_rhs =>
    simp only [Matrix.mulVec, dotProduct]
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  ring

private theorem einstein_eq_ricci_of_null {g : MetricField 4} {x v : V} (hv : g.IsNull x v) :
    contract02 g.einstein x v v = contract02 g.ricci x v v := by
  have hsplit (μ ν : Fin 4) :
      g.einstein μ ν x * v μ * v ν =
        g.ricci μ ν x * v μ * v ν -
          (1 / 2 : ℝ) * g.scalarCurvature x * (g.val x μ ν * v μ * v ν) := by
    unfold einstein
    ring
  unfold contract02
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [show (∑ μ, ∑ ν, g.val x μ ν * v μ * v ν) = 0 from hv, mul_zero, sub_zero]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I ∞ M]
  (g : C4Metric M)

/-- The Ricci curvature evaluated twice on the given tangent vector. -/
def ricciAt (p : M) (v : TangentSpace I p) : ℝ :=
  let e := chartAt V p
  let w := mfderiv I I e p v
  contract02 (g.chart e (IsManifold.chart_mem_maximalAtlas p)).ricci (e p) w w

/-- Ricci curvature is nonnegative on every null tangent vector. -/
def NullRicciConvergence : Prop :=
  ∀ (p : M) (v : TangentSpace I p), g.form p v v = 0 → 0 ≤ g.ricciAt p v

/-- Lifting a coordinate vector from any smooth chart gives the same
Ricci contraction as the distinguished chart at the base point. -/
theorem ricciAt_coordinateLift (e : OpenPartialHomeomorph M V)
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {x : V} (hx : x ∈ e.target) (v : V) :
    g.ricciAt (e.symm x) (coordinateLift e x v) =
      contract02 (g.chart e he).ricci x v v := by
  let f := chartAt V (e.symm x)
  have hf : f ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.chart_mem_maximalAtlas _
  have ho : x ∈ (e.symm.trans f).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hx, mem_chart_source V (e.symm x)⟩
  have hs : (g.chart f hf).IsSmooth 2 :=
    MetricField.IsSmooth.of_le _ (g.chart_smooth f hf) (by decide)
  rw [ricci_transition (g.transition e he f hf) ho hs v]
  change _ = contract02 (g.chart f hf).ricci (f (e.symm x))
    (jacobian (e.symm.trans f : V → V) x *ᵥ v) (jacobian (e.symm.trans f : V → V) x *ᵥ v)
  rw [transition_mulVec e he f hf ho v]
  rfl

/-- Intrinsic null convergence implies the Einstein tensor satisfies
the null energy condition throughout any smooth chart. -/
theorem NullRicciConvergence.chart_nec {g : C4Metric M} (h : g.NullRicciConvergence)
    (e : OpenPartialHomeomorph M V) (he : e ∈ IsManifold.maximalAtlas I ∞ M)
    {x : V} (hx : x ∈ e.target) :
    (g.chart e he).SatisfiesNEC (g.chart e he).einstein x := by
  intro v hv
  rw [einstein_eq_ricci_of_null hv, ← g.ricciAt_coordinateLift e he hx]
  apply h
  rw [← g.chart_inner e he]
  exact hv

/-- The canonical spacetime atlas satisfies the chartwise Einstein
null energy condition exactly when the metric has null Ricci convergence. -/
theorem nullRicciConvergence_iff_nec (hg : LorentzSignature g.form) (W : g.TimeOrientation) :
    g.NullRicciConvergence ↔
      ∀ i, ∀ y ∈ ((g.canonicalSpacetimeAtlas hg W).atlas.chart i).domain,
        ((g.canonicalSpacetimeAtlas hg W).atlas.chart i).SatisfiesNEC
          ((g.canonicalSpacetimeAtlas hg W).atlas.chart i).einstein y := by
  constructor
  · intro h i y hy
    exact h.chart_nec (chartAt V i) (IsManifold.chart_mem_maximalAtlas i) hy
  · intro h p v hv
    let e := chartAt V p
    have he : e ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.chart_mem_maximalAtlas p
    have hp : p ∈ e.source := mem_chart_source V p
    let w : V := mfderiv I I e p v
    have hw : (g.chart e he).IsNull (e p) w := by
      have hl : coordinateLift e (e p) w = v := coordinateLift_chart_mfderiv e he hp v
      unfold IsNull
      rw [g.chart_inner, hl, e.left_inv hp]
      exact hv
    change 0 ≤ contract02 (g.chart e he).ricci (e p) w w
    rw [← einstein_eq_ricci_of_null hw]
    exact h p (e p) (e.map_source hp) w hw

end PseudoRiemannian.Penrose.C4Metric
