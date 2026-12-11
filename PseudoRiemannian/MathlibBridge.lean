import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
import PseudoRiemannian.Basic.CovariantDeriv

/-!
# Coordinate coefficients of Mathlib's Levi-Civita connection

On a vector space equipped with a C¹ Riemannian bundle metric, evaluate Mathlib's
Koszul identity on constant coordinate fields. Whenever its Gram matrix agrees
with a `MetricField` on the open chart, the connection's coordinate coefficients
are exactly `MetricField.christoffel`. No formula for the connection is assumed.
The Leibniz rule then gives agreement with `covDerivVector` on arbitrary vector fields
differentiable at the point of evaluation. The ambient manifold is the full vector space. The Gram matrix comparison is
local to the chart and makes no assertion about indefinite metrics.
-/

noncomputable section

namespace PseudoRiemannian.MetricField

open Bundle VectorField CovariantDerivative
open scoped Manifold ContDiff

variable {n : ℕ}

local notation "E" => Fin n → ℝ
local notation "𝓘ₙ" => 𝓘(ℝ, E)

/-- The constant coordinate vector field, valued in the tangent bundle. -/
def coordinateField (i : Fin n) (x : E) : TangentSpace 𝓘ₙ x :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (Pi.single i 1)

private theorem coordinateField_mdiff (i : Fin n) (x : E) :
    MDifferentiableAt 𝓘ₙ (𝓘ₙ).tangent
      (fun y => (⟨y, coordinateField i y⟩ : TangentBundle 𝓘ₙ (E))) x := by
  have h := (contMDiffAt_vectorSpace_iff_contDiffAt (𝕜 := ℝ) (V := coordinateField i)
    (x := x) (n := 1)).mpr (show ContDiffAt ℝ 1 (fun _ : E => (Pi.single i 1 : Fin n → ℝ)) x from
      contDiffAt_const)
  exact h.mdifferentiableAt one_ne_zero

private theorem coordinateField_bracket (i j : Fin n) (x : E) :
    mlieBracket 𝓘ₙ (coordinateField i) (coordinateField j) x = 0 := by
  rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  change lieBracketWithin ℝ (fun _ : E => Pi.single i (1 : ℝ))
    (fun _ : E => Pi.single j (1 : ℝ)) Set.univ x = 0
  simp [lieBracket]

private theorem coordinateField_expand (x : E) (v : TangentSpace 𝓘ₙ x) :
    ∑ i : Fin n, (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v) i • coordinateField i x = v := by
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
  rw [map_sum]
  simp only [map_smul, coordinateField, ContinuousLinearEquiv.apply_symm_apply]
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private theorem derivative_sum (c : CovariantDerivative 𝓘ₙ (E)
    (fun x : E => TangentSpace 𝓘ₙ x))
    (x : E) (W : Fin n → ∀ x : E, TangentSpace 𝓘ₙ x)
    (hW : ∀ i, MDifferentiableAt 𝓘ₙ (𝓘ₙ).tangent
      (fun y => (⟨y, W i y⟩ : TangentBundle 𝓘ₙ (E))) x) (s : Finset (Fin n)) :
    MDifferentiableAt 𝓘ₙ (𝓘ₙ).tangent
      (fun y => (⟨y, (∑ i ∈ s, W i) y⟩ : TangentBundle 𝓘ₙ (E))) x ∧
      c (∑ i ∈ s, W i) x = ∑ i ∈ s, c (W i) x := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, c.zero]
    exact ⟨mdifferentiableAt_zeroSection _ _, rfl⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨mdifferentiableAt_add_section (hW i) ih.1,
      (c.isCovariantDerivativeOnUniv.add (hW i) ih.1).trans (by rw [ih.2])⟩

variable (g : MetricField n)
  [RiemannianBundle (fun x : Fin n → ℝ => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)]

/-- Local identification of the ambient Riemannian metric with the chart metric. -/
def MatchesBundleMetric : Prop :=
  ∀ x ∈ g.domain, ∀ i j : Fin n,
    inner ℝ (coordinateField i x) (coordinateField j x) = g.val x i j

private theorem coordinateField_derivative (h : g.MatchesBundleMetric)
    {x : E} (hx : x ∈ g.domain) (i j k : Fin n) :
    (mvfderiv 𝓘ₙ (fun y => inner ℝ (coordinateField j y) (coordinateField k y)) x)
      (coordinateField i x) = partialDeriv i (fun y => g.val y j k) x := by
  rw [mvfderiv_eq_fderiv]
  exact partialDeriv_congr_on (f := fun y => inner ℝ (coordinateField j y) (coordinateField k y))
    i g.isOpen_domain hx (fun y hy => h y hy j k)

private theorem coordinateField_raise (h : g.MatchesBundleMetric)
    {x : E} (hx : x ∈ g.domain) (v : TangentSpace 𝓘ₙ x) (ρ : Fin n) :
    ∑ σ : Fin n, g.inv x ρ σ * inner ℝ v (coordinateField σ x) =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) x v ρ := by
  have hv (σ : Fin n) : inner ℝ v (coordinateField σ x) =
      ∑ i : Fin n, g.val x σ i * NormedSpace.fromTangentSpace (𝕜 := ℝ) x v i := by
    conv_lhs => rw [← coordinateField_expand x v]
    simp only [sum_inner, real_inner_smul_left, h x hx]
    exact Finset.sum_congr rfl fun i _ => by rw [g.symm_apply hx i σ, mul_comm]
  simp_rw [hv, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, g.sum_inv_mul hx]
  simp

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, Fin n → ℝ) 1 (Fin n → ℝ)
  (fun x : Fin n → ℝ => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)]

/-- Mathlib's Koszul formula in a coordinate basis gives the Christoffel symbols
of the first kind. The Lie brackets vanish because these fields are constant. -/
theorem leviCivitaConnection_inner_eq_christoffelLower (h : g.MatchesBundleMetric)
    {x : E} (hx : x ∈ g.domain) (σ μ ν : Fin n) :
    inner ℝ (leviCivitaConnection 𝓘ₙ (E) (coordinateField ν) x (coordinateField μ x))
      (coordinateField σ x) = g.christoffelLower σ μ ν x := by
  rw [leviCivitaConnection_apply_inner 𝓘ₙ (coordinateField_mdiff μ x)
    (coordinateField_mdiff ν x) (coordinateField_mdiff σ x)]
  simp only [coordinateField_bracket, inner_zero_right, sub_zero, add_zero,
    g.coordinateField_derivative h hx, christoffelLower, g.partialDeriv_val_symm hx ν σ μ]
  ring

/-- The μ-directional covariant derivative of the ν-th coordinate field,
computed by Mathlib's bundled Levi-Civita connection, has ρ-component Γ^ρ_{μν}. -/
theorem leviCivitaConnection_eq_christoffel (h : g.MatchesBundleMetric)
    {x : E} (hx : x ∈ g.domain) (ρ μ ν : Fin n) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x
      (leviCivitaConnection 𝓘ₙ (E) (coordinateField ν) x (coordinateField μ x)) ρ =
      g.christoffel ρ μ ν x := by
  rw [← g.coordinateField_raise h hx]
  simp_rw [g.leviCivitaConnection_inner_eq_christoffelLower h hx]
  rfl

private theorem derivative_smul_coordinate (h : g.MatchesBundleMetric)
    {x : E} (hx : x ∈ g.domain) (ρ μ i : Fin n) (f : (E) → ℝ)
    (hf : MDifferentiableAt 𝓘ₙ 𝓘(ℝ, ℝ) f x) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x
      (leviCivitaConnection 𝓘ₙ (E) (f • coordinateField i) x (coordinateField μ x)) ρ =
      (if i = ρ then partialDeriv μ f x else 0) + g.christoffel ρ μ i x * f x := by
  rw [(leviCivitaConnection 𝓘ₙ (E)).isCovariantDerivativeOnUniv.leibniz
    (coordinateField_mdiff i x) hf]
  rw [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, map_smul, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, g.leviCivitaConnection_eq_christoffel h hx,
    mvfderiv_eq_fderiv]
  change f x * g.christoffel ρ μ i x + partialDeriv μ f x * ((Pi.single i 1 : Fin n → ℝ) ρ) = _
  by_cases he : i = ρ
  · simp [he, add_comm, mul_comm]
  · simp [he, Ne.symm he, mul_comm]

/-- Agreement extends by the Leibniz rule to every differentiable vector field in the chart. -/
theorem leviCivitaConnection_eq_covDerivVector (h : g.MatchesBundleMetric)
    {x : E} (hx : x ∈ g.domain) (V : (E) → (E))
    (hV : ∀ i, DifferentiableAt ℝ (fun y => V y i) x) (μ ρ : Fin n) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x
      (leviCivitaConnection 𝓘ₙ (E)
        (fun y => (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (V y))
        x (coordinateField μ x)) ρ = g.covDerivVector V μ ρ x := by
  let W : Fin n → ∀ y : E, TangentSpace 𝓘ₙ y :=
    fun i => (fun y => V y i) • coordinateField i
  have hWi (i : Fin n) : MDifferentiableAt 𝓘ₙ 𝓘(ℝ, ℝ) (fun y => V y i) x :=
    mdifferentiableAt_iff_differentiableAt.mpr (hV i)
  have hW (i : Fin n) : MDifferentiableAt 𝓘ₙ (𝓘ₙ).tangent
      (fun y => (⟨y, W i y⟩ : TangentBundle 𝓘ₙ (E))) x :=
    (hWi i).smul_section (coordinateField_mdiff i x)
  have hexp : (fun y => (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (V y)) =
      ∑ i, W i := by
    funext y
    rw [Finset.sum_apply]
    exact (coordinateField_expand y ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (V y))).symm
  rw [hexp, (derivative_sum _ x W hW Finset.univ).2, sum_apply,
    map_sum, Finset.sum_apply]
  simp_rw [show ∀ i, NormedSpace.fromTangentSpace (𝕜 := ℝ) x
      (leviCivitaConnection 𝓘ₙ (E) (W i) x (coordinateField μ x)) ρ =
      (if i = ρ then partialDeriv μ (fun y => V y i) x else 0) +
        g.christoffel ρ μ i x * V x i from
      fun i => g.derivative_smul_coordinate h hx ρ μ i _ (hWi i)]
  simp [Finset.sum_add_distrib, covDerivVector]

end PseudoRiemannian.MetricField
