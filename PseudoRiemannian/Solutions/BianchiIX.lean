import PseudoRiemannian.Frame.BianchiClassA
import PseudoRiemannian.Solutions.TimeFunctions

/-!
# Bianchi Type IX (Mixmaster) Spacetime via SU(2) Left-Invariant Coframe

This file constructs the 4-dimensional Lorentzian Bianchi type IX spacetime using the
normalized SU(2) left-invariant 3-coframe in Euler angles `(t, ψ, θ, φ)` and applies the
general Bianchi Class A Cartan moving-frame machinery (`PseudoRiemannian.Frame.BianchiClassA`).

## Contents
* `su2Domain`, `su2Coframe`, `su2Coframe_det`, `su2Spatial`: normalized SU(2) left-invariant
  3-coframe satisfying the Maurer–Cartan equations with `(n₁, n₂, n₃) = (-2, -2, -2)`.
* `bianchiIXMetric` and `bianchiIXCoframe`: the 4D Lorentzian Bianchi IX metric and
  orthonormal coframe `e⁰ = dt, e¹ = a₁(t) σ⁰, e² = a₂(t) σ¹, e³ = a₃(t) σ²`.
* Exact 3D spatial Ricci scalar (`bianchiIXSpatialRicciScalar`, `bianchiIX_spatialRicciScalar`),
  4D Ricci scalar curvature (`bianchiIXRicciScalar`, `bianchiIX_scalarCurvature`),
  4D Einstein `00` component / Hamiltonian constraint (`bianchiIXEinstein00`,
  `bianchiIX_einstein_00`, `bianchiIX_hamiltonian_constraint`), and the volume-curvature
  identity (`bianchiIX_volume_ricci_identity`).
* Closed FLRW (`k = +1`) isotropic limit (`bianchiIX_closed_flrw_spatialRicciScalar`,
  `bianchiIX_closed_flrw_scalarCurvature`, `bianchiIX_closed_flrw_einstein_00`).
* Domain existence lemma (`bianchiIX_exists_point`).
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-! ## SU(2) Left-Invariant 3-Coframe in Euler Angles `(ψ, θ, φ)` -/

/-- The coordinate domain `{y : Fin 3 → ℝ | sin (y 1) ≠ 0}` for Euler angles `(ψ, θ, φ)` on SU(2). -/
def su2Domain : Set (Fin 3 → ℝ) :=
  {y | Real.sin (y 1) ≠ 0}

/-- `su2Domain` is open in `Fin 3 → ℝ`. -/
theorem isOpen_su2Domain : IsOpen su2Domain :=
  isOpen_ne.preimage (Real.continuous_sin.comp (continuous_apply 1))

/-- The normalized SU(2) left-invariant 3-coframe in Euler angles `(ψ, θ, φ) = (y 0, y 1, y 2)`:
* `σ⁰ = (0, cos ψ / 2, sin ψ sin θ / 2)`
* `σ¹ = (0, -sin ψ / 2, cos ψ sin θ / 2)`
* `σ² = (1/2, 0, cos θ / 2)`. -/
noncomputable def su2Coframe (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 1 => Real.cos (y 0) / 2
    | 0, 2 => Real.sin (y 0) * Real.sin (y 1) / 2
    | 1, 1 => -Real.sin (y 0) / 2
    | 1, 2 => Real.cos (y 0) * Real.sin (y 1) / 2
    | 2, 0 => 1 / 2
    | 2, 2 => Real.cos (y 1) / 2
    | _, _ => 0

/-- Determinant of the SU(2) left-invariant 3-coframe: `det σ = (1 / 8) sin θ`. -/
theorem su2Coframe_det (y : Fin 3 → ℝ) :
    (su2Coframe y).det = (1 / 8 : ℝ) * Real.sin (y 1) := by
  rw [Matrix.det_fin_three]
  simp only [su2Coframe, Matrix.of_apply]
  linear_combination (Real.sin (y 1) / 8) * Real.cos_sq_add_sin_sq (y 0)

/-- Non-degeneracy of `su2Coframe` on `su2Domain`. -/
theorem su2Coframe_det_ne_zero {y : Fin 3 → ℝ} (hy : y ∈ su2Domain) :
    (su2Coframe y).det ≠ 0 := by
  rw [su2Coframe_det]
  exact mul_ne_zero (by norm_num) hy

/-- Every entry of `su2Coframe` is `C^2` on `su2Domain`. -/
theorem su2Coframe_smooth (i j : Fin 3) :
    ContDiffOn ℝ 2 (fun y => su2Coframe y i j) su2Domain := by
  have h0 : ContDiff ℝ 2 (fun y : Fin 3 → ℝ => y 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ 2 (fun y : Fin 3 → ℝ => y 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (1 : Fin 3)).contDiff
  have hsin0 : ContDiff ℝ 2 (fun y : Fin 3 → ℝ => Real.sin (y 0)) := Real.contDiff_sin.comp h0
  have hcos0 : ContDiff ℝ 2 (fun y : Fin 3 → ℝ => Real.cos (y 0)) := Real.contDiff_cos.comp h0
  have hsin1 : ContDiff ℝ 2 (fun y : Fin 3 → ℝ => Real.sin (y 1)) := Real.contDiff_sin.comp h1
  have hcos1 : ContDiff ℝ 2 (fun y : Fin 3 → ℝ => Real.cos (y 1)) := Real.contDiff_cos.comp h1
  fin_cases i <;> fin_cases j <;> simp only [su2Coframe, Matrix.of_apply]
  · exact contDiffOn_const
  · exact (hcos0.div_const 2).contDiffOn
  · exact ((hsin0.mul hsin1).div_const 2).contDiffOn
  · exact contDiffOn_const
  · exact (hsin0.neg.div_const 2).contDiffOn
  · exact ((hcos0.mul hsin1).div_const 2).contDiffOn
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact (hcos1.div_const 2).contDiffOn

private theorem partialDeriv_su2_cos0_div2 (μ : Fin 3) (y : Fin 3 → ℝ) :
    partialDeriv μ (fun z : Fin 3 → ℝ => Real.cos (z 0) / 2) y =
      if (0 : Fin 3) = μ then -Real.sin (y 0) / 2 else 0 := by
  have h := partialDeriv_comp_coord (φ := fun t => Real.cos t / 2) (x := y) μ 0
    ((Real.differentiable_cos.differentiableAt).div_const 2)
  rw [h]
  have hd : deriv (fun t => Real.cos t / 2) (y 0) = -Real.sin (y 0) / 2 := by
    rw [deriv_div_const, Real.deriv_cos]
  rw [hd]

private theorem partialDeriv_su2_neg_sin0_div2 (μ : Fin 3) (y : Fin 3 → ℝ) :
    partialDeriv μ (fun z : Fin 3 → ℝ => -Real.sin (z 0) / 2) y =
      if (0 : Fin 3) = μ then -Real.cos (y 0) / 2 else 0 := by
  have h := partialDeriv_comp_coord (φ := fun t => -Real.sin t / 2) (x := y) μ 0
    (((Real.differentiable_sin.differentiableAt).neg).div_const 2)
  rw [h]
  have hd : deriv (fun t => -Real.sin t / 2) (y 0) = -Real.cos (y 0) / 2 := by
    rw [deriv_div_const, deriv.fun_neg, Real.deriv_sin]
  rw [hd]

private theorem partialDeriv_su2_cos1_div2 (μ : Fin 3) (y : Fin 3 → ℝ) :
    partialDeriv μ (fun z : Fin 3 → ℝ => Real.cos (z 1) / 2) y =
      if (1 : Fin 3) = μ then -Real.sin (y 1) / 2 else 0 := by
  have h := partialDeriv_comp_coord (φ := fun t => Real.cos t / 2) (x := y) μ 1
    ((Real.differentiable_cos.differentiableAt).div_const 2)
  rw [h]
  have hd : deriv (fun t => Real.cos t / 2) (y 1) = -Real.sin (y 1) / 2 := by
    rw [deriv_div_const, Real.deriv_cos]
  rw [hd]

private theorem partialDeriv_su2_sin0_sin1_div2 (μ : Fin 3) (y : Fin 3 → ℝ) :
    partialDeriv μ (fun z : Fin 3 → ℝ => Real.sin (z 0) * Real.sin (z 1) / 2) y =
      (1 / 2 : ℝ) *
        ((if (0 : Fin 3) = μ then Real.cos (y 0) else 0) * Real.sin (y 1) +
         Real.sin (y 0) * (if (1 : Fin 3) = μ then Real.cos (y 1) else 0)) := by
  have h0 : DifferentiableAt ℝ (fun z : Fin 3 → ℝ => Real.sin (z 0)) y := by
    change DifferentiableAt ℝ (Real.sin ∘ fun z : Fin 3 → ℝ => z 0) y
    exact Real.differentiable_sin.differentiableAt.comp y (differentiableAt_apply 0 y)
  have h1 : DifferentiableAt ℝ (fun z : Fin 3 → ℝ => Real.sin (z 1)) y := by
    change DifferentiableAt ℝ (Real.sin ∘ fun z : Fin 3 → ℝ => z 1) y
    exact Real.differentiable_sin.differentiableAt.comp y (differentiableAt_apply 1 y)
  have heq : (fun z : Fin 3 → ℝ => Real.sin (z 0) * Real.sin (z 1) / 2) =
      fun z => (1 / 2 : ℝ) * (Real.sin (z 0) * Real.sin (z 1)) := by
    ext z; ring
  rw [heq, partialDeriv_const_mul μ (1 / 2 : ℝ) (h0.fun_mul h1), partialDeriv_mul μ h0 h1,
      partialDeriv_comp_coord (x := y) μ 0 Real.differentiable_sin.differentiableAt,
      partialDeriv_comp_coord (x := y) μ 1 Real.differentiable_sin.differentiableAt]
  simp [Real.deriv_sin]

private theorem partialDeriv_su2_cos0_sin1_div2 (μ : Fin 3) (y : Fin 3 → ℝ) :
    partialDeriv μ (fun z : Fin 3 → ℝ => Real.cos (z 0) * Real.sin (z 1) / 2) y =
      (1 / 2 : ℝ) *
        ((if (0 : Fin 3) = μ then -Real.sin (y 0) else 0) * Real.sin (y 1) +
         Real.cos (y 0) * (if (1 : Fin 3) = μ then Real.cos (y 1) else 0)) := by
  have h0 : DifferentiableAt ℝ (fun z : Fin 3 → ℝ => Real.cos (z 0)) y := by
    change DifferentiableAt ℝ (Real.cos ∘ fun z : Fin 3 → ℝ => z 0) y
    exact Real.differentiable_cos.differentiableAt.comp y (differentiableAt_apply 0 y)
  have h1 : DifferentiableAt ℝ (fun z : Fin 3 → ℝ => Real.sin (z 1)) y := by
    change DifferentiableAt ℝ (Real.sin ∘ fun z : Fin 3 → ℝ => z 1) y
    exact Real.differentiable_sin.differentiableAt.comp y (differentiableAt_apply 1 y)
  have heq : (fun z : Fin 3 → ℝ => Real.cos (z 0) * Real.sin (z 1) / 2) =
      fun z => (1 / 2 : ℝ) * (Real.cos (z 0) * Real.sin (z 1)) := by
    ext z; ring
  rw [heq, partialDeriv_const_mul μ (1 / 2 : ℝ) (h0.fun_mul h1), partialDeriv_mul μ h0 h1,
      partialDeriv_comp_coord (x := y) μ 0 Real.differentiable_cos.differentiableAt,
      partialDeriv_comp_coord (x := y) μ 1 Real.differentiable_sin.differentiableAt]
  simp [Real.deriv_cos, Real.deriv_sin]

/-- First Maurer–Cartan equation for the SU(2) coframe: `dσ⁰ = -2 σ¹ ∧ σ²`. -/
theorem su2Coframe_mc0 (y : Fin 3 → ℝ) (μ ν : Fin 3) :
    partialDeriv μ (fun z => su2Coframe z 0 ν) y -
      partialDeriv ν (fun z => su2Coframe z 0 μ) y =
      (-2 : ℝ) * (su2Coframe y 1 μ * su2Coframe y 2 ν -
        su2Coframe y 1 ν * su2Coframe y 2 μ) := by
  fin_cases μ <;> fin_cases ν <;>
    simp [su2Coframe, partialDeriv_su2_cos0_div2, partialDeriv_su2_sin0_sin1_div2] <;> ring

/-- Second Maurer–Cartan equation for the SU(2) coframe: `dσ¹ = -2 σ² ∧ σ⁰`. -/
theorem su2Coframe_mc1 (y : Fin 3 → ℝ) (μ ν : Fin 3) :
    partialDeriv μ (fun z => su2Coframe z 1 ν) y -
      partialDeriv ν (fun z => su2Coframe z 1 μ) y =
      (-2 : ℝ) * (su2Coframe y 2 μ * su2Coframe y 0 ν -
        su2Coframe y 2 ν * su2Coframe y 0 μ) := by
  fin_cases μ <;> fin_cases ν <;>
    simp [su2Coframe, partialDeriv_su2_neg_sin0_div2, partialDeriv_su2_cos0_sin1_div2] <;> ring

/-- Third Maurer–Cartan equation for the SU(2) coframe: `dσ² = -2 σ⁰ ∧ σ¹`. -/
theorem su2Coframe_mc2 (y : Fin 3 → ℝ) (μ ν : Fin 3) :
    partialDeriv μ (fun z => su2Coframe z 2 ν) y -
      partialDeriv ν (fun z => su2Coframe z 2 μ) y =
      (-2 : ℝ) * (su2Coframe y 0 μ * su2Coframe y 1 ν -
        su2Coframe y 0 ν * su2Coframe y 1 μ) := by
  fin_cases μ <;> fin_cases ν <;>
    simp [su2Coframe, partialDeriv_su2_cos1_div2]
  · linear_combination (Real.sin (y 1) / 2) * Real.cos_sq_add_sin_sq (y 0)
  · linear_combination (Real.sin (y 1) / 2) * Real.cos_sq_add_sin_sq (y 0)

/-- The SU(2) left-invariant 3-coframe packaged as a `BianchiClassASpatial` with
structure constants `(n₁, n₂, n₃) = (-2, -2, -2)`. -/
noncomputable def su2Spatial : BianchiClassASpatial where
  domain := su2Domain
  isOpen_domain := isOpen_su2Domain
  σ := su2Coframe
  det_ne_zero := fun _ hy => su2Coframe_det_ne_zero hy
  smooth := su2Coframe_smooth
  n₁ := -2
  n₂ := -2
  n₃ := -2
  mc0 := fun y _ => su2Coframe_mc0 y
  mc1 := fun y _ => su2Coframe_mc1 y
  mc2 := fun y _ => su2Coframe_mc2 y

/-! ## Bianchi Type IX Metric, Coframe, and Curvature Theorems -/

/-- The 4D Lorentzian Bianchi type IX metric field in Euler-angle coordinates `(t, ψ, θ, φ)`:
`ds² = -dt² + a₁(t)² (σ⁰)² + a₂(t)² (σ¹)² + a₃(t)² (σ²)²`. -/
noncomputable def bianchiIXMetric (a₁ a₂ a₃ : ℝ → ℝ)
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃) :
    MetricField 4 :=
  bianchiClassAMetric su2Spatial a₁ a₂ a₃ ha₁ ha₂ ha₃

/-- The 4D Lorentzian orthonormal coframe for the Bianchi type IX metric. -/
noncomputable def bianchiIXCoframe (a₁ a₂ a₃ : ℝ → ℝ)
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃) :
    OrthonormalCoframe 3 (bianchiIXMetric a₁ a₂ a₃ ha₁ ha₂ ha₃) (-1) :=
  bianchiClassACoframe su2Spatial a₁ a₂ a₃ ha₁ ha₂ ha₃

/-- The 3D spatial Ricci scalar of constant-time slices in Bianchi type IX:
`³R = 2 (2 a₁² a₂² + 2 a₂² a₃² + 2 a₃² a₁² - a₁⁴ - a₂⁴ - a₃⁴) / (a₁² a₂² a₃²)`. -/
noncomputable def bianchiIXSpatialRicciScalar (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * (2 * a₁ t ^ 2 * a₂ t ^ 2 + 2 * a₂ t ^ 2 * a₃ t ^ 2 + 2 * a₃ t ^ 2 * a₁ t ^ 2 -
       a₁ t ^ 4 - a₂ t ^ 4 - a₃ t ^ 4) /
    (a₁ t ^ 2 * a₂ t ^ 2 * a₃ t ^ 2)

/-- The 4D Bianchi IX Ricci scalar curvature as a function of cosmic time `t`:
`R(t) = 2 (a₁''/a₁ + a₂''/a₂ + a₃''/a₃) + Q + ³R`. -/
noncomputable def bianchiIXRicciScalar (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * (deriv (deriv a₁) t / a₁ t + deriv (deriv a₂) t / a₂ t + deriv (deriv a₃) t / a₃ t) +
    bianchiClassA_Q a₁ a₂ a₃ t +
    bianchiIXSpatialRicciScalar a₁ a₂ a₃ t

/-- The 4D Bianchi IX Einstein `00` component (Hamiltonian constraint) as a function of cosmic
time `t`: `G_{00}(t) = Q / 2 + ³R / 2`. -/
noncomputable def bianchiIXEinstein00 (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  bianchiClassA_Q a₁ a₂ a₃ t / 2 + bianchiIXSpatialRicciScalar a₁ a₂ a₃ t / 2

/-- Specialization of the general Bianchi Class A spatial Ricci scalar to `(n₁, n₂, n₃) = (-2, -2, -2)`:
`³R = 2 (2 a₁² a₂² + 2 a₂² a₃² + 2 a₃² a₁² - a₁⁴ - a₂⁴ - a₃⁴) / (a₁² a₂² a₃²)`. -/
theorem bianchiIX_spatialRicciScalar (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) :
    bianchiClassA_spatialRicciScalar (-2) (-2) (-2) a₁ a₂ a₃ t =
      bianchiIXSpatialRicciScalar a₁ a₂ a₃ t := by
  unfold bianchiClassA_spatialRicciScalar bianchiIXSpatialRicciScalar
  ring

/-- Exact 4D Ricci scalar curvature of the Bianchi type IX spacetime:
`R(x) = bianchiIXRicciScalar a₁ a₂ a₃ (x 0)`. -/
theorem bianchiIX_scalarCurvature {a₁ a₂ a₃ : ℝ → ℝ}
    {ha₁ : ContDiff ℝ 2 a₁} {ha₂ : ContDiff ℝ 2 a₂} {ha₃ : ContDiff ℝ 2 a₃}
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiIXMetric a₁ a₂ a₃ ha₁ ha₂ ha₃).domain) :
    (bianchiIXMetric a₁ a₂ a₃ ha₁ ha₂ ha₃).scalarCurvature x =
      bianchiIXRicciScalar a₁ a₂ a₃ (x 0) := by
  rw [bianchiIXMetric, bianchiClassA_scalarCurvature su2Spatial ha₁ ha₂ ha₃ hx]
  unfold bianchiClassA_ricciScalar bianchiIXRicciScalar
  change _ + _ + bianchiClassA_spatialRicciScalar (-2) (-2) (-2) a₁ a₂ a₃ (x 0) = _
  rw [bianchiIX_spatialRicciScalar]

/-- Exact 4D Einstein `00` component of the Bianchi type IX spacetime:
`G_{00}(x) = Q / 2 + ³R / 2 = bianchiIXEinstein00 a₁ a₂ a₃ (x 0)`. -/
theorem bianchiIX_einstein_00 {a₁ a₂ a₃ : ℝ → ℝ}
    {ha₁ : ContDiff ℝ 2 a₁} {ha₂ : ContDiff ℝ 2 a₂} {ha₃ : ContDiff ℝ 2 a₃}
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiIXMetric a₁ a₂ a₃ ha₁ ha₂ ha₃).domain) :
    (bianchiIXMetric a₁ a₂ a₃ ha₁ ha₂ ha₃).einstein 0 0 x =
      bianchiIXEinstein00 a₁ a₂ a₃ (x 0) := by
  rw [bianchiIXMetric, bianchiClassA_einstein_00 su2Spatial ha₁ ha₂ ha₃ hx]
  unfold bianchiClassA_einstein00 bianchiIXEinstein00
  change _ + bianchiClassA_spatialRicciScalar (-2) (-2) (-2) a₁ a₂ a₃ (x 0) / 2 = _
  rw [bianchiIX_spatialRicciScalar]

/-- Bianchi IX Hamiltonian constraint equivalence:
`G_{00} = κ² ρ + Λ ↔ Q / 2 + ³R / 2 = κ² ρ + Λ`. -/
theorem bianchiIX_hamiltonian_constraint {a₁ a₂ a₃ : ℝ → ℝ}
    {ha₁ : ContDiff ℝ 2 a₁} {ha₂ : ContDiff ℝ 2 a₂} {ha₃ : ContDiff ℝ 2 a₃}
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiIXMetric a₁ a₂ a₃ ha₁ ha₂ ha₃).domain)
    (κ ρ Λ : ℝ) :
    (bianchiIXMetric a₁ a₂ a₃ ha₁ ha₂ ha₃).einstein 0 0 x = κ ^ 2 * ρ + Λ ↔
      bianchiClassA_Q a₁ a₂ a₃ (x 0) / 2 + bianchiIXSpatialRicciScalar a₁ a₂ a₃ (x 0) / 2 =
        κ ^ 2 * ρ + Λ := by
  rw [bianchiIX_einstein_00 hx, bianchiIXEinstein00]

/-- Volume-curvature identity for Bianchi type IX:
with `V(t) = a₁(t) a₂(t) a₃(t)`, `V * R = 2 * V'' - V * Q + V * ³R`. -/
theorem bianchiIX_volume_ricci_identity {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {t : ℝ} (h1 : a₁ t ≠ 0) (h2 : a₂ t ≠ 0) (h3 : a₃ t ≠ 0) :
    let V : ℝ → ℝ := fun s => a₁ s * a₂ s * a₃ s
    V t * bianchiIXRicciScalar a₁ a₂ a₃ t =
      2 * deriv (deriv V) t - V t * bianchiClassA_Q a₁ a₂ a₃ t +
        V t * bianchiIXSpatialRicciScalar a₁ a₂ a₃ t := by
  have h := bianchiClassA_volume_ricci_identity (-2) (-2) (-2) ha₁ ha₂ ha₃ h1 h2 h3
  dsimp only at h ⊢
  rw [bianchiIX_spatialRicciScalar] at h
  have hR : bianchiClassA_ricciScalar (-2) (-2) (-2) a₁ a₂ a₃ t = bianchiIXRicciScalar a₁ a₂ a₃ t := by
    unfold bianchiClassA_ricciScalar bianchiIXRicciScalar
    rw [bianchiIX_spatialRicciScalar]
  rwa [hR] at h

/-- Closed FLRW (`k = +1`) isotropic limit of the Bianchi IX spatial Ricci scalar:
when `a₁ = a₂ = a₃ = a` and `a t ≠ 0`, `³R = 6 / a(t)²`. -/
theorem bianchiIX_closed_flrw_spatialRicciScalar {a : ℝ → ℝ} {t : ℝ} (ha : a t ≠ 0) :
    bianchiIXSpatialRicciScalar a a a t = 6 / a t ^ 2 := by
  unfold bianchiIXSpatialRicciScalar
  field_simp [ha]
  ring

/-- Closed FLRW (`k = +1`) isotropic limit of the Bianchi IX 4D Ricci scalar:
when `a₁ = a₂ = a₃ = a` and `a t ≠ 0`, `bianchiIXRicciScalar a a a t = flrwRicciScalar a 1 t`. -/
theorem bianchiIX_closed_flrw_scalarCurvature {a : ℝ → ℝ} {t : ℝ} (ha : a t ≠ 0) :
    bianchiIXRicciScalar a a a t = flrwRicciScalar a 1 t := by
  unfold bianchiIXRicciScalar bianchiClassA_Q flrwRicciScalar
  rw [bianchiIX_closed_flrw_spatialRicciScalar ha]
  field_simp [ha]
  ring

/-- Closed FLRW (`k = +1`) isotropic limit of the Bianchi IX Einstein `00` component:
when `a₁ = a₂ = a₃ = a` and `a t ≠ 0`, `bianchiIXEinstein00 a a a t = flrwEinstein00 a 1 t`. -/
theorem bianchiIX_closed_flrw_einstein_00 {a : ℝ → ℝ} {t : ℝ} (ha : a t ≠ 0) :
    bianchiIXEinstein00 a a a t = flrwEinstein00 a 1 t := by
  unfold bianchiIXEinstein00 bianchiClassA_Q flrwEinstein00
  rw [bianchiIX_closed_flrw_spatialRicciScalar ha]
  field_simp [ha]
  ring

/-- Domain existence lemma: whenever `a₁ t ≠ 0 ∧ a₂ t ≠ 0 ∧ a₃ t ≠ 0`, there exists a point
`x ∈ (bianchiIXMetric a₁ a₂ a₃ ha₁ ha₂ ha₃).domain` with `x 0 = t`. -/
theorem bianchiIX_exists_point {a₁ a₂ a₃ : ℝ → ℝ} {t : ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    (ht : a₁ t ≠ 0 ∧ a₂ t ≠ 0 ∧ a₃ t ≠ 0) :
    ∃ x ∈ (bianchiIXMetric a₁ a₂ a₃ ha₁ ha₂ ha₃).domain, x 0 = t := by
  refine ⟨![t, 0, Real.pi / 2, 0], ?_, rfl⟩
  have hsin : Real.sin (Real.pi / 2) ≠ 0 := by
    rw [Real.sin_pi_div_two]
    exact one_ne_zero
  exact ⟨ht.1, ht.2.1, ht.2.2, hsin⟩

end PseudoRiemannian
