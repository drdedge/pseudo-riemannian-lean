import PseudoRiemannian.Frame.Equivalence
import PseudoRiemannian.Basic.CurvatureDefs

/-!
# General Bianchi Class A 4D Orthonormal Coframes via Cartan's Structure Equations

This file develops the general Cartan moving-frame computation for 4-dimensional Lorentzian
Bianchi Class A cosmological spacetimes
`ds² = -dt² + a₁(t)² (σ¹)² + a₂(t)² (σ²)² + a₃(t)² (σ³)²`,
where `(σ¹, σ², σ³)` is a `C^2` invertible spatial 3-coframe on an open set `U ⊆ (Fin 3 → ℝ)`
satisfying the constant-coefficient Bianchi Class A Maurer–Cartan equations
`dσⁱ = nᵢ σʲ ∧ σᵏ` for cyclic `(i, j, k)`.

## Contents
* General `OrthonormalCoframe` curvature contraction identities (`ricci_eq_sum_curvForm`,
  `scalarCurvature_eq_sum_curvForm`).
* `BianchiClassASpatial`: data of a `C^2` spatial 3-coframe with Bianchi Class A structure
  constants `(n₁, n₂, n₃)`.
* `bianchiClassAMetric` and `bianchiClassACoframe`: the induced 4D Lorentzian `MetricField 4`
  and `OrthonormalCoframe 3 g (-1)`.
* Explicit spin connection `bianchiClassASpinConn`, proved metric-compatible and torsion-free,
  and identified with `OrthonormalCoframe.connForm` via `OrthonormalCoframe.connForm_unique`.
* Exact 4D curvature formulas via `OrthonormalCoframe.curvForm_eq_riemann`:
  - 3D spatial Ricci scalar `bianchiClassA_spatialRicciScalar`,
  - 4D Ricci `00` component `bianchiClassA_ricci_00`,
  - 4D Ricci scalar curvature `bianchiClassA_scalarCurvature`,
  - 4D Einstein `00` component (Hamiltonian constraint) `bianchiClassA_einstein_00`,
  - Volume-curvature identity `bianchiClassA_volume_ricci_identity`.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-! ## General OrthonormalCoframe Ricci and Scalar Curvature Formulas -/

namespace OrthonormalCoframe

variable {n : ℕ} {g : MetricField (n + 1)} {s : ℝ} (e : OrthonormalCoframe n g s)

/-- Coordinate Ricci tensor expressed in terms of Cartan's curvature 2-form:
`R_{σν} = ∑ a, ∑ b, ∑ ρ, E^ρ_a Ω^a_{bρν} e^b_σ`. -/
theorem ricci_eq_sum_curvForm {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 2)
    (σ ν : Fin (n + 1)) :
    g.ricci σ ν x =
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ ρ : Fin (n + 1),
        e.frame x ρ a * e.curvForm a b ρ ν x * e.coframe x b σ := by
  unfold MetricField.ricci
  simp_rw [e.riemann_eq_curvForm hx he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- Scalar curvature expressed directly as a frame-basis contraction of Cartan's curvature 2-form:
`R = ∑ a, ∑ b, η_b ∑ μ, ∑ ν, Ω^a_{bμν} E^μ_a E^ν_b`. -/
theorem scalarCurvature_eq_sum_curvForm {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain)
    (he : e.IsSmooth 2) :
    g.scalarCurvature x =
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        sigDiag n s b *
          ∑ μ : Fin (n + 1), ∑ ν : Fin (n + 1),
            e.curvForm a b μ ν x * e.frame x μ a * e.frame x ν b := by
  unfold MetricField.scalarCurvature
  have hstep : ∀ σ ν : Fin (n + 1),
      g.inv x σ ν * g.ricci σ ν x =
        ∑ c : Fin (n + 1), ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ μ : Fin (n + 1),
          sigDiag n s c * (e.coframe x b σ * e.frame x σ c) *
            (e.curvForm a b μ ν x * e.frame x μ a * e.frame x ν c) := by
    intro σ ν
    rw [e.inv_metric_eq hx σ ν, e.ricci_eq_sum_curvForm hx he σ ν]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun μ _ => by ring
  simp_rw [hstep]
  calc
    ∑ σ : Fin (n + 1), ∑ ν : Fin (n + 1), ∑ c : Fin (n + 1), ∑ a : Fin (n + 1),
        ∑ b : Fin (n + 1), ∑ μ : Fin (n + 1),
          sigDiag n s c * (e.coframe x b σ * e.frame x σ c) *
            (e.curvForm a b μ ν x * e.frame x μ a * e.frame x ν c)
      = ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
          sigDiag n s c * (∑ σ : Fin (n + 1), e.coframe x b σ * e.frame x σ c) *
            ∑ μ : Fin (n + 1), ∑ ν : Fin (n + 1),
              e.curvForm a b μ ν x * e.frame x μ a * e.frame x ν c := by
        -- Swap σ to the inside, then reorder (ν, c, a, b, μ) to (a, b, c, μ, ν)
        have h1 : ∀ f : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℝ,
            (∑ σ, ∑ ν, ∑ c, ∑ a, ∑ b, ∑ μ, f σ ν c a b μ) =
            (∑ a, ∑ b, ∑ c, ∑ μ, ∑ ν, ∑ σ, f σ ν c a b μ) := by
          intro f
          rw [Finset.sum_comm]
          trans (∑ ν, ∑ c, ∑ σ, ∑ a, ∑ b, ∑ μ, f σ ν c a b μ)
          · refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
          trans (∑ ν, ∑ c, ∑ a, ∑ σ, ∑ b, ∑ μ, f σ ν c a b μ)
          · refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
          trans (∑ ν, ∑ c, ∑ a, ∑ b, ∑ σ, ∑ μ, f σ ν c a b μ)
          · refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun c _ =>
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          trans (∑ ν, ∑ c, ∑ a, ∑ b, ∑ μ, ∑ σ, f σ ν c a b μ)
          · refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun c _ =>
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
          -- Now reorder (ν, c, a, b, μ) → (a, b, c, μ, ν)
          trans (∑ c, ∑ ν, ∑ a, ∑ b, ∑ μ, ∑ σ, f σ ν c a b μ)
          · exact Finset.sum_comm
          trans (∑ c, ∑ a, ∑ ν, ∑ b, ∑ μ, ∑ σ, f σ ν c a b μ)
          · refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
          trans (∑ a, ∑ c, ∑ ν, ∑ b, ∑ μ, ∑ σ, f σ ν c a b μ)
          · exact Finset.sum_comm
          refine Finset.sum_congr rfl fun a _ => ?_
          trans (∑ c, ∑ b, ∑ ν, ∑ μ, ∑ σ, f σ ν c a b μ)
          · refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
          trans (∑ b, ∑ c, ∑ ν, ∑ μ, ∑ σ, f σ ν c a b μ)
          · exact Finset.sum_comm
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
        rw [h1]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => ?_
        simp_rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
          sigDiag n s c * (if b = c then (1 : ℝ) else 0) *
            ∑ μ : Fin (n + 1), ∑ ν : Fin (n + 1),
              e.curvForm a b μ ν x * e.frame x μ a * e.frame x ν c := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => by rw [e.sum_coframe_mul_frame hx b c]
    _ = ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          sigDiag n s b *
            ∑ μ : Fin (n + 1), ∑ ν : Fin (n + 1),
              e.curvForm a b μ ν x * e.frame x μ a * e.frame x ν b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp

end OrthonormalCoframe

/-! ## Calculus Helpers for `x 0` and `Fin.tail x` -/

private theorem partialDeriv_comp_zero {f : ℝ → ℝ} {x : Fin 4 → ℝ} (μ : Fin 4)
    (hf : DifferentiableAt ℝ f (x 0)) :
    partialDeriv μ (fun y : Fin 4 → ℝ => f (y 0)) x =
      if μ = 0 then deriv f (x 0) else 0 := by
  rw [partialDeriv_comp_coord μ 0 hf]
  by_cases h : μ = 0
  · subst h; simp
  · have h' : (0 : Fin 4) ≠ μ := Ne.symm h
    simp [h, h']

private def tailCLM : (Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) i.succ

private theorem tailCLM_apply (x : Fin 4 → ℝ) : tailCLM x = Fin.tail x := by
  ext i
  rfl

private theorem partialDeriv_comp_tail_zero {f : (Fin 3 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f (Fin.tail x)) :
    partialDeriv 0 (fun y : Fin 4 → ℝ => f (Fin.tail y)) x = 0 := by
  have hcomp : HasFDerivAt (fun y : Fin 4 → ℝ => f (Fin.tail y))
      ((fderiv ℝ f (Fin.tail x)).comp tailCLM) x := by
    have h1 : (fun y : Fin 4 → ℝ => f (Fin.tail y)) = f ∘ tailCLM := by
      ext y; simp [tailCLM_apply]
    rw [h1]
    exact hf.hasFDerivAt.comp x tailCLM.hasFDerivAt
  unfold partialDeriv
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hz : tailCLM (Pi.single (0 : Fin 4) (1 : ℝ)) = 0 := by
    ext i
    simp [tailCLM, Fin.succ_ne_zero]
  rw [hz, map_zero]

private theorem partialDeriv_comp_tail_succ {f : (Fin 3 → ℝ) → ℝ} {x : Fin 4 → ℝ} (j : Fin 3)
    (hf : DifferentiableAt ℝ f (Fin.tail x)) :
    partialDeriv j.succ (fun y : Fin 4 → ℝ => f (Fin.tail y)) x =
      partialDeriv j f (Fin.tail x) := by
  have hcomp : HasFDerivAt (fun y : Fin 4 → ℝ => f (Fin.tail y))
      ((fderiv ℝ f (Fin.tail x)).comp tailCLM) x := by
    have h1 : (fun y : Fin 4 → ℝ => f (Fin.tail y)) = f ∘ tailCLM := by
      ext y; simp [tailCLM_apply]
    rw [h1]
    exact hf.hasFDerivAt.comp x tailCLM.hasFDerivAt
  unfold partialDeriv
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hs : tailCLM (Pi.single j.succ (1 : ℝ)) = Pi.single j (1 : ℝ) := by
    ext i
    simp [tailCLM, Pi.single_apply]
  rw [hs]

/-! ## Bianchi Class A Spatial Coframe and 4D Lorentzian Metric -/

/-- A `C^2` invertible spatial 3-coframe `(σ⁰, σ¹, σ²)` on an open set `domain ⊆ (Fin 3 → ℝ)`
satisfying the constant-coefficient Bianchi Class A Maurer–Cartan equations
`dσⁱ = nᵢ σʲ ∧ σᵏ` for cyclic `(i, j, k)`. -/
structure BianchiClassASpatial where
  /-- Open spatial coordinate chart. -/
  domain : Set (Fin 3 → ℝ)
  /-- Openness of `domain`. -/
  isOpen_domain : IsOpen domain
  /-- Spatial 3-coframe matrix `σ^i_μ(y)`. -/
  σ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ
  /-- Invertibility of `σ(y)` on `domain`. -/
  det_ne_zero : ∀ y ∈ domain, (σ y).det ≠ 0
  /-- `C^2` smoothness of all entries of `σ` on `domain`. -/
  smooth : ∀ i j : Fin 3, ContDiffOn ℝ 2 (fun y => σ y i j) domain
  /-- First Bianchi Class A structure constant `n₁`. -/
  n₁ : ℝ
  /-- Second Bianchi Class A structure constant `n₂`. -/
  n₂ : ℝ
  /-- Third Bianchi Class A structure constant `n₃`. -/
  n₃ : ℝ
  /-- Maurer–Cartan equation for `σ⁰`: `dσ⁰ = n₁ σ¹ ∧ σ²`. -/
  mc0 : ∀ y ∈ domain, ∀ μ ν : Fin 3,
    partialDeriv μ (fun z => σ z 0 ν) y - partialDeriv ν (fun z => σ z 0 μ) y =
      n₁ * (σ y 1 μ * σ y 2 ν - σ y 1 ν * σ y 2 μ)
  /-- Maurer–Cartan equation for `σ¹`: `dσ¹ = n₂ σ² ∧ σ⁰`. -/
  mc1 : ∀ y ∈ domain, ∀ μ ν : Fin 3,
    partialDeriv μ (fun z => σ z 1 ν) y - partialDeriv ν (fun z => σ z 1 μ) y =
      n₂ * (σ y 2 μ * σ y 0 ν - σ y 2 ν * σ y 0 μ)
  /-- Maurer–Cartan equation for `σ²`: `dσ² = n₃ σ⁰ ∧ σ¹`. -/
  mc2 : ∀ y ∈ domain, ∀ μ ν : Fin 3,
    partialDeriv μ (fun z => σ z 2 ν) y - partialDeriv ν (fun z => σ z 2 μ) y =
      n₃ * (σ y 0 μ * σ y 1 ν - σ y 0 ν * σ y 1 μ)

/-- Helper selecting the `i`-th scale factor from `(a₁, a₂, a₃)`. -/
def bianchiScaleFn (a₁ a₂ a₃ : ℝ → ℝ) : Fin 3 → ℝ → ℝ
  | 0 => a₁
  | 1 => a₂
  | 2 => a₃

/-- The open 4D coordinate domain for a Bianchi Class A spacetime:
`{x | a₁ (x 0) ≠ 0 ∧ a₂ (x 0) ≠ 0 ∧ a₃ (x 0) ≠ 0 ∧ Fin.tail x ∈ S.domain}`. -/
def bianchiClassADomain (S : BianchiClassASpatial) (a₁ a₂ a₃ : ℝ → ℝ) : Set (Fin 4 → ℝ) :=
  {x | a₁ (x 0) ≠ 0 ∧ a₂ (x 0) ≠ 0 ∧ a₃ (x 0) ≠ 0 ∧ Fin.tail x ∈ S.domain}

/-- The 4D Bianchi Class A domain is open whenever `a₁, a₂, a₃` are continuous. -/
theorem isOpen_bianchiClassADomain (S : BianchiClassASpatial) {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : Continuous a₁) (ha₂ : Continuous a₂) (ha₃ : Continuous a₃) :
    IsOpen (bianchiClassADomain S a₁ a₂ a₃) := by
  have h0 : Continuous (fun x : Fin 4 → ℝ => x 0) := continuous_apply 0
  have htail : Continuous (Fin.tail : (Fin 4 → ℝ) → (Fin 3 → ℝ)) :=
    continuous_pi fun i => continuous_apply i.succ
  exact ((isOpen_ne.preimage (ha₁.comp h0)).inter
    ((isOpen_ne.preimage (ha₂.comp h0)).inter
      ((isOpen_ne.preimage (ha₃.comp h0)).inter (S.isOpen_domain.preimage htail))))

/-- The 4×4 orthonormal coframe matrix `e^a_μ(x)` for a Bianchi Class A spacetime:
`e⁰ = dt`, `e^{i+1} = a_i(t) σ^i`. -/
def bianchiClassACoframeMatrix (S : BianchiClassASpatial) (a₁ a₂ a₃ : ℝ → ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a μ =>
    Fin.cases (Fin.cases (1 : ℝ) (fun _ => 0) μ)
      (fun i => Fin.cases (0 : ℝ)
        (fun j => bianchiScaleFn a₁ a₂ a₃ i (x 0) * S.σ (Fin.tail x) i j) μ) a

@[simp]
theorem bianchiClassACoframeMatrix_zero_zero (S : BianchiClassASpatial) (a₁ a₂ a₃ : ℝ → ℝ)
    (x : Fin 4 → ℝ) :
    bianchiClassACoframeMatrix S a₁ a₂ a₃ x 0 0 = 1 := rfl

@[simp]
theorem bianchiClassACoframeMatrix_zero_succ (S : BianchiClassASpatial) (a₁ a₂ a₃ : ℝ → ℝ)
    (x : Fin 4 → ℝ) (j : Fin 3) :
    bianchiClassACoframeMatrix S a₁ a₂ a₃ x 0 j.succ = 0 := rfl

@[simp]
theorem bianchiClassACoframeMatrix_succ_zero (S : BianchiClassASpatial) (a₁ a₂ a₃ : ℝ → ℝ)
    (x : Fin 4 → ℝ) (i : Fin 3) :
    bianchiClassACoframeMatrix S a₁ a₂ a₃ x i.succ 0 = 0 := rfl

@[simp]
theorem bianchiClassACoframeMatrix_succ_succ (S : BianchiClassASpatial) (a₁ a₂ a₃ : ℝ → ℝ)
    (x : Fin 4 → ℝ) (i j : Fin 3) :
    bianchiClassACoframeMatrix S a₁ a₂ a₃ x i.succ j.succ =
      bianchiScaleFn a₁ a₂ a₃ i (x 0) * S.σ (Fin.tail x) i j := rfl

/-- Determinant of the 4×4 Bianchi Class A coframe matrix:
`det e(x) = a₁(x 0) * a₂(x 0) * a₃(x 0) * det σ(Fin.tail x)`. -/
theorem bianchiClassACoframeMatrix_det (S : BianchiClassASpatial) (a₁ a₂ a₃ : ℝ → ℝ)
    (x : Fin 4 → ℝ) :
    (bianchiClassACoframeMatrix S a₁ a₂ a₃ x).det =
      a₁ (x 0) * a₂ (x 0) * a₃ (x 0) * (S.σ (Fin.tail x)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hsub : (bianchiClassACoframeMatrix S a₁ a₂ a₃ x).submatrix Fin.succ (Fin.succAbove 0) =
      Matrix.diagonal (fun i : Fin 3 => bianchiScaleFn a₁ a₂ a₃ i (x 0)) * S.σ (Fin.tail x) := by
    ext i j
    simp [Matrix.submatrix_apply, Matrix.diagonal_mul, Fin.succAbove_zero]
  simp only [bianchiClassACoframeMatrix_zero_zero, bianchiClassACoframeMatrix_zero_succ,
    Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three]
  rfl

/-- Non-degeneracy of the 4×4 Bianchi Class A coframe matrix on `bianchiClassADomain`. -/
theorem bianchiClassACoframeMatrix_det_ne_zero (S : BianchiClassASpatial) (a₁ a₂ a₃ : ℝ → ℝ)
    {x : Fin 4 → ℝ} (hx : x ∈ bianchiClassADomain S a₁ a₂ a₃) :
    (bianchiClassACoframeMatrix S a₁ a₂ a₃ x).det ≠ 0 := by
  rw [bianchiClassACoframeMatrix_det]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx.1 hx.2.1) hx.2.2.1)
    (S.det_ne_zero (Fin.tail x) hx.2.2.2)

/-- The 4D Lorentzian metric field `g = eᵀ η e` for a Bianchi Class A spacetime. -/
def bianchiClassAMetric (S : BianchiClassASpatial) (a₁ a₂ a₃ : ℝ → ℝ)
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃) :
    MetricField 4 where
  domain := bianchiClassADomain S a₁ a₂ a₃
  isOpen_domain := isOpen_bianchiClassADomain S ha₁.continuous ha₂.continuous ha₃.continuous
  val x := Matrix.of fun μ ν =>
    ∑ a : Fin 4, sigDiag 3 (-1) a *
      bianchiClassACoframeMatrix S a₁ a₂ a₃ x a μ *
      bianchiClassACoframeMatrix S a₁ a₂ a₃ x a ν
  symm x _ := by
    ext μ ν
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun a _ => by ring
  det_ne_zero x hx := by
    have hmat : Matrix.of (fun μ ν : Fin 4 =>
        ∑ a : Fin 4, sigDiag 3 (-1) a *
          bianchiClassACoframeMatrix S a₁ a₂ a₃ x a μ *
          bianchiClassACoframeMatrix S a₁ a₂ a₃ x a ν) =
        (bianchiClassACoframeMatrix S a₁ a₂ a₃ x)ᵀ * etaMatrix 3 (-1) *
          bianchiClassACoframeMatrix S a₁ a₂ a₃ x := by
      ext μ ν
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, etaMatrix,
        Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      have : ∑ b : Fin 4,
          bianchiClassACoframeMatrix S a₁ a₂ a₃ x b μ *
            (if b = a then sigDiag 3 (-1) b else 0) *
            bianchiClassACoframeMatrix S a₁ a₂ a₃ x a ν =
          bianchiClassACoframeMatrix S a₁ a₂ a₃ x a μ * sigDiag 3 (-1) a *
            bianchiClassACoframeMatrix S a₁ a₂ a₃ x a ν := by
        simp
      rw [this]
      ring
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have heta : (etaMatrix 3 (-1)).det ≠ 0 := by
      simp [etaMatrix, Matrix.det_diagonal, Fin.prod_univ_succ]
    have he : (bianchiClassACoframeMatrix S a₁ a₂ a₃ x).det ≠ 0 :=
      bianchiClassACoframeMatrix_det_ne_zero S a₁ a₂ a₃ hx
    exact mul_ne_zero (mul_ne_zero he heta) he

/-- The 4D Lorentzian `OrthonormalCoframe 3 g (-1)` for a Bianchi Class A spacetime. -/
def bianchiClassACoframe (S : BianchiClassASpatial) (a₁ a₂ a₃ : ℝ → ℝ)
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃) :
    OrthonormalCoframe 3 (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃) (-1) where
  hs := by norm_num
  coframe := bianchiClassACoframeMatrix S a₁ a₂ a₃
  det_ne_zero := fun _ hx => bianchiClassACoframeMatrix_det_ne_zero S a₁ a₂ a₃ hx
  metric_eq := fun _ _ _ _ => rfl

/-- The Bianchi Class A orthonormal coframe is `C^2` on its domain. -/
theorem bianchiClassACoframe_isSmooth (S : BianchiClassASpatial) {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃) :
    (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).IsSmooth 2 := by
  intro a μ
  refine Fin.cases ?_ (fun i => ?_) a
  · refine Fin.cases ?_ (fun _ => ?_) μ
    · exact contDiffOn_const
    · exact contDiffOn_const
  · refine Fin.cases ?_ (fun j => ?_) μ
    · exact contDiffOn_const
    · have hscale : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => bianchiScaleFn a₁ a₂ a₃ i (x 0))
          (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain := by
        have h0 : ContDiff ℝ 2 (fun x : Fin 4 → ℝ => x 0) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (0 : Fin 4)).contDiff
        fin_cases i
        · exact (ha₁.comp h0).contDiffOn
        · exact (ha₂.comp h0).contDiffOn
        · exact (ha₃.comp h0).contDiffOn
      have htail : ContDiffOn ℝ 2 (Fin.tail : (Fin 4 → ℝ) → (Fin 3 → ℝ))
          (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain := by
        have heq : (Fin.tail : (Fin 4 → ℝ) → (Fin 3 → ℝ)) = fun x => tailCLM x := by
          ext x i; rfl
        rw [heq]
        exact tailCLM.contDiff.contDiffOn
      have hσ : ContDiffOn ℝ 2 (fun x : Fin 4 → ℝ => S.σ (Fin.tail x) i j)
          (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain :=
        (S.smooth i j).comp htail (fun _ hx => hx.2.2.2)
      exact hscale.mul hσ

/-! ## Explicit Spin Connection and Cartan Structure Equations -/

/-- Spatial rotation-connection coefficients `c_k(t) * a_k(t)` for Bianchi Class A:
* `k = 0`: `(n₂ a₂² + n₃ a₃² - n₁ a₁²) / (2 a₂ a₃)`
* `k = 1`: `(n₃ a₃² + n₁ a₁² - n₂ a₂²) / (2 a₃ a₁)`
* `k = 2`: `(n₁ a₁² + n₂ a₂² - n₃ a₃²) / (2 a₁ a₂)`. -/
noncomputable def bianchiClassAOmegaCoeff (n₁ n₂ n₃ : ℝ) (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) : Fin 3 → ℝ
  | 0 => (n₂ * a₂ t ^ 2 + n₃ * a₃ t ^ 2 - n₁ * a₁ t ^ 2) / (2 * a₂ t * a₃ t)
  | 1 => (n₃ * a₃ t ^ 2 + n₁ * a₁ t ^ 2 - n₂ * a₂ t ^ 2) / (2 * a₃ t * a₁ t)
  | 2 => (n₁ * a₁ t ^ 2 + n₂ * a₂ t ^ 2 - n₃ * a₃ t ^ 2) / (2 * a₁ t * a₂ t)

/-- The explicit Levi-Civita spin connection 1-form `ω^a_{bμ}(x)` for a Bianchi Class A
orthonormal coframe. All `μ = 0` components vanish. -/
noncomputable def bianchiClassASpinConn (S : BianchiClassASpatial) (a₁ a₂ a₃ : ℝ → ℝ)
    (a b μ : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  Fin.cases (0 : ℝ) (fun m =>
    match a, b with
    | 0, 1 => deriv a₁ (x 0) * S.σ (Fin.tail x) 0 m
    | 1, 0 => deriv a₁ (x 0) * S.σ (Fin.tail x) 0 m
    | 0, 2 => deriv a₂ (x 0) * S.σ (Fin.tail x) 1 m
    | 2, 0 => deriv a₂ (x 0) * S.σ (Fin.tail x) 1 m
    | 0, 3 => deriv a₃ (x 0) * S.σ (Fin.tail x) 2 m
    | 3, 0 => deriv a₃ (x 0) * S.σ (Fin.tail x) 2 m
    | 1, 2 => bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (x 0) 2 * S.σ (Fin.tail x) 2 m
    | 2, 1 => -(bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (x 0) 2 * S.σ (Fin.tail x) 2 m)
    | 2, 3 => bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (x 0) 0 * S.σ (Fin.tail x) 0 m
    | 3, 2 => -(bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (x 0) 0 * S.σ (Fin.tail x) 0 m)
    | 3, 1 => bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (x 0) 1 * S.σ (Fin.tail x) 1 m
    | 1, 3 => -(bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (x 0) 1 * S.σ (Fin.tail x) 1 m)
    | _, _ => 0) μ

@[simp]
theorem bianchiClassASpinConn_zero_coord (S : BianchiClassASpatial) (a₁ a₂ a₃ : ℝ → ℝ)
    (a b : Fin 4) (x : Fin 4 → ℝ) :
    bianchiClassASpinConn S a₁ a₂ a₃ a b 0 x = 0 := rfl

private theorem bianchiClassASpinConn_succ_zero_succ (S : BianchiClassASpatial) (a₁ a₂ a₃ : ℝ → ℝ)
    (i m : Fin 3) (x : Fin 4 → ℝ) :
    bianchiClassASpinConn S a₁ a₂ a₃ i.succ 0 m.succ x =
      deriv (bianchiScaleFn a₁ a₂ a₃ i) (x 0) * S.σ (Fin.tail x) i m := by
  fin_cases i <;> rfl

/-- Metric compatibility of `bianchiClassASpinConn`:
`η_a ω^a_{bμ} + η_b ω^b_{aμ} = 0`. -/
theorem bianchiClassASpinConn_metric_compat (S : BianchiClassASpatial) (a₁ a₂ a₃ : ℝ → ℝ)
    (x : Fin 4 → ℝ) (a b μ : Fin 4) :
    sigDiag 3 (-1) a * bianchiClassASpinConn S a₁ a₂ a₃ a b μ x +
      sigDiag 3 (-1) b * bianchiClassASpinConn S a₁ a₂ a₃ b a μ x = 0 := by
  have hs0 : sigDiag 3 (-1) 0 = -1 := rfl
  have hs1 : sigDiag 3 (-1) 1 = 1 := rfl
  have hs2 : sigDiag 3 (-1) 2 = 1 := rfl
  have hs3 : sigDiag 3 (-1) 3 = 1 := rfl
  refine Fin.cases ?_ (fun m => ?_) μ
  · simp [bianchiClassASpinConn]
  · fin_cases a <;> fin_cases b <;>
      simp [bianchiClassASpinConn, hs0, hs1, hs2, hs3]

private theorem contDiff_two_deriv_differentiableAt {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    DifferentiableAt ℝ (deriv f) t := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h1 : ContDiff ℝ 1 (fun s : ℝ => fderiv ℝ f s 1) := hfd.clm_apply contDiff_const
  have heq : deriv f = fun s : ℝ => fderiv ℝ f s 1 := by
    ext s; rfl
  rw [heq]
  exact (h1.differentiable one_ne_zero).differentiableAt

private theorem bianchiScaleFn_differentiableAt {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    (i : Fin 3) (t : ℝ) :
    DifferentiableAt ℝ (bianchiScaleFn a₁ a₂ a₃ i) t := by
  fin_cases i
  · exact ha₁.differentiable (by norm_num) t
  · exact ha₂.differentiable (by norm_num) t
  · exact ha₃.differentiable (by norm_num) t

private theorem bianchiScaleFn_deriv_differentiableAt {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    (i : Fin 3) (t : ℝ) :
    DifferentiableAt ℝ (deriv (bianchiScaleFn a₁ a₂ a₃ i)) t := by
  fin_cases i
  · exact contDiff_two_deriv_differentiableAt ha₁ t
  · exact contDiff_two_deriv_differentiableAt ha₂ t
  · exact contDiff_two_deriv_differentiableAt ha₃ t

private theorem spatial_differentiableAt (S : BianchiClassASpatial) {y : Fin 3 → ℝ}
    (hy : y ∈ S.domain) (i j : Fin 3) :
    DifferentiableAt ℝ (fun z => S.σ z i j) y :=
  differentiableAt_of_contDiffOn S.isOpen_domain hy (by norm_num) (S.smooth i j)

private theorem partialDeriv_coframe_succ_succ_zero (S : BianchiClassASpatial) {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ bianchiClassADomain S a₁ a₂ a₃) (i j : Fin 3) :
    partialDeriv 0 (fun y => bianchiClassACoframeMatrix S a₁ a₂ a₃ y i.succ j.succ) x =
      deriv (bianchiScaleFn a₁ a₂ a₃ i) (x 0) * S.σ (Fin.tail x) i j := by
  have h1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => bianchiScaleFn a₁ a₂ a₃ i (y 0)) x :=
    (bianchiScaleFn_differentiableAt ha₁ ha₂ ha₃ i (x 0)).comp x (differentiableAt_apply 0 x)
  have h2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => S.σ (Fin.tail y) i j) x :=
    (spatial_differentiableAt S hx.2.2.2 i j).comp x tailCLM.differentiableAt
  simp only [bianchiClassACoframeMatrix_succ_succ]
  rw [partialDeriv_mul 0 h1 h2,
      partialDeriv_comp_zero 0 (bianchiScaleFn_differentiableAt ha₁ ha₂ ha₃ i (x 0)),
      partialDeriv_comp_tail_zero (spatial_differentiableAt S hx.2.2.2 i j)]
  simp

private theorem partialDeriv_coframe_succ_succ_succ (S : BianchiClassASpatial) {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ bianchiClassADomain S a₁ a₂ a₃) (i j m : Fin 3) :
    partialDeriv m.succ (fun y => bianchiClassACoframeMatrix S a₁ a₂ a₃ y i.succ j.succ) x =
      bianchiScaleFn a₁ a₂ a₃ i (x 0) * partialDeriv m (fun z => S.σ z i j) (Fin.tail x) := by
  have h1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => bianchiScaleFn a₁ a₂ a₃ i (y 0)) x :=
    (bianchiScaleFn_differentiableAt ha₁ ha₂ ha₃ i (x 0)).comp x (differentiableAt_apply 0 x)
  have h2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => S.σ (Fin.tail y) i j) x :=
    (spatial_differentiableAt S hx.2.2.2 i j).comp x tailCLM.differentiableAt
  simp only [bianchiClassACoframeMatrix_succ_succ]
  rw [partialDeriv_mul m.succ h1 h2,
      partialDeriv_comp_zero m.succ (bianchiScaleFn_differentiableAt ha₁ ha₂ ha₃ i (x 0)),
      partialDeriv_comp_tail_succ m (spatial_differentiableAt S hx.2.2.2 i j)]
  simp [Fin.succ_ne_zero]

/-- Cartan's first structure equation (zero torsion) for `bianchiClassASpinConn`. -/
theorem bianchiClassASpinConn_cartan_first_structure (S : BianchiClassASpatial) {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain)
    (a μ ν : Fin 4) :
    partialDeriv μ (fun y => (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).coframe y a ν) x -
      partialDeriv ν (fun y => (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).coframe y a μ) x +
      ∑ b : Fin 4,
        (bianchiClassASpinConn S a₁ a₂ a₃ a b μ x *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).coframe x b ν -
         bianchiClassASpinConn S a₁ a₂ a₃ a b ν x *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).coframe x b μ) = 0 := by
  have hdom : x ∈ bianchiClassADomain S a₁ a₂ a₃ := hx
  have ha1 : a₁ (x 0) ≠ 0 := hdom.1
  have ha2 : a₂ (x 0) ≠ 0 := hdom.2.1
  have ha3 : a₃ (x 0) ≠ 0 := hdom.2.2.1
  have hy : Fin.tail x ∈ S.domain := hdom.2.2.2
  have hc10 : bianchiClassACoframeMatrix S a₁ a₂ a₃ x 1 0 = 0 := rfl
  have hc20 : bianchiClassACoframeMatrix S a₁ a₂ a₃ x 2 0 = 0 := rfl
  have hc30 : bianchiClassACoframeMatrix S a₁ a₂ a₃ x 3 0 = 0 := rfl
  have hc1s : ∀ k : Fin 3, bianchiClassACoframeMatrix S a₁ a₂ a₃ x 1 k.succ =
      a₁ (x 0) * S.σ (Fin.tail x) 0 k := fun _ => rfl
  have hc2s : ∀ k : Fin 3, bianchiClassACoframeMatrix S a₁ a₂ a₃ x 2 k.succ =
      a₂ (x 0) * S.σ (Fin.tail x) 1 k := fun _ => rfl
  have hc3s : ∀ k : Fin 3, bianchiClassACoframeMatrix S a₁ a₂ a₃ x 3 k.succ =
      a₃ (x 0) * S.σ (Fin.tail x) 2 k := fun _ => rfl
  change partialDeriv μ (fun y => bianchiClassACoframeMatrix S a₁ a₂ a₃ y a ν) x -
      partialDeriv ν (fun y => bianchiClassACoframeMatrix S a₁ a₂ a₃ y a μ) x +
      ∑ b : Fin 4,
        (bianchiClassASpinConn S a₁ a₂ a₃ a b μ x *
          bianchiClassACoframeMatrix S a₁ a₂ a₃ x b ν -
         bianchiClassASpinConn S a₁ a₂ a₃ a b ν x *
          bianchiClassACoframeMatrix S a₁ a₂ a₃ x b μ) = 0
  refine Fin.cases ?_ (fun i => ?_) a
  · -- a = 0
    refine Fin.cases ?_ (fun m => ?_) μ <;> refine Fin.cases ?_ (fun n => ?_) ν
    · simp [bianchiClassASpinConn]
    · simp [Fin.sum_univ_four, bianchiClassASpinConn, hc10, hc20, hc30]
    · simp [Fin.sum_univ_four, bianchiClassASpinConn, hc10, hc20, hc30]
    · simp only [bianchiClassACoframeMatrix_zero_succ, partialDeriv_const, sub_self, zero_add,
        Fin.sum_univ_four, bianchiClassASpinConn, Fin.cases_succ, hc1s, hc2s, hc3s]
      ring
  · -- a = i.succ
    refine Fin.cases ?_ (fun m => ?_) μ <;> refine Fin.cases ?_ (fun n => ?_) ν
    · simp [bianchiClassASpinConn]
    · rw [partialDeriv_coframe_succ_succ_zero S ha₁ ha₂ ha₃ hdom i n]
      simp only [bianchiClassACoframeMatrix_succ_zero, partialDeriv_const, sub_zero,
        Fin.sum_univ_four, bianchiClassASpinConn_zero_coord, zero_mul, sub_zero, zero_sub,
        bianchiClassACoframeMatrix_zero_zero, hc10, hc20, hc30, mul_zero]
      rw [bianchiClassASpinConn_succ_zero_succ]
      ring
    · rw [partialDeriv_coframe_succ_succ_zero S ha₁ ha₂ ha₃ hdom i m]
      simp only [bianchiClassACoframeMatrix_succ_zero, partialDeriv_const, zero_sub,
        Fin.sum_univ_four, bianchiClassASpinConn_zero_coord, zero_mul, sub_zero,
        bianchiClassACoframeMatrix_zero_zero, hc10, hc20, hc30, mul_zero, add_zero]
      rw [bianchiClassASpinConn_succ_zero_succ]
      ring
    · rw [partialDeriv_coframe_succ_succ_succ S ha₁ ha₂ ha₃ hdom i n m,
          partialDeriv_coframe_succ_succ_succ S ha₁ ha₂ ha₃ hdom i m n]
      fin_cases i
      · have hmc := S.mc0 (Fin.tail x) hy m n
        have hdiff : a₁ (x 0) * partialDeriv m (fun z => S.σ z 0 n) (Fin.tail x) -
            a₁ (x 0) * partialDeriv n (fun z => S.σ z 0 m) (Fin.tail x) =
            a₁ (x 0) * (S.n₁ * (S.σ (Fin.tail x) 1 m * S.σ (Fin.tail x) 2 n -
              S.σ (Fin.tail x) 1 n * S.σ (Fin.tail x) 2 m)) := by
          rw [← mul_sub, hmc]
        change a₁ (x 0) * partialDeriv m (fun z => S.σ z 0 n) (Fin.tail x) -
          a₁ (x 0) * partialDeriv n (fun z => S.σ z 0 m) (Fin.tail x) +
          ∑ b : Fin 4, (bianchiClassASpinConn S a₁ a₂ a₃ 1 b m.succ x *
              bianchiClassACoframeMatrix S a₁ a₂ a₃ x b n.succ -
            bianchiClassASpinConn S a₁ a₂ a₃ 1 b n.succ x *
              bianchiClassACoframeMatrix S a₁ a₂ a₃ x b m.succ) = 0
        rw [hdiff]
        simp only [Fin.sum_univ_four, bianchiClassASpinConn, Fin.cases_succ,
          bianchiClassACoframeMatrix_zero_succ, hc1s, hc2s, hc3s, bianchiClassAOmegaCoeff]
        field_simp [ha1, ha2, ha3]
        ring
      · have hmc := S.mc1 (Fin.tail x) hy m n
        have hdiff : a₂ (x 0) * partialDeriv m (fun z => S.σ z 1 n) (Fin.tail x) -
            a₂ (x 0) * partialDeriv n (fun z => S.σ z 1 m) (Fin.tail x) =
            a₂ (x 0) * (S.n₂ * (S.σ (Fin.tail x) 2 m * S.σ (Fin.tail x) 0 n -
              S.σ (Fin.tail x) 2 n * S.σ (Fin.tail x) 0 m)) := by
          rw [← mul_sub, hmc]
        change a₂ (x 0) * partialDeriv m (fun z => S.σ z 1 n) (Fin.tail x) -
          a₂ (x 0) * partialDeriv n (fun z => S.σ z 1 m) (Fin.tail x) +
          ∑ b : Fin 4, (bianchiClassASpinConn S a₁ a₂ a₃ 2 b m.succ x *
              bianchiClassACoframeMatrix S a₁ a₂ a₃ x b n.succ -
            bianchiClassASpinConn S a₁ a₂ a₃ 2 b n.succ x *
              bianchiClassACoframeMatrix S a₁ a₂ a₃ x b m.succ) = 0
        rw [hdiff]
        simp only [Fin.sum_univ_four, bianchiClassASpinConn, Fin.cases_succ,
          bianchiClassACoframeMatrix_zero_succ, hc1s, hc2s, hc3s, bianchiClassAOmegaCoeff]
        field_simp [ha1, ha2, ha3]
        ring
      · have hmc := S.mc2 (Fin.tail x) hy m n
        have hdiff : a₃ (x 0) * partialDeriv m (fun z => S.σ z 2 n) (Fin.tail x) -
            a₃ (x 0) * partialDeriv n (fun z => S.σ z 2 m) (Fin.tail x) =
            a₃ (x 0) * (S.n₃ * (S.σ (Fin.tail x) 0 m * S.σ (Fin.tail x) 1 n -
              S.σ (Fin.tail x) 0 n * S.σ (Fin.tail x) 1 m)) := by
          rw [← mul_sub, hmc]
        change a₃ (x 0) * partialDeriv m (fun z => S.σ z 2 n) (Fin.tail x) -
          a₃ (x 0) * partialDeriv n (fun z => S.σ z 2 m) (Fin.tail x) +
          ∑ b : Fin 4, (bianchiClassASpinConn S a₁ a₂ a₃ 3 b m.succ x *
              bianchiClassACoframeMatrix S a₁ a₂ a₃ x b n.succ -
            bianchiClassASpinConn S a₁ a₂ a₃ 3 b n.succ x *
              bianchiClassACoframeMatrix S a₁ a₂ a₃ x b m.succ) = 0
        rw [hdiff]
        simp only [Fin.sum_univ_four, bianchiClassASpinConn, Fin.cases_succ,
          bianchiClassACoframeMatrix_zero_succ, hc1s, hc2s, hc3s, bianchiClassAOmegaCoeff]
        field_simp [ha1, ha2, ha3]
        ring

/-- Identification of the Levi-Civita spin connection `e.connForm` for Bianchi Class A via
Cartan's uniqueness theorem `OrthonormalCoframe.connForm_unique`. -/
theorem bianchiClassA_connForm_eq (S : BianchiClassASpatial) {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain)
    (a b μ : Fin 4) :
    (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).connForm a b μ x =
      bianchiClassASpinConn S a₁ a₂ a₃ a b μ x := by
  have he1 : (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).IsSmooth 1 :=
    (bianchiClassACoframe_isSmooth S ha₁ ha₂ ha₃).of_le (by norm_num)
  exact ((bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).connForm_unique hx he1
    (fun a b μ => bianchiClassASpinConn S a₁ a₂ a₃ a b μ x)
    (bianchiClassASpinConn_metric_compat S a₁ a₂ a₃ x)
    (bianchiClassASpinConn_cartan_first_structure S ha₁ ha₂ ha₃ hx) a b μ).symm

/-! ## Dual Frame Orthogonality Helpers -/

private theorem bianchiClassA_frame_zero (S : BianchiClassASpatial) {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain)
    (a : Fin 4) :
    (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x 0 a = if a = 0 then 1 else 0 := by
  have h := (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).sum_coframe_mul_frame hx 0 a
  rw [Fin.sum_univ_succ] at h
  change bianchiClassACoframeMatrix S a₁ a₂ a₃ x 0 0 *
      (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x 0 a +
      ∑ i : Fin 3, bianchiClassACoframeMatrix S a₁ a₂ a₃ x 0 i.succ *
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x i.succ a =
      if 0 = a then 1 else 0 at h
  simp only [bianchiClassACoframeMatrix_zero_zero, bianchiClassACoframeMatrix_zero_succ,
    one_mul, zero_mul, Finset.sum_const_zero, add_zero] at h
  simpa [eq_comm] using h

private theorem bianchiClassA_sum_spatial_coframe_frame (S : BianchiClassASpatial)
    {a₁ a₂ a₃ : ℝ → ℝ} (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain)
    (i j : Fin 3) :
    ∑ m : Fin 3,
      bianchiScaleFn a₁ a₂ a₃ i (x 0) * S.σ (Fin.tail x) i m *
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x m.succ j.succ =
      if i = j then 1 else 0 := by
  have h := (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).sum_coframe_mul_frame hx i.succ j.succ
  rw [Fin.sum_univ_succ] at h
  change bianchiClassACoframeMatrix S a₁ a₂ a₃ x i.succ 0 *
      (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x 0 j.succ +
      ∑ m : Fin 3, bianchiClassACoframeMatrix S a₁ a₂ a₃ x i.succ m.succ *
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x m.succ j.succ =
      if i.succ = j.succ then 1 else 0 at h
  simpa [bianchiClassACoframeMatrix_succ_zero, bianchiClassACoframeMatrix_succ_succ] using h

private theorem bianchiClassA_sum_sigma_frame (S : BianchiClassASpatial)
    {a₁ a₂ a₃ : ℝ → ℝ} (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain)
    (i j : Fin 3) :
    ∑ m : Fin 3,
      S.σ (Fin.tail x) i m *
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x m.succ j.succ =
      if i = j then (bianchiScaleFn a₁ a₂ a₃ i (x 0))⁻¹ else 0 := by
  have hsc : bianchiScaleFn a₁ a₂ a₃ i (x 0) ≠ 0 := by
    fin_cases i
    · exact hx.1
    · exact hx.2.1
    · exact hx.2.2.1
  have h := bianchiClassA_sum_spatial_coframe_frame S ha₁ ha₂ ha₃ hx i j
  have hmul : bianchiScaleFn a₁ a₂ a₃ i (x 0) *
      ∑ m : Fin 3, S.σ (Fin.tail x) i m *
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x m.succ j.succ =
      if i = j then 1 else 0 := by
    rw [Finset.mul_sum]
    convert h using 2 with m
    ring
  have hinv := congrArg (fun r => (bianchiScaleFn a₁ a₂ a₃ i (x 0))⁻¹ * r) hmul
  simp only [← mul_assoc, inv_mul_cancel₀ hsc, one_mul] at hinv
  rw [hinv]
  split_ifs <;> ring

/-! ## Curvature 2-Form Components and 4D Curvature Theorems -/

/-- The 3D spatial Ricci scalar `³R` of the constant-time slices of a Bianchi Class A spacetime:
`³R = (1/2) (2 n₁ n₂ a₁² a₂² + 2 n₂ n₃ a₂² a₃² + 2 n₃ n₁ a₃² a₁² - n₁² a₁⁴ - n₂² a₂⁴ - n₃² a₃⁴) / (a₁² a₂² a₃²)`. -/
noncomputable def bianchiClassA_spatialRicciScalar (n₁ n₂ n₃ : ℝ) (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (2 * n₁ * n₂ * a₁ t ^ 2 * a₂ t ^ 2 +
     2 * n₂ * n₃ * a₂ t ^ 2 * a₃ t ^ 2 +
     2 * n₃ * n₁ * a₃ t ^ 2 * a₁ t ^ 2 -
     n₁ ^ 2 * a₁ t ^ 4 -
     n₂ ^ 2 * a₂ t ^ 4 -
     n₃ ^ 2 * a₃ t ^ 4) /
    (a₁ t ^ 2 * a₂ t ^ 2 * a₃ t ^ 2)

/-- The extrinsic expansion-rate cross term `Q = 2 (a₁' a₂' / (a₁ a₂) + a₂' a₃' / (a₂ a₃) + a₃' a₁' / (a₃ a₁))`. -/
noncomputable def bianchiClassA_Q (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * (deriv a₁ t * deriv a₂ t / (a₁ t * a₂ t) +
       deriv a₂ t * deriv a₃ t / (a₂ t * a₃ t) +
       deriv a₃ t * deriv a₁ t / (a₃ t * a₁ t))

/-- The 4D Ricci scalar curvature of a Bianchi Class A spacetime as a function of cosmic time `t`:
`R = 2 (a₁''/a₁ + a₂''/a₂ + a₃''/a₃) + Q + ³R`. -/
noncomputable def bianchiClassA_ricciScalar (n₁ n₂ n₃ : ℝ) (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * (deriv (deriv a₁) t / a₁ t + deriv (deriv a₂) t / a₂ t + deriv (deriv a₃) t / a₃ t) +
    bianchiClassA_Q a₁ a₂ a₃ t +
    bianchiClassA_spatialRicciScalar n₁ n₂ n₃ a₁ a₂ a₃ t

/-- The 4D Einstein `00` component (Hamiltonian constraint) of a Bianchi Class A spacetime as a
function of cosmic time `t`: `G_{00} = Q / 2 + ³R / 2`. -/
noncomputable def bianchiClassA_einstein00 (n₁ n₂ n₃ : ℝ) (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  bianchiClassA_Q a₁ a₂ a₃ t / 2 + bianchiClassA_spatialRicciScalar n₁ n₂ n₃ a₁ a₂ a₃ t / 2

private theorem bianchiClassA_curvForm_succ_zero_succ_zero (S : BianchiClassASpatial)
    {a₁ a₂ a₃ : ℝ → ℝ} (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain)
    (i m : Fin 3) :
    (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm i.succ 0 m.succ 0 x =
      -deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) * S.σ (Fin.tail x) i m := by
  let g := bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃
  let e := bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃
  change partialDeriv m.succ (e.connForm i.succ 0 0) x -
      partialDeriv 0 (e.connForm i.succ 0 m.succ) x +
      ∑ c : Fin 4, (e.connForm i.succ c m.succ x * e.connForm c 0 0 x -
        e.connForm i.succ c 0 x * e.connForm c 0 m.succ x) = _
  have h1 : partialDeriv m.succ (e.connForm i.succ 0 0) x = 0 := by
    rw [partialDeriv_congr_on m.succ g.isOpen_domain hx (fun y hy =>
      bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hy i.succ 0 0)]
    have hzero : bianchiClassASpinConn S a₁ a₂ a₃ i.succ 0 0 = fun _ => 0 := rfl
    rw [hzero, partialDeriv_const]
  have h2 : partialDeriv 0 (e.connForm i.succ 0 m.succ) x =
      deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) * S.σ (Fin.tail x) i m := by
    rw [partialDeriv_congr_on 0 g.isOpen_domain hx (fun y hy =>
      bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hy i.succ 0 m.succ)]
    have heq : bianchiClassASpinConn S a₁ a₂ a₃ i.succ 0 m.succ =
        fun y : Fin 4 → ℝ => deriv (bianchiScaleFn a₁ a₂ a₃ i) (y 0) * S.σ (Fin.tail y) i m := by
      ext y
      exact bianchiClassASpinConn_succ_zero_succ S a₁ a₂ a₃ i m y
    rw [heq]
    have hda : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => deriv (bianchiScaleFn a₁ a₂ a₃ i) (y 0)) x := by
      change DifferentiableAt ℝ (deriv (bianchiScaleFn a₁ a₂ a₃ i) ∘ fun y : Fin 4 → ℝ => y 0) x
      exact (bianchiScaleFn_deriv_differentiableAt ha₁ ha₂ ha₃ i (x 0)).comp x
        (differentiableAt_apply 0 x)
    have hdσ : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => S.σ (Fin.tail y) i m) x :=
      (spatial_differentiableAt S hx.2.2.2 i m).comp x tailCLM.differentiableAt
    rw [partialDeriv_mul 0 hda hdσ,
        partialDeriv_comp_zero 0 (bianchiScaleFn_deriv_differentiableAt ha₁ ha₂ ha₃ i (x 0)),
        partialDeriv_comp_tail_zero (spatial_differentiableAt S hx.2.2.2 i m)]
    simp
  have h3 : ∑ c : Fin 4, (e.connForm i.succ c m.succ x * e.connForm c 0 0 x -
      e.connForm i.succ c 0 x * e.connForm c 0 m.succ x) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hx c 0 0,
        bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hx i.succ c 0]
    simp
  rw [h1, h2, h3]
  ring

private theorem bianchiClassA_omegaCoeff_differentiableAt_1d (S : BianchiClassASpatial)
    {a₁ a₂ a₃ : ℝ → ℝ} (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {t : ℝ} (h1 : a₁ t ≠ 0) (h2 : a₂ t ≠ 0) (h3 : a₃ t ≠ 0) (k : Fin 3) :
    DifferentiableAt ℝ (fun s : ℝ =>
      bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ s k) t := by
  have ha1c : ContDiffAt ℝ 1 a₁ t := (ha₁.of_le (by norm_num)).contDiffAt
  have ha2c : ContDiffAt ℝ 1 a₂ t := (ha₂.of_le (by norm_num)).contDiffAt
  have ha3c : ContDiffAt ℝ 1 a₃ t := (ha₃.of_le (by norm_num)).contDiffAt
  fin_cases k
  · have hnum : ContDiffAt ℝ 1 (fun s => S.n₂ * a₂ s ^ 2 + S.n₃ * a₃ s ^ 2 - S.n₁ * a₁ s ^ 2) t :=
      ((contDiffAt_const.mul (ha2c.pow 2)).add (contDiffAt_const.mul (ha3c.pow 2))).sub
        (contDiffAt_const.mul (ha1c.pow 2))
    have hden : ContDiffAt ℝ 1 (fun s => 2 * a₂ s * a₃ s) t :=
      (contDiffAt_const.mul ha2c).mul ha3c
    exact (hnum.div hden (mul_ne_zero (mul_ne_zero two_ne_zero h2) h3)).differentiableAt one_ne_zero
  · have hnum : ContDiffAt ℝ 1 (fun s => S.n₃ * a₃ s ^ 2 + S.n₁ * a₁ s ^ 2 - S.n₂ * a₂ s ^ 2) t :=
      ((contDiffAt_const.mul (ha3c.pow 2)).add (contDiffAt_const.mul (ha1c.pow 2))).sub
        (contDiffAt_const.mul (ha2c.pow 2))
    have hden : ContDiffAt ℝ 1 (fun s => 2 * a₃ s * a₁ s) t :=
      (contDiffAt_const.mul ha3c).mul ha1c
    exact (hnum.div hden (mul_ne_zero (mul_ne_zero two_ne_zero h3) h1)).differentiableAt one_ne_zero
  · have hnum : ContDiffAt ℝ 1 (fun s => S.n₁ * a₁ s ^ 2 + S.n₂ * a₂ s ^ 2 - S.n₃ * a₃ s ^ 2) t :=
      ((contDiffAt_const.mul (ha1c.pow 2)).add (contDiffAt_const.mul (ha2c.pow 2))).sub
        (contDiffAt_const.mul (ha3c.pow 2))
    have hden : ContDiffAt ℝ 1 (fun s => 2 * a₁ s * a₂ s) t :=
      (contDiffAt_const.mul ha1c).mul ha2c
    exact (hnum.div hden (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2)).differentiableAt one_ne_zero

private theorem bianchiClassA_curvForm_spatial_cyclic (S : BianchiClassASpatial)
    {a₁ a₂ a₃ : ℝ → ℝ} (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain)
    (m n : Fin 3) :
    let e := bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃
    let t := x 0
    let y := Fin.tail x
    let ω₀ := bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ t 0
    let ω₁ := bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ t 1
    let ω₂ := bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ t 2
    (e.curvForm 1 2 m.succ n.succ x =
      (ω₂ * S.n₃ + deriv a₁ t * deriv a₂ t - ω₀ * ω₁) *
        (S.σ y 0 m * S.σ y 1 n - S.σ y 0 n * S.σ y 1 m)) ∧
    (e.curvForm 2 3 m.succ n.succ x =
      (ω₀ * S.n₁ + deriv a₂ t * deriv a₃ t - ω₁ * ω₂) *
        (S.σ y 1 m * S.σ y 2 n - S.σ y 1 n * S.σ y 2 m)) ∧
    (e.curvForm 3 1 m.succ n.succ x =
      (ω₁ * S.n₂ + deriv a₃ t * deriv a₁ t - ω₂ * ω₀) *
        (S.σ y 2 m * S.σ y 0 n - S.σ y 2 n * S.σ y 0 m)) := by
  let g := bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃
  let e := bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃
  have hdom : x ∈ bianchiClassADomain S a₁ a₂ a₃ := hx
  have hderiv_ωσ : ∀ (k p q : Fin 3),
      partialDeriv p.succ (fun z : Fin 4 → ℝ =>
        bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (z 0) k * S.σ (Fin.tail z) k q) x =
      bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (x 0) k *
        partialDeriv p (fun z => S.σ z k q) (Fin.tail x) := by
    intro k p q
    have h1d := bianchiClassA_omegaCoeff_differentiableAt_1d S ha₁ ha₂ ha₃ hdom.1 hdom.2.1 hdom.2.2.1 k
    have h1 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ =>
        bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (z 0) k) x := by
      change DifferentiableAt ℝ ((fun s : ℝ =>
        bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ s k) ∘ fun z : Fin 4 → ℝ => z 0) x
      exact h1d.comp x (differentiableAt_apply 0 x)
    have h2 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => S.σ (Fin.tail z) k q) x :=
      (spatial_differentiableAt S hdom.2.2.2 k q).comp x tailCLM.differentiableAt
    rw [partialDeriv_mul p.succ h1 h2,
        partialDeriv_comp_zero p.succ h1d,
        partialDeriv_comp_tail_succ p (spatial_differentiableAt S hdom.2.2.2 k q)]
    simp [Fin.succ_ne_zero]
  refine ⟨?_, ?_, ?_⟩
  · -- Ω^1_{2, m.succ, n.succ}
    unfold OrthonormalCoframe.curvForm
    rw [partialDeriv_congr_on m.succ g.isOpen_domain hx (fun y hy =>
          bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hy 1 2 n.succ),
        partialDeriv_congr_on n.succ g.isOpen_domain hx (fun y hy =>
          bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hy 1 2 m.succ)]
    simp_rw [bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hx]
    change partialDeriv m.succ (fun z =>
        bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (z 0) 2 * S.σ (Fin.tail z) 2 n) x -
      partialDeriv n.succ (fun z =>
        bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (z 0) 2 * S.σ (Fin.tail z) 2 m) x +
      ∑ c : Fin 4, (bianchiClassASpinConn S a₁ a₂ a₃ 1 c m.succ x *
          bianchiClassASpinConn S a₁ a₂ a₃ c 2 n.succ x -
        bianchiClassASpinConn S a₁ a₂ a₃ 1 c n.succ x *
          bianchiClassASpinConn S a₁ a₂ a₃ c 2 m.succ x) = _
    rw [hderiv_ωσ 2 m n, hderiv_ωσ 2 n m, ← mul_sub, S.mc2 (Fin.tail x) hdom.2.2.2 m n]
    simp only [Fin.sum_univ_four, bianchiClassASpinConn, Fin.cases_succ]
    ring
  · -- Ω^2_{3, m.succ, n.succ}
    unfold OrthonormalCoframe.curvForm
    rw [partialDeriv_congr_on m.succ g.isOpen_domain hx (fun y hy =>
          bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hy 2 3 n.succ),
        partialDeriv_congr_on n.succ g.isOpen_domain hx (fun y hy =>
          bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hy 2 3 m.succ)]
    simp_rw [bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hx]
    change partialDeriv m.succ (fun z =>
        bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (z 0) 0 * S.σ (Fin.tail z) 0 n) x -
      partialDeriv n.succ (fun z =>
        bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (z 0) 0 * S.σ (Fin.tail z) 0 m) x +
      ∑ c : Fin 4, (bianchiClassASpinConn S a₁ a₂ a₃ 2 c m.succ x *
          bianchiClassASpinConn S a₁ a₂ a₃ c 3 n.succ x -
        bianchiClassASpinConn S a₁ a₂ a₃ 2 c n.succ x *
          bianchiClassASpinConn S a₁ a₂ a₃ c 3 m.succ x) = _
    rw [hderiv_ωσ 0 m n, hderiv_ωσ 0 n m, ← mul_sub, S.mc0 (Fin.tail x) hdom.2.2.2 m n]
    simp only [Fin.sum_univ_four, bianchiClassASpinConn, Fin.cases_succ]
    ring
  · -- Ω^3_{1, m.succ, n.succ}
    unfold OrthonormalCoframe.curvForm
    rw [partialDeriv_congr_on m.succ g.isOpen_domain hx (fun y hy =>
          bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hy 3 1 n.succ),
        partialDeriv_congr_on n.succ g.isOpen_domain hx (fun y hy =>
          bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hy 3 1 m.succ)]
    simp_rw [bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hx]
    change partialDeriv m.succ (fun z =>
        bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (z 0) 1 * S.σ (Fin.tail z) 1 n) x -
      partialDeriv n.succ (fun z =>
        bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (z 0) 1 * S.σ (Fin.tail z) 1 m) x +
      ∑ c : Fin 4, (bianchiClassASpinConn S a₁ a₂ a₃ 3 c m.succ x *
          bianchiClassASpinConn S a₁ a₂ a₃ c 1 n.succ x -
        bianchiClassASpinConn S a₁ a₂ a₃ 3 c n.succ x *
          bianchiClassASpinConn S a₁ a₂ a₃ c 1 m.succ x) = _
    rw [hderiv_ωσ 1 m n, hderiv_ωσ 1 n m, ← mul_sub, S.mc1 (Fin.tail x) hdom.2.2.2 m n]
    simp only [Fin.sum_univ_four, bianchiClassASpinConn, Fin.cases_succ]
    ring

private theorem sum_wedge_contraction (A B C D : Fin 3 → ℝ) (k : ℝ) :
    ∑ m : Fin 3, ∑ n : Fin 3, k * (A m * B n - A n * B m) * C m * D n =
      k * ((∑ m : Fin 3, A m * C m) * (∑ n : Fin 3, B n * D n) -
           (∑ m : Fin 3, B m * C m) * (∑ n : Fin 3, A n * D n)) := by
  simp only [Fin.sum_univ_three]
  ring

private theorem bianchiClassA_frame_curv_spatial_pair (S : BianchiClassASpatial)
    {a₁ a₂ a₃ : ℝ → ℝ} (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain)
    (i j : Fin 3) (hij : i ≠ j) (C : ℝ)
    (hcurv : ∀ m n : Fin 3,
      (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm i.succ j.succ m.succ n.succ x =
        C * (S.σ (Fin.tail x) i m * S.σ (Fin.tail x) j n -
             S.σ (Fin.tail x) i n * S.σ (Fin.tail x) j m)) :
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm i.succ j.succ μ ν x *
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x μ i.succ *
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x ν j.succ =
      C / (bianchiScaleFn a₁ a₂ a₃ i (x 0) * bianchiScaleFn a₁ a₂ a₃ j (x 0)) := by
  let e := bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃
  have hf0i : e.frame x 0 i.succ = 0 := by
    rw [bianchiClassA_frame_zero S ha₁ ha₂ ha₃ hx i.succ]
    exact ite_eq_right_iff.mpr fun h => absurd h (Fin.succ_ne_zero i)
  have hf0j : e.frame x 0 j.succ = 0 := by
    rw [bianchiClassA_frame_zero S ha₁ ha₂ ha₃ hx j.succ]
    exact ite_eq_right_iff.mpr fun h => absurd h (Fin.succ_ne_zero j)
  rw [Fin.sum_univ_succ]
  have hzero0 : ∑ ν : Fin 4, e.curvForm i.succ j.succ 0 ν x * e.frame x 0 i.succ * e.frame x ν j.succ = 0 :=
    Finset.sum_eq_zero fun ν _ => by rw [hf0i, mul_zero, zero_mul]
  rw [hzero0, zero_add]
  have hinner : ∀ m : Fin 3,
      ∑ ν : Fin 4, e.curvForm i.succ j.succ m.succ ν x * e.frame x m.succ i.succ * e.frame x ν j.succ =
      ∑ n : Fin 3, C * (S.σ (Fin.tail x) i m * S.σ (Fin.tail x) j n -
             S.σ (Fin.tail x) i n * S.σ (Fin.tail x) j m) *
          e.frame x m.succ i.succ * e.frame x n.succ j.succ := by
    intro m
    rw [Fin.sum_univ_succ, hf0j, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hcurv m n]
  calc
    ∑ m : Fin 3, ∑ ν : Fin 4,
        e.curvForm i.succ j.succ m.succ ν x * e.frame x m.succ i.succ * e.frame x ν j.succ
      = ∑ m : Fin 3, ∑ n : Fin 3,
          C * (S.σ (Fin.tail x) i m * S.σ (Fin.tail x) j n -
               S.σ (Fin.tail x) i n * S.σ (Fin.tail x) j m) *
            e.frame x m.succ i.succ * e.frame x n.succ j.succ :=
        Finset.sum_congr rfl fun m _ => hinner m
    _ = C * ((∑ m : Fin 3, S.σ (Fin.tail x) i m * e.frame x m.succ i.succ) *
             (∑ n : Fin 3, S.σ (Fin.tail x) j n * e.frame x n.succ j.succ) -
             (∑ m : Fin 3, S.σ (Fin.tail x) j m * e.frame x m.succ i.succ) *
             (∑ n : Fin 3, S.σ (Fin.tail x) i n * e.frame x n.succ j.succ)) :=
        sum_wedge_contraction (fun m => S.σ (Fin.tail x) i m) (fun m => S.σ (Fin.tail x) j m)
          (fun m => e.frame x m.succ i.succ) (fun n => e.frame x n.succ j.succ) C
    _ = C * ((bianchiScaleFn a₁ a₂ a₃ i (x 0))⁻¹ * (bianchiScaleFn a₁ a₂ a₃ j (x 0))⁻¹ - 0 * 0) := by
        rw [bianchiClassA_sum_sigma_frame S ha₁ ha₂ ha₃ hx i i,
            bianchiClassA_sum_sigma_frame S ha₁ ha₂ ha₃ hx j j,
            bianchiClassA_sum_sigma_frame S ha₁ ha₂ ha₃ hx j i,
            bianchiClassA_sum_sigma_frame S ha₁ ha₂ ha₃ hx i j]
        simp [hij, hij.symm]
    _ = C / (bianchiScaleFn a₁ a₂ a₃ i (x 0) * bianchiScaleFn a₁ a₂ a₃ j (x 0)) := by
        ring

private theorem bianchiClassA_sum_spatial_curvForm (S : BianchiClassASpatial)
    {a₁ a₂ a₃ : ℝ → ℝ} (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain) :
    let e := bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4,
        e.curvForm i.succ j.succ μ ν x * e.frame x μ i.succ * e.frame x ν j.succ =
      bianchiClassA_Q a₁ a₂ a₃ (x 0) +
        bianchiClassA_spatialRicciScalar S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (x 0) := by
  let e := bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃
  have he2 : e.IsSmooth 2 := bianchiClassACoframe_isSmooth S ha₁ ha₂ ha₃
  have ha1 : a₁ (x 0) ≠ 0 := hx.1
  have ha2 : a₂ (x 0) ≠ 0 := hx.2.1
  have ha3 : a₃ (x 0) ≠ 0 := hx.2.2.1
  let F : Fin 3 → Fin 3 → ℝ := fun i j =>
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      e.curvForm i.succ j.succ μ ν x * e.frame x μ i.succ * e.frame x ν j.succ
  have hdiag : ∀ i : Fin 3, F i i = 0 := by
    intro i
    refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
    have hanti := e.curvFormLower_antisymm_frame hx he2 i.succ i.succ μ ν
    simp only [OrthonormalCoframe.curvFormLower, sigDiag_succ, one_mul] at hanti
    have h0 : e.curvForm i.succ i.succ μ ν x = 0 := by linarith
    simp [h0]
  have hsymm : ∀ i j : Fin 3, F j i = F i j := by
    intro i j
    dsimp only [F]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    have h1 := e.curvFormLower_antisymm_frame hx he2 j.succ i.succ ν μ
    simp only [OrthonormalCoframe.curvFormLower, sigDiag_succ, one_mul] at h1
    have h2 := e.curvForm_antisymm_coord i.succ j.succ ν μ x
    have h3 : e.curvForm j.succ i.succ ν μ x = e.curvForm i.succ j.succ μ ν x := by linarith
    rw [h3]; ring
  have h12 : F 0 1 = _ := bianchiClassA_frame_curv_spatial_pair S ha₁ ha₂ ha₃ hx 0 1 (by decide) _
    (fun m n => (bianchiClassA_curvForm_spatial_cyclic S ha₁ ha₂ ha₃ hx m n).1)
  have h23 : F 1 2 = _ := bianchiClassA_frame_curv_spatial_pair S ha₁ ha₂ ha₃ hx 1 2 (by decide) _
    (fun m n => (bianchiClassA_curvForm_spatial_cyclic S ha₁ ha₂ ha₃ hx m n).2.1)
  have h31 : F 2 0 = _ := bianchiClassA_frame_curv_spatial_pair S ha₁ ha₂ ha₃ hx 2 0 (by decide) _
    (fun m n => (bianchiClassA_curvForm_spatial_cyclic S ha₁ ha₂ ha₃ hx m n).2.2)
  change ∑ i : Fin 3, ∑ j : Fin 3, F i j = _
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  rw [hdiag 0, hdiag 1, hdiag 2, hsymm 0 1, hsymm 1 2, hsymm 2 0, h12, h23, h31]
  simp only [bianchiScaleFn, bianchiClassAOmegaCoeff, bianchiClassA_Q,
    bianchiClassA_spatialRicciScalar]
  field_simp [ha1, ha2, ha3]
  ring

/-- The 4D Ricci `00` component of a Bianchi Class A spacetime:
`R_{00} = -(a₁''/a₁ + a₂''/a₂ + a₃''/a₃)`. -/
theorem bianchiClassA_ricci_00 (S : BianchiClassASpatial) {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain) :
    (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).ricci 0 0 x =
      -(deriv (deriv a₁) (x 0) / a₁ (x 0) +
        deriv (deriv a₂) (x 0) / a₂ (x 0) +
        deriv (deriv a₃) (x 0) / a₃ (x 0)) := by
  let e := bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃
  have he2 : e.IsSmooth 2 := bianchiClassACoframe_isSmooth S ha₁ ha₂ ha₃
  rw [e.ricci_eq_sum_curvForm hx he2 0 0]
  have hb0 : ∀ a : Fin 4,
      ∑ b : Fin 4, ∑ ρ : Fin 4, e.frame x ρ a * e.curvForm a b ρ 0 x * e.coframe x b 0 =
      ∑ ρ : Fin 4, e.frame x ρ a * e.curvForm a 0 ρ 0 x := by
    intro a
    rw [Fin.sum_univ_succ]
    change (∑ ρ : Fin 4, e.frame x ρ a * e.curvForm a 0 ρ 0 x *
        bianchiClassACoframeMatrix S a₁ a₂ a₃ x 0 0) +
      ∑ i : Fin 3, ∑ ρ : Fin 4, e.frame x ρ a * e.curvForm a i.succ ρ 0 x *
        bianchiClassACoframeMatrix S a₁ a₂ a₃ x i.succ 0 = _
    simp
  simp_rw [hb0]
  rw [Fin.sum_univ_succ]
  have ha0 : ∑ ρ : Fin 4, e.frame x ρ 0 * e.curvForm 0 0 ρ 0 x = 0 := by
    refine Finset.sum_eq_zero fun ρ _ => ?_
    have hanti := e.curvFormLower_antisymm_frame hx he2 0 0 ρ 0
    simp only [OrthonormalCoframe.curvFormLower, sigDiag_zero] at hanti
    have h0 : e.curvForm 0 0 ρ 0 x = 0 := by linarith
    simp [h0]
  rw [ha0, zero_add]
  have hi_eval : ∀ i : Fin 3,
      ∑ ρ : Fin 4, e.frame x ρ i.succ * e.curvForm i.succ 0 ρ 0 x =
      -(deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) / bianchiScaleFn a₁ a₂ a₃ i (x 0)) := by
    intro i
    rw [Fin.sum_univ_succ]
    have hf0 : e.frame x 0 i.succ = 0 := by
      rw [bianchiClassA_frame_zero S ha₁ ha₂ ha₃ hx i.succ]
      exact ite_eq_right_iff.mpr fun h => absurd h (Fin.succ_ne_zero i)
    rw [hf0, zero_mul, zero_add]
    calc
      ∑ m : Fin 3, e.frame x m.succ i.succ * e.curvForm i.succ 0 m.succ 0 x
        = ∑ m : Fin 3, e.frame x m.succ i.succ *
            (-deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) * S.σ (Fin.tail x) i m) :=
          Finset.sum_congr rfl fun m _ => by
            rw [bianchiClassA_curvForm_succ_zero_succ_zero S ha₁ ha₂ ha₃ hx i m]
      _ = -deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) *
            ∑ m : Fin 3, S.σ (Fin.tail x) i m * e.frame x m.succ i.succ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
      _ = -deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) * (bianchiScaleFn a₁ a₂ a₃ i (x 0))⁻¹ := by
          dsimp only [e]
          rw [bianchiClassA_sum_sigma_frame S ha₁ ha₂ ha₃ hx i i]
          simp
      _ = -(deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) / bianchiScaleFn a₁ a₂ a₃ i (x 0)) := by
          ring
  simp_rw [hi_eval]
  rw [Fin.sum_univ_three]
  simp only [bianchiScaleFn]
  ring

private theorem bianchiClassA_frame_succ_zero (S : BianchiClassASpatial) {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain) (m : Fin 3) :
    (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x m.succ 0 = 0 := by
  have hsum := (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).sum_frame_mul_coframe hx m.succ 0
  rw [Fin.sum_univ_succ] at hsum
  change (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x m.succ 0 *
      bianchiClassACoframeMatrix S a₁ a₂ a₃ x 0 0 +
    ∑ i : Fin 3, (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x m.succ i.succ *
      bianchiClassACoframeMatrix S a₁ a₂ a₃ x i.succ 0 =
    if m.succ = 0 then 1 else 0 at hsum
  simpa [Fin.succ_ne_zero] using hsum

private theorem bianchiClassA_scalar_i0 (S : BianchiClassASpatial) {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain) (i : Fin 3) :
    sigDiag 3 (-1) 0 *
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm i.succ 0 μ ν x *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x μ i.succ *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x ν 0 =
      deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) / bianchiScaleFn a₁ a₂ a₃ i (x 0) := by
  have hf00 : (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x 0 0 = 1 := by
    rw [bianchiClassA_frame_zero S ha₁ ha₂ ha₃ hx 0]
    exact ite_eq_left_iff.mpr fun h => absurd rfl h
  have hf0s : (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x 0 i.succ = 0 := by
    rw [bianchiClassA_frame_zero S ha₁ ha₂ ha₃ hx i.succ]
    exact ite_eq_right_iff.mpr fun h => absurd h (Fin.succ_ne_zero i)
  have hν : ∀ μ : Fin 4,
      ∑ ν : Fin 4,
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm i.succ 0 μ ν x *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x μ i.succ *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x ν 0 =
      (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm i.succ 0 μ 0 x *
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x μ i.succ := by
    intro μ
    rw [Fin.sum_univ_succ, hf00, mul_one]
    have hz : ∑ m : Fin 3,
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm i.succ 0 μ m.succ x *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x μ i.succ *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x m.succ 0 = 0 :=
      Finset.sum_eq_zero fun m _ => by
        rw [bianchiClassA_frame_succ_zero S ha₁ ha₂ ha₃ hx m, mul_zero]
    rw [hz, add_zero]
  simp only [sigDiag_zero]
  calc
    (-1 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm i.succ 0 μ ν x *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x μ i.succ *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x ν 0
      = (-1 : ℝ) * ∑ μ : Fin 4,
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm i.succ 0 μ 0 x *
            (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x μ i.succ :=
        congrArg ((-1 : ℝ) * ·) (Finset.sum_congr rfl fun μ _ => hν μ)
    _ = (-1 : ℝ) * ∑ m : Fin 3,
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm i.succ 0 m.succ 0 x *
            (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x m.succ i.succ :=
        congrArg ((-1 : ℝ) * ·) (by rw [Fin.sum_univ_succ, hf0s, mul_zero, zero_add])
    _ = (-1 : ℝ) * ∑ m : Fin 3,
          (-deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) * S.σ (Fin.tail x) i m) *
            (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x m.succ i.succ :=
        congrArg ((-1 : ℝ) * ·) (Finset.sum_congr rfl fun m _ => by
          rw [bianchiClassA_curvForm_succ_zero_succ_zero S ha₁ ha₂ ha₃ hx i m])
    _ = deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) *
          ∑ m : Fin 3, S.σ (Fin.tail x) i m *
            (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x m.succ i.succ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
    _ = deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) * (bianchiScaleFn a₁ a₂ a₃ i (x 0))⁻¹ := by
        rw [bianchiClassA_sum_sigma_frame S ha₁ ha₂ ha₃ hx i i]
        simp
    _ = deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) / bianchiScaleFn a₁ a₂ a₃ i (x 0) := by
        ring

private theorem bianchiClassA_scalar_0j (S : BianchiClassASpatial) {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain) (j : Fin 3) :
    sigDiag 3 (-1) j.succ *
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm 0 j.succ μ ν x *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x μ 0 *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x ν j.succ =
    sigDiag 3 (-1) 0 *
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm j.succ 0 μ ν x *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x μ j.succ *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x ν 0 := by
  have he2 : (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).IsSmooth 2 :=
    bianchiClassACoframe_isSmooth S ha₁ ha₂ ha₃
  simp only [sigDiag_succ, sigDiag_zero, one_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have h1 := (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvFormLower_antisymm_frame
    hx he2 0 j.succ ν μ
  simp only [OrthonormalCoframe.curvFormLower, sigDiag_zero, sigDiag_succ] at h1
  have h2 := (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm_antisymm_coord j.succ 0 ν μ x
  have h3 : (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm 0 j.succ ν μ x =
      -(bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm j.succ 0 μ ν x := by linarith
  rw [h3]; ring

/-- The 4D scalar curvature of a Bianchi Class A spacetime:
`R = 2 (a₁''/a₁ + a₂''/a₂ + a₃''/a₃) + Q + ³R`. -/
theorem bianchiClassA_scalarCurvature (S : BianchiClassASpatial) {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain) :
    (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).scalarCurvature x =
      bianchiClassA_ricciScalar S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (x 0) := by
  let e := bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃
  have he2 : e.IsSmooth 2 := bianchiClassACoframe_isSmooth S ha₁ ha₂ ha₃
  rw [e.scalarCurvature_eq_sum_curvForm hx he2]
  let G : Fin 4 → Fin 4 → ℝ := fun a b =>
    sigDiag 3 (-1) b *
      ∑ μ : Fin 4, ∑ ν : Fin 4, e.curvForm a b μ ν x * e.frame x μ a * e.frame x ν b
  have hsplit : ∑ a : Fin 4, ∑ b : Fin 4, G a b =
      G 0 0 + (∑ j : Fin 3, G 0 j.succ) + (∑ i : Fin 3, G i.succ 0) +
        ∑ i : Fin 3, ∑ j : Fin 3, G i.succ j.succ := by
    rw [Fin.sum_univ_succ]
    conv_lhs =>
      arg 1
      rw [Fin.sum_univ_succ]
    conv_lhs =>
      arg 2
      arg 2
      ext i
      rw [Fin.sum_univ_succ]
    rw [Finset.sum_add_distrib]
    ring
  change ∑ a : Fin 4, ∑ b : Fin 4, G a b = _
  rw [hsplit]
  have h00 : G 0 0 = 0 := by
    dsimp only [G]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_)
    have hanti := e.curvFormLower_antisymm_frame hx he2 0 0 μ ν
    simp only [OrthonormalCoframe.curvFormLower, sigDiag_zero] at hanti
    have h0 : e.curvForm 0 0 μ ν x = 0 := by linarith
    simp [h0]
  have h0j : ∑ j : Fin 3, G 0 j.succ =
      ∑ j : Fin 3, deriv (deriv (bianchiScaleFn a₁ a₂ a₃ j)) (x 0) / bianchiScaleFn a₁ a₂ a₃ j (x 0) :=
    Finset.sum_congr rfl fun j _ => by
      dsimp only [G]
      rw [bianchiClassA_scalar_0j S ha₁ ha₂ ha₃ hx j,
          bianchiClassA_scalar_i0 S ha₁ ha₂ ha₃ hx j]
  have hi0 : ∑ i : Fin 3, G i.succ 0 =
      ∑ i : Fin 3, deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) / bianchiScaleFn a₁ a₂ a₃ i (x 0) :=
    Finset.sum_congr rfl fun i _ => bianchiClassA_scalar_i0 S ha₁ ha₂ ha₃ hx i
  have hsp : ∑ i : Fin 3, ∑ j : Fin 3, G i.succ j.succ =
      bianchiClassA_Q a₁ a₂ a₃ (x 0) +
        bianchiClassA_spatialRicciScalar S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (x 0) := by
    dsimp only [G]
    simp only [sigDiag_succ, one_mul]
    exact bianchiClassA_sum_spatial_curvForm S ha₁ ha₂ ha₃ hx
  rw [h00, h0j, hi0, hsp, Fin.sum_univ_three]
  simp only [bianchiScaleFn, bianchiClassA_ricciScalar]
  ring

/-- The 4D Einstein `00` component (Hamiltonian constraint) of a Bianchi Class A spacetime:
`G_{00} = Q / 2 + ³R / 2`. -/
theorem bianchiClassA_einstein_00 (S : BianchiClassASpatial) {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain) :
    (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).einstein 0 0 x =
      bianchiClassA_einstein00 S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (x 0) := by
  unfold MetricField.einstein
  rw [bianchiClassA_ricci_00 S ha₁ ha₂ ha₃ hx,
      bianchiClassA_scalarCurvature S ha₁ ha₂ ha₃ hx]
  have hg00 : (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).val x 0 0 = -1 := by
    change ∑ a : Fin 4, sigDiag 3 (-1) a *
        bianchiClassACoframeMatrix S a₁ a₂ a₃ x a 0 *
        bianchiClassACoframeMatrix S a₁ a₂ a₃ x a 0 = -1
    rw [Fin.sum_univ_succ]
    simp
  rw [hg00]
  unfold bianchiClassA_ricciScalar bianchiClassA_einstein00
  ring

/-- Volume-curvature identity for Bianchi Class A spacetimes:
with `V(t) = a₁(t) a₂(t) a₃(t)`,
`V * R = 2 * V'' - V * Q + V * ³R`. -/
theorem bianchiClassA_volume_ricci_identity (n₁ n₂ n₃ : ℝ) {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {t : ℝ} (h1 : a₁ t ≠ 0) (h2 : a₂ t ≠ 0) (h3 : a₃ t ≠ 0) :
    let V : ℝ → ℝ := fun s => a₁ s * a₂ s * a₃ s
    V t * bianchiClassA_ricciScalar n₁ n₂ n₃ a₁ a₂ a₃ t =
      2 * deriv (deriv V) t - V t * bianchiClassA_Q a₁ a₂ a₃ t +
        V t * bianchiClassA_spatialRicciScalar n₁ n₂ n₃ a₁ a₂ a₃ t := by
  intro V
  have hd1 : ∀ s, DifferentiableAt ℝ a₁ s := fun s => ha₁.differentiable (by norm_num) s
  have hd2 : ∀ s, DifferentiableAt ℝ a₂ s := fun s => ha₂.differentiable (by norm_num) s
  have hd3 : ∀ s, DifferentiableAt ℝ a₃ s := fun s => ha₃.differentiable (by norm_num) s
  have hdd1 : DifferentiableAt ℝ (deriv a₁) t := contDiff_two_deriv_differentiableAt ha₁ t
  have hdd2 : DifferentiableAt ℝ (deriv a₂) t := contDiff_two_deriv_differentiableAt ha₂ t
  have hdd3 : DifferentiableAt ℝ (deriv a₃) t := contDiff_two_deriv_differentiableAt ha₃ t
  have hV' : deriv V = fun s =>
      deriv a₁ s * a₂ s * a₃ s + a₁ s * deriv a₂ s * a₃ s + a₁ s * a₂ s * deriv a₃ s := by
    ext s
    have h12 : DifferentiableAt ℝ (fun u => a₁ u * a₂ u) s := (hd1 s).fun_mul (hd2 s)
    change deriv (fun u => (a₁ u * a₂ u) * a₃ u) s = _
    rw [deriv_fun_mul h12 (hd3 s), deriv_fun_mul (hd1 s) (hd2 s)]
    ring
  have hV'' : deriv (deriv V) t =
      deriv (deriv a₁) t * a₂ t * a₃ t +
      a₁ t * deriv (deriv a₂) t * a₃ t +
      a₁ t * a₂ t * deriv (deriv a₃) t +
      2 * (deriv a₁ t * deriv a₂ t * a₃ t +
           deriv a₁ t * a₂ t * deriv a₃ t +
           a₁ t * deriv a₂ t * deriv a₃ t) := by
    rw [hV']
    have ht1 : DifferentiableAt ℝ (fun s => deriv a₁ s * a₂ s * a₃ s) t :=
      (hdd1.fun_mul (hd2 t)).fun_mul (hd3 t)
    have ht2 : DifferentiableAt ℝ (fun s => a₁ s * deriv a₂ s * a₃ s) t :=
      ((hd1 t).fun_mul hdd2).fun_mul (hd3 t)
    have ht3 : DifferentiableAt ℝ (fun s => a₁ s * a₂ s * deriv a₃ s) t :=
      ((hd1 t).fun_mul (hd2 t)).fun_mul hdd3
    rw [deriv_fun_add (ht1.fun_add ht2) ht3, deriv_fun_add ht1 ht2,
        deriv_fun_mul (hdd1.fun_mul (hd2 t)) (hd3 t), deriv_fun_mul hdd1 (hd2 t),
        deriv_fun_mul ((hd1 t).fun_mul hdd2) (hd3 t), deriv_fun_mul (hd1 t) hdd2,
        deriv_fun_mul ((hd1 t).fun_mul (hd2 t)) hdd3, deriv_fun_mul (hd1 t) (hd2 t)]
    ring
  rw [hV'']
  dsimp only [V, bianchiClassA_ricciScalar, bianchiClassA_Q]
  field_simp [h1, h2, h3]
  ring

end PseudoRiemannian
