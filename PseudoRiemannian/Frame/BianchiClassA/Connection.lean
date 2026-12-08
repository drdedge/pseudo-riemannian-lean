import PseudoRiemannian.Frame.Equivalence
import PseudoRiemannian.Basic.CurvatureDefs

/-!
# Bianchi Class A Coframe and Spin Connection

This file defines `BianchiClassASpatial`, the induced 4D Lorentzian metric `bianchiClassAMetric`,
the orthonormal coframe `bianchiClassACoframe`, and the explicit Levi-Civita spin connection
`bianchiClassASpinConn`, proved metric-compatible, torsion-free (Cartan's first structure
equation), and equal to `OrthonormalCoframe.connForm` (`bianchiClassA_connForm_eq`).
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-! ## Calculus Helpers for `x 0` and `Fin.tail x` -/

theorem partialDeriv_comp_zero {f : ℝ → ℝ} {x : Fin 4 → ℝ} (μ : Fin 4)
    (hf : DifferentiableAt ℝ f (x 0)) :
    partialDeriv μ (fun y : Fin 4 → ℝ => f (y 0)) x =
      if μ = 0 then deriv f (x 0) else 0 := by
  rw [partialDeriv_comp_coord μ 0 hf]
  by_cases h : μ = 0
  · subst h; simp
  · have h' : (0 : Fin 4) ≠ μ := Ne.symm h
    simp [h, h']

def tailCLM : (Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) i.succ

private theorem tailCLM_apply (x : Fin 4 → ℝ) : tailCLM x = Fin.tail x := by
  ext i
  rfl

theorem partialDeriv_comp_tail_zero {f : (Fin 3 → ℝ) → ℝ} {x : Fin 4 → ℝ}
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

theorem partialDeriv_comp_tail_succ {f : (Fin 3 → ℝ) → ℝ} {x : Fin 4 → ℝ} (j : Fin 3)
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

/-- The `(0, 0)` entry of the Bianchi Class A coframe matrix is `1`. -/
@[simp]
theorem bianchiClassACoframeMatrix_zero_zero (S : BianchiClassASpatial) (a₁ a₂ a₃ : ℝ → ℝ)
    (x : Fin 4 → ℝ) :
    bianchiClassACoframeMatrix S a₁ a₂ a₃ x 0 0 = 1 := rfl

/-- The `(0, j + 1)` entries of the Bianchi Class A coframe matrix vanish. -/
@[simp]
theorem bianchiClassACoframeMatrix_zero_succ (S : BianchiClassASpatial) (a₁ a₂ a₃ : ℝ → ℝ)
    (x : Fin 4 → ℝ) (j : Fin 3) :
    bianchiClassACoframeMatrix S a₁ a₂ a₃ x 0 j.succ = 0 := rfl

/-- The `(i + 1, 0)` entries of the Bianchi Class A coframe matrix vanish. -/
@[simp]
theorem bianchiClassACoframeMatrix_succ_zero (S : BianchiClassASpatial) (a₁ a₂ a₃ : ℝ → ℝ)
    (x : Fin 4 → ℝ) (i : Fin 3) :
    bianchiClassACoframeMatrix S a₁ a₂ a₃ x i.succ 0 = 0 := rfl

/-- The `(i + 1, j + 1)` spatial block entry of the Bianchi Class A coframe matrix is
`a_i(x 0) * S.σ (Fin.tail x) i j`. -/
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

/-- The temporal (`μ = 0`) coordinate components of `bianchiClassASpinConn` all vanish. -/
@[simp]
theorem bianchiClassASpinConn_zero_coord (S : BianchiClassASpatial) (a₁ a₂ a₃ : ℝ → ℝ)
    (a b : Fin 4) (x : Fin 4 → ℝ) :
    bianchiClassASpinConn S a₁ a₂ a₃ a b 0 x = 0 := rfl

theorem bianchiClassASpinConn_succ_zero_succ (S : BianchiClassASpatial) (a₁ a₂ a₃ : ℝ → ℝ)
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

theorem contDiff_two_deriv_differentiableAt {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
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

theorem bianchiScaleFn_deriv_differentiableAt {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    (i : Fin 3) (t : ℝ) :
    DifferentiableAt ℝ (deriv (bianchiScaleFn a₁ a₂ a₃ i)) t := by
  fin_cases i
  · exact contDiff_two_deriv_differentiableAt ha₁ t
  · exact contDiff_two_deriv_differentiableAt ha₂ t
  · exact contDiff_two_deriv_differentiableAt ha₃ t

theorem spatial_differentiableAt (S : BianchiClassASpatial) {y : Fin 3 → ℝ}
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

end PseudoRiemannian
