import PseudoRiemannian.Basic.CurvatureDefs

/-!
# Scaling and product-metric sanity theorems

This file establishes two fundamental structural sanity checks on the curvature definitions in
`PseudoRiemannian.Basic.CurvatureDefs`:

1. **Constant rescaling** (`MetricField.constScale`): scaling a metric `g` by a nonzero constant
   `c : ℝ` (`g̃ = c • g`) scales `g⁻¹` by `c⁻¹`, leaves the Christoffel symbols, `(1, 3)` Riemann
   tensor, Ricci tensor, and Einstein tensor invariant, scales the scalar curvature `R` by `c⁻¹`,
   and scales the Kretschmann scalar `K` by `c⁻¹ ^ 2`.

2. **Product of two metrics** (`MetricField.prod`): for `g₁ : MetricField n₁` and
   `g₂ : MetricField n₂`, the block-diagonal product metric `g₁.prod g₂` on `Fin (n₁ + n₂) → ℝ`
   has block-diagonal inverse, block-diagonal Christoffel symbols (all mixed components vanish),
   block-diagonal Riemann and Ricci tensors (all mixed Ricci components vanish), and additive
   scalar curvature `R(g₁.prod g₂) = R(g₁) + R(g₂)`.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

namespace MetricField

/-! ### Constant rescaling -/

section ConstScale

variable {n : ℕ} (g : MetricField n)

/-- Constant rescaling `c • g` of a pseudo-Riemannian metric field by a nonzero scalar `c : ℝ`. -/
def constScale (c : ℝ) (hc : c ≠ 0) : MetricField n where
  domain := g.domain
  isOpen_domain := g.isOpen_domain
  val := fun x => c • g.val x
  symm := fun x hx => by
    rw [Matrix.IsSymm, Matrix.transpose_smul, (g.symm x hx).eq]
  det_ne_zero := fun x hx => by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hc) (g.det_ne_zero x hx)

/-- Constant rescaling preserves `C^k` smoothness. -/
theorem constScale_isSmooth {k : WithTop ℕ∞} (c : ℝ) (hc : c ≠ 0) (hg : g.IsSmooth k) :
    (g.constScale c hc).IsSmooth k := fun μ ν => by
  simpa [constScale, smul_eq_mul] using contDiffOn_const.mul (hg μ ν)

/-- The inverse of a constantly rescaled metric scales by `c⁻¹`:
`(g.constScale c hc).inv x = c⁻¹ • g.inv x`. -/
theorem constScale_inv (c : ℝ) (hc : c ≠ 0) (x : Fin n → ℝ) :
    (g.constScale c hc).inv x = c⁻¹ • g.inv x := by
  unfold inv constScale
  dsimp only
  by_cases hdet : (g.val x).det = 0
  · simp [Matrix.inv_def, hdet]
  · have hunit : IsUnit (g.val x).det := isUnit_iff_ne_zero.mpr hdet
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
        Matrix.mul_nonsing_inv (g.val x) hunit]

/-- Christoffel symbols of the first kind scale by `c` under constant rescaling. -/
theorem constScale_christoffelLower {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (c : ℝ) (hc : c ≠ 0) (σ μ ν : Fin n) :
    (g.constScale c hc).christoffelLower σ μ ν x = c * g.christoffelLower σ μ ν x := by
  unfold christoffelLower constScale
  dsimp only [Matrix.smul_apply, smul_eq_mul]
  rw [partialDeriv_const_mul μ c (g.differentiableAt_val hx le_rfl hg ν σ),
      partialDeriv_const_mul ν c (g.differentiableAt_val hx le_rfl hg μ σ),
      partialDeriv_const_mul σ c (g.differentiableAt_val hx le_rfl hg μ ν)]
  ring

/-- Christoffel symbols of the second kind are invariant under constant rescaling. -/
theorem constScale_christoffel {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (c : ℝ) (hc : c ≠ 0) (ρ μ ν : Fin n) :
    (g.constScale c hc).christoffel ρ μ ν x = g.christoffel ρ μ ν x := by
  unfold christoffel
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [g.constScale_inv c hc x, g.constScale_christoffelLower hx hg c hc σ μ ν]
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hcancel : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
  calc
    c⁻¹ * g.inv x ρ σ * (c * g.christoffelLower σ μ ν x)
      = (c⁻¹ * c) * (g.inv x ρ σ * g.christoffelLower σ μ ν x) := by ring
    _ = g.inv x ρ σ * g.christoffelLower σ μ ν x := by rw [hcancel, one_mul]

/-- The `(1, 3)` Riemann curvature tensor is invariant under constant rescaling. -/
theorem constScale_riemann {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (c : ℝ) (hc : c ≠ 0) (ρ σ μ ν : Fin n) :
    (g.constScale c hc).riemann ρ σ μ ν x = g.riemann ρ σ μ ν x := by
  have hg1 : g.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  unfold riemann
  rw [partialDeriv_congr_on μ g.isOpen_domain hx
        (fun _ hy => g.constScale_christoffel hy hg1 c hc ρ ν σ),
      partialDeriv_congr_on ν g.isOpen_domain hx
        (fun _ hy => g.constScale_christoffel hy hg1 c hc ρ μ σ)]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [g.constScale_christoffel hx hg1 c hc ρ μ lam,
        g.constScale_christoffel hx hg1 c hc lam ν σ]
  · refine Finset.sum_congr rfl fun lam _ => ?_
    rw [g.constScale_christoffel hx hg1 c hc ρ ν lam,
        g.constScale_christoffel hx hg1 c hc lam μ σ]

/-- The `(0, 4)` lowered Riemann tensor scales by `c` under constant rescaling. -/
theorem constScale_riemannLower {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (c : ℝ) (hc : c ≠ 0) (α σ μ ν : Fin n) :
    (g.constScale c hc).riemannLower α σ μ ν x = c * g.riemannLower α σ μ ν x := by
  unfold riemannLower
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [g.constScale_riemann hx hg c hc ρ σ μ ν]
  simp only [constScale, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The `(4, 0)` fully raised Riemann tensor scales by `c⁻¹ ^ 3` under constant rescaling. -/
theorem constScale_riemannUpper {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (c : ℝ) (hc : c ≠ 0) (α β μ ν : Fin n) :
    (g.constScale c hc).riemannUpper α β μ ν x = c⁻¹ ^ 3 * g.riemannUpper α β μ ν x := by
  unfold riemannUpper
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun d _ => ?_
  rw [g.constScale_inv c hc x, g.constScale_riemannLower hx hg c hc a b c' d]
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hcancel : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
  calc
    c⁻¹ * g.inv x α a * (c⁻¹ * g.inv x β b) * (c⁻¹ * g.inv x μ c') * (c⁻¹ * g.inv x ν d) *
        (c * g.riemannLower a b c' d x)
      = c⁻¹ ^ 3 * (c⁻¹ * c) *
          (g.inv x α a * g.inv x β b * g.inv x μ c' * g.inv x ν d * g.riemannLower a b c' d x) := by
        ring
    _ = c⁻¹ ^ 3 *
          (g.inv x α a * g.inv x β b * g.inv x μ c' * g.inv x ν d * g.riemannLower a b c' d x) := by
        rw [hcancel, mul_one]

/-- The Ricci tensor is invariant under constant rescaling. -/
theorem constScale_ricci {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (c : ℝ) (hc : c ≠ 0) (σ ν : Fin n) :
    (g.constScale c hc).ricci σ ν x = g.ricci σ ν x := by
  unfold ricci
  refine Finset.sum_congr rfl fun ρ _ => g.constScale_riemann hx hg c hc ρ σ ρ ν

/-- The scalar curvature scales by `c⁻¹` under constant rescaling. -/
theorem constScale_scalarCurvature {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (c : ℝ) (hc : c ≠ 0) :
    (g.constScale c hc).scalarCurvature x = c⁻¹ * g.scalarCurvature x := by
  unfold scalarCurvature
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [g.constScale_inv c hc x, g.constScale_ricci hx hg c hc σ ν]
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-- The Einstein tensor is invariant under constant rescaling. -/
theorem constScale_einstein {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (c : ℝ) (hc : c ≠ 0) (μ ν : Fin n) :
    (g.constScale c hc).einstein μ ν x = g.einstein μ ν x := by
  unfold einstein
  rw [g.constScale_ricci hx hg c hc μ ν, g.constScale_scalarCurvature hx hg c hc]
  simp only [constScale, Matrix.smul_apply, smul_eq_mul]
  have hcancel : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
  calc
    g.ricci μ ν x - 1 / 2 * (c⁻¹ * g.scalarCurvature x) * (c * g.val x μ ν)
      = g.ricci μ ν x - 1 / 2 * (c⁻¹ * c) * g.scalarCurvature x * g.val x μ ν := by ring
    _ = g.ricci μ ν x - 1 / 2 * g.scalarCurvature x * g.val x μ ν := by rw [hcancel, mul_one]

/-- The Kretschmann scalar scales by `c⁻¹ ^ 2` under constant rescaling. -/
theorem constScale_kretschmann {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (c : ℝ) (hc : c ≠ 0) :
    (g.constScale c hc).kretschmann x = c⁻¹ ^ 2 * g.kretschmann x := by
  unfold kretschmann
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [g.constScale_riemannUpper hx hg c hc α β μ ν, g.constScale_riemannLower hx hg c hc α β μ ν]
  have hcancel : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
  calc
    c⁻¹ ^ 3 * g.riemannUpper α β μ ν x * (c * g.riemannLower α β μ ν x)
      = c⁻¹ ^ 2 * (c⁻¹ * c) * (g.riemannUpper α β μ ν x * g.riemannLower α β μ ν x) := by ring
    _ = c⁻¹ ^ 2 * (g.riemannUpper α β μ ν x * g.riemannLower α β μ ν x) := by rw [hcancel, mul_one]

end ConstScale

/-! ### Product of two metrics -/

section ProductMetric

/-- Block-diagonal `(n₁ + n₂) × (n₁ + n₂)` matrix assembled from `A` and `B`. -/
def blockDiag {n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin n₁) ℝ) (B : Matrix (Fin n₂) (Fin n₂) ℝ) :
    Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

/-- Left-left block entry of `blockDiag A B`. -/
@[simp]
theorem blockDiag_castAdd_castAdd {n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin n₁) ℝ)
    (B : Matrix (Fin n₂) (Fin n₂) ℝ) (i j : Fin n₁) :
    blockDiag A B (Fin.castAdd n₂ i) (Fin.castAdd n₂ j) = A i j := by
  simp [blockDiag, Matrix.reindex_apply, Matrix.submatrix_apply]

/-- Right-right block entry of `blockDiag A B`. -/
@[simp]
theorem blockDiag_natAdd_natAdd {n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin n₁) ℝ)
    (B : Matrix (Fin n₂) (Fin n₂) ℝ) (i j : Fin n₂) :
    blockDiag A B (Fin.natAdd n₁ i) (Fin.natAdd n₁ j) = B i j := by
  simp [blockDiag, Matrix.reindex_apply, Matrix.submatrix_apply]

/-- Left-right off-diagonal block entry of `blockDiag A B` is zero. -/
@[simp]
theorem blockDiag_castAdd_natAdd {n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin n₁) ℝ)
    (B : Matrix (Fin n₂) (Fin n₂) ℝ) (i : Fin n₁) (j : Fin n₂) :
    blockDiag A B (Fin.castAdd n₂ i) (Fin.natAdd n₁ j) = 0 := by
  simp [blockDiag, Matrix.reindex_apply, Matrix.submatrix_apply]

/-- Right-left off-diagonal block entry of `blockDiag A B` is zero. -/
@[simp]
theorem blockDiag_natAdd_castAdd {n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin n₁) ℝ)
    (B : Matrix (Fin n₂) (Fin n₂) ℝ) (i : Fin n₂) (j : Fin n₁) :
    blockDiag A B (Fin.natAdd n₁ i) (Fin.castAdd n₂ j) = 0 := by
  simp [blockDiag, Matrix.reindex_apply, Matrix.submatrix_apply]

private theorem blockDiag_transpose {n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin n₁) ℝ)
    (B : Matrix (Fin n₂) (Fin n₂) ℝ) :
    (blockDiag A B)ᵀ = blockDiag Aᵀ Bᵀ := by
  ext i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp [Matrix.transpose_apply]

private theorem blockDiag_det {n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin n₁) ℝ)
    (B : Matrix (Fin n₂) (Fin n₂) ℝ) :
    (blockDiag A B).det = A.det * B.det := by
  rw [blockDiag, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]

private theorem blockDiag_mul {n₁ n₂ : ℕ} (A₁ A₂ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (B₁ B₂ : Matrix (Fin n₂) (Fin n₂) ℝ) :
    blockDiag A₁ B₁ * blockDiag A₂ B₂ = blockDiag (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_add]
  cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp [Matrix.mul_apply]

private theorem blockDiag_one {n₁ n₂ : ℕ} :
    blockDiag (1 : Matrix (Fin n₁) (Fin n₁) ℝ) (1 : Matrix (Fin n₂) (Fin n₂) ℝ) = 1 := by
  ext i j
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · simp [Matrix.one_apply]
  · simp only [blockDiag_castAdd_natAdd, Matrix.one_apply]
    rw [ite_eq_right]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  · simp only [blockDiag_natAdd_castAdd, Matrix.one_apply]
    rw [ite_eq_right]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  · simp [Matrix.one_apply]

/-- Continuous linear projection onto the first `n₁` coordinates. -/
private def projLeftCLM (n₁ n₂ : ℕ) : (Fin (n₁ + n₂) → ℝ) →L[ℝ] (Fin n₁ → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd n₂ i)

/-- Continuous linear projection onto the last `n₂` coordinates. -/
private def projRightCLM (n₁ n₂ : ℕ) : (Fin (n₁ + n₂) → ℝ) →L[ℝ] (Fin n₂ → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℝ) (Fin.natAdd n₁ j)

private theorem projLeftCLM_single_castAdd {n₁ n₂ : ℕ} (i : Fin n₁) :
    projLeftCLM n₁ n₂ (Pi.single (Fin.castAdd n₂ i) (1 : ℝ)) = Pi.single i 1 := by
  ext k
  simp [projLeftCLM, Pi.single_apply]

private theorem projLeftCLM_single_natAdd {n₁ n₂ : ℕ} (j : Fin n₂) :
    projLeftCLM n₁ n₂ (Pi.single (Fin.natAdd n₁ j) (1 : ℝ)) = 0 := by
  ext k
  simp only [projLeftCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, Pi.zero_apply]
  rw [ite_eq_right]
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

private theorem projRightCLM_single_castAdd {n₁ n₂ : ℕ} (i : Fin n₁) :
    projRightCLM n₁ n₂ (Pi.single (Fin.castAdd n₂ i) (1 : ℝ)) = 0 := by
  ext k
  simp only [projRightCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, Pi.zero_apply]
  rw [ite_eq_right]
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

private theorem projRightCLM_single_natAdd {n₁ n₂ : ℕ} (j : Fin n₂) :
    projRightCLM n₁ n₂ (Pi.single (Fin.natAdd n₁ j) (1 : ℝ)) = Pi.single j 1 := by
  ext k
  simp [projRightCLM, Pi.single_apply]

private theorem partialDeriv_comp_projLeft_castAdd {n₁ n₂ : ℕ}
    {f : (Fin n₁ → ℝ) → ℝ} {x : Fin (n₁ + n₂) → ℝ} (i : Fin n₁)
    (hf : DifferentiableAt ℝ f (x ∘ Fin.castAdd n₂)) :
    partialDeriv (Fin.castAdd n₂ i) (fun y => f (y ∘ Fin.castAdd n₂)) x =
      partialDeriv i f (x ∘ Fin.castAdd n₂) := by
  have hcomp : HasFDerivAt (fun y => f (y ∘ Fin.castAdd n₂))
      ((fderiv ℝ f (x ∘ Fin.castAdd n₂)).comp (projLeftCLM n₁ n₂)) x :=
    hf.hasFDerivAt.comp x (projLeftCLM n₁ n₂).hasFDerivAt
  unfold partialDeriv
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, projLeftCLM_single_castAdd]

private theorem partialDeriv_comp_projLeft_natAdd {n₁ n₂ : ℕ}
    {f : (Fin n₁ → ℝ) → ℝ} {x : Fin (n₁ + n₂) → ℝ} (j : Fin n₂)
    (hf : DifferentiableAt ℝ f (x ∘ Fin.castAdd n₂)) :
    partialDeriv (Fin.natAdd n₁ j) (fun y => f (y ∘ Fin.castAdd n₂)) x = 0 := by
  have hcomp : HasFDerivAt (fun y => f (y ∘ Fin.castAdd n₂))
      ((fderiv ℝ f (x ∘ Fin.castAdd n₂)).comp (projLeftCLM n₁ n₂)) x :=
    hf.hasFDerivAt.comp x (projLeftCLM n₁ n₂).hasFDerivAt
  unfold partialDeriv
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, projLeftCLM_single_natAdd, map_zero]

private theorem partialDeriv_comp_projRight_castAdd {n₁ n₂ : ℕ}
    {f : (Fin n₂ → ℝ) → ℝ} {x : Fin (n₁ + n₂) → ℝ} (i : Fin n₁)
    (hf : DifferentiableAt ℝ f (x ∘ Fin.natAdd n₁)) :
    partialDeriv (Fin.castAdd n₂ i) (fun y => f (y ∘ Fin.natAdd n₁)) x = 0 := by
  have hcomp : HasFDerivAt (fun y => f (y ∘ Fin.natAdd n₁))
      ((fderiv ℝ f (x ∘ Fin.natAdd n₁)).comp (projRightCLM n₁ n₂)) x :=
    hf.hasFDerivAt.comp x (projRightCLM n₁ n₂).hasFDerivAt
  unfold partialDeriv
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, projRightCLM_single_castAdd, map_zero]

private theorem partialDeriv_comp_projRight_natAdd {n₁ n₂ : ℕ}
    {f : (Fin n₂ → ℝ) → ℝ} {x : Fin (n₁ + n₂) → ℝ} (j : Fin n₂)
    (hf : DifferentiableAt ℝ f (x ∘ Fin.natAdd n₁)) :
    partialDeriv (Fin.natAdd n₁ j) (fun y => f (y ∘ Fin.natAdd n₁)) x =
      partialDeriv j f (x ∘ Fin.natAdd n₁) := by
  have hcomp : HasFDerivAt (fun y => f (y ∘ Fin.natAdd n₁))
      ((fderiv ℝ f (x ∘ Fin.natAdd n₁)).comp (projRightCLM n₁ n₂)) x :=
    hf.hasFDerivAt.comp x (projRightCLM n₁ n₂).hasFDerivAt
  unfold partialDeriv
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, projRightCLM_single_natAdd]

variable {n₁ n₂ : ℕ} (g₁ : MetricField n₁) (g₂ : MetricField n₂)

/-- The block-diagonal product of two pseudo-Riemannian metric fields `g₁` and `g₂` on
`Fin (n₁ + n₂) → ℝ`. -/
def prod : MetricField (n₁ + n₂) where
  domain := {x | (x ∘ Fin.castAdd n₂) ∈ g₁.domain ∧ (x ∘ Fin.natAdd n₁) ∈ g₂.domain}
  isOpen_domain :=
    (g₁.isOpen_domain.preimage (projLeftCLM n₁ n₂).continuous).inter
      (g₂.isOpen_domain.preimage (projRightCLM n₁ n₂).continuous)
  val := fun x => blockDiag (g₁.val (x ∘ Fin.castAdd n₂)) (g₂.val (x ∘ Fin.natAdd n₁))
  symm := fun x hx => by
    rw [Matrix.IsSymm, blockDiag_transpose, (g₁.symm _ hx.1).eq, (g₂.symm _ hx.2).eq]
  det_ne_zero := fun x hx => by
    rw [blockDiag_det]
    exact mul_ne_zero (g₁.det_ne_zero _ hx.1) (g₂.det_ne_zero _ hx.2)

/-- The product of two `C^k` metrics is `C^k`. -/
theorem prod_isSmooth {k : WithTop ℕ∞} (hg₁ : g₁.IsSmooth k) (hg₂ : g₂.IsSmooth k) :
    (g₁.prod g₂).IsSmooth k := by
  intro μ ν
  cases μ using Fin.addCases <;> cases ν using Fin.addCases
  · simp only [prod, blockDiag_castAdd_castAdd]
    exact (hg₁ _ _).comp ((projLeftCLM n₁ n₂).contDiff.contDiffOn) (fun _ hx => hx.1)
  · simp only [prod, blockDiag_castAdd_natAdd]
    exact contDiffOn_const
  · simp only [prod, blockDiag_natAdd_castAdd]
    exact contDiffOn_const
  · simp only [prod, blockDiag_natAdd_natAdd]
    exact (hg₂ _ _).comp ((projRightCLM n₁ n₂).contDiff.contDiffOn) (fun _ hx => hx.2)

/-- The inverse of a product metric is the block-diagonal matrix of the factor inverses. -/
theorem prod_inv {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain) :
    (g₁.prod g₂).inv x = blockDiag (g₁.inv (x ∘ Fin.castAdd n₂)) (g₂.inv (x ∘ Fin.natAdd n₁)) := by
  change (blockDiag (g₁.val (x ∘ Fin.castAdd n₂)) (g₂.val (x ∘ Fin.natAdd n₁)))⁻¹ =
    blockDiag (g₁.inv (x ∘ Fin.castAdd n₂)) (g₂.inv (x ∘ Fin.natAdd n₁))
  apply Matrix.inv_eq_right_inv
  rw [blockDiag_mul, g₁.mul_inv hx.1, g₂.mul_inv hx.2, blockDiag_one]

/-- Left-left block of the inverse product metric. -/
theorem prod_inv_left {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain) (i j : Fin n₁) :
    (g₁.prod g₂).inv x (Fin.castAdd n₂ i) (Fin.castAdd n₂ j) =
      g₁.inv (x ∘ Fin.castAdd n₂) i j := by
  rw [g₁.prod_inv g₂ hx, blockDiag_castAdd_castAdd]

/-- Right-right block of the inverse product metric. -/
theorem prod_inv_right {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain) (i j : Fin n₂) :
    (g₁.prod g₂).inv x (Fin.natAdd n₁ i) (Fin.natAdd n₁ j) =
      g₂.inv (x ∘ Fin.natAdd n₁) i j := by
  rw [g₁.prod_inv g₂ hx, blockDiag_natAdd_natAdd]

/-- Left-right off-diagonal block of the inverse product metric vanishes. -/
theorem prod_inv_mixed_lr {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (i : Fin n₁) (j : Fin n₂) :
    (g₁.prod g₂).inv x (Fin.castAdd n₂ i) (Fin.natAdd n₁ j) = 0 := by
  rw [g₁.prod_inv g₂ hx, blockDiag_castAdd_natAdd]

/-- Right-left off-diagonal block of the inverse product metric vanishes. -/
theorem prod_inv_mixed_rl {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (i : Fin n₂) (j : Fin n₁) :
    (g₁.prod g₂).inv x (Fin.natAdd n₁ i) (Fin.castAdd n₂ j) = 0 := by
  rw [g₁.prod_inv g₂ hx, blockDiag_natAdd_castAdd]

/-- Left-left-left Christoffel symbols of the first kind for `g₁.prod g₂`. -/
private theorem prod_christoffelLower_lll {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₁ : g₁.IsSmooth 1) (σ μ ν : Fin n₁) :
    (g₁.prod g₂).christoffelLower (Fin.castAdd n₂ σ) (Fin.castAdd n₂ μ) (Fin.castAdd n₂ ν) x =
      g₁.christoffelLower σ μ ν (x ∘ Fin.castAdd n₂) := by
  unfold christoffelLower
  simp only [prod, blockDiag_castAdd_castAdd]
  rw [partialDeriv_comp_projLeft_castAdd μ (g₁.differentiableAt_val hx.1 le_rfl hg₁ ν σ),
      partialDeriv_comp_projLeft_castAdd ν (g₁.differentiableAt_val hx.1 le_rfl hg₁ μ σ),
      partialDeriv_comp_projLeft_castAdd σ (g₁.differentiableAt_val hx.1 le_rfl hg₁ μ ν)]

/-- Right-right-right Christoffel symbols of the first kind for `g₁.prod g₂`. -/
private theorem prod_christoffelLower_rrr {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₂ : g₂.IsSmooth 1) (σ μ ν : Fin n₂) :
    (g₁.prod g₂).christoffelLower (Fin.natAdd n₁ σ) (Fin.natAdd n₁ μ) (Fin.natAdd n₁ ν) x =
      g₂.christoffelLower σ μ ν (x ∘ Fin.natAdd n₁) := by
  unfold christoffelLower
  simp only [prod, blockDiag_natAdd_natAdd]
  rw [partialDeriv_comp_projRight_natAdd μ (g₂.differentiableAt_val hx.2 le_rfl hg₂ ν σ),
      partialDeriv_comp_projRight_natAdd ν (g₂.differentiableAt_val hx.2 le_rfl hg₂ μ σ),
      partialDeriv_comp_projRight_natAdd σ (g₂.differentiableAt_val hx.2 le_rfl hg₂ μ ν)]

private theorem prod_christoffelLower_llr {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₁ : g₁.IsSmooth 1) (σ μ : Fin n₁) (ν : Fin n₂) :
    (g₁.prod g₂).christoffelLower (Fin.castAdd n₂ σ) (Fin.castAdd n₂ μ) (Fin.natAdd n₁ ν) x = 0 := by
  unfold christoffelLower
  simp only [prod, blockDiag_natAdd_castAdd, blockDiag_castAdd_castAdd, blockDiag_castAdd_natAdd,
    partialDeriv_const]
  rw [partialDeriv_comp_projLeft_natAdd ν (g₁.differentiableAt_val hx.1 le_rfl hg₁ μ σ)]
  ring

private theorem prod_christoffelLower_lrl {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₁ : g₁.IsSmooth 1) (σ : Fin n₁) (μ : Fin n₂) (ν : Fin n₁) :
    (g₁.prod g₂).christoffelLower (Fin.castAdd n₂ σ) (Fin.natAdd n₁ μ) (Fin.castAdd n₂ ν) x = 0 := by
  rw [(g₁.prod g₂).christoffelLower_symm hx]
  exact g₁.prod_christoffelLower_llr g₂ hx hg₁ σ ν μ

private theorem prod_christoffelLower_lrr {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₂ : g₂.IsSmooth 1) (σ : Fin n₁) (μ ν : Fin n₂) :
    (g₁.prod g₂).christoffelLower (Fin.castAdd n₂ σ) (Fin.natAdd n₁ μ) (Fin.natAdd n₁ ν) x = 0 := by
  unfold christoffelLower
  simp only [prod, blockDiag_natAdd_castAdd, blockDiag_natAdd_natAdd, partialDeriv_const]
  rw [partialDeriv_comp_projRight_castAdd σ (g₂.differentiableAt_val hx.2 le_rfl hg₂ μ ν)]
  ring

private theorem prod_christoffelLower_rll {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₁ : g₁.IsSmooth 1) (σ : Fin n₂) (μ ν : Fin n₁) :
    (g₁.prod g₂).christoffelLower (Fin.natAdd n₁ σ) (Fin.castAdd n₂ μ) (Fin.castAdd n₂ ν) x = 0 := by
  unfold christoffelLower
  simp only [prod, blockDiag_castAdd_natAdd, blockDiag_castAdd_castAdd, partialDeriv_const]
  rw [partialDeriv_comp_projLeft_natAdd σ (g₁.differentiableAt_val hx.1 le_rfl hg₁ μ ν)]
  ring

private theorem prod_christoffelLower_rlr {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₂ : g₂.IsSmooth 1) (σ : Fin n₂) (μ : Fin n₁) (ν : Fin n₂) :
    (g₁.prod g₂).christoffelLower (Fin.natAdd n₁ σ) (Fin.castAdd n₂ μ) (Fin.natAdd n₁ ν) x = 0 := by
  unfold christoffelLower
  simp only [prod, blockDiag_natAdd_natAdd, blockDiag_castAdd_natAdd, partialDeriv_const]
  rw [partialDeriv_comp_projRight_castAdd μ (g₂.differentiableAt_val hx.2 le_rfl hg₂ ν σ)]
  ring

private theorem prod_christoffelLower_rrl {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₂ : g₂.IsSmooth 1) (σ μ : Fin n₂) (ν : Fin n₁) :
    (g₁.prod g₂).christoffelLower (Fin.natAdd n₁ σ) (Fin.natAdd n₁ μ) (Fin.castAdd n₂ ν) x = 0 := by
  rw [(g₁.prod g₂).christoffelLower_symm hx]
  exact g₁.prod_christoffelLower_rlr g₂ hx hg₂ σ ν μ

/-- Left-block Christoffel symbols of `g₁.prod g₂` agree with those of `g₁`. -/
theorem prod_christoffel_left {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₁ : g₁.IsSmooth 1) (ρ μ ν : Fin n₁) :
    (g₁.prod g₂).christoffel (Fin.castAdd n₂ ρ) (Fin.castAdd n₂ μ) (Fin.castAdd n₂ ν) x =
      g₁.christoffel ρ μ ν (x ∘ Fin.castAdd n₂) := by
  unfold christoffel
  rw [Fin.sum_univ_add]
  have h0 : ∑ j : Fin n₂,
      (g₁.prod g₂).inv x (Fin.castAdd n₂ ρ) (Fin.natAdd n₁ j) *
        (g₁.prod g₂).christoffelLower (Fin.natAdd n₁ j) (Fin.castAdd n₂ μ) (Fin.castAdd n₂ ν) x =
      0 := by
    simp [g₁.prod_inv_mixed_lr g₂ hx]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [g₁.prod_inv_left g₂ hx, g₁.prod_christoffelLower_lll g₂ hx hg₁]

/-- Right-block Christoffel symbols of `g₁.prod g₂` agree with those of `g₂`. -/
theorem prod_christoffel_right {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₂ : g₂.IsSmooth 1) (ρ μ ν : Fin n₂) :
    (g₁.prod g₂).christoffel (Fin.natAdd n₁ ρ) (Fin.natAdd n₁ μ) (Fin.natAdd n₁ ν) x =
      g₂.christoffel ρ μ ν (x ∘ Fin.natAdd n₁) := by
  unfold christoffel
  rw [Fin.sum_univ_add]
  have h0 : ∑ i : Fin n₁,
      (g₁.prod g₂).inv x (Fin.natAdd n₁ ρ) (Fin.castAdd n₂ i) *
        (g₁.prod g₂).christoffelLower (Fin.castAdd n₂ i) (Fin.natAdd n₁ μ) (Fin.natAdd n₁ ν) x =
      0 := by
    simp [g₁.prod_inv_mixed_rl g₂ hx]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [g₁.prod_inv_right g₂ hx, g₁.prod_christoffelLower_rrr g₂ hx hg₂]

/-- Mixed `(L, L, R)` Christoffel symbols of `g₁.prod g₂` vanish. -/
theorem prod_christoffel_mixed_llr {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₁ : g₁.IsSmooth 1) (ρ μ : Fin n₁) (ν : Fin n₂) :
    (g₁.prod g₂).christoffel (Fin.castAdd n₂ ρ) (Fin.castAdd n₂ μ) (Fin.natAdd n₁ ν) x = 0 := by
  unfold christoffel
  rw [Fin.sum_univ_add]
  simp [g₁.prod_inv_mixed_lr g₂ hx, g₁.prod_christoffelLower_llr g₂ hx hg₁]

/-- Mixed `(L, R, L)` Christoffel symbols of `g₁.prod g₂` vanish. -/
theorem prod_christoffel_mixed_lrl {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₁ : g₁.IsSmooth 1) (ρ : Fin n₁) (μ : Fin n₂) (ν : Fin n₁) :
    (g₁.prod g₂).christoffel (Fin.castAdd n₂ ρ) (Fin.natAdd n₁ μ) (Fin.castAdd n₂ ν) x = 0 := by
  rw [(g₁.prod g₂).christoffel_symm hx]
  exact g₁.prod_christoffel_mixed_llr g₂ hx hg₁ ρ ν μ

/-- Mixed `(L, R, R)` Christoffel symbols of `g₁.prod g₂` vanish. -/
theorem prod_christoffel_mixed_lrr {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₂ : g₂.IsSmooth 1) (ρ : Fin n₁) (μ ν : Fin n₂) :
    (g₁.prod g₂).christoffel (Fin.castAdd n₂ ρ) (Fin.natAdd n₁ μ) (Fin.natAdd n₁ ν) x = 0 := by
  unfold christoffel
  rw [Fin.sum_univ_add]
  simp [g₁.prod_inv_mixed_lr g₂ hx, g₁.prod_christoffelLower_lrr g₂ hx hg₂]

/-- Mixed `(R, L, L)` Christoffel symbols of `g₁.prod g₂` vanish. -/
theorem prod_christoffel_mixed_rll {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₁ : g₁.IsSmooth 1) (ρ : Fin n₂) (μ ν : Fin n₁) :
    (g₁.prod g₂).christoffel (Fin.natAdd n₁ ρ) (Fin.castAdd n₂ μ) (Fin.castAdd n₂ ν) x = 0 := by
  unfold christoffel
  rw [Fin.sum_univ_add]
  simp [g₁.prod_inv_mixed_rl g₂ hx, g₁.prod_christoffelLower_rll g₂ hx hg₁]

/-- Mixed `(R, L, R)` Christoffel symbols of `g₁.prod g₂` vanish. -/
theorem prod_christoffel_mixed_rlr {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₂ : g₂.IsSmooth 1) (ρ : Fin n₂) (μ : Fin n₁) (ν : Fin n₂) :
    (g₁.prod g₂).christoffel (Fin.natAdd n₁ ρ) (Fin.castAdd n₂ μ) (Fin.natAdd n₁ ν) x = 0 := by
  unfold christoffel
  rw [Fin.sum_univ_add]
  simp [g₁.prod_inv_mixed_rl g₂ hx, g₁.prod_christoffelLower_rlr g₂ hx hg₂]

/-- Mixed `(R, R, L)` Christoffel symbols of `g₁.prod g₂` vanish. -/
theorem prod_christoffel_mixed_rrl {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₂ : g₂.IsSmooth 1) (ρ μ : Fin n₂) (ν : Fin n₁) :
    (g₁.prod g₂).christoffel (Fin.natAdd n₁ ρ) (Fin.natAdd n₁ μ) (Fin.castAdd n₂ ν) x = 0 := by
  rw [(g₁.prod g₂).christoffel_symm hx]
  exact g₁.prod_christoffel_mixed_rlr g₂ hx hg₂ ρ ν μ

/-- Left-block `(1, 3)` Riemann curvature tensor of `g₁.prod g₂` agrees with that of `g₁`. -/
theorem prod_riemann_left {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₁ : g₁.IsSmooth 2) (ρ σ μ ν : Fin n₁) :
    (g₁.prod g₂).riemann (Fin.castAdd n₂ ρ) (Fin.castAdd n₂ σ)
        (Fin.castAdd n₂ μ) (Fin.castAdd n₂ ν) x =
      g₁.riemann ρ σ μ ν (x ∘ Fin.castAdd n₂) := by
  have hg₁1 : g₁.IsSmooth 1 := fun a b => (hg₁ a b).of_le (by norm_num)
  unfold riemann
  have hμ : partialDeriv (Fin.castAdd n₂ μ)
      ((g₁.prod g₂).christoffel (Fin.castAdd n₂ ρ) (Fin.castAdd n₂ ν) (Fin.castAdd n₂ σ)) x =
      partialDeriv μ (g₁.christoffel ρ ν σ) (x ∘ Fin.castAdd n₂) := by
    rw [partialDeriv_congr_on (Fin.castAdd n₂ μ) (g₁.prod g₂).isOpen_domain hx
      (fun _ hy => g₁.prod_christoffel_left g₂ hy hg₁1 ρ ν σ)]
    exact partialDeriv_comp_projLeft_castAdd μ (g₁.differentiableAt_christoffel hx.1 hg₁ ρ ν σ)
  have hν : partialDeriv (Fin.castAdd n₂ ν)
      ((g₁.prod g₂).christoffel (Fin.castAdd n₂ ρ) (Fin.castAdd n₂ μ) (Fin.castAdd n₂ σ)) x =
      partialDeriv ν (g₁.christoffel ρ μ σ) (x ∘ Fin.castAdd n₂) := by
    rw [partialDeriv_congr_on (Fin.castAdd n₂ ν) (g₁.prod g₂).isOpen_domain hx
      (fun _ hy => g₁.prod_christoffel_left g₂ hy hg₁1 ρ μ σ)]
    exact partialDeriv_comp_projLeft_castAdd ν (g₁.differentiableAt_christoffel hx.1 hg₁ ρ μ σ)
  rw [hμ, hν, Fin.sum_univ_add, Fin.sum_univ_add]
  have hq1 : ∑ lam : Fin n₂,
      (g₁.prod g₂).christoffel (Fin.castAdd n₂ ρ) (Fin.castAdd n₂ μ) (Fin.natAdd n₁ lam) x *
        (g₁.prod g₂).christoffel (Fin.natAdd n₁ lam) (Fin.castAdd n₂ ν) (Fin.castAdd n₂ σ) x = 0 := by
    simp [g₁.prod_christoffel_mixed_llr g₂ hx hg₁1]
  have hq2 : ∑ lam : Fin n₂,
      (g₁.prod g₂).christoffel (Fin.castAdd n₂ ρ) (Fin.castAdd n₂ ν) (Fin.natAdd n₁ lam) x *
        (g₁.prod g₂).christoffel (Fin.natAdd n₁ lam) (Fin.castAdd n₂ μ) (Fin.castAdd n₂ σ) x = 0 := by
    simp [g₁.prod_christoffel_mixed_llr g₂ hx hg₁1]
  rw [hq1, hq2, add_zero, add_zero]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [g₁.prod_christoffel_left g₂ hx hg₁1 ρ μ lam, g₁.prod_christoffel_left g₂ hx hg₁1 lam ν σ]
  · refine Finset.sum_congr rfl fun lam _ => ?_
    rw [g₁.prod_christoffel_left g₂ hx hg₁1 ρ ν lam, g₁.prod_christoffel_left g₂ hx hg₁1 lam μ σ]

/-- Right-block `(1, 3)` Riemann curvature tensor of `g₁.prod g₂` agrees with that of `g₂`. -/
theorem prod_riemann_right {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₂ : g₂.IsSmooth 2) (ρ σ μ ν : Fin n₂) :
    (g₁.prod g₂).riemann (Fin.natAdd n₁ ρ) (Fin.natAdd n₁ σ)
        (Fin.natAdd n₁ μ) (Fin.natAdd n₁ ν) x =
      g₂.riemann ρ σ μ ν (x ∘ Fin.natAdd n₁) := by
  have hg₂1 : g₂.IsSmooth 1 := fun a b => (hg₂ a b).of_le (by norm_num)
  unfold riemann
  have hμ : partialDeriv (Fin.natAdd n₁ μ)
      ((g₁.prod g₂).christoffel (Fin.natAdd n₁ ρ) (Fin.natAdd n₁ ν) (Fin.natAdd n₁ σ)) x =
      partialDeriv μ (g₂.christoffel ρ ν σ) (x ∘ Fin.natAdd n₁) := by
    rw [partialDeriv_congr_on (Fin.natAdd n₁ μ) (g₁.prod g₂).isOpen_domain hx
      (fun _ hy => g₁.prod_christoffel_right g₂ hy hg₂1 ρ ν σ)]
    exact partialDeriv_comp_projRight_natAdd μ (g₂.differentiableAt_christoffel hx.2 hg₂ ρ ν σ)
  have hν : partialDeriv (Fin.natAdd n₁ ν)
      ((g₁.prod g₂).christoffel (Fin.natAdd n₁ ρ) (Fin.natAdd n₁ μ) (Fin.natAdd n₁ σ)) x =
      partialDeriv ν (g₂.christoffel ρ μ σ) (x ∘ Fin.natAdd n₁) := by
    rw [partialDeriv_congr_on (Fin.natAdd n₁ ν) (g₁.prod g₂).isOpen_domain hx
      (fun _ hy => g₁.prod_christoffel_right g₂ hy hg₂1 ρ μ σ)]
    exact partialDeriv_comp_projRight_natAdd ν (g₂.differentiableAt_christoffel hx.2 hg₂ ρ μ σ)
  rw [hμ, hν, Fin.sum_univ_add, Fin.sum_univ_add]
  have hq1 : ∑ lam : Fin n₁,
      (g₁.prod g₂).christoffel (Fin.natAdd n₁ ρ) (Fin.natAdd n₁ μ) (Fin.castAdd n₂ lam) x *
        (g₁.prod g₂).christoffel (Fin.castAdd n₂ lam) (Fin.natAdd n₁ ν) (Fin.natAdd n₁ σ) x = 0 := by
    simp [g₁.prod_christoffel_mixed_rrl g₂ hx hg₂1]
  have hq2 : ∑ lam : Fin n₁,
      (g₁.prod g₂).christoffel (Fin.natAdd n₁ ρ) (Fin.natAdd n₁ ν) (Fin.castAdd n₂ lam) x *
        (g₁.prod g₂).christoffel (Fin.castAdd n₂ lam) (Fin.natAdd n₁ μ) (Fin.natAdd n₁ σ) x = 0 := by
    simp [g₁.prod_christoffel_mixed_rrl g₂ hx hg₂1]
  rw [hq1, hq2, zero_add, zero_add]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [g₁.prod_christoffel_right g₂ hx hg₂1 ρ μ lam, g₁.prod_christoffel_right g₂ hx hg₂1 lam ν σ]
  · refine Finset.sum_congr rfl fun lam _ => ?_
    rw [g₁.prod_christoffel_right g₂ hx hg₂1 ρ ν lam, g₁.prod_christoffel_right g₂ hx hg₂1 lam μ σ]

private theorem prod_riemann_rlrl {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₁ : g₁.IsSmooth 1) (hg₂ : g₂.IsSmooth 1) (ρ μ : Fin n₂) (σ ν : Fin n₁) :
    (g₁.prod g₂).riemann (Fin.natAdd n₁ ρ) (Fin.castAdd n₂ σ)
        (Fin.natAdd n₁ μ) (Fin.castAdd n₂ ν) x = 0 := by
  unfold riemann
  rw [partialDeriv_congr_on (Fin.natAdd n₁ μ) (g₁.prod g₂).isOpen_domain hx
        (fun _ hy => g₁.prod_christoffel_mixed_rll g₂ hy hg₁ ρ ν σ),
      partialDeriv_congr_on (Fin.castAdd n₂ ν) (g₁.prod g₂).isOpen_domain hx
        (fun _ hy => g₁.prod_christoffel_mixed_rrl g₂ hy hg₂ ρ μ σ),
      partialDeriv_const, partialDeriv_const, Fin.sum_univ_add, Fin.sum_univ_add]
  simp [g₁.prod_christoffel_mixed_rrl g₂ hx hg₂, g₁.prod_christoffel_mixed_rll g₂ hx hg₁,
        g₁.prod_christoffel_mixed_rlr g₂ hx hg₂, g₁.prod_christoffel_mixed_lrl g₂ hx hg₁]

private theorem prod_riemann_lrlr {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₁ : g₁.IsSmooth 1) (hg₂ : g₂.IsSmooth 1) (ρ μ : Fin n₁) (σ ν : Fin n₂) :
    (g₁.prod g₂).riemann (Fin.castAdd n₂ ρ) (Fin.natAdd n₁ σ)
        (Fin.castAdd n₂ μ) (Fin.natAdd n₁ ν) x = 0 := by
  unfold riemann
  rw [partialDeriv_congr_on (Fin.castAdd n₂ μ) (g₁.prod g₂).isOpen_domain hx
        (fun _ hy => g₁.prod_christoffel_mixed_lrr g₂ hy hg₂ ρ ν σ),
      partialDeriv_congr_on (Fin.natAdd n₁ ν) (g₁.prod g₂).isOpen_domain hx
        (fun _ hy => g₁.prod_christoffel_mixed_llr g₂ hy hg₁ ρ μ σ),
      partialDeriv_const, partialDeriv_const, Fin.sum_univ_add, Fin.sum_univ_add]
  simp [g₁.prod_christoffel_mixed_llr g₂ hx hg₁, g₁.prod_christoffel_mixed_lrr g₂ hx hg₂,
        g₁.prod_christoffel_mixed_lrl g₂ hx hg₁, g₁.prod_christoffel_mixed_rlr g₂ hx hg₂]

private theorem prod_riemann_lllr {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₁ : g₁.IsSmooth 2) (ρ σ μ : Fin n₁) (ν : Fin n₂) :
    (g₁.prod g₂).riemann (Fin.castAdd n₂ ρ) (Fin.castAdd n₂ σ)
        (Fin.castAdd n₂ μ) (Fin.natAdd n₁ ν) x = 0 := by
  have hg₁1 : g₁.IsSmooth 1 := fun a b => (hg₁ a b).of_le (by norm_num)
  unfold riemann
  rw [partialDeriv_congr_on (Fin.castAdd n₂ μ) (g₁.prod g₂).isOpen_domain hx
        (fun _ hy => g₁.prod_christoffel_mixed_lrl g₂ hy hg₁1 ρ ν σ),
      partialDeriv_const,
      partialDeriv_congr_on (Fin.natAdd n₁ ν) (g₁.prod g₂).isOpen_domain hx
        (fun _ hy => g₁.prod_christoffel_left g₂ hy hg₁1 ρ μ σ),
      partialDeriv_comp_projLeft_natAdd ν (g₁.differentiableAt_christoffel hx.1 hg₁ ρ μ σ),
      Fin.sum_univ_add, Fin.sum_univ_add]
  simp [g₁.prod_christoffel_mixed_lrl g₂ hx hg₁1, g₁.prod_christoffel_mixed_llr g₂ hx hg₁1,
        g₁.prod_christoffel_mixed_rll g₂ hx hg₁1]

private theorem prod_riemann_rlrr {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₂ : g₂.IsSmooth 1) (ρ μ ν : Fin n₂) (σ : Fin n₁) :
    (g₁.prod g₂).riemann (Fin.natAdd n₁ ρ) (Fin.castAdd n₂ σ)
        (Fin.natAdd n₁ μ) (Fin.natAdd n₁ ν) x = 0 := by
  unfold riemann
  rw [partialDeriv_congr_on (Fin.natAdd n₁ μ) (g₁.prod g₂).isOpen_domain hx
        (fun _ hy => g₁.prod_christoffel_mixed_rrl g₂ hy hg₂ ρ ν σ),
      partialDeriv_congr_on (Fin.natAdd n₁ ν) (g₁.prod g₂).isOpen_domain hx
        (fun _ hy => g₁.prod_christoffel_mixed_rrl g₂ hy hg₂ ρ μ σ),
      partialDeriv_const, partialDeriv_const, Fin.sum_univ_add, Fin.sum_univ_add]
  simp [g₁.prod_christoffel_mixed_rrl g₂ hx hg₂]

private theorem prod_riemann_lrll {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₁ : g₁.IsSmooth 1) (ρ μ ν : Fin n₁) (σ : Fin n₂) :
    (g₁.prod g₂).riemann (Fin.castAdd n₂ ρ) (Fin.natAdd n₁ σ)
        (Fin.castAdd n₂ μ) (Fin.castAdd n₂ ν) x = 0 := by
  unfold riemann
  rw [partialDeriv_congr_on (Fin.castAdd n₂ μ) (g₁.prod g₂).isOpen_domain hx
        (fun _ hy => g₁.prod_christoffel_mixed_llr g₂ hy hg₁ ρ ν σ),
      partialDeriv_congr_on (Fin.castAdd n₂ ν) (g₁.prod g₂).isOpen_domain hx
        (fun _ hy => g₁.prod_christoffel_mixed_llr g₂ hy hg₁ ρ μ σ),
      partialDeriv_const, partialDeriv_const, Fin.sum_univ_add, Fin.sum_univ_add]
  simp [g₁.prod_christoffel_mixed_llr g₂ hx hg₁]

private theorem prod_riemann_rrrl {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₂ : g₂.IsSmooth 2) (ρ σ μ : Fin n₂) (ν : Fin n₁) :
    (g₁.prod g₂).riemann (Fin.natAdd n₁ ρ) (Fin.natAdd n₁ σ)
        (Fin.natAdd n₁ μ) (Fin.castAdd n₂ ν) x = 0 := by
  have hg₂1 : g₂.IsSmooth 1 := fun a b => (hg₂ a b).of_le (by norm_num)
  unfold riemann
  rw [partialDeriv_congr_on (Fin.natAdd n₁ μ) (g₁.prod g₂).isOpen_domain hx
        (fun _ hy => g₁.prod_christoffel_mixed_rlr g₂ hy hg₂1 ρ ν σ),
      partialDeriv_const,
      partialDeriv_congr_on (Fin.castAdd n₂ ν) (g₁.prod g₂).isOpen_domain hx
        (fun _ hy => g₁.prod_christoffel_right g₂ hy hg₂1 ρ μ σ),
      partialDeriv_comp_projRight_castAdd ν (g₂.differentiableAt_christoffel hx.2 hg₂ ρ μ σ),
      Fin.sum_univ_add, Fin.sum_univ_add]
  simp [g₁.prod_christoffel_mixed_rlr g₂ hx hg₂1, g₁.prod_christoffel_mixed_rrl g₂ hx hg₂1,
        g₁.prod_christoffel_mixed_lrr g₂ hx hg₂1]

/-- Left-block Ricci tensor of `g₁.prod g₂` agrees with the Ricci tensor of `g₁`. -/
theorem prod_ricci_left {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₁ : g₁.IsSmooth 2) (hg₂ : g₂.IsSmooth 1) (σ ν : Fin n₁) :
    (g₁.prod g₂).ricci (Fin.castAdd n₂ σ) (Fin.castAdd n₂ ν) x =
      g₁.ricci σ ν (x ∘ Fin.castAdd n₂) := by
  have hg₁1 : g₁.IsSmooth 1 := fun a b => (hg₁ a b).of_le (by norm_num)
  unfold ricci
  rw [Fin.sum_univ_add]
  have h0 : ∑ ρ : Fin n₂,
      (g₁.prod g₂).riemann (Fin.natAdd n₁ ρ) (Fin.castAdd n₂ σ)
        (Fin.natAdd n₁ ρ) (Fin.castAdd n₂ ν) x = 0 := by
    simp [g₁.prod_riemann_rlrl g₂ hx hg₁1 hg₂]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun ρ _ => g₁.prod_riemann_left g₂ hx hg₁ ρ σ ρ ν

/-- Right-block Ricci tensor of `g₁.prod g₂` agrees with the Ricci tensor of `g₂`. -/
theorem prod_ricci_right {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₁ : g₁.IsSmooth 1) (hg₂ : g₂.IsSmooth 2) (σ ν : Fin n₂) :
    (g₁.prod g₂).ricci (Fin.natAdd n₁ σ) (Fin.natAdd n₁ ν) x =
      g₂.ricci σ ν (x ∘ Fin.natAdd n₁) := by
  have hg₂1 : g₂.IsSmooth 1 := fun a b => (hg₂ a b).of_le (by norm_num)
  unfold ricci
  rw [Fin.sum_univ_add]
  have h0 : ∑ ρ : Fin n₁,
      (g₁.prod g₂).riemann (Fin.castAdd n₂ ρ) (Fin.natAdd n₁ σ)
        (Fin.castAdd n₂ ρ) (Fin.natAdd n₁ ν) x = 0 := by
    simp [g₁.prod_riemann_lrlr g₂ hx hg₁ hg₂1]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun ρ _ => g₁.prod_riemann_right g₂ hx hg₂ ρ σ ρ ν

/-- Mixed left-right Ricci tensor components of `g₁.prod g₂` vanish. -/
theorem prod_ricci_mixed_lr {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₁ : g₁.IsSmooth 2) (hg₂ : g₂.IsSmooth 1) (σ : Fin n₁) (ν : Fin n₂) :
    (g₁.prod g₂).ricci (Fin.castAdd n₂ σ) (Fin.natAdd n₁ ν) x = 0 := by
  unfold ricci
  rw [Fin.sum_univ_add]
  simp [g₁.prod_riemann_lllr g₂ hx hg₁, g₁.prod_riemann_rlrr g₂ hx hg₂]

/-- Mixed right-left Ricci tensor components of `g₁.prod g₂` vanish. -/
theorem prod_ricci_mixed_rl {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₁ : g₁.IsSmooth 1) (hg₂ : g₂.IsSmooth 2) (σ : Fin n₂) (ν : Fin n₁) :
    (g₁.prod g₂).ricci (Fin.natAdd n₁ σ) (Fin.castAdd n₂ ν) x = 0 := by
  unfold ricci
  rw [Fin.sum_univ_add]
  simp [g₁.prod_riemann_lrll g₂ hx hg₁, g₁.prod_riemann_rrrl g₂ hx hg₂]

/-- The scalar curvature of a product metric is the sum of the scalar curvatures of its factors:
`R(g₁.prod g₂)(x) = R(g₁)(x ∘ Fin.castAdd n₂) + R(g₂)(x ∘ Fin.natAdd n₁)`. -/
theorem prod_scalarCurvature {x : Fin (n₁ + n₂) → ℝ} (hx : x ∈ (g₁.prod g₂).domain)
    (hg₁ : g₁.IsSmooth 2) (hg₂ : g₂.IsSmooth 2) :
    (g₁.prod g₂).scalarCurvature x =
      g₁.scalarCurvature (x ∘ Fin.castAdd n₂) + g₂.scalarCurvature (x ∘ Fin.natAdd n₁) := by
  have hg₁1 : g₁.IsSmooth 1 := fun a b => (hg₁ a b).of_le (by norm_num)
  have hg₂1 : g₂.IsSmooth 1 := fun a b => (hg₂ a b).of_le (by norm_num)
  unfold scalarCurvature
  rw [Fin.sum_univ_add]
  simp_rw [Fin.sum_univ_add]
  simp only [g₁.prod_inv_left g₂ hx, g₁.prod_inv_right g₂ hx,
    g₁.prod_inv_mixed_lr g₂ hx, g₁.prod_inv_mixed_rl g₂ hx,
    g₁.prod_ricci_left g₂ hx hg₁ hg₂1, g₁.prod_ricci_right g₂ hx hg₁1 hg₂,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add]

end ProductMetric

end MetricField

end PseudoRiemannian
