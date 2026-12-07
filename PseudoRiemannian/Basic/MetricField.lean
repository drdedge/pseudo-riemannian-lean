import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric
import PseudoRiemannian.Basic.PartialDeriv

/-!
# Pseudo-Riemannian metric fields in a coordinate chart

This file defines `MetricField n`, a symmetric non-degenerate `n × n` real matrix field on an
open chart `domain ⊆ (Fin n → ℝ)`, along with its pointwise inverse `MetricField.inv`, entrywise
regularity `MetricField.IsSmooth`, smoothness of the inverse metric (`contDiffOn_inv`), and the
exact partial derivative formula for the inverse metric (`partialDeriv_inv`).

No signature restriction is imposed: the definitions and theorems apply equally to Riemannian,
Lorentzian, and general pseudo-Riemannian metrics.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-- A pseudo-Riemannian metric field in a coordinate chart `domain ⊆ (Fin n → ℝ)`:
a symmetric, pointwise non-degenerate `n × n` matrix of real-valued functions. -/
structure MetricField (n : ℕ) where
  /-- The open coordinate domain on which the metric is defined and non-degenerate. -/
  domain : Set (Fin n → ℝ)
  /-- Openness of the coordinate domain. -/
  isOpen_domain : IsOpen domain
  /-- The metric tensor components `g_{μν}(x)`. -/
  val : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- Symmetry of the metric tensor on `domain`. -/
  symm : ∀ x ∈ domain, (val x).IsSymm
  /-- Non-degeneracy (`det g(x) ≠ 0`) on `domain`. -/
  det_ne_zero : ∀ x ∈ domain, (val x).det ≠ 0

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-- The inverse metric tensor `g^{μν}(x) = (g(x))⁻¹`. -/
noncomputable def inv (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (g.val x)⁻¹

/-- Entrywise `C^k` smoothness of the metric field on its domain. -/
def IsSmooth (k : WithTop ℕ∞) : Prop :=
  ∀ μ ν : Fin n, ContDiffOn ℝ k (fun x => g.val x μ ν) g.domain

theorem IsSmooth.of_le {k l : WithTop ℕ∞} (h : g.IsSmooth k) (hle : l ≤ k) : g.IsSmooth l :=
  fun μ ν => (h μ ν).of_le hle

/-- Componentwise symmetry `g_{μν}(x) = g_{νμ}(x)` for `x ∈ g.domain`. -/
theorem symm_apply {x : Fin n → ℝ} (hx : x ∈ g.domain) (μ ν : Fin n) :
    g.val x μ ν = g.val x ν μ :=
  (g.symm x hx).apply ν μ

/-- Non-degeneracy as `IsUnit (g.val x).det`. -/
theorem isUnit_det {x : Fin n → ℝ} (hx : x ∈ g.domain) : IsUnit (g.val x).det :=
  isUnit_iff_ne_zero.mpr (g.det_ne_zero x hx)

/-- `g(x) * g(x)⁻¹ = 1` on `g.domain`. -/
theorem mul_inv {x : Fin n → ℝ} (hx : x ∈ g.domain) : g.val x * g.inv x = 1 :=
  Matrix.mul_nonsing_inv (g.val x) (g.isUnit_det hx)

/-- `g(x)⁻¹ * g(x) = 1` on `g.domain`. -/
theorem inv_mul {x : Fin n → ℝ} (hx : x ∈ g.domain) : g.inv x * g.val x = 1 :=
  Matrix.nonsing_inv_mul (g.val x) (g.isUnit_det hx)

/-- Componentwise identity `∑ σ, g_{μσ} g^{σν} = δ_μ^ν`. -/
theorem sum_mul_inv {x : Fin n → ℝ} (hx : x ∈ g.domain) (μ ν : Fin n) :
    ∑ σ : Fin n, g.val x μ σ * g.inv x σ ν = if μ = ν then 1 else 0 := by
  have h := congrFun (congrFun (g.mul_inv hx) μ) ν
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- Componentwise identity `∑ σ, g^{μσ} g_{σν} = δ^μ_ν`. -/
theorem sum_inv_mul {x : Fin n → ℝ} (hx : x ∈ g.domain) (μ ν : Fin n) :
    ∑ σ : Fin n, g.inv x μ σ * g.val x σ ν = if μ = ν then 1 else 0 := by
  have h := congrFun (congrFun (g.inv_mul hx) μ) ν
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- The inverse metric is symmetric on `g.domain`. -/
theorem inv_symm {x : Fin n → ℝ} (hx : x ∈ g.domain) : (g.inv x).IsSymm := by
  rw [Matrix.IsSymm, inv, Matrix.transpose_nonsing_inv, (g.symm x hx).eq]

/-- Componentwise symmetry `g^{μν}(x) = g^{νμ}(x)` for `x ∈ g.domain`. -/
theorem inv_symm_apply {x : Fin n → ℝ} (hx : x ∈ g.domain) (μ ν : Fin n) :
    g.inv x μ ν = g.inv x ν μ :=
  (g.inv_symm hx).apply ν μ

/-- Finite products of `C^k` real-valued functions on `U` are `C^k` on `U`. -/
private theorem contDiffOn_finset_prod {ι : Type*} (s : Finset ι)
    {f : ι → (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} {k : WithTop ℕ∞}
    (hf : ∀ i ∈ s, ContDiffOn ℝ k (f i) U) :
    ContDiffOn ℝ k (fun x => ∏ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffOn_const : ContDiffOn ℝ k (fun _ : Fin n → ℝ => (1 : ℝ)) U)
  | insert a s ha ih =>
    have h1 : (fun x => ∏ i ∈ insert a s, f i x) = (fun x => f a x * ∏ i ∈ s, f i x) := by
      ext x; exact Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- If a matrix-valued function has `C^k` entries on `U`, then its determinant is `C^k` on `U`. -/
theorem contDiffOn_det_of_entries {m : ℕ} {A : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    {U : Set (Fin n → ℝ)} {k : WithTop ℕ∞}
    (hA : ∀ i j, ContDiffOn ℝ k (fun x => A x i j) U) :
    ContDiffOn ℝ k (fun x => (A x).det) U := by
  have hdet : (fun x => (A x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, A x (σ i) i := by
    ext x
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine ContDiffOn.sum fun σ _ => ContDiffOn.mul contDiffOn_const ?_
  exact contDiffOn_finset_prod Finset.univ fun i _ => hA (σ i) i

/-- If `g` is `C^k` on `g.domain`, then `x ↦ det (g.val x)` is `C^k` on `g.domain`. -/
theorem contDiffOn_det {k : WithTop ℕ∞} (hg : g.IsSmooth k) :
    ContDiffOn ℝ k (fun x => (g.val x).det) g.domain :=
  contDiffOn_det_of_entries hg

/-- If `g` is `C^k` on `g.domain`, then every entry of the adjugate matrix is `C^k` on `g.domain`. -/
theorem contDiffOn_adjugate {k : WithTop ℕ∞} (hg : g.IsSmooth k) (μ ν : Fin n) :
    ContDiffOn ℝ k (fun x => (g.val x).adjugate μ ν) g.domain := by
  have hadj : (fun x => (g.val x).adjugate μ ν) =
      fun x => (Matrix.updateRow (g.val x) ν (Pi.single (M := fun _ : Fin n => ℝ) μ 1)).det := by
    ext x
    simp [Matrix.adjugate_apply]
  rw [hadj]
  refine contDiffOn_det_of_entries fun i j => ?_
  by_cases hi : i = ν
  · subst hi
    have heq : (fun x => Matrix.updateRow (g.val x) i (Pi.single (M := fun _ : Fin n => ℝ) μ 1) i j) =
        (fun _ => Pi.single (M := fun _ : Fin n => ℝ) μ 1 j) := by
      ext x; simp [Matrix.updateRow_self]
    rw [heq]
    exact contDiffOn_const
  · simpa [Matrix.updateRow_ne hi] using hg i j

/-- If `g` is `C^k` on `g.domain`, then every entry of the inverse metric `g^{μν}` is `C^k`
on `g.domain`. -/
theorem contDiffOn_inv {k : WithTop ℕ∞} (hg : g.IsSmooth k) (μ ν : Fin n) :
    ContDiffOn ℝ k (fun x => g.inv x μ ν) g.domain := by
  have hinv : (fun x => g.inv x μ ν) =
      fun x => (g.val x).det⁻¹ * (g.val x).adjugate μ ν := by
    ext x
    simp [inv, Matrix.inv_def, smul_eq_mul]
  rw [hinv]
  exact ((g.contDiffOn_det hg).inv (fun x hx => g.det_ne_zero x hx)).mul
    (g.contDiffOn_adjugate hg μ ν)

/-- Metric entries are differentiable at every point of `g.domain` when `g` is `C^1`. -/
theorem differentiableAt_val {k : WithTop ℕ∞} {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (hk : 1 ≤ k) (hg : g.IsSmooth k) (μ ν : Fin n) :
    DifferentiableAt ℝ (fun y => g.val y μ ν) x :=
  differentiableAt_of_contDiffOn g.isOpen_domain hx hk (hg μ ν)

/-- Inverse metric entries are differentiable at every point of `g.domain` when `g` is `C^1`. -/
theorem differentiableAt_inv {k : WithTop ℕ∞} {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (hk : 1 ≤ k) (hg : g.IsSmooth k) (μ ν : Fin n) :
    DifferentiableAt ℝ (fun y => g.inv y μ ν) x :=
  differentiableAt_of_contDiffOn g.isOpen_domain hx hk (g.contDiffOn_inv hg μ ν)

/-- Partial derivative of the inverse metric:
`∂_λ (g^{αβ}) = - ∑_{μ,ν} g^{αμ} (∂_λ g_{μν}) g^{νβ}`. -/
theorem partialDeriv_inv {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (lam α β : Fin n) :
    partialDeriv lam (fun y => g.inv y α β) x =
      - ∑ μ : Fin n, ∑ ν : Fin n,
          g.inv x α μ * partialDeriv lam (fun y => g.val y μ ν) x * g.inv x ν β := by
  have hprod : ∀ μ : Fin n,
      ∑ ν : Fin n, (partialDeriv lam (fun y => g.val y μ ν) x * g.inv x ν β +
        g.val x μ ν * partialDeriv lam (fun y => g.inv y ν β) x) = 0 := by
    intro μ
    have h0 : partialDeriv lam (fun y => ∑ ν : Fin n, g.val y μ ν * g.inv y ν β) x = 0 := by
      rw [partialDeriv_congr_on lam g.isOpen_domain hx
        (fun y hy => g.sum_mul_inv hy μ β)]
      exact partialDeriv_const lam _ x
    rw [partialDeriv_sum Finset.univ lam (fun ν _ =>
      (g.differentiableAt_val hx le_rfl hg μ ν).fun_mul
        (g.differentiableAt_inv hx le_rfl hg ν β))] at h0
    simpa [partialDeriv_mul lam (g.differentiableAt_val hx le_rfl hg μ _)
      (g.differentiableAt_inv hx le_rfl hg _ β)] using h0
  have hsum : ∑ μ : Fin n, g.inv x α μ *
      (∑ ν : Fin n, (partialDeriv lam (fun y => g.val y μ ν) x * g.inv x ν β +
        g.val x μ ν * partialDeriv lam (fun y => g.inv y ν β) x)) = 0 := by
    simp [hprod]
  have hsplit : ∑ μ : Fin n, g.inv x α μ *
      (∑ ν : Fin n, (partialDeriv lam (fun y => g.val y μ ν) x * g.inv x ν β +
        g.val x μ ν * partialDeriv lam (fun y => g.inv y ν β) x)) =
      (∑ μ : Fin n, ∑ ν : Fin n,
        g.inv x α μ * partialDeriv lam (fun y => g.val y μ ν) x * g.inv x ν β) +
      partialDeriv lam (fun y => g.inv y α β) x := by
    simp_rw [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    · rw [Finset.sum_comm]
      calc
        ∑ ν : Fin n, ∑ μ : Fin n,
            g.inv x α μ * (g.val x μ ν * partialDeriv lam (fun y => g.inv y ν β) x)
          = ∑ ν : Fin n, (∑ μ : Fin n, g.inv x α μ * g.val x μ ν) *
              partialDeriv lam (fun y => g.inv y ν β) x := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun μ _ => by ring
        _ = ∑ ν : Fin n, (if α = ν then (1 : ℝ) else 0) *
              partialDeriv lam (fun y => g.inv y ν β) x := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [g.sum_inv_mul hx α ν]
        _ = partialDeriv lam (fun y => g.inv y α β) x := by
            simp
  linarith

end MetricField

end PseudoRiemannian
