import PseudoRiemannian.Integral.EinsteinHilbert

/-!
# One-parameter variation calculus and `MetricFamily`

This file provides the analytic infrastructure for first variations of pseudo-Riemannian metrics:

* Helper tensor definitions on `MetricField`: `einsteinUpper`, `covDerivTensor12`, `divVector`.
* Parameter derivative at `λ = 0`: `paramDeriv`.
* Matrix-family variation formulas at `λ = 0`:
  * `deriv_det_eq` (Jacobi's formula in parameter `λ`),
  * `deriv_sqrt_abs_det_eq` (variation of `√|det A(λ)|`),
  * `deriv_inv_eq` (variation of `A(λ)⁻¹`).
* Joint `(λ, x)` smoothness and Schwarz symmetry:
  * `contDiffOn_joint_partialDeriv`,
  * `contDiffOn_paramDeriv`,
  * `deriv_partialDeriv_eq_partialDeriv_deriv` (`∂_λ ∂_μ f = ∂_μ ∂_λ f`).
* `MetricFamily n` structure with `atParam`, `IsSmooth`, `deltaVal`, `deltaInv`,
  `deltaVolDensity`, `deltaChristoffel`, `deltaRicci`, `palatiniVec`, and smoothness propagation.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-! ### Helper tensor definitions on `MetricField` -/

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-- The `(2, 0)` contravariant Einstein tensor:
`G^{μν}(x) = ∑_{α,β} g^{μα}(x) g^{νβ}(x) G_{αβ}(x)`. -/
noncomputable def einsteinUpper (μ ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ α : Fin n, ∑ β : Fin n, g.inv x μ α * g.inv x ν β * g.einstein α β x

/-- Covariant derivative of a `(1, 2)` tensor field `T^ρ_{μν}`:
`∇_λ T^ρ_{μν} = ∂_λ T^ρ_{μν} + ∑ τ, Γ^ρ_{λτ} T^τ_{μν} - ∑ τ, Γ^τ_{λμ} T^ρ_{τν} - ∑ τ, Γ^τ_{λν} T^ρ_{μτ}`. -/
noncomputable def covDerivTensor12 (T : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (lam ρ μ ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  partialDeriv lam (fun y => T y ρ μ ν) x +
    ∑ τ : Fin n, g.christoffel ρ lam τ x * T x τ μ ν -
    ∑ τ : Fin n, g.christoffel τ lam μ x * T x ρ τ ν -
    ∑ τ : Fin n, g.christoffel τ lam ν x * T x ρ μ τ

/-- Covariant divergence of a `(1, 0)` vector field: `∇ · V = ∑ μ, ∇_μ V^μ`. -/
noncomputable def divVector (V : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ μ : Fin n, g.covDerivVector V μ μ x

end MetricField

/-! ### One-parameter calculus and matrix-variation helpers -/

/-- Parameter derivative at `λ = 0`: `δf = deriv f 0`. -/
noncomputable def paramDeriv (f : ℝ → ℝ) : ℝ :=
  deriv f 0

section ParamCalculus

/-- Finite product of differentiable functions `ℝ → ℝ` is differentiable at `0`. -/
theorem differentiableAt_finset_prod_param {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) 0) :
    DifferentiableAt ℝ (fun lam => ∏ i ∈ s, f i lam) 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun lam => ∏ i ∈ insert a s, f i lam) =
        fun lam => f a lam * ∏ i ∈ s, f i lam := by
      ext lam; exact Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).fun_mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Finite product of `ContDiffOn ℝ k` functions is `ContDiffOn ℝ k`. -/
theorem contDiffOn_finset_prod_real {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {k : WithTop ℕ∞}
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiffOn ℝ k (f i) U) :
    ContDiffOn ℝ k (fun x => ∏ i ∈ s, f i x) U := by
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffOn_const (c := (1 : ℝ)))
  | insert a s ha ih =>
    have h1 : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Finite product rule for `deriv` at `0`. -/
private theorem deriv_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) 0) :
    deriv (fun lam => ∏ i ∈ s, f i lam) 0 =
      ∑ i ∈ s, (∏ j ∈ s.erase i, f j 0) * deriv (f i) 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, DifferentiableAt ℝ (f i) 0 :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod_diff : DifferentiableAt ℝ (fun lam => ∏ i ∈ s, f i lam) 0 :=
      differentiableAt_finset_prod_param s hfs
    have h1 : (fun lam => ∏ i ∈ insert a s, f i lam) =
        fun lam => f a lam * ∏ i ∈ s, f i lam := by
      ext lam; exact Finset.prod_insert ha
    rw [h1, deriv_fun_mul hfa hprod_diff, ih hfs, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    have h2 : ∑ i ∈ s, f a 0 * ((∏ j ∈ s.erase i, f j 0) * deriv (f i) 0) =
        ∑ i ∈ s, (∏ j ∈ (insert a s).erase i, f j 0) * deriv (f i) 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne,
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring
    rw [h2]; ring

/-- Helper: adjugate entry as permutation sum over permutations sending `i ↦ k`. -/
theorem adjugate_eq_sum_perm_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) :
    A.adjugate i k =
      ∑ σ : Equiv.Perm (Fin n),
        if σ i = k then (Equiv.Perm.sign σ : ℝ) * ∏ j ∈ Finset.univ.erase i, A (σ j) j else 0 := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  by_cases hσ : σ i = k
  · simp only [hσ, ↓reduceIte]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : Matrix.updateRow A k (Pi.single (M := fun _ : Fin n => ℝ) i 1) (σ i) i = 1 := by
      rw [hσ, Matrix.updateRow_self, Pi.single_eq_same]
    rw [hi, one_mul]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : σ j ≠ k := fun h => (Finset.ne_of_mem_erase hj) (σ.injective (h.trans hσ.symm))
    rw [Matrix.updateRow_ne hne]
  · simp only [hσ, ↓reduceIte]
    have hzero : ∏ j : Fin n,
        Matrix.updateRow A k (Pi.single (M := fun _ : Fin n => ℝ) i 1) (σ j) j = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm k)) ?_
      have hne : σ.symm k ≠ i := fun h => hσ (by simpa [h] using σ.apply_symm_apply k)
      rw [σ.apply_symm_apply, Matrix.updateRow_self, Pi.single_eq_of_ne hne]
    rw [hzero, mul_zero]

/-- Jacobi's formula for the parameter derivative of a symmetric invertible matrix family. -/
theorem deriv_det_eq {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, DifferentiableAt ℝ (fun lam => A lam i j) 0)
    (hdet : (A 0).det ≠ 0)
    (hd_sym : ∀ i j : Fin n, deriv (fun lam => A lam i j) 0 = deriv (fun lam => A lam j i) 0) :
    deriv (fun lam => (A lam).det) 0 =
      (A 0).det * ∑ α : Fin n, ∑ β : Fin n,
        (A 0)⁻¹ α β * deriv (fun lam => A lam α β) 0 := by
  have hdet_eq : (fun lam => (A lam).det) =
      fun lam => ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin n, A lam (σ j) j := by
    ext lam; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq, deriv_fun_sum (fun σ _ =>
    (differentiableAt_finset_prod_param Finset.univ fun j _ => hA (σ j) j).const_mul _)]
  have hstep1 :
      ∑ σ : Equiv.Perm (Fin n),
        deriv (fun lam => (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin n, A lam (σ j) j) 0 =
      ∑ i : Fin n, ∑ k : Fin n,
        (A 0).adjugate i k * deriv (fun lam => A lam k i) 0 := by
    have hdiff : ∀ σ : Equiv.Perm (Fin n),
        deriv (fun lam => (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin n, A lam (σ j) j) 0 =
        ∑ i : Fin n, ∑ k : Fin n,
          (if σ i = k then (Equiv.Perm.sign σ : ℝ) *
            ∏ j ∈ Finset.univ.erase i, A 0 (σ j) j else 0) *
            deriv (fun lam => A lam k i) 0 := by
      intro σ
      rw [deriv_const_mul _ (differentiableAt_finset_prod_param Finset.univ fun j _ => hA (σ j) j),
        deriv_finset_prod Finset.univ (fun j _ => hA (σ j) j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
    simp_rw [hdiff]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [adjugate_eq_sum_perm_entry (A 0) i k, Finset.sum_mul]
  rw [hstep1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hadj : (A 0).adjugate α β = (A 0).det * (A 0)⁻¹ α β := by
    have hinv : (A 0)⁻¹ α β = (A 0).det⁻¹ * (A 0).adjugate α β := by
      simp [Matrix.inv_def, smul_eq_mul]
    rw [hinv, ← mul_assoc, mul_inv_cancel₀ hdet, one_mul]
  rw [hadj, hd_sym β α]; ring

/-- Helper: derivative of `λ ↦ √|D(λ)|` at `0` for any differentiable `D : ℝ → ℝ` with `D 0 ≠ 0`. -/
private theorem deriv_sqrt_abs_of_ne_zero {D : ℝ → ℝ} (hD : DifferentiableAt ℝ D 0)
    (h0 : D 0 ≠ 0) :
    deriv (fun lam => Real.sqrt |D lam|) 0 =
      Real.sqrt |D 0| / (2 * D 0) * deriv D 0 := by
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have hev : ∀ᶠ lam in nhds 0, D lam < 0 := hD.continuousAt.eventually (Iio_mem_nhds hneg)
    have hcongr : (fun lam => Real.sqrt |D lam|) =ᶠ[nhds 0] fun lam => Real.sqrt (-D lam) := by
      filter_upwards [hev] with lam hlam; simp [abs_of_neg hlam]
    rw [hcongr.deriv_eq]
    have hpos' : 0 < -D 0 := by linarith
    have hcomp : HasDerivAt (fun lam => Real.sqrt (-D lam))
        (1 / (2 * Real.sqrt (-D 0)) * (-deriv D 0)) 0 :=
      (Real.hasDerivAt_sqrt hpos'.ne').comp 0 hD.hasDerivAt.neg
    rw [hcomp.deriv, abs_of_neg hneg]
    have hrt_ne : Real.sqrt (-D 0) ≠ 0 := (Real.sqrt_pos.mpr hpos').ne'
    have hsq : Real.sqrt (-D 0) ^ 2 = -D 0 := Real.sq_sqrt hpos'.le
    field_simp [hrt_ne, h0]
    rw [hsq]; ring
  · have hev : ∀ᶠ lam in nhds 0, 0 < D lam := hD.continuousAt.eventually (Ioi_mem_nhds hpos)
    have hcongr : (fun lam => Real.sqrt |D lam|) =ᶠ[nhds 0] fun lam => Real.sqrt (D lam) := by
      filter_upwards [hev] with lam hlam; simp [abs_of_pos hlam]
    rw [hcongr.deriv_eq]
    have hcomp : HasDerivAt (fun lam => Real.sqrt (D lam))
        (1 / (2 * Real.sqrt (D 0)) * deriv D 0) 0 :=
      (Real.hasDerivAt_sqrt hpos.ne').comp 0 hD.hasDerivAt
    rw [hcomp.deriv, abs_of_pos hpos]
    have hrt_ne : Real.sqrt (D 0) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsq : Real.sqrt (D 0) ^ 2 = D 0 := Real.sq_sqrt hpos.le
    field_simp [hrt_ne, h0]
    rw [hsq]; ring

/-- Helper: differentiability at `0` of `λ ↦ √|D(λ)|` for any differentiable `D` with `D 0 ≠ 0`. -/
private theorem differentiableAt_sqrt_abs_of_ne_zero {D : ℝ → ℝ} (hD : DifferentiableAt ℝ D 0)
    (h0 : D 0 ≠ 0) :
    DifferentiableAt ℝ (fun lam => Real.sqrt |D lam|) 0 := by
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have hev : ∀ᶠ lam in nhds 0, D lam < 0 := hD.continuousAt.eventually (Iio_mem_nhds hneg)
    have hcongr : (fun lam => Real.sqrt |D lam|) =ᶠ[nhds 0] fun lam => Real.sqrt (-D lam) := by
      filter_upwards [hev] with lam hlam; simp [abs_of_neg hlam]
    have hpos' : 0 < -D 0 := by linarith
    exact (((Real.hasDerivAt_sqrt hpos'.ne').comp 0 hD.hasDerivAt.neg).differentiableAt).congr_of_eventuallyEq hcongr
  · have hev : ∀ᶠ lam in nhds 0, 0 < D lam := hD.continuousAt.eventually (Ioi_mem_nhds hpos)
    have hcongr : (fun lam => Real.sqrt |D lam|) =ᶠ[nhds 0] fun lam => Real.sqrt (D lam) := by
      filter_upwards [hev] with lam hlam; simp [abs_of_pos hlam]
    exact (((Real.hasDerivAt_sqrt hpos.ne').comp 0 hD.hasDerivAt).differentiableAt).congr_of_eventuallyEq hcongr

/-- Helper: differentiability at `0` of `λ ↦ det A(λ)`. -/
private theorem differentiableAt_det_param {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, DifferentiableAt ℝ (fun lam => A lam i j) 0) :
    DifferentiableAt ℝ (fun lam => (A lam).det) 0 := by
  have hdet_eq : (fun lam => (A lam).det) = fun lam => ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin n, A lam (σ j) j := by
    ext lam; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  exact DifferentiableAt.fun_sum fun σ _ =>
    (differentiableAt_finset_prod_param Finset.univ fun j _ => hA (σ j) j).const_mul _

/-- Variation of `√|det A(λ)|` at `λ = 0` for a symmetric invertible matrix family. -/
theorem deriv_sqrt_abs_det_eq {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, DifferentiableAt ℝ (fun lam => A lam i j) 0)
    (hdet : (A 0).det ≠ 0)
    (hd_sym : ∀ i j : Fin n, deriv (fun lam => A lam i j) 0 = deriv (fun lam => A lam j i) 0) :
    deriv (fun lam => Real.sqrt |(A lam).det|) 0 =
      (1 / 2 : ℝ) * Real.sqrt |(A 0).det| *
        ∑ α : Fin n, ∑ β : Fin n, (A 0)⁻¹ α β * deriv (fun lam => A lam α β) 0 := by
  rw [deriv_sqrt_abs_of_ne_zero (differentiableAt_det_param hA) hdet,
    deriv_det_eq hA hdet hd_sym]
  field_simp [hdet]

/-- Differentiability at `0` of `λ ↦ √|det A(λ)|` when `det A(0) ≠ 0`. -/
theorem differentiableAt_sqrt_abs_det {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, DifferentiableAt ℝ (fun lam => A lam i j) 0)
    (hdet : (A 0).det ≠ 0) :
    DifferentiableAt ℝ (fun lam => Real.sqrt |(A lam).det|) 0 :=
  differentiableAt_sqrt_abs_of_ne_zero (differentiableAt_det_param hA) hdet

/-- Variation of the inverse matrix `(A(λ))⁻¹` at `λ = 0`. -/
theorem deriv_inv_eq {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, DifferentiableAt ℝ (fun lam => A lam i j) 0)
    (hinv_diff : ∀ i j : Fin n, DifferentiableAt ℝ (fun lam => (A lam)⁻¹ i j) 0)
    (hdet : ∀ lam, (A lam).det ≠ 0) (hsym : (A 0).IsSymm) (μ ν : Fin n) :
    deriv (fun lam => (A lam)⁻¹ μ ν) 0 =
      -∑ α : Fin n, ∑ β : Fin n,
        (A 0)⁻¹ μ α * (A 0)⁻¹ ν β * deriv (fun lam => A lam α β) 0 := by
  have hprod : ∀ α : Fin n,
      ∑ β : Fin n, (deriv (fun lam => A lam α β) 0 * (A 0)⁻¹ β ν +
        A 0 α β * deriv (fun lam => (A lam)⁻¹ β ν) 0) = 0 := by
    intro α
    have hconst : (fun lam => ∑ β : Fin n, A lam α β * (A lam)⁻¹ β ν) =
        fun _ => if α = ν then (1 : ℝ) else 0 := by
      ext lam
      have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv (A lam) (isUnit_iff_ne_zero.mpr (hdet lam))) α) ν
      simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
    have h0 : deriv (fun lam => ∑ β : Fin n, A lam α β * (A lam)⁻¹ β ν) 0 = 0 := by
      rw [hconst, deriv_const]
    rw [deriv_fun_sum (fun β _ => (hA α β).fun_mul (hinv_diff β ν))] at h0
    simpa [deriv_fun_mul (hA α _) (hinv_diff _ ν)] using h0
  have hsum : ∑ α : Fin n, (A 0)⁻¹ μ α *
      (∑ β : Fin n, (deriv (fun lam => A lam α β) 0 * (A 0)⁻¹ β ν +
        A 0 α β * deriv (fun lam => (A lam)⁻¹ β ν) 0)) = 0 := by
    simp [hprod]
  have hinv_sym : ∀ i j : Fin n, (A 0)⁻¹ i j = (A 0)⁻¹ j i := by
    intro i j
    have h : ((A 0)⁻¹).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsym.eq]
    exact h.apply j i
  have hinv_mul : ∀ i j : Fin n, ∑ k : Fin n, (A 0)⁻¹ i k * A 0 k j = if i = j then 1 else 0 := by
    intro i j
    have h := congrFun (congrFun (Matrix.nonsing_inv_mul (A 0) (isUnit_iff_ne_zero.mpr (hdet 0))) i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hsplit : ∑ α : Fin n, (A 0)⁻¹ μ α *
      (∑ β : Fin n, (deriv (fun lam => A lam α β) 0 * (A 0)⁻¹ β ν +
        A 0 α β * deriv (fun lam => (A lam)⁻¹ β ν) 0)) =
      (∑ α : Fin n, ∑ β : Fin n,
        (A 0)⁻¹ μ α * (A 0)⁻¹ ν β * deriv (fun lam => A lam α β) 0) +
      deriv (fun lam => (A lam)⁻¹ μ ν) 0 := by
    simp_rw [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [hinv_sym β ν]; ring
    · rw [Finset.sum_comm]
      calc
        ∑ β : Fin n, ∑ α : Fin n,
            (A 0)⁻¹ μ α * (A 0 α β * deriv (fun lam => (A lam)⁻¹ β ν) 0)
          = ∑ β : Fin n, (∑ α : Fin n, (A 0)⁻¹ μ α * A 0 α β) *
              deriv (fun lam => (A lam)⁻¹ β ν) 0 := by
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => by ring
        _ = ∑ β : Fin n, (if μ = β then (1 : ℝ) else 0) *
              deriv (fun lam => (A lam)⁻¹ β ν) 0 := by
            refine Finset.sum_congr rfl fun β _ => by rw [hinv_mul μ β]
        _ = deriv (fun lam => (A lam)⁻¹ μ ν) 0 := by simp
  linarith

/-- Spatial partial derivative of a jointly `C^{k+1}` function `f : ℝ → (Fin n → ℝ) → ℝ`
is jointly `C^k` on `Set.univ ×ˢ U`. -/
theorem contDiffOn_joint_partialDeriv {n : ℕ} {f : ℝ → (Fin n → ℝ) → ℝ}
    {U : Set (Fin n → ℝ)} {k : WithTop ℕ∞} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (k + 1) (fun p : ℝ × (Fin n → ℝ) => f p.1 p.2) (Set.univ ×ˢ U)) (μ : Fin n) :
    ContDiffOn ℝ k (fun p : ℝ × (Fin n → ℝ) => partialDeriv μ (f p.1) p.2) (Set.univ ×ˢ U) := by
  let F : ℝ × (Fin n → ℝ) → ℝ := fun p => f p.1 p.2
  have hopen : IsOpen (Set.univ ×ˢ U : Set (ℝ × (Fin n → ℝ))) := isOpen_univ.prod hU
  have hfd : ContDiffOn ℝ k (fderiv ℝ F) (Set.univ ×ˢ U) :=
    hf.fderiv_of_isOpen hopen (le_refl _)
  have hclm : ContDiffOn ℝ k
      (fun p : ℝ × (Fin n → ℝ) => fderiv ℝ F p (0, Pi.single μ 1))
      (Set.univ ×ˢ U) :=
    hfd.clm_apply contDiffOn_const
  refine hclm.congr fun p hp => ?_
  have hdiff : DifferentiableAt ℝ F p :=
    (hf.differentiableOn (by simp) p hp).differentiableAt (hopen.mem_nhds hp)
  have hinr : HasFDerivAt (fun y : Fin n → ℝ => (p.1, y))
      (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hcomp : HasFDerivAt (F ∘ fun y : Fin n → ℝ => (p.1, y))
      ((fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))) p.2 :=
    hdiff.hasFDerivAt.comp p.2 hinr
  unfold partialDeriv
  change (fderiv ℝ (F ∘ fun y : Fin n → ℝ => (p.1, y)) p.2) (Pi.single μ 1) = _
  rw [hcomp.fderiv]
  rfl

/-- Parameter derivative at `λ = 0` of a jointly `C^{k+1}` function `f : ℝ → (Fin n → ℝ) → ℝ`
is `C^k` in `x` on `U`. -/
theorem contDiffOn_paramDeriv {n : ℕ} {f : ℝ → (Fin n → ℝ) → ℝ}
    {U : Set (Fin n → ℝ)} {k : WithTop ℕ∞} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (k + 1) (fun p : ℝ × (Fin n → ℝ) => f p.1 p.2) (Set.univ ×ˢ U)) :
    ContDiffOn ℝ k (fun x : Fin n → ℝ => deriv (fun lam => f lam x) 0) U := by
  let F : ℝ × (Fin n → ℝ) → ℝ := fun p => f p.1 p.2
  have hopen : IsOpen (Set.univ ×ˢ U : Set (ℝ × (Fin n → ℝ))) := isOpen_univ.prod hU
  have hfd : ContDiffOn ℝ k (fderiv ℝ F) (Set.univ ×ˢ U) :=
    hf.fderiv_of_isOpen hopen (le_refl _)
  have hclm : ContDiffOn ℝ k
      (fun x : Fin n → ℝ => fderiv ℝ F (0, x) ((1 : ℝ), (0 : Fin n → ℝ))) U :=
    (hfd.comp (contDiffOn_const.prodMk contDiffOn_id) (fun x hx => ⟨Set.mem_univ 0, hx⟩)).clm_apply
      contDiffOn_const
  refine hclm.congr fun x hx => ?_
  have hp : ((0 : ℝ), x) ∈ (Set.univ ×ˢ U : Set (ℝ × (Fin n → ℝ))) := ⟨Set.mem_univ 0, hx⟩
  have hdiff : DifferentiableAt ℝ F (0, x) :=
    (hf.differentiableOn (by simp) (0, x) hp).differentiableAt (hopen.mem_nhds hp)
  have hinl : HasDerivAt (fun lam : ℝ => (lam, x)) ((1 : ℝ), (0 : Fin n → ℝ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)
  have hcomp : HasDerivAt (F ∘ fun lam : ℝ => (lam, x))
      (fderiv ℝ F (0, x) ((1 : ℝ), (0 : Fin n → ℝ))) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt 0 hinl
  exact hcomp.deriv

/-- Differentiability in `λ` at `0` from joint `C^1` smoothness on `ℝ × U`. -/
theorem differentiableAt_param_of_joint_contDiffOn {n : ℕ} {f : ℝ → (Fin n → ℝ) → ℝ}
    {U : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hU : IsOpen U) (hx : x ∈ U)
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × (Fin n → ℝ) => f p.1 p.2) (Set.univ ×ˢ U)) :
    DifferentiableAt ℝ (fun lam => f lam x) 0 := by
  let F : ℝ × (Fin n → ℝ) → ℝ := fun p => f p.1 p.2
  have hopen : IsOpen (Set.univ ×ˢ U : Set (ℝ × (Fin n → ℝ))) := isOpen_univ.prod hU
  have hp : ((0 : ℝ), x) ∈ (Set.univ ×ˢ U : Set (ℝ × (Fin n → ℝ))) := ⟨Set.mem_univ 0, hx⟩
  have hdiff : DifferentiableAt ℝ F (0, x) :=
    (hf.differentiableOn one_ne_zero (0, x) hp).differentiableAt (hopen.mem_nhds hp)
  have hinl : HasDerivAt (fun lam : ℝ => (lam, x)) ((1 : ℝ), (0 : Fin n → ℝ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt 0 hinl).differentiableAt

/-- Schwarz symmetry between the variation parameter `λ` and a spatial coordinate `x^μ`:
for `f` jointly `C^2` on `ℝ × U`, `∂_λ (∂_μ f) = ∂_μ (∂_λ f)` at `(0, x)`. -/
theorem deriv_partialDeriv_eq_partialDeriv_deriv {n : ℕ}
    {f : ℝ → (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hU : IsOpen U) (hx : x ∈ U)
    (hf : ContDiffOn ℝ 2 (fun p : ℝ × (Fin n → ℝ) => f p.1 p.2) (Set.univ ×ˢ U)) (μ : Fin n) :
    deriv (fun lam => partialDeriv μ (f lam) x) 0 =
      partialDeriv μ (fun y => deriv (fun lam => f lam y) 0) x := by
  let F : ℝ × (Fin n → ℝ) → ℝ := fun p => f p.1 p.2
  have hopen : IsOpen (Set.univ ×ˢ U : Set (ℝ × (Fin n → ℝ))) := isOpen_univ.prod hU
  have hp : ((0 : ℝ), x) ∈ (Set.univ ×ˢ U : Set (ℝ × (Fin n → ℝ))) := ⟨Set.mem_univ 0, hx⟩
  have hC2 : ContDiffAt ℝ 2 F (0, x) := hf.contDiffAt (hopen.mem_nhds hp)
  have hsymm := hC2.isSymmSndFDerivAt (by norm_num : (minSmoothness ℝ 2 : WithTop ℕ∞) ≤ 2)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ F) (0, x) :=
    ((hf.fderiv_of_isOpen (m := 1) hopen (by norm_num)).differentiableOn one_ne_zero (0, x) hp).differentiableAt
      (hopen.mem_nhds hp)
  have hlhs :
      deriv (fun lam => partialDeriv μ (f lam) x) 0 =
        fderiv ℝ (fderiv ℝ F) (0, x) ((1 : ℝ), 0) (0, Pi.single μ 1) := by
    have heq : (fun lam => partialDeriv μ (f lam) x) =
        fun lam => fderiv ℝ F (lam, x) (0, Pi.single μ 1) := by
      ext lam
      have hp' : (lam, x) ∈ (Set.univ ×ˢ U : Set (ℝ × (Fin n → ℝ))) := ⟨Set.mem_univ lam, hx⟩
      have hdiff : DifferentiableAt ℝ F (lam, x) :=
        (hf.differentiableOn (by norm_num) (lam, x) hp').differentiableAt (hopen.mem_nhds hp')
      have hinr : HasFDerivAt (fun y : Fin n → ℝ => (lam, y))
          (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)) x :=
        (hasFDerivAt_const lam x).prodMk (hasFDerivAt_id x)
      have hcomp := hdiff.hasFDerivAt.comp x hinr
      unfold partialDeriv
      change (fderiv ℝ (F ∘ fun y : Fin n → ℝ => (lam, y)) x) (Pi.single μ 1) = _
      rw [hcomp.fderiv]; rfl
    rw [heq]
    have hinl : HasDerivAt (fun lam : ℝ => (lam, x)) ((1 : ℝ), (0 : Fin n → ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)
    have hcomp1 : HasDerivAt (fun lam => fderiv ℝ F (lam, x))
        (fderiv ℝ (fderiv ℝ F) (0, x) ((1 : ℝ), 0)) 0 :=
      hfd_diff.hasFDerivAt.comp_hasDerivAt 0 hinl
    have hcomp2 := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), Pi.single μ (1 : ℝ))).hasFDerivAt.comp_hasDerivAt 0 hcomp1
    exact hcomp2.deriv
  have hrhs :
      partialDeriv μ (fun y => deriv (fun lam => f lam y) 0) x =
        fderiv ℝ (fderiv ℝ F) (0, x) (0, Pi.single μ 1) ((1 : ℝ), 0) := by
    have hev : (fun y => deriv (fun lam => f lam y) 0) =ᶠ[nhds x]
        fun y => fderiv ℝ F (0, y) ((1 : ℝ), 0) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have hp' : ((0 : ℝ), y) ∈ (Set.univ ×ˢ U : Set (ℝ × (Fin n → ℝ))) := ⟨Set.mem_univ 0, hy⟩
      have hdiff : DifferentiableAt ℝ F (0, y) :=
        (hf.differentiableOn (by norm_num) (0, y) hp').differentiableAt (hopen.mem_nhds hp')
      have hinl : HasDerivAt (fun lam : ℝ => (lam, y)) ((1 : ℝ), (0 : Fin n → ℝ)) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y)
      exact (hdiff.hasFDerivAt.comp_hasDerivAt 0 hinl).deriv
    rw [partialDeriv_congr_of_eventuallyEq μ hev]
    have hinr : HasFDerivAt (fun y : Fin n → ℝ => ((0 : ℝ), y))
        (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)) x :=
      (hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x)
    have hcomp1 := hfd_diff.hasFDerivAt.comp x hinr
    have hcomp2 := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin n → ℝ))).hasFDerivAt.comp x hcomp1
    unfold partialDeriv
    change (fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin n → ℝ))) ∘
      (fderiv ℝ F ∘ fun y : Fin n → ℝ => ((0 : ℝ), y))) x) (Pi.single μ 1) = _
    rw [hcomp2.fderiv]; rfl
  rw [hlhs, hrhs]
  exact hsymm.eq ((1 : ℝ), 0) (0, Pi.single μ 1)

end ParamCalculus

/-! ### `MetricFamily` structure and smoothness propagation -/

/-- A one-parameter family `λ ↦ g(λ)` of pseudo-Riemannian metrics on a common open domain
`domain ⊆ ℝ^n`. -/
structure MetricFamily (n : ℕ) where
  /-- The common open coordinate domain in `ℝ^n`. -/
  domain : Set (Fin n → ℝ)
  /-- Openness of the coordinate domain. -/
  isOpen_domain : IsOpen domain
  /-- The metric components `g_{μν}(λ, x)`. -/
  val : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- Symmetry `g(λ, x)ᵀ = g(λ, x)` on `domain` for every parameter `λ`. -/
  symm : ∀ lam, ∀ x ∈ domain, (val lam x).IsSymm
  /-- Non-degeneracy `det g(λ, x) ≠ 0` on `domain` for every parameter `λ`. -/
  det_ne_zero : ∀ lam, ∀ x ∈ domain, (val lam x).det ≠ 0

namespace MetricFamily

variable {n : ℕ} (fam : MetricFamily n)

/-- The `MetricField n` at parameter value `lam : ℝ`. -/
def atParam (lam : ℝ) : MetricField n where
  domain := fam.domain
  isOpen_domain := fam.isOpen_domain
  val := fam.val lam
  symm := fam.symm lam
  det_ne_zero := fam.det_ne_zero lam

/-- Joint `C^k` smoothness of the family `(λ, x) ↦ g_{μν}(λ, x)` on `ℝ × domain`. -/
def IsSmooth (k : WithTop ℕ∞) : Prop :=
  ∀ μ ν : Fin n, ContDiffOn ℝ k
    (fun p : ℝ × (Fin n → ℝ) => fam.val p.1 p.2 μ ν) (Set.univ ×ˢ fam.domain)

/-- Metric variation `δg_{μν}(x) = (d/dλ)|_{λ=0} g_{μν}(λ, x)`. -/
noncomputable def deltaVal (μ ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  paramDeriv fun lam => fam.val lam x μ ν

/-- Inverse metric variation `δg^{μν}(x) = (d/dλ)|_{λ=0} g^{μν}(λ, x)`. -/
noncomputable def deltaInv (μ ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  paramDeriv fun lam => (fam.atParam lam).inv x μ ν

/-- Volume density variation `δ(√|det g|)(x) = (d/dλ)|_{λ=0} √|det g(λ, x)|`. -/
noncomputable def deltaVolDensity (x : Fin n → ℝ) : ℝ :=
  paramDeriv fun lam => (fam.atParam lam).volDensity x

/-- Christoffel variation `δΓ^ρ_{μν}(x) = (d/dλ)|_{λ=0} Γ^ρ_{μν}(λ, x)`. -/
noncomputable def deltaChristoffel (ρ μ ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  paramDeriv fun lam => (fam.atParam lam).christoffel ρ μ ν x

/-- Ricci variation `δR_{μν}(x) = (d/dλ)|_{λ=0} R_{μν}(λ, x)`. -/
noncomputable def deltaRicci (μ ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  paramDeriv fun lam => (fam.atParam lam).ricci μ ν x

/-- Palatini boundary vector field:
`w^μ(x) = ∑_{α,β} g^{αβ} δΓ^μ_{αβ} - ∑_{α,β} g^{μβ} δΓ^α_{αβ}`. -/
noncomputable def palatiniVec (μ : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ α : Fin n, ∑ β : Fin n, (fam.atParam 0).inv x α β * fam.deltaChristoffel μ α β x -
    ∑ α : Fin n, ∑ β : Fin n, (fam.atParam 0).inv x μ β * fam.deltaChristoffel α α β x

/-- If `fam` is jointly `C^k`, then each slice `fam.atParam lam` is `C^k`. -/
theorem atParam_isSmooth {k : WithTop ℕ∞} (hfam : fam.IsSmooth k) (lam : ℝ) :
    (fam.atParam lam).IsSmooth k := by
  intro μ ν
  exact (hfam μ ν).comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun x hx => ⟨Set.mem_univ lam, hx⟩)

/-- If `fam` is jointly `C^k`, then `(λ, x) ↦ det g(λ, x)` is `C^k` on `ℝ × domain`. -/
theorem contDiffOn_joint_det {k : WithTop ℕ∞} (hfam : fam.IsSmooth k) :
    ContDiffOn ℝ k (fun p : ℝ × (Fin n → ℝ) => (fam.val p.1 p.2).det) (Set.univ ×ˢ fam.domain) := by
  have hdet : (fun p : ℝ × (Fin n → ℝ) => (fam.val p.1 p.2).det) =
      fun p => ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin n, fam.val p.1 p.2 (σ j) j := by
    ext p; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
    (contDiffOn_finset_prod_real Finset.univ fun j _ => hfam (σ j) j)

/-- If `fam` is jointly `C^k`, then `(λ, x) ↦ g^{μν}(λ, x)` is `C^k` on `ℝ × domain`. -/
theorem contDiffOn_joint_inv {k : WithTop ℕ∞} (hfam : fam.IsSmooth k) (μ ν : Fin n) :
    ContDiffOn ℝ k (fun p : ℝ × (Fin n → ℝ) => (fam.atParam p.1).inv p.2 μ ν)
      (Set.univ ×ˢ fam.domain) := by
  have hinv : (fun p : ℝ × (Fin n → ℝ) => (fam.atParam p.1).inv p.2 μ ν) =
      fun p => (fam.val p.1 p.2).det⁻¹ * (fam.val p.1 p.2).adjugate μ ν := by
    ext p; simp [atParam, MetricField.inv, Matrix.inv_def, smul_eq_mul]
  rw [hinv]
  refine ((fam.contDiffOn_joint_det hfam).inv fun p hp => fam.det_ne_zero p.1 p.2 hp.2).mul ?_
  have hadj : (fun p : ℝ × (Fin n → ℝ) => (fam.val p.1 p.2).adjugate μ ν) =
      fun p => ∑ σ : Equiv.Perm (Fin n),
        if σ μ = ν then (Equiv.Perm.sign σ : ℝ) *
          ∏ j ∈ Finset.univ.erase μ, fam.val p.1 p.2 (σ j) j else 0 := by
    ext p; exact adjugate_eq_sum_perm_entry (fam.val p.1 p.2) μ ν
  rw [hadj]
  refine ContDiffOn.sum fun σ _ => ?_
  by_cases hσ : σ μ = ν
  · simp only [hσ, ↓reduceIte]
    exact contDiffOn_const.mul
      (contDiffOn_finset_prod_real (Finset.univ.erase μ) fun j _ => hfam (σ j) j)
  · simp only [hσ, ↓reduceIte]; exact contDiffOn_const

/-- If `fam` is jointly `C^{k+1}`, then `(λ, x) ↦ Γ^ρ_{μν}(λ, x)` is `C^k` on `ℝ × domain`. -/
theorem contDiffOn_joint_christoffel {k : WithTop ℕ∞} (hfam : fam.IsSmooth (k + 1))
    (ρ μ ν : Fin n) :
    ContDiffOn ℝ k (fun p : ℝ × (Fin n → ℝ) => (fam.atParam p.1).christoffel ρ μ ν p.2)
      (Set.univ ×ˢ fam.domain) := by
  have hfam_k : fam.IsSmooth k := fun a b => (hfam a b).of_le le_self_add
  unfold MetricField.christoffel MetricField.christoffelLower
  refine ContDiffOn.sum fun σ _ => (fam.contDiffOn_joint_inv hfam_k ρ σ).mul ?_
  refine contDiffOn_const.mul
    (((contDiffOn_joint_partialDeriv (f := fun lam y => fam.val lam y ν σ)
        fam.isOpen_domain (hfam ν σ) μ).add
      (contDiffOn_joint_partialDeriv (f := fun lam y => fam.val lam y μ σ)
        fam.isOpen_domain (hfam μ σ) ν)).sub
      (contDiffOn_joint_partialDeriv (f := fun lam y => fam.val lam y μ ν)
        fam.isOpen_domain (hfam μ ν) σ))

/-- Differentiability in `λ` at `0` of `fam.val · x μ ν`. -/
theorem differentiableAt_param_val {x : Fin n → ℝ} (hx : x ∈ fam.domain)
    (hfam : fam.IsSmooth 1) (μ ν : Fin n) :
    DifferentiableAt ℝ (fun lam => fam.val lam x μ ν) 0 :=
  differentiableAt_param_of_joint_contDiffOn (f := fun lam y => fam.val lam y μ ν)
    fam.isOpen_domain hx (hfam μ ν)

/-- Differentiability in `λ` at `0` of `(fam.atParam ·).inv x μ ν`. -/
theorem differentiableAt_param_inv {x : Fin n → ℝ} (hx : x ∈ fam.domain)
    (hfam : fam.IsSmooth 1) (μ ν : Fin n) :
    DifferentiableAt ℝ (fun lam => (fam.atParam lam).inv x μ ν) 0 :=
  differentiableAt_param_of_joint_contDiffOn (f := fun lam y => (fam.atParam lam).inv y μ ν)
    fam.isOpen_domain hx (fam.contDiffOn_joint_inv hfam μ ν)

/-- Differentiability in `λ` at `0` of `(fam.atParam ·).volDensity x`. -/
theorem differentiableAt_param_volDensity {x : Fin n → ℝ} (hx : x ∈ fam.domain)
    (hfam : fam.IsSmooth 1) :
    DifferentiableAt ℝ (fun lam => (fam.atParam lam).volDensity x) 0 :=
  differentiableAt_sqrt_abs_det (fun i j => fam.differentiableAt_param_val hx hfam i j)
    (fam.det_ne_zero 0 x hx)

/-- Differentiability in `λ` at `0` of `(fam.atParam ·).christoffel ρ μ ν x`. -/
theorem differentiableAt_param_christoffel {x : Fin n → ℝ} (hx : x ∈ fam.domain)
    (hfam : fam.IsSmooth 2) (ρ μ ν : Fin n) :
    DifferentiableAt ℝ (fun lam => (fam.atParam lam).christoffel ρ μ ν x) 0 := by
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  exact differentiableAt_param_of_joint_contDiffOn
    (f := fun lam y => (fam.atParam lam).christoffel ρ μ ν y)
    fam.isOpen_domain hx (fam.contDiffOn_joint_christoffel (k := 1) (h11.symm ▸ hfam) ρ μ ν)

/-- Differentiability in `λ` at `0` of `∂_μ Γ^ρ_{αβ}(λ, x)`. -/
theorem differentiableAt_param_partialDeriv_christoffel {x : Fin n → ℝ} (hx : x ∈ fam.domain)
    (hfam : fam.IsSmooth 3) (μ ρ α β : Fin n) :
    DifferentiableAt ℝ (fun lam => partialDeriv μ ((fam.atParam lam).christoffel ρ α β) x) 0 := by
  have h21 : (2 + 1 : WithTop ℕ∞) = 3 := by norm_num
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  have hchr2 := fam.contDiffOn_joint_christoffel (k := 2) (h21.symm ▸ hfam) ρ α β
  have hpd1 := contDiffOn_joint_partialDeriv
    (f := fun lam y => (fam.atParam lam).christoffel ρ α β y)
    fam.isOpen_domain (k := 1) (h11.symm ▸ hchr2) μ
  exact differentiableAt_param_of_joint_contDiffOn
    (f := fun lam y => partialDeriv μ ((fam.atParam lam).christoffel ρ α β) y)
    fam.isOpen_domain hx hpd1

/-- Differentiability in `λ` at `0` of `(fam.atParam ·).ricci σ ν x`. -/
theorem differentiableAt_param_ricci {x : Fin n → ℝ} (hx : x ∈ fam.domain)
    (hfam : fam.IsSmooth 3) (σ ν : Fin n) :
    DifferentiableAt ℝ (fun lam => (fam.atParam lam).ricci σ ν x) 0 := by
  have hfam2 : fam.IsSmooth 2 := fun a b => (hfam a b).of_le (by norm_num)
  unfold MetricField.ricci MetricField.riemann
  refine DifferentiableAt.fun_sum fun ρ _ => ?_
  refine (((fam.differentiableAt_param_partialDeriv_christoffel hx hfam ρ ρ ν σ).sub
    (fam.differentiableAt_param_partialDeriv_christoffel hx hfam ν ρ ρ σ)).add
    (DifferentiableAt.fun_sum fun τ _ =>
      (fam.differentiableAt_param_christoffel hx hfam2 ρ ρ τ).fun_mul
        (fam.differentiableAt_param_christoffel hx hfam2 τ ν σ))).sub
    (DifferentiableAt.fun_sum fun τ _ =>
      (fam.differentiableAt_param_christoffel hx hfam2 ρ ν τ).fun_mul
        (fam.differentiableAt_param_christoffel hx hfam2 τ ρ σ))

/-- Symmetry `δg_{μν} = δg_{νμ}` on `fam.domain`. -/
theorem deltaVal_symm {x : Fin n → ℝ} (hx : x ∈ fam.domain) (μ ν : Fin n) :
    fam.deltaVal μ ν x = fam.deltaVal ν μ x := by
  unfold deltaVal paramDeriv
  have heq : (fun lam => fam.val lam x μ ν) = fun lam => fam.val lam x ν μ := by
    ext lam; exact (fam.symm lam x hx).apply ν μ
  rw [heq]

/-- Symmetry `δΓ^ρ_{μν} = δΓ^ρ_{νμ}` on `fam.domain`. -/
theorem deltaChristoffel_symm {x : Fin n → ℝ} (hx : x ∈ fam.domain) (ρ μ ν : Fin n) :
    fam.deltaChristoffel ρ μ ν x = fam.deltaChristoffel ρ ν μ x := by
  unfold deltaChristoffel paramDeriv
  have heq : (fun lam => (fam.atParam lam).christoffel ρ μ ν x) =
      fun lam => (fam.atParam lam).christoffel ρ ν μ x := by
    ext lam; exact (fam.atParam lam).christoffel_symm hx ρ μ ν
  rw [heq]

/-- If `fam` is jointly `C^3`, then `fam.deltaChristoffel ρ μ ν` is `C^1` on `fam.domain`. -/
theorem contDiffOn_deltaChristoffel (hfam : fam.IsSmooth 3) (ρ μ ν : Fin n) :
    ContDiffOn ℝ 1 (fam.deltaChristoffel ρ μ ν) fam.domain := by
  have h21 : (2 + 1 : WithTop ℕ∞) = 3 := by norm_num
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  have hchr2 := fam.contDiffOn_joint_christoffel (k := 2) (h21.symm ▸ hfam) ρ μ ν
  exact contDiffOn_paramDeriv (f := fun lam y => (fam.atParam lam).christoffel ρ μ ν y)
    fam.isOpen_domain (k := 1) (h11.symm ▸ hchr2)

/-- If `fam` is jointly `C^3`, then each component of `fam.palatiniVec` is `C^1` on `fam.domain`. -/
theorem contDiffOn_palatiniVec (hfam : fam.IsSmooth 3) (μ : Fin n) :
    ContDiffOn ℝ 1 (fam.palatiniVec μ) fam.domain := by
  have hg1 : (fam.atParam 0).IsSmooth 1 :=
    fun a b => (fam.atParam_isSmooth hfam 0 a b).of_le (by norm_num)
  unfold palatiniVec
  refine (ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
    ((fam.atParam 0).contDiffOn_inv hg1 α β).mul (fam.contDiffOn_deltaChristoffel hfam μ α β)).sub ?_
  exact ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
    ((fam.atParam 0).contDiffOn_inv hg1 μ β).mul (fam.contDiffOn_deltaChristoffel hfam α α β)

end MetricFamily

end PseudoRiemannian
