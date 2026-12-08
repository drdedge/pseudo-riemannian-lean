import PseudoRiemannian.Basic.CurvatureDefs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Metric volume density, Jacobi's formula, Voss–Weyl identity, and divergence theorem

This file develops the coordinate integration calculus for a `MetricField n`:

* `MetricField.volDensity`: the Riemannian / pseudo-Riemannian volume density `√|det g|`.
* `MetricField.volDensity_pos` and `MetricField.contDiffOn_volDensity`: positivity and `C^k`
  regularity of `√|det g|` on `g.domain`.
* `MetricField.partialDeriv_det` (**Jacobi's formula**):
  `∂_μ (det g) = (det g) ∑_{α,β} g^{αβ} ∂_μ g_{αβ}`.
* `MetricField.sum_christoffel_eq_div_volDensity` (**Voss–Weyl identity**):
  `∑_ρ Γ^ρ_{μρ} = ∂_μ (√|det g|) / √|det g|`.
* `MetricField.volDensity_mul_divVector` (**covariant divergence identity**):
  `√|det g| (∑_μ ∇_μ V^μ) = ∑_μ ∂_μ (√|det g| V^μ)`.
* `MetricField.integral_volDensity_divVector_box` (**metric divergence theorem on a coordinate
  box**): for a `C^1` metric and `C^1` vector field on a box `Icc a b ⊆ g.domain`, the integral of
  `√|det g| ∇_μ V^μ` equals the signed sum of boundary face integrals of `√|det g| V^i`.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-- Adjugate entry `A.adjugate i k` equals the cofactor sum over permutations sending `i ↦ k`. -/
theorem adjugate_eq_sum_perm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) :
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
    have hne : σ j ≠ k := by
      intro h
      exact (Finset.ne_of_mem_erase hj) (σ.injective (h.trans hσ.symm))
    rw [Matrix.updateRow_ne hne]
  · simp only [hσ, ↓reduceIte]
    have hzero : ∏ j : Fin n,
        Matrix.updateRow A k (Pi.single (M := fun _ : Fin n => ℝ) i 1) (σ j) j = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm k)) ?_
      have hne : σ.symm k ≠ i := by
        intro h
        apply hσ
        simpa [h] using σ.apply_symm_apply k
      rw [σ.apply_symm_apply, Matrix.updateRow_self, Pi.single_eq_of_ne hne]
    rw [hzero, mul_zero]

namespace MetricField

section VolumeDensity

variable {n : ℕ} (g : MetricField n)

/-- The pseudo-Riemannian volume density `√|det g(x)|`. -/
noncomputable def volDensity (x : Fin n → ℝ) : ℝ :=
  Real.sqrt |(g.val x).det|

/-- Positivity of the volume density `0 < √|det g(x)|` on `g.domain`. -/
theorem volDensity_pos {x : Fin n → ℝ} (hx : x ∈ g.domain) :
    0 < g.volDensity x :=
  Real.sqrt_pos.mpr (abs_pos.mpr (g.det_ne_zero x hx))

/-- Non-vanishing of the volume density `√|det g(x)| ≠ 0` on `g.domain`. -/
theorem volDensity_ne_zero {x : Fin n → ℝ} (hx : x ∈ g.domain) :
    g.volDensity x ≠ 0 :=
  (g.volDensity_pos hx).ne'

/-- If `g` is `C^k` on `g.domain`, then its volume density `√|det g|` is `C^k` on `g.domain`. -/
theorem contDiffOn_volDensity {k : WithTop ℕ∞} (hg : g.IsSmooth k) :
    ContDiffOn ℝ k g.volDensity g.domain := by
  have hdet : ContDiffOn ℝ k (fun x => (g.val x).det) g.domain := g.contDiffOn_det hg
  intro x hx
  have hdet_at : ContDiffAt ℝ k (fun y => (g.val y).det) x :=
    hdet.contDiffAt (g.isOpen_domain.mem_nhds hx)
  have hdet_cont : ContinuousAt (fun y => (g.val y).det) x := hdet_at.continuousAt
  rcases lt_or_gt_of_ne (g.det_ne_zero x hx) with hneg | hpos
  · have hev : ∀ᶠ y in nhds x, (g.val y).det < 0 :=
      hdet_cont.eventually (Iio_mem_nhds hneg)
    have hcongr : g.volDensity =ᶠ[nhds x] fun y => Real.sqrt (-(g.val y).det) := by
      filter_upwards [hev] with y hy
      simp [volDensity, abs_of_neg hy]
    have hne : -(g.val x).det ≠ 0 := by linarith
    exact ((hdet_at.neg.sqrt hne).congr_of_eventuallyEq hcongr).contDiffWithinAt
  · have hev : ∀ᶠ y in nhds x, 0 < (g.val y).det :=
      hdet_cont.eventually (Ioi_mem_nhds hpos)
    have hcongr : g.volDensity =ᶠ[nhds x] fun y => Real.sqrt (g.val y).det := by
      filter_upwards [hev] with y hy
      simp [volDensity, abs_of_pos hy]
    exact ((hdet_at.sqrt hpos.ne').congr_of_eventuallyEq hcongr).contDiffWithinAt

/-- The volume density `√|det g|` is differentiable at every `x ∈ g.domain` when `g` is `C^1`. -/
theorem differentiableAt_volDensity {k : WithTop ℕ∞} {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (hk : 1 ≤ k) (hg : g.IsSmooth k) :
    DifferentiableAt ℝ g.volDensity x :=
  differentiableAt_of_contDiffOn g.isOpen_domain hx hk (g.contDiffOn_volDensity hg)

/-- Helper: finite products of differentiable real-valued functions are differentiable. -/
private theorem differentiableAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y => ∏ i ∈ s, f i y) x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun y => ∏ i ∈ insert a s, f i y) = (fun y => f a y * ∏ i ∈ s, f i y) := by
      ext y; exact Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).fun_mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Helper: Leibniz product rule for a finite product of differentiable real-valued functions. -/
private theorem partialDeriv_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (μ : Fin n)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    partialDeriv μ (fun y => ∏ i ∈ s, f i y) x =
      ∑ i ∈ s, (∏ j ∈ s.erase i, f j x) * partialDeriv μ (f i) x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, DifferentiableAt ℝ (f i) x :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod_diff : DifferentiableAt ℝ (fun y => ∏ i ∈ s, f i y) x :=
      differentiableAt_finset_prod s hfs
    have h1 : (fun y => ∏ i ∈ insert a s, f i y) = (fun y => f a y * ∏ i ∈ s, f i y) := by
      ext y; exact Finset.prod_insert ha
    rw [h1, partialDeriv_mul μ hfa hprod_diff, ih hfs, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    have h2 : ∑ i ∈ s, f a x * ((∏ j ∈ s.erase i, f j x) * partialDeriv μ (f i) x) =
        ∑ i ∈ s, (∏ j ∈ (insert a s).erase i, f j x) * partialDeriv μ (f i) x := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne,
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring
    rw [h2]
    ring

/-- **Jacobi's formula** for the derivative of the metric determinant:
`∂_μ (det g) = (det g) * ∑_{α,β} g^{αβ} ∂_μ g_{αβ}` (requires `C^1` metric). -/
theorem partialDeriv_det {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 1) (μ : Fin n) :
    partialDeriv μ (fun y => (g.val y).det) x =
      (g.val x).det * ∑ α : Fin n, ∑ β : Fin n,
        g.inv x α β * partialDeriv μ (fun y => g.val y α β) x := by
  have hdet_eq : (fun y => (g.val y).det) =
      fun y => ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin n, g.val y (σ j) j := by
    ext y
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  rw [partialDeriv_sum Finset.univ μ (fun σ _ =>
    (differentiableAt_finset_prod Finset.univ (fun j _ =>
      g.differentiableAt_val hx le_rfl hg (σ j) j)).const_mul _)]
  have hstep1 :
      ∑ σ : Equiv.Perm (Fin n),
        partialDeriv μ (fun y => (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin n, g.val y (σ j) j) x =
      ∑ i : Fin n, ∑ k : Fin n,
        (g.val x).adjugate i k * partialDeriv μ (fun y => g.val y k i) x := by
    have hdiff : ∀ σ : Equiv.Perm (Fin n),
        partialDeriv μ (fun y => (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin n, g.val y (σ j) j) x =
        ∑ i : Fin n, ∑ k : Fin n,
          (if σ i = k then (Equiv.Perm.sign σ : ℝ) *
            ∏ j ∈ Finset.univ.erase i, g.val x (σ j) j else 0) *
            partialDeriv μ (fun y => g.val y k i) x := by
      intro σ
      rw [partialDeriv_const_mul μ _ (differentiableAt_finset_prod Finset.univ (fun j _ =>
        g.differentiableAt_val hx le_rfl hg (σ j) j))]
      rw [partialDeriv_finset_prod Finset.univ μ (fun j _ =>
        g.differentiableAt_val hx le_rfl hg (σ j) j)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hdiff]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [adjugate_eq_sum_perm (g.val x) i k, Finset.sum_mul]
  rw [hstep1]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hadj : (g.val x).adjugate α β = (g.val x).det * g.inv x α β := by
    have hinv : g.inv x α β = (g.val x).det⁻¹ * (g.val x).adjugate α β := by
      simp [inv, Matrix.inv_def, smul_eq_mul]
    rw [hinv, ← mul_assoc, mul_inv_cancel₀ (g.det_ne_zero x hx), one_mul]
  rw [hadj, g.partialDeriv_val_symm hx μ β α]
  ring

/-- Helper: chain rule for `partialDeriv μ (fun y => Real.sqrt (f y)) x` when `0 < f x`. -/
private theorem partialDeriv_sqrt {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (μ : Fin n)
    (hf : DifferentiableAt ℝ f x) (hpos : 0 < f x) :
    partialDeriv μ (fun y => Real.sqrt (f y)) x =
      (1 / (2 * Real.sqrt (f x))) * partialDeriv μ f x := by
  have hcomp := (Real.hasDerivAt_sqrt hpos.ne').hasFDerivAt.comp x hf.hasFDerivAt
  unfold partialDeriv
  change (fderiv ℝ (Real.sqrt ∘ f) x) (Pi.single μ 1) = _
  rw [hcomp.fderiv]
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

/-- Partial derivative of `√|det g|` in terms of `∂_μ (det g)`:
`∂_μ (√|det g|) = (1 / 2) * (∂_μ (det g) / det g) * √|det g|`. -/
theorem partialDeriv_volDensity {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (μ : Fin n) :
    partialDeriv μ g.volDensity x =
      (1 / 2 : ℝ) * (partialDeriv μ (fun y => (g.val y).det) x / (g.val x).det) * g.volDensity x := by
  have hdet_diff : DifferentiableAt ℝ (fun y => (g.val y).det) x :=
    differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl (g.contDiffOn_det hg)
  have hdet_cont : ContinuousAt (fun y => (g.val y).det) x := hdet_diff.continuousAt
  rcases lt_or_gt_of_ne (g.det_ne_zero x hx) with hneg | hpos
  · have hev : ∀ᶠ y in nhds x, (g.val y).det < 0 :=
      hdet_cont.eventually (Iio_mem_nhds hneg)
    have hcongr : g.volDensity =ᶠ[nhds x] fun y => Real.sqrt (-(g.val y).det) := by
      filter_upwards [hev] with y hy
      simp [volDensity, abs_of_neg hy]
    rw [partialDeriv_congr_of_eventuallyEq μ hcongr]
    have hpos' : 0 < -(g.val x).det := by linarith
    rw [partialDeriv_sqrt μ hdet_diff.fun_neg hpos', partialDeriv_neg]
    have hvol : g.volDensity x = Real.sqrt (-(g.val x).det) := by
      simp [volDensity, abs_of_neg hneg]
    have hrt_ne : Real.sqrt (-(g.val x).det) ≠ 0 := (Real.sqrt_pos.mpr hpos').ne'
    have hdet_ne : (g.val x).det ≠ 0 := hneg.ne
    rw [hvol]
    field_simp [hrt_ne, hdet_ne]
    rw [Real.sq_sqrt hpos'.le]
    ring
  · have hev : ∀ᶠ y in nhds x, 0 < (g.val y).det :=
      hdet_cont.eventually (Ioi_mem_nhds hpos)
    have hcongr : g.volDensity =ᶠ[nhds x] fun y => Real.sqrt (g.val y).det := by
      filter_upwards [hev] with y hy
      simp [volDensity, abs_of_pos hy]
    rw [partialDeriv_congr_of_eventuallyEq μ hcongr]
    rw [partialDeriv_sqrt μ hdet_diff hpos]
    have hvol : g.volDensity x = Real.sqrt (g.val x).det := by
      simp [volDensity, abs_of_pos hpos]
    have hrt_ne : Real.sqrt (g.val x).det ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hdet_ne : (g.val x).det ≠ 0 := hpos.ne'
    rw [hvol]
    field_simp [hrt_ne, hdet_ne]
    rw [Real.sq_sqrt hpos.le]
    ring

/-- **Voss–Weyl identity** for the contracted Christoffel symbol:
`∑ ρ, Γ^ρ_{μρ} = ∂_μ (√|det g|) / √|det g|` (requires `C^1` metric). -/
theorem sum_christoffel_eq_div_volDensity {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (hg : g.IsSmooth 1) (μ : Fin n) :
    ∑ ρ : Fin n, g.christoffel ρ μ ρ x = partialDeriv μ g.volDensity x / g.volDensity x := by
  have hcancel :
      ∑ ρ : Fin n, ∑ σ : Fin n,
        g.inv x ρ σ * (partialDeriv ρ (fun y => g.val y μ σ) x -
          partialDeriv σ (fun y => g.val y μ ρ) x) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hswap :
        ∑ ρ : Fin n, ∑ σ : Fin n, g.inv x ρ σ * partialDeriv σ (fun y => g.val y μ ρ) x =
        ∑ ρ : Fin n, ∑ σ : Fin n, g.inv x ρ σ * partialDeriv ρ (fun y => g.val y μ σ) x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => ?_
      rw [g.inv_symm_apply hx σ ρ]
    linarith
  have hlhs :
      ∑ ρ : Fin n, g.christoffel ρ μ ρ x =
      (1 / 2 : ℝ) * ∑ ρ : Fin n, ∑ σ : Fin n,
        g.inv x ρ σ * partialDeriv μ (fun y => g.val y ρ σ) x := by
    unfold christoffel christoffelLower
    have hsplit : ∀ ρ σ : Fin n,
        g.inv x ρ σ * ((1 / 2 : ℝ) *
          (partialDeriv μ (fun y => g.val y ρ σ) x +
           partialDeriv ρ (fun y => g.val y μ σ) x -
           partialDeriv σ (fun y => g.val y μ ρ) x)) =
        (1 / 2 : ℝ) * (g.inv x ρ σ * partialDeriv μ (fun y => g.val y ρ σ) x) +
        (1 / 2 : ℝ) * (g.inv x ρ σ * (partialDeriv ρ (fun y => g.val y μ σ) x -
          partialDeriv σ (fun y => g.val y μ ρ) x)) := by
      intro ρ σ; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hcancel, mul_zero, add_zero]
  rw [hlhs, g.partialDeriv_volDensity hx hg μ, g.partialDeriv_det hx hg μ]
  have hdet_ne : (g.val x).det ≠ 0 := g.det_ne_zero x hx
  have hvol_ne : g.volDensity x ≠ 0 := g.volDensity_ne_zero hx
  field_simp [hdet_ne, hvol_ne]

/-- **Covariant divergence identity** in terms of the volume density:
`√|det g| * (∑ μ, ∇_μ V^μ) = ∑ μ, ∂_μ (√|det g| * V^μ)` (requires `C^1` metric and
differentiable vector field `V` at `x`). -/
theorem volDensity_mul_divVector {V : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hV : ∀ μ : Fin n, DifferentiableAt ℝ (fun y => V y μ) x) :
    g.volDensity x * (∑ μ : Fin n, g.covDerivVector V μ μ x) =
      ∑ μ : Fin n, partialDeriv μ (fun y => g.volDensity y * V y μ) x := by
  have hvol_diff : DifferentiableAt ℝ g.volDensity x := g.differentiableAt_volDensity hx le_rfl hg
  have hvol_ne : g.volDensity x ≠ 0 := g.volDensity_ne_zero hx
  have hrhs :
      ∑ μ : Fin n, partialDeriv μ (fun y => g.volDensity y * V y μ) x =
        (∑ μ : Fin n, partialDeriv μ g.volDensity x * V x μ) +
        g.volDensity x * ∑ μ : Fin n, partialDeriv μ (fun y => V y μ) x := by
    simp_rw [fun μ => partialDeriv_mul μ hvol_diff (hV μ), Finset.sum_add_distrib, Finset.mul_sum]
  have hconn :
      g.volDensity x * ∑ μ : Fin n, ∑ σ : Fin n, g.christoffel μ μ σ x * V x σ =
        ∑ σ : Fin n, partialDeriv σ g.volDensity x * V x σ := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hsum : ∑ μ : Fin n, g.christoffel μ μ σ x * V x σ =
        (∑ μ : Fin n, g.christoffel μ σ μ x) * V x σ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [g.christoffel_symm hx μ μ σ]
    rw [hsum, g.sum_christoffel_eq_div_volDensity hx hg σ]
    field_simp [hvol_ne]
  rw [hrhs]
  unfold covDerivVector
  rw [Finset.sum_add_distrib, mul_add, hconn]
  ring

end VolumeDensity

end MetricField

/-- **Coordinate-box divergence theorem**: for any family of `C^1` functions
`f : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ` on an open set `U` containing a coordinate box
`Set.Icc a b` (`a ≤ b`), the integral of `∑ i, ∂_i (f i)` over `Set.Icc a b` equals the signed
sum of boundary face integrals of `f i`. -/
theorem integral_sum_partialDeriv_box {n : ℕ} {U : Set (Fin (n + 1) → ℝ)} (hU : IsOpen U)
    {a b : Fin (n + 1) → ℝ} (hle : a ≤ b) (hbox : Set.Icc a b ⊆ U)
    {f : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ}
    (hf : ∀ i : Fin (n + 1), ContDiffOn ℝ 1 (f i) U) :
    (∫ x in Set.Icc a b, ∑ i : Fin (n + 1), partialDeriv i (f i) x) =
      ∑ i : Fin (n + 1),
        ((∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f i (i.insertNth (b i) y)) -
         (∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f i (i.insertNth (a i) y))) := by
  have hf_cont : ∀ i : Fin (n + 1), ContinuousOn (f i) (Set.Icc a b) :=
    fun i => (hf i).continuousOn.mono hbox
  have hf_diff : ∀ x ∈ Set.Icc a b, ∀ i : Fin (n + 1),
      HasFDerivAt (f i) (fderiv ℝ (f i) x) x := fun x hx i =>
    (differentiableAt_of_contDiffOn hU (hbox hx) le_rfl (hf i)).hasFDerivAt
  have hdiv_cont : ContinuousOn (fun x => ∑ i : Fin (n + 1), fderiv ℝ (f i) x (Pi.single i 1))
      (Set.Icc a b) := by
    have hdiv_c0 : ContDiffOn ℝ 0 (fun x => ∑ i : Fin (n + 1), partialDeriv i (f i) x) U :=
      ContDiffOn.sum fun i _ => contDiffOn_partialDeriv i hU (hf i)
    exact hdiv_c0.continuousOn.mono hbox
  have hdiv_int : MeasureTheory.IntegrableOn
      (fun x => ∑ i : Fin (n + 1), fderiv ℝ (f i) x (Pi.single i 1)) (Set.Icc a b) :=
    hdiv_cont.integrableOn_Icc
  change (∫ x in Set.Icc a b, ∑ i : Fin (n + 1), fderiv ℝ (f i) x (Pi.single i 1)) = _
  refine MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hle f
    (fun i x => fderiv ℝ (f i) x) ∅ Set.countable_empty hf_cont ?_ hdiv_int
  intro x hx i
  have hx_Icc : x ∈ Set.Icc a b := by
    have hmem : ∀ j : Fin (n + 1), x j ∈ Set.Ioo (a j) (b j) := fun j => hx.1 j (Set.mem_univ j)
    exact ⟨fun j => (hmem j).1.le, fun j => (hmem j).2.le⟩
  exact hf_diff x hx_Icc i

namespace MetricField

section DivergenceTheorem

variable {n : ℕ} (g : MetricField (n + 1))

/-- **Metric divergence theorem on a coordinate box**: for a `C^1` metric `g` on `g.domain` and a
`C^1` vector field `V` on `g.domain`, on any coordinate box `Set.Icc a b ⊆ g.domain` (`a ≤ b`),
the volume integral of `√|det g| ∇_μ V^μ` equals the signed sum of boundary face integrals of
`√|det g| V^i`. -/
theorem integral_volDensity_divVector_box
    {a b : Fin (n + 1) → ℝ} (hle : a ≤ b) (hbox : Set.Icc a b ⊆ g.domain)
    (hg : g.IsSmooth 1)
    {V : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hV : ∀ μ : Fin (n + 1), ContDiffOn ℝ 1 (fun y => V y μ) g.domain) :
    (∫ x in Set.Icc a b, g.volDensity x * (∑ μ : Fin (n + 1), g.covDerivVector V μ μ x)) =
      ∑ i : Fin (n + 1),
        ((∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            g.volDensity (i.insertNth (b i) y) * V (i.insertNth (b i) y) i) -
         (∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            g.volDensity (i.insertNth (a i) y) * V (i.insertNth (a i) y) i)) := by
  have hcongr :
      (∫ x in Set.Icc a b, g.volDensity x * (∑ μ : Fin (n + 1), g.covDerivVector V μ μ x)) =
      (∫ x in Set.Icc a b, ∑ i : Fin (n + 1), partialDeriv i (fun y => g.volDensity y * V y i) x) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    exact g.volDensity_mul_divVector (hbox hx) hg fun μ =>
      differentiableAt_of_contDiffOn g.isOpen_domain (hbox hx) le_rfl (hV μ)
  rw [hcongr]
  exact integral_sum_partialDeriv_box g.isOpen_domain hle hbox
    (f := fun i y => g.volDensity y * V y i) fun i => (g.contDiffOn_volDensity hg).mul (hV i)

end DivergenceTheorem

end MetricField

end PseudoRiemannian
