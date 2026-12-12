import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Partial derivatives on `Fin n → ℝ`

This file defines coordinate partial derivatives `partialDeriv μ f x` via Mathlib's Fréchet
derivative `fderiv ℝ f x (Pi.single μ 1)` and establishes their basic calculus rules:
linearity, Leibniz product rule, finite sum rule, local congruence, preservation of `ContDiffOn`,
and Schwarz's theorem (`partialDeriv_comm`) on open sets.

Using `fderiv` directly on `Fin n → ℝ` ensures seamless compatibility with Mathlib's
`ContDiffOn`, `isSymmSndFDerivAt`, and `MeasureTheory.Integral.DivergenceTheorem`.
-/

namespace PseudoRiemannian

open scoped ContDiff

section General

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `μ`-th coordinate partial derivative of `f : (Fin n → ℝ) → E` at `x`,
defined as the Fréchet derivative evaluated on the standard basis vector `Pi.single μ 1`. -/
noncomputable def partialDeriv (μ : Fin n) (f : (Fin n → ℝ) → E) (x : Fin n → ℝ) : E :=
  fderiv ℝ f x (Pi.single μ 1)

/-- The partial derivative of a constant function is zero. -/
@[simp]
theorem partialDeriv_const (μ : Fin n) (c : E) (x : Fin n → ℝ) :
    partialDeriv μ (fun _ => c) x = 0 := by
  simp [partialDeriv]

/-- Partial differentiation is additive on differentiable functions. -/
theorem partialDeriv_add {f g : (Fin n → ℝ) → E} {x : Fin n → ℝ} (μ : Fin n)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv μ (fun y => f y + g y) x = partialDeriv μ f x + partialDeriv μ g x := by
  simp [partialDeriv, fderiv_fun_add hf hg]

/-- Partial differentiation respects subtraction on differentiable functions. -/
theorem partialDeriv_sub {f g : (Fin n → ℝ) → E} {x : Fin n → ℝ} (μ : Fin n)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv μ (fun y => f y - g y) x = partialDeriv μ f x - partialDeriv μ g x := by
  simp [partialDeriv, fderiv_fun_sub hf hg]

/-- Partial differentiation commutes with negation. -/
theorem partialDeriv_neg (f : (Fin n → ℝ) → E) (x : Fin n → ℝ) (μ : Fin n) :
    partialDeriv μ (fun y => -f y) x = -partialDeriv μ f x := by
  simp [partialDeriv]

/-- Partial differentiation commutes with constant scalar multiplication. -/
theorem partialDeriv_const_smul {f : (Fin n → ℝ) → E} {x : Fin n → ℝ} (μ : Fin n)
    (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    partialDeriv μ (fun y => c • f y) x = c • partialDeriv μ f x := by
  simp [partialDeriv, fderiv_fun_const_smul hf]

/-- Partial differentiation commutes with finite sums of differentiable functions. -/
theorem partialDeriv_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin n → ℝ) → E}
    {x : Fin n → ℝ} (μ : Fin n) (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    partialDeriv μ (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, partialDeriv μ (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
    have hfs : DifferentiableAt ℝ (fun y => ∑ i ∈ s, f i y) x :=
      DifferentiableAt.fun_sum (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h1 : (fun y => ∑ i ∈ insert a s, f i y) = (fun y => f a y + ∑ i ∈ s, f i y) := by
      ext y; exact Finset.sum_insert ha
    rw [h1, partialDeriv_add μ hfa hfs, Finset.sum_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Partial derivatives agree for functions that agree on an open neighborhood. -/
theorem partialDeriv_congr_of_eventuallyEq {f g : (Fin n → ℝ) → E} {x : Fin n → ℝ} (μ : Fin n)
    (h : f =ᶠ[nhds x] g) : partialDeriv μ f x = partialDeriv μ g x := by
  simp [partialDeriv, h.fderiv_eq]

/-- Partial derivatives agree for functions that agree on an open set containing `x`. -/
theorem partialDeriv_congr_on {f g : (Fin n → ℝ) → E} {U : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (μ : Fin n) (hU : IsOpen U) (hx : x ∈ U) (h : ∀ y ∈ U, f y = g y) :
    partialDeriv μ f x = partialDeriv μ g x :=
  partialDeriv_congr_of_eventuallyEq μ (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h)

/-- If `f` is `C^{k+1}` on an open set `U`, then `partialDeriv μ f` is `C^k` on `U`. -/
theorem contDiffOn_partialDeriv {f : (Fin n → ℝ) → E} {U : Set (Fin n → ℝ)}
    {k : WithTop ℕ∞} (μ : Fin n) (hU : IsOpen U) (hf : ContDiffOn ℝ (k + 1) f U) :
    ContDiffOn ℝ k (partialDeriv μ f) U := by
  have hfd : ContDiffOn ℝ k (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (le_refl _)
  exact hfd.clm_apply contDiffOn_const

/-- If `f` is `C^k` with `1 ≤ k` on an open set `U`, then `f` is differentiable at every
`x ∈ U`. -/
theorem differentiableAt_of_contDiffOn {f : (Fin n → ℝ) → E} {U : Set (Fin n → ℝ)}
    {k : WithTop ℕ∞} {x : Fin n → ℝ} (hU : IsOpen U) (hx : x ∈ U)
    (hk : 1 ≤ k) (hf : ContDiffOn ℝ k f U) :
    DifferentiableAt ℝ f x := by
  have hk0 : k ≠ 0 := by
    intro h
    rw [h] at hk
    exact absurd hk (by decide)
  exact (hf.differentiableOn hk0 x hx).differentiableAt (hU.mem_nhds hx)

/-- If `f` is `C^k` with `2 ≤ k` on an open set `U`, then `partialDeriv μ f` is differentiable
at every `x ∈ U`. -/
theorem differentiableAt_partialDeriv {f : (Fin n → ℝ) → E} {U : Set (Fin n → ℝ)}
    {k : WithTop ℕ∞} {x : Fin n → ℝ} (μ : Fin n) (hU : IsOpen U) (hx : x ∈ U)
    (hk : 2 ≤ k) (hf : ContDiffOn ℝ k f U) :
    DifferentiableAt ℝ (partialDeriv μ f) x := by
  have h2 : ContDiffOn ℝ 2 f U := hf.of_le hk
  have h1 : ContDiffOn ℝ 1 (partialDeriv μ f) U := contDiffOn_partialDeriv μ hU h2
  exact differentiableAt_of_contDiffOn hU hx le_rfl h1

/-- Schwarz's theorem: mixed partial derivatives commute for a `C^2` function on an open set. -/
theorem partialDeriv_comm {f : (Fin n → ℝ) → E} {U : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (μ ν : Fin n) (hU : IsOpen U) (hx : x ∈ U) (hf : ContDiffOn ℝ 2 f U) :
    partialDeriv μ (partialDeriv ν f) x = partialDeriv ν (partialDeriv μ f) x := by
  have hC2 : ContDiffAt ℝ 2 f x := hf.contDiffAt (hU.mem_nhds hx)
  have hsymm := hC2.isSymmSndFDerivAt (by norm_num : (minSmoothness ℝ 2 : WithTop ℕ∞) ≤ 2)
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_of_isOpen (m := 1) hU (by norm_num)).differentiableOn one_ne_zero x hx).differentiableAt
      (hU.mem_nhds hx)
  have h_eq : ∀ α β : Fin n,
      partialDeriv α (partialDeriv β f) x =
        fderiv ℝ (fderiv ℝ f) x (Pi.single α 1) (Pi.single β 1) := by
    intro α β
    unfold partialDeriv
    have hclm : HasFDerivAt (fun y => fderiv ℝ f y (Pi.single β 1))
        ((ContinuousLinearMap.apply ℝ E (Pi.single β 1)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ E (Pi.single β 1) :
        ((Fin n → ℝ) →L[ℝ] E) →L[ℝ] E).hasFDerivAt.comp x hfd.hasFDerivAt
    rw [hclm.fderiv]
    rfl
  rw [h_eq μ ν, h_eq ν μ]
  exact hsymm.eq (Pi.single μ 1) (Pi.single ν 1)

end General

section RealValued

variable {n : ℕ}

/-- Partial differentiation of a product of real-valued differentiable functions (Leibniz rule). -/
theorem partialDeriv_mul {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (μ : Fin n)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv μ (fun y => f y * g y) x =
      partialDeriv μ f x * g x + f x * partialDeriv μ g x := by
  have h := fderiv_fun_mul hf hg
  have h' := congrArg (fun L => L (Pi.single μ 1)) h
  simp only [add_apply, smul_apply, smul_eq_mul] at h'
  unfold partialDeriv
  linarith

/-- Partial differentiation commutes with constant multiplication. -/
theorem partialDeriv_const_mul {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (μ : Fin n)
    (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    partialDeriv μ (fun y => c * f y) x = c * partialDeriv μ f x := by
  simpa [smul_eq_mul] using partialDeriv_const_smul μ c hf

/-- Partial derivative of a coordinate projection `x ↦ x ν`. -/
theorem partialDeriv_coord (μ ν : Fin n) (x : Fin n → ℝ) :
    partialDeriv μ (fun y : Fin n → ℝ => y ν) x = if ν = μ then 1 else 0 := by
  have h : HasFDerivAt (fun y : Fin n → ℝ => y ν)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ν) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ν).hasFDerivAt
  rw [partialDeriv, h.fderiv]
  simp [Pi.single_apply]

/-- Chain rule for a single-variable function applied to one coordinate `x ↦ φ (x ν)`. -/
theorem partialDeriv_comp_coord {φ : ℝ → ℝ} {x : Fin n → ℝ} (μ ν : Fin n)
    (hφ : DifferentiableAt ℝ φ (x ν)) :
    partialDeriv μ (fun y : Fin n → ℝ => φ (y ν)) x =
      if ν = μ then deriv φ (x ν) else 0 := by
  have hproj : HasFDerivAt (fun y : Fin n → ℝ => y ν)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ν) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ν).hasFDerivAt
  have hcomp := hφ.hasDerivAt.hasFDerivAt.comp x hproj
  unfold partialDeriv
  change (fderiv ℝ (φ ∘ fun y : Fin n → ℝ => y ν) x) (Pi.single μ 1) = _
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Chain rule for a single-variable function with explicit derivative `d` applied to one
coordinate `x ↦ φ (x ν)`. -/
theorem partialDeriv_comp_coord_of_hasDerivAt {φ : ℝ → ℝ} {d : ℝ}
    {x : Fin n → ℝ} (μ ν : Fin n) (hφ : HasDerivAt φ d (x ν)) :
    partialDeriv μ (fun y : Fin n → ℝ => φ (y ν)) x = if ν = μ then d else 0 := by
  rw [partialDeriv_comp_coord μ ν hφ.differentiableAt, hφ.deriv]

/-- If `f` is differentiable at `x`, then `t ↦ f (x + t • Pi.single μ 1)` has derivative
`partialDeriv μ f x` at `0`. -/
theorem hasDerivAt_line_partialDeriv {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (μ : Fin n)
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • (Pi.single μ (1 : ℝ) : Fin n → ℝ)))
      (partialDeriv μ f x) (0 : ℝ) := by
  let v : Fin n → ℝ := Pi.single μ (1 : ℝ)
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v (0 : ℝ) := by
    have h1 : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).smul_const v
    rw [one_smul] at h1
    exact h1.const_add x
  have h0 : x + (0 : ℝ) • v = x := by simp
  have hcomp := (h0 ▸ hf.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hline
  simpa [partialDeriv, Function.comp_def, v] using hcomp

/-- Partial derivative of the squared radial coordinate `y ↦ (y 1) ^ 2` on `Fin 4 → ℝ`. -/
theorem partialDeriv_r_sq (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y : Fin 4 → ℝ => (y 1) ^ 2) x =
      if (1 : Fin 4) = μ then 2 * x 1 else 0 := by
  have h : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x 1) (x 1) := by
    simpa using hasDerivAt_pow 2 (x 1)
  exact partialDeriv_comp_coord_of_hasDerivAt μ 1 h

/-- Partial derivative of `y ↦ Real.sin (y 2) ^ 2` on `Fin 4 → ℝ`. -/
theorem partialDeriv_sin_sq (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x =
      if (2 : Fin 4) = μ then 2 * Real.sin (x 2) * Real.cos (x 2) else 0 := by
  have h : HasDerivAt (fun u : ℝ => Real.sin u ^ 2)
      (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
    simpa [mul_assoc] using (Real.hasDerivAt_sin (x 2)).fun_pow 2
  exact partialDeriv_comp_coord_of_hasDerivAt μ 2 h

end RealValued

end PseudoRiemannian
