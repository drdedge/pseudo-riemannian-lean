import PseudoRiemannian.Basic.RicciEinstein
import PseudoRiemannian.Hypersurface.Lapse

/-!
# Standard matter stress-energy tensors and Klein–Gordon operator

This file develops standard matter models for a pseudo-Riemannian `MetricField n`:

1. **Trace of a `(0, 2)` tensor field** (`traceTensor02`) with `trace_val` and `trace_einstein`.
2. **Einstein equation trace identity** (`einstein_trace_identity`, `einstein_trace_identity_4d`):
   expressing the scalar curvature `R` in terms of `Λ`, `κ`, and the trace of `T_{μν}`.
3. **Perfect fluid stress-energy tensor** (`lowerVec`, `IsUnitTimelike`, `perfectFluidStress`,
   `perfectFluidStress_symm`, `trace_perfectFluidStress`, `trace_perfectFluidStress_4d`).
4. **Minimally coupled scalar field with potential `(φ, V)`** (`gradSq`, `scalarLagrangian`,
   `scalarFieldStress`, `scalarFieldStress_symm`, `trace_scalarFieldStress`,
   `trace_scalarFieldStress_4d`).
5. **Klein–Gordon / d'Alembertian operator** (`dAlembertian`), its Voss–Weyl divergence form
   (`volDensity_mul_dAlembertian`), and the covariant divergence identity
   `divTensor02_scalarFieldStress`:
   `∇^μ T_{μν} = (□φ - V'(φ)) ∂_ν φ`.
6. **Homogeneous scalar field on a Lorentzian `LapseMetric m (-1)`**:
   comoving unit timelike vector `comovingUnit` (`comovingUnit_isUnitTimelike`), homogeneous
   energy density `homogeneousScalarRho` and pressure `homogeneousScalarPressure`,
   `homogeneousScalar_lagrangian_eq_pressure`, and `homogeneousScalar_stress_eq_perfectFluid`.
-/

namespace PseudoRiemannian

open scoped ContDiff

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-! ### 1. Trace of a `(0, 2)` tensor field -/

/-- The metric trace of a `(0, 2)` tensor field `T`:
`tr_g T (x) = ∑ μ, ∑ ν, g^{μν}(x) T_{μν}(x)`. -/
noncomputable def traceTensor02 (T : Fin n → Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ μ : Fin n, ∑ ν : Fin n, g.inv x μ ν * T μ ν x

/-- The trace of the metric tensor itself is the dimension `n`: `g^{μν} g_{μν} = n`. -/
theorem trace_val {x : Fin n → ℝ} (hx : x ∈ g.domain) :
    g.traceTensor02 (fun μ ν y => g.val y μ ν) x = (n : ℝ) := by
  unfold traceTensor02
  have hinner : ∀ μ : Fin n, ∑ ν : Fin n, g.inv x μ ν * g.val x μ ν = 1 := by
    intro μ
    have hsym : ∑ ν : Fin n, g.inv x μ ν * g.val x μ ν =
        ∑ ν : Fin n, g.inv x μ ν * g.val x ν μ :=
      Finset.sum_congr rfl fun ν _ => by rw [g.symm_apply hx μ ν]
    rw [hsym, g.sum_inv_mul hx μ μ]
    simp
  simp [hinner]

/-- The trace of the Einstein tensor is `(1 - n / 2) R`. -/
theorem trace_einstein {x : Fin n → ℝ} (hx : x ∈ g.domain) :
    g.traceTensor02 g.einstein x = (1 - (n : ℝ) / 2) * g.scalarCurvature x := by
  unfold traceTensor02 einstein
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ μ : Fin n, ∑ ν : Fin n, g.inv x μ ν * g.ricci μ ν x = g.scalarCurvature x := rfl
  have h2 : ∑ μ : Fin n, ∑ ν : Fin n,
      g.inv x μ ν * ((1 / 2 : ℝ) * g.scalarCurvature x * g.val x μ ν) =
      (1 / 2 : ℝ) * g.scalarCurvature x * (n : ℝ) := by
    calc
      ∑ μ : Fin n, ∑ ν : Fin n,
          g.inv x μ ν * ((1 / 2 : ℝ) * g.scalarCurvature x * g.val x μ ν)
        = (1 / 2 : ℝ) * g.scalarCurvature x *
            g.traceTensor02 (fun μ ν y => g.val y μ ν) x := by
          unfold traceTensor02
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => by ring
      _ = (1 / 2 : ℝ) * g.scalarCurvature x * (n : ℝ) := by rw [g.trace_val hx]
  rw [h1, h2]
  ring

/-! ### 2. Einstein equation trace identity -/

/-- Trace identity for the Einstein field equations `G_{μν} + Λ g_{μν} = κ² T_{μν}` in
dimension `n ≠ 2`:
`R = (2 n / (n - 2)) Λ - (2 / (n - 2)) κ² tr_g T`. -/
theorem einstein_trace_identity {x : Fin n → ℝ} (hx : x ∈ g.domain) (hn : (n : ℝ) ≠ 2)
    {Λ κ : ℝ} {T : Fin n → Fin n → (Fin n → ℝ) → ℝ}
    (hE : ∀ μ ν : Fin n, g.einstein μ ν x + Λ * g.val x μ ν = κ ^ 2 * T μ ν x) :
    g.scalarCurvature x =
      (2 * (n : ℝ) / ((n : ℝ) - 2)) * Λ - (2 / ((n : ℝ) - 2)) * κ ^ 2 * g.traceTensor02 T x := by
  have hsum :
      ∑ μ : Fin n, ∑ ν : Fin n, g.inv x μ ν * (g.einstein μ ν x + Λ * g.val x μ ν) =
        ∑ μ : Fin n, ∑ ν : Fin n, g.inv x μ ν * (κ ^ 2 * T μ ν x) :=
    Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [hE μ ν]
  have hlhs :
      ∑ μ : Fin n, ∑ ν : Fin n, g.inv x μ ν * (g.einstein μ ν x + Λ * g.val x μ ν) =
        (1 - (n : ℝ) / 2) * g.scalarCurvature x + Λ * (n : ℝ) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hE_tr : ∑ μ : Fin n, ∑ ν : Fin n, g.inv x μ ν * g.einstein μ ν x =
        (1 - (n : ℝ) / 2) * g.scalarCurvature x := g.trace_einstein hx
    have hg_tr : ∑ μ : Fin n, ∑ ν : Fin n, g.inv x μ ν * (Λ * g.val x μ ν) = Λ * (n : ℝ) := by
      calc
        ∑ μ : Fin n, ∑ ν : Fin n, g.inv x μ ν * (Λ * g.val x μ ν)
          = Λ * g.traceTensor02 (fun μ ν y => g.val y μ ν) x := by
            unfold traceTensor02
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ν _ => by ring
        _ = Λ * (n : ℝ) := by rw [g.trace_val hx]
    rw [hE_tr, hg_tr]
  have hrhs :
      ∑ μ : Fin n, ∑ ν : Fin n, g.inv x μ ν * (κ ^ 2 * T μ ν x) =
        κ ^ 2 * g.traceTensor02 T x := by
    unfold traceTensor02
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => by ring
  rw [hlhs, hrhs] at hsum
  have hn' : (n : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr hn
  field_simp [hn']
  linarith

/-- Four-dimensional Einstein equation trace identity:
if `G_{μν} + Λ g_{μν} = κ² T_{μν}`, then `R = 4 Λ - κ² tr_g T`. -/
theorem einstein_trace_identity_4d (g : MetricField 4) {x : Fin 4 → ℝ} (hx : x ∈ g.domain)
    {Λ κ : ℝ} {T : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hE : ∀ μ ν : Fin 4, g.einstein μ ν x + Λ * g.val x μ ν = κ ^ 2 * T μ ν x) :
    g.scalarCurvature x = 4 * Λ - κ ^ 2 * g.traceTensor02 T x := by
  have h := g.einstein_trace_identity hx (by norm_num) hE
  norm_num at h
  linarith

/-! ### 3. Perfect fluid stress-energy tensor -/

/-- Lowering the index of a vector field `u^ν`: `u_μ(x) = ∑ ν, g_{μν}(x) u^ν(x)`. -/
noncomputable def lowerVec (u : (Fin n → ℝ) → (Fin n → ℝ)) (μ : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ ν : Fin n, g.val x μ ν * u x ν

/-- A vector field `u` is unit timelike at `x` (in mostly-plus signature) if
`g_{μν}(x) u^μ(x) u^ν(x) = -1`. -/
def IsUnitTimelike (u : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : Prop :=
  ∑ μ : Fin n, ∑ ν : Fin n, g.val x μ ν * u x μ * u x ν = -1

/-- Perfect fluid stress-energy tensor:
`T_{μν} = (ρ + p) u_μ u_ν + p g_{μν}`. -/
noncomputable def perfectFluidStress (ρ p : (Fin n → ℝ) → ℝ) (u : (Fin n → ℝ) → (Fin n → ℝ))
    (μ ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  (ρ x + p x) * g.lowerVec u μ x * g.lowerVec u ν x + p x * g.val x μ ν

/-- Symmetry of the perfect fluid stress-energy tensor `T_{μν} = T_{νμ}` on `g.domain`. -/
theorem perfectFluidStress_symm {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (ρ p : (Fin n → ℝ) → ℝ) (u : (Fin n → ℝ) → (Fin n → ℝ)) (μ ν : Fin n) :
    g.perfectFluidStress ρ p u μ ν x = g.perfectFluidStress ρ p u ν μ x := by
  unfold perfectFluidStress
  rw [g.symm_apply hx μ ν]
  ring

/-- Raising the index of `g.lowerVec u` recovers `u`: `∑ μ, g^{νμ} u_μ = u^ν`. -/
theorem sum_inv_mul_lowerVec {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (u : (Fin n → ℝ) → (Fin n → ℝ)) (ν : Fin n) :
    ∑ μ : Fin n, g.inv x ν μ * g.lowerVec u μ x = u x ν := by
  unfold lowerVec
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    ∑ α : Fin n, ∑ μ : Fin n, g.inv x ν μ * (g.val x μ α * u x α)
      = ∑ α : Fin n, (∑ μ : Fin n, g.inv x ν μ * g.val x μ α) * u x α := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ => by ring
    _ = ∑ α : Fin n, (if ν = α then (1 : ℝ) else 0) * u x α := by
        refine Finset.sum_congr rfl fun α _ => by rw [g.sum_inv_mul hx ν α]
    _ = u x ν := by simp

/-- Trace of the perfect fluid stress-energy tensor for a unit timelike velocity field `u`:
`tr_g T = -ρ + (n - 1) p`. -/
theorem trace_perfectFluidStress {x : Fin n → ℝ} (hx : x ∈ g.domain)
    {ρ p : (Fin n → ℝ) → ℝ} {u : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : g.IsUnitTimelike u x) :
    g.traceTensor02 (g.perfectFluidStress ρ p u) x = -ρ x + ((n : ℝ) - 1) * p x := by
  unfold traceTensor02 perfectFluidStress
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hnorm :
      ∑ μ : Fin n, ∑ ν : Fin n,
          g.inv x μ ν * ((ρ x + p x) * g.lowerVec u μ x * g.lowerVec u ν x) =
        -(ρ x + p x) := by
    have hquad :
        ∑ μ : Fin n, ∑ ν : Fin n,
            g.inv x μ ν * g.lowerVec u μ x * g.lowerVec u ν x = -1 := by
      rw [Finset.sum_comm]
      calc
        ∑ ν : Fin n, ∑ μ : Fin n, g.inv x μ ν * g.lowerVec u μ x * g.lowerVec u ν x
          = ∑ ν : Fin n, (∑ μ : Fin n, g.inv x ν μ * g.lowerVec u μ x) * g.lowerVec u ν x := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun μ _ => by rw [g.inv_symm_apply hx μ ν]
        _ = ∑ ν : Fin n, u x ν * g.lowerVec u ν x := by
            refine Finset.sum_congr rfl fun ν _ => by rw [g.sum_inv_mul_lowerVec hx u ν]
        _ = ∑ ν : Fin n, ∑ α : Fin n, g.val x ν α * u x ν * u x α := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            unfold lowerVec
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => by ring
        _ = -1 := hu
    calc
      ∑ μ : Fin n, ∑ ν : Fin n,
          g.inv x μ ν * ((ρ x + p x) * g.lowerVec u μ x * g.lowerVec u ν x)
        = (ρ x + p x) * ∑ μ : Fin n, ∑ ν : Fin n,
            g.inv x μ ν * g.lowerVec u μ x * g.lowerVec u ν x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => by ring
      _ = -(ρ x + p x) := by rw [hquad]; ring
  have hp :
      ∑ μ : Fin n, ∑ ν : Fin n, g.inv x μ ν * (p x * g.val x μ ν) = p x * (n : ℝ) := by
    calc
      ∑ μ : Fin n, ∑ ν : Fin n, g.inv x μ ν * (p x * g.val x μ ν)
        = p x * g.traceTensor02 (fun μ ν y => g.val y μ ν) x := by
          unfold traceTensor02
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => by ring
      _ = p x * (n : ℝ) := by rw [g.trace_val hx]
  rw [hnorm, hp]
  ring

/-- Four-dimensional trace of the perfect fluid stress-energy tensor: `tr_g T = -ρ + 3 p`. -/
theorem trace_perfectFluidStress_4d (g : MetricField 4) {x : Fin 4 → ℝ} (hx : x ∈ g.domain)
    {ρ p : (Fin 4 → ℝ) → ℝ} {u : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hu : g.IsUnitTimelike u x) :
    g.traceTensor02 (g.perfectFluidStress ρ p u) x = -ρ x + 3 * p x := by
  rw [g.trace_perfectFluidStress hx hu]
  norm_num

/-! ### 4. Minimally coupled scalar field with potential `(φ, V)` -/

/-- Squared gradient norm of a scalar field `φ`:
`|∇φ|_g² = ∑ α, ∑ β, g^{αβ} ∂_α φ ∂_β φ`. -/
noncomputable def gradSq (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ α : Fin n, ∑ β : Fin n, g.inv x α β * partialDeriv α φ x * partialDeriv β φ x

/-- Minimally coupled scalar field Lagrangian density:
`L(φ) = -(1 / 2) g^{αβ} ∂_α φ ∂_β φ - V(φ)`. -/
noncomputable def scalarLagrangian (φ : (Fin n → ℝ) → ℝ) (V : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * g.gradSq φ x - V (φ x)

/-- Minimally coupled scalar field stress-energy tensor:
`T_{μν} = ∂_μ φ ∂_ν φ + g_{μν} L(φ)`. -/
noncomputable def scalarFieldStress (φ : (Fin n → ℝ) → ℝ) (V : ℝ → ℝ)
    (μ ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  partialDeriv μ φ x * partialDeriv ν φ x + g.val x μ ν * g.scalarLagrangian φ V x

/-- Symmetry of the scalar field stress-energy tensor `T_{μν} = T_{νμ}` on `g.domain`. -/
theorem scalarFieldStress_symm {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (φ : (Fin n → ℝ) → ℝ) (V : ℝ → ℝ) (μ ν : Fin n) :
    g.scalarFieldStress φ V μ ν x = g.scalarFieldStress φ V ν μ x := by
  unfold scalarFieldStress
  rw [g.symm_apply hx μ ν]
  ring

/-- Trace of the scalar field stress-energy tensor:
`tr_g T = (1 - n / 2) |∇φ|_g² - n V(φ)`. -/
theorem trace_scalarFieldStress {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (φ : (Fin n → ℝ) → ℝ) (V : ℝ → ℝ) :
    g.traceTensor02 (g.scalarFieldStress φ V) x =
      (1 - (n : ℝ) / 2) * g.gradSq φ x - (n : ℝ) * V (φ x) := by
  unfold traceTensor02 scalarFieldStress
  simp_rw [mul_add, Finset.sum_add_distrib]
  have h1 :
      ∑ μ : Fin n, ∑ ν : Fin n, g.inv x μ ν * (partialDeriv μ φ x * partialDeriv ν φ x) =
        g.gradSq φ x := by
    unfold gradSq
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  have h2 :
      ∑ μ : Fin n, ∑ ν : Fin n, g.inv x μ ν * (g.val x μ ν * g.scalarLagrangian φ V x) =
        (n : ℝ) * g.scalarLagrangian φ V x := by
    calc
      ∑ μ : Fin n, ∑ ν : Fin n, g.inv x μ ν * (g.val x μ ν * g.scalarLagrangian φ V x)
        = g.traceTensor02 (fun μ ν y => g.val y μ ν) x * g.scalarLagrangian φ V x := by
          unfold traceTensor02
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ν _ => by ring
      _ = (n : ℝ) * g.scalarLagrangian φ V x := by rw [g.trace_val hx]
  rw [h1, h2]
  unfold scalarLagrangian
  ring

/-- Four-dimensional trace of the scalar field stress-energy tensor:
`tr_g T = -|∇φ|_g² - 4 V(φ)`. -/
theorem trace_scalarFieldStress_4d (g : MetricField 4) {x : Fin 4 → ℝ} (hx : x ∈ g.domain)
    (φ : (Fin 4 → ℝ) → ℝ) (V : ℝ → ℝ) :
    g.traceTensor02 (g.scalarFieldStress φ V) x = -g.gradSq φ x - 4 * V (φ x) := by
  rw [g.trace_scalarFieldStress hx φ V]
  norm_num

/-! ### 5. Klein–Gordon / d'Alembertian operator `□φ` -/

/-- The Laplace–Beltrami / d'Alembertian operator on a scalar field `φ`:
`□φ = ∑ μ, ∑ ν, g^{μν} (∂_μ ∂_ν φ - ∑ λ, Γ^λ_{μν} ∂_λ φ)`. -/
noncomputable def dAlembertian (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ μ : Fin n, ∑ ν : Fin n,
    g.inv x μ ν * (partialDeriv μ (partialDeriv ν φ) x -
      ∑ lam : Fin n, g.christoffel lam μ ν x * partialDeriv lam φ x)

/-- **Voss–Weyl divergence form of the d'Alembertian**:
`√|det g| □φ = ∑ μ, ∂_μ (√|det g| ∑ ν, g^{μν} ∂_ν φ)` for a `C^1` metric `g` and `C^2` scalar
field `φ` on `g.domain`. -/
theorem volDensity_mul_dAlembertian {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1) (hφ : ContDiffOn ℝ 2 φ g.domain) :
    g.volDensity x * g.dAlembertian φ x =
      ∑ μ : Fin n, partialDeriv μ
        (fun y => g.volDensity y * ∑ ν : Fin n, g.inv y μ ν * partialDeriv ν φ y) x := by
  have hdφ : ∀ ν : Fin n, DifferentiableAt ℝ (partialDeriv ν φ) x :=
    fun ν => differentiableAt_partialDeriv ν g.isOpen_domain hx le_rfl hφ
  let V : (Fin n → ℝ) → Fin n → ℝ :=
    fun y μ => ∑ ν : Fin n, g.inv y μ ν * partialDeriv ν φ y
  have hV : ∀ μ : Fin n, DifferentiableAt ℝ (fun y => V y μ) x :=
    fun μ => DifferentiableAt.fun_sum fun ν _ =>
      (g.differentiableAt_inv hx le_rfl hg μ ν).fun_mul (hdφ ν)
  rw [← g.volDensity_mul_divVector hx hg hV]
  congr 1
  have hdiv :
      ∑ μ : Fin n, g.covDerivVector V μ μ x = g.dAlembertian φ x := by
    unfold covDerivVector
    rw [Finset.sum_add_distrib]
    have hpd :
        ∑ μ : Fin n, partialDeriv μ (fun y => V y μ) x =
          (∑ μ : Fin n, ∑ ν : Fin n, partialDeriv μ (fun y => g.inv y μ ν) x * partialDeriv ν φ x) +
          (∑ μ : Fin n, ∑ ν : Fin n, g.inv x μ ν * partialDeriv μ (partialDeriv ν φ) x) := by
      have hterm : ∀ μ : Fin n,
          partialDeriv μ (fun y => V y μ) x =
            ∑ ν : Fin n, (partialDeriv μ (fun y => g.inv y μ ν) x * partialDeriv ν φ x +
              g.inv x μ ν * partialDeriv μ (partialDeriv ν φ) x) := by
        intro μ
        change partialDeriv μ (fun y => ∑ ν : Fin n, g.inv y μ ν * partialDeriv ν φ y) x = _
        rw [partialDeriv_sum Finset.univ μ (fun ν _ =>
          (g.differentiableAt_inv hx le_rfl hg μ ν).fun_mul (hdφ ν))]
        refine Finset.sum_congr rfl fun ν _ =>
          partialDeriv_mul μ (g.differentiableAt_inv hx le_rfl hg μ ν) (hdφ ν)
      simp_rw [hterm, Finset.sum_add_distrib]
    rw [hpd]
    have hdinv :
        ∑ μ : Fin n, ∑ ν : Fin n, partialDeriv μ (fun y => g.inv y μ ν) x * partialDeriv ν φ x =
          - (∑ μ : Fin n, ∑ σ : Fin n, g.christoffel μ μ σ x * V x σ) -
          (∑ μ : Fin n, ∑ ν : Fin n, g.inv x μ ν *
            ∑ lam : Fin n, g.christoffel lam μ ν x * partialDeriv lam φ x) := by
      have hsplit : ∀ μ ν : Fin n,
          partialDeriv μ (fun y => g.inv y μ ν) x * partialDeriv ν φ x =
            - (∑ σ : Fin n, g.christoffel μ μ σ x * g.inv x σ ν * partialDeriv ν φ x) -
              (∑ σ : Fin n, g.christoffel ν μ σ x * g.inv x μ σ * partialDeriv ν φ x) := by
        intro μ ν
        rw [g.partialDeriv_inv_eq_christoffel hx hg μ μ ν]
        simp_rw [sub_mul, neg_mul, Finset.sum_mul]
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        change ∑ ν : Fin n, g.christoffel μ μ σ x * g.inv x σ ν * partialDeriv ν φ x =
          g.christoffel μ μ σ x * ∑ ν : Fin n, g.inv x σ ν * partialDeriv ν φ x
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => by ring
      · refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => by ring
    rw [hdinv]
    unfold dAlembertian
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  exact hdiv.symm

/-- Helper: chain rule for `partialDeriv ν (fun y => V (φ y)) x`. -/
private theorem partialDeriv_comp_scalar {φ : (Fin n → ℝ) → ℝ} {V : ℝ → ℝ} {x : Fin n → ℝ}
    (ν : Fin n) (hφ : DifferentiableAt ℝ φ x) (hV : DifferentiableAt ℝ V (φ x)) :
    partialDeriv ν (fun y => V (φ y)) x = deriv V (φ x) * partialDeriv ν φ x := by
  have hcomp := hV.hasDerivAt.hasFDerivAt.comp x hφ.hasFDerivAt
  unfold partialDeriv
  change (fderiv ℝ (V ∘ φ) x) (Pi.single ν 1) = _
  rw [hcomp.fderiv]
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

/-- Covariant divergence of the minimally coupled scalar field stress-energy tensor:
`∇^μ T_{μν} = (□φ - V'(φ)) ∂_ν φ` for a `C^1` metric `g`, `C^2` scalar field `φ` on `g.domain`,
and potential `V` differentiable at `φ x`. -/
theorem divTensor02_scalarFieldStress {φ : (Fin n → ℝ) → ℝ} {V : ℝ → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1) (hφ : ContDiffOn ℝ 2 φ g.domain)
    (hV : DifferentiableAt ℝ V (φ x)) (ν : Fin n) :
    g.divTensor02 (fun y a b => g.scalarFieldStress φ V a b y) ν x =
      (g.dAlembertian φ x - deriv V (φ x)) * partialDeriv ν φ x := by
  have hφ_diff : DifferentiableAt ℝ φ x :=
    differentiableAt_of_contDiffOn g.isOpen_domain hx (by norm_num) hφ
  have hdφ : ∀ μ : Fin n, DifferentiableAt ℝ (partialDeriv μ φ) x :=
    fun μ => differentiableAt_partialDeriv μ g.isOpen_domain hx le_rfl hφ
  have hgradSq_diff : DifferentiableAt ℝ (g.gradSq φ) x :=
    DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
      ((g.differentiableAt_inv hx le_rfl hg α β).fun_mul (hdφ α)).fun_mul (hdφ β)
  have hVφ_diff : DifferentiableAt ℝ (fun y => V (φ y)) x := hV.comp x hφ_diff
  have hL_diff : DifferentiableAt ℝ (g.scalarLagrangian φ V) x :=
    (hgradSq_diff.const_mul _).fun_sub hVφ_diff
  -- Step 1: Split `∇_α T_{μν}` into the `∂_μ φ ∂_ν φ` part and the `L g_{μν}` part
  have hcov_split : ∀ α μ : Fin n,
      g.covDerivTensor02 (fun y a b => g.scalarFieldStress φ V a b y) α μ ν x =
        g.covDerivTensor02 (fun y a b => partialDeriv a φ y * partialDeriv b φ y) α μ ν x +
        partialDeriv α (g.scalarLagrangian φ V) x * g.val x μ ν := by
    intro α μ
    have hsmul := g.covDerivTensor02_smul_metric hx hg hL_diff α μ ν
    have hfun : (fun y a b => g.val y a b * g.scalarLagrangian φ V y) =
        (fun y a b => g.scalarLagrangian φ V y * g.val y a b) := by
      ext y a b; ring
    have hmul_diff : DifferentiableAt ℝ (fun y => g.val y μ ν * g.scalarLagrangian φ V y) x :=
      (g.differentiableAt_val hx le_rfl hg μ ν).fun_mul hL_diff
    unfold covDerivTensor02 at hsmul ⊢
    unfold scalarFieldStress
    rw [partialDeriv_add α ((hdφ μ).fun_mul (hdφ ν)) hmul_diff]
    have hpd_comm : partialDeriv α (fun y => g.val y μ ν * g.scalarLagrangian φ V y) x =
        partialDeriv α (fun y => g.scalarLagrangian φ V y * g.val y μ ν) x := by
      congr 1; ext y; ring
    rw [hpd_comm]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hch1 :
        ∑ ρ : Fin n, g.christoffel ρ α μ x * (g.val x ρ ν * g.scalarLagrangian φ V x) =
        ∑ ρ : Fin n, g.christoffel ρ α μ x * (g.scalarLagrangian φ V x * g.val x ρ ν) :=
      Finset.sum_congr rfl fun ρ _ => by ring
    have hch2 :
        ∑ ρ : Fin n, g.christoffel ρ α ν x * (g.val x μ ρ * g.scalarLagrangian φ V x) =
        ∑ ρ : Fin n, g.christoffel ρ α ν x * (g.scalarLagrangian φ V x * g.val x μ ρ) :=
      Finset.sum_congr rfl fun ρ _ => by ring
    rw [hch1, hch2]
    linarith
  -- Step 2: Contract the `L g_{μν}` part to get `∂_ν L`
  have hdivL :
      ∑ μ : Fin n, ∑ α : Fin n,
          g.inv x μ α * (partialDeriv α (g.scalarLagrangian φ V) x * g.val x μ ν) =
        partialDeriv ν (g.scalarLagrangian φ V) x := by
    rw [Finset.sum_comm]
    calc
      ∑ α : Fin n, ∑ μ : Fin n,
          g.inv x μ α * (partialDeriv α (g.scalarLagrangian φ V) x * g.val x μ ν)
        = ∑ α : Fin n, (∑ μ : Fin n, g.inv x α μ * g.val x μ ν) *
            partialDeriv α (g.scalarLagrangian φ V) x := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ _ => by rw [g.inv_symm_apply hx μ α]; ring
      _ = ∑ α : Fin n, (if α = ν then (1 : ℝ) else 0) *
            partialDeriv α (g.scalarLagrangian φ V) x := by
          refine Finset.sum_congr rfl fun α _ => by rw [g.sum_inv_mul hx α ν]
      _ = partialDeriv ν (g.scalarLagrangian φ V) x := by simp
  -- Step 3: Compute `∂_ν L` using Leibniz, `partialDeriv_inv_eq_christoffel`, and Schwarz
  have hpd_gradSq :
      partialDeriv ν (g.gradSq φ) x =
        2 * (∑ μ : Fin n, ∑ α : Fin n,
          g.inv x μ α * partialDeriv μ φ x *
            (partialDeriv α (partialDeriv ν φ) x -
              ∑ lam : Fin n, g.christoffel lam α ν x * partialDeriv lam φ x)) := by
    unfold gradSq
    rw [partialDeriv_sum Finset.univ ν (fun ρ _ => DifferentiableAt.fun_sum fun σ _ =>
      ((g.differentiableAt_inv hx le_rfl hg ρ σ).fun_mul (hdφ ρ)).fun_mul (hdφ σ))]
    have hstep :
        ∑ ρ : Fin n, partialDeriv ν (fun y => ∑ σ : Fin n,
            g.inv y ρ σ * partialDeriv ρ φ y * partialDeriv σ φ y) x =
          (∑ ρ : Fin n, ∑ σ : Fin n,
            partialDeriv ν (fun y => g.inv y ρ σ) x * partialDeriv ρ φ x * partialDeriv σ φ x) +
          (∑ ρ : Fin n, ∑ σ : Fin n,
            g.inv x ρ σ * partialDeriv ν (partialDeriv ρ φ) x * partialDeriv σ φ x) +
          (∑ ρ : Fin n, ∑ σ : Fin n,
            g.inv x ρ σ * partialDeriv ρ φ x * partialDeriv ν (partialDeriv σ φ) x) := by
      have hterm : ∀ ρ : Fin n,
          partialDeriv ν (fun y => ∑ σ : Fin n,
              g.inv y ρ σ * partialDeriv ρ φ y * partialDeriv σ φ y) x =
            ∑ σ : Fin n, (
              partialDeriv ν (fun y => g.inv y ρ σ) x * partialDeriv ρ φ x * partialDeriv σ φ x +
              g.inv x ρ σ * partialDeriv ν (partialDeriv ρ φ) x * partialDeriv σ φ x +
              g.inv x ρ σ * partialDeriv ρ φ x * partialDeriv ν (partialDeriv σ φ) x) := by
        intro ρ
        rw [partialDeriv_sum Finset.univ ν (fun σ _ =>
          ((g.differentiableAt_inv hx le_rfl hg ρ σ).fun_mul (hdφ ρ)).fun_mul (hdφ σ))]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [partialDeriv_mul ν ((g.differentiableAt_inv hx le_rfl hg ρ σ).fun_mul (hdφ ρ)) (hdφ σ),
            partialDeriv_mul ν (g.differentiableAt_inv hx le_rfl hg ρ σ) (hdφ ρ)]
        ring
      simp_rw [hterm, Finset.sum_add_distrib]
    rw [hstep]
    have hhess1 :
        ∑ ρ : Fin n, ∑ σ : Fin n,
            g.inv x ρ σ * partialDeriv ν (partialDeriv ρ φ) x * partialDeriv σ φ x =
          ∑ μ : Fin n, ∑ α : Fin n,
            g.inv x μ α * partialDeriv μ φ x * partialDeriv α (partialDeriv ν φ) x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ => ?_
      rw [g.inv_symm_apply hx α μ, partialDeriv_comm ν α g.isOpen_domain hx hφ]
      ring
    have hhess2 :
        ∑ ρ : Fin n, ∑ σ : Fin n,
            g.inv x ρ σ * partialDeriv ρ φ x * partialDeriv ν (partialDeriv σ φ) x =
          ∑ μ : Fin n, ∑ α : Fin n,
            g.inv x μ α * partialDeriv μ φ x * partialDeriv α (partialDeriv ν φ) x := by
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ => ?_
      rw [partialDeriv_comm ν α g.isOpen_domain hx hφ]
    have hdinv :
        ∑ ρ : Fin n, ∑ σ : Fin n,
            partialDeriv ν (fun y => g.inv y ρ σ) x * partialDeriv ρ φ x * partialDeriv σ φ x =
          - 2 * ∑ μ : Fin n, ∑ α : Fin n,
            g.inv x μ α * partialDeriv μ φ x *
              ∑ lam : Fin n, g.christoffel lam α ν x * partialDeriv lam φ x := by
      have hsplit : ∀ ρ σ : Fin n,
          partialDeriv ν (fun y => g.inv y ρ σ) x * partialDeriv ρ φ x * partialDeriv σ φ x =
            - (∑ τ : Fin n, g.christoffel ρ ν τ x * g.inv x τ σ *
                partialDeriv ρ φ x * partialDeriv σ φ x) -
              (∑ τ : Fin n, g.christoffel σ ν τ x * g.inv x ρ τ *
                partialDeriv ρ φ x * partialDeriv σ φ x) := by
        intro ρ σ
        rw [g.partialDeriv_inv_eq_christoffel hx hg ν ρ σ]
        simp_rw [sub_mul, neg_mul, Finset.sum_mul]
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      have hpart1 :
          ∑ ρ : Fin n, ∑ σ : Fin n, ∑ τ : Fin n,
              g.christoffel ρ ν τ x * g.inv x τ σ * partialDeriv ρ φ x * partialDeriv σ φ x =
          ∑ μ : Fin n, ∑ α : Fin n,
              g.inv x μ α * partialDeriv μ φ x *
                ∑ lam : Fin n, g.christoffel lam α ν x * partialDeriv lam φ x := by
        calc
          ∑ ρ : Fin n, ∑ σ : Fin n, ∑ τ : Fin n,
              g.christoffel ρ ν τ x * g.inv x τ σ * partialDeriv ρ φ x * partialDeriv σ φ x
            = ∑ σ : Fin n, ∑ ρ : Fin n, ∑ τ : Fin n,
                g.christoffel ρ ν τ x * g.inv x τ σ * partialDeriv ρ φ x * partialDeriv σ φ x :=
              Finset.sum_comm
          _ = ∑ σ : Fin n, ∑ τ : Fin n, ∑ ρ : Fin n,
                g.inv x σ τ * partialDeriv σ φ x *
                  (g.christoffel ρ τ ν x * partialDeriv ρ φ x) := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun ρ _ => ?_
              rw [g.inv_symm_apply hx τ σ, g.christoffel_symm hx ρ ν τ]
              ring
          _ = ∑ μ : Fin n, ∑ α : Fin n,
                g.inv x μ α * partialDeriv μ φ x *
                  ∑ lam : Fin n, g.christoffel lam α ν x * partialDeriv lam φ x := by
              refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ =>
                (Finset.mul_sum ..).symm
      have hpart2 :
          ∑ ρ : Fin n, ∑ σ : Fin n, ∑ τ : Fin n,
              g.christoffel σ ν τ x * g.inv x ρ τ * partialDeriv ρ φ x * partialDeriv σ φ x =
          ∑ μ : Fin n, ∑ α : Fin n,
              g.inv x μ α * partialDeriv μ φ x *
                ∑ lam : Fin n, g.christoffel lam α ν x * partialDeriv lam φ x := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [g.christoffel_symm hx σ ν τ]
        ring
      rw [hpart1, hpart2]
      ring
    rw [hhess1, hhess2, hdinv]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  have hpdL :
      partialDeriv ν (g.scalarLagrangian φ V) x =
        - (∑ μ : Fin n, ∑ α : Fin n,
          g.inv x μ α * partialDeriv μ φ x *
            (partialDeriv α (partialDeriv ν φ) x -
              ∑ lam : Fin n, g.christoffel lam α ν x * partialDeriv lam φ x)) -
        deriv V (φ x) * partialDeriv ν φ x := by
    unfold scalarLagrangian
    rw [partialDeriv_sub ν (hgradSq_diff.const_mul _) hVφ_diff,
        partialDeriv_const_mul ν _ hgradSq_diff,
        hpd_gradSq, partialDeriv_comp_scalar ν hφ_diff hV]
    ring
  -- Step 4: Contract the `∂_μ φ ∂_ν φ` part
  have hdivGrad :
      ∑ μ : Fin n, ∑ α : Fin n,
          g.inv x μ α *
            g.covDerivTensor02 (fun y a b => partialDeriv a φ y * partialDeriv b φ y) α μ ν x =
        g.dAlembertian φ x * partialDeriv ν φ x +
        ∑ μ : Fin n, ∑ α : Fin n,
          g.inv x μ α * partialDeriv μ φ x *
            (partialDeriv α (partialDeriv ν φ) x -
              ∑ lam : Fin n, g.christoffel lam α ν x * partialDeriv lam φ x) := by
    have hcov_grad : ∀ α μ : Fin n,
        g.covDerivTensor02 (fun y a b => partialDeriv a φ y * partialDeriv b φ y) α μ ν x =
          (partialDeriv α (partialDeriv μ φ) x -
            ∑ lam : Fin n, g.christoffel lam α μ x * partialDeriv lam φ x) * partialDeriv ν φ x +
          partialDeriv μ φ x *
            (partialDeriv α (partialDeriv ν φ) x -
              ∑ lam : Fin n, g.christoffel lam α ν x * partialDeriv lam φ x) := by
      intro α μ
      unfold covDerivTensor02
      rw [partialDeriv_mul α (hdφ μ) (hdφ ν)]
      have h1 : ∑ ρ : Fin n, g.christoffel ρ α μ x * (partialDeriv ρ φ x * partialDeriv ν φ x) =
          (∑ ρ : Fin n, g.christoffel ρ α μ x * partialDeriv ρ φ x) * partialDeriv ν φ x := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ρ _ => by ring
      have h2 : ∑ ρ : Fin n, g.christoffel ρ α ν x * (partialDeriv μ φ x * partialDeriv ρ φ x) =
          partialDeriv μ φ x * ∑ ρ : Fin n, g.christoffel ρ α ν x * partialDeriv ρ φ x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ => by ring
      rw [h1, h2]
      ring
    simp_rw [hcov_grad, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      unfold dAlembertian
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => by rw [g.inv_symm_apply hx μ α]; ring
    · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ => by ring
  -- Step 5: Combine everything
  unfold divTensor02
  simp_rw [hcov_split, mul_add, Finset.sum_add_distrib]
  rw [hdivGrad, hdivL, hpdL]
  ring

end MetricField

/-! ### 6. Homogeneous scalar field on a Lorentzian `LapseMetric m (-1)` -/

/-- Homogeneous scalar field energy density:
`ρ(t) = f'(t)² / (2 N(t)²) + V(f(t))`. -/
noncomputable def homogeneousScalarRho (f : ℝ → ℝ) (V : ℝ → ℝ) (N : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv f t ^ 2 / (2 * N t ^ 2) + V (f t)

/-- Homogeneous scalar field pressure:
`p(t) = f'(t)² / (2 N(t)²) - V(f(t))`. -/
noncomputable def homogeneousScalarPressure (f : ℝ → ℝ) (V : ℝ → ℝ) (N : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv f t ^ 2 / (2 * N t ^ 2) - V (f t)

namespace LapseMetric

variable {m : ℕ} (lm : LapseMetric m (-1))

/-- The comoving unit timelike vector field `u = (1 / N) ∂_0` on a Lorentzian
`LapseMetric m (-1)`. -/
noncomputable def comovingUnit (x : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cases (1 / lm.N x) (fun _ => 0)

/-- The comoving vector field `lm.comovingUnit` is unit timelike on `lm.domain`. -/
theorem comovingUnit_isUnitTimelike {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) :
    lm.toMetricField.IsUnitTimelike lm.comovingUnit x := by
  have hN : lm.N x ≠ 0 := lm.N_ne_zero hx
  unfold MetricField.IsUnitTimelike comovingUnit
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, mul_zero, Finset.sum_const_zero, add_zero,
    toMetricField_val_00]
  field_simp [hN]

/-- Lowered `0`-component of `comovingUnit`: `u_0 = -N`. -/
theorem lowerVec_comovingUnit_zero {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain) :
    lm.toMetricField.lowerVec lm.comovingUnit 0 x = -lm.N x := by
  have hN : lm.N x ≠ 0 := lm.N_ne_zero hx
  unfold MetricField.lowerVec comovingUnit
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, mul_zero, Finset.sum_const_zero, add_zero,
    toMetricField_val_00]
  field_simp [hN]

/-- Lowered spatial components of `comovingUnit`: `u_{i+1} = 0`. -/
theorem lowerVec_comovingUnit_succ (x : Fin (m + 1) → ℝ) (i : Fin m) :
    lm.toMetricField.lowerVec lm.comovingUnit i.succ x = 0 := by
  unfold MetricField.lowerVec comovingUnit
  rw [Fin.sum_univ_succ]
  simp [toMetricField_val_i0]

/-- For a homogeneous scalar field `φ(x) = f(x 0)` on a Lorentzian `LapseMetric m (-1)`,
the scalar Lagrangian equals the homogeneous scalar pressure
`f'(x 0)² / (2 N(x)²) - V(f(x 0))`. -/
theorem homogeneousScalar_lagrangian_eq_pressure {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f (x 0)) (V : ℝ → ℝ) :
    lm.toMetricField.scalarLagrangian (fun y => f (y 0)) V x =
      deriv f (x 0) ^ 2 / (2 * lm.N x ^ 2) - V (f (x 0)) := by
  have hpd0 : partialDeriv 0 (fun y : Fin (m + 1) → ℝ => f (y 0)) x = deriv f (x 0) := by
    simpa using partialDeriv_comp_coord (n := m + 1) 0 0 hf
  have hpdi : ∀ i : Fin m, partialDeriv i.succ (fun y : Fin (m + 1) → ℝ => f (y 0)) x = 0 := by
    intro i
    have hne : (0 : Fin (m + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    simpa [hne] using partialDeriv_comp_coord (n := m + 1) i.succ 0 hf
  unfold MetricField.scalarLagrangian MetricField.gradSq
  rw [Fin.sum_univ_succ]
  simp only [hpdi, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Fin.sum_univ_succ]
  simp only [hpdi, mul_zero, Finset.sum_const_zero, add_zero, hpd0,
    lm.toMetricField_inv_00 hx]
  ring

/-- A homogeneous scalar field `φ(x) = f(x 0)` on a Lorentzian `LapseMetric m (-1)` has the
stress-energy tensor of a comoving perfect fluid with energy density
`ρ = f'(t)² / (2 N²) + V(f(t))` and pressure `p = f'(t)² / (2 N²) - V(f(t))`. -/
theorem homogeneousScalar_stress_eq_perfectFluid {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f (x 0)) (V : ℝ → ℝ) (μ ν : Fin (m + 1)) :
    lm.toMetricField.scalarFieldStress (fun y => f (y 0)) V μ ν x =
      lm.toMetricField.perfectFluidStress
        (fun y => deriv f (y 0) ^ 2 / (2 * lm.N y ^ 2) + V (f (y 0)))
        (fun y => deriv f (y 0) ^ 2 / (2 * lm.N y ^ 2) - V (f (y 0)))
        lm.comovingUnit μ ν x := by
  have hN : lm.N x ≠ 0 := lm.N_ne_zero hx
  have hpd0 : partialDeriv 0 (fun y : Fin (m + 1) → ℝ => f (y 0)) x = deriv f (x 0) := by
    simpa using partialDeriv_comp_coord (n := m + 1) 0 0 hf
  have hpdi : ∀ i : Fin m, partialDeriv i.succ (fun y : Fin (m + 1) → ℝ => f (y 0)) x = 0 := by
    intro i
    have hne : (0 : Fin (m + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    simpa [hne] using partialDeriv_comp_coord (n := m + 1) i.succ 0 hf
  unfold MetricField.scalarFieldStress MetricField.perfectFluidStress
  rw [lm.homogeneousScalar_lagrangian_eq_pressure hx hf V]
  refine Fin.cases ?_ (fun i => ?_) μ
  · refine Fin.cases ?_ (fun j => ?_) ν
    · rw [hpd0, lm.lowerVec_comovingUnit_zero hx, toMetricField_val_00]
      field_simp [hN]
      ring
    · rw [hpd0, hpdi j, lm.lowerVec_comovingUnit_zero hx, lm.lowerVec_comovingUnit_succ x j,
          toMetricField_val_0i]
      ring
  · refine Fin.cases ?_ (fun j => ?_) ν
    · rw [hpdi i, hpd0, lm.lowerVec_comovingUnit_succ x i, lm.lowerVec_comovingUnit_zero hx,
          toMetricField_val_i0]
      ring
    · rw [hpdi i, hpdi j, lm.lowerVec_comovingUnit_succ x i, lm.lowerVec_comovingUnit_succ x j,
          toMetricField_val_ij]
      ring

end LapseMetric

end PseudoRiemannian
