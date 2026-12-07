import PseudoRiemannian.Basic.Christoffel

/-!
# Coordinate covariant derivatives of tensor fields

This file defines the Levi-Civita covariant derivative in coordinates for:
* vector fields `(1, 0)` (`covDerivVector`),
* covector fields `(0, 1)` (`covDerivCovector`),
* covariant `(0, 2)` tensor fields (`covDerivTensor02`),
* contravariant `(2, 0)` tensor fields (`covDerivTensor20`),
* `(1, 3)` tensor fields (`covDerivTensor13`, used for the second Bianchi identity),
* `(0, 4)` tensor fields (`covDerivTensor04`),
* and the metric divergence `divTensor02` of a `(0, 2)` tensor (`∇^μ T_{μν} = g^{μα} ∇_α T_{μν}`).

Metric compatibility is restated as `covDerivTensor02_metric` and `covDerivTensor20_inv`.
-/

namespace PseudoRiemannian

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-- Covariant derivative of a `(1, 0)` vector field:
`∇_μ V^ρ = ∂_μ V^ρ + ∑ σ, Γ^ρ_{μσ} V^σ`. -/
noncomputable def covDerivVector (V : (Fin n → ℝ) → Fin n → ℝ) (μ ρ : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  partialDeriv μ (fun y => V y ρ) x +
    ∑ σ : Fin n, g.christoffel ρ μ σ x * V x σ

/-- Covariant derivative of a `(0, 1)` covector field:
`∇_μ ω_ν = ∂_μ ω_ν - ∑ σ, Γ^σ_{μν} ω_σ`. -/
noncomputable def covDerivCovector (ω : (Fin n → ℝ) → Fin n → ℝ) (μ ν : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  partialDeriv μ (fun y => ω y ν) x -
    ∑ σ : Fin n, g.christoffel σ μ ν x * ω x σ

/-- Covariant derivative of a `(0, 2)` tensor field:
`∇_λ T_{μν} = ∂_λ T_{μν} - ∑ ρ, Γ^ρ_{λμ} T_{ρν} - ∑ ρ, Γ^ρ_{λν} T_{μρ}`. -/
noncomputable def covDerivTensor02 (T : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (lam μ ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  partialDeriv lam (fun y => T y μ ν) x -
    ∑ ρ : Fin n, g.christoffel ρ lam μ x * T x ρ ν -
    ∑ ρ : Fin n, g.christoffel ρ lam ν x * T x μ ρ

/-- Covariant derivative of a `(2, 0)` tensor field:
`∇_λ T^{μν} = ∂_λ T^{μν} + ∑ ρ, Γ^μ_{λρ} T^{ρν} + ∑ ρ, Γ^ν_{λρ} T^{μρ}`. -/
noncomputable def covDerivTensor20 (T : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (lam μ ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  partialDeriv lam (fun y => T y μ ν) x +
    ∑ ρ : Fin n, g.christoffel μ lam ρ x * T x ρ ν +
    ∑ ρ : Fin n, g.christoffel ν lam ρ x * T x μ ρ

/-- Covariant derivative of a `(1, 3)` tensor field `T^ρ_{σμν}`:
`∇_λ T^ρ_{σμν} = ∂_λ T^ρ_{σμν} + ∑ τ, Γ^ρ_{λτ} T^τ_{σμν}
  - ∑ τ, Γ^τ_{λσ} T^ρ_{τμν} - ∑ τ, Γ^τ_{λμ} T^ρ_{στν} - ∑ τ, Γ^τ_{λν} T^ρ_{σμτ}`. -/
noncomputable def covDerivTensor13 (T : (Fin n → ℝ) → Fin n → Fin n → Fin n → Fin n → ℝ)
    (lam ρ σ μ ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  partialDeriv lam (fun y => T y ρ σ μ ν) x +
    ∑ τ : Fin n, g.christoffel ρ lam τ x * T x τ σ μ ν -
    ∑ τ : Fin n, g.christoffel τ lam σ x * T x ρ τ μ ν -
    ∑ τ : Fin n, g.christoffel τ lam μ x * T x ρ σ τ ν -
    ∑ τ : Fin n, g.christoffel τ lam ν x * T x ρ σ μ τ

/-- Covariant derivative of a `(0, 4)` tensor field `T_{ασμν}`. -/
noncomputable def covDerivTensor04 (T : (Fin n → ℝ) → Fin n → Fin n → Fin n → Fin n → ℝ)
    (lam α σ μ ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  partialDeriv lam (fun y => T y α σ μ ν) x -
    ∑ τ : Fin n, g.christoffel τ lam α x * T x τ σ μ ν -
    ∑ τ : Fin n, g.christoffel τ lam σ x * T x α τ μ ν -
    ∑ τ : Fin n, g.christoffel τ lam μ x * T x α σ τ ν -
    ∑ τ : Fin n, g.christoffel τ lam ν x * T x α σ μ τ

/-- Covariant divergence of a `(0, 2)` tensor field:
`(∇ · T)_ν = ∇^μ T_{μν} = ∑_{μ,α} g^{μα} ∇_α T_{μν}`. -/
noncomputable def divTensor02 (T : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ μ : Fin n, ∑ α : Fin n, g.inv x μ α * g.covDerivTensor02 T α μ ν x

/-- Metric compatibility in covariant-derivative form: `∇_λ g_{μν} = 0`. -/
theorem covDerivTensor02_metric {x : Fin n → ℝ} (hx : x ∈ g.domain) (lam μ ν : Fin n) :
    g.covDerivTensor02 (fun y a b => g.val y a b) lam μ ν x = 0 :=
  g.metric_compatibility hx lam μ ν

/-- Inverse metric compatibility in covariant-derivative form: `∇_λ g^{αβ} = 0` (`C^1` metric). -/
theorem covDerivTensor20_inv {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (lam α β : Fin n) :
    g.covDerivTensor20 (fun y a b => g.inv y a b) lam α β x = 0 := by
  unfold covDerivTensor20
  rw [g.partialDeriv_inv_eq_christoffel hx hg lam α β]
  ring

/-- Covariant divergence of a scalar multiple of the metric is the gradient of the scalar:
`∇^μ (f g_{μν}) = ∂_ν f` (for differentiable `f`). -/
theorem covDerivTensor02_smul_metric {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1) (hf : DifferentiableAt ℝ f x)
    (lam μ ν : Fin n) :
    g.covDerivTensor02 (fun y a b => f y * g.val y a b) lam μ ν x =
      partialDeriv lam f x * g.val x μ ν := by
  unfold covDerivTensor02
  rw [partialDeriv_mul lam hf (g.differentiableAt_val hx le_rfl hg μ ν)]
  have hmc := g.metric_compatibility hx lam μ ν
  have h1 : ∑ ρ : Fin n, g.christoffel ρ lam μ x * (f x * g.val x ρ ν) =
      f x * ∑ ρ : Fin n, g.christoffel ρ lam μ x * g.val x ρ ν := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => by ring
  have h2 : ∑ ρ : Fin n, g.christoffel ρ lam ν x * (f x * g.val x μ ρ) =
      f x * ∑ ρ : Fin n, g.christoffel ρ lam ν x * g.val x μ ρ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => by ring
  rw [h1, h2]
  have h3 : f x * partialDeriv lam (fun y => g.val y μ ν) x -
      f x * ∑ ρ : Fin n, g.christoffel ρ lam μ x * g.val x ρ ν -
      f x * ∑ ρ : Fin n, g.christoffel ρ lam ν x * g.val x μ ρ =
      f x * (partialDeriv lam (fun y => g.val y μ ν) x -
        ∑ ρ : Fin n, g.christoffel ρ lam μ x * g.val x ρ ν -
        ∑ ρ : Fin n, g.christoffel ρ lam ν x * g.val x μ ρ) := by ring
  rw [hmc, mul_zero] at h3
  linarith

end MetricField

end PseudoRiemannian
