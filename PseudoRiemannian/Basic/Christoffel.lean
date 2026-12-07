import PseudoRiemannian.Basic.MetricField

/-!
# Christoffel symbols and metric compatibility

This file defines the Levi-Civita connection coefficients (Christoffel symbols of the first and
second kinds) for a `MetricField n` in a coordinate chart, following MTW / Wald conventions:

* First kind: `Γ_{σ, μν} = ½ (∂_μ g_{νσ} + ∂_ν g_{μσ} - ∂_σ g_{μν})`
* Second kind: `Γ^ρ_{μν} = ∑ σ, g^{ρσ} Γ_{σ, μν}`

We prove:
* Symmetry (`christoffel_symm`): `Γ^ρ_{μν} = Γ^ρ_{νμ}` (torsion-freeness).
* Smoothness (`contDiffOn_christoffel`): `C^{k+1}` metric implies `C^k` Christoffel symbols.
* Metric compatibility (`metric_compatibility`, `partialDeriv_inv_eq_christoffel`):
  `∇_λ g_{μν} = 0` and `∇_λ g^{αβ} = 0` (requiring only `C^1` regularity).
-/

namespace PseudoRiemannian

open scoped ContDiff

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-- Christoffel symbol of the first kind:
`Γ_{σ, μν}(x) = (1 / 2) * (∂_μ g_{νσ}(x) + ∂_ν g_{μσ}(x) - ∂_σ g_{μν}(x))`. -/
noncomputable def christoffelLower (σ μ ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (partialDeriv μ (fun y => g.val y ν σ) x +
    partialDeriv ν (fun y => g.val y μ σ) x -
    partialDeriv σ (fun y => g.val y μ ν) x)

/-- Christoffel symbol of the second kind (Levi-Civita connection coefficients):
`Γ^ρ_{μν}(x) = ∑ σ, g^{ρσ}(x) Γ_{σ, μν}(x)`. -/
noncomputable def christoffel (ρ μ ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ σ : Fin n, g.inv x ρ σ * g.christoffelLower σ μ ν x

/-- Partial derivative of `g_{μν}` is symmetric in `μ, ν` on `g.domain`. -/
theorem partialDeriv_val_symm {x : Fin n → ℝ} (hx : x ∈ g.domain) (lam μ ν : Fin n) :
    partialDeriv lam (fun y => g.val y μ ν) x = partialDeriv lam (fun y => g.val y ν μ) x :=
  partialDeriv_congr_on lam g.isOpen_domain hx (fun _ hy => g.symm_apply hy μ ν)

/-- Symmetry of the Christoffel symbols of the first kind in the lower two indices:
`Γ_{σ, μν} = Γ_{σ, νμ}`. -/
theorem christoffelLower_symm {x : Fin n → ℝ} (hx : x ∈ g.domain) (σ μ ν : Fin n) :
    g.christoffelLower σ μ ν x = g.christoffelLower σ ν μ x := by
  unfold christoffelLower
  rw [g.partialDeriv_val_symm hx σ μ ν]
  ring

/-- Symmetry of the Christoffel symbols of the second kind (torsion-freeness):
`Γ^ρ_{μν} = Γ^ρ_{νμ}`. -/
theorem christoffel_symm {x : Fin n → ℝ} (hx : x ∈ g.domain) (ρ μ ν : Fin n) :
    g.christoffel ρ μ ν x = g.christoffel ρ ν μ x := by
  unfold christoffel
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [g.christoffelLower_symm hx σ μ ν]

/-- Lowering the upper index of `Γ^ρ_{μν}` recovers `Γ_{σ, μν}`:
`∑ ρ, g_{σρ} Γ^ρ_{μν} = Γ_{σ, μν}`. -/
theorem sum_val_mul_christoffel {x : Fin n → ℝ} (hx : x ∈ g.domain) (σ μ ν : Fin n) :
    ∑ ρ : Fin n, g.val x σ ρ * g.christoffel ρ μ ν x = g.christoffelLower σ μ ν x := by
  unfold christoffel
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    ∑ τ : Fin n, ∑ ρ : Fin n, g.val x σ ρ * (g.inv x ρ τ * g.christoffelLower τ μ ν x)
      = ∑ τ : Fin n, (∑ ρ : Fin n, g.val x σ ρ * g.inv x ρ τ) * g.christoffelLower τ μ ν x := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ρ _ => by ring
    _ = ∑ τ : Fin n, (if σ = τ then (1 : ℝ) else 0) * g.christoffelLower τ μ ν x := by
        refine Finset.sum_congr rfl fun τ _ => by rw [g.sum_mul_inv hx σ τ]
    _ = g.christoffelLower σ μ ν x := by simp

/-- Fundamental identity `Γ_{μ, λν} + Γ_{ν, λμ} = ∂_λ g_{μν}`. -/
theorem christoffelLower_add_swap {x : Fin n → ℝ} (hx : x ∈ g.domain) (lam μ ν : Fin n) :
    g.christoffelLower μ lam ν x + g.christoffelLower ν lam μ x =
      partialDeriv lam (fun y => g.val y μ ν) x := by
  unfold christoffelLower
  rw [g.partialDeriv_val_symm hx lam ν μ, g.partialDeriv_val_symm hx ν lam μ,
      g.partialDeriv_val_symm hx μ lam ν]
  ring

/-- Metric compatibility of the Levi-Civita connection (`∇_λ g_{μν} = 0`):
`∂_λ g_{μν} - ∑ ρ, Γ^ρ_{λμ} g_{ρν} - ∑ ρ, Γ^ρ_{λν} g_{μρ} = 0`. -/
theorem metric_compatibility {x : Fin n → ℝ} (hx : x ∈ g.domain) (lam μ ν : Fin n) :
    partialDeriv lam (fun y => g.val y μ ν) x -
      ∑ ρ : Fin n, g.christoffel ρ lam μ x * g.val x ρ ν -
      ∑ ρ : Fin n, g.christoffel ρ lam ν x * g.val x μ ρ = 0 := by
  have h1 : ∑ ρ : Fin n, g.christoffel ρ lam μ x * g.val x ρ ν =
      g.christoffelLower ν lam μ x := by
    rw [← g.sum_val_mul_christoffel hx ν lam μ]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [g.symm_apply hx ν ρ, mul_comm]
  have h2 : ∑ ρ : Fin n, g.christoffel ρ lam ν x * g.val x μ ρ =
      g.christoffelLower μ lam ν x := by
    rw [← g.sum_val_mul_christoffel hx μ lam ν]
    refine Finset.sum_congr rfl fun ρ _ => by ring
  rw [h1, h2, ← g.christoffelLower_add_swap hx lam μ ν]
  ring

/-- `∂_λ g_{μν}` expressed in terms of Christoffel symbols. -/
theorem partialDeriv_val_eq_christoffel {x : Fin n → ℝ} (hx : x ∈ g.domain) (lam μ ν : Fin n) :
    partialDeriv lam (fun y => g.val y μ ν) x =
      ∑ ρ : Fin n, g.christoffel ρ lam μ x * g.val x ρ ν +
      ∑ ρ : Fin n, g.christoffel ρ lam ν x * g.val x μ ρ := by
  linarith [g.metric_compatibility hx lam μ ν]

/-- Metric compatibility for the inverse metric (`∇_λ g^{αβ} = 0`):
`∂_λ g^{αβ} = - ∑ ρ, Γ^α_{λρ} g^{ρβ} - ∑ ρ, Γ^β_{λρ} g^{αρ}` (requires `C^1` metric). -/
theorem partialDeriv_inv_eq_christoffel {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (hg : g.IsSmooth 1) (lam α β : Fin n) :
    partialDeriv lam (fun y => g.inv y α β) x =
      - ∑ ρ : Fin n, g.christoffel α lam ρ x * g.inv x ρ β -
        ∑ ρ : Fin n, g.christoffel β lam ρ x * g.inv x α ρ := by
  rw [g.partialDeriv_inv hx hg lam α β]
  have hsub :
      ∑ μ : Fin n, ∑ ν : Fin n,
        g.inv x α μ * partialDeriv lam (fun y => g.val y μ ν) x * g.inv x ν β =
      ∑ ρ : Fin n, g.christoffel α lam ρ x * g.inv x ρ β +
      ∑ ρ : Fin n, g.christoffel β lam ρ x * g.inv x α ρ := by
    have hsplit : ∀ μ ν : Fin n,
        g.inv x α μ * partialDeriv lam (fun y => g.val y μ ν) x * g.inv x ν β =
        g.inv x α μ * g.christoffelLower μ lam ν x * g.inv x ν β +
        g.inv x α μ * g.christoffelLower ν lam μ x * g.inv x ν β := by
      intro μ ν
      rw [← g.christoffelLower_add_swap hx lam μ ν]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => ?_
      unfold christoffel
      rw [Finset.sum_mul]
    · refine Finset.sum_congr rfl fun μ _ => ?_
      unfold christoffel
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [g.inv_symm_apply hx ν β]
      ring
  linarith

/-- If `g` is `C^{k+1}` on `g.domain`, then `Γ_{σ, μν}` is `C^k` on `g.domain`. -/
theorem contDiffOn_christoffelLower {k : WithTop ℕ∞} (hg : g.IsSmooth (k + 1))
    (σ μ ν : Fin n) :
    ContDiffOn ℝ k (g.christoffelLower σ μ ν) g.domain := by
  unfold christoffelLower
  refine contDiffOn_const.mul ?_
  exact ((contDiffOn_partialDeriv μ g.isOpen_domain (hg ν σ)).add
    (contDiffOn_partialDeriv ν g.isOpen_domain (hg μ σ))).sub
    (contDiffOn_partialDeriv σ g.isOpen_domain (hg μ ν))

/-- If `g` is `C^{k+1}` on `g.domain`, then `Γ^ρ_{μν}` is `C^k` on `g.domain`. -/
theorem contDiffOn_christoffel {k : WithTop ℕ∞} (hg : g.IsSmooth (k + 1))
    (ρ μ ν : Fin n) :
    ContDiffOn ℝ k (g.christoffel ρ μ ν) g.domain := by
  unfold christoffel
  refine ContDiffOn.sum fun σ _ => ?_
  have hg_k : g.IsSmooth k := fun a b => (hg a b).of_le le_self_add
  exact (g.contDiffOn_inv hg_k ρ σ).mul (g.contDiffOn_christoffelLower hg σ μ ν)

/-- If `g` is `C^2` on `g.domain`, then `Γ^ρ_{μν}` is differentiable at every `x ∈ g.domain`. -/
theorem differentiableAt_christoffel {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (hg : g.IsSmooth 2) (ρ μ ν : Fin n) :
    DifferentiableAt ℝ (g.christoffel ρ μ ν) x := by
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  have h1 : ContDiffOn ℝ 1 (g.christoffel ρ μ ν) g.domain :=
    g.contDiffOn_christoffel (k := 1) (h11.symm ▸ hg) ρ μ ν
  exact differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl h1

end MetricField

end PseudoRiemannian
