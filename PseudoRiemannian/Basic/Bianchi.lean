import PseudoRiemannian.Basic.CurvatureDefs

/-!
# First and second Bianchi identities

This file proves the algebraic (first) and differential (second) Bianchi identities for the
Riemann curvature tensor of a `MetricField n` in a coordinate chart:

* `first_bianchi`: `R^ρ_{σμν} + R^ρ_{μνσ} + R^ρ_{νσμ} = 0` (holds for any `x ∈ g.domain`).
* `first_bianchi_lower`: `R_{ασμν} + R_{αμνσ} + R_{ανσμ} = 0` (holds for any `x ∈ g.domain`).
* `covDerivTensor04_riemannLower`: `∇_λ R_{ασμν} = ∑ ρ, g_{αρ} ∇_λ R^ρ_{σμν}` (`C^3` metric).
* `second_bianchi`: `∇_λ R^ρ_{σμν} + ∇_μ R^ρ_{σνλ} + ∇_ν R^ρ_{σλμ} = 0` (`C^3` metric).
* `second_bianchi_lower`: `∇_λ R_{ασμν} + ∇_μ R_{ασνλ} + ∇_ν R_{ασλμ} = 0` (`C^3` metric).
-/

namespace PseudoRiemannian

open scoped ContDiff

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-- Partial derivatives of the Christoffel symbols are symmetric in the lower two indices
on `g.domain`: `∂_α Γ^ρ_{μν} = ∂_α Γ^ρ_{νμ}`. -/
theorem partialDeriv_christoffel_symm {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (α ρ μ ν : Fin n) :
    partialDeriv α (g.christoffel ρ μ ν) x = partialDeriv α (g.christoffel ρ ν μ) x :=
  partialDeriv_congr_on α g.isOpen_domain hx (fun _ hy => g.christoffel_symm hy ρ μ ν)

/-- Algebraic (first) Bianchi identity for the `(1, 3)` Riemann curvature tensor:
`R^ρ_{σμν} + R^ρ_{μνσ} + R^ρ_{νσμ} = 0` at every `x ∈ g.domain`. -/
theorem first_bianchi {x : Fin n → ℝ} (hx : x ∈ g.domain) (ρ σ μ ν : Fin n) :
    g.riemann ρ σ μ ν x + g.riemann ρ μ ν σ x + g.riemann ρ ν σ μ x = 0 := by
  unfold riemann
  have h1 := g.partialDeriv_christoffel_symm hx μ ρ ν σ
  have h2 := g.partialDeriv_christoffel_symm hx ν ρ μ σ
  have h3 := g.partialDeriv_christoffel_symm hx σ ρ ν μ
  have hq :
      (∑ lam : Fin n, g.christoffel ρ μ lam x * g.christoffel lam ν σ x) -
      (∑ lam : Fin n, g.christoffel ρ ν lam x * g.christoffel lam μ σ x) +
      ((∑ lam : Fin n, g.christoffel ρ ν lam x * g.christoffel lam σ μ x) -
       (∑ lam : Fin n, g.christoffel ρ σ lam x * g.christoffel lam ν μ x)) +
      ((∑ lam : Fin n, g.christoffel ρ σ lam x * g.christoffel lam μ ν x) -
       (∑ lam : Fin n, g.christoffel ρ μ lam x * g.christoffel lam σ ν x)) = 0 := by
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun lam _ => ?_
    rw [g.christoffel_symm hx lam ν σ, g.christoffel_symm hx lam σ μ,
        g.christoffel_symm hx lam ν μ]
    ring
  linarith

/-- Algebraic (first) Bianchi identity for the `(0, 4)` lowered Riemann curvature tensor:
`R_{ασμν} + R_{αμνσ} + R_{ανσμ} = 0` at every `x ∈ g.domain`. -/
theorem first_bianchi_lower {x : Fin n → ℝ} (hx : x ∈ g.domain) (α σ μ ν : Fin n) :
    g.riemannLower α σ μ ν x + g.riemannLower α μ ν σ x + g.riemannLower α ν σ μ x = 0 := by
  unfold riemannLower
  simp_rw [← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_eq_zero fun ρ _ => ?_
  rw [g.first_bianchi hx ρ σ μ ν, mul_zero]

/-- Expansion of `∂_λ R^ρ_{σμν}` for a `C^3` metric. -/
private theorem partialDeriv_riemann {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 3)
    (lam ρ σ μ ν : Fin n) :
    partialDeriv lam (g.riemann ρ σ μ ν) x =
      partialDeriv lam (partialDeriv μ (g.christoffel ρ ν σ)) x -
      partialDeriv lam (partialDeriv ν (g.christoffel ρ μ σ)) x +
      ∑ τ : Fin n, (partialDeriv lam (g.christoffel ρ μ τ) x * g.christoffel τ ν σ x +
        g.christoffel ρ μ τ x * partialDeriv lam (g.christoffel τ ν σ) x) -
      ∑ τ : Fin n, (partialDeriv lam (g.christoffel ρ ν τ) x * g.christoffel τ μ σ x +
        g.christoffel ρ ν τ x * partialDeriv lam (g.christoffel τ μ σ) x) := by
  have h21 : (2 + 1 : WithTop ℕ∞) = 3 := by norm_num
  have hC2 : ∀ a b c : Fin n, ContDiffOn ℝ 2 (g.christoffel a b c) g.domain :=
    fun a b c => g.contDiffOn_christoffel (k := 2) (h21.symm ▸ hg) a b c
  have hdiffG : ∀ a b c : Fin n, DifferentiableAt ℝ (g.christoffel a b c) x :=
    fun a b c => differentiableAt_of_contDiffOn g.isOpen_domain hx (by norm_num) (hC2 a b c)
  have hdiffDG : ∀ p a b c : Fin n, DifferentiableAt ℝ (partialDeriv p (g.christoffel a b c)) x :=
    fun p a b c => differentiableAt_partialDeriv p g.isOpen_domain hx le_rfl (hC2 a b c)
  have hdiffSum1 : DifferentiableAt ℝ
      (fun y => ∑ τ : Fin n, g.christoffel ρ μ τ y * g.christoffel τ ν σ y) x :=
    DifferentiableAt.fun_sum fun τ _ => (hdiffG ρ μ τ).fun_mul (hdiffG τ ν σ)
  have hdiffSum2 : DifferentiableAt ℝ
      (fun y => ∑ τ : Fin n, g.christoffel ρ ν τ y * g.christoffel τ μ σ y) x :=
    DifferentiableAt.fun_sum fun τ _ => (hdiffG ρ ν τ).fun_mul (hdiffG τ μ σ)
  unfold riemann
  rw [partialDeriv_sub lam (((hdiffDG μ ρ ν σ).fun_sub (hdiffDG ν ρ μ σ)).fun_add hdiffSum1) hdiffSum2,
      partialDeriv_add lam ((hdiffDG μ ρ ν σ).fun_sub (hdiffDG ν ρ μ σ)) hdiffSum1,
      partialDeriv_sub lam (hdiffDG μ ρ ν σ) (hdiffDG ν ρ μ σ),
      partialDeriv_sum Finset.univ lam (fun τ _ => (hdiffG ρ μ τ).fun_mul (hdiffG τ ν σ)),
      partialDeriv_sum Finset.univ lam (fun τ _ => (hdiffG ρ ν τ).fun_mul (hdiffG τ μ σ))]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun τ _ => partialDeriv_mul lam (hdiffG ρ μ τ) (hdiffG τ ν σ)
  · refine Finset.sum_congr rfl fun τ _ => partialDeriv_mul lam (hdiffG ρ ν τ) (hdiffG τ μ σ)

/-- Reduced cyclic summand for the second Bianchi identity, after cancelling the last two
Christoffel contractions. -/
private noncomputable def bianchiCore (ρ σ lam μ ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  partialDeriv lam (g.riemann ρ σ μ ν) x +
    ∑ τ : Fin n, g.christoffel ρ lam τ x * g.riemann τ σ μ ν x -
    ∑ τ : Fin n, g.christoffel τ lam σ x * g.riemann ρ τ μ ν x

/-- Decomposition of `bianchiCore` into `∂∂Γ`, `Γ · ∂Γ`, and `Γ · Γ · Γ` pieces. -/
private theorem bianchiCore_eq {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 3)
    (ρ σ lam μ ν : Fin n) :
    g.bianchiCore ρ σ lam μ ν x =
      (partialDeriv lam (partialDeriv μ (g.christoffel ρ ν σ)) x -
       partialDeriv lam (partialDeriv ν (g.christoffel ρ μ σ)) x) +
      (∑ τ : Fin n, (
        partialDeriv lam (g.christoffel ρ μ τ) x * g.christoffel τ ν σ x +
        g.christoffel ρ μ τ x * partialDeriv lam (g.christoffel τ ν σ) x -
        partialDeriv lam (g.christoffel ρ ν τ) x * g.christoffel τ μ σ x -
        g.christoffel ρ ν τ x * partialDeriv lam (g.christoffel τ μ σ) x +
        g.christoffel ρ lam τ x * partialDeriv μ (g.christoffel τ ν σ) x -
        g.christoffel ρ lam τ x * partialDeriv ν (g.christoffel τ μ σ) x -
        g.christoffel τ lam σ x * partialDeriv μ (g.christoffel ρ ν τ) x +
        g.christoffel τ lam σ x * partialDeriv ν (g.christoffel ρ μ τ) x)) +
      (∑ τ : Fin n, ∑ η : Fin n, (
        g.christoffel ρ lam τ x * g.christoffel τ μ η x * g.christoffel η ν σ x -
        g.christoffel ρ lam τ x * g.christoffel τ ν η x * g.christoffel η μ σ x -
        g.christoffel ρ μ τ x * g.christoffel τ ν η x * g.christoffel η lam σ x +
        g.christoffel ρ ν τ x * g.christoffel τ μ η x * g.christoffel η lam σ x)) := by
  unfold bianchiCore
  rw [g.partialDeriv_riemann hx hg lam ρ σ μ ν]
  have h1 :
      ∑ τ : Fin n, g.christoffel ρ lam τ x * g.riemann τ σ μ ν x =
        (∑ τ : Fin n, (g.christoffel ρ lam τ x * partialDeriv μ (g.christoffel τ ν σ) x -
          g.christoffel ρ lam τ x * partialDeriv ν (g.christoffel τ μ σ) x)) +
        (∑ τ : Fin n, ∑ η : Fin n,
          (g.christoffel ρ lam τ x * g.christoffel τ μ η x * g.christoffel η ν σ x -
           g.christoffel ρ lam τ x * g.christoffel τ ν η x * g.christoffel η μ σ x)) := by
    unfold riemann
    simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hmul : ∀ a b c : Fin n,
        ∑ τ : Fin n, ∑ η : Fin n,
          g.christoffel ρ lam τ x * (g.christoffel τ a η x * g.christoffel η b c x) =
        ∑ τ : Fin n, ∑ η : Fin n,
          g.christoffel ρ lam τ x * g.christoffel τ a η x * g.christoffel η b c x := by
      intro a b c
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun η _ => by ring
    rw [hmul μ ν σ, hmul ν μ σ]
    ring
  have h2 :
      ∑ τ : Fin n, g.christoffel τ lam σ x * g.riemann ρ τ μ ν x =
        (∑ τ : Fin n, (g.christoffel τ lam σ x * partialDeriv μ (g.christoffel ρ ν τ) x -
          g.christoffel τ lam σ x * partialDeriv ν (g.christoffel ρ μ τ) x)) +
        (∑ τ : Fin n, ∑ η : Fin n,
          (g.christoffel ρ μ τ x * g.christoffel τ ν η x * g.christoffel η lam σ x -
           g.christoffel ρ ν τ x * g.christoffel τ μ η x * g.christoffel η lam σ x)) := by
    unfold riemann
    simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hswap : ∀ a b : Fin n,
        ∑ τ : Fin n, ∑ η : Fin n,
          g.christoffel τ lam σ x * (g.christoffel ρ a η x * g.christoffel η b τ x) =
        ∑ τ : Fin n, ∑ η : Fin n,
          g.christoffel ρ a τ x * g.christoffel τ b η x * g.christoffel η lam σ x := by
      intro a b
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun η _ => by ring
    rw [hswap μ ν, hswap ν μ]
    ring
  rw [h1, h2]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- Differential (second) Bianchi identity for the `(1, 3)` Riemann curvature tensor:
`∇_λ R^ρ_{σμν} + ∇_μ R^ρ_{σνλ} + ∇_ν R^ρ_{σλμ} = 0` for a `C^3` metric on `g.domain`. -/
theorem second_bianchi {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 3)
    (lam ρ σ μ ν : Fin n) :
    g.covDerivTensor13 (fun y a b c d => g.riemann a b c d y) lam ρ σ μ ν x +
    g.covDerivTensor13 (fun y a b c d => g.riemann a b c d y) μ ρ σ ν lam x +
    g.covDerivTensor13 (fun y a b c d => g.riemann a b c d y) ν ρ σ lam μ x = 0 := by
  have htail : ∀ a b c : Fin n,
      (∑ τ : Fin n, g.christoffel τ a b x * g.riemann ρ σ τ c x) +
      (∑ τ : Fin n, g.christoffel τ b a x * g.riemann ρ σ c τ x) = 0 := by
    intro a b c
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [g.christoffel_symm hx τ b a, g.riemann_antisymm_last ρ σ c τ x]
    ring
  have hreduce :
      g.covDerivTensor13 (fun y a b c d => g.riemann a b c d y) lam ρ σ μ ν x +
      g.covDerivTensor13 (fun y a b c d => g.riemann a b c d y) μ ρ σ ν lam x +
      g.covDerivTensor13 (fun y a b c d => g.riemann a b c d y) ν ρ σ lam μ x =
      g.bianchiCore ρ σ lam μ ν x +
      g.bianchiCore ρ σ μ ν lam x +
      g.bianchiCore ρ σ ν lam μ x := by
    unfold covDerivTensor13 bianchiCore
    have ht1 := htail lam μ ν
    have ht2 := htail μ ν lam
    have ht3 := htail ν lam μ
    linarith
  rw [hreduce, g.bianchiCore_eq hx hg ρ σ lam μ ν, g.bianchiCore_eq hx hg ρ σ μ ν lam,
      g.bianchiCore_eq hx hg ρ σ ν lam μ]
  have h21 : (2 + 1 : WithTop ℕ∞) = 3 := by norm_num
  have hC2 : ∀ a b c : Fin n, ContDiffOn ℝ 2 (g.christoffel a b c) g.domain :=
    fun a b c => g.contDiffOn_christoffel (k := 2) (h21.symm ▸ hg) a b c
  have hcomm1 := partialDeriv_comm lam μ g.isOpen_domain hx (hC2 ρ ν σ)
  have hcomm2 := partialDeriv_comm μ ν g.isOpen_domain hx (hC2 ρ lam σ)
  have hcomm3 := partialDeriv_comm ν lam g.isOpen_domain hx (hC2 ρ μ σ)
  have hdd :
      (partialDeriv lam (partialDeriv μ (g.christoffel ρ ν σ)) x -
       partialDeriv lam (partialDeriv ν (g.christoffel ρ μ σ)) x) +
      (partialDeriv μ (partialDeriv ν (g.christoffel ρ lam σ)) x -
       partialDeriv μ (partialDeriv lam (g.christoffel ρ ν σ)) x) +
      (partialDeriv ν (partialDeriv lam (g.christoffel ρ μ σ)) x -
       partialDeriv ν (partialDeriv μ (g.christoffel ρ lam σ)) x) = 0 := by
    linarith
  have hd1 :
      (∑ τ : Fin n, (
        partialDeriv lam (g.christoffel ρ μ τ) x * g.christoffel τ ν σ x +
        g.christoffel ρ μ τ x * partialDeriv lam (g.christoffel τ ν σ) x -
        partialDeriv lam (g.christoffel ρ ν τ) x * g.christoffel τ μ σ x -
        g.christoffel ρ ν τ x * partialDeriv lam (g.christoffel τ μ σ) x +
        g.christoffel ρ lam τ x * partialDeriv μ (g.christoffel τ ν σ) x -
        g.christoffel ρ lam τ x * partialDeriv ν (g.christoffel τ μ σ) x -
        g.christoffel τ lam σ x * partialDeriv μ (g.christoffel ρ ν τ) x +
        g.christoffel τ lam σ x * partialDeriv ν (g.christoffel ρ μ τ) x)) +
      (∑ τ : Fin n, (
        partialDeriv μ (g.christoffel ρ ν τ) x * g.christoffel τ lam σ x +
        g.christoffel ρ ν τ x * partialDeriv μ (g.christoffel τ lam σ) x -
        partialDeriv μ (g.christoffel ρ lam τ) x * g.christoffel τ ν σ x -
        g.christoffel ρ lam τ x * partialDeriv μ (g.christoffel τ ν σ) x +
        g.christoffel ρ μ τ x * partialDeriv ν (g.christoffel τ lam σ) x -
        g.christoffel ρ μ τ x * partialDeriv lam (g.christoffel τ ν σ) x -
        g.christoffel τ μ σ x * partialDeriv ν (g.christoffel ρ lam τ) x +
        g.christoffel τ μ σ x * partialDeriv lam (g.christoffel ρ ν τ) x)) +
      (∑ τ : Fin n, (
        partialDeriv ν (g.christoffel ρ lam τ) x * g.christoffel τ μ σ x +
        g.christoffel ρ lam τ x * partialDeriv ν (g.christoffel τ μ σ) x -
        partialDeriv ν (g.christoffel ρ μ τ) x * g.christoffel τ lam σ x -
        g.christoffel ρ μ τ x * partialDeriv ν (g.christoffel τ lam σ) x +
        g.christoffel ρ ν τ x * partialDeriv lam (g.christoffel τ μ σ) x -
        g.christoffel ρ ν τ x * partialDeriv μ (g.christoffel τ lam σ) x -
        g.christoffel τ ν σ x * partialDeriv lam (g.christoffel ρ μ τ) x +
        g.christoffel τ ν σ x * partialDeriv μ (g.christoffel ρ lam τ) x)) = 0 := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun τ _ => by ring
  have hcubic :
      (∑ τ : Fin n, ∑ η : Fin n, (
        g.christoffel ρ lam τ x * g.christoffel τ μ η x * g.christoffel η ν σ x -
        g.christoffel ρ lam τ x * g.christoffel τ ν η x * g.christoffel η μ σ x -
        g.christoffel ρ μ τ x * g.christoffel τ ν η x * g.christoffel η lam σ x +
        g.christoffel ρ ν τ x * g.christoffel τ μ η x * g.christoffel η lam σ x)) +
      (∑ τ : Fin n, ∑ η : Fin n, (
        g.christoffel ρ μ τ x * g.christoffel τ ν η x * g.christoffel η lam σ x -
        g.christoffel ρ μ τ x * g.christoffel τ lam η x * g.christoffel η ν σ x -
        g.christoffel ρ ν τ x * g.christoffel τ lam η x * g.christoffel η μ σ x +
        g.christoffel ρ lam τ x * g.christoffel τ ν η x * g.christoffel η μ σ x)) +
      (∑ τ : Fin n, ∑ η : Fin n, (
        g.christoffel ρ ν τ x * g.christoffel τ lam η x * g.christoffel η μ σ x -
        g.christoffel ρ ν τ x * g.christoffel τ μ η x * g.christoffel η lam σ x -
        g.christoffel ρ lam τ x * g.christoffel τ μ η x * g.christoffel η ν σ x +
        g.christoffel ρ μ τ x * g.christoffel τ lam η x * g.christoffel η ν σ x)) = 0 := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun η _ => by ring
  linarith

/-- Metric compatibility commutes index lowering with the covariant derivative of the Riemann
tensor: `∇_λ R_{ασμν} = ∑ ρ, g_{αρ} ∇_λ R^ρ_{σμν}` (`C^3` metric). -/
theorem covDerivTensor04_riemannLower {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 3)
    (lam α σ μ ν : Fin n) :
    g.covDerivTensor04 (fun y a b c d => g.riemannLower a b c d y) lam α σ μ ν x =
      ∑ ρ : Fin n, g.val x α ρ *
        g.covDerivTensor13 (fun y a b c d => g.riemann a b c d y) lam ρ σ μ ν x := by
  have hg1 : g.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have h12 : (1 + 2 : WithTop ℕ∞) = 3 := by norm_num
  have hdiffR : ∀ a b c d : Fin n, DifferentiableAt ℝ (g.riemann a b c d) x :=
    fun a b c d => differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl
      (g.contDiffOn_riemann (k := 1) (h12.symm ▸ hg) a b c d)
  have hpd :
      partialDeriv lam (fun y => g.riemannLower α σ μ ν y) x =
        ∑ ρ : Fin n, (partialDeriv lam (fun y => g.val y α ρ) x * g.riemann ρ σ μ ν x +
          g.val x α ρ * partialDeriv lam (g.riemann ρ σ μ ν) x) := by
    unfold riemannLower
    rw [partialDeriv_sum Finset.univ lam (fun ρ _ =>
      (g.differentiableAt_val hx le_rfl hg1 α ρ).fun_mul (hdiffR ρ σ μ ν))]
    refine Finset.sum_congr rfl fun ρ _ =>
      partialDeriv_mul lam (g.differentiableAt_val hx le_rfl hg1 α ρ) (hdiffR ρ σ μ ν)
  have hdg :
      ∑ ρ : Fin n, partialDeriv lam (fun y => g.val y α ρ) x * g.riemann ρ σ μ ν x =
        (∑ τ : Fin n, g.christoffel τ lam α x * g.riemannLower τ σ μ ν x) +
        (∑ ρ : Fin n, g.val x α ρ * ∑ τ : Fin n, g.christoffel ρ lam τ x * g.riemann τ σ μ ν x) := by
    have hsplit : ∀ ρ : Fin n,
        partialDeriv lam (fun y => g.val y α ρ) x * g.riemann ρ σ μ ν x =
          (∑ τ : Fin n, g.christoffel τ lam α x * g.val x τ ρ * g.riemann ρ σ μ ν x) +
          (∑ τ : Fin n, g.christoffel τ lam ρ x * g.val x α τ * g.riemann ρ σ μ ν x) := by
      intro ρ
      rw [g.partialDeriv_val_eq_christoffel hx lam α ρ, add_mul, Finset.sum_mul, Finset.sum_mul]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      unfold riemannLower
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => by ring
  have hpull_σ :
      ∑ τ : Fin n, g.christoffel τ lam σ x * g.riemannLower α τ μ ν x =
        ∑ ρ : Fin n, g.val x α ρ * ∑ τ : Fin n, g.christoffel τ lam σ x * g.riemann ρ τ μ ν x := by
    unfold riemannLower
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ => by ring
  have hpull_μ :
      ∑ τ : Fin n, g.christoffel τ lam μ x * g.riemannLower α σ τ ν x =
        ∑ ρ : Fin n, g.val x α ρ * ∑ τ : Fin n, g.christoffel τ lam μ x * g.riemann ρ σ τ ν x := by
    unfold riemannLower
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ => by ring
  have hpull_ν :
      ∑ τ : Fin n, g.christoffel τ lam ν x * g.riemannLower α σ μ τ x =
        ∑ ρ : Fin n, g.val x α ρ * ∑ τ : Fin n, g.christoffel τ lam ν x * g.riemann ρ σ μ τ x := by
    unfold riemannLower
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ => by ring
  unfold covDerivTensor04 covDerivTensor13
  rw [hpd, Finset.sum_add_distrib, hdg, hpull_σ, hpull_μ, hpull_ν]
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- Differential (second) Bianchi identity for the `(0, 4)` lowered Riemann curvature tensor:
`∇_λ R_{ασμν} + ∇_μ R_{ασνλ} + ∇_ν R_{ασλμ} = 0` for a `C^3` metric on `g.domain`. -/
theorem second_bianchi_lower {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 3)
    (lam α σ μ ν : Fin n) :
    g.covDerivTensor04 (fun y a b c d => g.riemannLower a b c d y) lam α σ μ ν x +
    g.covDerivTensor04 (fun y a b c d => g.riemannLower a b c d y) μ α σ ν lam x +
    g.covDerivTensor04 (fun y a b c d => g.riemannLower a b c d y) ν α σ lam μ x = 0 := by
  rw [g.covDerivTensor04_riemannLower hx hg lam α σ μ ν,
      g.covDerivTensor04_riemannLower hx hg μ α σ ν lam,
      g.covDerivTensor04_riemannLower hx hg ν α σ lam μ]
  simp_rw [← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_eq_zero fun ρ _ => ?_
  rw [g.second_bianchi hx hg lam ρ σ μ ν, mul_zero]

end MetricField

end PseudoRiemannian
