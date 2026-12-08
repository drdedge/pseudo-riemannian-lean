import PseudoRiemannian.Basic.RicciEinstein
import PseudoRiemannian.Integral.ParamCalculus

/-!
# Double-Dual Riemann Tensor and Covariant Hessian (General `n`-Dimensional)

This file develops the general `n`-dimensional geometric tensor building blocks for
scalar-tensor / Horndeski gravity on a `MetricField n`:

1. **Double-dual Riemann tensor `P^{μναβ}`** (`MetricField`):
   * `MetricField.ricciUpper`: contravariant Ricci tensor `R^{μν} = g^{μα} g^{νβ} R_{αβ}`.
   * `MetricField.doubleDualRiemann`:
     `P^{μναβ} = R^{μναβ} + (g^{μβ} R^{να} - g^{μα} R^{νβ} - g^{νβ} R^{μα} + g^{να} R^{μβ})`
     `           + (1 / 2) R (g^{μα} g^{νβ} - g^{μβ} g^{να})`.
   * Algebraic symmetries (`doubleDualRiemann_antisymm_first`, `doubleDualRiemann_antisymm_last`,
     `doubleDualRiemann_pair_symm`).
   * `MetricField.covDerivTensor40` (`∇_λ T^{μναβ}`) and vanishing divergence
     `div_doubleDualRiemann_zero`: `∑ μ, ∇_μ P^{μναβ} = 0` (`C^3` metric).
2. **Covariant Hessian `∇_ν ∇_β φ`** (`MetricField.hessian`).
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-! ## 1. Double-Dual Riemann Tensor and Covariant Hessian on `MetricField` -/

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-- The `(2, 0)` contravariant Ricci tensor:
`R^{μν}(x) = ∑_{α,β} g^{μα}(x) g^{νβ}(x) R_{αβ}(x)`. -/
noncomputable def ricciUpper (μ ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ α : Fin n, ∑ β : Fin n, g.inv x μ α * g.inv x ν β * g.ricci α β x

/-- Symmetry of the contravariant Ricci tensor: `R^{μν} = R^{νμ}` (`C^2` metric). -/
theorem ricciUpper_symm {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2) (μ ν : Fin n) :
    g.ricciUpper μ ν x = g.ricciUpper ν μ x := by
  unfold ricciUpper
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
  rw [g.ricci_symm hx hg α β]
  ring

/-- Antisymmetry of `R^{μναβ}` in the first two indices (`C^2` metric). -/
theorem riemannUpper_antisymm_first {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (μ ν α β : Fin n) :
    g.riemannUpper μ ν α β x = -g.riemannUpper ν μ α β x := by
  unfold riemannUpper
  rw [← Finset.sum_neg_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [g.riemannLower_antisymm_first hx hg a b c d]
  ring

/-- Antisymmetry of `R^{μναβ}` in the last two indices. -/
theorem riemannUpper_antisymm_last (μ ν α β : Fin n) (x : Fin n → ℝ) :
    g.riemannUpper μ ν α β x = -g.riemannUpper μ ν β α x := by
  unfold riemannUpper
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_neg_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [g.riemannLower_antisymm_last a b c d x]
  ring

/-- Pair symmetry of `R^{μναβ}`: `R^{μναβ} = R^{αβμν}` (`C^2` metric). -/
theorem riemannUpper_pair_symm {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (μ ν α β : Fin n) :
    g.riemannUpper μ ν α β x = g.riemannUpper α β μ ν x := by
  unfold riemannUpper
  calc
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d * g.riemannLower a b c d x
      = ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
          g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d * g.riemannLower a b c d x := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
          g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d * g.riemannLower a b c d x :=
        Finset.sum_comm
    _ = ∑ c : Fin n, ∑ a : Fin n, ∑ d : Fin n, ∑ b : Fin n,
          g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d * g.riemannLower a b c d x := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c : Fin n, ∑ d : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d * g.riemannLower a b c d x := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c : Fin n, ∑ d : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          g.inv x α c * g.inv x β d * g.inv x μ a * g.inv x ν b * g.riemannLower c d a b x := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [g.riemannLower_pair_symm hx hg a b c d]
        ring

/-- The double-dual Riemann tensor `P^{μναβ}` (algebraically defined in any dimension `n`;
in 4D it equals `-(1/4) ε^{μνρσ} ε^{αβγδ} R_{ρσγδ}`):
`P^{μναβ} = R^{μναβ} + (g^{μβ} R^{να} - g^{μα} R^{νβ} - g^{νβ} R^{μα} + g^{να} R^{μβ})`
`           + (1 / 2) R (g^{μα} g^{νβ} - g^{μβ} g^{να})`. -/
noncomputable def doubleDualRiemann (μ ν α β : Fin n) (x : Fin n → ℝ) : ℝ :=
  g.riemannUpper μ ν α β x +
    (g.inv x μ β * g.ricciUpper ν α x - g.inv x μ α * g.ricciUpper ν β x -
     g.inv x ν β * g.ricciUpper μ α x + g.inv x ν α * g.ricciUpper μ β x) +
    (1 / 2 : ℝ) * g.scalarCurvature x *
      (g.inv x μ α * g.inv x ν β - g.inv x μ β * g.inv x ν α)

/-- Antisymmetry of `P^{μναβ}` in the first two indices: `P^{μναβ} = -P^{νμαβ}`. -/
theorem doubleDualRiemann_antisymm_first {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (μ ν α β : Fin n) :
    g.doubleDualRiemann μ ν α β x = -g.doubleDualRiemann ν μ α β x := by
  unfold doubleDualRiemann
  rw [g.riemannUpper_antisymm_first hx hg μ ν α β]
  ring

/-- Antisymmetry of `P^{μναβ}` in the last two indices: `P^{μναβ} = -P^{μνβα}`. -/
theorem doubleDualRiemann_antisymm_last (μ ν α β : Fin n) (x : Fin n → ℝ) :
    g.doubleDualRiemann μ ν α β x = -g.doubleDualRiemann μ ν β α x := by
  unfold doubleDualRiemann
  rw [g.riemannUpper_antisymm_last μ ν α β x]
  ring

/-- Pair symmetry of `P^{μναβ}`: `P^{μναβ} = P^{αβμν}`. -/
theorem doubleDualRiemann_pair_symm {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (μ ν α β : Fin n) :
    g.doubleDualRiemann μ ν α β x = g.doubleDualRiemann α β μ ν x := by
  unfold doubleDualRiemann
  rw [g.riemannUpper_pair_symm hx hg μ ν α β,
      g.inv_symm_apply hx μ β, g.inv_symm_apply hx μ α,
      g.inv_symm_apply hx ν β, g.inv_symm_apply hx ν α,
      g.ricciUpper_symm hx hg ν α, g.ricciUpper_symm hx hg ν β,
      g.ricciUpper_symm hx hg μ α, g.ricciUpper_symm hx hg μ β]
  ring

/-- Covariant derivative of a `(4, 0)` contravariant tensor field `T^{μναβ}`:
`∇_λ T^{μναβ} = ∂_λ T^{μναβ} + ∑ τ, Γ^μ_{λτ} T^{τναβ} + ∑ τ, Γ^ν_{λτ} T^{μταβ}`
`               + ∑ τ, Γ^α_{λτ} T^{μντβ} + ∑ τ, Γ^β_{λτ} T^{μνατ}`. -/
noncomputable def covDerivTensor40 (T : Fin n → Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (lam μ ν α β : Fin n) (x : Fin n → ℝ) : ℝ :=
  partialDeriv lam (T μ ν α β) x +
    ∑ τ : Fin n, g.christoffel μ lam τ x * T τ ν α β x +
    ∑ τ : Fin n, g.christoffel ν lam τ x * T μ τ α β x +
    ∑ τ : Fin n, g.christoffel α lam τ x * T μ ν τ β x +
    ∑ τ : Fin n, g.christoffel β lam τ x * T μ ν α τ x

/-! ### Covariant derivative helpers for `div_doubleDualRiemann_zero` -/

private theorem covDerivTensor20_raise {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    {T : Fin n → Fin n → (Fin n → ℝ) → ℝ}
    (hT : ∀ a b : Fin n, DifferentiableAt ℝ (T a b) x) (lam μ ν : Fin n) :
    g.covDerivTensor20
        (fun y p q => ∑ a : Fin n, ∑ b : Fin n, g.inv y p a * g.inv y q b * T a b y)
        lam μ ν x =
      ∑ a : Fin n, ∑ b : Fin n,
        g.inv x μ a * g.inv x ν b * g.covDerivTensor02 (fun y p q => T p q y) lam a b x := by
  have hdiffInv : ∀ p q : Fin n, DifferentiableAt ℝ (fun y => g.inv y p q) x :=
    fun p q => g.differentiableAt_inv hx le_rfl hg p q
  have hpd :
      partialDeriv lam
          (fun y => ∑ a : Fin n, ∑ b : Fin n, g.inv y μ a * g.inv y ν b * T a b y) x =
        ∑ a : Fin n, ∑ b : Fin n,
          (partialDeriv lam (fun y => g.inv y μ a) x * g.inv x ν b * T a b x +
           g.inv x μ a * partialDeriv lam (fun y => g.inv y ν b) x * T a b x +
           g.inv x μ a * g.inv x ν b * partialDeriv lam (T a b) x) := by
    rw [partialDeriv_sum Finset.univ lam (fun a _ => DifferentiableAt.fun_sum fun b _ =>
      ((hdiffInv μ a).fun_mul (hdiffInv ν b)).fun_mul (hT a b))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [partialDeriv_sum Finset.univ lam (fun b _ =>
      ((hdiffInv μ a).fun_mul (hdiffInv ν b)).fun_mul (hT a b))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [partialDeriv_mul lam ((hdiffInv μ a).fun_mul (hdiffInv ν b)) (hT a b),
        partialDeriv_mul lam (hdiffInv μ a) (hdiffInv ν b)]
    ring
  have hterm1 :
      ∑ a : Fin n, ∑ b : Fin n,
          partialDeriv lam (fun y => g.inv y μ a) x * g.inv x ν b * T a b x =
        -(∑ ρ : Fin n, g.christoffel μ lam ρ x *
            ∑ a : Fin n, ∑ b : Fin n, g.inv x ρ a * g.inv x ν b * T a b x) -
        (∑ a : Fin n, ∑ b : Fin n, g.inv x μ a * g.inv x ν b *
            ∑ τ : Fin n, g.christoffel τ lam a x * T τ b x) := by
    have hsplit : ∀ a b : Fin n,
        partialDeriv lam (fun y => g.inv y μ a) x * g.inv x ν b * T a b x =
          -(∑ ρ : Fin n, g.christoffel μ lam ρ x * g.inv x ρ a * g.inv x ν b * T a b x) -
          (∑ ρ : Fin n, g.christoffel a lam ρ x * g.inv x μ ρ * g.inv x ν b * T a b x) := by
      intro a b
      rw [g.partialDeriv_inv_eq_christoffel hx hg lam μ a]
      simp_rw [sub_mul, neg_mul, Finset.sum_mul]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    congr 1
    · congr 1
      calc
        ∑ a : Fin n, ∑ b : Fin n, ∑ ρ : Fin n,
            g.christoffel μ lam ρ x * g.inv x ρ a * g.inv x ν b * T a b x
          = ∑ a : Fin n, ∑ ρ : Fin n, ∑ b : Fin n,
              g.christoffel μ lam ρ x * g.inv x ρ a * g.inv x ν b * T a b x := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ ρ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              g.christoffel μ lam ρ x * (g.inv x ρ a * g.inv x ν b * T a b x) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ ρ : Fin n, g.christoffel μ lam ρ x *
              ∑ a : Fin n, ∑ b : Fin n, g.inv x ρ a * g.inv x ν b * T a b x := by
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
    · calc
        ∑ a : Fin n, ∑ b : Fin n, ∑ ρ : Fin n,
            g.christoffel a lam ρ x * g.inv x μ ρ * g.inv x ν b * T a b x
          = ∑ a : Fin n, ∑ ρ : Fin n, ∑ b : Fin n,
              g.christoffel a lam ρ x * g.inv x μ ρ * g.inv x ν b * T a b x := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ ρ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              g.christoffel a lam ρ x * g.inv x μ ρ * g.inv x ν b * T a b x := Finset.sum_comm
        _ = ∑ ρ : Fin n, ∑ b : Fin n, ∑ a : Fin n,
              g.inv x μ ρ * g.inv x ν b * (g.christoffel a lam ρ x * T a b x) := by
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ a : Fin n, ∑ b : Fin n, g.inv x μ a * g.inv x ν b *
              ∑ τ : Fin n, g.christoffel τ lam a x * T τ b x := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              (Finset.mul_sum ..).symm
  have hterm2 :
      ∑ a : Fin n, ∑ b : Fin n,
          g.inv x μ a * partialDeriv lam (fun y => g.inv y ν b) x * T a b x =
        -(∑ ρ : Fin n, g.christoffel ν lam ρ x *
            ∑ a : Fin n, ∑ b : Fin n, g.inv x μ a * g.inv x ρ b * T a b x) -
        (∑ a : Fin n, ∑ b : Fin n, g.inv x μ a * g.inv x ν b *
            ∑ τ : Fin n, g.christoffel τ lam b x * T a τ x) := by
    have hsplit : ∀ a b : Fin n,
        g.inv x μ a * partialDeriv lam (fun y => g.inv y ν b) x * T a b x =
          -(∑ ρ : Fin n, g.christoffel ν lam ρ x * g.inv x μ a * g.inv x ρ b * T a b x) -
          (∑ ρ : Fin n, g.christoffel b lam ρ x * g.inv x μ a * g.inv x ν ρ * T a b x) := by
      intro a b
      rw [g.partialDeriv_inv_eq_christoffel hx hg lam ν b]
      simp_rw [mul_sub, mul_neg, sub_mul, neg_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · congr 1; refine Finset.sum_congr rfl fun ρ _ => by ring
      · refine Finset.sum_congr rfl fun ρ _ => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    congr 1
    · congr 1
      calc
        ∑ a : Fin n, ∑ b : Fin n, ∑ ρ : Fin n,
            g.christoffel ν lam ρ x * g.inv x μ a * g.inv x ρ b * T a b x
          = ∑ a : Fin n, ∑ ρ : Fin n, ∑ b : Fin n,
              g.christoffel ν lam ρ x * g.inv x μ a * g.inv x ρ b * T a b x := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ ρ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              g.christoffel ν lam ρ x * (g.inv x μ a * g.inv x ρ b * T a b x) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ ρ : Fin n, g.christoffel ν lam ρ x *
              ∑ a : Fin n, ∑ b : Fin n, g.inv x μ a * g.inv x ρ b * T a b x := by
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
    · calc
        ∑ a : Fin n, ∑ b : Fin n, ∑ ρ : Fin n,
            g.christoffel b lam ρ x * g.inv x μ a * g.inv x ν ρ * T a b x
          = ∑ a : Fin n, ∑ ρ : Fin n, ∑ b : Fin n,
              g.inv x μ a * g.inv x ν ρ * (g.christoffel b lam ρ x * T a b x) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ a : Fin n, ∑ b : Fin n, g.inv x μ a * g.inv x ν b *
              ∑ τ : Fin n, g.christoffel τ lam b x * T a τ x := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              (Finset.mul_sum ..).symm
  unfold covDerivTensor20 covDerivTensor02
  rw [hpd]
  simp_rw [Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]
  rw [hterm1, hterm2]
  ring

private lemma sum_partialDeriv_inv_mul {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (lam μ : Fin n) (F : Fin n → ℝ) :
    ∑ a : Fin n, partialDeriv lam (fun y => g.inv y μ a) x * F a =
      -(∑ τ : Fin n, g.christoffel μ lam τ x * ∑ a : Fin n, g.inv x τ a * F a) -
      ∑ a : Fin n, g.inv x μ a * ∑ τ : Fin n, g.christoffel τ lam a x * F τ := by
  have hsplit : ∀ a : Fin n,
      partialDeriv lam (fun y => g.inv y μ a) x * F a =
        -(∑ τ : Fin n, g.christoffel μ lam τ x * (g.inv x τ a * F a)) -
        (∑ τ : Fin n, g.inv x μ τ * (g.christoffel a lam τ x * F a)) := by
    intro a
    rw [g.partialDeriv_inv_eq_christoffel hx hg lam μ a]
    simp_rw [sub_mul, neg_mul, Finset.sum_mul]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun τ _ => by ring
    · refine Finset.sum_congr rfl fun τ _ => by ring
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  congr 1
  · congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => (Finset.mul_sum ..).symm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => (Finset.mul_sum ..).symm

private lemma covDerivTensor40_riemannUpper_h1 {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (hg1 : g.IsSmooth 1) (lam μ ν α β : Fin n) :
    (∑ a : Fin n, partialDeriv lam (fun y => g.inv y μ a) x *
      ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        g.inv x ν b * g.inv x α c * g.inv x β d * g.riemannLower a b c d x) =
    -(∑ τ : Fin n, g.christoffel μ lam τ x * g.riemannUpper τ ν α β x) -
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d *
        ∑ τ : Fin n, g.christoffel τ lam a x * g.riemannLower τ b c d x := by
  rw [g.sum_partialDeriv_inv_mul hx hg1 lam μ]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun τ _ => congrArg _ ?_
    unfold riemannUpper
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  · refine Finset.sum_congr rfl fun a _ => ?_
    have hswap :
        ∑ τ : Fin n, g.christoffel τ lam a x *
            ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
              g.inv x ν b * g.inv x α c * g.inv x β d * g.riemannLower τ b c d x =
          ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            g.inv x ν b * g.inv x α c * g.inv x β d *
              ∑ τ : Fin n, g.christoffel τ lam a x * g.riemannLower τ b c d x := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun τ _ => by ring
    rw [hswap]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun τ _ => by ring

private lemma covDerivTensor40_riemannUpper_h2 {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (hg1 : g.IsSmooth 1) (lam μ ν α β : Fin n) :
    (∑ a : Fin n, g.inv x μ a *
      ∑ b : Fin n, partialDeriv lam (fun y => g.inv y ν b) x *
        ∑ c : Fin n, ∑ d : Fin n,
          g.inv x α c * g.inv x β d * g.riemannLower a b c d x) =
    -(∑ τ : Fin n, g.christoffel ν lam τ x * g.riemannUpper μ τ α β x) -
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d *
        ∑ τ : Fin n, g.christoffel τ lam b x * g.riemannLower a τ c d x := by
  simp only [g.sum_partialDeriv_inv_mul hx hg1 lam ν, mul_sub, mul_neg,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  congr 1
  · congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    unfold riemannUpper
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hswap :
        ∑ τ : Fin n, g.christoffel τ lam b x *
            ∑ c : Fin n, ∑ d : Fin n,
              g.inv x α c * g.inv x β d * g.riemannLower a τ c d x =
          ∑ c : Fin n, ∑ d : Fin n,
            g.inv x α c * g.inv x β d *
              ∑ τ : Fin n, g.christoffel τ lam b x * g.riemannLower a τ c d x := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun τ _ => by ring
    rw [hswap]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun τ _ => by ring

private lemma covDerivTensor40_riemannUpper_h3 {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (hg1 : g.IsSmooth 1) (lam μ ν α β : Fin n) :
    (∑ a : Fin n, g.inv x μ a *
      ∑ b : Fin n, g.inv x ν b *
        ∑ c : Fin n, partialDeriv lam (fun y => g.inv y α c) x *
          ∑ d : Fin n, g.inv x β d * g.riemannLower a b c d x) =
    -(∑ τ : Fin n, g.christoffel α lam τ x * g.riemannUpper μ ν τ β x) -
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d *
        ∑ τ : Fin n, g.christoffel τ lam c x * g.riemannLower a b τ d x := by
  simp only [g.sum_partialDeriv_inv_mul hx hg1 lam α, mul_sub, mul_neg,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  congr 1
  · congr 1
    have hstep1 : ∀ a : Fin n,
        ∑ b : Fin n, g.inv x ν b *
            ∑ τ : Fin n, g.christoffel α lam τ x *
              ∑ c : Fin n, g.inv x τ c * ∑ d : Fin n, g.inv x β d * g.riemannLower a b c d x =
          ∑ τ : Fin n, g.christoffel α lam τ x *
            ∑ b : Fin n, g.inv x ν b *
              ∑ c : Fin n, g.inv x τ c * ∑ d : Fin n, g.inv x β d * g.riemannLower a b c d x := by
      intro a
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    simp_rw [hstep1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    unfold riemannUpper
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hswap :
        ∑ τ : Fin n, g.christoffel τ lam c x *
            ∑ d : Fin n, g.inv x β d * g.riemannLower a b τ d x =
          ∑ d : Fin n, g.inv x β d *
            ∑ τ : Fin n, g.christoffel τ lam c x * g.riemannLower a b τ d x := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun τ _ => by ring
    rw [hswap]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun τ _ => by ring

private lemma covDerivTensor40_riemannUpper_h4 {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (hg1 : g.IsSmooth 1) (lam μ ν α β : Fin n) :
    (∑ a : Fin n, g.inv x μ a *
      ∑ b : Fin n, g.inv x ν b *
        ∑ c : Fin n, g.inv x α c *
          ∑ d : Fin n, partialDeriv lam (fun y => g.inv y β d) x *
            g.riemannLower a b c d x) =
    -(∑ τ : Fin n, g.christoffel β lam τ x * g.riemannUpper μ ν α τ x) -
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d *
        ∑ τ : Fin n, g.christoffel τ lam d x * g.riemannLower a b c τ x := by
  simp only [g.sum_partialDeriv_inv_mul hx hg1 lam β, mul_sub, mul_neg,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  congr 1
  · congr 1
    have hstep1 : ∀ a b : Fin n,
        ∑ c : Fin n, g.inv x α c *
            ∑ τ : Fin n, g.christoffel β lam τ x *
              ∑ d : Fin n, g.inv x τ d * g.riemannLower a b c d x =
          ∑ τ : Fin n, g.christoffel β lam τ x *
            ∑ c : Fin n, g.inv x α c * ∑ d : Fin n, g.inv x τ d * g.riemannLower a b c d x := by
      intro a b
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun d _ => by ring
    simp_rw [hstep1]
    have hstep2 : ∀ a : Fin n,
        ∑ b : Fin n, g.inv x ν b *
            ∑ τ : Fin n, g.christoffel β lam τ x *
              ∑ c : Fin n, g.inv x α c * ∑ d : Fin n, g.inv x τ d * g.riemannLower a b c d x =
          ∑ τ : Fin n, g.christoffel β lam τ x *
            ∑ b : Fin n, g.inv x ν b *
              ∑ c : Fin n, g.inv x α c * ∑ d : Fin n, g.inv x τ d * g.riemannLower a b c d x := by
      intro a
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    simp_rw [hstep2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    unfold riemannUpper
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun τ _ => by ring

private theorem covDerivTensor40_riemannUpper {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (hg : g.IsSmooth 3) (lam μ ν α β : Fin n) :
    g.covDerivTensor40 g.riemannUpper lam μ ν α β x =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d *
          g.covDerivTensor04 (fun y p q r s => g.riemannLower p q r s y) lam a b c d x := by
  have hg1 : g.IsSmooth 1 := fun p q => (hg p q).of_le (by norm_num)
  have h12 : (1 + 2 : WithTop ℕ∞) = 3 := by norm_num
  have hdiffInv : ∀ p q : Fin n, DifferentiableAt ℝ (fun y => g.inv y p q) x :=
    fun p q => g.differentiableAt_inv hx le_rfl hg1 p q
  have hdiffR : ∀ a b c d : Fin n, DifferentiableAt ℝ (g.riemannLower a b c d) x :=
    fun a b c d => differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl
      (g.contDiffOn_riemannLower (k := 1) (h12.symm ▸ hg) a b c d)
  have hpd :
      partialDeriv lam (g.riemannUpper μ ν α β) x =
        (∑ a : Fin n, partialDeriv lam (fun y => g.inv y μ a) x *
          ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            g.inv x ν b * g.inv x α c * g.inv x β d * g.riemannLower a b c d x) +
        (∑ a : Fin n, g.inv x μ a *
          ∑ b : Fin n, partialDeriv lam (fun y => g.inv y ν b) x *
            ∑ c : Fin n, ∑ d : Fin n,
              g.inv x α c * g.inv x β d * g.riemannLower a b c d x) +
        (∑ a : Fin n, g.inv x μ a *
          ∑ b : Fin n, g.inv x ν b *
            ∑ c : Fin n, partialDeriv lam (fun y => g.inv y α c) x *
              ∑ d : Fin n, g.inv x β d * g.riemannLower a b c d x) +
        (∑ a : Fin n, g.inv x μ a *
          ∑ b : Fin n, g.inv x ν b *
            ∑ c : Fin n, g.inv x α c *
              ∑ d : Fin n, partialDeriv lam (fun y => g.inv y β d) x *
                g.riemannLower a b c d x) +
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d *
            partialDeriv lam (g.riemannLower a b c d) x) := by
    unfold riemannUpper
    have hdiff_term : ∀ a b c d : Fin n,
        DifferentiableAt ℝ
          (fun y => g.inv y μ a * g.inv y ν b * g.inv y α c * g.inv y β d *
            g.riemannLower a b c d y) x :=
      fun a b c d =>
        ((((hdiffInv μ a).fun_mul (hdiffInv ν b)).fun_mul (hdiffInv α c)).fun_mul
          (hdiffInv β d)).fun_mul (hdiffR a b c d)
    rw [partialDeriv_sum Finset.univ lam (fun a _ => DifferentiableAt.fun_sum fun b _ =>
      DifferentiableAt.fun_sum fun c _ => DifferentiableAt.fun_sum fun d _ => hdiff_term a b c d)]
    have hstep : ∀ a : Fin n,
        partialDeriv lam (fun y => ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            g.inv y μ a * g.inv y ν b * g.inv y α c * g.inv y β d * g.riemannLower a b c d y) x =
          ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            (partialDeriv lam (fun y => g.inv y μ a) x *
                (g.inv x ν b * g.inv x α c * g.inv x β d * g.riemannLower a b c d x) +
             g.inv x μ a * (partialDeriv lam (fun y => g.inv y ν b) x *
                (g.inv x α c * g.inv x β d * g.riemannLower a b c d x)) +
             g.inv x μ a * (g.inv x ν b * (partialDeriv lam (fun y => g.inv y α c) x *
                (g.inv x β d * g.riemannLower a b c d x))) +
             g.inv x μ a * (g.inv x ν b * (g.inv x α c *
                (partialDeriv lam (fun y => g.inv y β d) x * g.riemannLower a b c d x))) +
             g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d *
                partialDeriv lam (g.riemannLower a b c d) x) := by
      intro a
      rw [partialDeriv_sum Finset.univ lam (fun b _ => DifferentiableAt.fun_sum fun c _ =>
        DifferentiableAt.fun_sum fun d _ => hdiff_term a b c d)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [partialDeriv_sum Finset.univ lam (fun c _ => DifferentiableAt.fun_sum fun d _ =>
        hdiff_term a b c d)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [partialDeriv_sum Finset.univ lam (fun d _ => hdiff_term a b c d)]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [partialDeriv_mul lam
            ((((hdiffInv μ a).fun_mul (hdiffInv ν b)).fun_mul (hdiffInv α c)).fun_mul (hdiffInv β d))
            (hdiffR a b c d),
          partialDeriv_mul lam
            (((hdiffInv μ a).fun_mul (hdiffInv ν b)).fun_mul (hdiffInv α c)) (hdiffInv β d),
          partialDeriv_mul lam ((hdiffInv μ a).fun_mul (hdiffInv ν b)) (hdiffInv α c),
          partialDeriv_mul lam (hdiffInv μ a) (hdiffInv ν b)]
      ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold covDerivTensor40 covDerivTensor04
  rw [hpd,
      g.covDerivTensor40_riemannUpper_h1 hx hg1 lam μ ν α β,
      g.covDerivTensor40_riemannUpper_h2 hx hg1 lam μ ν α β,
      g.covDerivTensor40_riemannUpper_h3 hx hg1 lam μ ν α β,
      g.covDerivTensor40_riemannUpper_h4 hx hg1 lam μ ν α β]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

private theorem sum_inv_mul_covDerivTensor04_riemannLower {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (hg : g.IsSmooth 3) (lam b d : Fin n) :
    ∑ a : Fin n, ∑ c : Fin n,
        g.inv x c a * g.covDerivTensor04 (fun y p q r s => g.riemannLower p q r s y)
          lam a b c d x =
      g.covDerivTensor02 (fun y p q => g.ricci p q y) lam b d x := by
  have hg1 : g.IsSmooth 1 := fun p q => (hg p q).of_le (by norm_num)
  have h12 : (1 + 2 : WithTop ℕ∞) = 3 := by norm_num
  have hdiffR : ∀ p q r s : Fin n, DifferentiableAt ℝ (g.riemannLower p q r s) x :=
    fun p q r s => differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl
      (g.contDiffOn_riemannLower (k := 1) (h12.symm ▸ hg) p q r s)
  have hpdRic :
      partialDeriv lam (g.ricci b d) x =
        ∑ a : Fin n, ∑ c : Fin n,
          (partialDeriv lam (fun y => g.inv y c a) x * g.riemannLower a b c d x +
           g.inv x c a * partialDeriv lam (g.riemannLower a b c d) x) := by
    rw [partialDeriv_congr_on lam g.isOpen_domain hx
      (fun y hy => g.ricci_eq_sum_inv_riemannLower hy b d)]
    rw [partialDeriv_sum Finset.univ lam (fun a _ => DifferentiableAt.fun_sum fun c _ =>
      (g.differentiableAt_inv hx le_rfl hg1 c a).fun_mul (hdiffR a b c d))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [partialDeriv_sum Finset.univ lam (fun c _ =>
      (g.differentiableAt_inv hx le_rfl hg1 c a).fun_mul (hdiffR a b c d))]
    refine Finset.sum_congr rfl fun c _ =>
      partialDeriv_mul lam (g.differentiableAt_inv hx le_rfl hg1 c a) (hdiffR a b c d)
  have hdinv :
      ∑ a : Fin n, ∑ c : Fin n,
          partialDeriv lam (fun y => g.inv y c a) x * g.riemannLower a b c d x =
        -(∑ a : Fin n, ∑ c : Fin n, g.inv x c a *
            ∑ τ : Fin n, g.christoffel τ lam c x * g.riemannLower a b τ d x) -
        (∑ a : Fin n, ∑ c : Fin n, g.inv x c a *
            ∑ τ : Fin n, g.christoffel τ lam a x * g.riemannLower τ b c d x) := by
    have hsplit : ∀ a c : Fin n,
        partialDeriv lam (fun y => g.inv y c a) x * g.riemannLower a b c d x =
          -(∑ τ : Fin n, g.christoffel c lam τ x * g.inv x τ a * g.riemannLower a b c d x) -
          (∑ τ : Fin n, g.christoffel a lam τ x * g.inv x c τ * g.riemannLower a b c d x) := by
      intro a c
      rw [g.partialDeriv_inv_eq_christoffel hx hg1 lam c a]
      simp_rw [sub_mul, neg_mul, Finset.sum_mul]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    congr 1
    · congr 1
      calc
        ∑ a : Fin n, ∑ c : Fin n, ∑ τ : Fin n,
            g.christoffel c lam τ x * g.inv x τ a * g.riemannLower a b c d x
          = ∑ a : Fin n, ∑ τ : Fin n, ∑ c : Fin n,
              g.inv x τ a * (g.christoffel c lam τ x * g.riemannLower a b c d x) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun c _ => by ring
        _ = ∑ a : Fin n, ∑ c : Fin n, g.inv x c a *
              ∑ τ : Fin n, g.christoffel τ lam c x * g.riemannLower a b τ d x := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
              (Finset.mul_sum ..).symm
    · calc
        ∑ a : Fin n, ∑ c : Fin n, ∑ τ : Fin n,
            g.christoffel a lam τ x * g.inv x c τ * g.riemannLower a b c d x
          = ∑ a : Fin n, ∑ τ : Fin n, ∑ c : Fin n,
              g.christoffel a lam τ x * g.inv x c τ * g.riemannLower a b c d x := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ τ : Fin n, ∑ a : Fin n, ∑ c : Fin n,
              g.christoffel a lam τ x * g.inv x c τ * g.riemannLower a b c d x := Finset.sum_comm
        _ = ∑ τ : Fin n, ∑ c : Fin n, ∑ a : Fin n,
              g.inv x c τ * (g.christoffel a lam τ x * g.riemannLower a b c d x) := by
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ a : Fin n, ∑ c : Fin n, g.inv x c a *
              ∑ τ : Fin n, g.christoffel τ lam a x * g.riemannLower τ b c d x := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
              (Finset.mul_sum ..).symm
  have hpull_b :
      ∑ a : Fin n, ∑ c : Fin n, g.inv x c a *
          ∑ τ : Fin n, g.christoffel τ lam b x * g.riemannLower a τ c d x =
        ∑ τ : Fin n, g.christoffel τ lam b x * g.ricci τ d x := by
    calc
      ∑ a : Fin n, ∑ c : Fin n, g.inv x c a *
          ∑ τ : Fin n, g.christoffel τ lam b x * g.riemannLower a τ c d x
        = ∑ a : Fin n, ∑ c : Fin n, ∑ τ : Fin n,
            g.christoffel τ lam b x * (g.inv x c a * g.riemannLower a τ c d x) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => by ring
      _ = ∑ a : Fin n, ∑ τ : Fin n, ∑ c : Fin n,
            g.christoffel τ lam b x * (g.inv x c a * g.riemannLower a τ c d x) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ τ : Fin n, ∑ a : Fin n, ∑ c : Fin n,
            g.christoffel τ lam b x * (g.inv x c a * g.riemannLower a τ c d x) := Finset.sum_comm
      _ = ∑ τ : Fin n, g.christoffel τ lam b x * g.ricci τ d x := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [g.ricci_eq_sum_inv_riemannLower hx τ d, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
  have hpull_d :
      ∑ a : Fin n, ∑ c : Fin n, g.inv x c a *
          ∑ τ : Fin n, g.christoffel τ lam d x * g.riemannLower a b c τ x =
        ∑ τ : Fin n, g.christoffel τ lam d x * g.ricci b τ x := by
    calc
      ∑ a : Fin n, ∑ c : Fin n, g.inv x c a *
          ∑ τ : Fin n, g.christoffel τ lam d x * g.riemannLower a b c τ x
        = ∑ a : Fin n, ∑ c : Fin n, ∑ τ : Fin n,
            g.christoffel τ lam d x * (g.inv x c a * g.riemannLower a b c τ x) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => by ring
      _ = ∑ a : Fin n, ∑ τ : Fin n, ∑ c : Fin n,
            g.christoffel τ lam d x * (g.inv x c a * g.riemannLower a b c τ x) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ τ : Fin n, ∑ a : Fin n, ∑ c : Fin n,
            g.christoffel τ lam d x * (g.inv x c a * g.riemannLower a b c τ x) := Finset.sum_comm
      _ = ∑ τ : Fin n, g.christoffel τ lam d x * g.ricci b τ x := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [g.ricci_eq_sum_inv_riemannLower hx b τ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
  unfold covDerivTensor04 covDerivTensor02
  rw [hpdRic]
  simp_rw [Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]
  rw [hdinv, hpull_b, hpull_d]
  ring

private theorem covDerivTensor04_riemannLower_antisymm_last
    (lam a b c d : Fin n) (x : Fin n → ℝ) :
    g.covDerivTensor04 (fun y p q r s => g.riemannLower p q r s y) lam a b c d x =
      -g.covDerivTensor04 (fun y p q r s => g.riemannLower p q r s y) lam a b d c x := by
  unfold covDerivTensor04
  have hpd : partialDeriv lam (fun y => g.riemannLower a b c d y) x =
      -partialDeriv lam (fun y => g.riemannLower a b d c y) x := by
    have hfun : (fun y => g.riemannLower a b c d y) = (fun y => -g.riemannLower a b d c y) := by
      ext y; exact g.riemannLower_antisymm_last a b c d y
    rw [hfun, partialDeriv_neg]
  rw [hpd]
  have h1 : ∑ τ : Fin n, g.christoffel τ lam a x * g.riemannLower τ b c d x =
      -∑ τ : Fin n, g.christoffel τ lam a x * g.riemannLower τ b d c x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => by rw [g.riemannLower_antisymm_last τ b c d x]; ring
  have h2 : ∑ τ : Fin n, g.christoffel τ lam b x * g.riemannLower a τ c d x =
      -∑ τ : Fin n, g.christoffel τ lam b x * g.riemannLower a τ d c x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => by rw [g.riemannLower_antisymm_last a τ c d x]; ring
  have h3 : ∑ τ : Fin n, g.christoffel τ lam c x * g.riemannLower a b τ d x =
      -∑ τ : Fin n, g.christoffel τ lam c x * g.riemannLower a b d τ x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => by rw [g.riemannLower_antisymm_last a b τ d x]; ring
  have h4 : ∑ τ : Fin n, g.christoffel τ lam d x * g.riemannLower a b c τ x =
      -∑ τ : Fin n, g.christoffel τ lam d x * g.riemannLower a b τ c x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => by rw [g.riemannLower_antisymm_last a b c τ x]; ring
  rw [h1, h2, h3, h4]
  ring

/-- Once-contracted second Bianchi identity in fully contravariant form:
`∑ μ, ∇_μ R^{μναβ} = ∑ c, g^{αc} ∇_c R^{νβ} - ∑ d, g^{βd} ∇_d R^{να}` (`C^3` metric). -/
private theorem div_riemannUpper_eq {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 3)
    (ν α β : Fin n) :
    ∑ μ : Fin n, g.covDerivTensor40 g.riemannUpper μ μ ν α β x =
      (∑ c : Fin n, g.inv x α c * g.covDerivTensor20 (fun y p q => g.ricciUpper p q y) c ν β x) -
      (∑ d : Fin n, g.inv x β d * g.covDerivTensor20 (fun y p q => g.ricciUpper p q y) d ν α x) := by
  have hg1 : g.IsSmooth 1 := fun p q => (hg p q).of_le (by norm_num)
  have h12 : (1 + 2 : WithTop ℕ∞) = 3 := by norm_num
  have hdiffRic : ∀ p q : Fin n, DifferentiableAt ℝ (g.ricci p q) x :=
    fun p q => differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl
      (g.contDiffOn_ricci (k := 1) (h12.symm ▸ hg) p q)
  -- Abstract the 5-index covariant derivative to keep 5-fold sum rearrangements fast
  let D : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ :=
    fun lam a b c d => g.covDerivTensor04 (fun y p q r s => g.riemannLower p q r s y) lam a b c d x
  have hD_bianchi : ∀ lam a b c d : Fin n, D lam a b c d + D c a b d lam + D d a b lam c = 0 :=
    fun lam a b c d => g.second_bianchi_lower hx hg lam a b c d
  have hD_anti : ∀ lam a b c d : Fin n, D lam a b c d = -D lam a b d c :=
    fun lam a b c d => g.covDerivTensor04_riemannLower_antisymm_last lam a b c d x
  have hD_ric : ∀ lam b d : Fin n,
      ∑ a : Fin n, ∑ c : Fin n, g.inv x c a * D lam a b c d =
        g.covDerivTensor02 (fun y p q => g.ricci p q y) lam b d x :=
    fun lam b d => g.sum_inv_mul_covDerivTensor04_riemannLower hx hg lam b d
  have h0 :
      ∑ μ : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d *
          (D μ a b c d + D c a b d μ + D d a b μ c) = 0 :=
    Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by
        rw [hD_bianchi μ a b c d, mul_zero]
  simp_rw [mul_add, Finset.sum_add_distrib] at h0
  have ht1 :
      ∑ μ : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d * D μ a b c d =
        ∑ μ : Fin n, g.covDerivTensor40 g.riemannUpper μ μ ν α β x :=
    Finset.sum_congr rfl fun μ _ => (g.covDerivTensor40_riemannUpper hx hg μ μ ν α β).symm
  have hswap4 : ∀ F : Fin n → Fin n → Fin n → Fin n → ℝ,
      ∑ μ : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n, F μ a b d =
        ∑ b : Fin n, ∑ d : Fin n, ∑ a : Fin n, ∑ μ : Fin n, F μ a b d := by
    intro F
    trans ∑ μ : Fin n, ∑ b : Fin n, ∑ a : Fin n, ∑ d : Fin n, F μ a b d
    · refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
    trans ∑ b : Fin n, ∑ μ : Fin n, ∑ a : Fin n, ∑ d : Fin n, F μ a b d
    · exact Finset.sum_comm
    refine Finset.sum_congr rfl fun b _ => ?_
    trans ∑ μ : Fin n, ∑ d : Fin n, ∑ a : Fin n, F μ a b d
    · refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
    trans ∑ d : Fin n, ∑ μ : Fin n, ∑ a : Fin n, F μ a b d
    · exact Finset.sum_comm
    refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
  have ht2 :
      ∑ μ : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d * D c a b d μ =
        -(∑ c : Fin n, g.inv x α c *
            g.covDerivTensor20 (fun y p q => g.ricciUpper p q y) c ν β x) := by
    have hrhs :
        ∑ c : Fin n, g.inv x α c * g.covDerivTensor20 (fun y p q => g.ricciUpper p q y) c ν β x =
          ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n, ∑ a : Fin n, ∑ μ : Fin n,
            g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d * D c a b μ d := by
      refine Finset.sum_congr rfl fun c _ => ?_
      unfold ricciUpper
      rw [g.covDerivTensor20_raise hx hg1 hdiffRic c ν β]
      simp_rw [← hD_ric c, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ =>
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun μ _ => by ring
    rw [hrhs, ← Finset.sum_neg_distrib]
    have hreord :
        ∑ μ : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d * D c a b d μ =
          ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n, ∑ a : Fin n, ∑ μ : Fin n,
            -(g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d * D c a b μ d) := by
      calc
        ∑ μ : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d * D c a b d μ
          = ∑ μ : Fin n, ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
              -(g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d * D c a b μ d) := by
            refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun d _ => by rw [hD_anti c a b d μ]; ring
        _ = ∑ c : Fin n, ∑ μ : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
              -(g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d * D c a b μ d) := by
            trans ∑ μ : Fin n, ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
              -(g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d * D c a b μ d)
            · refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
            · exact Finset.sum_comm
        _ = ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n, ∑ a : Fin n, ∑ μ : Fin n,
              -(g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d * D c a b μ d) :=
            Finset.sum_congr rfl fun c _ =>
              hswap4 (fun μ a b d => -(g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d * D c a b μ d))
    rw [hreord]
    refine Finset.sum_congr rfl fun c _ => by simp_rw [Finset.sum_neg_distrib]
  have ht3 :
      ∑ μ : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d * D d a b μ c =
        ∑ d : Fin n, g.inv x β d *
          g.covDerivTensor20 (fun y p q => g.ricciUpper p q y) d ν α x := by
    have hrhs :
        ∑ d : Fin n, g.inv x β d * g.covDerivTensor20 (fun y p q => g.ricciUpper p q y) d ν α x =
          ∑ d : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ a : Fin n, ∑ μ : Fin n,
            g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d * D d a b μ c := by
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold ricciUpper
      rw [g.covDerivTensor20_raise hx hg1 hdiffRic d ν α]
      simp_rw [← hD_ric d, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun μ _ => by ring
    rw [hrhs]
    calc
      ∑ μ : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d * D d a b μ c
        = ∑ d : Fin n, ∑ μ : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d * D d a b μ c := by
          trans ∑ μ : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n, ∑ c : Fin n,
            g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d * D d a b μ c
          · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun b _ => Finset.sum_comm
          · trans ∑ μ : Fin n, ∑ a : Fin n, ∑ d : Fin n, ∑ b : Fin n, ∑ c : Fin n,
              g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d * D d a b μ c
            · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
            · trans ∑ μ : Fin n, ∑ d : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
                g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d * D d a b μ c
              · refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
              · exact Finset.sum_comm
      _ = ∑ d : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ a : Fin n, ∑ μ : Fin n,
            g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d * D d a b μ c :=
          Finset.sum_congr rfl fun d _ =>
            hswap4 (fun μ a b c => g.inv x μ a * g.inv x ν b * g.inv x α c * g.inv x β d * D d a b μ c)
  linarith

private theorem div_ricciUpper_eq {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 3)
    (α : Fin n) :
    ∑ μ : Fin n, g.covDerivTensor20 (fun y p q => g.ricciUpper p q y) μ μ α x =
      (1 / 2 : ℝ) * ∑ μ : Fin n, g.inv x μ α * partialDeriv μ g.scalarCurvature x := by
  have hg1 : g.IsSmooth 1 := fun p q => (hg p q).of_le (by norm_num)
  have h12 : (1 + 2 : WithTop ℕ∞) = 3 := by norm_num
  have hdiffRic : ∀ p q : Fin n, DifferentiableAt ℝ (g.ricci p q) x :=
    fun p q => differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl
      (g.contDiffOn_ricci (k := 1) (h12.symm ▸ hg) p q)
  have hdiffScal : DifferentiableAt ℝ g.scalarCurvature x :=
    differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl
      (g.contDiffOn_scalarCurvature (k := 1) (h12.symm ▸ hg))
  have hdiffE : ∀ p q : Fin n, DifferentiableAt ℝ (g.einstein p q) x :=
    fun p q => differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl
      (g.contDiffOn_einstein (k := 1) (h12.symm ▸ hg) p q)
  -- `∑ μ, ∇_μ G^{μα} = 0` from `contracted_bianchi`
  have hdivE :
      ∑ μ : Fin n, g.covDerivTensor20 (fun y p q => g.einsteinUpper p q y) μ μ α x = 0 := by
    have hstep :
        ∑ μ : Fin n, g.covDerivTensor20 (fun y p q => g.einsteinUpper p q y) μ μ α x =
          ∑ b : Fin n, g.inv x α b * g.divTensor02 (fun y p q => g.einstein p q y) b x := by
      have hra : ∀ μ : Fin n,
          g.covDerivTensor20 (fun y p q => g.einsteinUpper p q y) μ μ α x =
            ∑ a : Fin n, ∑ b : Fin n, g.inv x μ a * g.inv x α b *
              g.covDerivTensor02 (fun y p q => g.einstein p q y) μ a b x :=
        fun μ => g.covDerivTensor20_raise hx hg1 hdiffE μ μ α
      simp_rw [hra]
      calc
        ∑ μ : Fin n, ∑ a : Fin n, ∑ b : Fin n, g.inv x μ a * g.inv x α b *
            g.covDerivTensor02 (fun y p q => g.einstein p q y) μ a b x
          = ∑ μ : Fin n, ∑ b : Fin n, ∑ a : Fin n, g.inv x α b *
              (g.inv x a μ * g.covDerivTensor02 (fun y p q => g.einstein p q y) μ a b x) := by
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
            rw [g.inv_symm_apply hx μ a]
            ring
        _ = ∑ b : Fin n, ∑ μ : Fin n, ∑ a : Fin n, g.inv x α b *
              (g.inv x a μ * g.covDerivTensor02 (fun y p q => g.einstein p q y) μ a b x) :=
            Finset.sum_comm
        _ = ∑ b : Fin n, g.inv x α b * g.divTensor02 (fun y p q => g.einstein p q y) b x := by
            refine Finset.sum_congr rfl fun b _ => ?_
            unfold divTensor02
            rw [Finset.mul_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun μ _ => (Finset.mul_sum ..).symm
    rw [hstep]
    refine Finset.sum_eq_zero fun b _ => by rw [g.contracted_bianchi hx hg b, mul_zero]
  -- Compare `G^{μα}` with `R^{μα} - (1/2) R g^{μα}`
  have hE_eq : ∀ y ∈ g.domain, ∀ p q : Fin n,
      g.einsteinUpper p q y = g.ricciUpper p q y - (1 / 2 : ℝ) * g.scalarCurvature y * g.inv y p q := by
    intro y hy p q
    unfold einsteinUpper ricciUpper einstein
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    calc
      ∑ a : Fin n, ∑ b : Fin n,
          g.inv y p a * g.inv y q b * ((1 / 2 : ℝ) * g.scalarCurvature y * g.val y a b)
        = (1 / 2 : ℝ) * g.scalarCurvature y *
            ∑ b : Fin n, g.inv y q b * (∑ a : Fin n, g.inv y p a * g.val y a b) := by
          rw [Finset.mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
      _ = (1 / 2 : ℝ) * g.scalarCurvature y *
            ∑ b : Fin n, g.inv y q b * (if p = b then (1 : ℝ) else 0) := by
          refine congrArg _ (Finset.sum_congr rfl fun b _ => by rw [g.sum_inv_mul hy p b])
      _ = (1 / 2 : ℝ) * g.scalarCurvature y * g.inv y p q := by
          simp [g.inv_symm_apply hy q p]
  have hdiffRicU : ∀ p q : Fin n, DifferentiableAt ℝ (g.ricciUpper p q) x :=
    fun p q => DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
      ((g.differentiableAt_inv hx le_rfl hg1 p a).fun_mul
        (g.differentiableAt_inv hx le_rfl hg1 q b)).fun_mul (hdiffRic a b)
  have hterm : ∀ μ : Fin n,
      g.covDerivTensor20 (fun y p q => g.einsteinUpper p q y) μ μ α x =
        g.covDerivTensor20 (fun y p q => g.ricciUpper p q y) μ μ α x -
        (1 / 2 : ℝ) * partialDeriv μ g.scalarCurvature x * g.inv x μ α := by
    intro μ
    unfold covDerivTensor20
    rw [partialDeriv_congr_on μ g.isOpen_domain hx (fun y hy => hE_eq y hy μ α),
        partialDeriv_sub μ (hdiffRicU μ α)
          ((hdiffScal.const_mul (1 / 2 : ℝ)).fun_mul (g.differentiableAt_inv hx le_rfl hg1 μ α)),
        partialDeriv_mul μ (hdiffScal.const_mul (1 / 2 : ℝ))
          (g.differentiableAt_inv hx le_rfl hg1 μ α),
        partialDeriv_const_mul μ (1 / 2 : ℝ) hdiffScal]
    simp_rw [hE_eq x hx, mul_sub, Finset.sum_sub_distrib]
    have hinv_mc := g.covDerivTensor20_inv hx hg1 μ μ α
    unfold covDerivTensor20 at hinv_mc
    have hfactor :
        -(1 / 2 : ℝ) * g.scalarCurvature x * partialDeriv μ (fun y => g.inv y μ α) x -
        ∑ ρ : Fin n, g.christoffel μ μ ρ x * ((1 / 2 : ℝ) * g.scalarCurvature x * g.inv x ρ α) -
        ∑ ρ : Fin n, g.christoffel α μ ρ x * ((1 / 2 : ℝ) * g.scalarCurvature x * g.inv x μ ρ) =
        -((1 / 2 : ℝ) * g.scalarCurvature x) *
          (partialDeriv μ (fun y => g.inv y μ α) x +
            ∑ ρ : Fin n, g.christoffel μ μ ρ x * g.inv x ρ α +
            ∑ ρ : Fin n, g.christoffel α μ ρ x * g.inv x μ ρ) := by
      simp_rw [mul_add, Finset.mul_sum]
      have ha1 : ∑ ρ : Fin n, g.christoffel μ μ ρ x *
            ((1 / 2 : ℝ) * g.scalarCurvature x * g.inv x ρ α) =
          ∑ ρ : Fin n, (1 / 2 : ℝ) * g.scalarCurvature x *
            (g.christoffel μ μ ρ x * g.inv x ρ α) :=
        Finset.sum_congr rfl fun ρ _ => by ring
      have ha2 : ∑ ρ : Fin n, g.christoffel α μ ρ x *
            ((1 / 2 : ℝ) * g.scalarCurvature x * g.inv x μ ρ) =
          ∑ ρ : Fin n, (1 / 2 : ℝ) * g.scalarCurvature x *
            (g.christoffel α μ ρ x * g.inv x μ ρ) :=
        Finset.sum_congr rfl fun ρ _ => by ring
      rw [ha1, ha2]
      simp_rw [neg_mul, Finset.sum_neg_distrib]
      ring
    rw [hinv_mc, mul_zero] at hfactor
    linarith
  simp_rw [hterm, Finset.sum_sub_distrib] at hdivE
  rw [Finset.mul_sum]
  have hrhs :
      ∑ μ : Fin n, (1 / 2 : ℝ) * partialDeriv μ g.scalarCurvature x * g.inv x μ α =
        ∑ μ : Fin n, (1 / 2 : ℝ) * (g.inv x μ α * partialDeriv μ g.scalarCurvature x) :=
    Finset.sum_congr rfl fun μ _ => by ring
  linarith

private lemma covDerivTensor40_add {x : Fin n → ℝ}
    {S T : Fin n → Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ}
    {lam μ ν α β : Fin n}
    (hS : DifferentiableAt ℝ (S μ ν α β) x) (hT : DifferentiableAt ℝ (T μ ν α β) x) :
    g.covDerivTensor40 (fun p q r s y => S p q r s y + T p q r s y) lam μ ν α β x =
      g.covDerivTensor40 S lam μ ν α β x + g.covDerivTensor40 T lam μ ν α β x := by
  unfold covDerivTensor40
  rw [partialDeriv_add lam hS hT]
  simp_rw [mul_add, Finset.sum_add_distrib]
  ring

private lemma covDerivTensor40_sub {x : Fin n → ℝ}
    {S T : Fin n → Fin n → Fin n → Fin n → (Fin n → ℝ) → ℝ}
    {lam μ ν α β : Fin n}
    (hS : DifferentiableAt ℝ (S μ ν α β) x) (hT : DifferentiableAt ℝ (T μ ν α β) x) :
    g.covDerivTensor40 (fun p q r s y => S p q r s y - T p q r s y) lam μ ν α β x =
      g.covDerivTensor40 S lam μ ν α β x - g.covDerivTensor40 T lam μ ν α β x := by
  unfold covDerivTensor40
  rw [partialDeriv_sub lam hS hT]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

private lemma covDerivTensor40_inv_mul_14 {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    {T : Fin n → Fin n → (Fin n → ℝ) → ℝ} {lam μ ν α β : Fin n}
    (hT : DifferentiableAt ℝ (T ν α) x) :
    g.covDerivTensor40 (fun p q r s y => g.inv y p s * T q r y) lam μ ν α β x =
      g.inv x μ β * g.covDerivTensor20 (fun y q r => T q r y) lam ν α x := by
  unfold covDerivTensor40 covDerivTensor20
  rw [partialDeriv_mul lam (g.differentiableAt_inv hx le_rfl hg μ β) hT,
      g.partialDeriv_inv_eq_christoffel hx hg lam μ β]
  simp_rw [sub_mul, neg_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
  have h1 : ∑ τ : Fin n, g.christoffel μ lam τ x * g.inv x τ β * T ν α x =
      ∑ τ : Fin n, g.christoffel μ lam τ x * (g.inv x τ β * T ν α x) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ τ : Fin n, g.christoffel β lam τ x * g.inv x μ τ * T ν α x =
      ∑ τ : Fin n, g.christoffel β lam τ x * (g.inv x μ τ * T ν α x) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h3 : ∑ τ : Fin n, g.christoffel ν lam τ x * (g.inv x μ β * T τ α x) =
      ∑ τ : Fin n, g.inv x μ β * (g.christoffel ν lam τ x * T τ α x) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h4 : ∑ τ : Fin n, g.christoffel α lam τ x * (g.inv x μ β * T ν τ x) =
      ∑ τ : Fin n, g.inv x μ β * (g.christoffel α lam τ x * T ν τ x) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2, h3, h4]
  ring

private lemma covDerivTensor40_inv_mul_13 {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    {T : Fin n → Fin n → (Fin n → ℝ) → ℝ} {lam μ ν α β : Fin n}
    (hT : DifferentiableAt ℝ (T ν β) x) :
    g.covDerivTensor40 (fun p q r s y => g.inv y p r * T q s y) lam μ ν α β x =
      g.inv x μ α * g.covDerivTensor20 (fun y q s => T q s y) lam ν β x := by
  unfold covDerivTensor40 covDerivTensor20
  rw [partialDeriv_mul lam (g.differentiableAt_inv hx le_rfl hg μ α) hT,
      g.partialDeriv_inv_eq_christoffel hx hg lam μ α]
  simp_rw [sub_mul, neg_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
  have h1 : ∑ τ : Fin n, g.christoffel μ lam τ x * g.inv x τ α * T ν β x =
      ∑ τ : Fin n, g.christoffel μ lam τ x * (g.inv x τ α * T ν β x) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ τ : Fin n, g.christoffel α lam τ x * g.inv x μ τ * T ν β x =
      ∑ τ : Fin n, g.christoffel α lam τ x * (g.inv x μ τ * T ν β x) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h3 : ∑ τ : Fin n, g.christoffel ν lam τ x * (g.inv x μ α * T τ β x) =
      ∑ τ : Fin n, g.inv x μ α * (g.christoffel ν lam τ x * T τ β x) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h4 : ∑ τ : Fin n, g.christoffel β lam τ x * (g.inv x μ α * T ν τ x) =
      ∑ τ : Fin n, g.inv x μ α * (g.christoffel β lam τ x * T ν τ x) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2, h3, h4]
  ring

private lemma covDerivTensor40_inv_mul_24 {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    {T : Fin n → Fin n → (Fin n → ℝ) → ℝ} {lam μ ν α β : Fin n}
    (hT : DifferentiableAt ℝ (T μ α) x) :
    g.covDerivTensor40 (fun p q r s y => g.inv y q s * T p r y) lam μ ν α β x =
      g.inv x ν β * g.covDerivTensor20 (fun y p r => T p r y) lam μ α x := by
  unfold covDerivTensor40 covDerivTensor20
  rw [partialDeriv_mul lam (g.differentiableAt_inv hx le_rfl hg ν β) hT,
      g.partialDeriv_inv_eq_christoffel hx hg lam ν β]
  simp_rw [sub_mul, neg_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
  have h1 : ∑ τ : Fin n, g.christoffel ν lam τ x * g.inv x τ β * T μ α x =
      ∑ τ : Fin n, g.christoffel ν lam τ x * (g.inv x τ β * T μ α x) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ τ : Fin n, g.christoffel β lam τ x * g.inv x ν τ * T μ α x =
      ∑ τ : Fin n, g.christoffel β lam τ x * (g.inv x ν τ * T μ α x) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h3 : ∑ τ : Fin n, g.christoffel μ lam τ x * (g.inv x ν β * T τ α x) =
      ∑ τ : Fin n, g.inv x ν β * (g.christoffel μ lam τ x * T τ α x) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h4 : ∑ τ : Fin n, g.christoffel α lam τ x * (g.inv x ν β * T μ τ x) =
      ∑ τ : Fin n, g.inv x ν β * (g.christoffel α lam τ x * T μ τ x) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2, h3, h4]
  ring

private lemma covDerivTensor40_inv_mul_23 {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    {T : Fin n → Fin n → (Fin n → ℝ) → ℝ} {lam μ ν α β : Fin n}
    (hT : DifferentiableAt ℝ (T μ β) x) :
    g.covDerivTensor40 (fun p q r s y => g.inv y q r * T p s y) lam μ ν α β x =
      g.inv x ν α * g.covDerivTensor20 (fun y p s => T p s y) lam μ β x := by
  unfold covDerivTensor40 covDerivTensor20
  rw [partialDeriv_mul lam (g.differentiableAt_inv hx le_rfl hg ν α) hT,
      g.partialDeriv_inv_eq_christoffel hx hg lam ν α]
  simp_rw [sub_mul, neg_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
  have h1 : ∑ τ : Fin n, g.christoffel ν lam τ x * g.inv x τ α * T μ β x =
      ∑ τ : Fin n, g.christoffel ν lam τ x * (g.inv x τ α * T μ β x) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ τ : Fin n, g.christoffel α lam τ x * g.inv x ν τ * T μ β x =
      ∑ τ : Fin n, g.christoffel α lam τ x * (g.inv x ν τ * T μ β x) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h3 : ∑ τ : Fin n, g.christoffel μ lam τ x * (g.inv x ν α * T τ β x) =
      ∑ τ : Fin n, g.inv x ν α * (g.christoffel μ lam τ x * T τ β x) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h4 : ∑ τ : Fin n, g.christoffel β lam τ x * (g.inv x ν α * T μ τ x) =
      ∑ τ : Fin n, g.inv x ν α * (g.christoffel β lam τ x * T μ τ x) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2, h3, h4]
  ring

private lemma covDerivTensor40_smul_inv_13_24 {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    {f : (Fin n → ℝ) → ℝ} (hf : DifferentiableAt ℝ f x) (lam μ ν α β : Fin n) :
    g.covDerivTensor40 (fun p q r s y => f y * (g.inv y p r * g.inv y q s)) lam μ ν α β x =
      partialDeriv lam f x * (g.inv x μ α * g.inv x ν β) := by
  have hdi1 := g.differentiableAt_inv hx le_rfl hg μ α
  have hdi2 := g.differentiableAt_inv hx le_rfl hg ν β
  unfold covDerivTensor40
  rw [partialDeriv_mul lam hf (hdi1.fun_mul hdi2), partialDeriv_mul lam hdi1 hdi2,
      g.partialDeriv_inv_eq_christoffel hx hg lam μ α,
      g.partialDeriv_inv_eq_christoffel hx hg lam ν β]
  simp only [mul_add, mul_sub, sub_mul, neg_mul, mul_neg, Finset.mul_sum, Finset.sum_mul]
  have h1 : ∑ τ : Fin n, f x * (g.christoffel μ lam τ x * g.inv x τ α * g.inv x ν β) =
      ∑ τ : Fin n, g.christoffel μ lam τ x * (f x * (g.inv x τ α * g.inv x ν β)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ τ : Fin n, f x * (g.christoffel α lam τ x * g.inv x μ τ * g.inv x ν β) =
      ∑ τ : Fin n, g.christoffel α lam τ x * (f x * (g.inv x μ τ * g.inv x ν β)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h3 : ∑ τ : Fin n, f x * (g.inv x μ α * (g.christoffel ν lam τ x * g.inv x τ β)) =
      ∑ τ : Fin n, g.christoffel ν lam τ x * (f x * (g.inv x μ α * g.inv x τ β)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h4 : ∑ τ : Fin n, f x * (g.inv x μ α * (g.christoffel β lam τ x * g.inv x ν τ)) =
      ∑ τ : Fin n, g.christoffel β lam τ x * (f x * (g.inv x μ α * g.inv x ν τ)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2, h3, h4]
  ring

private lemma covDerivTensor40_smul_inv_14_23 {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    {f : (Fin n → ℝ) → ℝ} (hf : DifferentiableAt ℝ f x) (lam μ ν α β : Fin n) :
    g.covDerivTensor40 (fun p q r s y => f y * (g.inv y p s * g.inv y q r)) lam μ ν α β x =
      partialDeriv lam f x * (g.inv x μ β * g.inv x ν α) := by
  have hdi1 := g.differentiableAt_inv hx le_rfl hg μ β
  have hdi2 := g.differentiableAt_inv hx le_rfl hg ν α
  unfold covDerivTensor40
  rw [partialDeriv_mul lam hf (hdi1.fun_mul hdi2), partialDeriv_mul lam hdi1 hdi2,
      g.partialDeriv_inv_eq_christoffel hx hg lam μ β,
      g.partialDeriv_inv_eq_christoffel hx hg lam ν α]
  simp only [mul_add, mul_sub, sub_mul, neg_mul, mul_neg, Finset.mul_sum, Finset.sum_mul]
  have h1 : ∑ τ : Fin n, f x * (g.christoffel μ lam τ x * g.inv x τ β * g.inv x ν α) =
      ∑ τ : Fin n, g.christoffel μ lam τ x * (f x * (g.inv x τ β * g.inv x ν α)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ τ : Fin n, f x * (g.christoffel β lam τ x * g.inv x μ τ * g.inv x ν α) =
      ∑ τ : Fin n, g.christoffel β lam τ x * (f x * (g.inv x μ τ * g.inv x ν α)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h3 : ∑ τ : Fin n, f x * (g.inv x μ β * (g.christoffel ν lam τ x * g.inv x τ α)) =
      ∑ τ : Fin n, g.christoffel ν lam τ x * (f x * (g.inv x μ β * g.inv x τ α)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h4 : ∑ τ : Fin n, f x * (g.inv x μ β * (g.christoffel α lam τ x * g.inv x ν τ)) =
      ∑ τ : Fin n, g.christoffel α lam τ x * (f x * (g.inv x μ β * g.inv x ν τ)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2, h3, h4]
  ring

/-- Vanishing divergence of the double-dual Riemann tensor (`C^3` metric):
`∑ μ, ∇_μ P^{μναβ} = 0`. -/
theorem div_doubleDualRiemann_zero {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 3)
    (ν α β : Fin n) :
    ∑ μ : Fin n, g.covDerivTensor40 g.doubleDualRiemann μ μ ν α β x = 0 := by
  have hg1 : g.IsSmooth 1 := fun p q => (hg p q).of_le (by norm_num)
  have h12 : (1 + 2 : WithTop ℕ∞) = 3 := by norm_num
  have hdiffInv : ∀ p q : Fin n, DifferentiableAt ℝ (fun y => g.inv y p q) x :=
    fun p q => g.differentiableAt_inv hx le_rfl hg1 p q
  have hdiffR : ∀ a b c d : Fin n, DifferentiableAt ℝ (g.riemannLower a b c d) x :=
    fun a b c d => differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl
      (g.contDiffOn_riemannLower (k := 1) (h12.symm ▸ hg) a b c d)
  have hdiffRU : ∀ p q r s : Fin n, DifferentiableAt ℝ (g.riemannUpper p q r s) x :=
    fun p q r s => DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
      DifferentiableAt.fun_sum fun c _ => DifferentiableAt.fun_sum fun d _ =>
        ((((hdiffInv p a).fun_mul (hdiffInv q b)).fun_mul (hdiffInv r c)).fun_mul
          (hdiffInv s d)).fun_mul (hdiffR a b c d)
  have hdiffRic : ∀ p q : Fin n, DifferentiableAt ℝ (g.ricci p q) x :=
    fun p q => differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl
      (g.contDiffOn_ricci (k := 1) (h12.symm ▸ hg) p q)
  have hdiffRicU : ∀ p q : Fin n, DifferentiableAt ℝ (g.ricciUpper p q) x :=
    fun p q => DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
      ((hdiffInv p a).fun_mul (hdiffInv q b)).fun_mul (hdiffRic a b)
  have hdiffScal : DifferentiableAt ℝ g.scalarCurvature x :=
    differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl
      (g.contDiffOn_scalarCurvature (k := 1) (h12.symm ▸ hg))
  have hcovP : ∀ lam μ : Fin n,
      g.covDerivTensor40 g.doubleDualRiemann lam μ ν α β x =
        g.covDerivTensor40 g.riemannUpper lam μ ν α β x +
        g.inv x μ β * g.covDerivTensor20 (fun y p q => g.ricciUpper p q y) lam ν α x -
        g.inv x μ α * g.covDerivTensor20 (fun y p q => g.ricciUpper p q y) lam ν β x -
        g.inv x ν β * g.covDerivTensor20 (fun y p q => g.ricciUpper p q y) lam μ α x +
        g.inv x ν α * g.covDerivTensor20 (fun y p q => g.ricciUpper p q y) lam μ β x +
        (1 / 2 : ℝ) * partialDeriv lam g.scalarCurvature x *
          (g.inv x μ α * g.inv x ν β - g.inv x μ β * g.inv x ν α) := by
    intro lam μ
    have hP_eq : g.doubleDualRiemann =
        fun p q r s y =>
          (g.riemannUpper p q r s y +
            (((g.inv y p s * g.ricciUpper q r y - g.inv y p r * g.ricciUpper q s y) -
              g.inv y q s * g.ricciUpper p r y) + g.inv y q r * g.ricciUpper p s y)) +
          (((1 / 2 : ℝ) * g.scalarCurvature y) * (g.inv y p r * g.inv y q s) -
           ((1 / 2 : ℝ) * g.scalarCurvature y) * (g.inv y p s * g.inv y q r)) := by
      funext p q r s y; unfold doubleDualRiemann; ring
    have hf : DifferentiableAt ℝ (fun y => (1 / 2 : ℝ) * g.scalarCurvature y) x :=
      hdiffScal.const_mul (1 / 2 : ℝ)
    have hd1 := (hdiffInv μ β).fun_mul (hdiffRicU ν α)
    have hd2 := (hdiffInv μ α).fun_mul (hdiffRicU ν β)
    have hd3 := (hdiffInv ν β).fun_mul (hdiffRicU μ α)
    have hd4 := (hdiffInv ν α).fun_mul (hdiffRicU μ β)
    have hd5 := hf.fun_mul ((hdiffInv μ α).fun_mul (hdiffInv ν β))
    have hd6 := hf.fun_mul ((hdiffInv μ β).fun_mul (hdiffInv ν α))
    rw [hP_eq,
        g.covDerivTensor40_add ((hdiffRU μ ν α β).fun_add (((hd1.fun_sub hd2).fun_sub hd3).fun_add hd4))
          (hd5.fun_sub hd6),
        g.covDerivTensor40_add (hdiffRU μ ν α β) (((hd1.fun_sub hd2).fun_sub hd3).fun_add hd4),
        g.covDerivTensor40_add ((hd1.fun_sub hd2).fun_sub hd3) hd4,
        g.covDerivTensor40_sub (hd1.fun_sub hd2) hd3,
        g.covDerivTensor40_sub hd1 hd2,
        g.covDerivTensor40_sub hd5 hd6,
        g.covDerivTensor40_inv_mul_14 hx hg1 (hdiffRicU ν α),
        g.covDerivTensor40_inv_mul_13 hx hg1 (hdiffRicU ν β),
        g.covDerivTensor40_inv_mul_24 hx hg1 (hdiffRicU μ α),
        g.covDerivTensor40_inv_mul_23 hx hg1 (hdiffRicU μ β),
        g.covDerivTensor40_smul_inv_13_24 hx hg1 hf lam μ ν α β,
        g.covDerivTensor40_smul_inv_14_23 hx hg1 hf lam μ ν α β,
        partialDeriv_const_mul lam (1 / 2 : ℝ) hdiffScal]
    ring
  simp only [hcovP, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [g.div_riemannUpper_eq hx hg ν α β, g.div_ricciUpper_eq hx hg α, g.div_ricciUpper_eq hx hg β]
  have hsym1 :
      ∑ μ : Fin n, g.inv x μ β * g.covDerivTensor20 (fun y p q => g.ricciUpper p q y) μ ν α x =
        ∑ d : Fin n, g.inv x β d * g.covDerivTensor20 (fun y p q => g.ricciUpper p q y) d ν α x :=
    Finset.sum_congr rfl fun μ _ => by rw [g.inv_symm_apply hx μ β]
  have hsym2 :
      ∑ μ : Fin n, g.inv x μ α * g.covDerivTensor20 (fun y p q => g.ricciUpper p q y) μ ν β x =
        ∑ c : Fin n, g.inv x α c * g.covDerivTensor20 (fun y p q => g.ricciUpper p q y) c ν β x :=
    Finset.sum_congr rfl fun μ _ => by rw [g.inv_symm_apply hx μ α]
  have hscal_split :
      ∑ μ : Fin n, (1 / 2 : ℝ) * partialDeriv μ g.scalarCurvature x *
          (g.inv x μ α * g.inv x ν β - g.inv x μ β * g.inv x ν α) =
        g.inv x ν β * ((1 / 2 : ℝ) * ∑ μ : Fin n, g.inv x μ α * partialDeriv μ g.scalarCurvature x) -
        g.inv x ν α * ((1 / 2 : ℝ) * ∑ μ : Fin n, g.inv x μ β * partialDeriv μ g.scalarCurvature x) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun μ _ => by ring
  rw [hsym1, hsym2, hscal_split]
  ring

/-! ### 2. Covariant Hessian -/

/-- Covariant Hessian of a scalar field `φ`:
`(∇_ν ∇_β φ)(x) = ∂_ν ∂_β φ(x) - ∑ λ, Γ^λ_{νβ}(x) ∂_λ φ(x)`. -/
noncomputable def hessian (φ : (Fin n → ℝ) → ℝ) (ν β : Fin n) (x : Fin n → ℝ) : ℝ :=
  partialDeriv ν (partialDeriv β φ) x -
    ∑ lam : Fin n, g.christoffel lam ν β x * partialDeriv lam φ x

end MetricField

end PseudoRiemannian
