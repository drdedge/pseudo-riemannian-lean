import PseudoRiemannian.Basic.RicciEinstein
import PseudoRiemannian.Integral.ParamCalculus
import PseudoRiemannian.Matter.CosmologyMatter
import PseudoRiemannian.Solutions.GaussBonnetSolutions

/-!
# Double-Dual Riemann Tensor, Covariant Hessian, and FLRW Lapse Contractions

This file develops the geometric tensor building blocks for scalar-tensor / Horndeski gravity:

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
3. **FLRW with lapse `N(t)` and homogeneous `φ(t)` evaluations**:
   * `flrwLapse_einstein_gradPhi_sq`
   * `flrwLapse_doubleDual_gradPhi_hessPhi`
   * `flrwLapse_gaussBonnetDensity`
   * `flrwLapse_vol_gaussBonnetDensity`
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

/-! ## 3. FLRW with Lapse `N(t)` and Homogeneous `φ(t)` Evaluations -/

section FLRWLapseEvaluations

variable {a N : ℝ → ℝ} {k : ℝ} {ha : ContDiff ℝ 2 a} {hN : ContDiff ℝ 2 N}

private lemma diffAt_of_cd2_dd {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    DifferentiableAt ℝ f t :=
  (hf.differentiable (by norm_num)).differentiableAt

private lemma diffAt_deriv_of_cd2_dd {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    DifferentiableAt ℝ (deriv f) t := by
  have h1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  exact (h1.differentiable one_ne_zero).differentiableAt

private lemma iteratedDeriv_two_dd (f : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv 2 f t = deriv (deriv f) t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma partialDeriv_hom_zero {φ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hφ : DifferentiableAt ℝ φ (x 0)) :
    partialDeriv (0 : Fin 4) (fun y : Fin 4 → ℝ => φ (y 0)) x = deriv φ (x 0) := by
  simpa using partialDeriv_comp_coord (n := 4) 0 0 hφ

private lemma partialDeriv_hom_succ (φ : ℝ → ℝ) (i : Fin 3) (x : Fin 4 → ℝ) :
    partialDeriv i.succ (fun y : Fin 4 → ℝ => φ (y 0)) x = 0 := by
  by_cases hd : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => φ (y 0)) x
  · let e : Fin 4 → ℝ := Pi.single i.succ (1 : ℝ)
    have hcurve : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
      have h1 : HasDerivAt (fun _ : ℝ => x) (0 : Fin 4 → ℝ) 0 := hasDerivAt_const 0 x
      have h2 : HasDerivAt (fun t : ℝ => t • e) ((1 : ℝ) • e) 0 := (hasDerivAt_id (0 : ℝ)).smul_const e
      have h3 := h1.fun_add h2
      simpa only [zero_add, one_smul] using h3
    have hfd : HasFDerivAt (fun y : Fin 4 → ℝ => φ (y 0))
        (fderiv ℝ (fun y : Fin 4 → ℝ => φ (y 0)) x) (x + (0 : ℝ) • e) := by
      simpa only [zero_smul, add_zero] using hd.hasFDerivAt
    have hcomp : HasDerivAt ((fun y : Fin 4 → ℝ => φ (y 0)) ∘ fun t : ℝ => x + t • e)
        ((fderiv ℝ (fun y : Fin 4 → ℝ => φ (y 0)) x) e) 0 :=
      hfd.comp_hasDerivAt 0 hcurve
    have hconst : ((fun y : Fin 4 → ℝ => φ (y 0)) ∘ fun t : ℝ => x + t • e) = fun _ => φ (x 0) := by
      ext t
      simp [e]
    rw [hconst] at hcomp
    exact hcomp.unique (hasDerivAt_const (0 : ℝ) (φ (x 0)))
  · rw [partialDeriv, fderiv_zero_of_not_differentiableAt hd]
    rfl

/-- Einstein tensor contracted with `(∇φ)(∇φ)` for a homogeneous scalar field `φ(t)` on
4D FLRW spacetime with lapse `N(t)`:
`G^{μν} ∂_μ φ ∂_ν φ = 3 (a'² + k N²) (φ')² / (N⁴ a²)`. -/
theorem flrwLapse_einstein_gradPhi_sq {φ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain)
    (hφ : DifferentiableAt ℝ φ (x 0)) :
    ∑ μ : Fin 4, ∑ ν : Fin 4,
        (flrwLapseMetric a N k ha hN).toMetricField.einsteinUpper μ ν x *
          partialDeriv μ (fun y => φ (y 0)) x *
          partialDeriv ν (fun y => φ (y 0)) x =
      3 * (deriv a (x 0) ^ 2 + k * N (x 0) ^ 2) * deriv φ (x 0) ^ 2 /
        (N (x 0) ^ 4 * a (x 0) ^ 2) := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  rw [Fin.sum_univ_succ]
  have hrest_μ :
      ∑ i : Fin 3, ∑ ν : Fin 4,
          (flrwLapseMetric a N k ha hN).toMetricField.einsteinUpper i.succ ν x *
            partialDeriv i.succ (fun y => φ (y 0)) x *
            partialDeriv ν (fun y => φ (y 0)) x = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun ν _ => by
      rw [partialDeriv_hom_succ φ i x, mul_zero, zero_mul]
  rw [hrest_μ, add_zero, Fin.sum_univ_succ]
  have hrest_ν :
      ∑ j : Fin 3,
          (flrwLapseMetric a N k ha hN).toMetricField.einsteinUpper 0 j.succ x *
            partialDeriv 0 (fun y => φ (y 0)) x *
            partialDeriv j.succ (fun y => φ (y 0)) x = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [partialDeriv_hom_succ φ j x, mul_zero]
  rw [hrest_ν, add_zero, partialDeriv_hom_zero hφ]
  have hG00 :
      (flrwLapseMetric a N k ha hN).toMetricField.einsteinUpper 0 0 x =
        (N (x 0) ^ 4)⁻¹ * (flrwLapseMetric a N k ha hN).toMetricField.einstein 0 0 x := by
    unfold MetricField.einsteinUpper
    rw [Fin.sum_univ_succ]
    have hrest_α :
        ∑ i : Fin 3, ∑ β : Fin 4,
            (flrwLapseMetric a N k ha hN).toMetricField.inv x 0 i.succ *
              (flrwLapseMetric a N k ha hN).toMetricField.inv x 0 β *
              (flrwLapseMetric a N k ha hN).toMetricField.einstein i.succ β x = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun β _ => by
        rw [(flrwLapseMetric a N k ha hN).toMetricField_inv_0i hx i, zero_mul, zero_mul]
    rw [hrest_α, add_zero, Fin.sum_univ_succ]
    have hrest_β :
        ∑ j : Fin 3,
            (flrwLapseMetric a N k ha hN).toMetricField.inv x 0 0 *
              (flrwLapseMetric a N k ha hN).toMetricField.inv x 0 j.succ *
              (flrwLapseMetric a N k ha hN).toMetricField.einstein 0 j.succ x = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [(flrwLapseMetric a N k ha hN).toMetricField_inv_0i hx j, mul_zero, zero_mul]
    rw [hrest_β, add_zero, (flrwLapseMetric a N k ha hN).toMetricField_inv_00 hx]
    change (-1 / N (x 0) ^ 2) * (-1 / N (x 0) ^ 2) * _ = _
    field_simp [hN0]
  rw [hG00, flrwLapse_einstein_00 hx]
  field_simp [hN0, ha0]

/-! ### Complete Riemann & Ricci components of `flrwLapseMetric` -/

private lemma flrwLapse_h_eq_unit (x : Fin 4 → ℝ) (i j : Fin 3) :
    (flrwLapseMetric a N k ha hN).h x i j =
      (flrwLapseMetric a (fun _ => 1) k ha contDiff_const).h x i j := by
  rw [← LapseMetric.toMetricField_val_ij, ← LapseMetric.toMetricField_val_ij,
      flrwLapseMetric_toMetricField, flrwLapseMetric_toMetricField]
  simp only [DiagonalMetric.toMetricField, flrwLapseDiag, Matrix.diagonal_apply]
  split_ifs with hij
  · fin_cases i <;> rfl
  · rfl

private lemma flrwLapse_riemann_0i0j_dd {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) (i j : Fin 3) :
    (flrwLapseMetric a N k ha hN).toMetricField.riemann 0 i.succ 0 j.succ x =
      (iteratedDeriv 2 a (x 0) / (a (x 0) * N (x 0) ^ 2) -
        deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3)) *
        (flrwLapseMetric a N k ha hN).h x i j := by
  let lm := flrwLapseMetric a N k ha hN
  have hg1 : lm.toMetricField.IsSmooth 1 :=
    fun μ ν => (flrwLapseMetric_isSmooth (ha := ha) (hN := hN) μ ν).of_le (by norm_num)
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hpdN_spatial : ∀ y ∈ lm.domain, ∀ p : Fin 3, partialDeriv p.succ lm.N y = 0 :=
    fun y _ p => partialDeriv_hom_succ N p y
  have hpdN0 : partialDeriv 0 lm.N x = deriv N (x 0) :=
    partialDeriv_hom_zero (diffAt_of_cd2_dd hN (x 0))
  have hchr00i : ∀ y ∈ lm.domain, ∀ p : Fin 3, lm.toMetricField.christoffel 0 0 p.succ y = 0 := by
    intro y hy p
    rw [lm.christoffel_00i hy hg1 p, hpdN_spatial y hy p, zero_div]
  have hchr0i0 : ∀ y ∈ lm.domain, ∀ p : Fin 3, lm.toMetricField.christoffel 0 p.succ 0 y = 0 := by
    intro y hy p
    rw [lm.christoffel_0i0 hy hg1 p, hpdN_spatial y hy p, zero_div]
  have hpd2 : partialDeriv j.succ (lm.toMetricField.christoffel 0 0 i.succ) x = 0 := by
    rw [partialDeriv_congr_on j.succ lm.isOpen_domain hx (fun y hy => hchr00i y hy i)]
    exact partialDeriv_const j.succ 0 x
  have hN_apply : ∀ z : Fin 4 → ℝ, lm.N z = N (z 0) := fun _ => rfl
  have hchr0ji : ∀ y ∈ lm.domain, ∀ p q : Fin 3,
      lm.toMetricField.christoffel 0 q.succ p.succ y =
        (deriv a (y 0) / (N (y 0) ^ 2 * a (y 0))) * lm.h y p q := by
    intro y hy p q
    rw [lm.christoffel_0ij hy q p, flrwLapseMetric_extCurv hy q p, lm.h_symm_apply hy q p,
        hN_apply]
    have hNy : N (y 0) ≠ 0 := ne_of_gt hy.1
    field_simp [hNy]
  have hpd1 : partialDeriv 0 (lm.toMetricField.christoffel 0 j.succ i.succ) x =
      ((deriv a (x 0) ^ 2 + a (x 0) * deriv (deriv a) (x 0)) / (a (x 0) ^ 2 * N (x 0) ^ 2) -
        2 * deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3)) * lm.h x i j := by
    rw [partialDeriv_congr_on 0 lm.isOpen_domain hx (fun y hy => hchr0ji y hy i j)]
    have hratio : HasDerivAt (fun t => deriv a t / (N t ^ 2 * a t))
        ((deriv (deriv a) (x 0) * (N (x 0) ^ 2 * a (x 0)) -
          deriv a (x 0) * (2 * N (x 0) * deriv N (x 0) * a (x 0) + N (x 0) ^ 2 * deriv a (x 0))) /
          (N (x 0) ^ 2 * a (x 0)) ^ 2) (x 0) := by
      have hden : HasDerivAt (fun t => N t ^ 2 * a t)
          (2 * N (x 0) * deriv N (x 0) * a (x 0) + N (x 0) ^ 2 * deriv a (x 0)) (x 0) := by
        convert ((diffAt_of_cd2_dd hN (x 0)).hasDerivAt.pow 2).mul
          (diffAt_of_cd2_dd ha (x 0)).hasDerivAt using 1
        simp only [Pi.pow_apply]
        ring
      exact (diffAt_deriv_of_cd2_dd ha (x 0)).hasDerivAt.div hden
        (mul_ne_zero (pow_ne_zero 2 hN0) ha0)
    have hdiff_ratio : DifferentiableAt ℝ (fun y : Fin 4 → ℝ =>
        deriv a (y 0) / (N (y 0) ^ 2 * a (y 0))) x :=
      DifferentiableAt.comp (g := fun t : ℝ => deriv a t / (N t ^ 2 * a t))
        (f := fun y : Fin 4 → ℝ => y 0) x hratio.differentiableAt (differentiableAt_apply 0 x)
    have hdiff_h : DifferentiableAt ℝ (fun y => lm.h y i j) x :=
      differentiableAt_of_contDiffOn lm.isOpen_domain hx le_rfl (lm.contDiffOn_h hg1 i j)
    have hpd_h : partialDeriv 0 (fun y => lm.h y i j) x =
        2 * (deriv a (x 0) / a (x 0)) * lm.h x i j := by
      have hK := flrwLapseMetric_extCurv hx i j
      unfold LapseMetric.extCurv at hK
      have hK' := congrArg (fun z => 2 * N (x 0) * z) hK
      change 2 * N (x 0) * (1 / (2 * N (x 0)) * partialDeriv 0 (fun y => lm.h y i j) x) =
        2 * N (x 0) * (deriv a (x 0) / (N (x 0) * a (x 0)) * lm.h x i j) at hK'
      have hl : 2 * N (x 0) * (1 / (2 * N (x 0)) * partialDeriv 0 (fun y => lm.h y i j) x) =
          partialDeriv 0 (fun y => lm.h y i j) x := by field_simp [hN0]
      rw [hl] at hK'
      rw [hK']
      field_simp [hN0, ha0]
    rw [partialDeriv_mul 0 hdiff_ratio hdiff_h,
        partialDeriv_comp_coord (n := 4) (φ := fun t => deriv a t / (N t ^ 2 * a t)) 0 0
          hratio.differentiableAt,
        hratio.deriv, hpd_h]
    simp only [↓reduceIte]
    field_simp [hN0, ha0]
    ring
  unfold MetricField.riemann
  rw [Fin.sum_univ_succ (n := 3), Fin.sum_univ_succ (n := 3), hpd1, hpd2,
      lm.christoffel_000 hx hg1, hpdN0, hchr0ji x hx i j, hchr0i0 x hx j, hN_apply]
  have hsum1 : ∑ p : Fin 3, lm.toMetricField.christoffel 0 0 p.succ x *
      lm.toMetricField.christoffel p.succ j.succ i.succ x = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [hchr00i x hx p, zero_mul]
  have hsum2 : ∑ p : Fin 3, lm.toMetricField.christoffel 0 j.succ p.succ x *
      lm.toMetricField.christoffel p.succ 0 i.succ x =
      (deriv a (x 0) ^ 2 / (a (x 0) ^ 2 * N (x 0) ^ 2)) * lm.h x i j := by
    calc
      ∑ p : Fin 3, lm.toMetricField.christoffel 0 j.succ p.succ x *
          lm.toMetricField.christoffel p.succ 0 i.succ x
        = ∑ p : Fin 3, ((deriv a (x 0) / (N (x 0) ^ 2 * a (x 0))) * lm.h x p j) *
            (N (x 0) * (if p = i then deriv a (x 0) / (N (x 0) * a (x 0)) else 0)) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hchr0ji x hx p j, lm.christoffel_i0j hx p i, flrwLapseMetric_extCurvMixed hx p i]
          rfl
      _ = (deriv a (x 0) / (N (x 0) ^ 2 * a (x 0))) * lm.h x i j *
            (N (x 0) * (deriv a (x 0) / (N (x 0) * a (x 0)))) := by
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      _ = (deriv a (x 0) ^ 2 / (a (x 0) ^ 2 * N (x 0) ^ 2)) * lm.h x i j := by
          field_simp [hN0, ha0]
  rw [hsum1, hsum2, iteratedDeriv_two_dd]
  field_simp [hN0, ha0]
  ring

private lemma flrwLapse_riemann_0ijk {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) (i j l : Fin 3) :
    (flrwLapseMetric a N k ha hN).toMetricField.riemann 0 i.succ j.succ l.succ x = 0 := by
  let lm := flrwLapseMetric a N k ha hN
  have hg2 : lm.toMetricField.IsSmooth 2 := flrwLapseMetric_isSmooth (ha := ha) (hN := hN)
  have hx_slice : Fin.tail x ∈ (lm.sliceMetric (x 0)).domain := lm.mem_sliceMetric_domain hx
  have hslice_sm : (lm.sliceMetric (x 0)).IsSmooth 1 :=
    lm.sliceMetric_isSmooth (fun p q => (hg2 p q).of_le (by norm_num)) (x 0)
  have hcov_zero : ∀ q p r : Fin 3,
      (lm.sliceMetric (x 0)).covDerivTensor02
        (fun z u v => lm.extCurv u v (Fin.cons (x 0) z)) q p r (Fin.tail x) = 0 := by
    intro q p r
    let c : ℝ := deriv a (x 0) / (N (x 0) * a (x 0))
    have hcongr : ∀ z ∈ (lm.sliceMetric (x 0)).domain, ∀ u v : Fin 3,
        lm.extCurv u v (Fin.cons (x 0) z) = c * (lm.sliceMetric (x 0)).val z u v := by
      intro z hz u v
      have hz' : Fin.cons (x 0) z ∈ lm.domain := hz
      simpa [c, LapseMetric.sliceMetric] using flrwLapseMetric_extCurv hz' u v
    have hsmul := (lm.sliceMetric (x 0)).covDerivTensor02_smul_metric hx_slice hslice_sm
      (differentiableAt_const c) q p r
    rw [partialDeriv_const, zero_mul] at hsmul
    unfold MetricField.covDerivTensor02 at hsmul ⊢
    rw [partialDeriv_congr_on q (lm.sliceMetric (x 0)).isOpen_domain hx_slice
      (fun z hz => hcongr z hz p r)]
    simp_rw [hcongr (Fin.tail x) hx_slice]
    exact hsmul
  rw [lm.codazzi_equation_riemann hx hg2 i j l, hcov_zero l i j, hcov_zero j i l, sub_self,
      mul_zero]

private lemma flrwLapse_riemann_ijkl_diff {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) (i j p q : Fin 3) :
    (flrwLapseMetric a N k ha hN).toMetricField.riemann i.succ j.succ p.succ q.succ x =
      (flrw a k ha).riemann i.succ j.succ p.succ q.succ x +
        ((deriv a (x 0) / (N (x 0) * a (x 0))) ^ 2 - (deriv a (x 0) / a (x 0)) ^ 2) *
          ((if i = p then (flrwLapseMetric a N k ha hN).h x j q else 0) -
           (if i = q then (flrwLapseMetric a N k ha hN).h x j p else 0)) := by
  let lm := flrwLapseMetric a N k ha hN
  let lm1 := flrwLapseMetric a (fun _ => 1) k ha contDiff_const
  have hx1 : x ∈ lm1.domain := ⟨zero_lt_one, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩
  have hslice_eq : lm.sliceMetric (x 0) = lm1.sliceMetric (x 0) := by
    cases h1 : lm.sliceMetric (x 0)
    cases h2 : lm1.sliceMetric (x 0)
    have hdom : (lm.sliceMetric (x 0)).domain = (lm1.sliceMetric (x 0)).domain := by
      ext z
      simp only [LapseMetric.sliceMetric, lm, lm1, flrwLapseMetric, flrwLapseDiag, flrwLapseDomain,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, h⟩ => ⟨zero_lt_one, h⟩, fun ⟨_, h⟩ => ⟨hx.1, h⟩⟩
    have hval : (lm.sliceMetric (x 0)).val = (lm1.sliceMetric (x 0)).val := by
      funext z u v
      exact flrwLapse_h_eq_unit (Fin.cons (x 0) z) u v
    rw [h1, h2] at hdom hval
    cases hdom; cases hval; rfl
  have hg_lm := lm.gauss_equation_riemann hx (flrwLapseMetric_isSmooth (ha := ha) (hN := hN)) i j p q
  have hg_lm1 := lm1.gauss_equation_riemann hx1
    (flrwLapseMetric_isSmooth (ha := ha) (hN := contDiff_const)) i j p q
  rw [flrwLapseMetric_extCurvMixed hx i q, flrwLapseMetric_extCurv hx j p,
      flrwLapseMetric_extCurvMixed hx i p, flrwLapseMetric_extCurv hx j q] at hg_lm
  rw [flrwLapseMetric_extCurvMixed hx1 i q, flrwLapseMetric_extCurv hx1 j p,
      flrwLapseMetric_extCurvMixed hx1 i p, flrwLapseMetric_extCurv hx1 j q,
      show lm1.toMetricField = flrw a k ha from flrwLapseMetric_unit_toMetricField] at hg_lm1
  have hh_jp : (flrwLapseMetric a (fun _ => 1) k ha contDiff_const).h x j p =
      (flrwLapseMetric a N k ha hN).h x j p := (flrwLapse_h_eq_unit x j p).symm
  have hh_jq : (flrwLapseMetric a (fun _ => 1) k ha contDiff_const).h x j q =
      (flrwLapseMetric a N k ha hN).h x j q := (flrwLapse_h_eq_unit x j q).symm
  rw [← hslice_eq, hh_jp, hh_jq] at hg_lm1
  rw [hg_lm, hg_lm1]
  split_ifs <;> ring

private lemma flrwLapse_riemann_eq_zero_of_ne {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) {ρ σ μ ν : Fin 4}
    (h : ¬((ρ ≠ σ) ∧ ((ρ = μ ∧ σ = ν) ∨ (ρ = ν ∧ σ = μ)))) :
    (flrwLapseMetric a N k ha hN).toMetricField.riemann ρ σ μ ν x = 0 := by
  let lm := flrwLapseMetric a N k ha hN
  let d := flrwLapseDiag a N k ha hN
  have hd_eq : lm.toMetricField = d.toMetricField := flrwLapseMetric_toMetricField a N k ha hN
  have hsm : d.toMetricField.IsSmooth 2 := flrwLapse_isSmooth ha hN
  have hdom : x ∈ d.domain := hx
  have hx_flrw : x ∈ flrwDomain a k := ⟨hx.2.1, hx.2.2.2.1, hx.2.2.1, hx.2.2.2.2⟩
  by_cases hρσ : ρ = σ
  · subst hρσ; rw [hd_eq]; exact d.riemann_diag_first_eq_zero hdom hsm ρ μ ν
  by_cases hμν : μ = ν
  · subst hμν; rw [hd_eq]; exact d.riemann_diag_self_zero ρ σ μ x
  cases ρ using Fin.cases with
  | zero =>
    cases σ using Fin.cases with
    | zero => exact absurd rfl hρσ
    | succ i =>
      cases μ using Fin.cases with
      | zero =>
        cases ν using Fin.cases with
        | zero => exact absurd rfl hμν
        | succ j =>
          have hij : i ≠ j := by
            intro heq; subst heq; exact h ⟨hρσ, Or.inl ⟨rfl, rfl⟩⟩
          rw [flrwLapse_riemann_0i0j_dd hx i j]
          have hh0 : lm.h x i j = 0 := by
            rw [← LapseMetric.toMetricField_val_ij, hd_eq]
            exact d.toMetricField_val_offDiag x (fun heq => hij (Fin.succ_injective _ heq))
          rw [hh0, mul_zero]
      | succ j =>
        cases ν using Fin.cases with
        | zero =>
          have hij : i ≠ j := by
            intro heq; subst heq; exact h ⟨hρσ, Or.inr ⟨rfl, rfl⟩⟩
          rw [lm.toMetricField.riemann_antisymm_last, flrwLapse_riemann_0i0j_dd hx i j]
          have hh0 : lm.h x i j = 0 := by
            rw [← LapseMetric.toMetricField_val_ij, hd_eq]
            exact d.toMetricField_val_offDiag x (fun heq => hij (Fin.succ_injective _ heq))
          rw [hh0, mul_zero, neg_zero]
        | succ l => exact flrwLapse_riemann_0ijk hx i j l
  | succ i =>
    cases σ using Fin.cases with
    | zero =>
      rw [hd_eq, d.riemann_diag_swap_first hdom hsm 0 i.succ μ ν, ← hd_eq]
      have h' : ¬(((0 : Fin 4) ≠ i.succ) ∧
          (((0 : Fin 4) = μ ∧ i.succ = ν) ∨ ((0 : Fin 4) = ν ∧ i.succ = μ))) := by
        rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact h ⟨hρσ, Or.inr ⟨h2, h1⟩⟩
        · exact h ⟨hρσ, Or.inl ⟨h2, h1⟩⟩
      -- Recurse on `(0, i.succ, μ, ν)` directly via cases on `μ, ν`
      cases μ using Fin.cases with
      | zero =>
        cases ν using Fin.cases with
        | zero => exact absurd rfl hμν
        | succ j =>
          have hij : i ≠ j := by
            intro heq; subst heq; exact h' ⟨Fin.succ_ne_zero i |>.symm, Or.inl ⟨rfl, rfl⟩⟩
          rw [flrwLapse_riemann_0i0j_dd hx i j]
          have hh0 : lm.h x i j = 0 := by
            rw [← LapseMetric.toMetricField_val_ij, hd_eq]
            exact d.toMetricField_val_offDiag x (fun heq => hij (Fin.succ_injective _ heq))
          rw [hh0, mul_zero, mul_zero]
      | succ j =>
        cases ν using Fin.cases with
        | zero =>
          have hij : i ≠ j := by
            intro heq; subst heq; exact h' ⟨Fin.succ_ne_zero i |>.symm, Or.inr ⟨rfl, rfl⟩⟩
          rw [lm.toMetricField.riemann_antisymm_last, flrwLapse_riemann_0i0j_dd hx i j]
          have hh0 : lm.h x i j = 0 := by
            rw [← LapseMetric.toMetricField_val_ij, hd_eq]
            exact d.toMetricField_val_offDiag x (fun heq => hij (Fin.succ_injective _ heq))
          rw [hh0, mul_zero, neg_zero, mul_zero]
        | succ l => rw [flrwLapse_riemann_0ijk hx i j l, mul_zero]
    | succ j =>
      cases μ using Fin.cases with
      | zero =>
        cases ν using Fin.cases with
        | zero => exact absurd rfl hμν
        | succ l =>
          have hlow : d.toMetricField.riemannLower i.succ j.succ 0 l.succ x = 0 := by
            rw [d.toMetricField.riemannLower_pair_symm hdom hsm, d.riemannLower_diag, ← hd_eq,
                flrwLapse_riemann_0ijk hx l i j, mul_zero]
          have hdi : d.diag i.succ x ≠ 0 := d.diag_ne_zero x hdom i.succ
          rw [d.riemannLower_diag] at hlow
          rw [hd_eq]
          exact (mul_eq_zero.mp hlow).resolve_left hdi
      | succ p =>
        cases ν using Fin.cases with
        | zero =>
          rw [lm.toMetricField.riemann_antisymm_last]
          have hlow : d.toMetricField.riemannLower i.succ j.succ 0 p.succ x = 0 := by
            rw [d.toMetricField.riemannLower_pair_symm hdom hsm, d.riemannLower_diag, ← hd_eq,
                flrwLapse_riemann_0ijk hx p i j, mul_zero]
          have hdi : d.diag i.succ x ≠ 0 := d.diag_ne_zero x hdom i.succ
          rw [d.riemannLower_diag] at hlow
          rw [hd_eq, (mul_eq_zero.mp hlow).resolve_left hdi, neg_zero]
        | succ q =>
          rw [flrwLapse_riemann_ijkl_diff hx i j p q, flrw_riemann_eq_zero_of_ne hx_flrw h]
          have hij : i ≠ j := fun heq => hρσ (congrArg Fin.succ heq)
          have hterm1 : (if i = p then lm.h x j q else 0) = 0 := by
            split_ifs with hip
            · subst hip
              have hjq : j ≠ q := fun heq => h ⟨hρσ, Or.inl ⟨rfl, congrArg Fin.succ heq⟩⟩
              rw [← LapseMetric.toMetricField_val_ij, hd_eq]
              exact d.toMetricField_val_offDiag x (fun heq => hjq (Fin.succ_injective _ heq))
            · rfl
          have hterm2 : (if i = q then lm.h x j p else 0) = 0 := by
            split_ifs with hiq
            · subst hiq
              have hjp : j ≠ p := fun heq => h ⟨hρσ, Or.inr ⟨rfl, congrArg Fin.succ heq⟩⟩
              rw [← LapseMetric.toMetricField_val_ij, hd_eq]
              exact d.toMetricField_val_offDiag x (fun heq => hjp (Fin.succ_injective _ heq))
            · rfl
          rw [hterm1, hterm2]
          ring

private lemma flrwLapse_ricci_offdiag {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (flrwLapseMetric a N k ha hN).toMetricField.ricci μ ν x = 0 := by
  have hE := flrwLapse_einstein_offdiag (ha := ha) (hN := hN) hx hμν
  unfold MetricField.einstein at hE
  have hg0 : (flrwLapseMetric a N k ha hN).toMetricField.val x μ ν = 0 := by
    rw [flrwLapseMetric_toMetricField]
    exact (flrwLapseDiag a N k ha hN).toMetricField_val_offDiag x hμν
  rw [hg0, mul_zero, sub_zero] at hE
  exact hE

private lemma flrwLapse_ricci_00 {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) :
    (flrwLapseMetric a N k ha hN).toMetricField.ricci 0 0 x =
      -3 * (iteratedDeriv 2 a (x 0) / a (x 0) -
        deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0))) := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hE := flrwLapse_einstein_00 (ha := ha) (hN := hN) hx
  unfold MetricField.einstein at hE
  rw [flrwLapse_scalarCurvature hx, LapseMetric.toMetricField_val_00,
      ← iteratedDeriv_two_dd] at hE
  change _ - (1 / 2 : ℝ) * _ * (-1 * N (x 0) ^ 2) = _ at hE
  have halg :
      3 * (deriv a (x 0) ^ 2 / a (x 0) ^ 2 + k * N (x 0) ^ 2 / a (x 0) ^ 2) +
        (1 / 2 : ℝ) *
          (6 * (iteratedDeriv 2 a (x 0) / (a (x 0) * N (x 0) ^ 2) -
            deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3) +
            deriv a (x 0) ^ 2 / (a (x 0) ^ 2 * N (x 0) ^ 2) +
            k / a (x 0) ^ 2)) * (-1 * N (x 0) ^ 2) =
      -3 * (iteratedDeriv 2 a (x 0) / a (x 0) -
        deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0))) := by
    field_simp [hN0, ha0]
    ring
  linarith

private lemma flrwLapse_ricci_spatial {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) {i : Fin 4} (hi : i ≠ 0) :
    (flrwLapseMetric a N k ha hN).toMetricField.ricci i i x =
      (iteratedDeriv 2 a (x 0) / (a (x 0) * N (x 0) ^ 2) -
        deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3) +
        2 * deriv a (x 0) ^ 2 / (a (x 0) ^ 2 * N (x 0) ^ 2) +
        2 * k / a (x 0) ^ 2) * (flrwLapseMetric a N k ha hN).toMetricField.val x i i := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hE := flrwLapse_einstein_spatial (ha := ha) (hN := hN) hx hi
  unfold MetricField.einstein at hE
  rw [flrwLapse_scalarCurvature hx, ← iteratedDeriv_two_dd] at hE
  have halg :
      -(2 * iteratedDeriv 2 a (x 0) / (N (x 0) ^ 2 * a (x 0)) -
        2 * deriv a (x 0) * deriv N (x 0) / (N (x 0) ^ 3 * a (x 0)) +
        deriv a (x 0) ^ 2 / (N (x 0) ^ 2 * a (x 0) ^ 2) + k / a (x 0) ^ 2) *
          (flrwLapseMetric a N k ha hN).toMetricField.val x i i +
        (1 / 2 : ℝ) *
          (6 * (iteratedDeriv 2 a (x 0) / (a (x 0) * N (x 0) ^ 2) -
            deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3) +
            deriv a (x 0) ^ 2 / (a (x 0) ^ 2 * N (x 0) ^ 2) + k / a (x 0) ^ 2)) *
          (flrwLapseMetric a N k ha hN).toMetricField.val x i i =
      (iteratedDeriv 2 a (x 0) / (a (x 0) * N (x 0) ^ 2) -
        deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3) +
        2 * deriv a (x 0) ^ 2 / (a (x 0) ^ 2 * N (x 0) ^ 2) +
        2 * k / a (x 0) ^ 2) * (flrwLapseMetric a N k ha hN).toMetricField.val x i i := by
    field_simp [hN0, ha0]
    ring
  linarith

/-- Double-dual Riemann tensor contracted with `∂_μ φ ∂_α φ ∇_ν ∇_β φ` for a homogeneous
scalar field `φ(t)` on 4D FLRW spacetime with lapse `N(t)`:
`P^{μναβ} ∂_μ φ ∂_α φ ∇_ν ∇_β φ = 3 (a'² + k N²) a' (φ')³ / (N⁶ a³)`. -/
theorem flrwLapse_doubleDual_gradPhi_hessPhi {φ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain)
    (hφ : DifferentiableAt ℝ φ (x 0)) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        (flrwLapseMetric a N k ha hN).toMetricField.doubleDualRiemann μ ν α β x *
          partialDeriv μ (fun y => φ (y 0)) x *
          partialDeriv α (fun y => φ (y 0)) x *
          (flrwLapseMetric a N k ha hN).toMetricField.hessian (fun y => φ (y 0)) ν β x =
      3 * (deriv a (x 0) ^ 2 + k * N (x 0) ^ 2) * deriv a (x 0) * deriv φ (x 0) ^ 3 /
        (N (x 0) ^ 6 * a (x 0) ^ 3) := by
  let lm := flrwLapseMetric a N k ha hN
  let d := flrwLapseDiag a N k ha hN
  have hd_eq : lm.toMetricField = d.toMetricField := flrwLapseMetric_toMetricField a N k ha hN
  have hsm : lm.toMetricField.IsSmooth 2 := flrwLapseMetric_isSmooth (ha := ha) (hN := hN)
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  -- Only `μ = 0` and `α = 0` survive because `∂_i φ = 0` for `i ≠ 0`
  rw [Fin.sum_univ_succ]
  have hrest_μ :
      ∑ i : Fin 3, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          lm.toMetricField.doubleDualRiemann i.succ ν α β x *
            partialDeriv i.succ (fun y => φ (y 0)) x *
            partialDeriv α (fun y => φ (y 0)) x *
            lm.toMetricField.hessian (fun y => φ (y 0)) ν β x = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun ν _ => Finset.sum_eq_zero fun α _ =>
      Finset.sum_eq_zero fun β _ => by rw [partialDeriv_hom_succ φ i x]; ring
  rw [hrest_μ, add_zero]
  -- Reduce `α` sum to `α = 0`
  have hα0 : ∀ ν : Fin 4,
      ∑ α : Fin 4, ∑ β : Fin 4,
          lm.toMetricField.doubleDualRiemann 0 ν α β x *
            partialDeriv 0 (fun y => φ (y 0)) x *
            partialDeriv α (fun y => φ (y 0)) x *
            lm.toMetricField.hessian (fun y => φ (y 0)) ν β x =
        ∑ β : Fin 4,
          lm.toMetricField.doubleDualRiemann 0 ν 0 β x *
            deriv φ (x 0) * deriv φ (x 0) *
            lm.toMetricField.hessian (fun y => φ (y 0)) ν β x := by
    intro ν
    rw [Fin.sum_univ_succ]
    have hrest :
        ∑ j : Fin 3, ∑ β : Fin 4,
            lm.toMetricField.doubleDualRiemann 0 ν j.succ β x *
              partialDeriv 0 (fun y => φ (y 0)) x *
              partialDeriv j.succ (fun y => φ (y 0)) x *
              lm.toMetricField.hessian (fun y => φ (y 0)) ν β x = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun β _ => by
        rw [partialDeriv_hom_succ φ j x]; ring
    rw [hrest, add_zero, partialDeriv_hom_zero hφ]
  change ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      lm.toMetricField.doubleDualRiemann 0 ν α β x *
        partialDeriv 0 (fun y => φ (y 0)) x *
        partialDeriv α (fun y => φ (y 0)) x *
        lm.toMetricField.hessian (fun y => φ (y 0)) ν β x = _
  simp_rw [hα0]
  -- By antisymmetry of `P^{0 ν 0 β}`, `ν = 0` and `β = 0` vanish
  have hP00 : ∀ β : Fin 4, lm.toMetricField.doubleDualRiemann 0 0 0 β x = 0 := by
    intro β
    have h := lm.toMetricField.doubleDualRiemann_antisymm_first hx hsm 0 0 0 β
    linarith
  have hP0_last : ∀ ν : Fin 4, lm.toMetricField.doubleDualRiemann 0 ν 0 0 x = 0 := by
    intro ν
    have h := lm.toMetricField.doubleDualRiemann_antisymm_last 0 ν 0 0 x
    linarith
  rw [Fin.sum_univ_succ]
  have hν0 : ∑ β : Fin 4, lm.toMetricField.doubleDualRiemann 0 0 0 β x *
      deriv φ (x 0) * deriv φ (x 0) * lm.toMetricField.hessian (fun y => φ (y 0)) 0 β x = 0 :=
    Finset.sum_eq_zero fun β _ => by rw [hP00 β]; ring
  rw [hν0, zero_add]
  have hN_apply : lm.N x = N (x 0) := rfl
  -- Compute spatial Hessian `∇_{i+1} ∇_{j+1} φ = -(a' / (N² a)) h_{ij} φ'`
  have hhess : ∀ i j : Fin 3,
      lm.toMetricField.hessian (fun y => φ (y 0)) i.succ j.succ x =
        -(deriv a (x 0) / (N (x 0) ^ 2 * a (x 0))) * lm.h x i j * deriv φ (x 0) := by
    intro i j
    unfold MetricField.hessian
    have hpd0 : partialDeriv i.succ (partialDeriv j.succ (fun y : Fin 4 → ℝ => φ (y 0))) x = 0 := by
      have hfun : partialDeriv j.succ (fun y : Fin 4 → ℝ => φ (y 0)) = fun _ => 0 := by
        ext y; exact partialDeriv_hom_succ φ j y
      rw [hfun]
      exact partialDeriv_const i.succ 0 x
    rw [hpd0, Fin.sum_univ_succ]
    have hrest : ∑ p : Fin 3, lm.toMetricField.christoffel p.succ i.succ j.succ x *
        partialDeriv p.succ (fun y => φ (y 0)) x = 0 :=
      Finset.sum_eq_zero fun p _ => by rw [partialDeriv_hom_succ φ p x, mul_zero]
    rw [hrest, add_zero, partialDeriv_hom_zero hφ, lm.christoffel_0ij hx i j,
        flrwLapseMetric_extCurv hx i j, hN_apply]
    field_simp [hN0, ha0]
    ring
  -- Compute `P^{0, i+1, 0, i+1} = -(1 / N²) (d_{i+1})⁻¹ ((a'² + k N²) / (N² a²))`
  have hP_diag : ∀ i : Fin 3,
      lm.toMetricField.doubleDualRiemann 0 i.succ 0 i.succ x =
        -((N (x 0) ^ 2)⁻¹ * (d.diag i.succ x)⁻¹ *
          ((deriv a (x 0) ^ 2 + k * N (x 0) ^ 2) / (N (x 0) ^ 2 * a (x 0) ^ 2))) := by
    intro i
    have hdi : d.diag i.succ x ≠ 0 := d.diag_ne_zero x hx i.succ
    have hricU00 : lm.toMetricField.ricciUpper 0 0 x =
        (N (x 0) ^ 4)⁻¹ * lm.toMetricField.ricci 0 0 x := by
      unfold MetricField.ricciUpper
      rw [hd_eq]
      simp_rw [d.toMetricField_inv_apply hx]
      simp only [mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      have hd0 : d.diag 0 x = -(N (x 0) ^ 2) := rfl
      rw [hd0]
      field_simp [hN0]
    have hricUii : lm.toMetricField.ricciUpper i.succ i.succ x =
        ((d.diag i.succ x)⁻¹) ^ 2 * lm.toMetricField.ricci i.succ i.succ x := by
      unfold MetricField.ricciUpper
      rw [hd_eq]
      simp_rw [d.toMetricField_inv_apply hx]
      simp only [mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      ring
    have hRU : lm.toMetricField.riemannUpper 0 i.succ 0 i.succ x =
        -(N (x 0) ^ 2)⁻¹ * (d.diag i.succ x)⁻¹ *
          (iteratedDeriv 2 a (x 0) / (a (x 0) * N (x 0) ^ 2) -
            deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3)) := by
      rw [hd_eq, d.riemannUpper_diag hx, ← hd_eq, flrwLapse_riemann_0i0j_dd hx i i,
          ← LapseMetric.toMetricField_val_ij, hd_eq, d.toMetricField_val_diag]
      change (d.diag i.succ x)⁻¹ * (-(N (x 0) ^ 2))⁻¹ * (d.diag i.succ x)⁻¹ * _ = _
      field_simp [hN0, hdi]
    unfold MetricField.doubleDualRiemann
    rw [hRU, hricU00, hricUii, flrwLapse_ricci_00 hx,
        flrwLapse_ricci_spatial hx (Fin.succ_ne_zero i),
        flrwLapse_scalarCurvature hx, ← iteratedDeriv_two_dd,
        lm.toMetricField_inv_00 hx, lm.toMetricField_inv_0i hx i,
        lm.toMetricField_inv_i0 hx i, hd_eq, d.toMetricField_val_diag,
        d.toMetricField_inv_apply hx]
    simp only [↓reduceIte]
    change _ + (0 * _ - (-1 / N (x 0) ^ 2) * _ - (d.diag i.succ x)⁻¹ * _ + 0 * _) +
      (1 / 2 : ℝ) * _ * ((-1 / N (x 0) ^ 2) * (d.diag i.succ x)⁻¹ - 0 * 0) = _
    field_simp [hN0, ha0, hdi]
    ring
  -- Reduce the spatial `(i, j)` double sum to `i = j`
  have hinner : ∀ i : Fin 3,
      ∑ β : Fin 4,
          lm.toMetricField.doubleDualRiemann 0 i.succ 0 β x *
            deriv φ (x 0) * deriv φ (x 0) *
            lm.toMetricField.hessian (fun y => φ (y 0)) i.succ β x =
        (deriv a (x 0) ^ 2 + k * N (x 0) ^ 2) * deriv a (x 0) * deriv φ (x 0) ^ 3 /
          (N (x 0) ^ 6 * a (x 0) ^ 3) := by
    intro i
    have hdi : d.diag i.succ x ≠ 0 := d.diag_ne_zero x hx i.succ
    rw [Fin.sum_univ_succ, hP0_last i.succ]
    simp only [zero_mul, zero_add]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase i,
        lm.toMetricField.doubleDualRiemann 0 i.succ 0 j.succ x *
          deriv φ (x 0) * deriv φ (x 0) *
          lm.toMetricField.hessian (fun y => φ (y 0)) i.succ j.succ x = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [hhess i j]
      have hh0 : lm.h x i j = 0 := by
        rw [← LapseMetric.toMetricField_val_ij, hd_eq]
        exact d.toMetricField_val_offDiag x (fun heq => hij (Fin.succ_injective _ heq))
      rw [hh0]
      ring
    rw [hrest, add_zero, hP_diag i, hhess i i, ← LapseMetric.toMetricField_val_ij,
        hd_eq, d.toMetricField_val_diag]
    field_simp [hN0, ha0, hdi]
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Kretschmann scalar of 4D FLRW spacetime with lapse `N(t)`. -/
private lemma flrwLapse_kretschmann {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) :
    (flrwLapseMetric a N k ha hN).toMetricField.kretschmann x =
      12 * ((iteratedDeriv 2 a (x 0) / (a (x 0) * N (x 0) ^ 2) -
              deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3)) ^ 2 +
            ((deriv a (x 0) / N (x 0)) ^ 2 + k) ^ 2 / a (x 0) ^ 4) := by
  let lm := flrwLapseMetric a N k ha hN
  let d := flrwLapseDiag a N k ha hN
  have hd_eq : lm.toMetricField = d.toMetricField := flrwLapseMetric_toMetricField a N k ha hN
  have hsm : d.toMetricField.IsSmooth 2 := flrwLapse_isSmooth ha hN
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hx_flrw : x ∈ flrwDomain a k := ⟨hx.2.1, hx.2.2.2.1, hx.2.2.1, hx.2.2.2.2⟩
  have hinner : ∀ ρ σ : Fin 4,
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        d.diag ρ x * (d.diag σ x)⁻¹ * (d.diag μ x)⁻¹ * (d.diag ν x)⁻¹ *
          lm.toMetricField.riemann ρ σ μ ν x ^ 2) =
      if ρ = σ then 0
      else 2 * ((d.diag σ x)⁻¹ * lm.toMetricField.riemann ρ σ ρ σ x) ^ 2 := by
    intro ρ σ
    by_cases hρσ : ρ = σ
    · subst hρσ
      simp only [↓reduceIte]
      refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
      rw [hd_eq, d.riemann_diag_first_eq_zero hx hsm ρ μ ν]
      ring
    · simp only [hρσ, ↓reduceIte]
      have hdρ : d.diag ρ x ≠ 0 := d.diag_ne_zero x hx ρ
      have hdσ : d.diag σ x ≠ 0 := d.diag_ne_zero x hx σ
      have hμ : ∀ μ : Fin 4,
          (∑ ν : Fin 4,
            d.diag ρ x * (d.diag σ x)⁻¹ * (d.diag μ x)⁻¹ * (d.diag ν x)⁻¹ *
              lm.toMetricField.riemann ρ σ μ ν x ^ 2) =
          if μ = ρ then ((d.diag σ x)⁻¹ * lm.toMetricField.riemann ρ σ ρ σ x) ^ 2
          else if μ = σ then ((d.diag σ x)⁻¹ * lm.toMetricField.riemann ρ σ ρ σ x) ^ 2
          else 0 := by
        intro μ
        by_cases hμρ : μ = ρ
        · subst μ
          simp only [↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ)]
          have hrest : ∑ ν ∈ (Finset.univ : Finset (Fin 4)).erase σ,
              d.diag ρ x * (d.diag σ x)⁻¹ * (d.diag ρ x)⁻¹ * (d.diag ν x)⁻¹ *
                lm.toMetricField.riemann ρ σ ρ ν x ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun ν hν => ?_
            have hνσ : ν ≠ σ := (Finset.mem_erase.mp hν).1
            have h0 : lm.toMetricField.riemann ρ σ ρ ν x = 0 := by
              apply flrwLapse_riemann_eq_zero_of_ne hx
              rintro ⟨_, ⟨_, h'⟩ | ⟨_, h'⟩⟩
              · exact hνσ h'.symm
              · exact hρσ h'.symm
            rw [h0]; ring
          rw [hrest, add_zero]
          field_simp [hdρ, hdσ]
        · simp only [hμρ, ↓reduceIte]
          by_cases hμσ : μ = σ
          · subst μ
            simp only [↓reduceIte]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ρ)]
            have hrest : ∑ ν ∈ (Finset.univ : Finset (Fin 4)).erase ρ,
                d.diag ρ x * (d.diag σ x)⁻¹ * (d.diag σ x)⁻¹ * (d.diag ν x)⁻¹ *
                  lm.toMetricField.riemann ρ σ σ ν x ^ 2 = 0 := by
              refine Finset.sum_eq_zero fun ν hν => ?_
              have hνρ : ν ≠ ρ := (Finset.mem_erase.mp hν).1
              have h0 : lm.toMetricField.riemann ρ σ σ ν x = 0 := by
                apply flrwLapse_riemann_eq_zero_of_ne hx
                rintro ⟨_, ⟨h', _⟩ | ⟨h', _⟩⟩
                · exact hρσ h'
                · exact hνρ h'.symm
              rw [h0]; ring
            rw [hrest, add_zero, lm.toMetricField.riemann_antisymm_last ρ σ σ ρ x]
            field_simp [hdρ, hdσ]
          · simp only [hμσ, ↓reduceIte]
            refine Finset.sum_eq_zero fun ν _ => ?_
            have h0 : lm.toMetricField.riemann ρ σ μ ν x = 0 := by
              apply flrwLapse_riemann_eq_zero_of_ne hx
              rintro ⟨_, ⟨h', _⟩ | ⟨_, h'⟩⟩
              · exact hμρ h'.symm
              · exact hμσ h'.symm
            rw [h0]; ring
      simp_rw [hμ]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ρ),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hρσ, Finset.mem_univ σ⟩)]
      have hrest : ∑ μ ∈ ((Finset.univ : Finset (Fin 4)).erase ρ).erase σ,
          (if μ = ρ then ((d.diag σ x)⁻¹ * lm.toMetricField.riemann ρ σ ρ σ x) ^ 2
           else if μ = σ then ((d.diag σ x)⁻¹ * lm.toMetricField.riemann ρ σ ρ σ x) ^ 2
           else 0) = 0 := by
        refine Finset.sum_eq_zero fun μ hμ => ?_
        have h1 : μ ≠ σ := (Finset.mem_erase.mp hμ).1
        have h2 : μ ≠ ρ := (Finset.mem_erase.mp (Finset.mem_erase.mp hμ).2).1
        simp [h1, h2]
      rw [hrest, add_zero]
      simp only [Ne.symm hρσ, ↓reduceIte]
      ring
  have hterm : ∀ ρ σ : Fin 4, ρ ≠ σ →
      ((d.diag σ x)⁻¹ * lm.toMetricField.riemann ρ σ ρ σ x) ^ 2 =
        if ρ = 0 ∨ σ = 0 then
          (iteratedDeriv 2 a (x 0) / (a (x 0) * N (x 0) ^ 2) -
            deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3)) ^ 2
        else (((deriv a (x 0) / N (x 0)) ^ 2 + k) / a (x 0) ^ 2) ^ 2 := by
    intro ρ σ hρσ
    have hdρ : d.diag ρ x ≠ 0 := d.diag_ne_zero x hx ρ
    have hdσ : d.diag σ x ≠ 0 := d.diag_ne_zero x hx σ
    by_cases hρ0 : ρ = 0
    · subst hρ0
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (Ne.symm hρσ)
      simp only [true_or, ↓reduceIte]
      rw [flrwLapse_riemann_0i0j_dd hx j j, ← LapseMetric.toMetricField_val_ij,
          hd_eq, d.toMetricField_val_diag]
      field_simp [hdσ]
    · by_cases hσ0 : σ = 0
      · subst hσ0
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hρ0
        simp only [or_true, ↓reduceIte]
        rw [hd_eq, d.toMetricField.riemann_antisymm_last i.succ 0 i.succ 0 x,
            d.riemann_diag_swap_first hx hsm 0 i.succ 0 i.succ, ← hd_eq,
            flrwLapse_riemann_0i0j_dd hx i i, ← LapseMetric.toMetricField_val_ij,
            hd_eq, d.toMetricField_val_diag]
        field_simp [hdρ, hdσ]
      · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hρ0
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hσ0
        have hij : i ≠ j := fun heq => hρσ (congrArg Fin.succ heq)
        simp only [hρ0, hσ0, or_self, ↓reduceIte]
        rw [flrwLapse_riemann_ijkl_diff hx i j i j,
            flrw_riemann_ijij hx_flrw hρ0 hσ0 hρσ]
        have hdiag_eq : (flrwDiag a k ha).diag j.succ x = d.diag j.succ x := by
          fin_cases j <;> rfl
        have hh_jj : (flrwLapseMetric a N k ha hN).h x j j = d.diag j.succ x := by
          rw [← LapseMetric.toMetricField_val_ij, hd_eq, d.toMetricField_val_diag]
        simp only [↓reduceIte, hij, sub_zero, hdiag_eq, hh_jj]
        field_simp [hN0, ha0, hdσ]
        ring
  rw [hd_eq, d.kretschmann_diag hx]
  simp only [← hd_eq, hinner]
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, ↓reduceIte,
    show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
    show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
    show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
    hterm 0 1 (by decide), hterm 0 2 (by decide), hterm 0 3 (by decide),
    hterm 1 0 (by decide), hterm 1 2 (by decide), hterm 1 3 (by decide),
    hterm 2 0 (by decide), hterm 2 1 (by decide), hterm 2 3 (by decide),
    hterm 3 0 (by decide), hterm 3 1 (by decide), hterm 3 2 (by decide),
    or_self, or_true, true_or]
  field_simp [hN0, ha0]
  ring

/-- Closed-form 4D Gauss–Bonnet scalar density of FLRW spacetime with lapse `N(t)`:
`𝒢 = 24 (a'' / N - a' N' / N²) ((a' / N)² + k) / (N a³)`. -/
theorem flrwLapse_gaussBonnetDensity {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) :
    (flrwLapseMetric a N k ha hN).toMetricField.gaussBonnetDensity x =
      24 * (iteratedDeriv 2 a (x 0) / N (x 0) -
              deriv a (x 0) * deriv N (x 0) / N (x 0) ^ 2) *
        ((deriv a (x 0) / N (x 0)) ^ 2 + k) / (N (x 0) * a (x 0) ^ 3) := by
  let lm := flrwLapseMetric a N k ha hN
  let d := flrwLapseDiag a N k ha hN
  have hd_eq : lm.toMetricField = d.toMetricField := flrwLapseMetric_toMetricField a N k ha hN
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hd1 : d.diag 1 x ≠ 0 := d.diag_ne_zero x hx 1
  have hd2 : d.diag 2 x ≠ 0 := d.diag_ne_zero x hx 2
  have hd3 : d.diag 3 x ≠ 0 := d.diag_ne_zero x hx 3
  rw [hd_eq, d.gaussBonnetDensity_diag hx (fun μ ν hμν => by
    rw [← hd_eq]; exact flrwLapse_ricci_offdiag hx hμν)]
  rw [← hd_eq, Fin.sum_univ_four, flrwLapse_kretschmann hx, flrwLapse_scalarCurvature hx,
      flrwLapse_ricci_00 hx,
      flrwLapse_ricci_spatial hx (by decide : (1 : Fin 4) ≠ 0),
      flrwLapse_ricci_spatial hx (by decide : (2 : Fin 4) ≠ 0),
      flrwLapse_ricci_spatial hx (by decide : (3 : Fin 4) ≠ 0),
      ← iteratedDeriv_two_dd]
  simp only [flrwLapseMetric_toMetricField, DiagonalMetric.toMetricField_val_diag]
  have hd0 : d.diag 0 x = -(N (x 0) ^ 2) := rfl
  rw [hd0]
  field_simp [hN0, ha0, hd1, hd2, hd3]
  ring

/-- Total time-derivative identity for the 4D FLRW Gauss–Bonnet volume density with lapse `N(t)`:
`N a³ 𝒢 = d/dt [8 (a' / N) ((a' / N)² + 3 k)]`. -/
theorem flrwLapse_vol_gaussBonnetDensity {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) :
    N (x 0) * a (x 0) ^ 3 * (flrwLapseMetric a N k ha hN).toMetricField.gaussBonnetDensity x =
      deriv (fun t => 8 * (deriv a t / N t) * ((deriv a t / N t) ^ 2 + 3 * k)) (x 0) := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hu : HasDerivAt (fun t => deriv a t / N t)
      ((deriv (deriv a) (x 0) * N (x 0) - deriv a (x 0) * deriv N (x 0)) / N (x 0) ^ 2) (x 0) :=
    (diffAt_deriv_of_cd2_dd ha (x 0)).hasDerivAt.div (diffAt_of_cd2_dd hN (x 0)).hasDerivAt hN0
  have hfun : HasDerivAt (fun t => 8 * (deriv a t / N t) * ((deriv a t / N t) ^ 2 + 3 * k))
      ((8 * ((deriv (deriv a) (x 0) * N (x 0) - deriv a (x 0) * deriv N (x 0)) / N (x 0) ^ 2)) *
          ((deriv a (x 0) / N (x 0)) ^ 2 + 3 * k) +
        (8 * (deriv a (x 0) / N (x 0))) *
          (2 * (deriv a (x 0) / N (x 0)) ^ 1 *
            ((deriv (deriv a) (x 0) * N (x 0) - deriv a (x 0) * deriv N (x 0)) / N (x 0) ^ 2)))
      (x 0) := by
    have h1 := hu.const_mul 8
    have h2 := (hu.pow 2).add_const (3 * k)
    convert h1.mul h2 using 1
  rw [flrwLapse_gaussBonnetDensity hx, hfun.deriv, iteratedDeriv_two_dd]
  field_simp [hN0, ha0]
  ring

end FLRWLapseEvaluations

end PseudoRiemannian
