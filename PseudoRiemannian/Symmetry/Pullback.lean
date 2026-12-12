import PseudoRiemannian.Basic.Atlas
import PseudoRiemannian.Symmetry.KillingYano

/-!
# Diffeomorphism covariance of `∇` on `(0, 2)` tensors and transfer of hidden symmetries

For a `C^2` local diffeomorphism `Φ : U → g.domain` (open `U`, non-vanishing Jacobian
determinant) and a `C^1` metric `g`, this file proves that the Levi-Civita covariant derivative of
a `(0, 2)` tensor field is covariant under pullback:

`∇'_λ (Φ^* T)_{μν}(x) = ∑ γ α β, J^γ_λ(x) J^α_μ(x) J^β_ν(x) (∇_γ T_{αβ})(Φ x)`,

where `∇'` is the Levi-Civita connection of the pullback metric `Φ^* g` and `J = jacobian Φ`.

Main declarations:

* `pullbackTensor02 Φ T`, `pullbackCovector Φ ξ`: coordinate pullbacks of `(0, 2)` and `(0, 1)`
  tensor fields; `MetricField.pullback_val_eq_pullbackTensor02`.
* `partialDeriv_pullbackTensor02`: product + chain rule for the pullback tensor.
* `MetricField.sum_pullback_christoffel_mul_jacobian`: the contracted Christoffel law
  `∑ ρ, Γ'^ρ_{λμ}(x) J^α_ρ(x) = ∑ γ δ, J^γ_λ J^δ_μ Γ^α_{γδ}(Φ x) + ∂_λ J^α_μ(x)`.
* `MetricField.covDerivTensor02_pullback`: the covariance theorem above.
* Transfer of hidden-symmetry conditions under pullback:
  `MetricField.IsKillingTensorAt.pullback`, `MetricField.IsKillingYanoAt.pullback`,
  `MetricField.IsClosedCKYAt.pullback`, `MetricField.IsAntisymmOn.pullback`
  (and the pointwise `pullbackTensor02_antisymm`).
* Locality: `MetricField.covDerivTensor02_eq_of_eqOn` and `IsKillingTensorAt.of_eqOn`,
  `IsKillingYanoAt.of_eqOn`, `IsClosedCKYAt.of_eqOn`.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

section PullbackTensor

variable {n : ℕ}

/-- Coordinate pullback of a `(0, 2)` tensor field:
`(Φ^* T)_{μν}(x) = ∑ α, ∑ β, J^α_μ(x) J^β_ν(x) T_{αβ}(Φ x)`. -/
noncomputable def pullbackTensor02 (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (T : (Fin n → ℝ) → Fin n → Fin n → ℝ) (x : Fin n → ℝ) (μ ν : Fin n) : ℝ :=
  ∑ α : Fin n, ∑ β : Fin n, jacobian Φ x α μ * jacobian Φ x β ν * T (Φ x) α β

/-- Coordinate pullback of a `(0, 1)` covector field:
`(Φ^* ξ)_μ(x) = ∑ α, J^α_μ(x) ξ_α(Φ x)`. -/
noncomputable def pullbackCovector (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (ξ : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) (μ : Fin n) : ℝ :=
  ∑ α : Fin n, jacobian Φ x α μ * ξ (Φ x) α

/-! ### Finite-sum reindexing helpers -/

private lemma pb_sum_rotate3 (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, f p q r =
      ∑ r : Fin n, ∑ p : Fin n, ∑ q : Fin n, f p q r := by
  calc ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, f p q r
      = ∑ p : Fin n, ∑ r : Fin n, ∑ q : Fin n, f p q r :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r : Fin n, ∑ p : Fin n, ∑ q : Fin n, f p q r := Finset.sum_comm

private lemma pb_sum_rotate3' (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, f p q r =
      ∑ q : Fin n, ∑ r : Fin n, ∑ p : Fin n, f p q r := by
  calc ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, f p q r
      = ∑ q : Fin n, ∑ p : Fin n, ∑ r : Fin n, f p q r := Finset.sum_comm
    _ = ∑ q : Fin n, ∑ r : Fin n, ∑ p : Fin n, f p q r :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma pb_sum_perm4 (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, f a b c d =
      ∑ c : Fin n, ∑ d : Fin n, ∑ b : Fin n, ∑ a : Fin n, f a b c d := by
  calc ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, f a b c d
      = ∑ b : Fin n, ∑ a : Fin n, ∑ c : Fin n, ∑ d : Fin n, f a b c d := Finset.sum_comm
    _ = ∑ b : Fin n, ∑ c : Fin n, ∑ a : Fin n, ∑ d : Fin n, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ a : Fin n, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n, ∑ a : Fin n, f a b c d := Finset.sum_comm
    _ = ∑ c : Fin n, ∑ d : Fin n, ∑ b : Fin n, ∑ a : Fin n, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma pb_sum_perm4' (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, f a b c d =
      ∑ c : Fin n, ∑ a : Fin n, ∑ d : Fin n, ∑ b : Fin n, f a b c d := by
  calc ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, f a b c d
      = ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n, f a b c d := Finset.sum_comm
    _ = ∑ c : Fin n, ∑ a : Fin n, ∑ d : Fin n, ∑ b : Fin n, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-! ### Contraction helpers -/

/-- Contracting a vector into the first slot of a pulled-back `(0, 2)` array. -/
private lemma pb_contract_first (J Tm : Fin n → Fin n → ℝ) (c : Fin n → ℝ) (ν : Fin n) :
    ∑ ρ : Fin n, c ρ * (∑ α : Fin n, ∑ β : Fin n, J α ρ * J β ν * Tm α β) =
      ∑ α : Fin n, ∑ β : Fin n, (∑ ρ : Fin n, c ρ * J α ρ) * J β ν * Tm α β := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine (pb_sum_rotate3' _).trans ?_
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- Contracting a vector into the second slot of a pulled-back `(0, 2)` array. -/
private lemma pb_contract_second (J Tm : Fin n → Fin n → ℝ) (c : Fin n → ℝ) (μ : Fin n) :
    ∑ ρ : Fin n, c ρ * (∑ α : Fin n, ∑ β : Fin n, J α μ * J β ρ * Tm α β) =
      ∑ α : Fin n, ∑ β : Fin n, J α μ * (∑ ρ : Fin n, c ρ * J β ρ) * Tm α β := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine (pb_sum_rotate3' _).trans ?_
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- `∑ ρ, (∑ σ, (J⁻¹)^ρ_σ c_σ) J^α_ρ = c_α` for an invertible Jacobian. -/
private lemma pb_sum_inv_contract {Φ : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hdet : (jacobian Φ x).det ≠ 0) (c : Fin n → ℝ) (α : Fin n) :
    ∑ ρ : Fin n, (∑ σ : Fin n, (jacobian Φ x)⁻¹ ρ σ * c σ) * jacobian Φ x α ρ = c α := by
  calc ∑ ρ : Fin n, (∑ σ : Fin n, (jacobian Φ x)⁻¹ ρ σ * c σ) * jacobian Φ x α ρ
      = ∑ σ : Fin n, c σ * ∑ ρ : Fin n, jacobian Φ x α ρ * (jacobian Φ x)⁻¹ ρ σ := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ σ : Fin n, c σ * (if α = σ then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun σ _ => by rw [sum_jacobian_mul_inv hdet α σ]
    _ = c α := by simp

/-- Algebraic core of the covariance theorem: after the product rule and the contracted
Christoffel law, the `∂J` terms cancel and what remains is the contracted covariant derivative. -/
private lemma pb_covDeriv_algebra (J dJ : Fin n → Fin n → ℝ) (G D : Fin n → Fin n → Fin n → ℝ)
    (Tm : Fin n → Fin n → ℝ) (lam μ ν : Fin n) :
    (∑ α : Fin n, ∑ β : Fin n, (dJ α μ * J β ν * Tm α β + J α μ * dJ β ν * Tm α β +
        J α μ * J β ν * ∑ γ : Fin n, J γ lam * D γ α β)) -
      (∑ α : Fin n, ∑ β : Fin n,
        ((∑ γ : Fin n, ∑ δ : Fin n, J γ lam * J δ μ * G α γ δ) + dJ α μ) * J β ν * Tm α β) -
      (∑ α : Fin n, ∑ β : Fin n,
        J α μ * ((∑ γ : Fin n, ∑ δ : Fin n, J γ lam * J δ ν * G β γ δ) + dJ β ν) * Tm α β) =
    ∑ γ : Fin n, ∑ α : Fin n, ∑ β : Fin n, J γ lam * J α μ * J β ν *
      (D γ α β - ∑ ρ : Fin n, G ρ γ α * Tm ρ β - ∑ ρ : Fin n, G ρ γ β * Tm α ρ) := by
  have hL :
      (∑ α : Fin n, ∑ β : Fin n, (dJ α μ * J β ν * Tm α β + J α μ * dJ β ν * Tm α β +
          J α μ * J β ν * ∑ γ : Fin n, J γ lam * D γ α β)) -
        (∑ α : Fin n, ∑ β : Fin n,
          ((∑ γ : Fin n, ∑ δ : Fin n, J γ lam * J δ μ * G α γ δ) + dJ α μ) * J β ν * Tm α β) -
        (∑ α : Fin n, ∑ β : Fin n,
          J α μ * ((∑ γ : Fin n, ∑ δ : Fin n, J γ lam * J δ ν * G β γ δ) + dJ β ν) * Tm α β) =
      (∑ α : Fin n, ∑ β : Fin n, J α μ * J β ν * ∑ γ : Fin n, J γ lam * D γ α β) -
        (∑ α : Fin n, ∑ β : Fin n,
          (∑ γ : Fin n, ∑ δ : Fin n, J γ lam * J δ μ * G α γ δ) * J β ν * Tm α β) -
        (∑ α : Fin n, ∑ β : Fin n,
          J α μ * (∑ γ : Fin n, ∑ δ : Fin n, J γ lam * J δ ν * G β γ δ) * Tm α β) := by
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
    ring
  have hR :
      ∑ γ : Fin n, ∑ α : Fin n, ∑ β : Fin n, J γ lam * J α μ * J β ν *
        (D γ α β - ∑ ρ : Fin n, G ρ γ α * Tm ρ β - ∑ ρ : Fin n, G ρ γ β * Tm α ρ) =
      (∑ γ : Fin n, ∑ α : Fin n, ∑ β : Fin n, J γ lam * J α μ * J β ν * D γ α β) -
        (∑ γ : Fin n, ∑ α : Fin n, ∑ β : Fin n, J γ lam * J α μ * J β ν *
          ∑ ρ : Fin n, G ρ γ α * Tm ρ β) -
        (∑ γ : Fin n, ∑ α : Fin n, ∑ β : Fin n, J γ lam * J α μ * J β ν *
          ∑ ρ : Fin n, G ρ γ β * Tm α ρ) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hX :
      (∑ α : Fin n, ∑ β : Fin n, J α μ * J β ν * ∑ γ : Fin n, J γ lam * D γ α β) =
        ∑ γ : Fin n, ∑ α : Fin n, ∑ β : Fin n, J γ lam * J α μ * J β ν * D γ α β := by
    simp only [Finset.mul_sum]
    refine (pb_sum_rotate3 _).trans ?_
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have hY :
      (∑ α : Fin n, ∑ β : Fin n,
          (∑ γ : Fin n, ∑ δ : Fin n, J γ lam * J δ μ * G α γ δ) * J β ν * Tm α β) =
        ∑ γ : Fin n, ∑ α : Fin n, ∑ β : Fin n, J γ lam * J α μ * J β ν *
          ∑ ρ : Fin n, G ρ γ α * Tm ρ β := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine (pb_sum_perm4 _).trans ?_
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hZ :
      (∑ α : Fin n, ∑ β : Fin n,
          J α μ * (∑ γ : Fin n, ∑ δ : Fin n, J γ lam * J δ ν * G β γ δ) * Tm α β) =
        ∑ γ : Fin n, ∑ α : Fin n, ∑ β : Fin n, J γ lam * J α μ * J β ν *
          ∑ ρ : Fin n, G ρ γ β * Tm α ρ := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine (pb_sum_perm4' _).trans ?_
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hL, hR, hX, hY, hZ]

/-- Cyclic identities are preserved by a triple contraction with the same matrix. -/
private lemma pb_cyclic_contract (J : Fin n → Fin n → ℝ) (S : Fin n → Fin n → Fin n → ℝ)
    (hS : ∀ p q r : Fin n, S p q r + S q r p + S r p q = 0) (a b c : Fin n) :
    (∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, J p a * J q b * J r c * S p q r) +
      (∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, J p b * J q c * J r a * S p q r) +
      (∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, J p c * J q a * J r b * S p q r) = 0 := by
  have h2 : (∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, J p b * J q c * J r a * S p q r) =
      ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, J p a * J q b * J r c * S q r p := by
    refine (pb_sum_rotate3 _).trans ?_
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have h3 : (∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, J p c * J q a * J r b * S p q r) =
      ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, J p a * J q b * J r c * S r p q := by
    refine (pb_sum_rotate3' _).trans ?_
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [h2, h3]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ =>
    Finset.sum_eq_zero fun r _ => ?_
  linear_combination (J p a * J q b * J r c) * hS p q r

/-- Antisymmetry in the first two slots is preserved by a triple contraction. -/
private lemma pb_swap_contract (J : Fin n → Fin n → ℝ) (S : Fin n → Fin n → Fin n → ℝ)
    (hS : ∀ p q r : Fin n, S p q r + S q p r = 0) (a b c : Fin n) :
    (∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, J p a * J q b * J r c * S p q r) +
      (∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, J p b * J q a * J r c * S p q r) = 0 := by
  have h2 : (∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, J p b * J q a * J r c * S p q r) =
      ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, J p a * J q b * J r c * S q p r := by
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [h2]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ =>
    Finset.sum_eq_zero fun r _ => ?_
  linear_combination (J p a * J q b * J r c) * hS p q r

/-- Contraction of the closed-CKY right-hand side. -/
private lemma pb_ccky_contract (J G : Fin n → Fin n → ℝ) (ξ : Fin n → ℝ) (c a b : Fin n) :
    ∑ γ : Fin n, ∑ α : Fin n, ∑ β : Fin n, J γ c * J α a * J β b *
        (G γ α * ξ β - G γ β * ξ α) =
      (∑ γ : Fin n, ∑ α : Fin n, J γ c * J α a * G γ α) * (∑ β : Fin n, J β b * ξ β) -
        (∑ γ : Fin n, ∑ β : Fin n, J γ c * J β b * G γ β) * (∑ α : Fin n, J α a * ξ α) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · simp only [Finset.sum_mul, Finset.mul_sum]
    refine (pb_sum_rotate3 _).trans ?_
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  · simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

/-! ### Derivative of a pulled-back tensor -/

/-- Product and chain rule for the pullback of a `(0, 2)` tensor field:
`∂_λ (Φ^* T)_{μν}(x) = ∑ α β, (∂_λ J^α_μ J^β_ν T_{αβ} + J^α_μ ∂_λ J^β_ν T_{αβ}
  + J^α_μ J^β_ν ∑ γ, J^γ_λ ∂_γ T_{αβ}(Φ x))`. -/
theorem partialDeriv_pullbackTensor02 {Φ : (Fin n → ℝ) → (Fin n → ℝ)} {U : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} (hU : IsOpen U) (hx : x ∈ U) (hΦ : ContDiffOn ℝ 2 Φ U)
    {T : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    (hT : ∀ α β : Fin n, DifferentiableAt ℝ (fun y => T y α β) (Φ x)) (lam μ ν : Fin n) :
    partialDeriv lam (fun y => pullbackTensor02 Φ T y μ ν) x =
      ∑ α : Fin n, ∑ β : Fin n,
        (partialDeriv lam (fun y => jacobian Φ y α μ) x * jacobian Φ x β ν * T (Φ x) α β +
          jacobian Φ x α μ * partialDeriv lam (fun y => jacobian Φ y β ν) x * T (Φ x) α β +
          jacobian Φ x α μ * jacobian Φ x β ν *
            ∑ γ : Fin n, jacobian Φ x γ lam * partialDeriv γ (fun z => T z α β) (Φ x)) := by
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  have hΦd : DifferentiableAt ℝ Φ x :=
    differentiableAt_of_contDiffOn hU hx (by norm_num) hΦ
  have hJd : ∀ a b : Fin n, DifferentiableAt ℝ (fun y => jacobian Φ y a b) x := fun a b =>
    differentiableAt_of_contDiffOn hU hx le_rfl (contDiffOn_jacobian hU (h11.symm ▸ hΦ) a b)
  have hTd : ∀ a b : Fin n, DifferentiableAt ℝ (fun y => T (Φ y) a b) x := fun a b =>
    (hT a b).comp x hΦd
  unfold pullbackTensor02
  rw [partialDeriv_sum Finset.univ lam (fun α _ =>
    DifferentiableAt.fun_sum fun β _ => ((hJd α μ).fun_mul (hJd β ν)).fun_mul (hTd α β))]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [partialDeriv_sum Finset.univ lam (fun β _ =>
    ((hJd α μ).fun_mul (hJd β ν)).fun_mul (hTd α β))]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [partialDeriv_mul lam ((hJd α μ).fun_mul (hJd β ν)) (hTd α β),
    partialDeriv_mul lam (hJd α μ) (hJd β ν),
    partialDeriv_comp lam (hT α β) hΦd]
  ring

/-- Pointwise antisymmetry is preserved by the pullback. -/
theorem pullbackTensor02_antisymm {Φ : (Fin n → ℝ) → (Fin n → ℝ)}
    {f : (Fin n → ℝ) → Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (hf : ∀ a b : Fin n, f (Φ x) a b = -f (Φ x) b a) (μ ν : Fin n) :
    pullbackTensor02 Φ f x μ ν = -pullbackTensor02 Φ f x ν μ := by
  unfold pullbackTensor02
  refine Finset.sum_comm.trans ?_
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
  rw [hf α β]
  ring

end PullbackTensor

namespace MetricField

variable {n : ℕ}

/-- The pullback metric is the `(0, 2)` pullback of the metric components. -/
theorem pullback_val_eq_pullbackTensor02 (g : MetricField n) (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hmaps : Set.MapsTo Φ U g.domain)
    (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0) (x : Fin n → ℝ) (μ ν : Fin n) :
    (g.pullback Φ U hU hmaps hJ).val x μ ν = pullbackTensor02 Φ (fun y a b => g.val y a b) x μ ν :=
  g.pullback_val Φ U hU hmaps hJ x μ ν

/-- Antisymmetry on a set transfers to the pullback on the preimage domain. -/
theorem IsAntisymmOn.pullback {Φ : (Fin n → ℝ) → (Fin n → ℝ)}
    {f : (Fin n → ℝ) → Fin n → Fin n → ℝ} {U V : Set (Fin n → ℝ)}
    (hf : IsAntisymmOn f V) (hmaps : Set.MapsTo Φ U V) :
    IsAntisymmOn (pullbackTensor02 Φ f) U :=
  fun y hy a b => pullbackTensor02_antisymm (hf (Φ y) (hmaps hy)) a b

/-- Contracted Christoffel transformation law:
`∑ ρ, Γ'^ρ_{λμ}(x) J^α_ρ(x) = ∑ γ δ, J^γ_λ(x) J^δ_μ(x) Γ^α_{γδ}(Φ x) + ∂_λ J^α_μ(x)`. -/
theorem sum_pullback_christoffel_mul_jacobian (g : MetricField n)
    (Φ : (Fin n → ℝ) → (Fin n → ℝ)) (U : Set (Fin n → ℝ)) (hU : IsOpen U)
    (hmaps : Set.MapsTo Φ U g.domain) (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0)
    {x : Fin n → ℝ} (hx : x ∈ U) (hg : g.IsSmooth 1) (hΦ : ContDiffOn ℝ 2 Φ U)
    (lam μ α : Fin n) :
    ∑ ρ : Fin n, (g.pullback Φ U hU hmaps hJ).christoffel ρ lam μ x * jacobian Φ x α ρ =
      (∑ γ : Fin n, ∑ δ : Fin n,
        jacobian Φ x γ lam * jacobian Φ x δ μ * g.christoffel α γ δ (Φ x)) +
      partialDeriv lam (fun y => jacobian Φ y α μ) x := by
  simp only [g.pullback_christoffel Φ U hU hmaps hJ hx hg hΦ]
  exact pb_sum_inv_contract (hJ x hx) (fun σ => (∑ γ : Fin n, ∑ δ : Fin n,
      jacobian Φ x γ lam * jacobian Φ x δ μ * g.christoffel σ γ δ (Φ x)) +
    partialDeriv lam (fun y => jacobian Φ y σ μ) x) α

/-- **Diffeomorphism covariance of the covariant derivative of `(0, 2)` tensors.**
For a `C^1` metric `g`, a `C^2` map `Φ` on the open set `U` with invertible Jacobian, and a
`(0, 2)` tensor field `T` differentiable at `Φ x`:
`∇'_λ (Φ^* T)_{μν}(x) = ∑ γ α β, J^γ_λ J^α_μ J^β_ν (∇_γ T_{αβ})(Φ x)`. -/
theorem covDerivTensor02_pullback (g : MetricField n) (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hmaps : Set.MapsTo Φ U g.domain)
    (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0) {x : Fin n → ℝ} (hx : x ∈ U)
    (hg : g.IsSmooth 1) (hΦ : ContDiffOn ℝ 2 Φ U) {T : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    (hT : ∀ α β : Fin n, DifferentiableAt ℝ (fun y => T y α β) (Φ x)) (lam μ ν : Fin n) :
    (g.pullback Φ U hU hmaps hJ).covDerivTensor02 (pullbackTensor02 Φ T) lam μ ν x =
      ∑ γ : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        jacobian Φ x γ lam * jacobian Φ x α μ * jacobian Φ x β ν *
          g.covDerivTensor02 T γ α β (Φ x) := by
  have h2 : ∑ ρ : Fin n, (g.pullback Φ U hU hmaps hJ).christoffel ρ lam μ x *
        pullbackTensor02 Φ T x ρ ν =
      ∑ α : Fin n, ∑ β : Fin n,
        ((∑ γ : Fin n, ∑ δ : Fin n,
          jacobian Φ x γ lam * jacobian Φ x δ μ * g.christoffel α γ δ (Φ x)) +
          partialDeriv lam (fun y => jacobian Φ y α μ) x) * jacobian Φ x β ν * T (Φ x) α β := by
    unfold pullbackTensor02
    refine (pb_contract_first _ _ _ _).trans ?_
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
      rw [g.sum_pullback_christoffel_mul_jacobian Φ U hU hmaps hJ hx hg hΦ lam μ α]
  have h3 : ∑ ρ : Fin n, (g.pullback Φ U hU hmaps hJ).christoffel ρ lam ν x *
        pullbackTensor02 Φ T x μ ρ =
      ∑ α : Fin n, ∑ β : Fin n, jacobian Φ x α μ *
        ((∑ γ : Fin n, ∑ δ : Fin n,
          jacobian Φ x γ lam * jacobian Φ x δ ν * g.christoffel β γ δ (Φ x)) +
          partialDeriv lam (fun y => jacobian Φ y β ν) x) * T (Φ x) α β := by
    unfold pullbackTensor02
    refine (pb_contract_second _ _ _ _).trans ?_
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
      rw [g.sum_pullback_christoffel_mul_jacobian Φ U hU hmaps hJ hx hg hΦ lam ν β]
  unfold covDerivTensor02
  rw [partialDeriv_pullbackTensor02 hU hx hΦ hT lam μ ν, h2, h3]
  exact pb_covDeriv_algebra (jacobian Φ x)
    (fun a b => partialDeriv lam (fun y => jacobian Φ y a b) x) (fun ρ a b => g.christoffel ρ a b (Φ x))
    (fun γ a b => partialDeriv γ (fun z => T z a b) (Φ x)) (T (Φ x)) lam μ ν

/-! ### Transfer of hidden symmetries under pullback -/

/-- Killing tensors pull back to Killing tensors of the pullback metric. -/
theorem IsKillingTensorAt.pullback {g : MetricField n} {K : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {Φ : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ} (hK : g.IsKillingTensorAt K (Φ x))
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hmaps : Set.MapsTo Φ U g.domain)
    (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0) (hx : x ∈ U) (hg : g.IsSmooth 1)
    (hΦ : ContDiffOn ℝ 2 Φ U)
    (hKd : ∀ α β : Fin n, DifferentiableAt ℝ (fun y => K y α β) (Φ x)) :
    (g.pullback Φ U hU hmaps hJ).IsKillingTensorAt (pullbackTensor02 Φ K) x := by
  intro a b c
  rw [g.covDerivTensor02_pullback Φ U hU hmaps hJ hx hg hΦ hKd a b c,
    g.covDerivTensor02_pullback Φ U hU hmaps hJ hx hg hΦ hKd b c a,
    g.covDerivTensor02_pullback Φ U hU hmaps hJ hx hg hΦ hKd c a b]
  exact pb_cyclic_contract (jacobian Φ x) (fun p q r => g.covDerivTensor02 K p q r (Φ x))
    (fun p q r => hK p q r) a b c

/-- Killing–Yano 2-forms pull back to Killing–Yano 2-forms of the pullback metric. -/
theorem IsKillingYanoAt.pullback {g : MetricField n} {f : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {Φ : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ} (hf : g.IsKillingYanoAt f (Φ x))
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hmaps : Set.MapsTo Φ U g.domain)
    (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0) (hx : x ∈ U) (hg : g.IsSmooth 1)
    (hΦ : ContDiffOn ℝ 2 Φ U)
    (hfd : ∀ α β : Fin n, DifferentiableAt ℝ (fun y => f y α β) (Φ x)) :
    (g.pullback Φ U hU hmaps hJ).IsKillingYanoAt (pullbackTensor02 Φ f) x := by
  intro a b c
  rw [g.covDerivTensor02_pullback Φ U hU hmaps hJ hx hg hΦ hfd a b c,
    g.covDerivTensor02_pullback Φ U hU hmaps hJ hx hg hΦ hfd b a c]
  exact pb_swap_contract (jacobian Φ x) (fun p q r => g.covDerivTensor02 f p q r (Φ x))
    (fun p q r => hf p q r) a b c

/-- Closed conformal Killing–Yano 2-forms (with associated 1-form `ξ`) pull back to closed CKY
2-forms of the pullback metric, with associated 1-form the pullback of `ξ`. -/
theorem IsClosedCKYAt.pullback {g : MetricField n} {h : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {ξ : (Fin n → ℝ) → Fin n → ℝ} {Φ : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hh : g.IsClosedCKYAt h ξ (Φ x))
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hmaps : Set.MapsTo Φ U g.domain)
    (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0) (hx : x ∈ U) (hg : g.IsSmooth 1)
    (hΦ : ContDiffOn ℝ 2 Φ U)
    (hhd : ∀ α β : Fin n, DifferentiableAt ℝ (fun y => h y α β) (Φ x)) :
    (g.pullback Φ U hU hmaps hJ).IsClosedCKYAt (pullbackTensor02 Φ h) (pullbackCovector Φ ξ)
      x := by
  intro c a b
  rw [g.covDerivTensor02_pullback Φ U hU hmaps hJ hx hg hΦ hhd c a b,
    g.pullback_val Φ U hU hmaps hJ x c a, g.pullback_val Φ U hU hmaps hJ x c b]
  unfold pullbackCovector
  refine (Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ =>
    Finset.sum_congr rfl fun β _ => by rw [hh γ α β]).trans ?_
  exact pb_ccky_contract (jacobian Φ x) (g.val (Φ x)) (ξ (Φ x)) c a b

/-! ### Locality -/

/-- Two metrics with equal components on an open set `U` have equal covariant derivatives of
any `(0, 2)` tensor field at every `x ∈ U`. -/
theorem covDerivTensor02_eq_of_eqOn {g₁ g₂ : MetricField n} {U : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} (hU : IsOpen U) (hx : x ∈ U) (hval : ∀ y ∈ U, g₁.val y = g₂.val y)
    (T : (Fin n → ℝ) → Fin n → Fin n → ℝ) (lam μ ν : Fin n) :
    g₁.covDerivTensor02 T lam μ ν x = g₂.covDerivTensor02 T lam μ ν x := by
  unfold covDerivTensor02
  simp only [christoffel_eq_of_eqOn hU hx hval]

/-- Locality of the Killing tensor condition. -/
theorem IsKillingTensorAt.of_eqOn {g₁ g₂ : MetricField n} {U : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} {K : (Fin n → ℝ) → Fin n → Fin n → ℝ} (hK : g₂.IsKillingTensorAt K x)
    (hU : IsOpen U) (hx : x ∈ U) (hval : ∀ y ∈ U, g₁.val y = g₂.val y) :
    g₁.IsKillingTensorAt K x := by
  intro a b c
  simp only [covDerivTensor02_eq_of_eqOn hU hx hval K]
  exact hK a b c

/-- Locality of the Killing–Yano condition. -/
theorem IsKillingYanoAt.of_eqOn {g₁ g₂ : MetricField n} {U : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} {f : (Fin n → ℝ) → Fin n → Fin n → ℝ} (hf : g₂.IsKillingYanoAt f x)
    (hU : IsOpen U) (hx : x ∈ U) (hval : ∀ y ∈ U, g₁.val y = g₂.val y) :
    g₁.IsKillingYanoAt f x := by
  intro a b c
  simp only [covDerivTensor02_eq_of_eqOn hU hx hval f]
  exact hf a b c

/-- Locality of the closed conformal Killing–Yano condition. -/
theorem IsClosedCKYAt.of_eqOn {g₁ g₂ : MetricField n} {U : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} {h : (Fin n → ℝ) → Fin n → Fin n → ℝ} {ξ : (Fin n → ℝ) → Fin n → ℝ}
    (hh : g₂.IsClosedCKYAt h ξ x)
    (hU : IsOpen U) (hx : x ∈ U) (hval : ∀ y ∈ U, g₁.val y = g₂.val y) :
    g₁.IsClosedCKYAt h ξ x := by
  intro c a b
  rw [covDerivTensor02_eq_of_eqOn hU hx hval h, hval x hx]
  exact hh c a b

end MetricField

end PseudoRiemannian
