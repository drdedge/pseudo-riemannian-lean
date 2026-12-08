import PseudoRiemannian.Basic.Diffeomorphism.Basic

/-!
# Tensoriality and Diffeomorphism Invariance of Curvature

This file proves the tensoriality of the `(1, 3)` and `(0, 4)` Riemann tensors
(`pullback_riemann`, `pullback_riemannLower`), the Ricci and Einstein tensors
(`pullback_ricci`, `pullback_einstein`), and the diffeomorphism invariance of scalar curvature
(`pullback_scalarCurvature`) under `C^3` local diffeomorphisms.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

namespace MetricField

variable {n : ℕ}

/-- Contracted Christoffel transformation law (avoids differentiating `J⁻¹`):
`∑ l, J^τ_l(x) Γ̃^l_{μν}(x) = ∑ α β, J^α_μ(x) J^β_ν(x) Γ^τ_{αβ}(Φ x) + ∂_μ J^τ_ν(x)`. -/
private theorem sum_jacobian_mul_pullback_christoffel (g : MetricField n)
    (Φ : (Fin n → ℝ) → (Fin n → ℝ)) (U : Set (Fin n → ℝ)) (hU : IsOpen U)
    (hmaps : Set.MapsTo Φ U g.domain) (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0)
    {x : Fin n → ℝ} (hx : x ∈ U) (hg : g.IsSmooth 1) (hΦ : ContDiffOn ℝ 2 Φ U)
    (τ μ ν : Fin n) :
    ∑ l : Fin n, jacobian Φ x τ l * (g.pullback Φ U hU hmaps hJ).christoffel l μ ν x =
      (∑ α : Fin n, ∑ β : Fin n,
        jacobian Φ x α μ * jacobian Φ x β ν * g.christoffel τ α β (Φ x)) +
      partialDeriv μ (fun y => jacobian Φ y τ ν) x := by
  set B : Fin n → ℝ := fun ρ =>
    (∑ α : Fin n, ∑ β : Fin n,
      jacobian Φ x α μ * jacobian Φ x β ν * g.christoffel ρ α β (Φ x)) +
    partialDeriv μ (fun y => jacobian Φ y ρ ν) x
  calc
    ∑ l : Fin n, jacobian Φ x τ l * (g.pullback Φ U hU hmaps hJ).christoffel l μ ν x
      = ∑ l : Fin n, jacobian Φ x τ l * ∑ ρ : Fin n, (jacobian Φ x)⁻¹ l ρ * B ρ := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [g.pullback_christoffel Φ U hU hmaps hJ hx hg hΦ l μ ν]
    _ = ∑ ρ : Fin n, (∑ l : Fin n, jacobian Φ x τ l * (jacobian Φ x)⁻¹ l ρ) * B ρ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ ρ : Fin n, (if τ = ρ then (1 : ℝ) else 0) * B ρ := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [sum_jacobian_mul_inv (hJ x hx) τ ρ]
    _ = B τ := by simp

/-- Quadratic part of the half-Riemann contraction for `pullback_riemann`. -/
private theorem sum_jacobian_mul_half_riemann_quad (g : MetricField n)
    (Φ : (Fin n → ℝ) → (Fin n → ℝ)) (U : Set (Fin n → ℝ)) (hU : IsOpen U)
    (hmaps : Set.MapsTo Φ U g.domain) (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0)
    {x : Fin n → ℝ} (hx : x ∈ U) (hg1 : g.IsSmooth 1) (hΦ2 : ContDiffOn ℝ 2 Φ U)
    (τ μ ν σ : Fin n) :
    ∑ l : Fin n, jacobian Φ x τ l *
      ∑ k : Fin n, (g.pullback Φ U hU hmaps hJ).christoffel l ν k x *
        (g.pullback Φ U hU hmaps hJ).christoffel k σ μ x =
    (∑ k : Fin n, partialDeriv ν (fun y => jacobian Φ y τ k) x *
      (g.pullback Φ U hU hmaps hJ).christoffel k σ μ x) +
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      jacobian Φ x a μ * jacobian Φ x b ν * jacobian Φ x c σ *
        ∑ lam : Fin n, g.christoffel τ b lam (Φ x) * g.christoffel lam c a (Φ x)) +
    (∑ α : Fin n, ∑ β : Fin n,
      jacobian Φ x α ν * partialDeriv σ (fun y => jacobian Φ y β μ) x *
        g.christoffel τ α β (Φ x)) := by
  calc
    ∑ l : Fin n, jacobian Φ x τ l *
        ∑ k : Fin n, (g.pullback Φ U hU hmaps hJ).christoffel l ν k x *
          (g.pullback Φ U hU hmaps hJ).christoffel k σ μ x
      = ∑ k : Fin n, (∑ l : Fin n, jacobian Φ x τ l *
          (g.pullback Φ U hU hmaps hJ).christoffel l ν k x) *
          (g.pullback Φ U hU hmaps hJ).christoffel k σ μ x := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ k : Fin n,
          ((∑ α : Fin n, ∑ β : Fin n,
              jacobian Φ x α ν * jacobian Φ x β k * g.christoffel τ α β (Φ x)) +
           partialDeriv ν (fun y => jacobian Φ y τ k) x) *
          (g.pullback Φ U hU hmaps hJ).christoffel k σ μ x := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [g.sum_jacobian_mul_pullback_christoffel Φ U hU hmaps hJ hx hg1 hΦ2 τ ν k]
    _ = (∑ k : Fin n, (∑ α : Fin n, ∑ β : Fin n,
            jacobian Φ x α ν * jacobian Φ x β k * g.christoffel τ α β (Φ x)) *
            (g.pullback Φ U hU hmaps hJ).christoffel k σ μ x) +
        (∑ k : Fin n, partialDeriv ν (fun y => jacobian Φ y τ k) x *
            (g.pullback Φ U hU hmaps hJ).christoffel k σ μ x) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
    _ = (∑ α : Fin n, ∑ β : Fin n, jacobian Φ x α ν * g.christoffel τ α β (Φ x) *
            (∑ k : Fin n, jacobian Φ x β k *
              (g.pullback Φ U hU hmaps hJ).christoffel k σ μ x)) +
        (∑ k : Fin n, partialDeriv ν (fun y => jacobian Φ y τ k) x *
            (g.pullback Φ U hU hmaps hJ).christoffel k σ μ x) := by
        congr 1
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = (∑ α : Fin n, ∑ β : Fin n, jacobian Φ x α ν * g.christoffel τ α β (Φ x) *
            ((∑ c : Fin n, ∑ a : Fin n,
                jacobian Φ x c σ * jacobian Φ x a μ * g.christoffel β c a (Φ x)) +
             partialDeriv σ (fun y => jacobian Φ y β μ) x)) +
        (∑ k : Fin n, partialDeriv ν (fun y => jacobian Φ y τ k) x *
            (g.pullback Φ U hU hmaps hJ).christoffel k σ μ x) := by
        congr 1
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [g.sum_jacobian_mul_pullback_christoffel Φ U hU hmaps hJ hx hg1 hΦ2 β σ μ]
    _ = (∑ k : Fin n, partialDeriv ν (fun y => jacobian Φ y τ k) x *
            (g.pullback Φ U hU hmaps hJ).christoffel k σ μ x) +
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            jacobian Φ x a μ * jacobian Φ x b ν * jacobian Φ x c σ *
              ∑ lam : Fin n, g.christoffel τ b lam (Φ x) * g.christoffel lam c a (Φ x)) +
        (∑ α : Fin n, ∑ β : Fin n,
            jacobian Φ x α ν * partialDeriv σ (fun y => jacobian Φ y β μ) x *
              g.christoffel τ α β (Φ x)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        have hreind :
            (∑ b : Fin n, ∑ lam : Fin n,
              jacobian Φ x b ν * g.christoffel τ b lam (Φ x) *
                ∑ c : Fin n, ∑ a : Fin n,
                  jacobian Φ x c σ * jacobian Φ x a μ * g.christoffel lam c a (Φ x)) =
            ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
              jacobian Φ x a μ * jacobian Φ x b ν * jacobian Φ x c σ *
                ∑ lam : Fin n, g.christoffel τ b lam (Φ x) * g.christoffel lam c a (Φ x) := by
          simp_rw [Finset.mul_sum]
          calc
            ∑ b : Fin n, ∑ lam : Fin n, ∑ c : Fin n, ∑ a : Fin n,
                jacobian Φ x b ν * g.christoffel τ b lam (Φ x) *
                  (jacobian Φ x c σ * jacobian Φ x a μ * g.christoffel lam c a (Φ x))
              = ∑ b : Fin n, ∑ c : Fin n, ∑ lam : Fin n, ∑ a : Fin n,
                  jacobian Φ x b ν * g.christoffel τ b lam (Φ x) *
                    (jacobian Φ x c σ * jacobian Φ x a μ * g.christoffel lam c a (Φ x)) := by
                refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
            _ = ∑ b : Fin n, ∑ c : Fin n, ∑ a : Fin n, ∑ lam : Fin n,
                  jacobian Φ x b ν * g.christoffel τ b lam (Φ x) *
                    (jacobian Φ x c σ * jacobian Φ x a μ * g.christoffel lam c a (Φ x)) := by
                refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
                  Finset.sum_comm
            _ = ∑ b : Fin n, ∑ a : Fin n, ∑ c : Fin n, ∑ lam : Fin n,
                  jacobian Φ x b ν * g.christoffel τ b lam (Φ x) *
                    (jacobian Φ x c σ * jacobian Φ x a μ * g.christoffel lam c a (Φ x)) := by
                refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
            _ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ lam : Fin n,
                  jacobian Φ x a μ * jacobian Φ x b ν * jacobian Φ x c σ *
                    (g.christoffel τ b lam (Φ x) * g.christoffel lam c a (Φ x)) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                  Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun lam _ => by ring
        have hswap :
            (∑ α : Fin n, ∑ β : Fin n,
              jacobian Φ x α ν * g.christoffel τ α β (Φ x) *
                partialDeriv σ (fun y => jacobian Φ y β μ) x) =
            ∑ α : Fin n, ∑ β : Fin n,
              jacobian Φ x α ν * partialDeriv σ (fun y => jacobian Φ y β μ) x *
                g.christoffel τ α β (Φ x) :=
          Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
        rw [hreind, hswap]
        ring

/-- Derivative part of the half-Riemann contraction for `pullback_riemann`. -/
private theorem sum_jacobian_mul_half_riemann_deriv (g : MetricField n)
    (Φ : (Fin n → ℝ) → (Fin n → ℝ)) (U : Set (Fin n → ℝ)) (hU : IsOpen U)
    (hmaps : Set.MapsTo Φ U g.domain) (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0)
    {x : Fin n → ℝ} (hx : x ∈ U) (hg : g.IsSmooth 2) (hΦ : ContDiffOn ℝ 3 Φ U)
    (τ μ ν σ : Fin n) :
    partialDeriv ν (fun y => ∑ l : Fin n, jacobian Φ y τ l *
      (g.pullback Φ U hU hmaps hJ).christoffel l σ μ y) x =
    (∑ α : Fin n, ∑ β : Fin n,
      partialDeriv ν (fun y => jacobian Φ y α σ) x * jacobian Φ x β μ *
        g.christoffel τ α β (Φ x)) +
    (∑ α : Fin n, ∑ β : Fin n,
      jacobian Φ x α σ * partialDeriv ν (fun y => jacobian Φ y β μ) x *
        g.christoffel τ α β (Φ x)) +
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      jacobian Φ x a μ * jacobian Φ x b ν * jacobian Φ x c σ *
        partialDeriv b (g.christoffel τ c a) (Φ x)) +
    partialDeriv ν (fun y => partialDeriv σ (fun z => jacobian Φ z τ μ) y) x := by
  have hg1 : g.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have hΦ2 : ContDiffOn ℝ 2 Φ U := hΦ.of_le (by norm_num)
  have h21 : (2 + 1 : WithTop ℕ∞) = 3 := by norm_num
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  have hΦd : DifferentiableAt ℝ Φ x :=
    differentiableAt_of_contDiffOn hU hx (by norm_num) hΦ
  have hJd : ∀ a b : Fin n, DifferentiableAt ℝ (fun y => jacobian Φ y a b) x := fun a b =>
    differentiableAt_of_contDiffOn hU hx le_rfl (contDiffOn_jacobian hU (h11.symm ▸ hΦ2) a b)
  have hCd : ∀ a b c : Fin n, DifferentiableAt ℝ (fun y => g.christoffel a b c (Φ y)) x :=
    fun a b c => (g.differentiableAt_christoffel (hmaps hx) hg a b c).comp x hΦd
  have hJ2d : DifferentiableAt ℝ (fun y => partialDeriv σ (fun z => jacobian Φ z τ μ) y) x :=
    differentiableAt_partialDeriv σ hU hx le_rfl (contDiffOn_jacobian hU (h21.symm ▸ hΦ) τ μ)
  rw [partialDeriv_congr_on ν hU hx (fun y hy =>
    g.sum_jacobian_mul_pullback_christoffel Φ U hU hmaps hJ hy hg1 hΦ2 τ σ μ)]
  have hsumd : DifferentiableAt ℝ (fun y => ∑ α : Fin n, ∑ β : Fin n,
      jacobian Φ y α σ * jacobian Φ y β μ * g.christoffel τ α β (Φ y)) x :=
    DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
      ((hJd α σ).fun_mul (hJd β μ)).fun_mul (hCd τ α β)
  rw [partialDeriv_add ν hsumd hJ2d]
  have hmain :
      partialDeriv ν (fun y => ∑ α : Fin n, ∑ β : Fin n,
        jacobian Φ y α σ * jacobian Φ y β μ * g.christoffel τ α β (Φ y)) x =
      (∑ α : Fin n, ∑ β : Fin n,
        partialDeriv ν (fun y => jacobian Φ y α σ) x * jacobian Φ x β μ *
          g.christoffel τ α β (Φ x)) +
      (∑ α : Fin n, ∑ β : Fin n,
        jacobian Φ x α σ * partialDeriv ν (fun y => jacobian Φ y β μ) x *
          g.christoffel τ α β (Φ x)) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        jacobian Φ x a μ * jacobian Φ x b ν * jacobian Φ x c σ *
          partialDeriv b (g.christoffel τ c a) (Φ x)) := by
    rw [partialDeriv_sum Finset.univ ν (fun α _ =>
      DifferentiableAt.fun_sum fun β _ => ((hJd α σ).fun_mul (hJd β μ)).fun_mul (hCd τ α β))]
    have hinner : ∀ α : Fin n,
        partialDeriv ν (fun y => ∑ β : Fin n,
          jacobian Φ y α σ * jacobian Φ y β μ * g.christoffel τ α β (Φ y)) x =
        (∑ β : Fin n, partialDeriv ν (fun y => jacobian Φ y α σ) x *
            jacobian Φ x β μ * g.christoffel τ α β (Φ x)) +
        (∑ β : Fin n, jacobian Φ x α σ *
            partialDeriv ν (fun y => jacobian Φ y β μ) x * g.christoffel τ α β (Φ x)) +
        (∑ β : Fin n, ∑ b : Fin n, jacobian Φ x β μ * jacobian Φ x b ν *
            jacobian Φ x α σ * partialDeriv b (g.christoffel τ α β) (Φ x)) := by
      intro α
      rw [partialDeriv_sum Finset.univ ν (fun β _ =>
        ((hJd α σ).fun_mul (hJd β μ)).fun_mul (hCd τ α β))]
      have hterm : ∀ β : Fin n,
          partialDeriv ν (fun y => jacobian Φ y α σ * jacobian Φ y β μ *
            g.christoffel τ α β (Φ y)) x =
          partialDeriv ν (fun y => jacobian Φ y α σ) x * jacobian Φ x β μ *
            g.christoffel τ α β (Φ x) +
          jacobian Φ x α σ * partialDeriv ν (fun y => jacobian Φ y β μ) x *
            g.christoffel τ α β (Φ x) +
          ∑ b : Fin n, jacobian Φ x β μ * jacobian Φ x b ν * jacobian Φ x α σ *
            partialDeriv b (g.christoffel τ α β) (Φ x) := by
        intro β
        rw [partialDeriv_mul ν ((hJd α σ).fun_mul (hJd β μ)) (hCd τ α β),
            partialDeriv_mul ν (hJd α σ) (hJd β μ),
            partialDeriv_comp ν (g.differentiableAt_christoffel (hmaps hx) hg τ α β) hΦd,
            Finset.mul_sum]
        have hre :
            ∑ b : Fin n, jacobian Φ x α σ * jacobian Φ x β μ *
                (jacobian Φ x b ν * partialDeriv b (g.christoffel τ α β) (Φ x)) =
            ∑ b : Fin n, jacobian Φ x β μ * jacobian Φ x b ν * jacobian Φ x α σ *
                partialDeriv b (g.christoffel τ α β) (Φ x) :=
          Finset.sum_congr rfl fun b _ => by ring
        rw [hre]
        ring
      simp_rw [hterm, Finset.sum_add_distrib]
    simp_rw [hinner, Finset.sum_add_distrib]
    have hreind3 :
        ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          jacobian Φ x a μ * jacobian Φ x b ν * jacobian Φ x c σ *
            partialDeriv b (g.christoffel τ c a) (Φ x) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          jacobian Φ x a μ * jacobian Φ x b ν * jacobian Φ x c σ *
            partialDeriv b (g.christoffel τ c a) (Φ x) := by
      calc
        ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n,
            jacobian Φ x a μ * jacobian Φ x b ν * jacobian Φ x c σ *
              partialDeriv b (g.christoffel τ c a) (Φ x)
          = ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n,
              jacobian Φ x a μ * jacobian Φ x b ν * jacobian Φ x c σ *
                partialDeriv b (g.christoffel τ c a) (Φ x) := Finset.sum_comm
        _ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
              jacobian Φ x a μ * jacobian Φ x b ν * jacobian Φ x c σ *
                partialDeriv b (g.christoffel τ c a) (Φ x) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hreind3]
  rw [hmain]

/-- Half-Riemann contraction helper for `pullback_riemann`:
`∑ l, J^τ_l ∂_ν Γ̃^l_{σμ} + ∑ l, J^τ_l ∑ k, Γ̃^l_{νk} Γ̃^k_{σμ}`
equals the `(ν, σ)`-asymmetric curvature part plus terms symmetric in `(ν, σ)`. -/
private theorem sum_jacobian_mul_half_riemann (g : MetricField n)
    (Φ : (Fin n → ℝ) → (Fin n → ℝ)) (U : Set (Fin n → ℝ)) (hU : IsOpen U)
    (hmaps : Set.MapsTo Φ U g.domain) (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0)
    {x : Fin n → ℝ} (hx : x ∈ U) (hg : g.IsSmooth 2) (hΦ : ContDiffOn ℝ 3 Φ U)
    (τ μ ν σ : Fin n) :
    (∑ l : Fin n, jacobian Φ x τ l *
        partialDeriv ν ((g.pullback Φ U hU hmaps hJ).christoffel l σ μ) x) +
      (∑ l : Fin n, jacobian Φ x τ l *
        ∑ k : Fin n, (g.pullback Φ U hU hmaps hJ).christoffel l ν k x *
          (g.pullback Φ U hU hmaps hJ).christoffel k σ μ x) =
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        jacobian Φ x a μ * jacobian Φ x b ν * jacobian Φ x c σ *
          (partialDeriv b (g.christoffel τ c a) (Φ x) +
           ∑ lam : Fin n, g.christoffel τ b lam (Φ x) * g.christoffel lam c a (Φ x))) +
      ((∑ α : Fin n, ∑ β : Fin n,
          partialDeriv ν (fun y => jacobian Φ y α σ) x * jacobian Φ x β μ *
            g.christoffel τ α β (Φ x)) +
       (∑ α : Fin n, ∑ β : Fin n,
          jacobian Φ x α σ * partialDeriv ν (fun y => jacobian Φ y β μ) x *
            g.christoffel τ α β (Φ x)) +
       (∑ α : Fin n, ∑ β : Fin n,
          jacobian Φ x α ν * partialDeriv σ (fun y => jacobian Φ y β μ) x *
            g.christoffel τ α β (Φ x)) +
       partialDeriv ν (fun y => partialDeriv σ (fun z => jacobian Φ z τ μ) y) x) := by
  have hg1 : g.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have hΦ2 : ContDiffOn ℝ 2 Φ U := hΦ.of_le (by norm_num)
  have h21 : (2 + 1 : WithTop ℕ∞) = 3 := by norm_num
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  have hgtilde2 : (g.pullback Φ U hU hmaps hJ).IsSmooth 2 :=
    g.pullback_isSmooth Φ U hU hmaps hJ hg (h21.symm ▸ hΦ)
  have hJd : ∀ a b : Fin n, DifferentiableAt ℝ (fun y => jacobian Φ y a b) x := fun a b =>
    differentiableAt_of_contDiffOn hU hx le_rfl (contDiffOn_jacobian hU (h11.symm ▸ hΦ2) a b)
  have hCtd : ∀ a b c : Fin n,
      DifferentiableAt ℝ ((g.pullback Φ U hU hmaps hJ).christoffel a b c) x :=
    fun a b c => (g.pullback Φ U hU hmaps hJ).differentiableAt_christoffel hx hgtilde2 a b c
  have hleibniz :
      partialDeriv ν (fun y => ∑ l : Fin n, jacobian Φ y τ l *
        (g.pullback Φ U hU hmaps hJ).christoffel l σ μ y) x =
      (∑ l : Fin n, partialDeriv ν (fun y => jacobian Φ y τ l) x *
        (g.pullback Φ U hU hmaps hJ).christoffel l σ μ x) +
      (∑ l : Fin n, jacobian Φ x τ l *
        partialDeriv ν ((g.pullback Φ U hU hmaps hJ).christoffel l σ μ) x) := by
    rw [partialDeriv_sum Finset.univ ν (fun l _ => (hJd τ l).fun_mul (hCtd l σ μ))]
    simp_rw [partialDeriv_mul ν (hJd τ _) (hCtd _ σ μ), Finset.sum_add_distrib]
  have hquad := g.sum_jacobian_mul_half_riemann_quad Φ U hU hmaps hJ hx hg1 hΦ2 τ μ ν σ
  have hderiv := g.sum_jacobian_mul_half_riemann_deriv Φ U hU hmaps hJ hx hg hΦ τ μ ν σ
  have hcombine :
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        jacobian Φ x a μ * jacobian Φ x b ν * jacobian Φ x c σ *
          (partialDeriv b (g.christoffel τ c a) (Φ x) +
           ∑ lam : Fin n, g.christoffel τ b lam (Φ x) * g.christoffel lam c a (Φ x)) =
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        jacobian Φ x a μ * jacobian Φ x b ν * jacobian Φ x c σ *
          partialDeriv b (g.christoffel τ c a) (Φ x)) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        jacobian Φ x a μ * jacobian Φ x b ν * jacobian Φ x c σ *
          ∑ lam : Fin n, g.christoffel τ b lam (Φ x) * g.christoffel lam c a (Φ x)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hcombine]
  linarith [hleibniz, hquad, hderiv]

/-- Contracted Riemann tensor transformation law:
`∑ l, J^τ_l(x) R̃^l_{μνσ}(x) = ∑ α β γ, J^α_μ(x) J^β_ν(x) J^γ_σ(x) R^τ_{αβγ}(Φ x)`. -/
private theorem sum_jacobian_mul_pullback_riemann (g : MetricField n)
    (Φ : (Fin n → ℝ) → (Fin n → ℝ)) (U : Set (Fin n → ℝ)) (hU : IsOpen U)
    (hmaps : Set.MapsTo Φ U g.domain) (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0)
    {x : Fin n → ℝ} (hx : x ∈ U) (hg : g.IsSmooth 2) (hΦ : ContDiffOn ℝ 3 Φ U)
    (τ μ ν σ : Fin n) :
    ∑ l : Fin n, jacobian Φ x τ l * (g.pullback Φ U hU hmaps hJ).riemann l μ ν σ x =
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        jacobian Φ x α μ * jacobian Φ x β ν * jacobian Φ x γ σ *
          g.riemann τ α β γ (Φ x) := by
  have h21 : (2 + 1 : WithTop ℕ∞) = 3 := by norm_num
  have hΦ2 : ContDiffOn ℝ 2 Φ U := hΦ.of_le (by norm_num)
  have hsplit :
      ∑ l : Fin n, jacobian Φ x τ l * (g.pullback Φ U hU hmaps hJ).riemann l μ ν σ x =
      ((∑ l : Fin n, jacobian Φ x τ l *
          partialDeriv ν ((g.pullback Φ U hU hmaps hJ).christoffel l σ μ) x) +
       (∑ l : Fin n, jacobian Φ x τ l *
          ∑ k : Fin n, (g.pullback Φ U hU hmaps hJ).christoffel l ν k x *
            (g.pullback Φ U hU hmaps hJ).christoffel k σ μ x)) -
      ((∑ l : Fin n, jacobian Φ x τ l *
          partialDeriv σ ((g.pullback Φ U hU hmaps hJ).christoffel l ν μ) x) +
       (∑ l : Fin n, jacobian Φ x τ l *
          ∑ k : Fin n, (g.pullback Φ U hU hmaps hJ).christoffel l σ k x *
            (g.pullback Φ U hU hmaps hJ).christoffel k ν μ x)) := by
    unfold riemann
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [hsplit,
      g.sum_jacobian_mul_half_riemann Φ U hU hmaps hJ hx hg hΦ τ μ ν σ,
      g.sum_jacobian_mul_half_riemann Φ U hU hmaps hJ hx hg hΦ τ μ σ ν]
  -- Symmetry cancellations in (ν, σ)
  have hsym1 :
      ∑ α : Fin n, ∑ β : Fin n,
        partialDeriv ν (fun y => jacobian Φ y α σ) x * jacobian Φ x β μ *
          g.christoffel τ α β (Φ x) =
      ∑ α : Fin n, ∑ β : Fin n,
        partialDeriv σ (fun y => jacobian Φ y α ν) x * jacobian Φ x β μ *
          g.christoffel τ α β (Φ x) := by
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [partialDeriv_jacobian_comm hU hx hΦ2 α ν σ]
  have hsym3 :
      partialDeriv ν (fun y => partialDeriv σ (fun z => jacobian Φ z τ μ) y) x =
      partialDeriv σ (fun y => partialDeriv ν (fun z => jacobian Φ z τ μ) y) x :=
    partialDeriv_comm ν σ hU hx (contDiffOn_jacobian hU (h21.symm ▸ hΦ) τ μ)
  -- Swap dummy indices (b, c) in the subtracted main sum
  have hswap_main :
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        jacobian Φ x a μ * jacobian Φ x b σ * jacobian Φ x c ν *
          (partialDeriv b (g.christoffel τ c a) (Φ x) +
           ∑ lam : Fin n, g.christoffel τ b lam (Φ x) * g.christoffel lam c a (Φ x)) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        jacobian Φ x a μ * jacobian Φ x b ν * jacobian Φ x c σ *
          (partialDeriv c (g.christoffel τ b a) (Φ x) +
           ∑ lam : Fin n, g.christoffel τ c lam (Φ x) * g.christoffel lam b a (Φ x)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  rw [hsym1, hsym3, hswap_main]
  have hdiff :
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        jacobian Φ x a μ * jacobian Φ x b ν * jacobian Φ x c σ *
          (partialDeriv b (g.christoffel τ c a) (Φ x) +
           ∑ lam : Fin n, g.christoffel τ b lam (Φ x) * g.christoffel lam c a (Φ x))) -
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        jacobian Φ x a μ * jacobian Φ x b ν * jacobian Φ x c σ *
          (partialDeriv c (g.christoffel τ b a) (Φ x) +
           ∑ lam : Fin n, g.christoffel τ c lam (Φ x) * g.christoffel lam b a (Φ x))) =
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        jacobian Φ x α μ * jacobian Φ x β ν * jacobian Φ x γ σ *
          g.riemann τ α β γ (Φ x) := by
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun γ _ => ?_
    unfold riemann
    ring
  linarith

/-- Tensoriality of the `(1, 3)` Riemann curvature tensor under `C^3` local diffeomorphisms
(`g` is `C^2`). -/
theorem pullback_riemann (g : MetricField n) (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hmaps : Set.MapsTo Φ U g.domain)
    (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0) {x : Fin n → ℝ} (hx : x ∈ U)
    (hg : g.IsSmooth 2) (hΦ : ContDiffOn ℝ 3 Φ U) (l μ ν σ : Fin n) :
    (g.pullback Φ U hU hmaps hJ).riemann l μ ν σ x =
      ∑ ρ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        (jacobian Φ x)⁻¹ l ρ * jacobian Φ x α μ * jacobian Φ x β ν * jacobian Φ x γ σ *
          g.riemann ρ α β γ (Φ x) := by
  calc
    (g.pullback Φ U hU hmaps hJ).riemann l μ ν σ x
      = ∑ k : Fin n, (if l = k then (1 : ℝ) else 0) *
          (g.pullback Φ U hU hmaps hJ).riemann k μ ν σ x := by simp
    _ = ∑ k : Fin n, (∑ ρ : Fin n, (jacobian Φ x)⁻¹ l ρ * jacobian Φ x ρ k) *
          (g.pullback Φ U hU hmaps hJ).riemann k μ ν σ x := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sum_jacobian_inv_mul (hJ x hx) l k]
    _ = ∑ ρ : Fin n, (jacobian Φ x)⁻¹ l ρ *
          ∑ k : Fin n, jacobian Φ x ρ k * (g.pullback Φ U hU hmaps hJ).riemann k μ ν σ x := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ ρ : Fin n, (jacobian Φ x)⁻¹ l ρ *
          ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
            jacobian Φ x α μ * jacobian Φ x β ν * jacobian Φ x γ σ *
              g.riemann ρ α β γ (Φ x) := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [g.sum_jacobian_mul_pullback_riemann Φ U hU hmaps hJ hx hg hΦ ρ μ ν σ]
    _ = ∑ ρ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          (jacobian Φ x)⁻¹ l ρ * jacobian Φ x α μ * jacobian Φ x β ν * jacobian Φ x γ σ *
            g.riemann ρ α β γ (Φ x) := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
          Finset.sum_congr rfl fun γ _ => by ring

/-- Tensoriality of the `(0, 4)` covariant Riemann curvature tensor under `C^3` local
diffeomorphisms (`g` is `C^2`). -/
theorem pullback_riemannLower (g : MetricField n) (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hmaps : Set.MapsTo Φ U g.domain)
    (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0) {x : Fin n → ℝ} (hx : x ∈ U)
    (hg : g.IsSmooth 2) (hΦ : ContDiffOn ℝ 3 Φ U) (μ ν ρ σ : Fin n) :
    (g.pullback Φ U hU hmaps hJ).riemannLower μ ν ρ σ x =
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
        jacobian Φ x α μ * jacobian Φ x β ν * jacobian Φ x γ ρ * jacobian Φ x δ σ *
          g.riemannLower α β γ δ (Φ x) := by
  unfold riemannLower
  calc
    ∑ l : Fin n, (g.pullback Φ U hU hmaps hJ).val x μ l *
        (g.pullback Φ U hU hmaps hJ).riemann l ν ρ σ x
      = ∑ l : Fin n, (∑ α : Fin n, ∑ τ : Fin n,
          jacobian Φ x α μ * jacobian Φ x τ l * g.val (Φ x) α τ) *
          (g.pullback Φ U hU hmaps hJ).riemann l ν ρ σ x := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [g.pullback_val Φ U hU hmaps hJ x μ l]
    _ = ∑ α : Fin n, ∑ τ : Fin n, jacobian Φ x α μ * g.val (Φ x) α τ *
          (∑ l : Fin n, jacobian Φ x τ l * (g.pullback Φ U hU hmaps hJ).riemann l ν ρ σ x) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ α : Fin n, ∑ τ : Fin n, jacobian Φ x α μ * g.val (Φ x) α τ *
          ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
            jacobian Φ x β ν * jacobian Φ x γ ρ * jacobian Φ x δ σ *
              g.riemann τ β γ δ (Φ x) := by
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun τ _ => ?_
        rw [g.sum_jacobian_mul_pullback_riemann Φ U hU hmaps hJ hx hg hΦ τ ν ρ σ]
    _ = ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
          jacobian Φ x α μ * jacobian Φ x β ν * jacobian Φ x γ ρ * jacobian Φ x δ σ *
            ∑ τ : Fin n, g.val (Φ x) α τ * g.riemann τ β γ δ (Φ x) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        simp_rw [Finset.mul_sum]
        -- Swap τ past β, γ, δ
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun δ _ => ?_
        refine Finset.sum_congr rfl fun τ _ => by ring

/-- Tensoriality of the Ricci curvature tensor under `C^3` local diffeomorphisms (`g` is `C^2`). -/
theorem pullback_ricci (g : MetricField n) (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hmaps : Set.MapsTo Φ U g.domain)
    (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0) {x : Fin n → ℝ} (hx : x ∈ U)
    (hg : g.IsSmooth 2) (hΦ : ContDiffOn ℝ 3 Φ U) (μ ν : Fin n) :
    (g.pullback Φ U hU hmaps hJ).ricci μ ν x =
      ∑ α : Fin n, ∑ β : Fin n,
        jacobian Φ x α μ * jacobian Φ x β ν * g.ricci α β (Φ x) := by
  unfold ricci
  calc
    ∑ l : Fin n, (g.pullback Φ U hU hmaps hJ).riemann l μ l ν x
      = ∑ l : Fin n, ∑ ρ : Fin n, ∑ α : Fin n, ∑ γ : Fin n, ∑ β : Fin n,
          (jacobian Φ x)⁻¹ l ρ * jacobian Φ x α μ * jacobian Φ x γ l * jacobian Φ x β ν *
            g.riemann ρ α γ β (Φ x) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        exact g.pullback_riemann Φ U hU hmaps hJ hx hg hΦ l μ l ν
    _ = ∑ ρ : Fin n, ∑ α : Fin n, ∑ γ : Fin n, ∑ β : Fin n,
          (∑ l : Fin n, jacobian Φ x γ l * (jacobian Φ x)⁻¹ l ρ) *
            (jacobian Φ x α μ * jacobian Φ x β ν * g.riemann ρ α γ β (Φ x)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ ρ : Fin n, ∑ α : Fin n, ∑ γ : Fin n, ∑ β : Fin n,
          (if γ = ρ then (1 : ℝ) else 0) *
            (jacobian Φ x α μ * jacobian Φ x β ν * g.riemann ρ α γ β (Φ x)) := by
        refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun α _ =>
          Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun β _ => ?_
        rw [sum_jacobian_mul_inv (hJ x hx) γ ρ]
    _ = ∑ ρ : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          jacobian Φ x α μ * jacobian Φ x β ν * g.riemann ρ α ρ β (Φ x) := by
        refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => by simp
    _ = ∑ α : Fin n, ∑ β : Fin n,
          jacobian Φ x α μ * jacobian Φ x β ν * ∑ ρ : Fin n, g.riemann ρ α ρ β (Φ x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.mul_sum]

/-- Diffeomorphism invariance of the scalar curvature under `C^3` local diffeomorphisms
(`g` is `C^2`): `(Φ^* g).scalarCurvature x = g.scalarCurvature (Φ x)`. -/
theorem pullback_scalarCurvature (g : MetricField n) (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hmaps : Set.MapsTo Φ U g.domain)
    (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0) {x : Fin n → ℝ} (hx : x ∈ U)
    (hg : g.IsSmooth 2) (hΦ : ContDiffOn ℝ 3 Φ U) :
    (g.pullback Φ U hU hmaps hJ).scalarCurvature x = g.scalarCurvature (Φ x) := by
  unfold scalarCurvature
  calc
    ∑ μ : Fin n, ∑ ν : Fin n,
        (g.pullback Φ U hU hmaps hJ).inv x μ ν * (g.pullback Φ U hU hmaps hJ).ricci μ ν x
      = ∑ μ : Fin n, ∑ ν : Fin n,
          (∑ α : Fin n, ∑ β : Fin n,
            (jacobian Φ x)⁻¹ μ α * (jacobian Φ x)⁻¹ ν β * g.inv (Φ x) α β) *
          (∑ γ : Fin n, ∑ δ : Fin n,
            jacobian Φ x γ μ * jacobian Φ x δ ν * g.ricci γ δ (Φ x)) := by
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        rw [g.pullback_inv Φ U hU hmaps hJ hx μ ν,
            g.pullback_ricci Φ U hU hmaps hJ hx hg hΦ μ ν]
    _ = ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
          (∑ μ : Fin n, jacobian Φ x γ μ * (jacobian Φ x)⁻¹ μ α) *
          (∑ ν : Fin n, jacobian Φ x δ ν * (jacobian Φ x)⁻¹ ν β) *
          (g.inv (Φ x) α β * g.ricci γ δ (Φ x)) := by
        conv_lhs => simp only [Finset.sum_mul]; simp only [Finset.mul_sum]
        -- Move μ, ν inside α, β, γ, δ
        rw [Finset.sum_comm]
        -- Now ν, μ, α, β, γ, δ
        have hstep : ∀ ν : Fin n,
            ∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
              (jacobian Φ x)⁻¹ μ α * (jacobian Φ x)⁻¹ ν β * g.inv (Φ x) α β *
                (jacobian Φ x γ μ * jacobian Φ x δ ν * g.ricci γ δ (Φ x)) =
            ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
              (∑ μ : Fin n, jacobian Φ x γ μ * (jacobian Φ x)⁻¹ μ α) *
                (jacobian Φ x δ ν * (jacobian Φ x)⁻¹ ν β) *
                (g.inv (Φ x) α β * g.ricci γ δ (Φ x)) := by
          intro ν
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun δ _ => ?_
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ _ => by ring
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun δ _ => ?_
        conv_rhs => rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
          (if γ = α then (1 : ℝ) else 0) * (if δ = β then (1 : ℝ) else 0) *
            (g.inv (Φ x) α β * g.ricci γ δ (Φ x)) := by
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
          Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
        rw [sum_jacobian_mul_inv (hJ x hx) γ α, sum_jacobian_mul_inv (hJ x hx) δ β]
    _ = ∑ α : Fin n, ∑ β : Fin n, g.inv (Φ x) α β * g.ricci α β (Φ x) := by
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        simp

/-- Tensoriality of the Einstein tensor under `C^3` local diffeomorphisms (`g` is `C^2`). -/
theorem pullback_einstein (g : MetricField n) (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hmaps : Set.MapsTo Φ U g.domain)
    (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0) {x : Fin n → ℝ} (hx : x ∈ U)
    (hg : g.IsSmooth 2) (hΦ : ContDiffOn ℝ 3 Φ U) (μ ν : Fin n) :
    (g.pullback Φ U hU hmaps hJ).einstein μ ν x =
      ∑ α : Fin n, ∑ β : Fin n,
        jacobian Φ x α μ * jacobian Φ x β ν * g.einstein α β (Φ x) := by
  unfold einstein
  rw [g.pullback_ricci Φ U hU hmaps hJ hx hg hΦ μ ν,
      g.pullback_scalarCurvature Φ U hU hmaps hJ hx hg hΦ,
      g.pullback_val Φ U hU hmaps hJ x μ ν]
  simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

end MetricField

end PseudoRiemannian
