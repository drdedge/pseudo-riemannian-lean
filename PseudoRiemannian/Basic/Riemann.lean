import PseudoRiemannian.Basic.CovariantDeriv

/-!
# The Riemann curvature tensor in a coordinate chart

This file defines the Riemann curvature tensor in MTW / Wald conventions:

* `(1, 3)` form (`riemann`):
  `R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + ∑ λ, Γ^ρ_{μλ} Γ^λ_{νσ} - ∑ λ, Γ^ρ_{νλ} Γ^λ_{μσ}`
* `(0, 4)` lowered form (`riemannLower`):
  `R_{ασμν} = ∑ ρ, g_{αρ} R^ρ_{σμν}`
* `(4, 0)` fully raised form (`riemannUpper`):
  `R^{αβμν} = ∑ a b c d, g^{αa} g^{βb} g^{μc} g^{νd} R_{abcd}`

We prove, for any `C^2` metric field of arbitrary signature:
* Antisymmetry in the last two indices (`riemann_antisymm_last`, `riemannLower_antisymm_last`),
* Explicit symmetric/antisymmetric representation (`riemannLower_explicit`),
* Antisymmetry in the first two indices (`riemannLower_antisymm_first`),
* Pair symmetry (`riemannLower_pair_symm`): `R_{ασμν} = R_{μνασ}`,
* Smoothness (`contDiffOn_riemann`, `contDiffOn_riemannLower`).
-/

namespace PseudoRiemannian

open scoped ContDiff

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-- The `(1, 3)` Riemann curvature tensor in MTW / Wald convention:
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + ∑ λ, Γ^ρ_{μλ} Γ^λ_{νσ} - ∑ λ, Γ^ρ_{νλ} Γ^λ_{μσ}`. -/
noncomputable def riemann (ρ σ μ ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  partialDeriv μ (g.christoffel ρ ν σ) x -
    partialDeriv ν (g.christoffel ρ μ σ) x +
    ∑ lam : Fin n, g.christoffel ρ μ lam x * g.christoffel lam ν σ x -
    ∑ lam : Fin n, g.christoffel ρ ν lam x * g.christoffel lam μ σ x

/-- The `(0, 4)` fully covariant Riemann curvature tensor:
`R_{ασμν} = ∑ ρ, g_{αρ} R^ρ_{σμν}`. -/
noncomputable def riemannLower (α σ μ ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ ρ : Fin n, g.val x α ρ * g.riemann ρ σ μ ν x

/-- The `(4, 0)` fully contravariant Riemann curvature tensor:
`R^{αβμν} = ∑ a b c d, g^{αa} g^{βb} g^{μc} g^{νd} R_{abcd}`. -/
noncomputable def riemannUpper (α β μ ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
    g.inv x α a * g.inv x β b * g.inv x μ c * g.inv x ν d * g.riemannLower a b c d x

/-- Raising the first index of `R_{ασμν}` recovers `R^ρ_{σμν}`. -/
theorem sum_inv_mul_riemannLower {x : Fin n → ℝ} (hx : x ∈ g.domain) (ρ σ μ ν : Fin n) :
    ∑ α : Fin n, g.inv x ρ α * g.riemannLower α σ μ ν x = g.riemann ρ σ μ ν x := by
  unfold riemannLower
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    ∑ τ : Fin n, ∑ α : Fin n, g.inv x ρ α * (g.val x α τ * g.riemann τ σ μ ν x)
      = ∑ τ : Fin n, (∑ α : Fin n, g.inv x ρ α * g.val x α τ) * g.riemann τ σ μ ν x := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => by ring
    _ = ∑ τ : Fin n, (if ρ = τ then (1 : ℝ) else 0) * g.riemann τ σ μ ν x := by
        refine Finset.sum_congr rfl fun τ _ => by rw [g.sum_inv_mul hx ρ τ]
    _ = g.riemann ρ σ μ ν x := by simp

/-- Antisymmetry of `R^ρ_{σμν}` in the last two indices: `R^ρ_{σμν} = -R^ρ_{σνμ}`. -/
theorem riemann_antisymm_last (ρ σ μ ν : Fin n) (x : Fin n → ℝ) :
    g.riemann ρ σ μ ν x = -g.riemann ρ σ ν μ x := by
  unfold riemann
  ring

/-- Antisymmetry of `R_{ασμν}` in the last two indices: `R_{ασμν} = -R_{ασνμ}`. -/
theorem riemannLower_antisymm_last (α σ μ ν : Fin n) (x : Fin n → ℝ) :
    g.riemannLower α σ μ ν x = -g.riemannLower α σ ν μ x := by
  unfold riemannLower
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [g.riemann_antisymm_last ρ σ μ ν x]
  ring

/-- Helper: contracting `g_{αρ}` with `∂_μ Γ^ρ_{νσ} + ∑ λ, Γ^ρ_{μλ} Γ^λ_{νσ}` gives
`∂_μ Γ_{α, νσ} - ∑ ρ, Γ_{ρ, μα} Γ^ρ_{νσ}`. -/
theorem sum_val_mul_partialDeriv_christoffel {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (hg : g.IsSmooth 2) (α σ μ ν : Fin n) :
    ∑ ρ : Fin n, g.val x α ρ * partialDeriv μ (g.christoffel ρ ν σ) x +
      ∑ ρ : Fin n, g.val x α ρ * ∑ lam : Fin n, g.christoffel ρ μ lam x * g.christoffel lam ν σ x =
    partialDeriv μ (g.christoffelLower α ν σ) x -
      ∑ ρ : Fin n, g.christoffelLower ρ μ α x * g.christoffel ρ ν σ x := by
  have hg1 : g.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have hprod :
      partialDeriv μ (g.christoffelLower α ν σ) x =
        ∑ ρ : Fin n, (partialDeriv μ (fun y => g.val y α ρ) x * g.christoffel ρ ν σ x +
          g.val x α ρ * partialDeriv μ (g.christoffel ρ ν σ) x) := by
    rw [partialDeriv_congr_on μ g.isOpen_domain hx
      (fun y hy => (g.sum_val_mul_christoffel hy α ν σ).symm)]
    rw [partialDeriv_sum Finset.univ μ (fun ρ _ =>
      (g.differentiableAt_val hx le_rfl hg1 α ρ).fun_mul
        (g.differentiableAt_christoffel hx hg ρ ν σ))]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    exact partialDeriv_mul μ (g.differentiableAt_val hx le_rfl hg1 α ρ)
      (g.differentiableAt_christoffel hx hg ρ ν σ)
  have hquad :
      ∑ ρ : Fin n, g.val x α ρ * ∑ lam : Fin n, g.christoffel ρ μ lam x * g.christoffel lam ν σ x =
        ∑ lam : Fin n, g.christoffelLower α μ lam x * g.christoffel lam ν σ x := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [← g.sum_val_mul_christoffel hx α μ lam, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ _ => by ring
  have hsplit :
      ∑ ρ : Fin n, partialDeriv μ (fun y => g.val y α ρ) x * g.christoffel ρ ν σ x =
        ∑ ρ : Fin n, g.christoffelLower α μ ρ x * g.christoffel ρ ν σ x +
        ∑ ρ : Fin n, g.christoffelLower ρ μ α x * g.christoffel ρ ν σ x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← g.christoffelLower_add_swap hx μ α ρ]
    ring
  rw [Finset.sum_add_distrib] at hprod
  rw [hprod, hsplit, hquad]
  ring

/-- Explicit second-derivative + symmetric-quadratic formula for `R_{ασμν}` (requires `C^2` metric):
`R_{ασμν} = ½ (∂_μ ∂_σ g_{να} + ∂_ν ∂_α g_{μσ} - ∂_μ ∂_α g_{νσ} - ∂_ν ∂_σ g_{μα})
            + ∑_{τ, λ} g_{τλ} (Γ^τ_{μσ} Γ^λ_{να} - Γ^τ_{νσ} Γ^λ_{μα})`. -/
theorem riemannLower_explicit {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (hg : g.IsSmooth 2) (α σ μ ν : Fin n) :
    g.riemannLower α σ μ ν x =
      (1 / 2 : ℝ) * (
        partialDeriv μ (partialDeriv σ (fun y => g.val y ν α)) x +
        partialDeriv ν (partialDeriv α (fun y => g.val y μ σ)) x -
        partialDeriv μ (partialDeriv α (fun y => g.val y ν σ)) x -
        partialDeriv ν (partialDeriv σ (fun y => g.val y μ α)) x) +
      ∑ τ : Fin n, ∑ lam : Fin n, g.val x τ lam *
        (g.christoffel τ μ σ x * g.christoffel lam ν α x -
         g.christoffel τ ν σ x * g.christoffel lam μ α x) := by
  have h1 : g.riemannLower α σ μ ν x =
      (partialDeriv μ (g.christoffelLower α ν σ) x -
        ∑ ρ : Fin n, g.christoffelLower ρ μ α x * g.christoffel ρ ν σ x) -
      (partialDeriv ν (g.christoffelLower α μ σ) x -
        ∑ ρ : Fin n, g.christoffelLower ρ ν α x * g.christoffel ρ μ σ x) := by
    rw [← g.sum_val_mul_partialDeriv_christoffel hx hg α σ μ ν,
        ← g.sum_val_mul_partialDeriv_christoffel hx hg α σ ν μ]
    unfold riemannLower riemann
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have hderiv :
      partialDeriv μ (g.christoffelLower α ν σ) x -
      partialDeriv ν (g.christoffelLower α μ σ) x =
      (1 / 2 : ℝ) * (
        partialDeriv μ (partialDeriv σ (fun y => g.val y ν α)) x +
        partialDeriv ν (partialDeriv α (fun y => g.val y μ σ)) x -
        partialDeriv μ (partialDeriv α (fun y => g.val y ν σ)) x -
        partialDeriv ν (partialDeriv σ (fun y => g.val y μ α)) x) := by
    have hd : ∀ a b c : Fin n,
        DifferentiableAt ℝ (partialDeriv a (fun y => g.val y b c)) x :=
      fun a b c => differentiableAt_partialDeriv a g.isOpen_domain hx le_rfl (hg b c)
    have hL : ∀ p q : Fin n,
        partialDeriv p (g.christoffelLower α q σ) x =
          (1 / 2 : ℝ) * (
            partialDeriv p (partialDeriv q (fun y => g.val y σ α)) x +
            partialDeriv p (partialDeriv σ (fun y => g.val y q α)) x -
            partialDeriv p (partialDeriv α (fun y => g.val y q σ)) x) := by
      intro p q
      unfold christoffelLower
      rw [partialDeriv_const_mul p (1 / 2 : ℝ) (((hd q σ α).fun_add (hd σ q α)).fun_sub (hd α q σ)),
          partialDeriv_sub p ((hd q σ α).fun_add (hd σ q α)) (hd α q σ),
          partialDeriv_add p (hd q σ α) (hd σ q α)]
    rw [hL μ ν, hL ν μ]
    have hcomm := partialDeriv_comm μ ν g.isOpen_domain hx (hg σ α)
    linarith
  have hquad :
      (∑ ρ : Fin n, g.christoffelLower ρ ν α x * g.christoffel ρ μ σ x) -
      (∑ ρ : Fin n, g.christoffelLower ρ μ α x * g.christoffel ρ ν σ x) =
      ∑ τ : Fin n, ∑ lam : Fin n, g.val x τ lam *
        (g.christoffel τ μ σ x * g.christoffel lam ν α x -
         g.christoffel τ ν σ x * g.christoffel lam μ α x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← g.sum_val_mul_christoffel hx τ ν α, ← g.sum_val_mul_christoffel hx τ μ α]
    simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun lam _ => by ring
  linarith

/-- Antisymmetry of `R_{ασμν}` in the first two indices (`R_{ασμν} = -R_{σαμν}`),
requiring a `C^2` metric. -/
theorem riemannLower_antisymm_first {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (hg : g.IsSmooth 2) (α σ μ ν : Fin n) :
    g.riemannLower α σ μ ν x = -g.riemannLower σ α μ ν x := by
  rw [g.riemannLower_explicit hx hg α σ μ ν, g.riemannLower_explicit hx hg σ α μ ν]
  have hsym : ∀ p q a b : Fin n,
      partialDeriv p (partialDeriv q (fun y => g.val y a b)) x =
      partialDeriv p (partialDeriv q (fun y => g.val y b a)) x := by
    intro p q a b
    exact partialDeriv_congr_on p g.isOpen_domain hx
      (fun _ hy => g.partialDeriv_val_symm hy q a b)
  rw [hsym μ α ν σ, hsym ν σ μ α, hsym μ σ ν α, hsym ν α μ σ]
  have hq :
      ∑ τ : Fin n, ∑ lam : Fin n, g.val x τ lam *
        (g.christoffel τ μ σ x * g.christoffel lam ν α x -
         g.christoffel τ ν σ x * g.christoffel lam μ α x) =
      - ∑ τ : Fin n, ∑ lam : Fin n, g.val x τ lam *
        (g.christoffel τ μ α x * g.christoffel lam ν σ x -
         g.christoffel τ ν α x * g.christoffel lam μ σ x) := by
    rw [← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [g.symm_apply hx lam τ]
    ring
  rw [hq]
  ring

/-- Pair symmetry of the Riemann tensor (`R_{ασμν} = R_{μνασ}`), requiring a `C^2` metric. -/
theorem riemannLower_pair_symm {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (hg : g.IsSmooth 2) (α σ μ ν : Fin n) :
    g.riemannLower α σ μ ν x = g.riemannLower μ ν α σ x := by
  rw [g.riemannLower_explicit hx hg α σ μ ν, g.riemannLower_explicit hx hg μ ν α σ]
  have hsym : ∀ p q a b : Fin n,
      partialDeriv p (partialDeriv q (fun y => g.val y a b)) x =
      partialDeriv p (partialDeriv q (fun y => g.val y b a)) x := by
    intro p q a b
    exact partialDeriv_congr_on p g.isOpen_domain hx
      (fun _ hy => g.partialDeriv_val_symm hy q a b)
  have h1 : partialDeriv μ (partialDeriv σ (fun y => g.val y ν α)) x =
      partialDeriv σ (partialDeriv μ (fun y => g.val y α ν)) x := by
    rw [hsym μ σ ν α]
    exact partialDeriv_comm μ σ g.isOpen_domain hx (hg α ν)
  have h2 : partialDeriv ν (partialDeriv α (fun y => g.val y μ σ)) x =
      partialDeriv α (partialDeriv ν (fun y => g.val y σ μ)) x := by
    rw [hsym ν α μ σ]
    exact partialDeriv_comm ν α g.isOpen_domain hx (hg σ μ)
  have h3 : partialDeriv μ (partialDeriv α (fun y => g.val y ν σ)) x =
      partialDeriv α (partialDeriv μ (fun y => g.val y σ ν)) x := by
    rw [hsym μ α ν σ]
    exact partialDeriv_comm μ α g.isOpen_domain hx (hg σ ν)
  have h4 : partialDeriv ν (partialDeriv σ (fun y => g.val y μ α)) x =
      partialDeriv σ (partialDeriv ν (fun y => g.val y α μ)) x := by
    rw [hsym ν σ μ α]
    exact partialDeriv_comm ν σ g.isOpen_domain hx (hg α μ)
  rw [h1, h2, h3, h4]
  congr 1
  · ring
  · simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun lam _ => ?_
      rw [g.symm_apply hx lam τ, g.christoffel_symm hx lam μ σ, g.christoffel_symm hx τ ν α]
      ring
    · refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun lam _ => ?_
      rw [g.christoffel_symm hx τ ν σ, g.christoffel_symm hx lam μ α]

/-- If `g` is `C^{k+2}` on `g.domain`, then `R^ρ_{σμν}` is `C^k` on `g.domain`. -/
theorem contDiffOn_riemann {k : WithTop ℕ∞} (hg : g.IsSmooth (k + 2))
    (ρ σ μ ν : Fin n) :
    ContDiffOn ℝ k (g.riemann ρ σ μ ν) g.domain := by
  have hk2eq : k + 1 + 1 = k + 2 := by rw [add_assoc]; norm_num
  have hgk2 : g.IsSmooth (k + 1 + 1) := hk2eq.symm ▸ hg
  have hk1 : ContDiffOn ℝ (k + 1) (g.christoffel ρ ν σ) g.domain :=
    g.contDiffOn_christoffel (k := k + 1) hgk2 ρ ν σ
  have hk2 : ContDiffOn ℝ (k + 1) (g.christoffel ρ μ σ) g.domain :=
    g.contDiffOn_christoffel (k := k + 1) hgk2 ρ μ σ
  have hg1 : g.IsSmooth (k + 1) := fun a b => (hgk2 a b).of_le le_self_add
  unfold riemann
  refine (((contDiffOn_partialDeriv μ g.isOpen_domain hk1).sub
    (contDiffOn_partialDeriv ν g.isOpen_domain hk2)).add ?_).sub ?_
  · exact ContDiffOn.sum fun lam _ =>
      (g.contDiffOn_christoffel hg1 ρ μ lam).mul (g.contDiffOn_christoffel hg1 lam ν σ)
  · exact ContDiffOn.sum fun lam _ =>
      (g.contDiffOn_christoffel hg1 ρ ν lam).mul (g.contDiffOn_christoffel hg1 lam μ σ)

/-- If `g` is `C^{k+2}` on `g.domain`, then `R_{ασμν}` is `C^k` on `g.domain`. -/
theorem contDiffOn_riemannLower {k : WithTop ℕ∞} (hg : g.IsSmooth (k + 2))
    (α σ μ ν : Fin n) :
    ContDiffOn ℝ k (g.riemannLower α σ μ ν) g.domain := by
  have hgk : g.IsSmooth k := fun a b => (hg a b).of_le le_self_add
  unfold riemannLower
  exact ContDiffOn.sum fun ρ _ => (hgk α ρ).mul (g.contDiffOn_riemann hg ρ σ μ ν)

end MetricField

end PseudoRiemannian
