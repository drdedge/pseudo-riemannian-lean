import PseudoRiemannian.Matter.EnergyConditions.Basic
import PseudoRiemannian.Hypersurface.GeneralRaychaudhuri

/-!
# Null Raychaudhuri Equation and Null Focusing Theorem from the Null Energy Condition

This file formalizes the optical (null) Raychaudhuri identity, the `(n - 2)`-dimensional
transverse screen-space Cauchy–Schwarz inequality on a Lorentzian orthonormal coframe, and the
Null Focusing Theorem under the Null Energy Condition (NEC) in arbitrary spacetime dimension
`n = m + 1 ≥ 3` (`2 ≤ m`), including a cosmological constant `Λ`:

1. **Optical expansion and null Raychaudhuri trace identity** (`nullExpansion`,
   `null_raychaudhuri_trace`):
   For a `C^2` affinely parameterized geodesic vector field `k` on a `C^2` metric `g`,
   `k^μ ∂_μ θ = -(∇_μ k^ν)(∇_ν k^μ) - R_{μν} k^μ k^ν`.
2. **Transverse `(n - 2)`-dimensional screen-space optical Cauchy–Schwarz inequality**
   (`null_optical_cauchy_schwarz`):
   On a Lorentzian `OrthonormalCoframe m g (-1)` (`2 ≤ m`), for a twist-free (`B_{αβ} = B_{βα}`)
   nonvanishing `C^1` null vector field `k`,
   `θ² / (m - 1) ≤ ∑ μ ν, (∇_μ k^ν)(∇_ν k^μ)`.
3. **Null Energy Condition and Null Focusing Theorem** (`ricci_null_nonneg_of_nec`,
   `null_raychaudhuri_focusing_of_nec`, `null_raychaudhuri_focusing_of_nec_4d`):
   Under `G_{μν} + Λ g_{μν} = κ² T_{μν}` (for any cosmological constant `Λ ∈ ℝ`) and
   `g.SatisfiesNEC T x`, we have `R_{μν} k^μ k^ν ≥ 0` and
   `k^μ ∂_μ θ ≤ -θ² / (m - 1)` (specializing to `k^μ ∂_μ θ ≤ -θ² / 2` in 4D).
-/

namespace PseudoRiemannian

open scoped ContDiff

/-! ### 1. Null expansion and optical Raychaudhuri trace identity -/

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-- Optical expansion scalar of a null geodesic congruence `k`:
`θ = ∇_μ k^μ = ∑ μ, covDerivVector k μ μ`. -/
noncomputable def nullExpansion (k : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  ∑ μ : Fin n, g.covDerivVector k μ μ x

/-- **Null Raychaudhuri trace identity** for a `C^2` affinely parameterized geodesic vector field
`k` on a `C^2` metric `g`:
`∑ μ, k^μ ∂_μ θ = -(∑ μ ν, (∇_μ k^ν)(∇_ν k^μ)) - ∑ μ ν, R_{μν} k^μ k^ν`. -/
theorem null_raychaudhuri_trace {k : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (hk : ∀ α : Fin n, ContDiffOn ℝ 2 (fun y => k y α) g.domain)
    (hgeod : ∀ y ∈ g.domain, ∀ μ : Fin n,
      ∑ ν : Fin n, k y ν * g.covDerivVector k ν μ y = 0) :
    ∑ μ : Fin n, k x μ * partialDeriv μ (g.nullExpansion k) x =
      -(∑ μ : Fin n, ∑ ν : Fin n, g.covDerivVector k μ ν x * g.covDerivVector k ν μ x) -
        ∑ μ : Fin n, ∑ ν : Fin n, g.ricci μ ν x * k x μ * k x ν := by
  have hdk : ∀ α : Fin n, DifferentiableAt ℝ (fun y => k y α) x :=
    fun α => differentiableAt_of_contDiffOn g.isOpen_domain hx (by norm_num) (hk α)
  have hdB : ∀ α β : Fin n, DifferentiableAt ℝ (g.velGrad k α β) x := by
    intro α β
    unfold velGrad covDerivVector
    exact (differentiableAt_partialDeriv β g.isOpen_domain hx le_rfl (hk α)).fun_add
      (DifferentiableAt.fun_sum fun σ _ =>
        (g.differentiableAt_christoffel hx hg α β σ).fun_mul (hdk σ))
  -- Step 1: Contract the Ricci identity `α = μ` and weight by `k^ν`
  have hricci_sum :
      ∑ μ : Fin n, ∑ ν : Fin n,
          k x ν * (g.covDerivTensor11 (fun y a b => g.covDerivVector k b a y) μ μ ν x -
            g.covDerivTensor11 (fun y a b => g.covDerivVector k b a y) ν μ μ x) =
        ∑ μ : Fin n, ∑ ν : Fin n, g.ricci μ ν x * k x μ * k x ν := by
    have hpt : ∀ μ ν : Fin n,
        g.covDerivTensor11 (fun y a b => g.covDerivVector k b a y) μ μ ν x -
          g.covDerivTensor11 (fun y a b => g.covDerivVector k b a y) ν μ μ x =
        ∑ σ : Fin n, g.riemann μ σ μ ν x * k x σ :=
      fun μ ν => g.ricci_identity_vector hx hg hk μ μ ν
    simp_rw [hpt, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext ν
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => ?_
    unfold ricci
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => by ring
  -- Step 2: Evaluate the second term `∑ μ ν, k^ν ∇_ν (∇_μ k^μ) = ∑ ν, k^ν ∂_ν θ`
  have hterm2 :
      ∑ μ : Fin n, ∑ ν : Fin n,
          k x ν * g.covDerivTensor11 (fun y a b => g.covDerivVector k b a y) ν μ μ x =
        ∑ ν : Fin n, k x ν * partialDeriv ν (g.nullExpansion k) x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    unfold covDerivTensor11 nullExpansion
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [partialDeriv_sum Finset.univ ν
      (fun μ _ => show DifferentiableAt ℝ (fun y => g.covDerivVector k μ μ y) x from hdB μ μ)]
    have hcancel :
        ∑ μ : Fin n, ∑ τ : Fin n, g.christoffel μ ν τ x * g.covDerivVector k μ τ x =
        ∑ μ : Fin n, ∑ τ : Fin n, g.christoffel τ ν μ x * g.covDerivVector k τ μ x :=
      Finset.sum_comm
    linarith
  -- Step 3: Evaluate the first term via `0 = ∇_μ a^μ = (∇_μ k^ν)(∇_ν k^μ) + k^ν ∇_μ (∇_ν k^μ)`
  have hterm1 :
      (∑ μ : Fin n, ∑ ν : Fin n, g.covDerivVector k μ ν x * g.covDerivVector k ν μ x) +
        ∑ μ : Fin n, ∑ ν : Fin n,
          k x ν * g.covDerivTensor11 (fun y a b => g.covDerivVector k b a y) μ μ ν x = 0 := by
    have hpt : ∀ μ : Fin n,
        g.covDerivVector (fun y a => g.congruenceAccel k a y) μ μ x =
          (∑ ν : Fin n, g.velGrad k ν μ x * g.velGrad k μ ν x) +
          ∑ ν : Fin n, k x ν *
            g.covDerivTensor11 (fun y a b => g.velGrad k a b y) μ μ ν x := by
      intro μ
      unfold covDerivVector congruenceAccel covDerivTensor11
      rw [partialDeriv_sum Finset.univ μ (fun ν _ => (hdk ν).fun_mul (hdB μ ν))]
      have hmul : ∀ ν : Fin n,
          partialDeriv μ (fun y => k y ν * g.velGrad k μ ν y) x =
            partialDeriv μ (fun y => k y ν) x * g.velGrad k μ ν x +
            k x ν * partialDeriv μ (g.velGrad k μ ν) x :=
        fun ν => partialDeriv_mul μ (hdk ν) (hdB μ ν)
      simp_rw [hmul, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hB :
          ∑ ν : Fin n, g.velGrad k ν μ x * g.velGrad k μ ν x =
            (∑ ν : Fin n, partialDeriv μ (fun y => k y ν) x * g.velGrad k μ ν x) +
            ∑ ν : Fin n, (∑ σ : Fin n, g.christoffel ν μ σ x * k x σ) * g.velGrad k μ ν x := by
        unfold velGrad covDerivVector
        simp_rw [add_mul, Finset.sum_add_distrib]
      have hΓ1 :
          ∑ σ : Fin n, g.christoffel μ μ σ x * ∑ ν : Fin n, k x ν * g.velGrad k σ ν x =
          ∑ ν : Fin n, k x ν * ∑ τ : Fin n, g.christoffel μ μ τ x * g.velGrad k τ ν x := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun σ _ => by ring
      have hΓ2 :
          ∑ ν : Fin n, (∑ σ : Fin n, g.christoffel ν μ σ x * k x σ) * g.velGrad k μ ν x =
          ∑ ν : Fin n, k x ν * ∑ τ : Fin n, g.christoffel τ μ ν x * g.velGrad k μ τ x := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => by ring
      rw [hB, hΓ1, hΓ2]
      ring
    have hdiv0 :
        ∑ μ : Fin n, g.covDerivVector (fun y a => g.congruenceAccel k a y) μ μ x = 0 := by
      refine Finset.sum_eq_zero fun μ _ => ?_
      unfold covDerivVector
      have hpd : partialDeriv μ (fun y => g.congruenceAccel k μ y) x = 0 := by
        rw [partialDeriv_congr_on μ g.isOpen_domain hx
          (fun y hy => show g.congruenceAccel k μ y = 0 from hgeod y hy μ)]
        simp
      have hsum : ∑ σ : Fin n, g.christoffel μ μ σ x * g.congruenceAccel k σ x = 0 :=
        Finset.sum_eq_zero fun σ _ => by rw [show g.congruenceAccel k σ x = 0 from hgeod x hx σ, mul_zero]
      rw [hpd, hsum, add_zero]
    simp_rw [hpt, Finset.sum_add_distrib] at hdiv0
    exact hdiv0
  simp_rw [mul_sub, Finset.sum_sub_distrib] at hricci_sum
  linarith

/-- For a `C^1` null vector field `k` (`g_{μν} k^μ k^ν = 0` on `g.domain`) on a `C^1` metric `g`,
the lowered covariant derivative is orthogonal to `k` in its first index:
`∑ α, k^α B_{αβ} = 0`, where `B_{αβ} = ∑ γ, g_{αγ} ∇_β k^γ`. -/
theorem sum_k_mul_velGradLower_eq_zero {k : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hk : ∀ α : Fin n, ContDiffOn ℝ 1 (fun y => k y α) g.domain)
    (hk_null : ∀ y ∈ g.domain, g.IsNull y (k y)) (β : Fin n) :
    ∑ α : Fin n, k x α * g.velGradLower k α β x = 0 := by
  have hdk : ∀ α : Fin n, DifferentiableAt ℝ (fun y => k y α) x :=
    fun α => differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl (hk α)
  have hdg : ∀ μ ν : Fin n, DifferentiableAt ℝ (fun y => g.val y μ ν) x :=
    fun μ ν => g.differentiableAt_val hx le_rfl hg μ ν
  have hpd0 : partialDeriv β (fun y => ∑ μ : Fin n, ∑ ν : Fin n,
      g.val y μ ν * k y μ * k y ν) x = 0 := by
    rw [partialDeriv_congr_on β g.isOpen_domain hx
      (fun y hy => by simpa [IsNull, inner] using hk_null y hy)]
    simp
  have hpd_expand :
      partialDeriv β (fun y => ∑ μ : Fin n, ∑ ν : Fin n, g.val y μ ν * k y μ * k y ν) x =
        (∑ μ : Fin n, ∑ ν : Fin n,
          partialDeriv β (fun y => g.val y μ ν) x * k x μ * k x ν) +
        (∑ μ : Fin n, ∑ ν : Fin n,
          g.val x μ ν * partialDeriv β (fun y => k y μ) x * k x ν) +
        (∑ μ : Fin n, ∑ ν : Fin n,
          g.val x μ ν * k x μ * partialDeriv β (fun y => k y ν) x) := by
    rw [partialDeriv_sum Finset.univ β (fun μ _ =>
      DifferentiableAt.fun_sum fun ν _ => ((hdg μ ν).fun_mul (hdk μ)).fun_mul (hdk ν))]
    have hinner : ∀ μ : Fin n,
        partialDeriv β (fun y => ∑ ν : Fin n, g.val y μ ν * k y μ * k y ν) x =
          ∑ ν : Fin n, (partialDeriv β (fun y => g.val y μ ν) x * k x μ * k x ν +
            g.val x μ ν * partialDeriv β (fun y => k y μ) x * k x ν +
            g.val x μ ν * k x μ * partialDeriv β (fun y => k y ν) x) := by
      intro μ
      rw [partialDeriv_sum Finset.univ β (fun ν _ =>
        ((hdg μ ν).fun_mul (hdk μ)).fun_mul (hdk ν))]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [partialDeriv_mul β ((hdg μ ν).fun_mul (hdk μ)) (hdk ν),
          partialDeriv_mul β (hdg μ ν) (hdk μ)]
      ring
    simp_rw [hinner, Finset.sum_add_distrib]
  have hsym_dk :
      ∑ μ : Fin n, ∑ ν : Fin n, g.val x μ ν * partialDeriv β (fun y => k y μ) x * k x ν =
      ∑ μ : Fin n, ∑ ν : Fin n, g.val x μ ν * k x μ * partialDeriv β (fun y => k y ν) x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [g.symm_apply hx ν μ]
    ring
  have hmc_term :
      ∑ μ : Fin n, ∑ ν : Fin n, partialDeriv β (fun y => g.val y μ ν) x * k x μ * k x ν =
      2 * ∑ μ : Fin n, ∑ γ : Fin n,
        g.val x μ γ * k x μ * ∑ σ : Fin n, g.christoffel γ β σ x * k x σ := by
    have hsplit : ∀ μ ν : Fin n,
        partialDeriv β (fun y => g.val y μ ν) x * k x μ * k x ν =
          (∑ ρ : Fin n, g.christoffel ρ β μ x * g.val x ρ ν * k x μ * k x ν) +
          (∑ ρ : Fin n, g.christoffel ρ β ν x * g.val x μ ρ * k x μ * k x ν) := by
      intro μ ν
      have hmc := g.metric_compatibility hx β μ ν
      have hdg_eq : partialDeriv β (fun y => g.val y μ ν) x =
          (∑ ρ : Fin n, g.christoffel ρ β μ x * g.val x ρ ν) +
          (∑ ρ : Fin n, g.christoffel ρ β ν x * g.val x μ ρ) := by linarith
      rw [hdg_eq]
      simp_rw [add_mul, Finset.sum_mul]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 :
        ∑ μ : Fin n, ∑ ν : Fin n, ∑ ρ : Fin n,
            g.christoffel ρ β μ x * g.val x ρ ν * k x μ * k x ν =
        ∑ ν : Fin n, ∑ ρ : Fin n,
            g.val x ν ρ * k x ν * ∑ μ : Fin n, g.christoffel ρ β μ x * k x μ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [g.symm_apply hx ρ ν]
      ring
    have h2 :
        ∑ μ : Fin n, ∑ ν : Fin n, ∑ ρ : Fin n,
            g.christoffel ρ β ν x * g.val x μ ρ * k x μ * k x ν =
        ∑ μ : Fin n, ∑ ρ : Fin n,
            g.val x μ ρ * k x μ * ∑ ν : Fin n, g.christoffel ρ β ν x * k x ν := by
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => by ring
    rw [h1, h2]
    ring
  have hcomb :
      ∑ α : Fin n, k x α * g.velGradLower k α β x =
        (∑ μ : Fin n, ∑ γ : Fin n,
          g.val x μ γ * k x μ * partialDeriv β (fun y => k y γ) x) +
        (∑ μ : Fin n, ∑ γ : Fin n,
          g.val x μ γ * k x μ * ∑ σ : Fin n, g.christoffel γ β σ x * k x σ) := by
    unfold velGradLower velGrad covDerivVector
    have hinner : ∀ α : Fin n,
        k x α * ∑ γ : Fin n, g.val x α γ * (partialDeriv β (fun y => k y γ) x +
          ∑ σ : Fin n, g.christoffel γ β σ x * k x σ) =
        (∑ γ : Fin n, g.val x α γ * k x α * partialDeriv β (fun y => k y γ) x) +
        (∑ γ : Fin n, g.val x α γ * k x α * ∑ σ : Fin n, g.christoffel γ β σ x * k x σ) := by
      intro α
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ _ => by ring
    simp_rw [hinner, Finset.sum_add_distrib]
  rw [hpd_expand, hsym_dk, hmc_term] at hpd0
  linarith

end MetricField

/-! ### 2. Transverse `(m - 1)`-dimensional screen-space Cauchy–Schwarz inequality -/

/-- Purely algebraic transverse Cauchy–Schwarz inequality on `ℝ^m` (`2 ≤ m`):
for a symmetric `m × m` array `A` and unit vector `n : Fin m → ℝ` (`‖n‖² = 1`),
the projected matrix `M = P A P` (with `P_{ij} = δ_{ij} - n_i n_j` of rank `m - 1`) satisfies
`(tr(P A))² / (m - 1) ≤ ‖P A P‖_F² = (nᵀ A n)² - 2 ‖A n‖² + ‖A‖_F²`. -/
private theorem spatial_transverse_cauchy_schwarz {m : ℕ} (hm : 2 ≤ m)
    (A : Fin m → Fin m → ℝ) (hA : ∀ i j, A i j = A j i)
    (n : Fin m → ℝ) (hn : ∑ i : Fin m, (n i) ^ 2 = 1) :
    ((∑ i : Fin m, A i i) - ∑ i : Fin m, ∑ j : Fin m, n i * A i j * n j) ^ 2 /
        ((m : ℝ) - 1) ≤
      (∑ i : Fin m, ∑ j : Fin m, n i * A i j * n j) ^ 2 -
        2 * (∑ i : Fin m, (∑ j : Fin m, A i j * n j) ^ 2) +
        ∑ i : Fin m, ∑ j : Fin m, (A i j) ^ 2 := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne'
  let An : Fin m → ℝ := fun i => ∑ j : Fin m, A i j * n j
  let lam : ℝ := ∑ i : Fin m, ∑ j : Fin m, n i * A i j * n j
  let θ : ℝ := (∑ i : Fin m, A i i) - lam
  let P : Fin m → Fin m → ℝ := fun i j => (if i = j then (1 : ℝ) else 0) - n i * n j
  let M : Fin m → Fin m → ℝ := fun i j => A i j - n i * An j - An i * n j + lam * n i * n j
  have hnAn : ∑ i : Fin m, n i * An i = lam := by
    dsimp [An, lam]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hAnn : ∑ i : Fin m, An i * n i = lam := by
    rw [← hnAn]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hA_nAn : ∑ i : Fin m, ∑ j : Fin m, A i j * n i * An j = ∑ j : Fin m, (An j) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc
      ∑ i : Fin m, A i j * n i * An j
        = (∑ i : Fin m, A j i * n i) * An j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [hA i j]
      _ = (An j) ^ 2 := by dsimp [An]; ring
  have hA_Ann : ∑ i : Fin m, ∑ j : Fin m, A i j * An i * n j = ∑ i : Fin m, (An i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      ∑ j : Fin m, A i j * An i * n j
        = An i * ∑ j : Fin m, A i j * n j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = (An i) ^ 2 := by dsimp [An]; ring
  have hnn : ∑ i : Fin m, ∑ j : Fin m, (n i) ^ 2 * (n j) ^ 2 = 1 := by
    calc
      ∑ i : Fin m, ∑ j : Fin m, (n i) ^ 2 * (n j) ^ 2
        = (∑ i : Fin m, (n i) ^ 2) * (∑ j : Fin m, (n j) ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = 1 := by rw [hn, one_mul]
  have hM_sq :
      ∑ i : Fin m, ∑ j : Fin m, (M i j) ^ 2 =
        lam ^ 2 - 2 * (∑ i : Fin m, (An i) ^ 2) + ∑ i : Fin m, ∑ j : Fin m, (A i j) ^ 2 := by
    have hterm : ∀ i j : Fin m,
        (M i j) ^ 2 =
          (A i j) ^ 2 +
          (n i) ^ 2 * (An j) ^ 2 +
          (An i) ^ 2 * (n j) ^ 2 +
          lam ^ 2 * ((n i) ^ 2 * (n j) ^ 2) -
          2 * (A i j * n i * An j) -
          2 * (A i j * An i * n j) +
          (2 * lam) * (n i * A i j * n j) +
          2 * ((n i * An i) * (n j * An j)) -
          (2 * lam) * ((n i) ^ 2 * (An j * n j)) -
          (2 * lam) * ((An i * n i) * (n j) ^ 2) := by
      intro i j; dsimp [M]; ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hpull : ∀ (c : ℝ) (f : Fin m → Fin m → ℝ),
        ∑ i : Fin m, ∑ j : Fin m, c * f i j = c * ∑ i : Fin m, ∑ j : Fin m, f i j := by
      intro c f; simp_rw [← Finset.mul_sum]
    simp_rw [hpull]
    have h1 : ∑ i : Fin m, ∑ j : Fin m, (n i) ^ 2 * (An j) ^ 2 = ∑ j : Fin m, (An j) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hn, one_mul]
    have h2 : ∑ i : Fin m, ∑ j : Fin m, (An i) ^ 2 * (n j) ^ 2 = ∑ i : Fin m, (An i) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hn, mul_one]
    have h3 : ∑ i : Fin m, ∑ j : Fin m, (n i * An i) * (n j * An j) = lam ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hnAn, sq]
    have h4 : ∑ i : Fin m, ∑ j : Fin m, (n i) ^ 2 * (An j * n j) = lam := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hn, hAnn, one_mul]
    have h5 : ∑ i : Fin m, ∑ j : Fin m, (An i * n i) * (n j) ^ 2 = lam := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hn, hAnn, mul_one]
    have hlam_eq : ∑ i : Fin m, ∑ j : Fin m, n i * A i j * n j = lam := rfl
    rw [h1, h2, hnn, hA_nAn, hA_Ann, hlam_eq, h3, h4, h5]
    ring
  have hP_sq : ∑ i : Fin m, ∑ j : Fin m, (P i j) ^ 2 = (m : ℝ) - 1 := by
    have hterm : ∀ i j : Fin m,
        (P i j) ^ 2 =
          (if i = j then (1 : ℝ) else 0) -
          2 * ((if i = j then (1 : ℝ) else 0) * (n i * n j)) +
          (n i) ^ 2 * (n j) ^ 2 := by
      intro i j
      dsimp [P]
      split_ifs <;> ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin m, ∑ j : Fin m, (if i = j then (1 : ℝ) else 0) = (m : ℝ) := by
      simp
    have h2 : ∑ i : Fin m, ∑ j : Fin m, 2 * ((if i = j then (1 : ℝ) else 0) * (n i * n j)) = 2 := by
      have : ∀ i : Fin m,
          ∑ j : Fin m, 2 * ((if i = j then (1 : ℝ) else 0) * (n i * n j)) = 2 * (n i) ^ 2 := by
        intro i; rw [← Finset.mul_sum]; simp [sq]
      simp_rw [this, ← Finset.mul_sum, hn, mul_one]
    rw [h1, h2, hnn]
    ring
  have hMP : ∑ i : Fin m, ∑ j : Fin m, M i j * P i j = θ := by
    have hterm : ∀ i j : Fin m,
        M i j * P i j =
          (if i = j then (1 : ℝ) else 0) * M i j - M i j * n i * n j := by
      intro i j; dsimp [P]; ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    have htr : ∑ i : Fin m, ∑ j : Fin m, (if i = j then (1 : ℝ) else 0) * M i j = θ := by
      have hdiag : ∀ i : Fin m,
          ∑ j : Fin m, (if i = j then (1 : ℝ) else 0) * M i j = M i i := fun i => by simp
      simp_rw [hdiag]
      have hMii : ∀ i : Fin m, M i i = A i i - 2 * (n i * An i) + lam * (n i) ^ 2 := by
        intro i; dsimp [M]; ring
      simp_rw [hMii, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hnAn, hn]
      dsimp [θ]
      ring
    have hnnM : ∑ i : Fin m, ∑ j : Fin m, M i j * n i * n j = 0 := by
      have hsplit : ∀ i j : Fin m,
          M i j * n i * n j =
            n i * A i j * n j - (n i) ^ 2 * (An j * n j) -
            (An i * n i) * (n j) ^ 2 + lam * ((n i) ^ 2 * (n j) ^ 2) := by
        intro i j; dsimp [M]; ring
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin m, ∑ j : Fin m, (n i) ^ 2 * (An j * n j) = lam := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hn, hAnn, one_mul]
      have h2 : ∑ i : Fin m, ∑ j : Fin m, (An i * n i) * (n j) ^ 2 = lam := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hn, hAnn, mul_one]
      have h3 : ∑ i : Fin m, ∑ j : Fin m, lam * ((n i) ^ 2 * (n j) ^ 2) = lam := by
        calc
          ∑ i : Fin m, ∑ j : Fin m, lam * ((n i) ^ 2 * (n j) ^ 2)
            = lam * ∑ i : Fin m, ∑ j : Fin m, (n i) ^ 2 * (n j) ^ 2 := by
              simp_rw [← Finset.mul_sum]
          _ = lam := by rw [hnn, mul_one]
      have hlam_eq : ∑ i : Fin m, ∑ j : Fin m, n i * A i j * n j = lam := rfl
      rw [hlam_eq, h1, h2, h3]
      ring
    rw [htr, hnnM, sub_zero]
  have hQ_nonneg :
      0 ≤ ∑ i : Fin m, ∑ j : Fin m, (M i j - (θ / ((m : ℝ) - 1)) * P i j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hQ_eq :
      ∑ i : Fin m, ∑ j : Fin m, (M i j - (θ / ((m : ℝ) - 1)) * P i j) ^ 2 =
        (lam ^ 2 - 2 * (∑ i : Fin m, (An i) ^ 2) + ∑ i : Fin m, ∑ j : Fin m, (A i j) ^ 2) -
          θ ^ 2 / ((m : ℝ) - 1) := by
    have hterm : ∀ i j : Fin m,
        (M i j - (θ / ((m : ℝ) - 1)) * P i j) ^ 2 =
          (M i j) ^ 2 -
          (2 * (θ / ((m : ℝ) - 1))) * (M i j * P i j) +
          (θ / ((m : ℝ) - 1)) ^ 2 * (P i j) ^ 2 := by
      intro i j; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hpull : ∀ (c : ℝ) (f : Fin m → Fin m → ℝ),
        ∑ i : Fin m, ∑ j : Fin m, c * f i j = c * ∑ i : Fin m, ∑ j : Fin m, f i j := by
      intro c f; simp_rw [← Finset.mul_sum]
    simp_rw [hpull]
    rw [hM_sq, hMP, hP_sq]
    field_simp [hm1_ne]
    ring
  rw [hQ_eq] at hQ_nonneg
  change θ ^ 2 / ((m : ℝ) - 1) ≤
    lam ^ 2 - 2 * (∑ i : Fin m, (An i) ^ 2) + ∑ i : Fin m, ∑ j : Fin m, (A i j) ^ 2
  linarith

namespace MetricField

/-- **Optical Cauchy–Schwarz inequality** on a Lorentzian orthonormal coframe
`e : OrthonormalCoframe m g (-1)` (`2 ≤ m`): for a `C^1` null vector field `k` that is
nonvanishing and twist-free (`B_{αβ} = B_{βα}`) at `x ∈ g.domain`,
`θ² / (m - 1) ≤ ∑ μ ν, (∇_μ k^ν)(∇_ν k^μ)`. -/
theorem null_optical_cauchy_schwarz {m : ℕ} (hm : 2 ≤ m)
    {g : MetricField (m + 1)} (e : OrthonormalCoframe m g (-1))
    {x : Fin (m + 1) → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    {k : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)}
    (hk : ∀ α : Fin (m + 1), ContDiffOn ℝ 1 (fun y => k y α) g.domain)
    (hk_null : ∀ y ∈ g.domain, g.IsNull y (k y))
    (hk_ne : k x ≠ 0)
    (hsymm : ∀ α β : Fin (m + 1),
      ∑ ρ : Fin (m + 1), g.val x α ρ * g.covDerivVector k β ρ x =
        ∑ ρ : Fin (m + 1), g.val x β ρ * g.covDerivVector k α ρ x) :
    (g.nullExpansion k x) ^ 2 / ((m : ℝ) - 1) ≤
      ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
        g.covDerivVector k μ ν x * g.covDerivVector k ν μ x := by
  have hB_symm : ∀ α β : Fin (m + 1), g.velGradLower k α β x = g.velGradLower k β α x :=
    fun α β => hsymm α β
  let S : Fin (m + 1) → Fin (m + 1) → ℝ := fun a b =>
    ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
      e.frame x α a * e.frame x β b * g.velGradLower k α β x
  have hS_symm : ∀ a b : Fin (m + 1), S a b = S b a := by
    intro a b
    dsimp [S]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [hB_symm β α]
    ring
  -- Frame expression for the expansion `θ = -S 0 0 + ∑ i, S i.succ i.succ`
  have hθ_eq : g.nullExpansion k x =
      (∑ i : Fin m, S i.succ i.succ) - S 0 0 := by
    have hstep : g.nullExpansion k x =
        ∑ a : Fin (m + 1), sigDiag m (-1) a * S a a := by
      unfold nullExpansion
      calc
        ∑ μ : Fin (m + 1), g.covDerivVector k μ μ x
          = ∑ μ : Fin (m + 1), ∑ α : Fin (m + 1), g.inv x μ α * g.velGradLower k α μ x := by
            refine Finset.sum_congr rfl fun μ _ => (g.sum_inv_mul_velGradLower hx k μ μ).symm
        _ = ∑ μ : Fin (m + 1), ∑ α : Fin (m + 1), ∑ a : Fin (m + 1),
              sigDiag m (-1) a * (e.frame x α a * e.frame x μ a * g.velGradLower k α μ x) := by
            refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ => ?_
            rw [e.inv_metric_eq hx μ α, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ a : Fin (m + 1), sigDiag m (-1) a * S a a := by
            conv_lhs =>
              arg 2; ext μ
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            dsimp [S]
            rw [Finset.mul_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum]
    rw [hstep, Fin.sum_univ_succ]
    simp only [sigDiag_zero, sigDiag_succ, one_mul, neg_one_mul]
    ring
  -- Frame expression for `∑ μ ν, (∇_μ k^ν)(∇_ν k^μ) = (S 0 0)² - 2 ∑ i, (S 0 i.succ)² + ∑ i j, (S i.succ j.succ)²`
  have hBsq_eq :
      ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
          g.covDerivVector k μ ν x * g.covDerivVector k ν μ x =
        (S 0 0) ^ 2 - 2 * (∑ i : Fin m, (S 0 i.succ) ^ 2) +
          ∑ i : Fin m, ∑ j : Fin m, (S i.succ j.succ) ^ 2 := by
    have hstep :
        ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
            g.covDerivVector k μ ν x * g.covDerivVector k ν μ x =
          ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
            sigDiag m (-1) a * sigDiag m (-1) b * (S a b) ^ 2 := by
      calc
        ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
            g.covDerivVector k μ ν x * g.covDerivVector k ν μ x
          = ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1), ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
              g.inv x ν α * g.inv x μ β * g.velGradLower k α μ x * g.velGradLower k β ν x := by
            refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
            change g.velGrad k ν μ x * g.velGrad k μ ν x = _
            rw [← g.sum_inv_mul_velGradLower hx k ν μ, ← g.sum_inv_mul_velGradLower hx k μ ν]
            change (∑ α : Fin (m + 1), g.inv x ν α * g.velGradLower k α μ x) *
                (∑ β : Fin (m + 1), g.inv x μ β * g.velGradLower k β ν x) = _
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => by ring
        _ = ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
              sigDiag m (-1) a * sigDiag m (-1) b *
                (∑ α : Fin (m + 1), ∑ μ : Fin (m + 1),
                  e.frame x α b * e.frame x μ a * g.velGradLower k α μ x) *
                (∑ β : Fin (m + 1), ∑ ν : Fin (m + 1),
                  e.frame x β a * e.frame x ν b * g.velGradLower k β ν x) := by
            have h1 : ∀ μ ν α β : Fin (m + 1),
                g.inv x ν α * g.inv x μ β * g.velGradLower k α μ x * g.velGradLower k β ν x =
                ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
                  sigDiag m (-1) a * sigDiag m (-1) b *
                    (e.frame x α b * e.frame x μ a * g.velGradLower k α μ x) *
                    (e.frame x β a * e.frame x ν b * g.velGradLower k β ν x) := by
              intro μ ν α β
              rw [e.inv_metric_eq hx μ β, e.inv_metric_eq hx ν α,
                  Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ => by ring
            simp_rw [h1]
            conv_lhs =>
              arg 2; ext μ; arg 2; ext ν; arg 2; ext α
              rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext μ; arg 2; ext ν
              rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext μ
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            conv_lhs =>
              arg 2; ext μ; arg 2; ext ν; arg 2; ext α
              rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext μ; arg 2; ext ν
              rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext μ
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            -- Reorder `(μ, ν, α, β)` -> `(α, μ, β, ν)`
            conv_lhs =>
              arg 2; ext μ
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.sum_comm]
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ν _ => by ring
        _ = ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
              sigDiag m (-1) a * sigDiag m (-1) b * (S a b) ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            change sigDiag m (-1) a * sigDiag m (-1) b * S b a * S a b = _
            rw [hS_symm b a]
            ring
    rw [hstep, Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ, sigDiag_zero, sigDiag_succ, one_mul, neg_one_mul,
      neg_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hsym : ∑ i : Fin m, (S i.succ 0) ^ 2 = ∑ i : Fin m, (S 0 i.succ) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [hS_symm i.succ 0]
    linarith
  -- Frame components `K a = ∑ μ, e^a_μ k^μ`
  let K : Fin (m + 1) → ℝ := fun a => ∑ μ : Fin (m + 1), e.coframe x a μ * k x μ
  have hK_null : -(K 0) ^ 2 + ∑ i : Fin m, (K i.succ) ^ 2 = 0 := by
    have h := e.inner_eq_frame hx (k x) (k x)
    rw [hk_null x hx] at h
    dsimp [K]
    simp only [sq]
    linarith
  have hK0_ne : K 0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, neg_zero, zero_add] at hK_null
    have hKi : ∀ i : Fin m, K i.succ = 0 := by
      intro i
      have hsq : (K i.succ) ^ 2 = 0 := by
        have hle := Finset.single_le_sum (f := fun j : Fin m => (K j.succ) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        linarith [sq_nonneg (K i.succ)]
      exact sq_eq_zero_iff.mp hsq
    have hKa : ∀ a : Fin (m + 1), K a = 0 := Fin.cases h0 hKi
    apply hk_ne
    ext μ
    calc
      k x μ = ∑ ν : Fin (m + 1), (if μ = ν then (1 : ℝ) else 0) * k x ν := by simp
      _ = ∑ ν : Fin (m + 1), (∑ a : Fin (m + 1), e.frame x μ a * e.coframe x a ν) * k x ν := by
          refine Finset.sum_congr rfl fun ν _ => by rw [e.sum_frame_mul_coframe hx μ ν]
      _ = ∑ a : Fin (m + 1), e.frame x μ a * K a := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          dsimp [K]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => by ring
      _ = 0 := Finset.sum_eq_zero fun a _ => by rw [hKa a, mul_zero]
  -- Orthogonality `∑ a, K a * S a b = 0` from `∑ α, k^α B_{αβ} = 0`
  have hKS : ∀ b : Fin (m + 1), ∑ a : Fin (m + 1), K a * S a b = 0 := by
    intro b
    calc
      ∑ a : Fin (m + 1), K a * S a b
        = ∑ β : Fin (m + 1), e.frame x β b *
            ∑ α : Fin (m + 1), (∑ μ : Fin (m + 1),
              (∑ a : Fin (m + 1), e.frame x α a * e.coframe x a μ) * k x μ) *
                g.velGradLower k α β x := by
          dsimp [K, S]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          conv_lhs =>
            arg 2; ext a; arg 2; ext μ
            rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext a
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => ?_
          conv_lhs =>
            arg 2; ext a
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ _ =>
            Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ β : Fin (m + 1), e.frame x β b *
            ∑ α : Fin (m + 1), k x α * g.velGradLower k α β x := by
          refine Finset.sum_congr rfl fun β _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun α _ => ?_
          congr 1
          calc
            ∑ μ : Fin (m + 1),
                (∑ a : Fin (m + 1), e.frame x α a * e.coframe x a μ) * k x μ
              = ∑ μ : Fin (m + 1), (if α = μ then (1 : ℝ) else 0) * k x μ := by
                refine Finset.sum_congr rfl fun μ _ => by rw [e.sum_frame_mul_coframe hx α μ]
            _ = k x α := by simp
      _ = 0 := by
          refine Finset.sum_eq_zero fun β _ => ?_
          rw [g.sum_k_mul_velGradLower_eq_zero hx hg hk hk_null β, mul_zero]
  -- Unit spatial direction `n_i = K_{i+1} / K_0`
  let n : Fin m → ℝ := fun i => K i.succ / K 0
  have hn_unit : ∑ i : Fin m, (n i) ^ 2 = 1 := by
    have h1 : ∑ i : Fin m, (n i) ^ 2 = (∑ i : Fin m, (K i.succ) ^ 2) / (K 0) ^ 2 := by
      dsimp [n]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by rw [div_pow]
    have hK0_sq : (K 0) ^ 2 ≠ 0 := pow_ne_zero 2 hK0_ne
    rw [h1]
    have hsum : ∑ i : Fin m, (K i.succ) ^ 2 = (K 0) ^ 2 := by linarith
    rw [hsum, div_self hK0_sq]
  have hS0j : ∀ j : Fin m, S 0 j.succ = -(∑ i : Fin m, S j.succ i.succ * n i) := by
    intro j
    have h0 := hKS j.succ
    rw [Fin.sum_univ_succ] at h0
    have hmul : K 0 * (S 0 j.succ + ∑ i : Fin m, S j.succ i.succ * n i) = 0 := by
      have hterm : K 0 * ∑ i : Fin m, S j.succ i.succ * n i =
          ∑ i : Fin m, K i.succ * S i.succ j.succ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [n]
        rw [hS_symm j.succ i.succ]
        field_simp [hK0_ne]
      linarith
    have hzero := (mul_eq_zero.mp hmul).resolve_left hK0_ne
    linarith
  have hS00 : S 0 0 = ∑ i : Fin m, ∑ j : Fin m, n i * S i.succ j.succ * n j := by
    have h0 := hKS 0
    rw [Fin.sum_univ_succ] at h0
    have hstep : K 0 * S 0 0 = -(∑ j : Fin m, K j.succ * S 0 j.succ) := by
      have : ∑ j : Fin m, K j.succ * S j.succ 0 = ∑ j : Fin m, K j.succ * S 0 j.succ :=
        Finset.sum_congr rfl fun j _ => by rw [hS_symm j.succ 0]
      linarith
    have hmul : K 0 * (S 0 0 - ∑ i : Fin m, ∑ j : Fin m, n i * S i.succ j.succ * n j) = 0 := by
      have hterm : K 0 * ∑ i : Fin m, ∑ j : Fin m, n i * S i.succ j.succ * n j =
          -(∑ j : Fin m, K j.succ * S 0 j.succ) := by
        rw [Finset.mul_sum]
        calc
          ∑ i : Fin m, K 0 * ∑ j : Fin m, n i * S i.succ j.succ * n j
            = ∑ i : Fin m, K i.succ * ∑ j : Fin m, S i.succ j.succ * n j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              dsimp [n]; field_simp [hK0_ne]
          _ = -(∑ i : Fin m, K i.succ * S 0 i.succ) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ => by rw [hS0j i]; ring
      linarith
    have hzero := (mul_eq_zero.mp hmul).resolve_left hK0_ne
    linarith
  rw [hθ_eq, hBsq_eq, hS00]
  have hS0_sq : ∑ i : Fin m, (S 0 i.succ) ^ 2 =
      ∑ i : Fin m, (∑ j : Fin m, S i.succ j.succ * n j) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [hS0j i, neg_sq]
  rw [hS0_sq]
  exact spatial_transverse_cauchy_schwarz hm (fun i j => S i.succ j.succ)
    (fun i j => hS_symm i.succ j.succ) n hn_unit

/-! ### 3. Null Energy Condition and Null Focusing Theorem -/

/-- **Null convergence condition from NEC**: under the Einstein field equations with arbitrary
cosmological constant `G_{μν} + Λ g_{μν} = κ² T_{μν}`, the Null Energy Condition implies
`R_{μν} k^μ k^ν ≥ 0` for every null vector `k` (both the `-(1/2) R g_{μν}` and `+Λ g_{μν}` terms
vanish identically on null vectors). -/
theorem ricci_null_nonneg_of_nec {n : ℕ} (g : MetricField n) {x : Fin n → ℝ}
    {Λ κ : ℝ} {T : Fin n → Fin n → (Fin n → ℝ) → ℝ}
    (hE : ∀ μ ν : Fin n, g.einstein μ ν x + Λ * g.val x μ ν = κ ^ 2 * T μ ν x)
    (hnec : g.SatisfiesNEC T x) {k : Fin n → ℝ} (hk : g.IsNull x k) :
    0 ≤ ∑ μ : Fin n, ∑ ν : Fin n, g.ricci μ ν x * k μ * k ν := by
  have hric : ∀ μ ν : Fin n,
      g.ricci μ ν x =
        κ ^ 2 * T μ ν x + ((1 / 2 : ℝ) * g.scalarCurvature x - Λ) * g.val x μ ν := by
    intro μ ν
    have hEμν := hE μ ν
    unfold einstein at hEμν
    linarith
  have hsum :
      ∑ μ : Fin n, ∑ ν : Fin n, g.ricci μ ν x * k μ * k ν =
        κ ^ 2 * contract02 T x k k +
          ((1 / 2 : ℝ) * g.scalarCurvature x - Λ) * g.inner x k k := by
    have hsplit : ∀ μ ν : Fin n,
        g.ricci μ ν x * k μ * k ν =
          κ ^ 2 * (T μ ν x * k μ * k ν) +
          ((1 / 2 : ℝ) * g.scalarCurvature x - Λ) * (g.val x μ ν * k μ * k ν) := by
      intro μ ν; rw [hric μ ν]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  rw [hsum, hk, mul_zero, add_zero]
  exact mul_nonneg (sq_nonneg κ) (hnec k hk)

/-- **Null Focusing Theorem from NEC** (general dimension `n = m + 1 ≥ 3`, `2 ≤ m`, with arbitrary
cosmological constant `Λ`): on a `C^2` Lorentzian spacetime with an `OrthonormalCoframe m g (-1)`
solving `G_{μν} + Λ g_{μν} = κ² T_{μν}` with NEC at `x`, any `C^2` twist-free affinely
parameterized null geodesic congruence `k` with `k x ≠ 0` satisfies
`k^μ ∂_μ θ ≤ -θ² / (m - 1)`. -/
theorem null_raychaudhuri_focusing_of_nec {m : ℕ} (hm : 2 ≤ m)
    {g : MetricField (m + 1)} (e : OrthonormalCoframe m g (-1))
    {x : Fin (m + 1) → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    {k : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)}
    (hk : ∀ α : Fin (m + 1), ContDiffOn ℝ 2 (fun y => k y α) g.domain)
    (hk_null : ∀ y ∈ g.domain, g.IsNull y (k y))
    (hk_ne : k x ≠ 0)
    (hgeod : ∀ y ∈ g.domain, ∀ μ : Fin (m + 1),
      ∑ ν : Fin (m + 1), k y ν * g.covDerivVector k ν μ y = 0)
    (hsymm : ∀ α β : Fin (m + 1),
      ∑ ρ : Fin (m + 1), g.val x α ρ * g.covDerivVector k β ρ x =
        ∑ ρ : Fin (m + 1), g.val x β ρ * g.covDerivVector k α ρ x)
    {Λ κ : ℝ} {T : Fin (m + 1) → Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ}
    (hE : ∀ μ ν : Fin (m + 1), g.einstein μ ν x + Λ * g.val x μ ν = κ ^ 2 * T μ ν x)
    (hnec : g.SatisfiesNEC T x) :
    ∑ μ : Fin (m + 1), k x μ * partialDeriv μ (g.nullExpansion k) x ≤
      -(g.nullExpansion k x) ^ 2 / ((m : ℝ) - 1) := by
  have htrace := g.null_raychaudhuri_trace hx hg hk hgeod
  have hcs := g.null_optical_cauchy_schwarz hm e hx
    (fun a b => (hg a b).of_le (by norm_num))
    (fun α => (hk α).of_le (by norm_num))
    hk_null hk_ne hsymm
  have hric := g.ricci_null_nonneg_of_nec hE hnec (hk_null x hx)
  rw [htrace, neg_div]
  linarith

/-- **Four-dimensional Null Focusing Theorem from NEC** (`m = 3`, `n = 4`):
under `G_{μν} + Λ g_{μν} = κ² T_{μν}` with NEC at `x`, any `C^2` twist-free affinely
parameterized null geodesic congruence `k` with `k x ≠ 0` satisfies
`k^μ ∂_μ θ ≤ -θ² / 2`. -/
theorem null_raychaudhuri_focusing_of_nec_4d
    {g : MetricField 4} (e : OrthonormalCoframe 3 g (-1))
    {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    {k : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hk : ∀ α : Fin 4, ContDiffOn ℝ 2 (fun y => k y α) g.domain)
    (hk_null : ∀ y ∈ g.domain, g.IsNull y (k y))
    (hk_ne : k x ≠ 0)
    (hgeod : ∀ y ∈ g.domain, ∀ μ : Fin 4,
      ∑ ν : Fin 4, k y ν * g.covDerivVector k ν μ y = 0)
    (hsymm : ∀ α β : Fin 4,
      ∑ ρ : Fin 4, g.val x α ρ * g.covDerivVector k β ρ x =
        ∑ ρ : Fin 4, g.val x β ρ * g.covDerivVector k α ρ x)
    {Λ κ : ℝ} {T : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hE : ∀ μ ν : Fin 4, g.einstein μ ν x + Λ * g.val x μ ν = κ ^ 2 * T μ ν x)
    (hnec : g.SatisfiesNEC T x) :
    ∑ μ : Fin 4, k x μ * partialDeriv μ (g.nullExpansion k) x ≤
      -(g.nullExpansion k x) ^ 2 / 2 := by
  have h := g.null_raychaudhuri_focusing_of_nec (by omega) e hx hg hk hk_null hk_ne hgeod hsymm hE hnec
  norm_num at h
  exact h

end MetricField

end PseudoRiemannian
