import PseudoRiemannian.Basic.CovariantDeriv
import PseudoRiemannian.Matter.StressEnergy

/-!
# Kinematical decomposition of a unit timelike congruence

This file defines the kinematical quantities of an arbitrary vector field / unit timelike
congruence `u` (`g_{μν} u^μ u^ν = -1`) on a pseudo-Riemannian `MetricField n`:

* `velGrad` (`B^α_β = ∇_β u^α`), `velGradLower` (`B_{αβ}`),
* `congruenceAccel` (`a^α = u^β ∇_β u^α`), `congruenceAccelLower` (`a_α`),
* `projTensor` (`h_{αβ} = g_{αβ} + u_α u_β`), `projVelGradLower` (`B̃_{αβ} = B_{αβ} + a_α u_β`),
* `congruenceExpansion` (`θ = ∇_μ u^μ`),
* `congruenceShear` (`σ_{αβ}`), `congruenceVorticity` (`ω_{αβ}`),
* `congruenceShearSq` (`σ² = σ_{αβ} σ^{αβ}`), `congruenceVorticitySq` (`ω² = ω_{αβ} ω^{αβ}`).

We prove (for `n ≥ 2`, `C^1` metric `g`, and `C^1` unit timelike congruence `u` on `g.domain`):
* `sum_u_mul_velGradLower_eq_zero`: `∑ α, u^α B_{αβ} = 0`,
* `congruenceShear_symm`, `congruenceShear_trace_zero`, `congruenceVorticity_antisymm`,
* `velGrad_sq_eq_decomposition`: `∑ α β, B^α_β B^β_α = θ² / (n - 1) + σ² - ω²`.
-/

namespace PseudoRiemannian

open scoped ContDiff

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-! ### 1. Kinematical quantities of a congruence -/

/-- Velocity gradient tensor `B^α_β = ∇_β u^α` of a vector field `u`. -/
noncomputable def velGrad (u : (Fin n → ℝ) → (Fin n → ℝ)) (α β : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  g.covDerivVector u β α x

/-- Lowered velocity gradient tensor `B_{αβ} = ∑ γ, g_{αγ} B^γ_β`. -/
noncomputable def velGradLower (u : (Fin n → ℝ) → (Fin n → ℝ)) (α β : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  ∑ γ : Fin n, g.val x α γ * g.velGrad u γ β x

/-- Four-acceleration of a congruence: `a^α = u^β ∇_β u^α = ∑ β, u^β B^α_β`. -/
noncomputable def congruenceAccel (u : (Fin n → ℝ) → (Fin n → ℝ)) (α : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  ∑ β : Fin n, u x β * g.velGrad u α β x

/-- Lowered four-acceleration: `a_α = ∑ γ, g_{αγ} a^γ`. -/
noncomputable def congruenceAccelLower (u : (Fin n → ℝ) → (Fin n → ℝ)) (α : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  ∑ γ : Fin n, g.val x α γ * g.congruenceAccel u γ x

/-- Spatial projection tensor orthogonal to a unit timelike vector `u`:
`h_{αβ} = g_{αβ} + u_α u_β`. -/
noncomputable def projTensor (u : (Fin n → ℝ) → (Fin n → ℝ)) (α β : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  g.val x α β + g.lowerVec u α x * g.lowerVec u β x

/-- Spatially projected velocity gradient `B̃_{αβ} = B_{αβ} + a_α u_β`. -/
noncomputable def projVelGradLower (u : (Fin n → ℝ) → (Fin n → ℝ)) (α β : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  g.velGradLower u α β x + g.congruenceAccelLower u α x * g.lowerVec u β x

/-- Expansion scalar of a congruence: `θ = ∇_μ u^μ = ∑ μ, B^μ_μ`. -/
noncomputable def congruenceExpansion (u : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) : ℝ :=
  ∑ μ : Fin n, g.velGrad u μ μ x

/-- Shear tensor of a congruence:
`σ_{αβ} = (1 / 2) (B̃_{αβ} + B̃_{βα}) - (θ / (n - 1)) h_{αβ}`. -/
noncomputable def congruenceShear (u : (Fin n → ℝ) → (Fin n → ℝ)) (α β : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (g.projVelGradLower u α β x + g.projVelGradLower u β α x) -
    (g.congruenceExpansion u x / ((n : ℝ) - 1)) * g.projTensor u α β x

/-- Vorticity (twist) tensor of a congruence:
`ω_{αβ} = (1 / 2) (B̃_{αβ} - B̃_{βα})`. -/
noncomputable def congruenceVorticity (u : (Fin n → ℝ) → (Fin n → ℝ)) (α β : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (g.projVelGradLower u α β x - g.projVelGradLower u β α x)

/-- Squared shear scalar `σ² = σ_{αβ} σ^{αβ} = ∑ α β γ δ, g^{αγ} g^{βδ} σ_{αβ} σ_{γδ}`. -/
noncomputable def congruenceShearSq (u : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) : ℝ :=
  ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
    g.inv x α γ * g.inv x β δ * g.congruenceShear u α β x * g.congruenceShear u γ δ x

/-- Squared vorticity scalar `ω² = ω_{αβ} ω^{αβ} = ∑ α β γ δ, g^{αγ} g^{βδ} ω_{αβ} ω_{γδ}`. -/
noncomputable def congruenceVorticitySq (u : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) : ℝ :=
  ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
    g.inv x α γ * g.inv x β δ * g.congruenceVorticity u α β x * g.congruenceVorticity u γ δ x

/-! ### 2. Orthogonality, symmetry, trace-free, and algebraic decomposition -/

/-- Raising the first index of `B_{αβ}` recovers `B^α_β`:
`∑ γ, g^{αγ} B_{γβ} = B^α_β`. -/
theorem sum_inv_mul_velGradLower {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (u : (Fin n → ℝ) → (Fin n → ℝ)) (α β : Fin n) :
    ∑ γ : Fin n, g.inv x α γ * g.velGradLower u γ β x = g.velGrad u α β x := by
  unfold velGradLower
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    ∑ τ : Fin n, ∑ γ : Fin n, g.inv x α γ * (g.val x γ τ * g.velGrad u τ β x)
      = ∑ τ : Fin n, (∑ γ : Fin n, g.inv x α γ * g.val x γ τ) * g.velGrad u τ β x := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun γ _ => by ring
    _ = ∑ τ : Fin n, (if α = τ then (1 : ℝ) else 0) * g.velGrad u τ β x := by
        refine Finset.sum_congr rfl fun τ _ => by rw [g.sum_inv_mul hx α τ]
    _ = g.velGrad u α β x := by simp

/-- Lowered four-acceleration as contraction with `B_{αβ}`: `a_α = ∑ β, u^β B_{αβ}`. -/
theorem congruenceAccelLower_eq_sum_u_mul_velGradLower
    (u : (Fin n → ℝ) → (Fin n → ℝ)) (α : Fin n) (x : Fin n → ℝ) :
    g.congruenceAccelLower u α x = ∑ β : Fin n, u x β * g.velGradLower u α β x := by
  unfold congruenceAccelLower congruenceAccel velGradLower
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => by ring

/-- For a unit timelike vector field `u` (`g_{μν} u^μ u^ν = -1`), `∑ α, u^α u_α = -1`. -/
theorem sum_u_mul_lowerVec_eq_neg_one {u : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hu : g.IsUnitTimelike u x) :
    ∑ α : Fin n, u x α * g.lowerVec u α x = -1 := by
  unfold lowerVec
  have h : ∑ α : Fin n, u x α * ∑ ν : Fin n, g.val x α ν * u x ν =
      ∑ α : Fin n, ∑ ν : Fin n, g.val x α ν * u x α * u x ν := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => by ring
  rw [h]
  exact hu

/-- For a `C^1` unit timelike congruence `u` on a `C^1` metric `g`, the velocity gradient is
orthogonal to `u` in its first index: `∑ α, u^α B_{αβ} = 0`. -/
theorem sum_u_mul_velGradLower_eq_zero {u : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hu : ∀ α : Fin n, ContDiffOn ℝ 1 (fun y => u y α) g.domain)
    (hu_unit : ∀ y ∈ g.domain, g.IsUnitTimelike u y) (β : Fin n) :
    ∑ α : Fin n, u x α * g.velGradLower u α β x = 0 := by
  have hdu : ∀ α : Fin n, DifferentiableAt ℝ (fun y => u y α) x :=
    fun α => differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl (hu α)
  have hdg : ∀ μ ν : Fin n, DifferentiableAt ℝ (fun y => g.val y μ ν) x :=
    fun μ ν => g.differentiableAt_val hx le_rfl hg μ ν
  have hpd0 : partialDeriv β (fun y => ∑ μ : Fin n, ∑ ν : Fin n,
      g.val y μ ν * u y μ * u y ν) x = 0 := by
    rw [partialDeriv_congr_on β g.isOpen_domain hx (fun y hy => hu_unit y hy)]
    simp
  have hpd_expand :
      partialDeriv β (fun y => ∑ μ : Fin n, ∑ ν : Fin n, g.val y μ ν * u y μ * u y ν) x =
        (∑ μ : Fin n, ∑ ν : Fin n,
          partialDeriv β (fun y => g.val y μ ν) x * u x μ * u x ν) +
        (∑ μ : Fin n, ∑ ν : Fin n,
          g.val x μ ν * partialDeriv β (fun y => u y μ) x * u x ν) +
        (∑ μ : Fin n, ∑ ν : Fin n,
          g.val x μ ν * u x μ * partialDeriv β (fun y => u y ν) x) := by
    rw [partialDeriv_sum Finset.univ β (fun μ _ =>
      DifferentiableAt.fun_sum fun ν _ => ((hdg μ ν).fun_mul (hdu μ)).fun_mul (hdu ν))]
    have hinner : ∀ μ : Fin n,
        partialDeriv β (fun y => ∑ ν : Fin n, g.val y μ ν * u y μ * u y ν) x =
          ∑ ν : Fin n, (partialDeriv β (fun y => g.val y μ ν) x * u x μ * u x ν +
            g.val x μ ν * partialDeriv β (fun y => u y μ) x * u x ν +
            g.val x μ ν * u x μ * partialDeriv β (fun y => u y ν) x) := by
      intro μ
      rw [partialDeriv_sum Finset.univ β (fun ν _ =>
        ((hdg μ ν).fun_mul (hdu μ)).fun_mul (hdu ν))]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [partialDeriv_mul β ((hdg μ ν).fun_mul (hdu μ)) (hdu ν),
          partialDeriv_mul β (hdg μ ν) (hdu μ)]
      ring
    simp_rw [hinner, Finset.sum_add_distrib]
  have hsym_du :
      ∑ μ : Fin n, ∑ ν : Fin n, g.val x μ ν * partialDeriv β (fun y => u y μ) x * u x ν =
      ∑ μ : Fin n, ∑ ν : Fin n, g.val x μ ν * u x μ * partialDeriv β (fun y => u y ν) x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [g.symm_apply hx ν μ]
    ring
  have hmc_term :
      ∑ μ : Fin n, ∑ ν : Fin n, partialDeriv β (fun y => g.val y μ ν) x * u x μ * u x ν =
      2 * ∑ μ : Fin n, ∑ γ : Fin n,
        g.val x μ γ * u x μ * ∑ σ : Fin n, g.christoffel γ β σ x * u x σ := by
    have hsplit : ∀ μ ν : Fin n,
        partialDeriv β (fun y => g.val y μ ν) x * u x μ * u x ν =
          (∑ ρ : Fin n, g.christoffel ρ β μ x * g.val x ρ ν * u x μ * u x ν) +
          (∑ ρ : Fin n, g.christoffel ρ β ν x * g.val x μ ρ * u x μ * u x ν) := by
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
            g.christoffel ρ β μ x * g.val x ρ ν * u x μ * u x ν =
        ∑ ν : Fin n, ∑ ρ : Fin n,
            g.val x ν ρ * u x ν * ∑ μ : Fin n, g.christoffel ρ β μ x * u x μ := by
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
            g.christoffel ρ β ν x * g.val x μ ρ * u x μ * u x ν =
        ∑ μ : Fin n, ∑ ρ : Fin n,
            g.val x μ ρ * u x μ * ∑ ν : Fin n, g.christoffel ρ β ν x * u x ν := by
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => by ring
    rw [h1, h2]
    ring
  have hcomb :
      ∑ α : Fin n, u x α * g.velGradLower u α β x =
        (∑ μ : Fin n, ∑ γ : Fin n,
          g.val x μ γ * u x μ * partialDeriv β (fun y => u y γ) x) +
        (∑ μ : Fin n, ∑ γ : Fin n,
          g.val x μ γ * u x μ * ∑ σ : Fin n, g.christoffel γ β σ x * u x σ) := by
    unfold velGradLower velGrad covDerivVector
    have hinner : ∀ α : Fin n,
        u x α * ∑ γ : Fin n, g.val x α γ * (partialDeriv β (fun y => u y γ) x +
          ∑ σ : Fin n, g.christoffel γ β σ x * u x σ) =
        (∑ γ : Fin n, g.val x α γ * u x α * partialDeriv β (fun y => u y γ) x) +
        (∑ γ : Fin n, g.val x α γ * u x α * ∑ σ : Fin n, g.christoffel γ β σ x * u x σ) := by
      intro α
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ _ => by ring
    simp_rw [hinner, Finset.sum_add_distrib]
  rw [hpd_expand, hsym_du, hmc_term] at hpd0
  linarith

/-- Orthogonality of the four-acceleration to `u`: `∑ α, u^α a_α = 0`. -/
theorem sum_u_mul_congruenceAccelLower_eq_zero {u : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hu : ∀ α : Fin n, ContDiffOn ℝ 1 (fun y => u y α) g.domain)
    (hu_unit : ∀ y ∈ g.domain, g.IsUnitTimelike u y) :
    ∑ α : Fin n, u x α * g.congruenceAccelLower u α x = 0 := by
  simp_rw [g.congruenceAccelLower_eq_sum_u_mul_velGradLower, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun β _ => ?_
  calc
    ∑ α : Fin n, u x α * (u x β * g.velGradLower u α β x)
      = u x β * ∑ α : Fin n, u x α * g.velGradLower u α β x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by ring
    _ = 0 := by rw [g.sum_u_mul_velGradLower_eq_zero hx hg hu hu_unit β, mul_zero]

/-- Symmetry of the projection tensor `h_{αβ} = h_{βα}` on `g.domain`. -/
theorem projTensor_symm {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (u : (Fin n → ℝ) → (Fin n → ℝ)) (α β : Fin n) :
    g.projTensor u α β x = g.projTensor u β α x := by
  unfold projTensor
  rw [g.symm_apply hx α β]
  ring

/-- Orthogonality of the projection tensor: `∑ α, u^α h_{αβ} = 0`. -/
theorem sum_u_mul_projTensor_eq_zero {x : Fin n → ℝ} (hx : x ∈ g.domain)
    {u : (Fin n → ℝ) → (Fin n → ℝ)} (hu : g.IsUnitTimelike u x) (β : Fin n) :
    ∑ α : Fin n, u x α * g.projTensor u α β x = 0 := by
  unfold projTensor
  simp_rw [mul_add, Finset.sum_add_distrib]
  have h1 : ∑ α : Fin n, u x α * g.val x α β = g.lowerVec u β x := by
    unfold lowerVec
    refine Finset.sum_congr rfl fun α _ => by rw [g.symm_apply hx α β]; ring
  have h2 : ∑ α : Fin n, u x α * (g.lowerVec u α x * g.lowerVec u β x) = -g.lowerVec u β x := by
    have hmul : ∑ α : Fin n, u x α * (g.lowerVec u α x * g.lowerVec u β x) =
        (∑ α : Fin n, u x α * g.lowerVec u α x) * g.lowerVec u β x := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => by ring
    rw [hmul, g.sum_u_mul_lowerVec_eq_neg_one hu]
    ring
  rw [h1, h2]
  ring

/-- Metric trace of the projection tensor: `∑ α β, g^{αβ} h_{αβ} = n - 1`. -/
theorem trace_projTensor {x : Fin n → ℝ} (hx : x ∈ g.domain)
    {u : (Fin n → ℝ) → (Fin n → ℝ)} (hu : g.IsUnitTimelike u x) :
    ∑ α : Fin n, ∑ β : Fin n, g.inv x α β * g.projTensor u α β x = (n : ℝ) - 1 := by
  unfold projTensor
  simp_rw [mul_add, Finset.sum_add_distrib]
  have h1 : ∑ α : Fin n, ∑ β : Fin n, g.inv x α β * g.val x α β = (n : ℝ) :=
    g.trace_val hx
  have h2 : ∑ α : Fin n, ∑ β : Fin n, g.inv x α β * (g.lowerVec u α x * g.lowerVec u β x) = -1 := by
    calc
      ∑ α : Fin n, ∑ β : Fin n, g.inv x α β * (g.lowerVec u α x * g.lowerVec u β x)
        = ∑ α : Fin n, (∑ β : Fin n, g.inv x α β * g.lowerVec u β x) * g.lowerVec u α x := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun β _ => by ring
      _ = ∑ α : Fin n, u x α * g.lowerVec u α x := by
          refine Finset.sum_congr rfl fun α _ => by rw [g.sum_inv_mul_lowerVec hx u α]
      _ = -1 := g.sum_u_mul_lowerVec_eq_neg_one hu
  rw [h1, h2]
  ring

/-- Orthogonality of `B̃_{αβ}` in its first index: `∑ α, u^α B̃_{αβ} = 0`. -/
theorem sum_u_mul_projVelGradLower_left {u : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hu : ∀ α : Fin n, ContDiffOn ℝ 1 (fun y => u y α) g.domain)
    (hu_unit : ∀ y ∈ g.domain, g.IsUnitTimelike u y) (β : Fin n) :
    ∑ α : Fin n, u x α * g.projVelGradLower u α β x = 0 := by
  unfold projVelGradLower
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [g.sum_u_mul_velGradLower_eq_zero hx hg hu hu_unit β, zero_add]
  calc
    ∑ α : Fin n, u x α * (g.congruenceAccelLower u α x * g.lowerVec u β x)
      = (∑ α : Fin n, u x α * g.congruenceAccelLower u α x) * g.lowerVec u β x := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => by ring
    _ = 0 := by rw [g.sum_u_mul_congruenceAccelLower_eq_zero hx hg hu hu_unit, zero_mul]

/-- Orthogonality of `B̃_{αβ}` in its second index: `∑ β, u^β B̃_{αβ} = 0`. -/
theorem sum_u_mul_projVelGradLower_right {u : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hu : g.IsUnitTimelike u x) (α : Fin n) :
    ∑ β : Fin n, u x β * g.projVelGradLower u α β x = 0 := by
  unfold projVelGradLower
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [← g.congruenceAccelLower_eq_sum_u_mul_velGradLower u α x]
  have h2 : ∑ β : Fin n, u x β * (g.congruenceAccelLower u α x * g.lowerVec u β x) =
      g.congruenceAccelLower u α x * ∑ β : Fin n, u x β * g.lowerVec u β x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by ring
  rw [h2, g.sum_u_mul_lowerVec_eq_neg_one hu]
  ring

/-- Metric trace of `B̃_{αβ}` equals the expansion scalar `θ`:
`∑ α β, g^{αβ} B̃_{αβ} = θ`. -/
theorem trace_projVelGradLower {u : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hu : ∀ α : Fin n, ContDiffOn ℝ 1 (fun y => u y α) g.domain)
    (hu_unit : ∀ y ∈ g.domain, g.IsUnitTimelike u y) :
    ∑ α : Fin n, ∑ β : Fin n, g.inv x α β * g.projVelGradLower u α β x =
      g.congruenceExpansion u x := by
  unfold projVelGradLower congruenceExpansion
  simp_rw [mul_add, Finset.sum_add_distrib]
  have h1 : ∑ α : Fin n, ∑ β : Fin n, g.inv x α β * g.velGradLower u α β x =
      ∑ β : Fin n, g.velGrad u β β x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    calc
      ∑ α : Fin n, g.inv x α β * g.velGradLower u α β x
        = ∑ α : Fin n, g.inv x β α * g.velGradLower u α β x :=
          Finset.sum_congr rfl fun α _ => by rw [g.inv_symm_apply hx α β]
      _ = g.velGrad u β β x := g.sum_inv_mul_velGradLower hx u β β
  have h2 : ∑ α : Fin n, ∑ β : Fin n,
      g.inv x α β * (g.congruenceAccelLower u α x * g.lowerVec u β x) = 0 := by
    calc
      ∑ α : Fin n, ∑ β : Fin n,
          g.inv x α β * (g.congruenceAccelLower u α x * g.lowerVec u β x)
        = ∑ α : Fin n, (∑ β : Fin n, g.inv x α β * g.lowerVec u β x) *
            g.congruenceAccelLower u α x := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun β _ => by ring
      _ = ∑ α : Fin n, u x α * g.congruenceAccelLower u α x := by
          refine Finset.sum_congr rfl fun α _ => by rw [g.sum_inv_mul_lowerVec hx u α]
      _ = 0 := g.sum_u_mul_congruenceAccelLower_eq_zero hx hg hu hu_unit
  rw [h1, h2, add_zero]

/-- Symmetry of the shear tensor `σ_{αβ} = σ_{βα}` on `g.domain`. -/
theorem congruenceShear_symm {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (u : (Fin n → ℝ) → (Fin n → ℝ)) (α β : Fin n) :
    g.congruenceShear u α β x = g.congruenceShear u β α x := by
  unfold congruenceShear
  rw [g.projTensor_symm hx u α β]
  ring

/-- Antisymmetry of the vorticity tensor `ω_{αβ} = -ω_{βα}`. -/
theorem congruenceVorticity_antisymm (u : (Fin n → ℝ) → (Fin n → ℝ)) (α β : Fin n)
    (x : Fin n → ℝ) :
    g.congruenceVorticity u α β x = -g.congruenceVorticity u β α x := by
  unfold congruenceVorticity
  ring

/-- The shear tensor is trace-free: `∑ α β, g^{αβ} σ_{αβ} = 0` for `n ≥ 2`. -/
theorem congruenceShear_trace_zero (hn : 2 ≤ n) {u : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hu : ∀ α : Fin n, ContDiffOn ℝ 1 (fun y => u y α) g.domain)
    (hu_unit : ∀ y ∈ g.domain, g.IsUnitTimelike u y) :
    ∑ α : Fin n, ∑ β : Fin n, g.inv x α β * g.congruenceShear u α β x = 0 := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  unfold congruenceShear
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have htr1 :
      ∑ α : Fin n, ∑ β : Fin n,
          g.inv x α β * ((1 / 2 : ℝ) * g.projVelGradLower u α β x) =
        (1 / 2 : ℝ) * g.congruenceExpansion u x := by
    rw [← g.trace_projVelGradLower hx hg hu hu_unit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by ring
  have htr2 :
      ∑ α : Fin n, ∑ β : Fin n,
          g.inv x α β * ((1 / 2 : ℝ) * g.projVelGradLower u β α x) =
        (1 / 2 : ℝ) * g.congruenceExpansion u x := by
    rw [Finset.sum_comm, ← g.trace_projVelGradLower hx hg hu hu_unit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [g.inv_symm_apply hx β α]
    ring
  have htr3 :
      ∑ α : Fin n, ∑ β : Fin n,
          g.inv x α β * ((g.congruenceExpansion u x / ((n : ℝ) - 1)) * g.projTensor u α β x) =
        g.congruenceExpansion u x := by
    calc
      ∑ α : Fin n, ∑ β : Fin n,
          g.inv x α β * ((g.congruenceExpansion u x / ((n : ℝ) - 1)) * g.projTensor u α β x)
        = (g.congruenceExpansion u x / ((n : ℝ) - 1)) *
            ∑ α : Fin n, ∑ β : Fin n, g.inv x α β * g.projTensor u α β x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => by ring
      _ = (g.congruenceExpansion u x / ((n : ℝ) - 1)) * ((n : ℝ) - 1) := by
          rw [g.trace_projTensor hx (hu_unit x hx)]
      _ = g.congruenceExpansion u x := div_mul_cancel₀ _ hn1
  rw [htr1, htr2, htr3]
  ring

/-- Orthogonality of the shear tensor to `u`: `∑ α, u^α σ_{αβ} = 0`. -/
theorem sum_u_mul_congruenceShear_eq_zero {u : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hu : ∀ α : Fin n, ContDiffOn ℝ 1 (fun y => u y α) g.domain)
    (hu_unit : ∀ y ∈ g.domain, g.IsUnitTimelike u y) (β : Fin n) :
    ∑ α : Fin n, u x α * g.congruenceShear u α β x = 0 := by
  unfold congruenceShear
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ α : Fin n, u x α * ((1 / 2 : ℝ) * g.projVelGradLower u α β x) = 0 := by
    calc
      ∑ α : Fin n, u x α * ((1 / 2 : ℝ) * g.projVelGradLower u α β x)
        = (1 / 2 : ℝ) * ∑ α : Fin n, u x α * g.projVelGradLower u α β x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => by ring
      _ = 0 := by rw [g.sum_u_mul_projVelGradLower_left hx hg hu hu_unit β, mul_zero]
  have h2 : ∑ α : Fin n, u x α * ((1 / 2 : ℝ) * g.projVelGradLower u β α x) = 0 := by
    calc
      ∑ α : Fin n, u x α * ((1 / 2 : ℝ) * g.projVelGradLower u β α x)
        = (1 / 2 : ℝ) * ∑ α : Fin n, u x α * g.projVelGradLower u β α x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => by ring
      _ = 0 := by rw [g.sum_u_mul_projVelGradLower_right (hu_unit x hx) β, mul_zero]
  have h3 : ∑ α : Fin n, u x α *
      ((g.congruenceExpansion u x / ((n : ℝ) - 1)) * g.projTensor u α β x) = 0 := by
    calc
      ∑ α : Fin n, u x α *
          ((g.congruenceExpansion u x / ((n : ℝ) - 1)) * g.projTensor u α β x)
        = (g.congruenceExpansion u x / ((n : ℝ) - 1)) *
            ∑ α : Fin n, u x α * g.projTensor u α β x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => by ring
      _ = 0 := by rw [g.sum_u_mul_projTensor_eq_zero hx (hu_unit x hx) β, mul_zero]
  rw [h1, h2, h3]
  ring

/-- Helper: symmetry of the metric inner product on `(0, 2)` tensors:
`∑ α β γ δ, g^{αγ} g^{βδ} A_{αβ} B_{γδ} = ∑ α β γ δ, g^{αγ} g^{βδ} B_{αβ} A_{γδ}`. -/
private theorem sum4_inv_swap {x : Fin n → ℝ} (hx : x ∈ g.domain) (A B : Fin n → Fin n → ℝ) :
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
      g.inv x α γ * g.inv x β δ * A α β * B γ δ =
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
      g.inv x α γ * g.inv x β δ * B α β * A γ δ := by
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2; ext β; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext γ
    rw [Finset.sum_comm]
    arg 2; ext α; rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext γ; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ =>
    Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [g.inv_symm_apply hx α γ, g.inv_symm_apply hx β δ]
  ring

/-- Algebraic decomposition of `B^α_β B^β_α` into expansion, shear, and vorticity:
`∑ α β, B^α_β B^β_α = θ² / (n - 1) + σ² - ω²` (for `n ≥ 2`). -/
theorem velGrad_sq_eq_decomposition (hn : 2 ≤ n) {u : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hu : ∀ α : Fin n, ContDiffOn ℝ 1 (fun y => u y α) g.domain)
    (hu_unit : ∀ y ∈ g.domain, g.IsUnitTimelike u y) :
    ∑ α : Fin n, ∑ β : Fin n, g.velGrad u α β x * g.velGrad u β α x =
      (g.congruenceExpansion u x) ^ 2 / ((n : ℝ) - 1) +
        g.congruenceShearSq u x - g.congruenceVorticitySq u x := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hunit : g.IsUnitTimelike u x := hu_unit x hx
  -- Step 1: Express `∑ α β, B^α_β B^β_α` via `B̃_{αβ} B̃_{δγ}`
  have hstep1 :
      ∑ α : Fin n, ∑ β : Fin n, g.velGrad u α β x * g.velGrad u β α x =
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
        g.inv x α γ * g.inv x β δ * g.projVelGradLower u α β x * g.projVelGradLower u δ γ x := by
    have hB :
        ∑ α : Fin n, ∑ β : Fin n, g.velGrad u α β x * g.velGrad u β α x =
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
          g.inv x α γ * g.inv x β δ * g.velGradLower u α β x * g.velGradLower u δ γ x := by
      calc
        ∑ α : Fin n, ∑ β : Fin n, g.velGrad u α β x * g.velGrad u β α x
          = ∑ γ : Fin n, ∑ β : Fin n, g.velGrad u γ β x * g.velGrad u β γ x := rfl
        _ = ∑ γ : Fin n, ∑ β : Fin n,
              (∑ α : Fin n, g.inv x γ α * g.velGradLower u α β x) *
              (∑ δ : Fin n, g.inv x β δ * g.velGradLower u δ γ x) := by
            refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun β _ => ?_
            rw [g.sum_inv_mul_velGradLower hx u γ β, g.sum_inv_mul_velGradLower hx u β γ]
        _ = ∑ γ : Fin n, ∑ β : Fin n, ∑ α : Fin n, ∑ δ : Fin n,
              g.inv x α γ * g.inv x β δ * g.velGradLower u α β x * g.velGradLower u δ γ x := by
            refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun δ _ => ?_
            rw [g.inv_symm_apply hx α γ]
            ring
        _ = ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
              g.inv x α γ * g.inv x β δ * g.velGradLower u α β x * g.velGradLower u δ γ x := by
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext β
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
    have hexpand : ∀ α β γ δ : Fin n,
        g.inv x α γ * g.inv x β δ * g.projVelGradLower u α β x * g.projVelGradLower u δ γ x =
          g.inv x α γ * g.inv x β δ * g.velGradLower u α β x * g.velGradLower u δ γ x +
          g.inv x α γ * g.inv x β δ * g.velGradLower u α β x *
            (g.congruenceAccelLower u δ x * g.lowerVec u γ x) +
          g.inv x α γ * g.inv x β δ * (g.congruenceAccelLower u α x * g.lowerVec u β x) *
            g.velGradLower u δ γ x +
          g.inv x α γ * g.inv x β δ * (g.congruenceAccelLower u α x * g.lowerVec u β x) *
            (g.congruenceAccelLower u δ x * g.lowerVec u γ x) := by
      intro α β γ δ; unfold projVelGradLower; ring
    simp_rw [hexpand, Finset.sum_add_distrib]
    have hc1 :
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
          g.inv x α γ * g.inv x β δ * g.velGradLower u α β x *
            (g.congruenceAccelLower u δ x * g.lowerVec u γ x) = 0 := by
      have hinner : ∀ β δ : Fin n,
          ∑ α : Fin n, ∑ γ : Fin n,
            g.inv x α γ * g.inv x β δ * g.velGradLower u α β x *
              (g.congruenceAccelLower u δ x * g.lowerVec u γ x) = 0 := by
        intro β δ
        calc
          ∑ α : Fin n, ∑ γ : Fin n,
              g.inv x α γ * g.inv x β δ * g.velGradLower u α β x *
                (g.congruenceAccelLower u δ x * g.lowerVec u γ x)
            = g.inv x β δ * g.congruenceAccelLower u δ x *
                ∑ α : Fin n, (∑ γ : Fin n, g.inv x α γ * g.lowerVec u γ x) *
                  g.velGradLower u α β x := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun γ _ => by ring
          _ = g.inv x β δ * g.congruenceAccelLower u δ x *
                ∑ α : Fin n, u x α * g.velGradLower u α β x := by
              congr 1
              refine Finset.sum_congr rfl fun α _ => by rw [g.sum_inv_mul_lowerVec hx u α]
          _ = 0 := by rw [g.sum_u_mul_velGradLower_eq_zero hx hg hu hu_unit β, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun β _ => ?_
      conv_lhs => arg 2; ext α; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun δ _ => hinner β δ
    have hc2 :
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
          g.inv x α γ * g.inv x β δ * (g.congruenceAccelLower u α x * g.lowerVec u β x) *
            g.velGradLower u δ γ x = 0 := by
      refine Finset.sum_eq_zero fun α _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun γ _ => ?_
      rw [Finset.sum_comm]
      calc
        ∑ δ : Fin n, ∑ β : Fin n,
            g.inv x α γ * g.inv x β δ * (g.congruenceAccelLower u α x * g.lowerVec u β x) *
              g.velGradLower u δ γ x
          = g.inv x α γ * g.congruenceAccelLower u α x *
              ∑ δ : Fin n, (∑ β : Fin n, g.inv x δ β * g.lowerVec u β x) *
                g.velGradLower u δ γ x := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun δ _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => by rw [g.inv_symm_apply hx β δ]; ring
        _ = g.inv x α γ * g.congruenceAccelLower u α x *
              ∑ δ : Fin n, u x δ * g.velGradLower u δ γ x := by
            congr 1
            refine Finset.sum_congr rfl fun δ _ => by rw [g.sum_inv_mul_lowerVec hx u δ]
        _ = 0 := by rw [g.sum_u_mul_velGradLower_eq_zero hx hg hu hu_unit γ, mul_zero]
    have hc3 :
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
          g.inv x α γ * g.inv x β δ * (g.congruenceAccelLower u α x * g.lowerVec u β x) *
            (g.congruenceAccelLower u δ x * g.lowerVec u γ x) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun β _ => ?_
      conv_lhs => arg 2; ext α; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun δ _ => ?_
      calc
        ∑ α : Fin n, ∑ γ : Fin n,
            g.inv x α γ * g.inv x β δ * (g.congruenceAccelLower u α x * g.lowerVec u β x) *
              (g.congruenceAccelLower u δ x * g.lowerVec u γ x)
          = g.inv x β δ * g.lowerVec u β x * g.congruenceAccelLower u δ x *
              ∑ α : Fin n, (∑ γ : Fin n, g.inv x α γ * g.lowerVec u γ x) *
                g.congruenceAccelLower u α x := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun γ _ => by ring
        _ = g.inv x β δ * g.lowerVec u β x * g.congruenceAccelLower u δ x *
              ∑ α : Fin n, u x α * g.congruenceAccelLower u α x := by
            congr 1
            refine Finset.sum_congr rfl fun α _ => by rw [g.sum_inv_mul_lowerVec hx u α]
        _ = 0 := by rw [g.sum_u_mul_congruenceAccelLower_eq_zero hx hg hu hu_unit, mul_zero]
    rw [hB, hc1, hc2, hc3, add_zero, add_zero, add_zero]
  -- Step 2: Split `B̃ = S + ω` where `S = σ + (θ / (n - 1)) h`
  let c : ℝ := g.congruenceExpansion u x / ((n : ℝ) - 1)
  let S : Fin n → Fin n → ℝ := fun α β => g.congruenceShear u α β x + c * g.projTensor u α β x
  have hBtilde : ∀ α β : Fin n,
      g.projVelGradLower u α β x = S α β + g.congruenceVorticity u α β x := by
    intro α β; simp only [S, c, congruenceShear, congruenceVorticity]; ring
  have hBtilde_swap : ∀ γ δ : Fin n,
      g.projVelGradLower u δ γ x = S γ δ - g.congruenceVorticity u γ δ x := by
    intro γ δ
    rw [hBtilde δ γ, g.congruenceVorticity_antisymm u δ γ x]
    have hS : S δ γ = S γ δ := by
      simp only [S]
      rw [g.congruenceShear_symm hx u δ γ, g.projTensor_symm hx u δ γ]
    rw [hS]; ring
  have hstep2 :
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
        g.inv x α γ * g.inv x β δ * g.projVelGradLower u α β x * g.projVelGradLower u δ γ x =
      (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
        g.inv x α γ * g.inv x β δ * S α β * S γ δ) -
      g.congruenceVorticitySq u x := by
    have hterm : ∀ α β γ δ : Fin n,
        g.inv x α γ * g.inv x β δ * g.projVelGradLower u α β x * g.projVelGradLower u δ γ x =
          g.inv x α γ * g.inv x β δ * S α β * S γ δ -
          g.inv x α γ * g.inv x β δ * g.congruenceVorticity u α β x *
            g.congruenceVorticity u γ δ x +
          g.inv x α γ * g.inv x β δ * g.congruenceVorticity u α β x * S γ δ -
          g.inv x α γ * g.inv x β δ * S α β * g.congruenceVorticity u γ δ x := by
      intro α β γ δ; rw [hBtilde α β, hBtilde_swap γ δ]; ring
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hcross := g.sum4_inv_swap hx (fun α β => g.congruenceVorticity u α β x) S
    unfold congruenceVorticitySq
    linarith
  -- Step 3: Expand `S = σ + c h`
  have hraise_h : ∀ α β : Fin n,
      ∑ γ : Fin n, ∑ δ : Fin n, g.inv x α γ * g.inv x β δ * g.projTensor u γ δ x =
        g.inv x α β + u x α * u x β := by
    intro α β
    unfold projTensor
    simp_rw [mul_add, Finset.sum_add_distrib]
    have h1 : ∑ γ : Fin n, ∑ δ : Fin n, g.inv x α γ * g.inv x β δ * g.val x γ δ =
        g.inv x α β := by
      rw [Finset.sum_comm]
      calc
        ∑ δ : Fin n, ∑ γ : Fin n, g.inv x α γ * g.inv x β δ * g.val x γ δ
          = ∑ δ : Fin n, (∑ γ : Fin n, g.inv x α γ * g.val x γ δ) * g.inv x β δ := by
            refine Finset.sum_congr rfl fun δ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun γ _ => by ring
        _ = ∑ δ : Fin n, (if α = δ then (1 : ℝ) else 0) * g.inv x β δ := by
            refine Finset.sum_congr rfl fun δ _ => by rw [g.sum_inv_mul hx α δ]
        _ = g.inv x β α := by simp
        _ = g.inv x α β := g.inv_symm_apply hx β α
    have h2 : ∑ γ : Fin n, ∑ δ : Fin n,
        g.inv x α γ * g.inv x β δ * (g.lowerVec u γ x * g.lowerVec u δ x) =
        u x α * u x β := by
      calc
        ∑ γ : Fin n, ∑ δ : Fin n,
            g.inv x α γ * g.inv x β δ * (g.lowerVec u γ x * g.lowerVec u δ x)
          = (∑ γ : Fin n, g.inv x α γ * g.lowerVec u γ x) *
            (∑ δ : Fin n, g.inv x β δ * g.lowerVec u δ x) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun δ _ => by ring
        _ = u x α * u x β := by
            rw [g.sum_inv_mul_lowerVec hx u α, g.sum_inv_mul_lowerVec hx u β]
    rw [h1, h2]
  have hσh :
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
        g.inv x α γ * g.inv x β δ * g.congruenceShear u α β x * g.projTensor u γ δ x = 0 := by
    calc
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
          g.inv x α γ * g.inv x β δ * g.congruenceShear u α β x * g.projTensor u γ δ x
        = ∑ α : Fin n, ∑ β : Fin n, g.congruenceShear u α β x *
            (∑ γ : Fin n, ∑ δ : Fin n, g.inv x α γ * g.inv x β δ * g.projTensor u γ δ x) := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun δ _ => by ring
      _ = ∑ α : Fin n, ∑ β : Fin n, g.congruenceShear u α β x * (g.inv x α β + u x α * u x β) := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
            rw [hraise_h α β]
      _ = (∑ α : Fin n, ∑ β : Fin n, g.inv x α β * g.congruenceShear u α β x) +
          (∑ β : Fin n, u x β * ∑ α : Fin n, u x α * g.congruenceShear u α β x) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => by ring
      _ = 0 := by
          rw [g.congruenceShear_trace_zero hn hx hg hu hu_unit, zero_add]
          refine Finset.sum_eq_zero fun β _ => by
            rw [g.sum_u_mul_congruenceShear_eq_zero hx hg hu hu_unit β, mul_zero]
  have hhh :
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
        g.inv x α γ * g.inv x β δ * g.projTensor u α β x * g.projTensor u γ δ x = (n : ℝ) - 1 := by
    calc
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
          g.inv x α γ * g.inv x β δ * g.projTensor u α β x * g.projTensor u γ δ x
        = ∑ α : Fin n, ∑ β : Fin n, g.projTensor u α β x * (g.inv x α β + u x α * u x β) := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          rw [← hraise_h α β, Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun δ _ => by ring
      _ = (∑ α : Fin n, ∑ β : Fin n, g.inv x α β * g.projTensor u α β x) +
          (∑ β : Fin n, u x β * ∑ α : Fin n, u x α * g.projTensor u α β x) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => by ring
      _ = (n : ℝ) - 1 := by
          rw [g.trace_projTensor hx hunit]
          have hz : ∑ β : Fin n, u x β * ∑ α : Fin n, u x α * g.projTensor u α β x = 0 :=
            Finset.sum_eq_zero fun β _ => by
              rw [g.sum_u_mul_projTensor_eq_zero hx hunit β, mul_zero]
          rw [hz, add_zero]
  have hstep3 :
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
        g.inv x α γ * g.inv x β δ * S α β * S γ δ =
      g.congruenceShearSq u x + (g.congruenceExpansion u x) ^ 2 / ((n : ℝ) - 1) := by
    have hexpS : ∀ α β γ δ : Fin n,
        g.inv x α γ * g.inv x β δ * S α β * S γ δ =
          g.inv x α γ * g.inv x β δ * g.congruenceShear u α β x * g.congruenceShear u γ δ x +
          c * (g.inv x α γ * g.inv x β δ * g.congruenceShear u α β x * g.projTensor u γ δ x) +
          c * (g.inv x α γ * g.inv x β δ * g.projTensor u α β x * g.congruenceShear u γ δ x) +
          c ^ 2 * (g.inv x α γ * g.inv x β δ * g.projTensor u α β x * g.projTensor u γ δ x) := by
      intro α β γ δ; simp only [S]; ring
    simp_rw [hexpS, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hhσ :
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
          g.inv x α γ * g.inv x β δ * g.projTensor u α β x * g.congruenceShear u γ δ x = 0 := by
      rw [g.sum4_inv_swap hx (fun α β => g.projTensor u α β x)
        (fun γ δ => g.congruenceShear u γ δ x)]
      exact hσh
    rw [hσh, hhσ, hhh]
    unfold congruenceShearSq
    simp only [c]
    field_simp [hn1]
    ring
  rw [hstep1, hstep2, hstep3]
  ring

end MetricField

end PseudoRiemannian
