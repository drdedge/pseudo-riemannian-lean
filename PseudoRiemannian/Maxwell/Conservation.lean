import PseudoRiemannian.Maxwell.Basic

/-!
# Maxwell equations and conservation of the electromagnetic stress tensor (four dimensions)

For a `MetricField 4` this file proves the Leibniz rules needed to differentiate the
electromagnetic stress tensor, the equivalence of the two standard forms of the inhomogeneous
Maxwell equations, and local energy–momentum conservation.

Write `D_{λμν} = ∇_λ F_{μν}` (`covDerivTensor02 F`), `F^{μν}` for `faradayUp` and
`(∇·F)_ρ = ∇^μ F_{μρ}` (`divTensor02 F`).

## Main results

* `covDerivTensor20_faradayUp`: `∇_λ F^{μν} = g^{μα} g^{νβ} ∇_λ F_{αβ}` (raising commutes with `∇`).
* `maxwellDiv_eq`: `∇_μ F^{μν} = g^{νβ} ∇^μ F_{μβ}`, and `maxwellDiv_eq_zero_iff`: the two forms of
  the source-free equations are equivalent.
* `covDerivTensor02_quad`: Leibniz rule for `F_{μα} g^{αβ} F_{νβ}`.
* `partialDeriv_fieldSq`: `∂_λ (F_{αβ}F^{αβ})` in terms of `∇_λ F`.
* `divTensor02_emStress`: the general identity
  `4π ∇^μ T_{μν} = (∇^μ F_{μρ}) g^{ρσ} F_{νσ} + F^{αβ} ∇_α F_{νβ} - (1/2) F^{αβ} ∇_ν F_{αβ}`.
* `divTensor02_emStress_eq_zero`: if `F` is antisymmetric, satisfies the (covariant) homogeneous
  equation at `x` and the source-free equation `∇^μ F_{μν} = 0` at `x`, then `∇^μ T_{μν} = 0`.
* `divTensor02_emStress_faraday`: the same conclusion for `F = dA` with `C²` potential.
-/

namespace PseudoRiemannian

open scoped ContDiff

namespace MetricField

variable (g : MetricField 4)

/-- Raising both indices commutes with the covariant derivative:
`∇_λ F^{μν} = ∑ α β, g^{μα} g^{νβ} ∇_λ F_{αβ}` (`C¹` metric, `F` differentiable at `x`). -/
theorem covDerivTensor20_faradayUp {F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hFd : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun y => F y μ ν) x) (l μ ν : Fin 4) :
    g.covDerivTensor20 (g.faradayUp F) l μ ν x =
      ∑ α : Fin 4, ∑ β : Fin 4, g.inv x μ α * g.inv x ν β * g.covDerivTensor02 F l α β x := by
  have hgi : ∀ a b : Fin 4, DifferentiableAt ℝ (fun y => g.inv y a b) x :=
    fun a b => g.differentiableAt_inv hx le_rfl hg a b
  have hpd : partialDeriv l (fun y => g.faradayUp F y μ ν) x =
      ∑ α : Fin 4, ∑ β : Fin 4,
        (partialDeriv l (fun y => g.inv y μ α) x * g.inv x ν β * F x α β +
          g.inv x μ α * partialDeriv l (fun y => g.inv y ν β) x * F x α β +
          g.inv x μ α * g.inv x ν β * partialDeriv l (fun y => F y α β) x) := by
    unfold faradayUp
    rw [partialDeriv_sum Finset.univ l (fun α _ => DifferentiableAt.fun_sum fun β _ =>
      ((hgi μ α).fun_mul (hgi ν β)).fun_mul (hFd α β))]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [partialDeriv_sum Finset.univ l (fun β _ => ((hgi μ α).fun_mul (hgi ν β)).fun_mul (hFd α β))]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [partialDeriv_mul l ((hgi μ α).fun_mul (hgi ν β)) (hFd α β),
      partialDeriv_mul l (hgi μ α) (hgi ν β)]
    ring
  unfold covDerivTensor20
  rw [hpd]
  simp only [g.partialDeriv_inv_eq_christoffel hx hg]
  unfold covDerivTensor02 faradayUp
  simp only [Fin.sum_univ_four]
  ring

/-- **Equivalence of the two forms of the inhomogeneous Maxwell operator**:
`∇_μ F^{μν} = ∑ β, g^{νβ} ∇^μ F_{μβ}`. -/
theorem maxwellDiv_eq {F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hFd : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun y => F y μ ν) x) (ν : Fin 4) :
    g.maxwellDiv F ν x = ∑ β : Fin 4, g.inv x ν β * g.divTensor02 F β x := by
  unfold maxwellDiv
  simp only [g.covDerivTensor20_faradayUp hx hg hFd]
  unfold divTensor02
  have hsym : ∀ β : Fin 4, ∑ μ : Fin 4, ∑ α : Fin 4,
      g.inv x μ α * g.covDerivTensor02 F α μ β x =
      ∑ μ : Fin 4, ∑ α : Fin 4, g.inv x α μ * g.covDerivTensor02 F α μ β x := fun β =>
    Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ => by
      rw [g.inv_symm_apply hx μ α]
  simp only [hsym]
  simp only [Fin.sum_univ_four]
  ring

/-- The source-free Maxwell equations in contravariant form `∇_μ F^{μν} = 0` are equivalent to
the covariant form `∇^μ F_{μν} = 0`. -/
theorem maxwellDiv_eq_zero_iff {F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hFd : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun y => F y μ ν) x) :
    (∀ ν : Fin 4, g.maxwellDiv F ν x = 0) ↔ (∀ ν : Fin 4, g.divTensor02 F ν x = 0) := by
  constructor
  · intro h ν
    have hlow : g.divTensor02 F ν x =
        ∑ μ : Fin 4, g.val x ν μ * g.maxwellDiv F μ x := by
      simp only [g.maxwellDiv_eq hx hg hFd, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hδ : ∀ β : Fin 4, ∑ μ : Fin 4, g.val x ν μ * (g.inv x μ β * g.divTensor02 F β x) =
          (if ν = β then 1 else 0) * g.divTensor02 F β x := by
        intro β
        rw [← g.sum_mul_inv hx ν β, Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ => by ring
      simp only [hδ]
      simp
    rw [hlow]
    simp [h]
  · intro h ν
    rw [g.maxwellDiv_eq hx hg hFd]
    simp [h]

/-- **Leibniz rule** for the quadratic tensor `Q_{μν} = F_{μα} g^{αβ} F_{νβ}`:
`∇_λ Q_{μν} = ∑ α β, (∇_λ F_{μα} g^{αβ} F_{νβ} + F_{μα} g^{αβ} ∇_λ F_{νβ})`. -/
theorem covDerivTensor02_quad {F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hFd : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun y => F y μ ν) x) (l μ ν : Fin 4) :
    g.covDerivTensor02 (fun y a b => ∑ α : Fin 4, ∑ β : Fin 4, F y a α * g.inv y α β * F y b β)
        l μ ν x =
      ∑ α : Fin 4, ∑ β : Fin 4,
        (g.covDerivTensor02 F l μ α x * g.inv x α β * F x ν β +
          F x μ α * g.inv x α β * g.covDerivTensor02 F l ν β x) := by
  have hgi : ∀ a b : Fin 4, DifferentiableAt ℝ (fun y => g.inv y a b) x :=
    fun a b => g.differentiableAt_inv hx le_rfl hg a b
  have hpd : partialDeriv l
      (fun y => ∑ α : Fin 4, ∑ β : Fin 4, F y μ α * g.inv y α β * F y ν β) x =
      ∑ α : Fin 4, ∑ β : Fin 4,
        (partialDeriv l (fun y => F y μ α) x * g.inv x α β * F x ν β +
          F x μ α * partialDeriv l (fun y => g.inv y α β) x * F x ν β +
          F x μ α * g.inv x α β * partialDeriv l (fun y => F y ν β) x) := by
    rw [partialDeriv_sum Finset.univ l (fun α _ => DifferentiableAt.fun_sum fun β _ =>
      ((hFd μ α).fun_mul (hgi α β)).fun_mul (hFd ν β))]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [partialDeriv_sum Finset.univ l (fun β _ => ((hFd μ α).fun_mul (hgi α β)).fun_mul (hFd ν β))]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [partialDeriv_mul l ((hFd μ α).fun_mul (hgi α β)) (hFd ν β),
      partialDeriv_mul l (hFd μ α) (hgi α β)]
    ring
  simp only [covDerivTensor02]
  rw [hpd]
  simp only [g.partialDeriv_inv_eq_christoffel hx hg]
  simp only [Fin.sum_univ_four]
  ring

/-- Derivative of a full contraction with the inverse metric:
`∂_λ (g^{μν} T_{μν}) = g^{μν} ∇_λ T_{μν}`. -/
theorem partialDeriv_sum_inv_mul {T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hT : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun y => T y μ ν) x) (l : Fin 4) :
    partialDeriv l (fun y => ∑ μ : Fin 4, ∑ ν : Fin 4, g.inv y μ ν * T y μ ν) x =
      ∑ μ : Fin 4, ∑ ν : Fin 4, g.inv x μ ν * g.covDerivTensor02 T l μ ν x := by
  have hgi : ∀ a b : Fin 4, DifferentiableAt ℝ (fun y => g.inv y a b) x :=
    fun a b => g.differentiableAt_inv hx le_rfl hg a b
  rw [partialDeriv_sum Finset.univ l (fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
    (hgi μ ν).fun_mul (hT μ ν))]
  have hterm : ∀ μ : Fin 4,
      partialDeriv l (fun y => ∑ ν : Fin 4, g.inv y μ ν * T y μ ν) x =
        ∑ ν : Fin 4, (partialDeriv l (fun y => g.inv y μ ν) x * T x μ ν +
          g.inv x μ ν * partialDeriv l (fun y => T y μ ν) x) := by
    intro μ
    rw [partialDeriv_sum Finset.univ l (fun ν _ => (hgi μ ν).fun_mul (hT μ ν))]
    exact Finset.sum_congr rfl fun ν _ => partialDeriv_mul l (hgi μ ν) (hT μ ν)
  simp only [hterm]
  simp only [g.partialDeriv_inv_eq_christoffel hx hg]
  unfold covDerivTensor02
  simp only [Fin.sum_univ_four]
  ring

private theorem differentiableAt_quad {F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hFd : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun y => F y μ ν) x) (μ ν : Fin 4) :
    DifferentiableAt ℝ
      (fun y => ∑ α : Fin 4, ∑ β : Fin 4, F y μ α * g.inv y α β * F y ν β) x :=
  DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
    ((hFd μ α).fun_mul (g.differentiableAt_inv hx le_rfl hg α β)).fun_mul (hFd ν β)

/-- Derivative of the Maxwell invariant:
`∂_λ (F_{αβ} F^{αβ}) = ∑ μ κ, g^{μκ} ∑ ρ σ, (∇_λ F_{μρ} g^{ρσ} F_{κσ} + F_{μρ} g^{ρσ} ∇_λ F_{κσ})`. -/
theorem partialDeriv_fieldSq {F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hFd : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun y => F y μ ν) x) (l : Fin 4) :
    partialDeriv l (g.fieldSq F) x =
      ∑ μ : Fin 4, ∑ κ : Fin 4, g.inv x μ κ *
        ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (g.covDerivTensor02 F l μ ρ x * g.inv x ρ σ * F x κ σ +
            F x μ ρ * g.inv x ρ σ * g.covDerivTensor02 F l κ σ x) := by
  have hS : g.fieldSq F = fun y => ∑ μ : Fin 4, ∑ ν : Fin 4, g.inv y μ ν *
      (fun z a b => ∑ α : Fin 4, ∑ β : Fin 4, F z a α * g.inv z α β * F z b β) y μ ν :=
    funext fun y => (sum_inv_mul_quad g F y).symm
  rw [hS, g.partialDeriv_sum_inv_mul hx hg (g.differentiableAt_quad hx hg hFd) l]
  simp only [g.covDerivTensor02_quad hx hg hFd]

/-- Differentiability of the Maxwell invariant. -/
theorem differentiableAt_fieldSq {F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hFd : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun y => F y μ ν) x) :
    DifferentiableAt ℝ (g.fieldSq F) x := by
  have hgi : ∀ a b : Fin 4, DifferentiableAt ℝ (fun y => g.inv y a b) x :=
    fun a b => g.differentiableAt_inv hx le_rfl hg a b
  unfold fieldSq
  exact DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
    DifferentiableAt.fun_sum fun γ _ => DifferentiableAt.fun_sum fun δ _ =>
      (((hFd α β).fun_mul (hgi α γ)).fun_mul (hgi β δ)).fun_mul (hFd γ δ)

/-- Covariant derivative of the electromagnetic stress tensor:
`∇_λ T_{μν} = (1/4π) (∇_λ (F_{μα} g^{αβ} F_{νβ}) - (1/4) g_{μν} ∂_λ (F_{αβ}F^{αβ}))`. -/
theorem covDerivTensor02_emStress {F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hFd : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun y => F y μ ν) x) (l μ ν : Fin 4) :
    g.covDerivTensor02 (fun y a b => g.emStress F a b y) l μ ν x =
      (1 / (4 * Real.pi)) *
        (g.covDerivTensor02
            (fun y a b => ∑ α : Fin 4, ∑ β : Fin 4, F y a α * g.inv y α β * F y b β) l μ ν x -
          (1 / 4 : ℝ) * g.val x μ ν * partialDeriv l (g.fieldSq F) x) := by
  have hQ := g.differentiableAt_quad hx hg hFd
  have hS := g.differentiableAt_fieldSq hx hg hFd
  have hv : ∀ a b : Fin 4, DifferentiableAt ℝ (fun y => g.val y a b) x :=
    fun a b => g.differentiableAt_val hx le_rfl hg a b
  have hpd : partialDeriv l (fun y => g.emStress F μ ν y) x =
      (1 / (4 * Real.pi)) *
        (partialDeriv l
            (fun y => ∑ α : Fin 4, ∑ β : Fin 4, F y μ α * g.inv y α β * F y ν β) x -
          ((1 / 4 : ℝ) * partialDeriv l (fun y => g.val y μ ν) x * g.fieldSq F x +
            (1 / 4 : ℝ) * g.val x μ ν * partialDeriv l (g.fieldSq F) x)) := by
    unfold emStress
    rw [partialDeriv_const_mul l _ ((hQ μ ν).fun_sub (((hv μ ν).const_mul _).fun_mul hS)),
      partialDeriv_sub l (hQ μ ν) (((hv μ ν).const_mul _).fun_mul hS),
      partialDeriv_mul l ((hv μ ν).const_mul _) hS, partialDeriv_const_mul l _ (hv μ ν)]
  simp only [covDerivTensor02]
  rw [hpd, g.partialDeriv_val_eq_christoffel hx l μ ν]
  unfold emStress
  simp only [Fin.sum_univ_four]
  ring

/-- **Divergence identity for the electromagnetic stress tensor**: for a `C¹` metric and a field
differentiable at `x`,
`4π ∇^μ T_{μν} = (∇^μ F_{μρ}) g^{ρσ} F_{νσ} + F^{αβ} ∇_α F_{νβ} - (1/2) F^{αβ} ∇_ν F_{αβ}`. -/
theorem divTensor02_emStress {F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hFd : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun y => F y μ ν) x) (ν : Fin 4) :
    4 * Real.pi * g.divTensor02 (fun y a b => g.emStress F a b y) ν x =
      ∑ ρ : Fin 4, ∑ σ : Fin 4, g.divTensor02 F ρ x * g.inv x ρ σ * F x ν σ +
      ∑ α : Fin 4, ∑ β : Fin 4, g.faradayUp F x α β * g.covDerivTensor02 F α ν β x -
      (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4,
        g.faradayUp F x α β * g.covDerivTensor02 F ν α β x := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  -- the `g_{μν} ∂ S` part contracts to `∂_ν S`
  have hcontr : ∑ μ : Fin 4, ∑ α : Fin 4,
      g.inv x μ α * ((1 / 4 : ℝ) * g.val x μ ν * partialDeriv α (g.fieldSq F) x) =
      (1 / 4 : ℝ) * partialDeriv ν (g.fieldSq F) x := by
    rw [Finset.sum_comm]
    have hδ : ∀ α : Fin 4, ∑ μ : Fin 4,
        g.inv x μ α * ((1 / 4 : ℝ) * g.val x μ ν * partialDeriv α (g.fieldSq F) x) =
        (1 / 4 : ℝ) * ((if α = ν then 1 else 0) * partialDeriv α (g.fieldSq F) x) := by
      intro α
      rw [← g.sum_inv_mul hx α ν, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [g.inv_symm_apply hx μ α]
      ring
    simp only [hδ, ← Finset.mul_sum]
    simp
  have hdiv : g.divTensor02 (fun y a b => g.emStress F a b y) ν x =
      (1 / (4 * Real.pi)) *
        (∑ μ : Fin 4, ∑ α : Fin 4, g.inv x μ α *
          ∑ ρ : Fin 4, ∑ σ : Fin 4,
            (g.covDerivTensor02 F α μ ρ x * g.inv x ρ σ * F x ν σ +
              F x μ ρ * g.inv x ρ σ * g.covDerivTensor02 F α ν σ x) -
          (1 / 4 : ℝ) * partialDeriv ν (g.fieldSq F) x) := by
    unfold divTensor02
    simp only [g.covDerivTensor02_emStress hx hg hFd, g.covDerivTensor02_quad hx hg hFd]
    rw [← hcontr, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    ring
  rw [hdiv, g.partialDeriv_fieldSq hx hg hFd ν]
  -- reindex every term in terms of `F^{αβ}` and `∇F`
  set D := fun l a b => g.covDerivTensor02 F l a b x with hD
  have hsym : ∀ a b : Fin 4, g.inv x a b = g.inv x b a := fun a b => g.inv_symm_apply hx a b
  have hU : ∀ α σ : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, g.inv x μ α * F x μ ρ * g.inv x ρ σ =
      g.faradayUp F x α σ := by
    intro α σ
    unfold faradayUp
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [hsym μ α, hsym ρ σ]
    ring
  have hR1 : ∑ μ : Fin 4, ∑ α : Fin 4, g.inv x μ α *
      ∑ ρ : Fin 4, ∑ σ : Fin 4, D α μ ρ * g.inv x ρ σ * F x ν σ =
      ∑ ρ : Fin 4, ∑ σ : Fin 4, g.divTensor02 F ρ x * g.inv x ρ σ * F x ν σ := by
    unfold divTensor02
    simp only [hD, Fin.sum_univ_four]
    ring
  have hR2 : ∑ μ : Fin 4, ∑ α : Fin 4, g.inv x μ α *
      ∑ ρ : Fin 4, ∑ σ : Fin 4, F x μ ρ * g.inv x ρ σ * D α ν σ =
      ∑ α : Fin 4, ∑ σ : Fin 4, g.faradayUp F x α σ * D α ν σ := by
    simp only [← hU]
    simp only [Fin.sum_univ_four]
    ring
  have hR3 : ∑ μ : Fin 4, ∑ κ : Fin 4, g.inv x μ κ *
      ∑ ρ : Fin 4, ∑ σ : Fin 4, D ν μ ρ * g.inv x ρ σ * F x κ σ =
      ∑ μ : Fin 4, ∑ ρ : Fin 4, g.faradayUp F x μ ρ * D ν μ ρ := by
    unfold faradayUp
    simp only [Fin.sum_univ_four]
    ring
  have hR4 : ∑ μ : Fin 4, ∑ κ : Fin 4, g.inv x μ κ *
      ∑ ρ : Fin 4, ∑ σ : Fin 4, F x μ ρ * g.inv x ρ σ * D ν κ σ =
      ∑ κ : Fin 4, ∑ σ : Fin 4, g.faradayUp F x κ σ * D ν κ σ := by
    simp only [← hU]
    simp only [Fin.sum_univ_four]
    ring
  have hsplit1 : ∑ μ : Fin 4, ∑ α : Fin 4, g.inv x μ α *
      ∑ ρ : Fin 4, ∑ σ : Fin 4, (D α μ ρ * g.inv x ρ σ * F x ν σ + F x μ ρ * g.inv x ρ σ * D α ν σ) =
      (∑ μ : Fin 4, ∑ α : Fin 4, g.inv x μ α *
        ∑ ρ : Fin 4, ∑ σ : Fin 4, D α μ ρ * g.inv x ρ σ * F x ν σ) +
      (∑ μ : Fin 4, ∑ α : Fin 4, g.inv x μ α *
        ∑ ρ : Fin 4, ∑ σ : Fin 4, F x μ ρ * g.inv x ρ σ * D α ν σ) := by
    simp only [Finset.sum_add_distrib, mul_add]
  have hsplit2 : ∑ μ : Fin 4, ∑ κ : Fin 4, g.inv x μ κ *
      ∑ ρ : Fin 4, ∑ σ : Fin 4, (D ν μ ρ * g.inv x ρ σ * F x κ σ + F x μ ρ * g.inv x ρ σ * D ν κ σ) =
      (∑ μ : Fin 4, ∑ κ : Fin 4, g.inv x μ κ *
        ∑ ρ : Fin 4, ∑ σ : Fin 4, D ν μ ρ * g.inv x ρ σ * F x κ σ) +
      (∑ μ : Fin 4, ∑ κ : Fin 4, g.inv x μ κ *
        ∑ ρ : Fin 4, ∑ σ : Fin 4, F x μ ρ * g.inv x ρ σ * D ν κ σ) := by
    simp only [Finset.sum_add_distrib, mul_add]
  rw [hsplit1, hsplit2, hR1, hR2, hR3, hR4]
  field_simp
  ring

/-- **Conservation of the electromagnetic stress tensor**: if `F` is antisymmetric (everywhere),
satisfies the covariant homogeneous equation `∇_{[λ}F_{μν]} = 0` at `x` and the source-free
equation `∇^μ F_{μν} = 0` at `x`, then `∇^μ T_{μν} = 0` at `x`. -/
theorem divTensor02_emStress_eq_zero {F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hFd : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun y => F y μ ν) x)
    (hanti : ∀ y : Fin 4 → ℝ, ∀ μ ν : Fin 4, F y μ ν = -F y ν μ)
    (hbianchi : ∀ l μ ν : Fin 4, g.covDerivTensor02 F l μ ν x + g.covDerivTensor02 F μ ν l x +
      g.covDerivTensor02 F ν l μ x = 0)
    (hmax : ∀ ν : Fin 4, g.divTensor02 F ν x = 0) (ν : Fin 4) :
    g.divTensor02 (fun y a b => g.emStress F a b y) ν x = 0 := by
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  have h := g.divTensor02_emStress hx hg hFd ν
  set D := fun l a b => g.covDerivTensor02 F l a b x with hD
  set U := g.faradayUp F x with hUdef
  -- `∇_λ F_{μν}` is antisymmetric in `μ ν`
  have hDanti : ∀ l a b : Fin 4, D l a b = -D l b a := by
    intro l a b
    simp only [hD, covDerivTensor02]
    have hfun : (fun y => F y a b) = fun y => -F y b a := funext fun y => hanti y a b
    rw [hfun, partialDeriv_neg]
    have hsum1 : ∑ ρ : Fin 4, g.christoffel ρ l a x * F x ρ b =
        -∑ ρ : Fin 4, g.christoffel ρ l a x * F x b ρ := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun ρ _ => by rw [hanti x ρ b]; ring
    have hsum2 : ∑ ρ : Fin 4, g.christoffel ρ l b x * F x a ρ =
        -∑ ρ : Fin 4, g.christoffel ρ l b x * F x ρ a := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun ρ _ => by rw [hanti x a ρ]; ring
    rw [hsum1, hsum2]
    ring
  have hUanti : ∀ a b : Fin 4, U a b = -U b a :=
    fun a b => g.faradayUp_antisymm (hanti x) a b
  -- the Maxwell term vanishes
  have hM : ∑ ρ : Fin 4, ∑ σ : Fin 4, g.divTensor02 F ρ x * g.inv x ρ σ * F x ν σ = 0 := by
    simp [hmax]
  -- `F^{αβ} ∇_ν F_{αβ} = 2 F^{αβ} ∇_α F_{νβ}` by the Bianchi identity
  have hY : ∑ α : Fin 4, ∑ β : Fin 4, U α β * D ν α β =
      2 * ∑ α : Fin 4, ∑ β : Fin 4, U α β * D α ν β := by
    have hcyc : ∀ α β : Fin 4, D ν α β = D α ν β - D β ν α := by
      intro α β
      have hb := hbianchi α β ν
      have h1 := hDanti α β ν
      have h2 := hDanti β ν α
      simp only [hD] at hb h1 h2 ⊢
      linarith
    have hswap : ∑ α : Fin 4, ∑ β : Fin 4, U α β * D β ν α =
        -∑ α : Fin 4, ∑ β : Fin 4, U α β * D α ν β := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hUanti α β]
      ring
    have hexp : ∑ α : Fin 4, ∑ β : Fin 4, U α β * D ν α β =
        ∑ α : Fin 4, ∑ β : Fin 4, U α β * D α ν β -
          ∑ α : Fin 4, ∑ β : Fin 4, U α β * D β ν α := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hcyc α β]
      ring
    rw [hexp, hswap]
    ring
  rw [hM, hY] at h
  have h0 : 4 * Real.pi * g.divTensor02 (fun y a b => g.emStress F a b y) ν x = 0 := by
    rw [h]; ring
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact absurd h1 hpi
  · exact h1

/-- **Energy–momentum conservation for source-free Maxwell fields**: for `F = dA` with a `C²`
potential, if `∇^μ F_{μν} = 0` at `x` then `∇^μ T_{μν} = 0` at `x`. -/
theorem divTensor02_emStress_faraday {A : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hA : ∀ ν : Fin 4, ContDiffOn ℝ 2 (fun y => A y ν) g.domain)
    (hmax : ∀ ν : Fin 4, g.divTensor02 (faraday A) ν x = 0) (ν : Fin 4) :
    g.divTensor02 (fun y a b => g.emStress (faraday A) a b y) ν x = 0 := by
  have hFd : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun y => faraday A y μ ν) x := by
    intro μ ν
    unfold faraday
    exact (differentiableAt_partialDeriv μ g.isOpen_domain hx le_rfl (hA ν)).fun_sub
      (differentiableAt_partialDeriv ν g.isOpen_domain hx le_rfl (hA μ))
  exact g.divTensor02_emStress_eq_zero hx hg hFd (fun y a b => faraday_antisymm A y a b)
    (fun l μ ν => g.covDerivTensor02_faraday_cyclic hx hA l μ ν) hmax ν

/-- A metric `g` and a gauge potential `A` form a **source-free Einstein–Maxwell solution** (in
Gaussian units, `G = c = 1`) on `g.domain`: `A` is `C²`, `G_{μν} = 8π T_{μν}[dA]` and
`∇_μ F^{μν} = 0`. The homogeneous equation `dF = 0` holds automatically for `F = dA`
(`faraday_bianchi`). -/
def IsEinsteinMaxwell (A : (Fin 4 → ℝ) → Fin 4 → ℝ) : Prop :=
  g.IsSmooth 2 ∧ (∀ ν : Fin 4, ContDiffOn ℝ 2 (fun y => A y ν) g.domain) ∧
  ∀ x ∈ g.domain,
    (∀ μ ν : Fin 4, g.einstein μ ν x = 8 * Real.pi * g.emStress (faraday A) μ ν x) ∧
    ∀ ν : Fin 4, g.maxwellDiv (faraday A) ν x = 0

/-- In an Einstein–Maxwell solution (whose metric is `C²` by definition), the electromagnetic
stress tensor is covariantly conserved, `∇^μ T_{μν} = 0`, everywhere on the chart. -/
theorem IsEinsteinMaxwell.divTensor02_emStress {g : MetricField 4} {A : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (h : g.IsEinsteinMaxwell A) {x : Fin 4 → ℝ} (hx : x ∈ g.domain)
    (ν : Fin 4) :
    g.divTensor02 (fun y a b => g.emStress (faraday A) a b y) ν x = 0 := by
  have hg : g.IsSmooth 1 := MetricField.IsSmooth.of_le g h.1 (by norm_num)
  have hFd : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun y => faraday A y μ ν) x := by
    intro μ ν
    unfold faraday
    exact (differentiableAt_partialDeriv μ g.isOpen_domain hx le_rfl (h.2.1 ν)).fun_sub
      (differentiableAt_partialDeriv ν g.isOpen_domain hx le_rfl (h.2.1 μ))
  refine g.divTensor02_emStress_faraday hx hg h.2.1 ?_ ν
  exact (g.maxwellDiv_eq_zero_iff hx hg hFd).mp ((h.2.2 x hx).2)

end MetricField

end PseudoRiemannian
