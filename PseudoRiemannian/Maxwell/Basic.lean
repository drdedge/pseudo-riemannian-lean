import PseudoRiemannian.Matter.StressEnergy
import PseudoRiemannian.Integral.VolumeDivergence

/-!
# Maxwell fields on a coordinate chart

This file develops Maxwell theory on a `MetricField n` in tensor (index) form. A Maxwell field is
represented by its covariant components `F y μ ν = F_{μν}(y)`; a gauge potential by its
covariant components `A y μ = A_μ(y)`.

## Main definitions

* `faraday A`: the field strength `F_{μν} = ∂_μ A_ν - ∂_ν A_μ` of a potential.
* `MetricField.faradayUp g F`: the contravariant field `F^{μν} = g^{μα} g^{νβ} F_{αβ}`.
* `MetricField.fieldSq g F`: the invariant `F_{αβ} F^{αβ}`.
* `MetricField.emStress g F`: the electromagnetic stress-energy tensor (Gaussian units)
  `T_{μν} = (1 / 4π) (F_{μα} g^{αβ} F_{νβ} - (1/4) g_{μν} F_{αβ} F^{αβ})`.
* `MetricField.maxwellDiv g F`: the covariant divergence `∇_μ F^{μν}`.

## Main results

* `faraday_antisymm`, `faraday_bianchi`: `F = dA` is antisymmetric and satisfies the homogeneous
  Maxwell equation `∂_λ F_{μν} + ∂_μ F_{νλ} + ∂_ν F_{λμ} = 0` for a `C²` potential.
* `faraday_gauge`: gauge invariance `F[A + dχ] = F[A]` for a `C²` gauge function `χ`.
* `covDerivTensor02_cyclic`: for any field antisymmetric at `x`, the cyclic sum of covariant
  derivatives equals the cyclic sum of partial derivatives (torsion-freeness), so
  `∇_{[λ} F_{μν]} = 0` (`covDerivTensor02_faraday_cyclic`).
* `volDensity_mul_maxwellDiv`: the Voss–Weyl form
  `√|g| ∇_μ F^{μν} = ∂_μ (√|g| F^{μν})` of the inhomogeneous Maxwell operator.
* `emStress_symm`, `trace_emStress`: the stress tensor is symmetric and (in four dimensions)
  trace-free.
* `emStress_gauge`: the stress tensor of `F[A]` is gauge invariant.
-/

namespace PseudoRiemannian

open scoped ContDiff

section Potential

variable {n : ℕ}

/-- The Faraday tensor of a gauge potential `A`: `F_{μν} = ∂_μ A_ν - ∂_ν A_μ`. -/
noncomputable def faraday (A : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) (μ ν : Fin n) : ℝ :=
  partialDeriv μ (fun y => A y ν) x - partialDeriv ν (fun y => A y μ) x

/-- The Faraday tensor of a potential is antisymmetric: `F_{μν} = -F_{νμ}`. -/
theorem faraday_antisymm (A : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) (μ ν : Fin n) :
    faraday A x μ ν = -faraday A x ν μ := by
  unfold faraday
  ring

/-- Diagonal components of the Faraday tensor vanish: `F_{μμ} = 0`. -/
@[simp]
theorem faraday_self (A : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) (μ : Fin n) :
    faraday A x μ μ = 0 := by
  unfold faraday
  ring

/-- **Homogeneous Maxwell equation** (`dF = 0`) for `F = dA` with `C²` potential on an open set:
`∂_λ F_{μν} + ∂_μ F_{νλ} + ∂_ν F_{λμ} = 0`. -/
theorem faraday_bianchi {A : (Fin n → ℝ) → Fin n → ℝ} {U : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hU : IsOpen U) (hx : x ∈ U) (hA : ∀ ν : Fin n, ContDiffOn ℝ 2 (fun y => A y ν) U)
    (l μ ν : Fin n) :
    partialDeriv l (fun y => faraday A y μ ν) x + partialDeriv μ (fun y => faraday A y ν l) x +
      partialDeriv ν (fun y => faraday A y l μ) x = 0 := by
  have hd : ∀ a b : Fin n, DifferentiableAt ℝ (partialDeriv a (fun y => A y b)) x :=
    fun a b => differentiableAt_partialDeriv a hU hx le_rfl (hA b)
  unfold faraday
  rw [partialDeriv_sub l (hd μ ν) (hd ν μ), partialDeriv_sub μ (hd ν l) (hd l ν),
    partialDeriv_sub ν (hd l μ) (hd μ l),
    partialDeriv_comm l μ hU hx (hA ν), partialDeriv_comm l ν hU hx (hA μ),
    partialDeriv_comm μ ν hU hx (hA l)]
  ring

/-- **Gauge invariance** of the Faraday tensor: replacing `A_μ` by `A_μ + ∂_μ χ` for a `C²`
gauge function `χ` leaves `F_{μν}` unchanged. -/
theorem faraday_gauge {A : (Fin n → ℝ) → Fin n → ℝ} {χ : (Fin n → ℝ) → ℝ}
    {U : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hU : IsOpen U) (hx : x ∈ U)
    (hA : ∀ ν : Fin n, DifferentiableAt ℝ (fun y => A y ν) x) (hχ : ContDiffOn ℝ 2 χ U)
    (μ ν : Fin n) :
    faraday (fun y a => A y a + partialDeriv a χ y) x μ ν = faraday A x μ ν := by
  have hdχ : ∀ a : Fin n, DifferentiableAt ℝ (partialDeriv a χ) x :=
    fun a => differentiableAt_partialDeriv a hU hx le_rfl hχ
  unfold faraday
  rw [partialDeriv_add μ (hA ν) (hdχ ν), partialDeriv_add ν (hA μ) (hdχ μ),
    partialDeriv_comm μ ν hU hx hχ]
  ring

end Potential

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-! ### Covariant form of the homogeneous equation -/

/-- For a field antisymmetric at `x`, the cyclic sum of covariant derivatives equals the cyclic
sum of partial derivatives (the Christoffel terms cancel by torsion-freeness). -/
theorem covDerivTensor02_cyclic {F : (Fin n → ℝ) → Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (hF : ∀ μ ν : Fin n, F x μ ν = -F x ν μ) (l μ ν : Fin n) :
    g.covDerivTensor02 F l μ ν x + g.covDerivTensor02 F μ ν l x + g.covDerivTensor02 F ν l μ x =
      partialDeriv l (fun y => F y μ ν) x + partialDeriv μ (fun y => F y ν l) x +
        partialDeriv ν (fun y => F y l μ) x := by
  have hterm : ∀ ρ : Fin n,
      g.christoffel ρ l μ x * F x ρ ν + g.christoffel ρ l ν x * F x μ ρ +
        g.christoffel ρ μ ν x * F x ρ l + g.christoffel ρ μ l x * F x ν ρ +
        g.christoffel ρ ν l x * F x ρ μ + g.christoffel ρ ν μ x * F x l ρ = 0 := by
    intro ρ
    rw [g.christoffel_symm hx ρ μ l, g.christoffel_symm hx ρ ν l, g.christoffel_symm hx ρ ν μ,
      hF ν ρ, hF μ ρ, hF l ρ]
    ring
  have hsum := Finset.sum_eq_zero (s := Finset.univ) (fun ρ (_ : ρ ∈ Finset.univ) => hterm ρ)
  simp only [Finset.sum_add_distrib] at hsum
  unfold covDerivTensor02
  linarith

/-- **Covariant homogeneous Maxwell equation** `∇_λ F_{μν} + ∇_μ F_{νλ} + ∇_ν F_{λμ} = 0` for
`F = dA` with `C²` potential on `g.domain`. -/
theorem covDerivTensor02_faraday_cyclic {A : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (hA : ∀ ν : Fin n, ContDiffOn ℝ 2 (fun y => A y ν) g.domain)
    (l μ ν : Fin n) :
    g.covDerivTensor02 (faraday A) l μ ν x + g.covDerivTensor02 (faraday A) μ ν l x +
      g.covDerivTensor02 (faraday A) ν l μ x = 0 := by
  rw [g.covDerivTensor02_cyclic hx (fun a b => faraday_antisymm A x a b)]
  exact faraday_bianchi g.isOpen_domain hx hA l μ ν

/-! ### Raised field, invariant and Maxwell operator -/

/-- The contravariant Faraday tensor `F^{μν} = ∑ α β, g^{μα} g^{νβ} F_{αβ}`. -/
noncomputable def faradayUp (F : (Fin n → ℝ) → Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (μ ν : Fin n) : ℝ :=
  ∑ α : Fin n, ∑ β : Fin n, g.inv x μ α * g.inv x ν β * F x α β

/-- The raised field of an antisymmetric field is antisymmetric. -/
theorem faradayUp_antisymm {F : (Fin n → ℝ) → Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (hF : ∀ μ ν : Fin n, F x μ ν = -F x ν μ) (μ ν : Fin n) :
    g.faradayUp F x μ ν = -g.faradayUp F x ν μ := by
  unfold faradayUp
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [hF α β]
  ring

/-- The Maxwell invariant `F_{αβ} F^{αβ} = ∑ α β γ δ, F_{αβ} g^{αγ} g^{βδ} F_{γδ}`. -/
noncomputable def fieldSq (F : (Fin n → ℝ) → Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
    F x α β * g.inv x α γ * g.inv x β δ * F x γ δ

/-- The electromagnetic stress-energy tensor in Gaussian units:
`T_{μν} = (1 / 4π) (F_{μα} g^{αβ} F_{νβ} - (1/4) g_{μν} F_{αβ} F^{αβ})`. -/
noncomputable def emStress (F : (Fin n → ℝ) → Fin n → Fin n → ℝ) (μ ν : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * (
    (∑ α : Fin n, ∑ β : Fin n, F x μ α * g.inv x α β * F x ν β) -
    (1 / 4 : ℝ) * g.val x μ ν * g.fieldSq F x)

/-- The inhomogeneous Maxwell operator `∇_μ F^{μν}` (covariant divergence of the raised
field). -/
noncomputable def maxwellDiv (F : (Fin n → ℝ) → Fin n → Fin n → ℝ) (ν : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  ∑ μ : Fin n, g.covDerivTensor20 (g.faradayUp F) μ μ ν x

/-- The stress tensor depends on `F` only through its value at `x`. -/
theorem emStress_congr {F F' : (Fin n → ℝ) → Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (h : ∀ μ ν : Fin n, F x μ ν = F' x μ ν) (μ ν : Fin n) :
    g.emStress F μ ν x = g.emStress F' μ ν x := by
  unfold emStress fieldSq
  simp only [h]

/-- The electromagnetic stress tensor is symmetric. -/
theorem emStress_symm {F : (Fin n → ℝ) → Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (μ ν : Fin n) :
    g.emStress F μ ν x = g.emStress F ν μ x := by
  unfold emStress
  have h1 : ∑ α : Fin n, ∑ β : Fin n, F x μ α * g.inv x α β * F x ν β =
      ∑ α : Fin n, ∑ β : Fin n, F x ν α * g.inv x α β * F x μ β := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
    rw [g.inv_symm_apply hx α β]
    ring
  rw [h1, g.symm_apply hx μ ν]

/-- The stress tensor of `F = dA` is gauge invariant. -/
theorem emStress_gauge {A : (Fin n → ℝ) → Fin n → ℝ} {χ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (hA : ∀ ν : Fin n, DifferentiableAt ℝ (fun y => A y ν) x)
    (hχ : ContDiffOn ℝ 2 χ g.domain) (μ ν : Fin n) :
    g.emStress (faraday fun y a => A y a + partialDeriv a χ y) μ ν x =
      g.emStress (faraday A) μ ν x :=
  g.emStress_congr (fun a b => faraday_gauge g.isOpen_domain hx hA hχ a b) μ ν

/-- **Voss–Weyl form of the inhomogeneous Maxwell operator**: for a `C¹` metric and a field
differentiable at `x` and antisymmetric at `x`,
`√|det g| ∇_μ F^{μν} = ∑ μ, ∂_μ (√|det g| F^{μν})`. -/
theorem volDensity_mul_maxwellDiv {F : (Fin n → ℝ) → Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hFd : ∀ μ ν : Fin n, DifferentiableAt ℝ (fun y => F y μ ν) x)
    (hF : ∀ μ ν : Fin n, F x μ ν = -F x ν μ) (ν : Fin n) :
    g.volDensity x * g.maxwellDiv F ν x =
      ∑ μ : Fin n, partialDeriv μ (fun y => g.volDensity y * g.faradayUp F y μ ν) x := by
  let V : (Fin n → ℝ) → Fin n → ℝ := fun y μ => g.faradayUp F y μ ν
  have hV : ∀ μ : Fin n, DifferentiableAt ℝ (fun y => V y μ) x := by
    intro μ
    exact DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
      ((g.differentiableAt_inv hx le_rfl hg μ α).fun_mul
        (g.differentiableAt_inv hx le_rfl hg ν β)).fun_mul (hFd α β)
  have hzero : ∑ μ : Fin n, ∑ ρ : Fin n, g.christoffel ν μ ρ x * g.faradayUp F x μ ρ = 0 := by
    have hswap : ∑ μ : Fin n, ∑ ρ : Fin n, g.christoffel ν μ ρ x * g.faradayUp F x μ ρ =
        -∑ μ : Fin n, ∑ ρ : Fin n, g.christoffel ν μ ρ x * g.faradayUp F x μ ρ := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [g.christoffel_symm hx ν ρ μ, g.faradayUp_antisymm hF ρ μ]
      ring
    linarith
  have hdiv : g.maxwellDiv F ν x = ∑ μ : Fin n, g.covDerivVector V μ μ x := by
    unfold maxwellDiv covDerivTensor20 covDerivVector
    simp only [Finset.sum_add_distrib]
    rw [hzero, add_zero]
  rw [hdiv, g.volDensity_mul_divVector hx hg hV]

/-! ### Trace of the stress tensor -/

/-- Contracting the first part of the stress tensor with the inverse metric gives the
invariant: `g^{μν} F_{μα} g^{αβ} F_{νβ} = F_{αβ} F^{αβ}`. -/
theorem sum_inv_mul_quad (g : MetricField 4) (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) :
    ∑ μ : Fin 4, ∑ ν : Fin 4,
        g.inv x μ ν * ∑ α : Fin 4, ∑ β : Fin 4, F x μ α * g.inv x α β * F x ν β =
      g.fieldSq F x := by
  unfold fieldSq
  simp only [Fin.sum_univ_four]
  ring

/-- The four-dimensional electromagnetic stress tensor is trace-free: `g^{μν} T_{μν} = 0`. -/
theorem trace_emStress (g : MetricField 4) {F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ}
    {x : Fin 4 → ℝ} (hx : x ∈ g.domain) :
    g.traceTensor02 (g.emStress F) x = 0 := by
  have htr := g.trace_val hx
  unfold traceTensor02 at htr ⊢
  unfold emStress
  have hsplit : ∀ μ ν : Fin 4,
      g.inv x μ ν * ((1 / (4 * Real.pi)) * (
        (∑ α : Fin 4, ∑ β : Fin 4, F x μ α * g.inv x α β * F x ν β) -
        (1 / 4 : ℝ) * g.val x μ ν * g.fieldSq F x)) =
      (1 / (4 * Real.pi)) * (g.inv x μ ν *
        ∑ α : Fin 4, ∑ β : Fin 4, F x μ α * g.inv x α β * F x ν β) -
      (1 / (4 * Real.pi)) * (1 / 4 : ℝ) * g.fieldSq F x * (g.inv x μ ν * g.val x μ ν) := by
    intro μ ν; ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_inv_mul_quad g F x, htr]
  norm_num
  ring

end MetricField

end PseudoRiemannian
