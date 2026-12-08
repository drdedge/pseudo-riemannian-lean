import PseudoRiemannian.Basic.Diffeomorphism
import PseudoRiemannian.Basic.WeylKretschmann
import PseudoRiemannian.Integral.ChernGaussBonnet.LeviCivita4

/-!
# Multi-Chart Transition Invariance and `MetricAtlas`

This file lifts the single-pullback `C^3` diffeomorphism invariance from
`PseudoRiemannian.Basic.Diffeomorphism` to overlapping coordinate charts glued by `C^3`
coordinate transition maps:

* `ChartTransition g₁ g₂`: geometric data of a `C^3` coordinate transition `Φ` on an open
  overlap `overlap ⊆ g₁.domain` into `g₂.domain` with non-vanishing Jacobian determinant and
  metric compatibility `g₁ = Φ^* g₂` on `overlap`.
* Locality lemmas (`*_eq_of_eqOn`) showing that all metric-derived curvature tensors and scalar
  invariants depend only on the germ of `g.val` on an open neighborhood.
* Chart-transition transformation and invariance theorems:
  - `ChartTransition.val_eq_pullback`, `ChartTransition.inv_eq`
  - `ChartTransition.riemann_eq`, `ChartTransition.riemannLower_eq`,
    `ChartTransition.riemannUpper_eq`
  - `ChartTransition.ricci_eq`, `ChartTransition.einstein_eq`
  - `ChartTransition.scalarCurvature_eq`, `ChartTransition.kretschmann_eq`,
    `ChartTransition.gaussBonnetDensity_eq`
  - `ChartTransition.einstein_field_eq_iff` (chart-independence of Einstein's field equations)
* `MetricAtlas ι n`: a family of `C^2` charts together with `ChartTransition` maps between pairs
  of charts, with well-definedness theorems for scalar curvature, the Kretschmann scalar, and the
  4D Gauss–Bonnet scalar density (`MetricAtlas.scalarCurvature_wellDefined`,
  `MetricAtlas.kretschmann_wellDefined`, `MetricAtlas.gaussBonnetDensity_wellDefined`).
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-! ### 1. Locality of metric-derived tensors on open sets -/

namespace MetricField

variable {n : ℕ}

/-- Two metrics agreeing on an open set `U` have the same inverse matrix at every `x ∈ U`. -/
theorem inv_eq_of_eqOn {g₁ g₂ : MetricField n} {U : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ U) (hval : ∀ y ∈ U, g₁.val y = g₂.val y) :
    g₁.inv x = g₂.inv x := by
  unfold inv
  rw [hval x hx]

/-- Two metrics agreeing on an open set `U` have the same Christoffel symbols of the first kind
at every `x ∈ U`. -/
theorem christoffelLower_eq_of_eqOn {g₁ g₂ : MetricField n} {U : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} (hU : IsOpen U) (hx : x ∈ U) (hval : ∀ y ∈ U, g₁.val y = g₂.val y)
    (σ μ ν : Fin n) :
    g₁.christoffelLower σ μ ν x = g₂.christoffelLower σ μ ν x := by
  unfold christoffelLower
  have h1 : partialDeriv μ (fun y => g₁.val y ν σ) x =
      partialDeriv μ (fun y => g₂.val y ν σ) x :=
    partialDeriv_congr_on μ hU hx fun y hy => congrFun (congrFun (hval y hy) ν) σ
  have h2 : partialDeriv ν (fun y => g₁.val y μ σ) x =
      partialDeriv ν (fun y => g₂.val y μ σ) x :=
    partialDeriv_congr_on ν hU hx fun y hy => congrFun (congrFun (hval y hy) μ) σ
  have h3 : partialDeriv σ (fun y => g₁.val y μ ν) x =
      partialDeriv σ (fun y => g₂.val y μ ν) x :=
    partialDeriv_congr_on σ hU hx fun y hy => congrFun (congrFun (hval y hy) μ) ν
  rw [h1, h2, h3]

/-- Two metrics agreeing on an open set `U` have the same Christoffel symbols at every `x ∈ U`. -/
theorem christoffel_eq_of_eqOn {g₁ g₂ : MetricField n} {U : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} (hU : IsOpen U) (hx : x ∈ U) (hval : ∀ y ∈ U, g₁.val y = g₂.val y)
    (l μ ν : Fin n) :
    g₁.christoffel l μ ν x = g₂.christoffel l μ ν x := by
  unfold christoffel
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [congrFun (congrFun (inv_eq_of_eqOn hx hval) l) σ,
      christoffelLower_eq_of_eqOn hU hx hval σ μ ν]

/-- Two metrics agreeing on an open set `U` have the same `(1, 3)` Riemann tensor at every
`x ∈ U`. -/
theorem riemann_eq_of_eqOn {g₁ g₂ : MetricField n} {U : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} (hU : IsOpen U) (hx : x ∈ U) (hval : ∀ y ∈ U, g₁.val y = g₂.val y)
    (l μ ν σ : Fin n) :
    g₁.riemann l μ ν σ x = g₂.riemann l μ ν σ x := by
  unfold riemann
  have hd1 : partialDeriv ν (g₁.christoffel l σ μ) x =
      partialDeriv ν (g₂.christoffel l σ μ) x :=
    partialDeriv_congr_on ν hU hx fun y hy => christoffel_eq_of_eqOn hU hy hval l σ μ
  have hd2 : partialDeriv σ (g₁.christoffel l ν μ) x =
      partialDeriv σ (g₂.christoffel l ν μ) x :=
    partialDeriv_congr_on σ hU hx fun y hy => christoffel_eq_of_eqOn hU hy hval l ν μ
  rw [hd1, hd2]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [christoffel_eq_of_eqOn hU hx hval l ν k, christoffel_eq_of_eqOn hU hx hval k σ μ]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [christoffel_eq_of_eqOn hU hx hval l σ k, christoffel_eq_of_eqOn hU hx hval k ν μ]

/-- Two metrics agreeing on an open set `U` have the same `(0, 4)` Riemann tensor at every
`x ∈ U`. -/
theorem riemannLower_eq_of_eqOn {g₁ g₂ : MetricField n} {U : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} (hU : IsOpen U) (hx : x ∈ U) (hval : ∀ y ∈ U, g₁.val y = g₂.val y)
    (μ ν ρ σ : Fin n) :
    g₁.riemannLower μ ν ρ σ x = g₂.riemannLower μ ν ρ σ x := by
  unfold riemannLower
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [congrFun (congrFun (hval x hx) μ) l, riemann_eq_of_eqOn hU hx hval l ν ρ σ]

/-- Two metrics agreeing on an open set `U` have the same `(4, 0)` Riemann tensor at every
`x ∈ U`. -/
theorem riemannUpper_eq_of_eqOn {g₁ g₂ : MetricField n} {U : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} (hU : IsOpen U) (hx : x ∈ U) (hval : ∀ y ∈ U, g₁.val y = g₂.val y)
    (α β μ ν : Fin n) :
    g₁.riemannUpper α β μ ν x = g₂.riemannUpper α β μ ν x := by
  unfold riemannUpper
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [congrFun (congrFun (inv_eq_of_eqOn hx hval) α) a,
      congrFun (congrFun (inv_eq_of_eqOn hx hval) β) b,
      congrFun (congrFun (inv_eq_of_eqOn hx hval) μ) c,
      congrFun (congrFun (inv_eq_of_eqOn hx hval) ν) d,
      riemannLower_eq_of_eqOn hU hx hval a b c d]

/-- Two metrics agreeing on an open set `U` have the same Ricci tensor at every `x ∈ U`. -/
theorem ricci_eq_of_eqOn {g₁ g₂ : MetricField n} {U : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} (hU : IsOpen U) (hx : x ∈ U) (hval : ∀ y ∈ U, g₁.val y = g₂.val y)
    (μ ν : Fin n) :
    g₁.ricci μ ν x = g₂.ricci μ ν x := by
  unfold ricci
  refine Finset.sum_congr rfl fun ρ _ => riemann_eq_of_eqOn hU hx hval ρ μ ρ ν

/-- Two metrics agreeing on an open set `U` have the same scalar curvature at every `x ∈ U`. -/
theorem scalarCurvature_eq_of_eqOn {g₁ g₂ : MetricField n} {U : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} (hU : IsOpen U) (hx : x ∈ U) (hval : ∀ y ∈ U, g₁.val y = g₂.val y) :
    g₁.scalarCurvature x = g₂.scalarCurvature x := by
  unfold scalarCurvature
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [congrFun (congrFun (inv_eq_of_eqOn hx hval) σ) ν, ricci_eq_of_eqOn hU hx hval σ ν]

/-- Two metrics agreeing on an open set `U` have the same Einstein tensor at every `x ∈ U`. -/
theorem einstein_eq_of_eqOn {g₁ g₂ : MetricField n} {U : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} (hU : IsOpen U) (hx : x ∈ U) (hval : ∀ y ∈ U, g₁.val y = g₂.val y)
    (μ ν : Fin n) :
    g₁.einstein μ ν x = g₂.einstein μ ν x := by
  unfold einstein
  rw [ricci_eq_of_eqOn hU hx hval μ ν, scalarCurvature_eq_of_eqOn hU hx hval,
      congrFun (congrFun (hval x hx) μ) ν]

/-- Two metrics agreeing on an open set `U` have the same Kretschmann scalar at every `x ∈ U`. -/
theorem kretschmann_eq_of_eqOn {g₁ g₂ : MetricField n} {U : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} (hU : IsOpen U) (hx : x ∈ U) (hval : ∀ y ∈ U, g₁.val y = g₂.val y) :
    g₁.kretschmann x = g₂.kretschmann x := by
  unfold kretschmann
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [riemannUpper_eq_of_eqOn hU hx hval α β μ ν, riemannLower_eq_of_eqOn hU hx hval α β μ ν]

end MetricField

/-! ### 2. Algebraic contraction helpers for invertible Jacobians -/

section ContractionHelpers

variable {n : ℕ}

/-- One-index contraction of a contravariant vector `∑ α, (J⁻¹)^μ_α A_α` against a covariant
vector `∑ β, J^β_μ B_β` eliminates the Jacobian pair. -/
private theorem sum_contract_inv_jacobian {J : Matrix (Fin n) (Fin n) ℝ} (hdet : J.det ≠ 0)
    (A B : Fin n → ℝ) :
    ∑ μ : Fin n, (∑ α : Fin n, J⁻¹ μ α * A α) * (∑ β : Fin n, J β μ * B β) =
      ∑ α : Fin n, A α * B α := by
  have hmul : ∀ α β : Fin n, ∑ μ : Fin n, J β μ * J⁻¹ μ α = if β = α then 1 else 0 := by
    intro α β
    have h := congrFun (congrFun (Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hdet)) β) α
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  calc
    ∑ μ : Fin n, (∑ α : Fin n, J⁻¹ μ α * A α) * (∑ β : Fin n, J β μ * B β)
      = ∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, (J β μ * J⁻¹ μ α) * (A α * B β) := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by ring
    _ = ∑ α : Fin n, ∑ β : Fin n, (∑ μ : Fin n, J β μ * J⁻¹ μ α) * (A α * B β) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ α : Fin n, ∑ β : Fin n, (if β = α then (1 : ℝ) else 0) * (A α * B β) := by
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by rw [hmul α β]
    _ = ∑ α : Fin n, A α * B α := by
        refine Finset.sum_congr rfl fun α _ => by simp

/-- Two-index contraction of a `(2, 0)` tensor against a `(0, 2)` tensor eliminates both Jacobian
pairs. -/
private theorem sum_contract2_inv_jacobian {J : Matrix (Fin n) (Fin n) ℝ} (hdet : J.det ≠ 0)
    (U V : Fin n → Fin n → ℝ) :
    ∑ μ : Fin n, ∑ ν : Fin n,
        (∑ p : Fin n, ∑ q : Fin n, J⁻¹ μ p * J⁻¹ ν q * U p q) *
        (∑ a : Fin n, ∑ b : Fin n, J a μ * J b ν * V a b) =
      ∑ p : Fin n, ∑ q : Fin n, U p q * V p q := by
  have hν : ∀ μ : Fin n,
      ∑ ν : Fin n,
        (∑ p : Fin n, ∑ q : Fin n, J⁻¹ μ p * J⁻¹ ν q * U p q) *
        (∑ a : Fin n, ∑ b : Fin n, J a μ * J b ν * V a b) =
      ∑ q : Fin n,
        (∑ p : Fin n, J⁻¹ μ p * U p q) * (∑ a : Fin n, J a μ * V a q) := by
    intro μ
    have hU : ∀ ν : Fin n,
        (∑ p : Fin n, ∑ q : Fin n, J⁻¹ μ p * J⁻¹ ν q * U p q) =
        ∑ q : Fin n, J⁻¹ ν q * ∑ p : Fin n, J⁻¹ μ p * U p q := by
      intro ν
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    have hV : ∀ ν : Fin n,
        (∑ a : Fin n, ∑ b : Fin n, J a μ * J b ν * V a b) =
        ∑ b : Fin n, J b ν * ∑ a : Fin n, J a μ * V a b := by
      intro ν
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    simp_rw [hU, hV]
    exact sum_contract_inv_jacobian hdet (fun q => ∑ p : Fin n, J⁻¹ μ p * U p q)
      (fun b => ∑ a : Fin n, J a μ * V a b)
  simp_rw [hν]
  rw [Finset.sum_comm]
  have hμ : ∀ q : Fin n,
      ∑ μ : Fin n, (∑ p : Fin n, J⁻¹ μ p * U p q) * (∑ a : Fin n, J a μ * V a q) =
        ∑ p : Fin n, U p q * V p q :=
    fun q => sum_contract_inv_jacobian hdet (fun p => U p q) (fun a => V a q)
  simp_rw [hμ]
  exact Finset.sum_comm

/-- Raising one covariant index with a transformed inverse metric pulls out a single factor of
`J⁻¹`. -/
private theorem sum_inv_pullback_contract {J gInv : Matrix (Fin n) (Fin n) ℝ} (hdet : J.det ≠ 0)
    (α : Fin n) (v : Fin n → ℝ) :
    ∑ a : Fin n, (∑ p : Fin n, ∑ q : Fin n, J⁻¹ α p * J⁻¹ a q * gInv p q) *
        (∑ r : Fin n, J r a * v r) =
      ∑ p : Fin n, J⁻¹ α p * (∑ q : Fin n, gInv p q * v q) := by
  have h1 : ∀ a : Fin n,
      (∑ p : Fin n, ∑ q : Fin n, J⁻¹ α p * J⁻¹ a q * gInv p q) =
        ∑ q : Fin n, J⁻¹ a q * (∑ p : Fin n, J⁻¹ α p * gInv p q) := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  simp_rw [h1]
  rw [sum_contract_inv_jacobian hdet (fun q => ∑ p : Fin n, J⁻¹ α p * gInv p q) v]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => by ring

/-- Raising two covariant indices of a transformed `(0, 2)` tensor with a transformed inverse
metric pulls out two factors of `J⁻¹`. -/
private theorem sum_inv_pullback_contract2 {J gInv : Matrix (Fin n) (Fin n) ℝ} (hdet : J.det ≠ 0)
    (μ ν : Fin n) (T : Fin n → Fin n → ℝ) :
    ∑ α : Fin n, ∑ β : Fin n,
        (∑ p : Fin n, ∑ q : Fin n, J⁻¹ μ p * J⁻¹ α q * gInv p q) *
        (∑ r : Fin n, ∑ s : Fin n, J⁻¹ ν r * J⁻¹ β s * gInv r s) *
        (∑ a : Fin n, ∑ b : Fin n, J a α * J b β * T a b) =
      ∑ p : Fin n, ∑ r : Fin n, J⁻¹ μ p * J⁻¹ ν r *
        (∑ a : Fin n, ∑ b : Fin n, gInv p a * gInv r b * T a b) := by
  have hβ : ∀ α : Fin n,
      ∑ β : Fin n,
        (∑ r : Fin n, ∑ s : Fin n, J⁻¹ ν r * J⁻¹ β s * gInv r s) *
        (∑ a : Fin n, ∑ b : Fin n, J a α * J b β * T a b) =
      ∑ r : Fin n, J⁻¹ ν r * ∑ b : Fin n, gInv r b * ∑ a : Fin n, J a α * T a b := by
    intro α
    have hT : ∀ β : Fin n,
        (∑ a : Fin n, ∑ b : Fin n, J a α * J b β * T a b) =
        ∑ b : Fin n, J b β * ∑ a : Fin n, J a α * T a b := by
      intro β
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    simp_rw [hT]
    exact sum_inv_pullback_contract hdet ν (fun b => ∑ a : Fin n, J a α * T a b)
  have hgroup :
      (∑ α : Fin n, ∑ β : Fin n,
        (∑ p : Fin n, ∑ q : Fin n, J⁻¹ μ p * J⁻¹ α q * gInv p q) *
        (∑ r : Fin n, ∑ s : Fin n, J⁻¹ ν r * J⁻¹ β s * gInv r s) *
        (∑ a : Fin n, ∑ b : Fin n, J a α * J b β * T a b)) =
      ∑ α : Fin n,
        (∑ p : Fin n, ∑ q : Fin n, J⁻¹ μ p * J⁻¹ α q * gInv p q) *
        (∑ β : Fin n,
          (∑ r : Fin n, ∑ s : Fin n, J⁻¹ ν r * J⁻¹ β s * gInv r s) *
          (∑ a : Fin n, ∑ b : Fin n, J a α * J b β * T a b)) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by ring
  rw [hgroup]
  simp_rw [hβ]
  have hre : ∀ α : Fin n,
      (∑ r : Fin n, J⁻¹ ν r * ∑ b : Fin n, gInv r b * ∑ a : Fin n, J a α * T a b) =
      ∑ a : Fin n, J a α * (∑ r : Fin n, J⁻¹ ν r * ∑ b : Fin n, gInv r b * T a b) := by
    intro α
    have h1 : ∀ r b : Fin n,
        gInv r b * ∑ a : Fin n, J a α * T a b = ∑ a : Fin n, J a α * (gInv r b * T a b) := by
      intro r b
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    simp_rw [h1]
    have h2 : ∀ r : Fin n,
        J⁻¹ ν r * ∑ b : Fin n, ∑ a : Fin n, J a α * (gInv r b * T a b) =
        ∑ a : Fin n, J a α * (J⁻¹ ν r * ∑ b : Fin n, gInv r b * T a b) := by
      intro r
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]
  simp_rw [hre]
  rw [sum_inv_pullback_contract hdet μ
    (fun a => ∑ r : Fin n, J⁻¹ ν r * ∑ b : Fin n, gInv r b * T a b)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hfinal :
      (∑ a : Fin n, gInv p a * ∑ r : Fin n, J⁻¹ ν r * ∑ b : Fin n, gInv r b * T a b) =
      ∑ r : Fin n, J⁻¹ ν r * ∑ a : Fin n, ∑ b : Fin n, gInv p a * gInv r b * T a b := by
    have hstep : ∀ a : Fin n,
        gInv p a * ∑ r : Fin n, J⁻¹ ν r * ∑ b : Fin n, gInv r b * T a b =
        ∑ r : Fin n, J⁻¹ ν r * ∑ b : Fin n, gInv p a * gInv r b * T a b := by
      intro a
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]
  rw [hfinal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring

/-- Raising all four covariant indices of a transformed `(0, 4)` tensor with a transformed inverse
metric pulls out four factors of `J⁻¹`. -/
private theorem sum_inv_pullback_contract4 {J gInv : Matrix (Fin n) (Fin n) ℝ} (hdet : J.det ≠ 0)
    (α β μ ν : Fin n) (R : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        (∑ p : Fin n, ∑ q : Fin n, J⁻¹ α p * J⁻¹ a q * gInv p q) *
        (∑ p : Fin n, ∑ q : Fin n, J⁻¹ β p * J⁻¹ b q * gInv p q) *
        (∑ p : Fin n, ∑ q : Fin n, J⁻¹ μ p * J⁻¹ c q * gInv p q) *
        (∑ p : Fin n, ∑ q : Fin n, J⁻¹ ν p * J⁻¹ d q * gInv p q) *
        (∑ a' : Fin n, ∑ b' : Fin n, ∑ c' : Fin n, ∑ d' : Fin n,
          J a' a * J b' b * J c' c * J d' d * R a' b' c' d') =
      ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        J⁻¹ α p * J⁻¹ β q * J⁻¹ μ r * J⁻¹ ν s *
          ∑ a' : Fin n, ∑ b' : Fin n, ∑ c' : Fin n, ∑ d' : Fin n,
            gInv p a' * gInv q b' * gInv r c' * gInv s d' * R a' b' c' d' := by
  let g₁Inv : Fin n → Fin n → ℝ := fun i j =>
    ∑ p : Fin n, ∑ q : Fin n, J⁻¹ i p * J⁻¹ j q * gInv p q
  let U : Fin n → Fin n → Fin n → Fin n → ℝ := fun r s a' b' =>
    ∑ c' : Fin n, ∑ d' : Fin n, gInv r c' * gInv s d' * R a' b' c' d'
  -- Step 1: raise `(c, d)` for each fixed `(a, b)`
  have hcd : ∀ a b : Fin n,
      ∑ c : Fin n, ∑ d : Fin n,
        g₁Inv μ c * g₁Inv ν d *
          (∑ a' : Fin n, ∑ b' : Fin n, ∑ c' : Fin n, ∑ d' : Fin n,
            J a' a * J b' b * J c' c * J d' d * R a' b' c' d') =
      ∑ r : Fin n, ∑ s : Fin n, J⁻¹ μ r * J⁻¹ ν s *
        ∑ a' : Fin n, ∑ b' : Fin n, J a' a * J b' b * U r s a' b' := by
    intro a b
    let T : Fin n → Fin n → ℝ := fun c' d' =>
      ∑ a' : Fin n, ∑ b' : Fin n, J a' a * J b' b * R a' b' c' d'
    have hL : ∀ c d : Fin n,
        (∑ a' : Fin n, ∑ b' : Fin n, ∑ c' : Fin n, ∑ d' : Fin n,
          J a' a * J b' b * J c' c * J d' d * R a' b' c' d') =
        ∑ c' : Fin n, ∑ d' : Fin n, J c' c * J d' d * T c' d' := by
      intro c d
      calc
        ∑ a' : Fin n, ∑ b' : Fin n, ∑ c' : Fin n, ∑ d' : Fin n,
            J a' a * J b' b * J c' c * J d' d * R a' b' c' d'
          = ∑ a' : Fin n, ∑ c' : Fin n, ∑ b' : Fin n, ∑ d' : Fin n,
              J a' a * J b' b * J c' c * J d' d * R a' b' c' d' := by
            refine Finset.sum_congr rfl fun a' _ => Finset.sum_comm
        _ = ∑ c' : Fin n, ∑ a' : Fin n, ∑ d' : Fin n, ∑ b' : Fin n,
              J a' a * J b' b * J c' c * J d' d * R a' b' c' d' := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun a' _ => Finset.sum_comm
        _ = ∑ c' : Fin n, ∑ d' : Fin n, J c' c * J d' d * T c' d' := by
            refine Finset.sum_congr rfl fun c' _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d' _ => ?_
            simp only [T, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by ring
    have hstep :
        (∑ c : Fin n, ∑ d : Fin n, g₁Inv μ c * g₁Inv ν d *
          (∑ a' : Fin n, ∑ b' : Fin n, ∑ c' : Fin n, ∑ d' : Fin n,
            J a' a * J b' b * J c' c * J d' d * R a' b' c' d')) =
        ∑ c : Fin n, ∑ d : Fin n, g₁Inv μ c * g₁Inv ν d *
          (∑ c' : Fin n, ∑ d' : Fin n, J c' c * J d' d * T c' d') :=
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [hL c d]
    rw [hstep, sum_inv_pullback_contract2 hdet μ ν T]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    congr 1
    calc
      ∑ c' : Fin n, ∑ d' : Fin n, gInv r c' * gInv s d' * T c' d'
        = ∑ c' : Fin n, ∑ d' : Fin n, ∑ a' : Fin n, ∑ b' : Fin n,
            gInv r c' * gInv s d' * (J a' a * J b' b * R a' b' c' d') := by
          refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun d' _ => ?_
          simp only [T, Finset.mul_sum]
      _ = ∑ c' : Fin n, ∑ a' : Fin n, ∑ d' : Fin n, ∑ b' : Fin n,
            gInv r c' * gInv s d' * (J a' a * J b' b * R a' b' c' d') := by
          refine Finset.sum_congr rfl fun c' _ => Finset.sum_comm
      _ = ∑ a' : Fin n, ∑ c' : Fin n, ∑ b' : Fin n, ∑ d' : Fin n,
            gInv r c' * gInv s d' * (J a' a * J b' b * R a' b' c' d') := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c' _ => Finset.sum_comm
      _ = ∑ a' : Fin n, ∑ b' : Fin n, J a' a * J b' b * U r s a' b' := by
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ => ?_
          simp only [U, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun d' _ => by ring
  -- Step 2: group `(a, b)` outside `(c, d)`, apply `hcd`, then raise `(a, b)`
  have hgroup :
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        g₁Inv α a * g₁Inv β b * g₁Inv μ c * g₁Inv ν d *
          (∑ a' : Fin n, ∑ b' : Fin n, ∑ c' : Fin n, ∑ d' : Fin n,
            J a' a * J b' b * J c' c * J d' d * R a' b' c' d')) =
      ∑ a : Fin n, ∑ b : Fin n, (g₁Inv α a * g₁Inv β b) *
        (∑ c : Fin n, ∑ d : Fin n, g₁Inv μ c * g₁Inv ν d *
          (∑ a' : Fin n, ∑ b' : Fin n, ∑ c' : Fin n, ∑ d' : Fin n,
            J a' a * J b' b * J c' c * J d' d * R a' b' c' d')) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  change (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      g₁Inv α a * g₁Inv β b * g₁Inv μ c * g₁Inv ν d *
        (∑ a' : Fin n, ∑ b' : Fin n, ∑ c' : Fin n, ∑ d' : Fin n,
          J a' a * J b' b * J c' c * J d' d * R a' b' c' d')) = _
  rw [hgroup]
  have h1 :
      (∑ a : Fin n, ∑ b : Fin n, (g₁Inv α a * g₁Inv β b) *
        (∑ c : Fin n, ∑ d : Fin n, g₁Inv μ c * g₁Inv ν d *
          (∑ a' : Fin n, ∑ b' : Fin n, ∑ c' : Fin n, ∑ d' : Fin n,
            J a' a * J b' b * J c' c * J d' d * R a' b' c' d'))) =
      ∑ r : Fin n, ∑ s : Fin n, J⁻¹ μ r * J⁻¹ ν s *
        ∑ a : Fin n, ∑ b : Fin n, g₁Inv α a * g₁Inv β b *
          ∑ a' : Fin n, ∑ b' : Fin n, J a' a * J b' b * U r s a' b' := by
    calc
      ∑ a : Fin n, ∑ b : Fin n, (g₁Inv α a * g₁Inv β b) *
          (∑ c : Fin n, ∑ d : Fin n, g₁Inv μ c * g₁Inv ν d *
            (∑ a' : Fin n, ∑ b' : Fin n, ∑ c' : Fin n, ∑ d' : Fin n,
              J a' a * J b' b * J c' c * J d' d * R a' b' c' d'))
        = ∑ a : Fin n, ∑ b : Fin n, ∑ r : Fin n, ∑ s : Fin n,
            J⁻¹ μ r * J⁻¹ ν s * (g₁Inv α a * g₁Inv β b *
              ∑ a' : Fin n, ∑ b' : Fin n, J a' a * J b' b * U r s a' b') := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hcd a b, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ a : Fin n, ∑ r : Fin n, ∑ b : Fin n, ∑ s : Fin n,
            J⁻¹ μ r * J⁻¹ ν s * (g₁Inv α a * g₁Inv β b *
              ∑ a' : Fin n, ∑ b' : Fin n, J a' a * J b' b * U r s a' b') := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ r : Fin n, ∑ a : Fin n, ∑ s : Fin n, ∑ b : Fin n,
            J⁻¹ μ r * J⁻¹ ν s * (g₁Inv α a * g₁Inv β b *
              ∑ a' : Fin n, ∑ b' : Fin n, J a' a * J b' b * U r s a' b') := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ r : Fin n, ∑ s : Fin n, J⁻¹ μ r * J⁻¹ ν s *
            ∑ a : Fin n, ∑ b : Fin n, g₁Inv α a * g₁Inv β b *
              ∑ a' : Fin n, ∑ b' : Fin n, J a' a * J b' b * U r s a' b' := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => by simp_rw [← Finset.mul_sum]
  rw [h1]
  have h2 :
      (∑ r : Fin n, ∑ s : Fin n, J⁻¹ μ r * J⁻¹ ν s *
        ∑ a : Fin n, ∑ b : Fin n, g₁Inv α a * g₁Inv β b *
          ∑ a' : Fin n, ∑ b' : Fin n, J a' a * J b' b * U r s a' b') =
      ∑ r : Fin n, ∑ s : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        J⁻¹ μ r * J⁻¹ ν s * (J⁻¹ α p * J⁻¹ β q *
          ∑ a' : Fin n, ∑ b' : Fin n, gInv p a' * gInv q b' * U r s a' b') := by
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [sum_inv_pullback_contract2 hdet α β (U r s)]
    simp_rw [Finset.mul_sum]
  rw [h2]
  calc
    ∑ r : Fin n, ∑ s : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        J⁻¹ μ r * J⁻¹ ν s * (J⁻¹ α p * J⁻¹ β q *
          ∑ a' : Fin n, ∑ b' : Fin n, gInv p a' * gInv q b' * U r s a' b')
      = ∑ r : Fin n, ∑ p : Fin n, ∑ s : Fin n, ∑ q : Fin n,
          J⁻¹ μ r * J⁻¹ ν s * (J⁻¹ α p * J⁻¹ β q *
            ∑ a' : Fin n, ∑ b' : Fin n, gInv p a' * gInv q b' * U r s a' b') := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ p : Fin n, ∑ r : Fin n, ∑ q : Fin n, ∑ s : Fin n,
          J⁻¹ μ r * J⁻¹ ν s * (J⁻¹ α p * J⁻¹ β q *
            ∑ a' : Fin n, ∑ b' : Fin n, gInv p a' * gInv q b' * U r s a' b') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          J⁻¹ α p * J⁻¹ β q * J⁻¹ μ r * J⁻¹ ν s *
            ∑ a' : Fin n, ∑ b' : Fin n, ∑ c' : Fin n, ∑ d' : Fin n,
              gInv p a' * gInv q b' * gInv r c' * gInv s d' * R a' b' c' d' := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun s _ => ?_
        have hU :
            (∑ a' : Fin n, ∑ b' : Fin n, gInv p a' * gInv q b' * U r s a' b') =
            ∑ a' : Fin n, ∑ b' : Fin n, ∑ c' : Fin n, ∑ d' : Fin n,
              gInv p a' * gInv q b' * gInv r c' * gInv s d' * R a' b' c' d' := by
          refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
          simp only [U, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun d' _ => by ring
        rw [hU]
        ring

end ContractionHelpers

/-! ### 3. `ChartTransition` and chart-transition invariance theorems -/

/-- A smooth `C^3` coordinate transition between two coordinate-chart metrics `g₁` and `g₂` on
an open overlap `overlap ⊆ g₁.domain`. -/
structure ChartTransition {n : ℕ} (g₁ g₂ : MetricField n) where
  /-- The coordinate transition map `Φ : (Fin n → ℝ) → (Fin n → ℝ)`. -/
  toFun : (Fin n → ℝ) → (Fin n → ℝ)
  /-- Open overlap domain in the source chart `g₁`. -/
  overlap : Set (Fin n → ℝ)
  /-- The overlap is open. -/
  isOpen_overlap : IsOpen overlap
  /-- The overlap lies inside `g₁.domain`. -/
  subset_domain : overlap ⊆ g₁.domain
  /-- The transition map sends `overlap` into `g₂.domain`. -/
  mapsTo : Set.MapsTo toFun overlap g₂.domain
  /-- The transition map is `C^3` on `overlap`. -/
  smooth : ContDiffOn ℝ 3 toFun overlap
  /-- The Jacobian determinant is non-vanishing on `overlap`. -/
  det_ne_zero : ∀ x ∈ overlap, (jacobian toFun x).det ≠ 0
  /-- Metric compatibility (isometry) on `overlap`: `g₁ = Φ^* g₂`. -/
  isometry : ∀ x ∈ overlap,
    g₁.val x = (jacobian toFun x)ᵀ * g₂.val (toFun x) * jacobian toFun x

namespace ChartTransition

variable {n : ℕ} {g₁ g₂ : MetricField n}

/-- The trivial empty transition between any two charts (used for disjoint chart pairs in a
`MetricAtlas`). -/
def empty (g₁ g₂ : MetricField n) : ChartTransition g₁ g₂ where
  toFun := id
  overlap := ∅
  isOpen_overlap := isOpen_empty
  subset_domain := Set.empty_subset _
  mapsTo := Set.mapsTo_empty _ _
  smooth := contDiffOn_empty
  det_ne_zero := fun _ hx => hx.elim
  isometry := fun _ hx => hx.elim

/-- The Jacobian of the identity map is the identity matrix. -/
private theorem jacobian_id (x : Fin n → ℝ) :
    jacobian (id : (Fin n → ℝ) → (Fin n → ℝ)) x = 1 := by
  ext α μ
  unfold jacobian partialDeriv
  have hproj : HasFDerivAt (fun y : Fin n → ℝ => y α)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) α) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) α).hasFDerivAt
  change (fderiv ℝ (fun y : Fin n → ℝ => y α) x) (Pi.single μ 1) =
    (1 : Matrix (Fin n) (Fin n) ℝ) α μ
  rw [hproj.fderiv]
  simp [Matrix.one_apply, Pi.single_apply]

/-- The identity transition from a chart `g` to itself on `g.domain`. -/
def refl (g : MetricField n) : ChartTransition g g where
  toFun := id
  overlap := g.domain
  isOpen_overlap := g.isOpen_domain
  subset_domain := Set.Subset.rfl
  mapsTo := Set.mapsTo_id g.domain
  smooth := contDiffOn_id
  det_ne_zero := fun x _ => by rw [jacobian_id, Matrix.det_one]; exact one_ne_zero
  isometry := fun x _ => by
    rw [jacobian_id, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rfl

/-- The pullback metric `Φ^* g₂` associated to a `ChartTransition g₁ g₂` on `τ.overlap`. -/
noncomputable def pullbackMetric (τ : ChartTransition g₁ g₂) : MetricField n :=
  g₂.pullback τ.toFun τ.overlap τ.isOpen_overlap τ.mapsTo τ.det_ne_zero

/-- Componentwise metric compatibility on `τ.overlap`: `g₁ = Φ^* g₂`. -/
theorem val_eq_pullback (τ : ChartTransition g₁ g₂) {x : Fin n → ℝ} (hx : x ∈ τ.overlap)
    (μ ν : Fin n) :
    g₁.val x μ ν =
      ∑ α : Fin n, ∑ β : Fin n,
        jacobian τ.toFun x α μ * jacobian τ.toFun x β ν * g₂.val (τ.toFun x) α β := by
  have h := congrFun (congrFun (τ.isometry x hx) μ) ν
  simpa [pullbackMetric] using
    h.trans (g₂.pullback_val τ.toFun τ.overlap τ.isOpen_overlap τ.mapsTo τ.det_ne_zero x μ ν)

/-- Componentwise inverse metric transformation on `τ.overlap`. -/
theorem inv_eq (τ : ChartTransition g₁ g₂) {x : Fin n → ℝ} (hx : x ∈ τ.overlap) (μ ν : Fin n) :
    g₁.inv x μ ν =
      ∑ α : Fin n, ∑ β : Fin n,
        (jacobian τ.toFun x)⁻¹ μ α * (jacobian τ.toFun x)⁻¹ ν β * g₂.inv (τ.toFun x) α β := by
  have hinv : g₁.inv x = τ.pullbackMetric.inv x :=
    MetricField.inv_eq_of_eqOn (g₂ := τ.pullbackMetric) hx τ.isometry
  rw [congrFun (congrFun hinv μ) ν]
  exact g₂.pullback_inv τ.toFun τ.overlap τ.isOpen_overlap τ.mapsTo τ.det_ne_zero hx μ ν

/-- Tensorial transformation of the `(1, 3)` Riemann curvature tensor across a `ChartTransition`. -/
theorem riemann_eq (τ : ChartTransition g₁ g₂) {x : Fin n → ℝ} (hx : x ∈ τ.overlap)
    (hg₂ : g₂.IsSmooth 2) (l μ ν σ : Fin n) :
    g₁.riemann l μ ν σ x =
      ∑ ρ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        (jacobian τ.toFun x)⁻¹ l ρ * jacobian τ.toFun x α μ * jacobian τ.toFun x β ν *
          jacobian τ.toFun x γ σ * g₂.riemann ρ α β γ (τ.toFun x) := by
  rw [MetricField.riemann_eq_of_eqOn (g₂ := τ.pullbackMetric) τ.isOpen_overlap hx τ.isometry l μ ν σ]
  exact g₂.pullback_riemann τ.toFun τ.overlap τ.isOpen_overlap τ.mapsTo τ.det_ne_zero hx hg₂
    τ.smooth l μ ν σ

/-- Tensorial transformation of the `(0, 4)` covariant Riemann curvature tensor across a
`ChartTransition`. -/
theorem riemannLower_eq (τ : ChartTransition g₁ g₂) {x : Fin n → ℝ} (hx : x ∈ τ.overlap)
    (hg₂ : g₂.IsSmooth 2) (μ ν ρ σ : Fin n) :
    g₁.riemannLower μ ν ρ σ x =
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
        jacobian τ.toFun x α μ * jacobian τ.toFun x β ν * jacobian τ.toFun x γ ρ *
          jacobian τ.toFun x δ σ * g₂.riemannLower α β γ δ (τ.toFun x) := by
  rw [MetricField.riemannLower_eq_of_eqOn (g₂ := τ.pullbackMetric) τ.isOpen_overlap hx τ.isometry
    μ ν ρ σ]
  exact g₂.pullback_riemannLower τ.toFun τ.overlap τ.isOpen_overlap τ.mapsTo τ.det_ne_zero hx hg₂
    τ.smooth μ ν ρ σ

/-- Tensorial transformation of the `(4, 0)` contravariant Riemann curvature tensor across a
`ChartTransition`. -/
theorem riemannUpper_eq (τ : ChartTransition g₁ g₂) {x : Fin n → ℝ} (hx : x ∈ τ.overlap)
    (hg₂ : g₂.IsSmooth 2) (α β μ ν : Fin n) :
    g₁.riemannUpper α β μ ν x =
      ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        (jacobian τ.toFun x)⁻¹ α p * (jacobian τ.toFun x)⁻¹ β q *
          (jacobian τ.toFun x)⁻¹ μ r * (jacobian τ.toFun x)⁻¹ ν s *
            g₂.riemannUpper p q r s (τ.toFun x) := by
  unfold MetricField.riemannUpper
  have hrew :
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        g₁.inv x α a * g₁.inv x β b * g₁.inv x μ c * g₁.inv x ν d * g₁.riemannLower a b c d x) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        (∑ p : Fin n, ∑ q : Fin n,
          (jacobian τ.toFun x)⁻¹ α p * (jacobian τ.toFun x)⁻¹ a q * g₂.inv (τ.toFun x) p q) *
        (∑ p : Fin n, ∑ q : Fin n,
          (jacobian τ.toFun x)⁻¹ β p * (jacobian τ.toFun x)⁻¹ b q * g₂.inv (τ.toFun x) p q) *
        (∑ p : Fin n, ∑ q : Fin n,
          (jacobian τ.toFun x)⁻¹ μ p * (jacobian τ.toFun x)⁻¹ c q * g₂.inv (τ.toFun x) p q) *
        (∑ p : Fin n, ∑ q : Fin n,
          (jacobian τ.toFun x)⁻¹ ν p * (jacobian τ.toFun x)⁻¹ d q * g₂.inv (τ.toFun x) p q) *
        (∑ a' : Fin n, ∑ b' : Fin n, ∑ c' : Fin n, ∑ d' : Fin n,
          jacobian τ.toFun x a' a * jacobian τ.toFun x b' b * jacobian τ.toFun x c' c *
            jacobian τ.toFun x d' d * g₂.riemannLower a' b' c' d' (τ.toFun x)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [τ.inv_eq hx α a, τ.inv_eq hx β b, τ.inv_eq hx μ c, τ.inv_eq hx ν d,
        τ.riemannLower_eq hx hg₂ a b c d]
  rw [hrew]
  exact sum_inv_pullback_contract4 (τ.det_ne_zero x hx) α β μ ν
    (fun a' b' c' d' => g₂.riemannLower a' b' c' d' (τ.toFun x))

/-- Tensorial transformation of the Ricci curvature tensor across a `ChartTransition`. -/
theorem ricci_eq (τ : ChartTransition g₁ g₂) {x : Fin n → ℝ} (hx : x ∈ τ.overlap)
    (hg₂ : g₂.IsSmooth 2) (μ ν : Fin n) :
    g₁.ricci μ ν x =
      ∑ α : Fin n, ∑ β : Fin n,
        jacobian τ.toFun x α μ * jacobian τ.toFun x β ν * g₂.ricci α β (τ.toFun x) := by
  rw [MetricField.ricci_eq_of_eqOn (g₂ := τ.pullbackMetric) τ.isOpen_overlap hx τ.isometry μ ν]
  exact g₂.pullback_ricci τ.toFun τ.overlap τ.isOpen_overlap τ.mapsTo τ.det_ne_zero hx hg₂
    τ.smooth μ ν

/-- Tensorial transformation of the Einstein tensor across a `ChartTransition`. -/
theorem einstein_eq (τ : ChartTransition g₁ g₂) {x : Fin n → ℝ} (hx : x ∈ τ.overlap)
    (hg₂ : g₂.IsSmooth 2) (μ ν : Fin n) :
    g₁.einstein μ ν x =
      ∑ α : Fin n, ∑ β : Fin n,
        jacobian τ.toFun x α μ * jacobian τ.toFun x β ν * g₂.einstein α β (τ.toFun x) := by
  rw [MetricField.einstein_eq_of_eqOn (g₂ := τ.pullbackMetric) τ.isOpen_overlap hx τ.isometry μ ν]
  exact g₂.pullback_einstein τ.toFun τ.overlap τ.isOpen_overlap τ.mapsTo τ.det_ne_zero hx hg₂
    τ.smooth μ ν

/-- Chart-transition invariance of the scalar curvature: `R₁(x) = R₂(Φ x)`. -/
theorem scalarCurvature_eq (τ : ChartTransition g₁ g₂) {x : Fin n → ℝ} (hx : x ∈ τ.overlap)
    (hg₂ : g₂.IsSmooth 2) :
    g₁.scalarCurvature x = g₂.scalarCurvature (τ.toFun x) := by
  rw [MetricField.scalarCurvature_eq_of_eqOn (g₂ := τ.pullbackMetric) τ.isOpen_overlap hx
    τ.isometry]
  exact g₂.pullback_scalarCurvature τ.toFun τ.overlap τ.isOpen_overlap τ.mapsTo τ.det_ne_zero hx hg₂
    τ.smooth

/-- Chart-transition invariance of the Kretschmann scalar: `K₁(x) = K₂(Φ x)`. -/
theorem kretschmann_eq (τ : ChartTransition g₁ g₂) {x : Fin n → ℝ} (hx : x ∈ τ.overlap)
    (hg₂ : g₂.IsSmooth 2) :
    g₁.kretschmann x = g₂.kretschmann (τ.toFun x) := by
  set J := jacobian τ.toFun x
  have hdet : J.det ≠ 0 := τ.det_ne_zero x hx
  unfold MetricField.kretschmann
  -- Step 1: contract (μ, ν) using `sum_contract2_inv_jacobian`
  have hμν : ∀ α β : Fin n,
      ∑ μ : Fin n, ∑ ν : Fin n, g₁.riemannUpper α β μ ν x * g₁.riemannLower α β μ ν x =
        ∑ r : Fin n, ∑ s : Fin n,
          (∑ p : Fin n, ∑ q : Fin n, J⁻¹ α p * J⁻¹ β q * g₂.riemannUpper p q r s (τ.toFun x)) *
          (∑ a : Fin n, ∑ b : Fin n, J a α * J b β * g₂.riemannLower a b r s (τ.toFun x)) := by
    intro α β
    have hU : ∀ μ ν : Fin n, g₁.riemannUpper α β μ ν x =
        ∑ r : Fin n, ∑ s : Fin n, J⁻¹ μ r * J⁻¹ ν s *
          ∑ p : Fin n, ∑ q : Fin n, J⁻¹ α p * J⁻¹ β q * g₂.riemannUpper p q r s (τ.toFun x) := by
      intro μ ν
      rw [τ.riemannUpper_eq hx hg₂ α β μ ν]
      calc
        ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, ∑ s : Fin n,
            J⁻¹ α p * J⁻¹ β q * J⁻¹ μ r * J⁻¹ ν s * g₂.riemannUpper p q r s (τ.toFun x)
          = ∑ p : Fin n, ∑ r : Fin n, ∑ q : Fin n, ∑ s : Fin n,
              J⁻¹ α p * J⁻¹ β q * J⁻¹ μ r * J⁻¹ ν s * g₂.riemannUpper p q r s (τ.toFun x) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ r : Fin n, ∑ p : Fin n, ∑ s : Fin n, ∑ q : Fin n,
              J⁻¹ α p * J⁻¹ β q * J⁻¹ μ r * J⁻¹ ν s * g₂.riemannUpper p q r s (τ.toFun x) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ r : Fin n, ∑ s : Fin n, J⁻¹ μ r * J⁻¹ ν s *
              ∑ p : Fin n, ∑ q : Fin n, J⁻¹ α p * J⁻¹ β q *
                g₂.riemannUpper p q r s (τ.toFun x) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    have hL : ∀ μ ν : Fin n, g₁.riemannLower α β μ ν x =
        ∑ c : Fin n, ∑ d : Fin n, J c μ * J d ν *
          ∑ a : Fin n, ∑ b : Fin n, J a α * J b β * g₂.riemannLower a b c d (τ.toFun x) := by
      intro μ ν
      rw [τ.riemannLower_eq hx hg₂ α β μ ν]
      calc
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            J a α * J b β * J c μ * J d ν * g₂.riemannLower a b c d (τ.toFun x)
          = ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n,
              J a α * J b β * J c μ * J d ν * g₂.riemannLower a b c d (τ.toFun x) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ c : Fin n, ∑ a : Fin n, ∑ d : Fin n, ∑ b : Fin n,
              J a α * J b β * J c μ * J d ν * g₂.riemannLower a b c d (τ.toFun x) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ c : Fin n, ∑ d : Fin n, J c μ * J d ν *
              ∑ a : Fin n, ∑ b : Fin n, J a α * J b β *
                g₂.riemannLower a b c d (τ.toFun x) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hU, hL]
    exact sum_contract2_inv_jacobian hdet
      (fun r s => ∑ p : Fin n, ∑ q : Fin n, J⁻¹ α p * J⁻¹ β q * g₂.riemannUpper p q r s (τ.toFun x))
      (fun c d => ∑ a : Fin n, ∑ b : Fin n, J a α * J b β * g₂.riemannLower a b c d (τ.toFun x))
  -- Step 2: move (α, β) inside (r, s) and contract (α, β) using `sum_contract2_inv_jacobian`
  simp_rw [hμν]
  calc
    ∑ α : Fin n, ∑ β : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        (∑ p : Fin n, ∑ q : Fin n, J⁻¹ α p * J⁻¹ β q * g₂.riemannUpper p q r s (τ.toFun x)) *
        (∑ a : Fin n, ∑ b : Fin n, J a α * J b β * g₂.riemannLower a b r s (τ.toFun x))
      = ∑ r : Fin n, ∑ s : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          (∑ p : Fin n, ∑ q : Fin n, J⁻¹ α p * J⁻¹ β q * g₂.riemannUpper p q r s (τ.toFun x)) *
          (∑ a : Fin n, ∑ b : Fin n, J a α * J b β * g₂.riemannLower a b r s (τ.toFun x)) := by
        calc
          ∑ α : Fin n, ∑ β : Fin n, ∑ r : Fin n, ∑ s : Fin n,
              (∑ p : Fin n, ∑ q : Fin n, J⁻¹ α p * J⁻¹ β q * g₂.riemannUpper p q r s (τ.toFun x)) *
              (∑ a : Fin n, ∑ b : Fin n, J a α * J b β * g₂.riemannLower a b r s (τ.toFun x))
            = ∑ α : Fin n, ∑ r : Fin n, ∑ β : Fin n, ∑ s : Fin n,
                (∑ p : Fin n, ∑ q : Fin n, J⁻¹ α p * J⁻¹ β q *
                  g₂.riemannUpper p q r s (τ.toFun x)) *
                (∑ a : Fin n, ∑ b : Fin n, J a α * J b β * g₂.riemannLower a b r s (τ.toFun x)) := by
              refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
          _ = ∑ r : Fin n, ∑ α : Fin n, ∑ s : Fin n, ∑ β : Fin n,
                (∑ p : Fin n, ∑ q : Fin n, J⁻¹ α p * J⁻¹ β q *
                  g₂.riemannUpper p q r s (τ.toFun x)) *
                (∑ a : Fin n, ∑ b : Fin n, J a α * J b β * g₂.riemannLower a b r s (τ.toFun x)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun α _ => Finset.sum_comm
          _ = ∑ r : Fin n, ∑ s : Fin n, ∑ α : Fin n, ∑ β : Fin n,
                (∑ p : Fin n, ∑ q : Fin n, J⁻¹ α p * J⁻¹ β q *
                  g₂.riemannUpper p q r s (τ.toFun x)) *
                (∑ a : Fin n, ∑ b : Fin n, J a α * J b β * g₂.riemannLower a b r s (τ.toFun x)) := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ r : Fin n, ∑ s : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          g₂.riemannUpper p q r s (τ.toFun x) * g₂.riemannLower p q r s (τ.toFun x) := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        exact sum_contract2_inv_jacobian hdet
          (fun p q => g₂.riemannUpper p q r s (τ.toFun x))
          (fun a b => g₂.riemannLower a b r s (τ.toFun x))
    _ = ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          g₂.riemannUpper p q r s (τ.toFun x) * g₂.riemannLower p q r s (τ.toFun x) := by
        calc
          ∑ r : Fin n, ∑ s : Fin n, ∑ p : Fin n, ∑ q : Fin n,
              g₂.riemannUpper p q r s (τ.toFun x) * g₂.riemannLower p q r s (τ.toFun x)
            = ∑ r : Fin n, ∑ p : Fin n, ∑ s : Fin n, ∑ q : Fin n,
                g₂.riemannUpper p q r s (τ.toFun x) * g₂.riemannLower p q r s (τ.toFun x) := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
          _ = ∑ p : Fin n, ∑ r : Fin n, ∑ q : Fin n, ∑ s : Fin n,
                g₂.riemannUpper p q r s (τ.toFun x) * g₂.riemannLower p q r s (τ.toFun x) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
          _ = ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n, ∑ s : Fin n,
                g₂.riemannUpper p q r s (τ.toFun x) * g₂.riemannLower p q r s (τ.toFun x) := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_comm

/-- Chart-transition invariance of the Ricci-squared scalar `R_{μν} R^{μν}`. -/
theorem ricciSq_eq (τ : ChartTransition g₁ g₂) {x : Fin n → ℝ} (hx : x ∈ τ.overlap)
    (hg₂ : g₂.IsSmooth 2) :
    (∑ μ : Fin n, ∑ ν : Fin n, ∑ α : Fin n, ∑ β : Fin n,
      g₁.inv x μ α * g₁.inv x ν β * g₁.ricci μ ν x * g₁.ricci α β x) =
    (∑ μ : Fin n, ∑ ν : Fin n, ∑ α : Fin n, ∑ β : Fin n,
      g₂.inv (τ.toFun x) μ α * g₂.inv (τ.toFun x) ν β *
        g₂.ricci μ ν (τ.toFun x) * g₂.ricci α β (τ.toFun x)) := by
  set J := jacobian τ.toFun x
  set gInv := g₂.inv (τ.toFun x)
  have hdet : J.det ≠ 0 := τ.det_ne_zero x hx
  set R₂Up : Fin n → Fin n → ℝ := fun p q =>
    ∑ a : Fin n, ∑ b : Fin n, gInv p a * gInv q b * g₂.ricci a b (τ.toFun x)
  have hRicUp : ∀ μ ν : Fin n,
      ∑ α : Fin n, ∑ β : Fin n, g₁.inv x μ α * g₁.inv x ν β * g₁.ricci α β x =
        ∑ p : Fin n, ∑ q : Fin n, J⁻¹ μ p * J⁻¹ ν q * R₂Up p q := by
    intro μ ν
    have hinvμ : ∀ α : Fin n, g₁.inv x μ α =
        ∑ p : Fin n, ∑ q : Fin n, J⁻¹ μ p * J⁻¹ α q * gInv p q := fun α => τ.inv_eq hx μ α
    have hinvν : ∀ β : Fin n, g₁.inv x ν β =
        ∑ p : Fin n, ∑ q : Fin n, J⁻¹ ν p * J⁻¹ β q * gInv p q := fun β => τ.inv_eq hx ν β
    have hric : ∀ α β : Fin n, g₁.ricci α β x =
        ∑ a : Fin n, ∑ b : Fin n, J a α * J b β * g₂.ricci a b (τ.toFun x) :=
      fun α β => τ.ricci_eq hx hg₂ α β
    simp_rw [hinvμ, hinvν, hric]
    exact sum_inv_pullback_contract2 hdet μ ν (fun a b => g₂.ricci a b (τ.toFun x))
  have hLHS :
      (∑ μ : Fin n, ∑ ν : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        g₁.inv x μ α * g₁.inv x ν β * g₁.ricci μ ν x * g₁.ricci α β x) =
      ∑ μ : Fin n, ∑ ν : Fin n,
        (∑ p : Fin n, ∑ q : Fin n, J⁻¹ μ p * J⁻¹ ν q * R₂Up p q) *
        (∑ a : Fin n, ∑ b : Fin n, J a μ * J b ν * g₂.ricci a b (τ.toFun x)) := by
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [← hRicUp μ ν, ← τ.ricci_eq hx hg₂ μ ν]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  rw [hLHS, sum_contract2_inv_jacobian hdet R₂Up (fun a b => g₂.ricci a b (τ.toFun x))]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [R₂Up, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Chart-transition invariance of the 4D Gauss–Bonnet scalar curvature density:
`𝒢₁(x) = 𝒢₂(Φ x)`. -/
theorem gaussBonnetDensity_eq {g₁ g₂ : MetricField 4} (τ : ChartTransition g₁ g₂)
    {x : Fin 4 → ℝ} (hx : x ∈ τ.overlap) (hg₂ : g₂.IsSmooth 2) :
    g₁.gaussBonnetDensity x = g₂.gaussBonnetDensity (τ.toFun x) := by
  unfold MetricField.gaussBonnetDensity
  rw [τ.kretschmann_eq hx hg₂, τ.ricciSq_eq hx hg₂, τ.scalarCurvature_eq hx hg₂]

/-- Chart-independence of Einstein's field equations with cosmological constant `Λ` and coupling
`κ`: for any `(0, 2)` stress-energy tensor `T₂` on `g₂` and its pullback `T₁` on `g₁`,
`G₁ + Λ g₁ = κ² T₁` at `x` if and only if `G₂ + Λ g₂ = κ² T₂` at `Φ x`. -/
theorem einstein_field_eq_iff (τ : ChartTransition g₁ g₂) {x : Fin n → ℝ} (hx : x ∈ τ.overlap)
    (hg₂ : g₂.IsSmooth 2) (Λ κ : ℝ)
    (T₁ T₂ : Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (hT : ∀ μ ν : Fin n, T₁ μ ν x =
      ∑ α : Fin n, ∑ β : Fin n,
        jacobian τ.toFun x α μ * jacobian τ.toFun x β ν * T₂ α β (τ.toFun x)) :
    (∀ μ ν : Fin n, g₁.einstein μ ν x + Λ * g₁.val x μ ν = κ ^ 2 * T₁ μ ν x) ↔
      (∀ α β : Fin n,
        g₂.einstein α β (τ.toFun x) + Λ * g₂.val (τ.toFun x) α β =
          κ ^ 2 * T₂ α β (τ.toFun x)) := by
  set J := jacobian τ.toFun x
  have hdet : J.det ≠ 0 := τ.det_ne_zero x hx
  set E₁ : Fin n → Fin n → ℝ := fun μ ν =>
    g₁.einstein μ ν x + Λ * g₁.val x μ ν - κ ^ 2 * T₁ μ ν x
  set E₂ : Fin n → Fin n → ℝ := fun α β =>
    g₂.einstein α β (τ.toFun x) + Λ * g₂.val (τ.toFun x) α β - κ ^ 2 * T₂ α β (τ.toFun x)
  have hE : ∀ μ ν : Fin n, E₁ μ ν = ∑ α : Fin n, ∑ β : Fin n, J α μ * J β ν * E₂ α β := by
    intro μ ν
    simp only [E₁, E₂]
    rw [τ.einstein_eq hx hg₂ μ ν, τ.val_eq_pullback hx μ ν, hT μ ν]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  constructor
  · intro h1 p q
    have hE1 : ∀ μ ν : Fin n, E₁ μ ν = 0 := fun μ ν => sub_eq_zero.mpr (h1 μ ν)
    have hsum : ∑ μ : Fin n, ∑ ν : Fin n, J⁻¹ μ p * J⁻¹ ν q * E₁ μ ν = 0 := by
      simp [hE1]
    have hcalc : ∑ μ : Fin n, ∑ ν : Fin n, J⁻¹ μ p * J⁻¹ ν q * E₁ μ ν = E₂ p q := by
      simp_rw [hE]
      have hU : ∀ μ ν : Fin n,
          J⁻¹ μ p * J⁻¹ ν q =
            ∑ a : Fin n, ∑ b : Fin n, J⁻¹ μ a * J⁻¹ ν b *
              ((if a = p then (1 : ℝ) else 0) * (if b = q then (1 : ℝ) else 0)) := by
        intro μ ν
        simp
      simp_rw [hU]
      rw [sum_contract2_inv_jacobian hdet
        (fun a b => (if a = p then (1 : ℝ) else 0) * (if b = q then (1 : ℝ) else 0)) E₂]
      simp
    exact sub_eq_zero.mp (hcalc.symm.trans hsum)
  · intro h2 μ ν
    have hE2 : ∀ α β : Fin n, E₂ α β = 0 := fun α β => sub_eq_zero.mpr (h2 α β)
    have hzero : E₁ μ ν = 0 := by rw [hE μ ν]; simp [hE2]
    exact sub_eq_zero.mp hzero

end ChartTransition

/-! ### 4. `MetricAtlas` and chart-independent scalar invariants -/

/-- A smooth `C^3` atlas of pseudo-Riemannian coordinate charts indexed by `ι` in dimension `n`.
Each chart is a `C^2` metric field, and each pair of charts `(i, j)` carries a `ChartTransition`
(which may be `ChartTransition.empty` when two charts do not overlap). -/
structure MetricAtlas (ι : Type*) (n : ℕ) where
  /-- The family of coordinate charts. -/
  chart : ι → MetricField n
  /-- Every chart metric is `C^2` on its domain. -/
  smooth_chart : ∀ i : ι, (chart i).IsSmooth 2
  /-- Transition maps between pairs of charts. -/
  transition : ∀ i j : ι, ChartTransition (chart i) (chart j)

namespace MetricAtlas

variable {ι : Type*} {n : ℕ}

/-- Well-definedness of scalar curvature across any overlapping pair of charts in a
`MetricAtlas`. -/
theorem scalarCurvature_wellDefined (A : MetricAtlas ι n) (i j : ι) {x : Fin n → ℝ}
    (hx : x ∈ (A.transition i j).overlap) :
    (A.chart i).scalarCurvature x =
      (A.chart j).scalarCurvature ((A.transition i j).toFun x) :=
  (A.transition i j).scalarCurvature_eq hx (A.smooth_chart j)

/-- Well-definedness of the Kretschmann scalar across any overlapping pair of charts in a
`MetricAtlas`. -/
theorem kretschmann_wellDefined (A : MetricAtlas ι n) (i j : ι) {x : Fin n → ℝ}
    (hx : x ∈ (A.transition i j).overlap) :
    (A.chart i).kretschmann x =
      (A.chart j).kretschmann ((A.transition i j).toFun x) :=
  (A.transition i j).kretschmann_eq hx (A.smooth_chart j)

/-- Well-definedness of the 4D Gauss–Bonnet scalar density across any overlapping pair of charts
in a 4D `MetricAtlas`. -/
theorem gaussBonnetDensity_wellDefined (A : MetricAtlas ι 4) (i j : ι) {x : Fin 4 → ℝ}
    (hx : x ∈ (A.transition i j).overlap) :
    (A.chart i).gaussBonnetDensity x =
      (A.chart j).gaussBonnetDensity ((A.transition i j).toFun x) :=
  (A.transition i j).gaussBonnetDensity_eq hx (A.smooth_chart j)

end MetricAtlas

end PseudoRiemannian
