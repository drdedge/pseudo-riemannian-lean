import PseudoRiemannian.Symmetry.KillingTensor

/-!
# Killing–Yano and closed conformal Killing–Yano 2-forms

Definitions (coordinates, Levi-Civita connection of a `MetricField n`):

* `MetricField.IsKillingYanoAt g f x`: `f` is a Killing–Yano 2-form at `x`,
  `∇_a f_{bc} + ∇_b f_{ac} = 0` (with `f` antisymmetric this is `∇_(a f_b)c = 0`, i.e.
  `∇f` is totally antisymmetric).
* `MetricField.IsClosedCKYAt g h ξ x`: `h` is a closed conformal Killing–Yano 2-form at `x` with
  associated 1-form `ξ`: `∇_c h_{ab} = g_{ca} ξ_b - g_{cb} ξ_a`. (The totally antisymmetric part of
  the right-hand side vanishes, so this forces `dh = 0`; `ξ` is then fixed by
  `ξ_b = (n - 1)⁻¹ ∇^c h_{cb}`.) A *principal tensor* is a non-degenerate closed CKY 2-form.
* `MetricField.kySquare g f`: the symmetric square `K_{ab} = f_{ac} g^{cd} f_{bd}` of a 2-form.
* `MetricField.IsAntisymmOn f U`: antisymmetry of a 2-form field on a set.

Conventions follow Frolov–Krtouš–Kubizňák, Living Rev. Relativ. 20 (2017) 6, eq. (2.107) for the
closed CKY equation.
-/

namespace PseudoRiemannian

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-- Antisymmetry of a 2-form field `f_{ab}` on a set `U`. -/
def IsAntisymmOn (f : (Fin n → ℝ) → Fin n → Fin n → ℝ) (U : Set (Fin n → ℝ)) : Prop :=
  ∀ y ∈ U, ∀ a b : Fin n, f y a b = -f y b a

/-- Killing–Yano equation for a 2-form `f` at `x`: `∇_a f_{bc} + ∇_b f_{ac} = 0`. -/
def IsKillingYanoAt (f : (Fin n → ℝ) → Fin n → Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ a b c : Fin n, g.covDerivTensor02 f a b c x + g.covDerivTensor02 f b a c x = 0

/-- Closed conformal Killing–Yano equation for a 2-form `h` with associated 1-form `ξ` at `x`:
`∇_c h_{ab} = g_{ca} ξ_b - g_{cb} ξ_a`. -/
def IsClosedCKYAt (h : (Fin n → ℝ) → Fin n → Fin n → ℝ) (ξ : (Fin n → ℝ) → Fin n → ℝ)
    (x : Fin n → ℝ) : Prop :=
  ∀ c a b : Fin n, g.covDerivTensor02 h c a b x = g.val x c a * ξ x b - g.val x c b * ξ x a

/-- The symmetric square of a 2-form, `K_{ab} = f_{ac} g^{cd} f_{bd}` (`K = f g⁻¹ fᵀ`). For a
Killing–Yano `f` this is a Killing tensor; on the Carter metric it is Carter's tensor. -/
noncomputable def kySquare (f : (Fin n → ℝ) → Fin n → Fin n → ℝ) (y : Fin n → ℝ)
    (a b : Fin n) : ℝ :=
  ∑ c : Fin n, ∑ d : Fin n, f y a c * g.inv y c d * f y b d

end MetricField

end PseudoRiemannian
