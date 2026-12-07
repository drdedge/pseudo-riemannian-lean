import PseudoRiemannian.Basic.Riemann

/-!
# Ricci, scalar, Einstein, Weyl, and Kretschmann definitions

This file collects the core curvature contraction definitions built on `MetricField.riemann`
and `MetricField.riemannLower` in MTW / Wald conventions:

* Ricci tensor: `R_{σν} = ∑ ρ, R^ρ_{σρν}`
* Scalar curvature: `R = ∑ σ, ∑ ν, g^{σν} R_{σν}`
* Einstein tensor: `G_{μν} = R_{μν} - ½ R g_{μν}`
* Weyl tensor (`n ≥ 3`):
  `C_{αβμν} = R_{αβμν} - 1/(n-2) (g_{αμ} R_{βν} - g_{αν} R_{βμ} - g_{βμ} R_{αν} + g_{βν} R_{αμ})`
  `            + R/((n-1)(n-2)) (g_{αμ} g_{βν} - g_{αν} g_{βμ})`
* Kretschmann scalar: `K = ∑ α β μ ν, R^{αβμν} R_{αβμν}`

Theorems about these tensors live in `RicciEinstein.lean`, `WeylKretschmann.lean`, and
`Sanity.lean`.
-/

namespace PseudoRiemannian

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-- The Ricci curvature tensor: `R_{σν}(x) = ∑ ρ, R^ρ_{σρν}(x)`. -/
noncomputable def ricci (σ ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ ρ : Fin n, g.riemann ρ σ ρ ν x

/-- The Ricci scalar curvature: `R(x) = ∑ σ, ∑ ν, g^{σν}(x) R_{σν}(x)`. -/
noncomputable def scalarCurvature (x : Fin n → ℝ) : ℝ :=
  ∑ σ : Fin n, ∑ ν : Fin n, g.inv x σ ν * g.ricci σ ν x

/-- The Einstein tensor: `G_{μν}(x) = R_{μν}(x) - (1 / 2) R(x) g_{μν}(x)`. -/
noncomputable def einstein (μ ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  g.ricci μ ν x - (1 / 2 : ℝ) * g.scalarCurvature x * g.val x μ ν

/-- The `(0, 4)` Weyl conformal curvature tensor (meaningful for `n ≥ 3`; for `n ≤ 2` the
coefficients divide by `0` in `ℝ` and the algebraic theorems require `3 ≤ n`). -/
noncomputable def weyl (α β μ ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  g.riemannLower α β μ ν x -
    (1 / ((n : ℝ) - 2)) * (
      g.val x α μ * g.ricci β ν x - g.val x α ν * g.ricci β μ x -
      g.val x β μ * g.ricci α ν x + g.val x β ν * g.ricci α μ x) +
    (g.scalarCurvature x / (((n : ℝ) - 1) * ((n : ℝ) - 2))) * (
      g.val x α μ * g.val x β ν - g.val x α ν * g.val x β μ)

/-- The Kretschmann scalar curvature invariant:
`K(x) = ∑ α β μ ν, R^{αβμν}(x) R_{αβμν}(x)`. -/
noncomputable def kretschmann (x : Fin n → ℝ) : ℝ :=
  ∑ α : Fin n, ∑ β : Fin n, ∑ μ : Fin n, ∑ ν : Fin n,
    g.riemannUpper α β μ ν x * g.riemannLower α β μ ν x

end MetricField

end PseudoRiemannian
