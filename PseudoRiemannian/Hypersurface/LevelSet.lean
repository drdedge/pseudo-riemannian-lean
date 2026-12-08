import PseudoRiemannian.Hypersurface.LevelSet.Basic
import PseudoRiemannian.Hypersurface.LevelSet.GaussWeingarten
import PseudoRiemannian.Hypersurface.LevelSet.GaussCodazzi

/-!
# General level-set hypersurfaces, Gauss–Weingarten formulas, and Gauss–Codazzi equations

This file develops the extrinsic geometry of an arbitrary smooth hypersurface `Σ` embedded in an
`(m + 1)`-dimensional pseudo-Riemannian manifold `(M, g)` **without** assuming Gaussian normal
coordinates (allowing arbitrary lapse, shift, and coordinate embedding `ι : U → g.domain`).

## Main definitions
* `LevelSetHypersurface m s`: an `m`-dimensional hypersurface `Σ` parameterized by
  `emb : U → ambient.domain` (`U ⊆ Fin m → ℝ` open) equipped with a unit normal vector field
  `normal` satisfying `g(n, n) = s` (`s² = 1`), `g(n, e_i) = 0`, and non-degenerate induced metric
  `h_{ij} = g_{μν} e_i^μ e_j^ν`.
* `LevelSetHypersurface.ofLevelSet`: constructs a `LevelSetHypersurface` automatically from a
  level-set function `φ` (`φ ∘ emb = const`, `s * g^{αβ} ∂_α φ ∂_β φ > 0`) via
  `n^μ = (1 / √(s * g^{αβ} ∂_α φ ∂_β φ)) * ∑ ν, g^{μν} ∂_ν φ`.
* `tangent`, `inducedMetric`, `normalLower`, `extCurv` (`K_{ij} = e_i^μ e_j^ν ∇_μ n_ν`),
  `extCurvMixed` (`K^i_j = h^{il} K_{lj}`), and `ambientCovDerivAlong` (`D_i V`).

## Main theorems
* `frame_decompose`: completeness of the adapted frame `{n, e_0, …, e_{m-1}}`.
* `extCurv_symm`: symmetry of the extrinsic curvature (`K_{ij} = K_{ji}`).
* `gauss_formula`: `(D_i e_j)^α = ∑ k, \hat{Γ}^k_{ij} e_k^α - s * K_{ij} * n^α`.
* `weingarten_formula`: `∑ μ, e_i^μ ∇_μ n^α = ∑ k, K^k_i e_k^α`.
* `gauss_equation`:
  `∑ μ ν ρ σ, R_{μνρσ} e_i^μ e_j^ν e_k^ρ e_l^σ = \hat{R}_{ijkl} + s (K_{il} K_{jk} - K_{ik} K_{jl})`.
* `codazzi_equation`:
  `∑ μ ν ρ σ, R_{μνρσ} n^μ e_i^ν e_j^ρ e_k^σ = \hat{\nabla}_k K_{ij} - \hat{\nabla}_j K_{ik}`.
-/
