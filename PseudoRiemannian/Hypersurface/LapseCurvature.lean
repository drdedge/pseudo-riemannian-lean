import PseudoRiemannian.Hypersurface.LapseCurvature.GaussCodazzi
import PseudoRiemannian.Hypersurface.LapseCurvature.Constraints

/-!
# Hypersurface curvature equations with a general lapse function

This file proves the Gauss, Codazzi, `R_{00}`, ADM constraint, scalar curvature, and
Einstein–Hilbert density identities for a `C^2` metric in hypersurface-orthogonal coordinates
with a general positive lapse `N(t, x) > 0` (`lm : LapseMetric m s`, `s² = 1`):

* **Gauss equation** (`gauss_equation_riemann`, `gauss_equation`):
  - `R^{i+1}_{j+1, k+1, l+1} = \hat{R}^i_{jkl} + s (K^i_l K_{jk} - K^i_k K_{jl})`
  - `R_{i+1, j+1, k+1, l+1} = \hat{R}_{ijkl} + s (K_{il} K_{jk} - K_{ik} K_{jl})`
* **Codazzi equation** (`codazzi_equation_riemann`, `codazzi_equation`):
  - `R^0_{i+1, j+1, k+1} = (s / N) (\hat{\nabla}_k K_{ij} - \hat{\nabla}_j K_{ik})`
  - `R_{0, i+1, j+1, k+1} = N (\hat{\nabla}_k K_{ij} - \hat{\nabla}_j K_{ik})`
* **Slice Laplacian of the lapse** (`sliceLaplacianN`, `volDensity_mul_sliceLaplacianN`):
  - `\hat{\Delta} N = \hat{\nabla}_i (h^{ij} ∂_{j+1} N)`
  - Voss–Weyl divergence identity: `√|h| \hat{\Delta} N = ∑ i, ∂_{i+1} (√|h| ∑ j, h^{ij} ∂_{j+1} N)`
* **Normal Ricci component** (`ricci_00`, `ricci_00_lorentzian`):
  - `R_{00} = -N ∂_0 K - N² K_{ij} K^{ij} - s N \hat{\Delta} N`
* **Hamiltonian and momentum constraints** (`hamiltonian_constraint`,
  `hamiltonian_constraint_lorentzian`, `momentum_constraint`):
  - `G_{00} = (N² / 2) (-s \hat{R} + K² - K_{ij} K^{ij})`
  - `G_{0, i+1} = N ((\hat{\nabla} · K)_i - ∂_{i+1} K)`
* **Scalar curvature and Einstein–Hilbert density** (`scalarCurvature_eq`,
  `volDensity_mul_scalarCurvature_eq`, `volDensity_mul_scalarCurvature_lorentzian`):
  - `R = \hat{R} - s (K² + K_{ij} K^{ij}) - (2 s / N) ∂_0 K - (2 / N) \hat{\Delta} N`
  - `√|g| R = N √|h| (\hat{R} + s (K² - K_{ij} K^{ij})) - 2 s ∂_0 (√|h| K) - 2 ∑_i ∂_{i+1} (√|h| h^{ij} ∂_{j+1} N)`
* **Gaussian-normal recovery** (`N = 1`): specialization of all equations to `gn.toLapseMetric`.
-/
