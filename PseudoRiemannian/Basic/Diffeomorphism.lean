import PseudoRiemannian.Basic.Diffeomorphism.Basic
import PseudoRiemannian.Basic.Diffeomorphism.Curvature

/-!
# Diffeomorphism invariance and tensoriality of curvature

This file defines the Jacobian matrix `jacobian Φ x` of a map `Φ : (Fin n → ℝ) → (Fin n → ℝ)`,
proves the multivariable chain rule (`partialDeriv_comp`) and symmetry of second derivatives
(`partialDeriv_jacobian_comm`), defines the pullback metric `MetricField.pullback`, and proves:

* Pullback metric components, inverse, and smoothness (`pullback_val`, `pullback_inv`,
  `pullback_isSmooth`),
* Christoffel symbol transformation law (`pullback_christoffel`),
* Tensoriality of the `(1, 3)` and `(0, 4)` Riemann tensors (`pullback_riemann`,
  `pullback_riemannLower`),
* Tensoriality of the Ricci and Einstein tensors (`pullback_ricci`, `pullback_einstein`),
* Diffeomorphism invariance of scalar curvature (`pullback_scalarCurvature`).
-/
