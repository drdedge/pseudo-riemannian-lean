import PseudoRiemannian.Matter.DoubleDualRiemann.General
import PseudoRiemannian.Matter.DoubleDualRiemann.FLRW

/-!
# Double-Dual Riemann Tensor, Covariant Hessian, and FLRW Lapse Contractions

This module re-exports the geometric tensor building blocks for scalar-tensor / Horndeski gravity:

1. `PseudoRiemannian.Matter.DoubleDualRiemann.General`:
   * `MetricField.ricciUpper`, `MetricField.doubleDualRiemann`, and its algebraic symmetries.
   * `MetricField.covDerivTensor40` (`∇_λ T^{μναβ}`) and `MetricField.div_doubleDualRiemann_zero`.
   * `MetricField.hessian` (`∇_ν ∇_β φ`).
2. `PseudoRiemannian.Matter.DoubleDualRiemann.FLRW`:
   * `flrwLapse_einstein_gradPhi_sq`
   * `flrwLapse_doubleDual_gradPhi_hessPhi`
   * `flrwLapse_gaussBonnetDensity`
   * `flrwLapse_vol_gaussBonnetDensity`
-/
