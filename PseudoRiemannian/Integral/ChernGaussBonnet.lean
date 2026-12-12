import PseudoRiemannian.Integral.ChernGaussBonnet.LeviCivita4
import PseudoRiemannian.Integral.ChernGaussBonnet.PfaffianAlgebra
import PseudoRiemannian.Integral.ChernGaussBonnet.PfaffianIdentity
import PseudoRiemannian.Integral.ChernGaussBonnet.TransgressionDef
import PseudoRiemannian.Integral.ChernGaussBonnet.TransgressionDiv
import PseudoRiemannian.Integral.ChernGaussBonnet.BoxIdentity
import PseudoRiemannian.Integral.ChernGaussBonnet.LeviCivita3
import PseudoRiemannian.Integral.ChernGaussBonnet.AdaptedCoframe
import PseudoRiemannian.Integral.ChernGaussBonnet.MyersSplit
import PseudoRiemannian.Integral.ChernGaussBonnet.MyersBoundary

/-!
# 4D Chern–Gauss–Bonnet identity on coordinate boxes

This module re-exports the 4-dimensional Chern–Gauss–Bonnet differential identity, its
transgression 3-form, the Myers–Chern boundary density in Gaussian normal coordinates,
and the integrated identity on coordinate boxes `Set.Icc a b ⊆ g.domain`, uniformly for
both Lorentzian (`s = -1`) and Riemannian (`s = +1`) signatures (`s ^ 2 = 1`):

* `MetricField.gaussBonnetDensity`: the 4D Gauss–Bonnet (Euler) scalar
  `𝒢 = R_{αβμν} R^{αβμν} - 4 R_{μν} R^{μν} + R²`.
* `leviCivita4` and `leviCivita3`: totally antisymmetric 4D and 3D Levi-Civita symbols.
* `OrthonormalCoframe.pfaffianDensity` and `pfaffianDensity_eq_det_mul_gaussBonnet`:
  the 4D Pfaffian coordinate density of the Cartan curvature 2-form equals
  `det(e) * 𝒢` (and `√|det g| * 𝒢` when `0 < det(e)`).
* `OrthonormalCoframe.chernTransgression` and `sum_partialDeriv_chernTransgression`:
  the Chern transgression 3-form (represented as a 4-vector density `J^μ`) satisfies
  `∑ μ, ∂_μ J^μ = pfaffianDensity`.
* `GaussianNormalMetric.myersTransgression`, `chernTransgression_zero_eq_myers`, and
  explicit Lorentzian (`s = -1`) and Riemannian (`s = +1`) corollaries.
* `OrthonormalCoframe.integral_chernGaussBonnet_box` and
  `OrthonormalCoframe.integral_volDensity_gaussBonnet_box`:
  the integrated 4D Chern–Gauss–Bonnet identity on coordinate boxes.
-/
