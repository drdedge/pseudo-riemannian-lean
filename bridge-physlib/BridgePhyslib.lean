import BridgePhyslib.CoordinateMetric
import BridgePhyslib.Friedmann

/-!
# BridgePhyslib

Standalone Lake bridge package connecting `PseudoRiemannian` to `Physlib`
(`leanprover-community/physlib`, pinned at commit `d0fd66544a9d230412656f15c2f90395c37bba67`)
without adding `Physlib` as a dependency of the core `PseudoRiemannian` library.

- `BridgePhyslib.CoordinateMetric`: builds a `PseudoRiemannian.MetricField (d + 1)` from
  `GeneralRelativity.CoordinateMetric d` and proves term-by-term agreement of metric, inverse,
  partial derivatives, Christoffel symbols, Riemann tensor, covariant Riemann tensor, Ricci tensor,
  and Ricci scalar.
- `BridgePhyslib.Friedmann`: proves equivalence between `PseudoRiemannian`'s FLRW Einstein-tensor
  Friedmann theorems (`flrw_friedmann_kappa_iff`, `flrw_friedmann_iff`) and `Physlib`'s
  `FirstOrderFriedmann` / `SecondOrderFriedmann` predicates and `FriedmannSolution`.
-/
