# BridgePhyslib

Optional standalone Lake package bridging [`PseudoRiemannian`](..) to [`Physlib`](https://github.com/leanprover-community/physlib) (pinned at commit `d0fd66544a9d230412656f15c2f90395c37bba67`, Lean `v4.36.0` / Mathlib `fc4f59e5`). Keeping this bridge in its own Lake workspace preserves Mathlib as the sole dependency of the core `PseudoRiemannian` library.

## Modules

- **`BridgePhyslib.CoordinateMetric`** — Constructs a `PseudoRiemannian.MetricField (d + 1)` from `GeneralRelativity.CoordinateMetric d` via `Fin (d + 1) ≃ Fin 1 ⊕ Fin d` and `Lorentz.Vector.valLinearEquiv`, and proves term-by-term agreement of:
  - metric & inverse components (`toMetricField_val`, `toMetricField_inv`),
  - partial derivatives (`partialDeriv_comp_chartEquiv`),
  - Christoffel symbols (`toMetricField_christoffel`),
  - Riemann & lowered Riemann tensors (`toMetricField_riemann`, `toMetricField_riemannLower`),
  - Ricci tensor (`toMetricField_ricci`, `toMetricField_ricci_eq_ricciTensor_comp`), and
  - Ricci scalar (`toMetricField_scalarCurvature`).
- **`BridgePhyslib.Friedmann`** — Bridges `Physlib`'s `Time` derivative `∂ₜ` to `deriv` / `iteratedDeriv 2` and proves equivalence between `PseudoRiemannian`'s FLRW Einstein field equations (`flrw_friedmann_kappa_iff`, `flrw_friedmann_iff`) and `Physlib`'s `FirstOrderFriedmann`, `SecondOrderFriedmann`, and `FriedmannSolution` for general `G`, `c : SpeedOfLight`, and free real curvature `k`.

## Build

```bash
cd bridge-physlib
lake exe cache get   # Mathlib cache
lake build
```
