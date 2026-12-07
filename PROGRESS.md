# Progress Log

## Toolchain & Dependencies
- **Lean:** `leanprover/lean4:v4.36.0`
- **Mathlib:** `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Other dependencies:** None

## Conventions (MTW / Wald)
- Coordinate chart: open set $U \subseteq \mathbb{R}^n$, with $\mathbb{R}^n := \text{Fin } n \to \mathbb{R}$.
- Partial derivative: $\partial_\mu f(x) := \text{fderiv } \mathbb{R}\ f\ x\ (\text{Pi.single } \mu\ 1)$.
- Metric field: symmetric, non-degenerate `Matrix (Fin n) (Fin n) ℝ` on `domain : Set (Fin n → ℝ)`.
- Inverse metric: $g^{\mu\nu} = (g^{-1})_{\mu\nu}$.
- Christoffel symbols: $\Gamma^\rho{}_{\mu\nu} = \frac{1}{2} g^{\rho\sigma} (\partial_\mu g_{\nu\sigma} + \partial_\nu g_{\mu\sigma} - \partial_\sigma g_{\mu\nu})$.
- Riemann tensor: $R^\rho{}_{\sigma\mu\nu} = \partial_\mu \Gamma^\rho{}_{\nu\sigma} - \partial_\nu \Gamma^\rho{}_{\mu\sigma} + \Gamma^\rho{}_{\mu\lambda}\Gamma^\lambda{}_{\nu\sigma} - \Gamma^\rho{}_{\nu\lambda}\Gamma^\lambda{}_{\mu\sigma}$.
- Lowered Riemann: $R_{\alpha\sigma\mu\nu} = g_{\alpha\rho} R^\rho{}_{\sigma\mu\nu}$.
- Ricci tensor: $R_{\sigma\nu} = R^\rho{}_{\sigma\rho\nu}$.
- Scalar curvature: $R = g^{\sigma\nu} R_{\sigma\nu}$.
- Einstein tensor: $G_{\mu\nu} = R_{\mu\nu} - \frac{1}{2} R g_{\mu\nu}$.
- Weyl tensor ($n \ge 3$): $C_{\alpha\beta\mu\nu} = R_{\alpha\beta\mu\nu} - \frac{1}{n-2}(g_{\alpha\mu} R_{\beta\nu} - g_{\alpha\nu} R_{\beta\mu} - g_{\beta\mu} R_{\alpha\nu} + g_{\beta\nu} R_{\alpha\mu}) + \frac{R}{(n-1)(n-2)}(g_{\alpha\mu} g_{\beta\nu} - g_{\alpha\nu} g_{\beta\mu})$.
- Kretschmann scalar: $K = R^{\alpha\beta\mu\nu} R_{\alpha\beta\mu\nu}$.

## Phase Status
- [x] **Step 0:** Ecosystem survey & design note approved.
- [ ] **Phase 1:** Core definitions and tensor identities (in progress).
- [ ] **Phase 2 (Milestone 1 subset):** Diagonal metric reductions, Minkowski, FLRW, Schwarzschild.
- [ ] **Phase 3:** Orthonormal frames & Cartan equivalence.
- [ ] **Phase 4:** Hypersurfaces in Gaussian normal coordinates.
- [ ] **Phase 5:** Integral identities on coordinate boxes.

## Module Log
| Module | Status | Compile time | Notes |
|---|---|---|---|
| `PseudoRiemannian.Basic.PartialDeriv` | Proved (0 sorry) | 5.4s | `partialDeriv`, linearity, Leibniz, `ContDiffOn`, Schwarz (`partialDeriv_comm`) |
| `PseudoRiemannian.Basic.MetricField` | Proved (0 sorry) | 7.1s | `MetricField`, `inv`, `contDiffOn_inv`, `partialDeriv_inv` |
| `PseudoRiemannian.Basic.Christoffel` | Proved (0 sorry) | 4.4s | `christoffelLower`, `christoffel`, symmetry, metric compatibility (C¹) |
| `PseudoRiemannian.Basic.CovariantDeriv` | Proved (0 sorry) | 4.2s | `covDerivVector`/`Covector`/`Tensor02`/`Tensor20`/`Tensor13`/`Tensor04`, `divTensor02` |
| `PseudoRiemannian.Basic.Riemann` | Proved (0 sorry) | 20s | `riemann`, `riemannLower`, `riemannUpper`, antisymmetries, pair symmetry (C²) |
| `PseudoRiemannian.Basic.CurvatureDefs` | Proved (0 sorry) | — | `ricci`, `scalarCurvature`, `einstein`, `weyl`, `kretschmann` |

