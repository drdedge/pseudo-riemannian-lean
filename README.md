# PseudoRiemannian

A sorry-free Lean 4 library for pseudo-Riemannian (in particular Lorentzian) geometry in a
coordinate chart, aimed at general relativity.

## Toolchain & Dependencies

- **Lean:** `leanprover/lean4:v4.36.0`
- **Mathlib:** `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Other dependencies:** None

## Sign & Index Conventions (MTW / Wald)

- **Coordinate chart:** Open set $U \subseteq \mathbb{R}^n$, with $\mathbb{R}^n := \text{Fin } n \to \mathbb{R}$.
- **Partial derivative:** $\partial_\mu f(x) := \text{fderiv } \mathbb{R}\ f\ x\ (\text{Pi.single } \mu\ 1)$.
- **Metric field:** `MetricField n`, symmetric and non-degenerate ($\det g(x) \ne 0$) on `domain`, arbitrary signature in Phase 1 and $(-, +, +, +)$ in exact solutions. Regularity `g.IsSmooth k` is stated explicitly per theorem (`C¹` for metric compatibility, `C²` for Riemann symmetries / Ricci symmetry / Weyl trace-freeness, `C³` for second and contracted Bianchi).
- **Inverse metric:** $g^{\mu\nu} = (g^{-1})_{\mu\nu}$.
- **Christoffel symbols:**
  $$\Gamma_{\sigma,\mu\nu} = \frac{1}{2}(\partial_\mu g_{\nu\sigma} + \partial_\nu g_{\mu\sigma} - \partial_\sigma g_{\mu\nu}), \qquad \Gamma^\rho{}_{\mu\nu} = g^{\rho\sigma} \Gamma_{\sigma,\mu\nu}$$
- **Riemann tensor:**
  $$R^\rho{}_{\sigma\mu\nu} = \partial_\mu \Gamma^\rho{}_{\nu\sigma} - \partial_\nu \Gamma^\rho{}_{\mu\sigma} + \Gamma^\rho{}_{\mu\lambda}\Gamma^\lambda{}_{\nu\sigma} - \Gamma^\rho{}_{\nu\lambda}\Gamma^\lambda{}_{\mu\sigma}, \qquad R_{\alpha\sigma\mu\nu} = g_{\alpha\rho} R^\rho{}_{\sigma\mu\nu}$$
- **Ricci tensor, scalar curvature, Einstein tensor:**
  $$R_{\sigma\nu} = R^\rho{}_{\sigma\rho\nu}, \qquad R = g^{\sigma\nu} R_{\sigma\nu}, \qquad G_{\mu\nu} = R_{\mu\nu} - \frac{1}{2} R g_{\mu\nu}$$
- **Weyl tensor** ($n \ge 3$):
  $$C_{\alpha\beta\mu\nu} = R_{\alpha\beta\mu\nu} - \frac{1}{n-2}(g_{\alpha\mu} R_{\beta\nu} - g_{\alpha\nu} R_{\beta\mu} - g_{\beta\mu} R_{\alpha\nu} + g_{\beta\nu} R_{\alpha\mu}) + \frac{R}{(n-1)(n-2)}(g_{\alpha\mu} g_{\beta\nu} - g_{\alpha\nu} g_{\beta\mu})$$
- **Kretschmann scalar:** $K = R^{\alpha\beta\mu\nu} R_{\alpha\beta\mu\nu}$.

## Building & Testing

```bash
lake exe cache get
lake build
lake build PseudoRiemannian.Test.Audit   # integration tests + #print axioms audit
```

Every theorem in Milestone 1 compiles with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero custom axioms**, and **zero `maxHeartbeats` overrides**, depending only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Milestone 1 Theorem Table

| Module | Main Theorems | Regularity |
|---|---|---|
| `Basic.PartialDeriv` | `partialDeriv_add`, `partialDeriv_mul`, `partialDeriv_sum`, `contDiffOn_partialDeriv`, `partialDeriv_comm` (Schwarz) | $C^1$ / $C^2$ |
| `Basic.MetricField` | `inv_symm`, `contDiffOn_det`, `contDiffOn_inv`, `partialDeriv_inv` ($\partial_\lambda g^{\alpha\beta} = -g^{\alpha\mu} \partial_\lambda g_{\mu\nu} g^{\nu\beta}$) | $C^k$ / $C^1$ |
| `Basic.Christoffel` | `christoffel_symm` ($\Gamma^\rho_{\mu\nu} = \Gamma^\rho_{\nu\mu}$), `metric_compatibility` ($\nabla_\lambda g_{\mu\nu} = 0$), `partialDeriv_inv_eq_christoffel` ($\nabla_\lambda g^{\alpha\beta} = 0$), `contDiffOn_christoffel` | pointwise / $C^1$ |
| `Basic.CovariantDeriv` | `covDerivTensor02_metric`, `covDerivTensor20_inv`, `covDerivTensor02_smul_metric` | pointwise / $C^1$ |
| `Basic.Riemann` | `riemann_antisymm_last`, `riemannLower_explicit`, `riemannLower_antisymm_first`, `riemannLower_pair_symm`, `contDiffOn_riemann` | pointwise / $C^2$ |
| `Basic.Bianchi` | `first_bianchi`, `first_bianchi_lower`, `second_bianchi`, `second_bianchi_lower` | pointwise / $C^3$ |
| `Basic.RicciEinstein` | `ricci_symm`, `einstein_symm`, `contDiffOn_ricci`, `contDiffOn_scalarCurvature`, `contDiffOn_einstein`, `contracted_bianchi` ($\nabla^\mu G_{\mu\nu} = 0$) | $C^2$ / $C^3$ |
| `Basic.WeylKretschmann` | `weyl_antisymm_first`, `weyl_antisymm_last`, `weyl_pair_symm`, `weyl_trace_free` ($n \ge 3$), `kretschmann_eq_riemann_sum` | $C^2$ |
| `Basic.Sanity` | `constScale_christoffel`/`riemann`/`ricci`/`scalarCurvature`/`einstein`/`kretschmann`; `prod_christoffel_*`/`riemann_*`/`ricci_*`/`scalarCurvature` | $C^1$ / $C^2$ |
| `Diagonal.Basic` & `Curvature` | `toMetricField_inv`, `christoffel_diag_*`, `riemann_diag_pair`, `scalarCurvature_diag`, `einstein_diag_*`, `kretschmann_diag` | pointwise |
| `Solutions.Minkowski` | `minkowski_christoffel_zero`, `minkowski_riemann_zero`, `minkowski_ricci_zero`, `minkowski_scalarCurvature_zero`, `minkowski_einstein_zero`, `minkowski_kretschmann_zero` | $C^\infty$ |
| `Solutions.FLRW` | All 19 nonzero Christoffel symbols + vanishing, Riemann, `flrw_ricci_00`/`spatial`/`offDiag`, `flrw_scalarCurvature`, `flrw_einstein_*`, `flrw_kretschmann`, `flrw_friedmann_iff` | $C^2$ scale factor |
| `Solutions.Schwarzschild` | Unified exterior & interior chart (`r > 0, r ≠ 2M, sin θ ≠ 0`), all 9 nonzero Christoffel symbols + vanishing, Riemann, `schwarzschild_ricci_zero`, `schwarzschild_scalarCurvature_zero`, `schwarzschild_einstein_zero`, `schwarzschild_kretschmann` ($48M^2/r^6$) | $C^\infty$ |
| `Test.Audit` | Integration tests + `#print axioms` verification for all headline theorems | — |
