# PseudoRiemannian

A sorry-free Lean 4 library for pseudo-Riemannian (in particular Lorentzian) geometry in a
coordinate chart, aimed at general relativity.

## Toolchain & Dependencies

- **Lean:** `leanprover/lean4:v4.36.0`
- **Mathlib:** `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Other dependencies:** None

## Sign & Index Conventions (MTW / Wald)

- **Chart:** Open set $U \subseteq \mathbb{R}^n$, with $\mathbb{R}^n := \text{Fin } n \to \mathbb{R}$.
- **Partial derivative:** $\partial_\mu f(x) := \text{fderiv } \mathbb{R}\ f\ x\ (\text{Pi.single } \mu\ 1)$.
- **Metric field:** `MetricField n`, symmetric and non-degenerate (`det ≠ 0`) on `domain`, arbitrary signature in Phase 1 and $(-, +, +, +)$ by default in exact solutions.
- **Christoffel symbols:**
  $$\Gamma^\rho{}_{\mu\nu} = \frac{1}{2} g^{\rho\sigma} (\partial_\mu g_{\nu\sigma} + \partial_\nu g_{\mu\sigma} - \partial_\sigma g_{\mu\nu})$$
- **Riemann tensor:**
  $$R^\rho{}_{\sigma\mu\nu} = \partial_\mu \Gamma^\rho{}_{\nu\sigma} - \partial_\nu \Gamma^\rho{}_{\mu\sigma} + \Gamma^\rho{}_{\mu\lambda}\Gamma^\lambda{}_{\nu\sigma} - \Gamma^\rho{}_{\nu\lambda}\Gamma^\lambda{}_{\mu\sigma}, \qquad R_{\alpha\sigma\mu\nu} = g_{\alpha\rho} R^\rho{}_{\sigma\mu\nu}$$
- **Ricci tensor, scalar curvature, Einstein tensor:**
  $$R_{\sigma\nu} = R^\rho{}_{\sigma\rho\nu}, \qquad R = g^{\sigma\nu} R_{\sigma\nu}, \qquad G_{\mu\nu} = R_{\mu\nu} - \frac{1}{2} R g_{\mu\nu}$$
- **Weyl tensor** ($n \ge 3$):
  $$C_{\alpha\beta\mu\nu} = R_{\alpha\beta\mu\nu} - \frac{1}{n-2}(g_{\alpha\mu} R_{\beta\nu} - g_{\alpha\nu} R_{\beta\mu} - g_{\beta\mu} R_{\alpha\nu} + g_{\beta\nu} R_{\alpha\mu}) + \frac{R}{(n-1)(n-2)}(g_{\alpha\mu} g_{\beta\nu} - g_{\alpha\nu} g_{\beta\mu})$$
- **Kretschmann scalar:** $K = R^{\alpha\beta\mu\nu} R_{\alpha\beta\mu\nu}$.

## Building

```bash
lake exe cache get
lake build
```

## Theorem Table

*(Populated as Milestone 1 modules are completed and verified.)*
