# PseudoRiemannian

[![Lean 4 Build & Audit](https://github.com/drdedge/pseudo-riemannian-lean/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/drdedge/pseudo-riemannian-lean/actions/workflows/ci.yml)

A sorry-free Lean 4 library for **pseudo-Riemannian (and in particular Lorentzian) geometry in a coordinate chart**, aimed at general relativity.

> **Why this exists:** Upstream Mathlib currently focuses on positive-definite Riemannian manifolds (`Mathlib/Geometry/Manifold/Riemannian`). This library fills the chart-level gap where physicists actually compute: arbitrary-signature metric fields, Christoffel symbols, curvature tensors, Bianchi identities, exact GR spacetimes, orthonormal frames & Cartan's structure equations, Gaussian normal hypersurfaces & constraints, and integral identities on coordinate boxes (divergence theorem, Einstein–Hilbert + Gibbons–Hawking–York, and 4D Chern–Gauss–Bonnet with the Myers–Chern boundary term).

---

## Quickstart

### Build & verify locally

```bash
git clone https://github.com/drdedge/pseudo-riemannian-lean.git
cd pseudo-riemannian-lean
lake exe cache get                        # download prebuilt Mathlib .oleans
lake build                                # build the entire library
lake build PseudoRiemannian.Test.Audit    # run non-vacuity tests + #print axioms audit
python3 scripts/verify_sympy.py           # independent SymPy cross-check (31 checks)
```

### Use as a Lake dependency

Add to your project's `lakefile.toml` (matching `lean-toolchain` = `leanprover/lean4:v4.36.0`):

```toml
[[require]]
name = "PseudoRiemannian"
git = "https://github.com/drdedge/pseudo-riemannian-lean.git"
rev = "main"
```

Then import what you need in Lean:

```lean
import PseudoRiemannian

open PseudoRiemannian

-- Example: Schwarzschild vacuum & Kretschmann scalar (unified exterior & interior chart)
example (M : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ schwarzschildDomain M) (μ ν : Fin 4) :
    (schwarzschild M).einstein μ ν x = 0 ∧
    (schwarzschild M).kretschmann x = 48 * M ^ 2 / (x 1) ^ 6 :=
  ⟨schwarzschild_einstein_zero hx μ ν, schwarzschild_kretschmann hx⟩
```

---

## Toolchain & Verification Guarantees

- **Lean:** `leanprover/lean4:v4.36.0`
- **Mathlib:** `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **External dependencies:** None (Mathlib only)
- **Soundness & hygiene (enforced in CI on every push/PR):**
  - **0** `sorry`, **0** `admit`, **0** `native_decide`, **0** custom `axiom`, **0** `maxHeartbeats` overrides across all 32 Lean modules (~19,100 lines).
  - **71 headline theorems** audited via `#print axioms` in `PseudoRiemannian/Test/Audit.lean` — every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.
  - **Non-vacuity instantiation tests** in `PseudoRiemannian/Test/Instantiation.lean` construct explicit inhabited domains, coframes, Gaussian normal metrics, and adapted frames (e.g., verifying on de Sitter that `myersTransgression = 8 e^{3Ht} H^3` and $\partial_t(8 e^{3Ht} H^3) = \sqrt{|g|}\,\mathcal{G} = 24 e^{3Ht} H^4$).
  - **Independent SymPy cross-check** (`scripts/verify_sympy.py`) verifies 31 closed-form curvature & CGB identities independently of Lean.

---

## Sign & Index Conventions (MTW / Wald)

- **Coordinate chart:** Open set $U \subseteq \mathbb{R}^n$, with $\mathbb{R}^n := \text{Fin } n \to \mathbb{R}$ (chosen to match Mathlib's `MeasureTheory.Integral.DivergenceTheorem`).
- **Partial derivative:** $\partial_\mu f(x) := \text{fderiv } \mathbb{R}\ f\ x\ (\text{Pi.single } \mu\ 1)$.
- **Metric field:** `MetricField n`, symmetric and non-degenerate ($\det g(x) \ne 0$) on `domain`. Arbitrary signature in Phase 1; signature $(s, +, \dots, +)$ with $s^2 = 1$ in Phases 3–5 ($s = -1$ Lorentzian, $s = +1$ Riemannian); Lorentzian $(-, +, +, +)$ in Phase 2 exact solutions. Regularity `g.IsSmooth k` is stated explicitly per theorem (`C¹`, `C²`, `C³`, or `C^∞`).
- **Inverse metric:** $g^{\mu\nu} = (g^{-1})_{\mu\nu}$.
- **Christoffel symbols:**
  $$\Gamma_{\sigma,\mu\nu} = \frac{1}{2}(\partial_\mu g_{\nu\sigma} + \partial_\nu g_{\mu\sigma} - \partial_\sigma g_{\mu\nu}), \qquad \Gamma^\rho{}_{\mu\nu} = g^{\rho\sigma} \Gamma_{\sigma,\mu\nu}$$
- **Riemann tensor:**
  $$R^\rho{}_{\sigma\mu\nu} = \partial_\mu \Gamma^\rho{}_{\nu\sigma} - \partial_\nu \Gamma^\rho{}_{\mu\sigma} + \Gamma^\rho{}_{\mu\lambda}\Gamma^\lambda{}_{\nu\sigma} - \Gamma^\rho{}_{\nu\lambda}\Gamma^\lambda{}_{\mu\sigma}, \qquad R_{\alpha\sigma\mu\nu} = g_{\alpha\rho} R^\rho{}_{\sigma\mu\nu}$$
- **Ricci tensor, scalar curvature, Einstein tensor:**
  $$R_{\sigma\nu} = R^\rho{}_{\sigma\rho\nu}, \qquad R = g^{\sigma\nu} R_{\sigma\nu}, \qquad G_{\mu\nu} = R_{\mu\nu} - \frac{1}{2} R g_{\mu\nu}$$
- **Weyl tensor** ($n \ge 3$):
  $$C_{\alpha\beta\mu\nu} = R_{\alpha\beta\mu\nu} - \frac{1}{n-2}(g_{\alpha\mu} R_{\beta\nu} - g_{\alpha\nu} R_{\beta\mu} - g_{\beta\mu} R_{\alpha\nu} + g_{\beta\nu} R_{\alpha\mu}) + \frac{R}{(n-1)(n-2)}(g_{\alpha\mu} g_{\beta\nu} - g_{\alpha\nu} g_{\beta\mu})$$
- **Kretschmann scalar & 4D Gauss–Bonnet density:**
  $$K = R^{\alpha\beta\mu\nu} R_{\alpha\beta\mu\nu}, \qquad \mathcal{G} = R^{\alpha\beta\mu\nu} R_{\alpha\beta\mu\nu} - 4 R^{\mu\nu} R_{\mu\nu} + R^2$$
- **Extrinsic curvature** (Gaussian normal coordinates $g_{00} = s, g_{0i} = 0, g_{ij} = h_{ij}$):
  $K_{ij} = \frac{1}{2} \partial_0 h_{ij}$, $K^i{}_j = h^{ik} K_{kj}$, $K = h^{ij} K_{ij}$.

---

## Architecture & Theorem Table

### Phase 1 — Core Definitions & Tensor Identities (dimension $n$, arbitrary signature)
| Module | Main Theorems | Regularity |
|---|---|---|
| `Basic.PartialDeriv` | `partialDeriv_add`, `partialDeriv_mul`, `partialDeriv_sum`, `contDiffOn_partialDeriv`, `partialDeriv_comm` (Schwarz) | $C^1$ / $C^2$ |
| `Basic.MetricField` | `inv_symm`, `contDiffOn_det`, `contDiffOn_inv`, `partialDeriv_inv` | $C^k$ / $C^1$ |
| `Basic.Christoffel` | `christoffel_symm`, `metric_compatibility`, `partialDeriv_inv_eq_christoffel`, `contDiffOn_christoffel` | pointwise / $C^1$ |
| `Basic.CovariantDeriv` | `covDerivTensor02_metric`, `covDerivTensor20_inv`, `covDerivTensor02_smul_metric` | pointwise / $C^1$ |
| `Basic.Riemann` | `riemann_antisymm_last`, `riemannLower_explicit`, `riemannLower_antisymm_first`, `riemannLower_pair_symm`, `contDiffOn_riemann` | pointwise / $C^2$ |
| `Basic.Bianchi` | `first_bianchi`, `first_bianchi_lower`, `second_bianchi`, `second_bianchi_lower` | pointwise / $C^3$ |
| `Basic.RicciEinstein` | `ricci_symm`, `einstein_symm`, `contDiffOn_ricci`/`scalarCurvature`/`einstein`, `contracted_bianchi` ($\nabla^\mu G_{\mu\nu} = 0$) | $C^2$ / $C^3$ |
| `Basic.WeylKretschmann` | `weyl_antisymm_first`/`last`, `weyl_pair_symm`, `weyl_trace_free` ($n \ge 3$), `kretschmann_eq_riemann_sum` | $C^2$ |
| `Basic.Sanity` | `constScale_*` ($g \mapsto c g$, $c \ne 0$); `prod_*` ($g_1 \oplus g_2$, additive scalar curvature) | $C^1$ / $C^2$ |

### Phase 2 — Diagonal Reductions & Exact Solutions
| Module | Main Theorems |
|---|---|
| `Diagonal.Basic` & `Curvature` | `toMetricField_inv`, `christoffel_diag_*`, `riemann_diag_pair`, `scalarCurvature_diag`, `einstein_diag_*`, `kretschmann_diag` |
| `Solutions.Minkowski` | $(n+1)$-dim Minkowski: all curvature tensors and Kretschmann vanish |
| `Solutions.DeSitter` | 4D de Sitter (flat slicing) & anti-de Sitter (Poincaré patch): constant-curvature Riemann, $\Lambda$-vacuum $G_{\mu\nu} + \Lambda g_{\mu\nu} = 0$, $K = 24 H^4$ / $24 / L^4$ |
| `Solutions.FLRW` | 4D FLRW ($k \in \mathbb{R}$, $C^2$ $a(t)$): Christoffel, Riemann, Ricci, scalar, Einstein, Kretschmann, `flrw_friedmann_iff` |
| `Solutions.BianchiKasner` | 4D Bianchi I (general $C^2$ $a_1, a_2, a_3$) + Kasner vacuum ($p_1+p_2+p_3=1, \sum p_i^2=1$) & $K = -16 p_1 p_2 p_3 / t^4$ |
| `Solutions.Schwarzschild` | Unified exterior & interior chart ($r > 0, r \ne 2M, \sin\theta \ne 0$): vacuum $R_{\mu\nu} = G_{\mu\nu} = 0$, $K = 48M^2/r^6$ |
| `Solutions.ReissnerNordstrom` | 4D Reissner–Nordström: $R = 0$, electrovacuum `rn_electrovacuum` ($G_{\mu\nu} = 8\pi T^{\text{EM}}_{\mu\nu}$), $K = 48M^2/r^6 - 96MQ^2/r^7 + 56Q^4/r^8$ |
| `Solutions.KantowskiSachs` | 4D Kantowski–Sachs ($C^2$ $A, B$): curvature, Kretschmann, vacuum ODE equivalence `ks_vacuum_iff` |

### Phase 3 — Orthonormal Frames & Cartan Structure Equations
| Module | Main Theorems |
|---|---|
| `Frame.Coframe` | `OrthonormalCoframe` for signature $(s, +, \dots, +)$ ($s^2 = 1$), dual frame smoothness, `inv_metric_eq`, `partialDeriv_frame` |
| `Frame.Cartan` | `connForm`, `tetrad_postulate`, `cartan_first_structure`, `connForm_metric_compat`, `connForm_unique`, `curvForm` |
| `Frame.Equivalence` | `covDerivVector_comm` (Ricci identity), `curvForm_eq_riemann`, `riemann_eq_curvForm`, `curvFormLower_eq_riemannLower` |

### Phase 4 — Hypersurfaces in Gaussian Normal Coordinates
| Module | Main Theorems |
|---|---|
| `Hypersurface.GaussianNormal` | `GaussianNormalMetric`, `sliceMetric`, `extCurv`, `meanCurv`, full Christoffel decomposition |
| `Hypersurface.GaussCodazzi` | `gauss_equation`, `codazzi_equation`, `riemann_0i0j`, `ricci_00_eq` |
| `Hypersurface.Constraints` | `hamiltonian_constraint`, `momentum_constraint` |
| `Hypersurface.Raychaudhuri` | `shear_trace_eq_zero`, `extCurvNormSq_eq_shear_add_expansion`, `raychaudhuri_equation` |

### Phase 5 — Integral Identities on Coordinate Boxes
| Module | Main Theorems |
|---|---|
| `Integral.VolumeDivergence` | `partialDeriv_det` (Jacobi), `sum_christoffel_eq_div_volDensity` (Voss–Weyl), `volDensity_mul_divVector`, `integral_volDensity_divVector_box` |
| `Integral.EinsteinHilbert` | `scalarCurvature_eq_diracLagrangian_add_div`, `integral_einsteinHilbert_box`, `ehBoundaryVec_zero_of_gaussianNormal` (Gibbons–Hawking–York cancellation) |
| `Integral.ChernGaussBonnet` | `pfaffianDensity_eq_det_mul_gaussBonnet`, `sum_partialDeriv_chernTransgression`, `integral_chernGaussBonnet_box`, `myersTransgression_eq_myers`, `chernTransgression_zero_eq_myers_lorentzian` ($8\sqrt{|h|}(\det K - \hat{G}_{ab} K^{ab})$), `chernTransgression_zero_eq_myers_riemannian` ($8\sqrt{|h|}(\det K + \hat{G}_{ab} K^{ab})$) |

### Testing & Auditing
| Module | Purpose |
|---|---|
| `Test.Instantiation` | Non-vacuity tests with explicit domains, coframes, Gaussian normal metrics, and adapted frames |
| `Test.Audit` | Integration tests + `#print axioms` verification for all 71 headline theorems |
| `scripts/verify_sympy.py` | Independent SymPy cross-check of 31 closed-form curvature & CGB identities |

---

## Out of Scope

Manifolds, atlases, global topology, and Stokes' theorem on abstract manifolds with boundary are intentionally left to upstream Mathlib. All definitions here are aligned with Mathlib's `Fin n → ℝ`, `fderiv`, `ContDiffOn`, `Matrix`, and `MeasureTheory.Integral.DivergenceTheorem` so results can be bridged to manifolds once upstream lands pseudo-Riemannian bundles and manifold integration.

See [PROGRESS.md](PROGRESS.md) for detailed module compile times and development history.
