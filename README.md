# PseudoRiemannian

[![Lean 4 Build & Audit](https://github.com/drdedge/pseudo-riemannian-lean/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/drdedge/pseudo-riemannian-lean/actions/workflows/ci.yml)
[![API Docs](https://img.shields.io/badge/docs-GitHub%20Pages-blue)](https://drdedge.github.io/pseudo-riemannian-lean/)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-green.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-purple)](lean-toolchain)

**Machine-checked general relativity and pseudo-Riemannian geometry in Lean 4 — zero `sorry`, arbitrary signature, ready to compute.**

`PseudoRiemannian` is a self-contained, Apache-2.0 Lean 4 library for **pseudo-Riemannian and Lorentzian differential geometry in a coordinate chart**, built directly on Mathlib (`v4.36.0`). While upstream Mathlib focuses on positive-definite Riemannian manifolds, `PseudoRiemannian` gives physicists and mathematicians the chart-level engine where GR calculations actually happen: metric tensors of any signature, Christoffel symbols, curvature and Bianchi identities, verified exact spacetimes, Cartan orthonormal frames, Gaussian normal hypersurfaces & constraints, and box integral identities — including the **4D Chern–Gauss–Bonnet theorem with the Myers–Chern boundary term**.

---

## Highlights

- **Arbitrary dimension & signature ($n \in \mathbb{N}$, Riemannian or Lorentzian):** Exact differentiability hypotheses ($C^1, C^2, C^3, C^\infty$) on every identity, including 1st/2nd Bianchi, Ricci symmetry, contracted Bianchi ($\nabla^\mu G_{\mu\nu} = 0$), and trace-free Weyl tensor ($n \ge 3$).
- **8 verified exact GR spacetimes:** Minkowski, de Sitter & anti-de Sitter, FLRW (arbitrary curvature $k$ + Friedmann equations equivalence), Bianchi I & Kasner vacuum, Schwarzschild (unified exterior & interior chart, $K = 48M^2/r^6$), Reissner–Nordström (full Maxwell electrovacuum $G_{\mu\nu} = 8\pi T^{\text{EM}}_{\mu\nu}$), and Kantowski–Sachs.
- **Orthonormal frames & Cartan equivalence:** Signature $(s, +, \dots, +)$ with $s^2 = 1$, spin connection 1-forms, Cartan's two structure equations, uniqueness, and the bridge theorem `curvForm_eq_riemann` equating Cartan curvature to coordinate Riemann.
- **Hypersurfaces & 3+1 decomposition:** Gaussian normal coordinates, extrinsic curvature $K_{ij}$, Gauss & Codazzi equations, Hamiltonian & momentum constraints, and the Raychaudhuri equation.
- **Box integral identities:** Jacobi's formula, Voss–Weyl identity, metric divergence theorem on coordinate boxes, Einstein–Hilbert + Gibbons–Hawking–York cancellation, and **4D Chern–Gauss–Bonnet** with the Myers–Chern boundary term $8\sqrt{|h|}(\det K + s\,\hat{G}_{ab} K^{ab})$ ($8\sqrt{|h|}(\det K - \hat{G}_{ab} K^{ab})$ in Lorentzian signature).
- **Audited end-to-end:** **0** `sorry`, **0** `admit`, **0** `native_decide`, **0** custom axioms, **0** `maxHeartbeats` overrides; **71 headline theorems** audited via `#print axioms` to `[propext, Classical.choice, Quot.sound]`; **non-vacuity instantiation tests**; and **31 independent SymPy cross-checks** running in CI.

---

## Quickstart

### Use as a Lake dependency

Add to your project's `lakefile.toml` (with `lean-toolchain` set to `leanprover/lean4:v4.36.0`):

```toml
[[require]]
name = "PseudoRiemannian"
git = "https://github.com/drdedge/pseudo-riemannian-lean.git"
rev = "v0.1.0"
```

Then import and use:

```lean
import PseudoRiemannian

open PseudoRiemannian

-- Schwarzschild vacuum & Kretschmann scalar (unified exterior & interior chart)
example (M : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ schwarzschildDomain M) (μ ν : Fin 4) :
    (schwarzschild M).einstein μ ν x = 0 ∧
    (schwarzschild M).kretschmann x = 48 * M ^ 2 / (x 1) ^ 6 :=
  ⟨schwarzschild_einstein_zero hx μ ν, schwarzschild_kretschmann hx⟩
```

### Build & verify locally

```bash
git clone https://github.com/drdedge/pseudo-riemannian-lean.git
cd pseudo-riemannian-lean
lake exe cache get                        # download prebuilt Mathlib .oleans
lake build                                # build all 30 library modules
lake build PseudoRiemannian.Test.Audit    # non-vacuity tests + 71-theorem #print axioms audit
python3 scripts/verify_sympy.py           # independent SymPy cross-check (31 checks)
```

---

## Documentation & Preprint

- **Auto-generated HTML API Docs:** https://drdedge.github.io/pseudo-riemannian-lean/ *(built with `doc-gen4` on every push to `main`)*
- **arXiv Preprint (LaTeX source):** [paper/pseudo-riemannian-lean.tex](paper/pseudo-riemannian-lean.tex) *(see [paper/README.md](paper/README.md) for compilation instructions)*
- **Development Log & Compile Times:** [PROGRESS.md](PROGRESS.md)

---

## Toolchain & Conventions (MTW / Wald)

- **Lean:** `leanprover/lean4:v4.36.0` | **Mathlib:** `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) | **Other dependencies:** None.
- **Coordinate chart:** Open set $U \subseteq \mathbb{R}^n$, with $\mathbb{R}^n := \text{Fin } n \to \mathbb{R}$ (matching `Mathlib.MeasureTheory.Integral.DivergenceTheorem`).
- **Partial derivative:** $\partial_\mu f(x) := \text{fderiv } \mathbb{R}\ f\ x\ (\text{Pi.single } \mu\ 1)$.
- **Christoffel symbols:**
  $$\Gamma_{\sigma,\mu\nu} = \frac{1}{2}(\partial_\mu g_{\nu\sigma} + \partial_\nu g_{\mu\sigma} - \partial_\sigma g_{\mu\nu}), \qquad \Gamma^\rho{}_{\mu\nu} = g^{\rho\sigma} \Gamma_{\sigma,\mu\nu}$$
- **Riemann, Ricci, scalar, Einstein, Weyl ($n \ge 3$), Kretschmann, Gauss–Bonnet:**
  $$R^\rho{}_{\sigma\mu\nu} = \partial_\mu \Gamma^\rho{}_{\nu\sigma} - \partial_\nu \Gamma^\rho{}_{\mu\sigma} + \Gamma^\rho{}_{\mu\lambda}\Gamma^\lambda{}_{\nu\sigma} - \Gamma^\rho{}_{\nu\lambda}\Gamma^\lambda{}_{\mu\sigma}, \qquad R_{\alpha\sigma\mu\nu} = g_{\alpha\rho} R^\rho{}_{\sigma\mu\nu}$$
  $$R_{\sigma\nu} = R^\rho{}_{\sigma\rho\nu}, \qquad R = g^{\sigma\nu} R_{\sigma\nu}, \qquad G_{\mu\nu} = R_{\mu\nu} - \frac{1}{2} R g_{\mu\nu}$$
  $$K = R^{\alpha\beta\mu\nu} R_{\alpha\beta\mu\nu}, \qquad \mathcal{G} = K - 4 R^{\mu\nu} R_{\mu\nu} + R^2$$
- **Extrinsic curvature** (Gaussian normal coordinates $g_{00} = s, g_{0i} = 0, g_{ij} = h_{ij}$): $K_{ij} = \frac{1}{2} \partial_0 h_{ij}$.

---

## Theorem Table (Phases 1–5)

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
| `Solutions.DeSitter` | 4D de Sitter (flat slicing) & anti-de Sitter (Poincaré patch): constant-curvature Riemann, $\Lambda$-vacuum, $K = 24 H^4$ / $24 / L^4$ |
| `Solutions.FLRW` | 4D FLRW ($k \in \mathbb{R}$, $C^2$ $a(t)$): Christoffel, Riemann, Ricci, scalar, Einstein, Kretschmann, `flrw_friedmann_iff` |
| `Solutions.BianchiKasner` | 4D Bianchi I (general $C^2$ $a_1, a_2, a_3$) + Kasner vacuum & $K = -16 p_1 p_2 p_3 / t^4$ |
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
| `Integral.EinsteinHilbert` | `scalarCurvature_eq_diracLagrangian_add_div`, `integral_einsteinHilbert_box`, `ehBoundaryVec_zero_of_gaussianNormal` (Gibbons–Hawking–York) |
| `Integral.ChernGaussBonnet` | `pfaffianDensity_eq_det_mul_gaussBonnet`, `sum_partialDeriv_chernTransgression`, `integral_chernGaussBonnet_box`, `myersTransgression_eq_myers`, `chernTransgression_zero_eq_myers_lorentzian` ($8\sqrt{|h|}(\det K - \hat{G}_{ab} K^{ab})$), `chernTransgression_zero_eq_myers_riemannian` ($8\sqrt{|h|}(\det K + \hat{G}_{ab} K^{ab})$) |

### Testing & Auditing
| Module | Purpose |
|---|---|
| `Test.Instantiation` | Non-vacuity tests with explicit domains, coframes, Gaussian normal metrics, and adapted frames |
| `Test.Audit` | Integration tests + `#print axioms` verification for all 71 headline theorems |
| `scripts/verify_sympy.py` | Independent SymPy cross-check of 31 closed-form curvature & CGB identities |

---

## Citation

If you use `PseudoRiemannian` in research or formalization work, please cite:

```bibtex
@software{pseudoriemannian_lean_2026,
  title   = {PseudoRiemannian: A Sorry-Free Lean 4 Library for Chart-Level Pseudo-Riemannian Geometry and General Relativity},
  year    = {2026},
  url     = {https://github.com/drdedge/pseudo-riemannian-lean},
  version = {0.1.0}
}
```

## License

Licensed under the [Apache License, Version 2.0](LICENSE) — the same license as Lean 4, Mathlib, and Physlib, enabling direct reuse and upstreaming.
