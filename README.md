# PseudoRiemannian

[![Lean 4 Build & Audit](https://github.com/drdedge/pseudo-riemannian-lean/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/drdedge/pseudo-riemannian-lean/actions/workflows/ci.yml)
[![API Docs](https://img.shields.io/badge/docs-GitHub%20Pages-blue)](https://drdedge.github.io/pseudo-riemannian-lean/)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-green.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-purple)](lean-toolchain)

**Machine-checked general relativity and pseudo-Riemannian geometry in Lean 4.**

`PseudoRiemannian` is an Apache-2.0 library for differential geometry on open coordinate domains and on manifolds, built on Mathlib (`v4.36.0`). Coordinate metrics can have any signature. For Riemannian and mostly-plus Lorentzian coframes, you can certify a proposed spin connection and use the resulting curvature to prove coordinate identities. The [Kerr](PseudoRiemannian/Solutions/Kerr.lean) and [Bianchi IX](PseudoRiemannian/Solutions/BianchiIX.lean) proofs illustrate this method.

### Penrose’s singularity theorem

Start with `import PseudoRiemannian.Penrose`. The [assumption ledger](docs/PENROSE_EQUIVALENCE.md) explains the scope of the result.

On a connected, Hausdorff, second-countable smooth **four-manifold without boundary** with a **C⁴ Lorentzian metric** and continuous time orientation, assume null Ricci convergence and a noncompact Cauchy set. The set meets each inextendible future piecewise C¹ timelike curve exactly once. If a nonempty compact boundaryless **C³ embedded spacelike two-surface** has both future null expansions strictly negative, then the spacetime is future null incomplete.

The [quantitative theorem](PseudoRiemannian/Matter/EnergyConditions/PenroseClassical.lean) preserves the initial null normal and gives the affine bound $0<T\le 2/|\theta|$. Its [normalized versions](PseudoRiemannian/Matter/EnergyConditions/ClassicalNormalizedTheorem.lean) fix the initial scale by g(u,W) = −1. The [initial value corollaries](PseudoRiemannian/Matter/EnergyConditions/ClassicalCompleteness.lean) rule out a global solution for some future null initial data.

The direct and optical estimates give **two proofs of focusing over a shared global argument**. The [dependency count](PseudoRiemannian/Test/PenroseRoutes.lean) finds 1,716 common declarations, about 93% of the direct proof and 88% of the optical proof. The [global construction](docs/PENROSE_INTRINSIC.md) derives causal antisymmetry and compact diamonds and supplies the flow, temporary Fermi charts and local normal fields. The [legacy guide](docs/PENROSE_LEGACY.md) identifies earlier conditional statements excluded by the audit.

[Flat spacetime](PseudoRiemannian/Examples/PenroseMinkowski.lean) realizes the ambient assumptions and is future null complete. Both estimates therefore exclude compact trapped surfaces there. The [round two-sphere](PseudoRiemannian/Examples/PenroseSphere.lean) realizes every input except strict trapping, with explicit normalized future null normals. A [local calculation](PseudoRiemannian/Examples/PenroseSphereExpansion.lean) gives the outward expansion +2 and the inward expansion −2 at every point. The [Milne example](docs/PENROSE_GEOMETRY.md) exercises the split comparison layer.

[**Kruskal spacetime**](PseudoRiemannian/Examples/KruskalWitness.lean) realizes all the hypotheses together. With $2m=1$, the slice $T=0$ is noncompact and Cauchy, the metric is Ricci flat and the sphere $T=1/2,\ X=0$ is trapped. For the scale $g(u,\partial_T)=-1$, both expansions equal $-1/(2r_0)$, where $r_0$ is the sphere's areal radius. The [quantitative applications](PseudoRiemannian/Examples/KruskalBound.lean) give a null normal with a nonextendible affine geodesic and endpoint $0<\lambda\le 4r_0$. See the [model checks](docs/PENROSE_EQUIVALENCE.md#kruskal-spacetime) for the normalization and proof dependencies.

[**Contracting dust FLRW**](PseudoRiemannian/Examples/FLRWWitness.lean) realizes the same hypotheses with **strict** null convergence on nonzero null vectors. The model uses $a(t)=(-t)^{2/3}$ on $t<0$. On the radius-two sphere at $t=-1$, the normalized expansions are $-1/3$ outward and $-7/3$ inward. An [independent geodesic calculation](PseudoRiemannian/Examples/FLRWLifetime.lean) gives the exact affine lifetime $3/5$ in both directions for $g(k,\partial_t)=-1$ initially. See the [dust identity](PseudoRiemannian/Examples/FLRWDust.lean) and [direction-dependent bounds](docs/PENROSE_EQUIVALENCE.md#contracting-dust-flrw).

Smooth orthogonal splitting from global hyperbolicity and the global Hawking and Hawking–Penrose theorems remain open.

### Other extensions since v0.5.0

- [Kerr specification](PseudoRiemannian/Solutions/KerrSpecification.lean) proves the full Boyer–Lindquist matrix and determinant. The zero-spin limit agrees with Schwarzschild on their exact common domain, including the connection and Riemann tensor.
- [Kerr invariants](PseudoRiemannian/Solutions/KerrInvariants.lean) proves that the squared sum of the Kretschmann and dual contractions diverges as Σ tends to zero in the chart for fixed nonzero mass. [The dual and cancellation path](PseudoRiemannian/Solutions/KerrDual.lean) checks the epsilon convention and gives an explicit approach with zero Kretschmann scalar.
- [Mathlib connection comparison](docs/MATHLIB_BRIDGE.md) proves local agreement for positive-definite C¹ metrics, including covariant derivatives of differentiable vector fields.
- [Ingoing Kerr–Schild coordinates](PseudoRiemannian/Solutions/KerrSchildVacuum.lean) extend the vacuum and Kretschmann identities across the horizons, including the region between the roots of Δ.
- [Full-shift ADM evolution](PseudoRiemannian/Hypersurface/ADMEvolutionEinstein.lean) establishes both directions of the pointwise equivalence with Einstein's equations for a symmetric source in 3+1 dimensions.

The `v0.6.0` selected audit covers 1,791 declarations. The two independent symbolic checks cover 113 identities and test cases in `verify_sympy.py` and 32 in `verify_adm.py`. See the [proof guide](docs/HORIZONS_ADM_PENROSE.md) for hypotheses, limitations and verification commands. The [build commands](#build--verify-locally) below check out this release.

---

## Highlights

- **Coordinate metrics of arbitrary dimension and signature.** Theorems state sufficient differentiability hypotheses ($C^1, C^2, C^3, C^\infty$) for identities including 1st/2nd Bianchi, Ricci symmetry, contracted Bianchi ($\nabla^\mu G_{\mu\nu} = 0$), trace-free Weyl tensor ($n \ge 3$), double-dual Riemann tensor ($\nabla_\mu P^{\mu\nu\alpha\beta} = 0$), $C^3$ diffeomorphism invariance, multi-chart `MetricAtlas` overlap invariants (`Basic/Atlas.lean`), and partition-of-unity integrals over a finite family of charts with declared transitions (`Integral/AtlasIntegral.lean`; no covering condition, so not yet a manifold integral).
- **12 spacetime models and metric families:** Minkowski, de Sitter & anti-de Sitter, FLRW (arbitrary curvature $k$, positive lapse $N(t)$, free-coupling & multi-fluid Friedmann equivalences), Bianchi I & Kasner vacuum, Bianchi IX ($\mathrm{SU}(2)$ via Cartan structure equations; curvature and Hamiltonian constraint only), Schwarzschild ($r \neq 2M$, $K = 48M^2/r^6$, plus interior $0 < r < 2M$ transverse radial null fields with $g(k_+, k_-) < 0$ and $\theta_\pm = -2/r < 0$), Schwarzschild–de Sitter (Kottler), Reissner–Nordström ($G_{\mu\nu} = 8\pi T^{\text{EM}}_{\mu\nu}$ for the prescribed field; Maxwell's equations not formalized), Kantowski–Sachs (vacuum, dust, fluid, first integrals), **4D Kerr** (Boyer–Lindquist via Carter orthonormal tetrad, kernel-checked Boyer–Lindquist components incl. $g_{t\phi} = -2Mar\sin^2\theta/\Sigma$, vacuum & exact Kretschmann scalar), and **4D pp-wave (Brinkmann) & plus-polarized gravitational plane wave** (vacuum $\iff \Delta_\perp H = 0$, $R = K = \mathcal{G} = 0$, non-flat `planeWave_riemann_nonzero`).
- **Orthonormal frames & Cartan equivalence:** Signature $(s, +, \dots, +)$ with $s^2 = 1$, spin connection 1-forms, Cartan's two structure equations, uniqueness, and the bridge theorem `curvForm_eq_riemann` equating Cartan curvature to coordinate Riemann.
- **Full ADM hypersurfaces, causal cones, focusing & congruence breakdown:** Gaussian normal, general lapse, embedded level sets, and **full non-zero-shift ADM** (`ADMMetric`: exact block inverse, Schur-complement $\sqrt{|g|} = N\sqrt{|h|}$, $K_{ij} = \frac{1}{2N}(\partial_0 h_{ij} - \mathcal{L}_{\vec N} h_{ij})$, full Gauss, Codazzi, Hamiltonian, and momentum constraints in `ADMCurvature.lean`); general $C^2$ congruence Raychaudhuri equation; affine geodesics & Killing conserved quantities; perfect fluid & scalar stress tensors; NEC/WEC/SEC/DEC, timelike (SEC) & null (NEC) Raychaudhuri focusing, finite-parameter Riccati caustic blow-up, Lorentzian causal cones, **chart-level congruence-breakdown (focusing-to-caustic) theorems** under SEC with $\Lambda = 0$ and under NEC with any $\Lambda$ (named `timelike_congruence_breakdown_*` / `null_pair_congruence_breakdown_*`; the old `hawking_*`/`penrose_*` names are kept as deprecated aliases; these are the local half of the Hawking–Penrose argument, not the global singularity theorems, and `IsTrappedNullPair` is separate from the new embedded `Penrose.Surface`), with direct Schwarzschild-interior and contracting FLRW computations and instances of both breakdown theorems on FLRW and the Schwarzschild interior (`FocusingInstances.lean`; there the bound equals the time to leave the chart); and bang-to-crunch ODEs.
- **Box/atlas integrals & full-shift first variations:** Jacobi's formula, Voss–Weyl identity, box divergence & partition-of-unity integrals over declared chart overlaps (`AtlasIntegral.lean`), Palatini first variation, **full non-zero-shift ADM Palatini/GHY/4D York ($\frac{1}{3}$ GHY) face variations** (`ADMVariation.lean`), minisuperspace lapse derivatives, and the **local 4D Chern–Gauss–Bonnet transgression identity on coordinate boxes** with the Myers boundary term $8\sqrt{|h|}(\det K + s\,\hat{G}_{ab} K^{ab})$ plus periodic side-flux cancellation.
- **Verification at `v0.5.0`.** The 104 core modules (55,975 lines) contain no `sorry`, `admit`, `native_decide`, custom axioms or `maxHeartbeats` overrides. Only the separate [benchmark](docs/BENCHMARK.md) raises the heartbeat limit. CI checked **428 selected core declarations (425 theorems and 3 definitions) and 10 bridge theorems** via `#print axioms` against the allowed list `[propext, Classical.choice, Quot.sound]`. `Test/FullAudit.lean` checked all 5,252 constants in the imported modules, including auxiliaries. The toolchain's `leanchecker` replayed the 96 leaf modules. Additional checks covered concrete examples, agreement with PhysLib and 85 independent SymPy assertions.

---

## Quickstart

### Use as a Lake dependency

Add to your project's `lakefile.toml` (with `lean-toolchain` set to `leanprover/lean4:v4.36.0`):

```toml
[[require]]
name = "PseudoRiemannian"
git = "https://github.com/drdedge/pseudo-riemannian-lean.git"
rev = "v0.6.0"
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

These Bash commands reproduce the `v0.6.0` release with Git, elan and Python 3.12. For the latest default branch, omit `git switch --detach v0.6.0`.

```bash
git clone https://github.com/drdedge/pseudo-riemannian-lean.git
cd pseudo-riemannian-lean
git switch --detach v0.6.0
python3 -m venv .lake/python
source .lake/python/bin/activate
python3 -m pip install sympy==1.14.0 mpmath==1.3.0
lake exe cache get                        # download prebuilt Mathlib .oleans
lake build                                # build all library modules
lake build PseudoRiemannian.Test.Instantiation  # non-vacuity tests
lake build PseudoRiemannian.Test.Audit    # selected declarations via #print axioms
lake build PseudoRiemannian.Test.FullAudit  # axiom audit of every constant of every module
python3 scripts/kernel_replay.py --jobs 3  # leanchecker kernel replay, one module per process
python3 scripts/verify_sympy.py           # independent SymPy cross-check
python3 scripts/verify_adm.py             # independent full-shift ADM check
python3 scripts/paper_numbers.py          # regenerate size / audit counts
```

---

## Documentation & Preprint

- **Auto-generated HTML API Docs:** https://drdedge.github.io/pseudo-riemannian-lean/ *(built with `doc-gen4` on every push to `main`)*
- **arXiv Preprint (LaTeX source):** [paper/pseudo-riemannian-lean.tex](paper/pseudo-riemannian-lean.tex) *(see [paper/README.md](paper/README.md) for compilation instructions)*
- **Reviewer's index of headline results:** [PseudoRiemannian/MainResults.lean](PseudoRiemannian/MainResults.lean) *(each `main_*` theorem restates a headline result and is proved by the library theorem it cites)*
- **Tutorial: adding your own metric:** [docs/TUTORIAL.md](docs/TUTORIAL.md) *(worked example: Schwarzschild in ingoing Eddington–Finkelstein coordinates, [PseudoRiemannian/Examples/AddYourOwnMetric.lean](PseudoRiemannian/Examples/AddYourOwnMetric.lean); included in the default build)*
- **Design notes:** [docs/BENCHMARK.md](docs/BENCHMARK.md) (Kerr frame route vs coordinate route timing experiment), [docs/MATHLIB_BRIDGE.md](docs/MATHLIB_BRIDGE.md) (proof of agreement with Mathlib's Levi-Civita connection)
- **Development Log & Compile Times:** [PROGRESS.md](PROGRESS.md)
- **Roadmap & Open Problems:** [TODO.md](TODO.md)
- **Lean 4.33.1 Compatibility Notes:** [COMPAT_4_33_1.md](COMPAT_4_33_1.md)

---

## Toolchain & Conventions (MTW / Wald)

- **Lean:** `leanprover/lean4:v4.36.0` | **Mathlib:** `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) | **Other dependencies:** None (the optional PhysLib bridge lives in its own Lake package under `bridge-physlib/`).
- **Coordinate chart:** Open set $U \subseteq \mathbb{R}^n$, with $\mathbb{R}^n := \text{Fin } n \to \mathbb{R}$ (matching `Mathlib.MeasureTheory.Integral.DivergenceTheorem`).
- **Partial derivative:** $\partial_\mu f(x) := \text{fderiv } \mathbb{R}\ f\ x\ (\text{Pi.single } \mu\ 1)$.
- **Christoffel symbols:**
  $$\Gamma_{\sigma,\mu\nu} = \frac{1}{2}(\partial_\mu g_{\nu\sigma} + \partial_\nu g_{\mu\sigma} - \partial_\sigma g_{\mu\nu}), \qquad \Gamma^\rho{}_{\mu\nu} = g^{\rho\sigma} \Gamma_{\sigma,\mu\nu}$$
- **Riemann, Ricci, scalar, Einstein, Weyl ($n \ge 3$), Kretschmann, Gauss–Bonnet:**
  $$R^\rho{}_{\sigma\mu\nu} = \partial_\mu \Gamma^\rho{}_{\nu\sigma} - \partial_\nu \Gamma^\rho{}_{\mu\sigma} + \Gamma^\rho{}_{\mu\lambda}\Gamma^\lambda{}_{\nu\sigma} - \Gamma^\rho{}_{\nu\lambda}\Gamma^\lambda{}_{\mu\sigma}, \qquad R_{\alpha\sigma\mu\nu} = g_{\alpha\rho} R^\rho{}_{\sigma\mu\nu}$$
  $$R_{\sigma\nu} = R^\rho{}_{\sigma\rho\nu}, \qquad R = g^{\sigma\nu} R_{\sigma\nu}, \qquad G_{\mu\nu} = R_{\mu\nu} - \frac{1}{2} R g_{\mu\nu}$$
  $$K = R^{\alpha\beta\mu\nu} R_{\alpha\beta\mu\nu}, \qquad \mathcal{G} = K - 4 R^{\mu\nu} R_{\mu\nu} + R^2$$
- **Extrinsic curvature** (ADM with lapse $N$ and shift $N^i$): $K_{ij} = \frac{1}{2N}(\partial_0 h_{ij} - \mathcal{L}_{\vec N} h_{ij})$ (reducing to $\frac{1}{2N}\partial_0 h_{ij}$ at $N^i = 0$ and $\frac{1}{2}\partial_0 h_{ij}$ in Gaussian normal coordinates).

---

## Theorem Overview

### Core & Tensor Identities (`Basic/`, `Diagonal/`, `Frame/`)
| Area | Modules & Main Theorems |
|---|---|
| Core curvature | `PartialDeriv`, `MetricField`, `Christoffel`, `CovariantDeriv`, `Riemann`, `Bianchi` (1st & 2nd), `RicciEinstein` ($\nabla^\mu G_{\mu\nu} = 0$), `WeylKretschmann`, `Sanity` |
| Diffeomorphisms, atlases & geodesics | `Diffeomorphism` ($C^3$ pullback tensoriality & scalar invariance), `Atlas` (`ChartTransition`, `MetricAtlas` overlap invariants & `einstein_field_eq_iff`), `Geodesic` (affine norm conservation, Killing conserved quantities, FLRW comoving, Schwarzschild radial energy & circular orbits) |
| Orthonormal frames | `Frame.Coframe`, `Frame.Cartan` (spin connection, Cartan's two structure equations, uniqueness), `Frame.Equivalence` (`curvForm_eq_riemann`), `Frame.BianchiClassA` |

### Exact Solutions (`Solutions/`)
| Module | Main Theorems |
|---|---|
| `Minkowski`, `DeSitter` | $(n+1)$-dim Minkowski; 4D dS & AdS ($\Lambda$-vacuum, $K = 24H^4, 24/L^4$) |
| `FLRW`, `TimeFunctions` | 4D FLRW ($k \in \mathbb{R}$, $C^2$ $a(t)$), free-coupling `flrw_friedmann_kappa_iff`, 1D time-function bridges |
| `BianchiKasner`, `BianchiIX` | 4D Bianchi I, Kasner vacuum ($K = -16p_1p_2p_3/t^4$), Bianchi IX ($\mathrm{SU}(2)$ coframe & closed FLRW limit) |
| `StaticSpherical`, `Schwarzschild`, `SchwarzschildDeSitter`, `ReissnerNordstrom` | General 4D static spherically symmetric template ($ds^2 = -f(r)\,dt^2 + f(r)^{-1}\,dr^2 + r^2 d\Omega^2$), unified exterior/interior Schwarzschild, Schwarzschild–de Sitter ($G + \Lambda g = 0$, $K = \mathcal{G} = 48M^2/r^6 + \frac{8}{3}\Lambda^2$), Reissner–Nordström electrovacuum |
| `KantowskiSachs`, `GaussBonnetSolutions`, `Geodesics` | Kantowski–Sachs curvature & vacuum/fluid/dust equivalences; closed-form 4D Gauss–Bonnet densities for all standard solutions; FLRW comoving & Schwarzschild radial/circular geodesics |
| `MathlibBridge`, `MathlibBridgeMetric`, `MathlibBridgeLocal` | Levi-Civita coefficients and vector derivatives for positive-definite metrics |
| `KerrSpecification`, `KerrInvariants`, `KerrDual` | Matrix comparison, Schwarzschild limit, dual contraction, divergence and cancellation |
| `KerrTetrad`, `Kerr` | 4D Kerr in Boyer–Lindquist coordinates via Carter orthonormal tetrad: `Ric = 0`, `R = 0`, `G = 0`, exact Kretschmann scalar |
| `PPWave` | 4D pp-wave in Brinkmann coordinates ($ds^2 = H(u,x,y)\,du^2 + 2\,du\,dv + dx^2 + dy^2$) & plus-polarized gravitational plane wave: $R_{00} = -\frac{1}{2}\Delta_\perp H$, $R = K = \mathcal{G} = 0$, vacuum $\iff \Delta_\perp H = 0$, non-flat `planeWave_riemann_nonzero` ($R^1{}_{202} = -A(u) \ne 0$) |

### Hypersurfaces, Variations, Matter & Analysis (`Hypersurface/`, `Integral/`, `Matter/`, `Analysis/`)
| Area | Modules & Main Theorems |
|---|---|
| Hypersurfaces & congruences | `GaussianNormal`, `GaussCodazzi`, `Constraints`, `Raychaudhuri`, `Lapse`/`LapseCurvature`/`LapseCosmology`, `ADM`/`ADMCurvature` (full non-zero-shift `ADMMetric`, block inverse, Schur-complement $\sqrt{|g|} = N\sqrt{|h|}$, full ADM Gauss, Codazzi, Hamiltonian, and momentum constraints), `CongruenceKinematics`, `GeneralRaychaudhuri`, `LevelSet`, `ChartTransport` |
| Integrals & variations | `VolumeDivergence`, `AtlasIntegral` (chart-invariant EH/Kretschmann/GB integrals, partition-of-unity independence, zero sum of box divergence integrals under facewise zero flux), `EinsteinHilbert`, `ParamCalculus`, `PalatiniVariation`, `FirstVariation`, `ADMVariation` (full non-zero-shift ADM Palatini/GHY/4D York $\frac{1}{3}$ GHY face variations), `Minisuperspace`, `ChernGaussBonnet/` (10 submodules + `MyersCosmology`) |
| Matter, focusing & singularities | `StressEnergy`, `CosmologyMatter`, `KantowskiSachsMatter`, `DoubleDualRiemann`, `ScalarTensorFLRW`, `EnergyConditions/` (`Basic`, `Focusing`, `NullFocusing`, `Caustic`, `CausalStructure`, `Singularity` chart-level timelike (SEC) and null-pair (NEC) congruence breakdown with caustic bounds, `SingularityWitnesses` Schwarzschild-interior transverse null pair & contracting-FLRW caustic bound, `FocusingInstances` all hypotheses of domain-guarded breakdown theorems discharged on FLRW with a perfect fluid, coasting FLRW, and the Schwarzschild interior, with explicit integral curves) |
| Whole histories (ODE) | `Analysis.BangToCrunch` ($C^2$ bang-to-crunch existence & change-of-variables), `Analysis.EndpointLimits` (dust/radiation & kinetic-scalar limits of $a^2\dot{a}$) |

### Testing & Auditing
| Module | Purpose |
|---|---|
| `Test.Instantiation` | Non-vacuity tests with explicit domains, coframes, ADM metrics, chart transitions, Schwarzschild-interior transverse null pairs, geodesics, focusing/caustics, and solutions |
| `Test.Audit` | Integration tests + `#print axioms` verification for the selected core declarations (including every `main_*` theorem of `MainResults.lean` and the tutorial example) |
| `Test.FullAudit` | Axiom audit of *every* constant (including private and auxiliary declarations) of every imported `PseudoRiemannian` module, via `collectAxioms` and an independent dependency-closure walk; fails on any unresolved name |
| `scripts/kernel_replay.py` | Kernel replay of every leaf module with the toolchain's `leanchecker`, one module per process (import-only umbrella modules are checked to contain no declarations and skipped) |
| `bridge-physlib/BridgePhyslib/Audit.lean` | Concrete output-agreement witnesses (4D Minkowski, curved 4D de Sitter, de Sitter FLRW) + `#print axioms` audit of 10 bridge theorems |
| `scripts/verify_adm.py` | Full-shift ADM evolution, constraints and source terms |
| `scripts/verify_sympy.py` | Independent symbolic checks including the diagonal-metric Ricci-norm regression, the Kerr metric and curvature checks, and the $\mathrm{SU}(2)$ Maurer--Cartan equations |

---

## Related Work

### Relation to PhysLib (`leanprover-community/physlib`)

[PhysLib](https://github.com/leanprover-community/physlib) (Apache-2.0; compared at commit `d0fd6654`, Lean 4.36.0 / Mathlib `fc4f59e5`) touches this library in two places:

1. **Chart-level curvature (`PhyslibAlpha/Relativity/General/CoordinateMetric/`):**
   In PhysLib's lightly reviewed alpha tier (`Basic`, `Christoffel`, `Riemann`, `CovariantRiemann`, `Ricci`, `RicciScalar`, `ToRiemannTensor`), the index conventions and formulas for $\Gamma^\rho{}_{\mu\nu}$, $R^\rho{}_{\sigma\mu\nu}$, $R_{\sigma\nu}$, and $R$ match `PseudoRiemannian/Basic/` term by term. The representations differ: `CoordinateMetric d` is fixed to $1+d$ dimensions on `SpaceTime d` (index type `Fin 1 ⊕ Fin d`), carries both `g` and `ginv` as data with a `domain` set (no openness, determinant, or signature requirement in the structure), and places smoothness hypotheses on theorems; its `RiemannTensor` packages algebraic symmetries as fields. At `d0fd6654`, merged `PhyslibAlpha` does not include the second or contracted Bianchi identity, tensor covariant derivatives, Weyl tensor, Einstein tensor, Kretschmann scalar, diagonal-metric reductions, curved exact spacetimes (only Minkowski, constant metrics, and a Schwarzschild junction without curvature), orthonormal frames, hypersurfaces, or box integrals.
2. **Friedmann equations (`Physlib/Cosmology/FLRW/`):**
   In PhysLib's core tier, `FirstOrderFriedmann` and `SecondOrderFriedmann` are stated as algebraic/ODE predicates on functions of `Time`, without an underlying metric, connection, or Einstein tensor, alongside Hubble/density parameters, continuity, `CosmicFluid` energy conditions, and named analytic solutions.

Because the core of `PseudoRiemannian` targets arbitrary dimension $n$, maintains Mathlib as its sole dependency, and covers the full geometric stack (frames, hypersurfaces, variations, matter, 12 exact spacetimes, and 4D Chern–Gauss–Bonnet), the two libraries are complementary. An optional standalone Lake bridge package under [`bridge-physlib/`](bridge-physlib/) (verified in CI via [`.github/workflows/bridge-physlib.yml`](.github/workflows/bridge-physlib.yml)) pins PhysLib at `d0fd6654` without adding PhysLib to the core library's dependencies, proving:
- term-by-term agreement of Christoffel, Riemann, lowered Riemann, Ricci, and Ricci scalar between `PhyslibAlpha`'s `CoordinateMetric d` and `PseudoRiemannian.MetricField (d + 1)`;
- equivalence between `PseudoRiemannian.flrw_friedmann_kappa_iff` and `Physlib`'s `FirstOrderFriedmann` / `SecondOrderFriedmann` predicates; and
- concrete end-to-end output agreement on 4D Minkowski ($R = 0$), curved 4D de Sitter ($R = 12H^2$), and de Sitter FLRW, plus a CI `#print axioms` audit of all 10 headline bridge theorems (`BridgePhyslib/Audit.lean`).

---

## Citation

If you use `PseudoRiemannian` in research or formalization work, please cite (machine-readable metadata in [`CITATION.cff`](CITATION.cff)):

```bibtex
@software{pseudoriemannian_lean_2026,
  author  = {Edgeley, David S.},
  title   = {PseudoRiemannian: General Relativity in Lean 4, from Chart-Level Curvature to Penrose's Singularity Theorem with Kruskal and FLRW Witnesses},
  year    = {2026},
  url     = {https://github.com/drdedge/pseudo-riemannian-lean},
  orcid   = {https://orcid.org/0009-0005-9120-0802},
  version = {0.6.0}
}
```

## License

Copyright 2026 drdedge

Licensed under the [Apache License, Version 2.0](LICENSE) — the same license as Lean 4, Mathlib, and Physlib, enabling direct reuse and upstreaming.

## Website publication

See [publication preparation and automatic release assets](publication/README.md) for the release checklist and read-only rehearsal.
