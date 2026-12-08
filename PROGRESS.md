# Progress Log

## Toolchain & Dependencies
- **Lean:** `leanprover/lean4:v4.36.0`
- **Mathlib:** `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Other dependencies:** None

## Phase Status
- [x] **Step 0:** Ecosystem survey & design note approved.
- [x] **Phase 1:** Core definitions and tensor identities in dimension $n$, arbitrary signature.
- [x] **Phase 2:** Diagonal metric reductions + Minkowski, de Sitter, anti-de Sitter, FLRW, Bianchi I, Kasner, Schwarzschild (exterior & interior), Reissner–Nordström, Kantowski–Sachs. *(Kerr deferred as stretch goal; better approached via Phase 3 Carter orthonormal tetrad.)*
- [x] **Phase 3:** Orthonormal frames, Cartan's two structure equations, and equivalence with coordinate Riemann (`curvForm_eq_riemann`).
- [x] **Phase 4:** Hypersurfaces in Gaussian normal coordinates: Gauss, Codazzi, Hamiltonian & momentum constraints, Raychaudhuri equation.
- [x] **Phase 5:** Box integral identities: volume divergence theorem, Einstein–Hilbert + Gibbons–Hawking, and 4D Chern–Gauss–Bonnet with Myers–Chern boundary term (`8√|h| (det K - Ĝ_{ab} K^{ab})` for Lorentzian `s = -1`, `8√|h| (det K + Ĝ_{ab} K^{ab})` for Riemannian `s = +1`).

## Module Log (Phases 1–5)

| Module | Status | Compile time | `maxHeartbeats` | Notes |
|---|---|---:|---|---|
| `Basic.PartialDeriv` | Proved (0 sorry) | 5.4s | default | `partialDeriv`, linearity, Leibniz, `ContDiffOn`, Schwarz |
| `Basic.MetricField` | Proved (0 sorry) | 7.1s | default | `MetricField`, `inv`, `contDiffOn_inv`, `partialDeriv_inv` |
| `Basic.Christoffel` | Proved (0 sorry) | 4.4s | default | `christoffelLower`/`christoffel`, symmetry, metric compatibility |
| `Basic.CovariantDeriv` | Proved (0 sorry) | 4.2s | default | Coordinate $\nabla$ on tensors, `divTensor02` |
| `Basic.Riemann` | Proved (0 sorry) | 20.0s | default | `riemann`, `riemannLower`, `riemannUpper`, antisymmetries, pair symmetry |
| `Basic.CurvatureDefs` | Proved (0 sorry) | 3.8s | default | `ricci`, `scalarCurvature`, `einstein`, `weyl`, `kretschmann` |
| `Basic.Bianchi` | Proved (0 sorry) | 5.4s | default | 1st & 2nd Bianchi identities (C³) |
| `Basic.RicciEinstein` | Proved (0 sorry) | 11.0s | default | `ricci_symm`, `einstein_symm`, `contracted_bianchi` ($\nabla^\mu G_{\mu\nu} = 0$) |
| `Basic.WeylKretschmann` | Proved (0 sorry) | 7.7s | default | Weyl symmetries, `weyl_trace_free` ($n \ge 3$), Kretschmann |
| `Basic.Sanity` | Proved (0 sorry) | 13.0s | default | `constScale`, `prod` |
| `Diagonal.Basic` | Proved (0 sorry) | 3.9s | default | `DiagonalMetric`, inverse, 5 diagonal Christoffel cases |
| `Diagonal.Curvature` | Proved (0 sorry) | 4.6s | default | Diagonal Riemann, Ricci, scalar, Einstein, Kretschmann |
| `Solutions.Minkowski` | Proved (0 sorry) | 4.4s | default | $(n+1)$-dim Minkowski |
| `Solutions.DeSitter` | Proved (0 sorry) | 8.0s | default | 4D de Sitter & anti-de Sitter |
| `Solutions.FLRW` | Proved (0 sorry) | 16.0s | default | 4D FLRW ($k \in \mathbb{R}$), Kretschmann, `flrw_friedmann_iff` |
| `Solutions.BianchiKasner` | Proved (0 sorry) | 19.0s | default | 4D Bianchi I + Kasner vacuum & $K = -16 p_1 p_2 p_3 / t^4$ |
| `Solutions.Schwarzschild` | Proved (0 sorry) | 13.0s | default | Unified exterior & interior, vacuum, $K = 48M^2/r^6$ |
| `Solutions.ReissnerNordstrom` | Proved (0 sorry) | 29.0s | default | $R = 0$, electrovacuum $G_{\mu\nu} = 8\pi T^{\text{EM}}_{\mu\nu}$, Kretschmann |
| `Solutions.KantowskiSachs` | Proved (0 sorry) | 31.0s | default | Curvature, Kretschmann, `ks_vacuum_iff` |
| `Frame.Coframe` | Proved (0 sorry) | 8.9s | default | `OrthonormalCoframe` for $(s, +, \dots, +)$ |
| `Frame.Cartan` | Proved (0 sorry) | 13.0s | default | Spin connection, Cartan 1st & 2nd structure equations, uniqueness |
| `Frame.Equivalence` | Proved (0 sorry) | 5.5s | default | `curvForm_eq_riemann`, `riemann_eq_curvForm`, Ricci identity |
| `Hypersurface.GaussianNormal` | Proved (0 sorry) | 6.7s | default | `GaussianNormalMetric`, `extCurv`, Christoffel split |
| `Hypersurface.GaussCodazzi` | Proved (0 sorry) | 5.7s | default | Gauss, Codazzi, Ricci evolution |
| `Hypersurface.Constraints` | Proved (0 sorry) | 19.0s | default | Hamiltonian & momentum constraints |
| `Hypersurface.Raychaudhuri` | Proved (0 sorry) | 4.8s | default | Shear trace-free, Raychaudhuri equation |
| `Integral.VolumeDivergence` | Proved (0 sorry) | 6.5s | default | Jacobi, Voss–Weyl, box divergence theorem |
| `Integral.EinsteinHilbert` | Proved (0 sorry) | 24.0s | default | Dirac $\Gamma\Gamma$ split, box EH action, GHY boundary term |
| `Integral.ChernGaussBonnet` | Proved (0 sorry) | — | default | Barrel re-exporting 10 submodules (`LeviCivita4`, `PfaffianAlgebra`, `PfaffianIdentity`, `TransgressionDef`, `TransgressionDiv`, `BoxIdentity`, `LeviCivita3`, `AdaptedCoframe`, `MyersSplit`, `MyersBoundary`, each < 675 lines) |
| `Solutions.TimeFunctions` | Proved (0 sorry) | 5.7s | default | WP0: 1D time-function bridges + domain point existence for FLRW, de Sitter, anti-de Sitter, Bianchi I, Kasner, Kantowski–Sachs |
| `Hypersurface.Lapse` | Proved (0 sorry) | 9.0s | default | WP1: `LapseMetric` ($ds^2 = s N^2 dt^2 + h_{ij} dx^i dx^j$, zero shift), $K_{ij} = \frac{1}{2N}\partial_0 h_{ij}$, full Christoffel split, `GaussianNormalMetric.toLapseMetric` |
| `Hypersurface.LapseCurvature` | Proved (0 sorry) | 21.0s | default | WP1: Gauss, Codazzi, $R_{00}$, Hamiltonian & momentum constraints, $\sqrt{|g|} R$ density identity (general $s$ and explicit $s = -1$), $N = 1$ Gaussian-normal recovery |
| `Hypersurface.LapseCosmology` | Proved (0 sorry) | 17.0s | default | WP1: FLRW, Kantowski–Sachs, and Bianchi I with lapse $N(t)$ ($R$, $G_{00}$, exact density identities, domain point existence) |
| `Integral.ParamCalculus` | Proved (0 sorry) | 11.0s | default | WP2: `MetricFamily`, parameter derivatives, $\delta\det$, $\delta\sqrt{|g|}$, $\delta g^{\mu\nu}$, joint $C^k$ smoothness & Schwarz symmetry |
| `Integral.PalatiniVariation` | Proved (0 sorry) | 12.0s | default | WP2(a): Palatini identity, pointwise $\delta(\sqrt{|g|} R) = -\sqrt{|g|} G^{\mu\nu}\delta g_{\mu\nu} + \partial_\mu(\sqrt{|g|} w^\mu)$, box-integrated first variation |
| `Integral.FirstVariation` | Proved (0 sorry) | 14.0s | default | WP2(a)–(d): `LapseFamily`, $x^0 = \text{const}$ face term via $\pi^{ij}$, GHY cancellation, $n$-dim & 4D York split ($-\frac{4}{3} K \delta\sqrt{|h|}$), one-parameter EH + $g\cdot$GHY family |
| `Integral.Minisuperspace` | Proved (0 sorry) | 10.0s | default | WP2(e)–(f): FLRW ($-6g[a^2\dot{a}/N]$, $-3g[a^2\dot{a}]$) & KS ($-2g[d(ab^2)/dt]$) GHY corollaries; $\partial L/\partial N = (2V/N^2) G_{00}$ for FLRW, KS, Bianchi I |
| `Matter.StressEnergy` | Proved (0 sorry) | 9.0s | default | WP3: Perfect fluid, minimally coupled scalar $(\phi, V)$, traces, Einstein trace identity ($n$-dim & 4D $R = 4\Lambda - \kappa^2 T$), $\Box\phi$, $\nabla^\mu T^\phi_{\mu\nu} = (\Box\phi - V'(\phi))\partial_\nu\phi$, homogeneous scalar $\mathcal{L} = p$ |
| `Matter.CosmologyMatter` | Proved (0 sorry) | 19.0s | default | WP3: Continuity & Klein–Gordon on FLRW, KS, Bianchi I (unit & general lapse); `flrwLapse_friedmann_iff`, `flrwLapse_friedmann_list_iff`, `flrw_friedmann_list_iff` |
| `Matter.KantowskiSachsMatter` | Proved (0 sorry) | 19.0s | default | WP4: KS lapse Einstein components, `ks_fluid_iff`/`ks_dust_iff` (unit & lapse), $VR = 2\ddot{V} - VQ + V\,^3R$ (KS & Bianchi I), first integral $b(\dot{b}^2+1) - \Lambda b^3/3 = \text{const}$, $\ddot{V} - 3(ab\dot{b})' = a$ |
| `Hypersurface.CongruenceKinematics` | Proved (0 sorry) | 15.0s | default | WP5: General $C^2$ unit timelike congruence $\theta, \sigma, \omega, a$, projection tensor $h_{\alpha\beta}$, algebraic decomposition $B^\alpha{}_\beta B^\beta{}_\alpha = \frac{\theta^2}{n-1} + \sigma^2 - \omega^2$ |
| `Hypersurface.GeneralRaychaudhuri` | Proved (0 sorry) | 6.7s | default | WP5: Vector Ricci identity, general Raychaudhuri equation, divergence form, box-integrated form via `integral_volDensity_divVector_box`, Gaussian-normal recovery |
| `Solutions.GaussBonnetSolutions` | Proved (0 sorry) | 5.0s | default | WP6: Closed-form `gaussBonnetDensity` + 1D time-function bridges for FLRW, Bianchi I, Kantowski–Sachs, Schwarzschild ($= K$), Reissner–Nordström, de Sitter, anti-de Sitter |
| `Integral.ChernGaussBonnet.MyersCosmology` | Proved (0 sorry) | 12.0s | default | WP6: 3D Myers expansion–shear split ($H(G_{00} - 2H^2) + \det\sigma - \hat{S}_{ij}\sigma^{ij}$), FLRW Myers density $8\dot{a}(\dot{a}^2 + 3k)$, periodic spatial side-flux cancellation on a coordinate box |
| `Matter.DoubleDualRiemann` | Proved (0 sorry) | 30.0s | default | WP7: Double-dual Riemann tensor $P^{\mu\nu\alpha\beta}$ (symmetries + $\nabla_\mu P^{\mu\nu\alpha\beta} = 0$), FLRW lapse evaluations of $G^{\mu\nu}\partial_\mu\phi\partial_\nu\phi$, $P^{\mu\nu\alpha\beta}\partial_\mu\phi\partial_\alpha\phi\nabla_\nu\nabla_\beta\phi$, and $\mathcal{G}$ |
| `Matter.ScalarTensorFLRW` | Proved (0 sorry) | 11.0s | default | WP7: 4 reduced FLRW scalar-tensor Lagrangians, total-derivative reductions, exact $N$-derivatives, and unit-lapse $(a, \phi)$ Euler–Lagrange polynomials |
| `Basic.Diffeomorphism` | Proved (0 sorry) | 18.0s | default | WP8(a): $C^3$ pullback metric, Christoffel transformation law, Riemann/Ricci/Einstein tensoriality, `scalarCurvature` diffeomorphism invariance |
| `Hypersurface.LevelSet` | Proved (0 sorry) | 14.0s | default | WP8(b): General `LevelSetHypersurface` with unit normal $n$, $K_{ij} = e_i^\mu e_j^\nu \nabla_\mu n_\nu$, Gauss & Weingarten formulas, general Gauss & Codazzi without Gaussian-normal coordinates |
| `Hypersurface.ChartTransport` | Proved (0 sorry) | 6.0s | default | WP8(c): Transport of Gaussian-normal Hamiltonian/momentum constraints, Gauss, Codazzi, Raychaudhuri, and `scalarCurvature` to any chart via $C^3$ diffeomorphism |
| `Frame.BianchiClassA` | Proved (0 sorry) | 22.0s | default | WP9: General Bianchi Class A coframes via Cartan structure equations (`connForm_unique`, `curvForm_eq_riemann`), $^3R$, $R$, $G_{00} = Q/2 + \,^3R/2$, $VR = 2\ddot{V} - VQ + V\,^3R$ |
| `Solutions.BianchiIX` | Proved (0 sorry) | 6.0s | default | WP9: SU(2) left-invariant coframe in Euler angles, Bianchi IX curvature/constraints/volume identity, closed FLRW ($k = +1$) agreement |
| `Analysis.BangToCrunch` | Proved (0 sorry) | 17.0s | default | WP10: Simple-zero integrability, existence of $C^2$ bang-to-crunch solution of $a^2\dot{a}^2 = P(a)$ across turnaround, change-of-variables $\int_0^{2 t_m} f(a(t))\,dt = 2\int_0^{a_m} f(u) u/\sqrt{P(u)}\,du$ |
| `Analysis.EndpointLimits` | Proved (0 sorry) | 7.8s | default | WP10: Endpoint limits of $a^2\dot{a}$ at dust/radiation bangs ($\to 0$) and kinetic-scalar ends ($(a^2\dot{a})^2 \to \kappa^2 (a^3\dot{\phi})^2/6$) |
| `Basic.Geodesic` | Proved (0 sorry) | 12.0s | default | Issue #17: Affine geodesics, constant norm, Killing vectors & conserved quantities, FLRW comoving geodesics, Schwarzschild radial energy & circular orbit Kepler law |
| `Matter.EnergyConditions` | Proved (0 sorry) | 31.0s | default | Issue #17: NEC/WEC/SEC/DEC, Lorentzian reverse Cauchy–Schwarz (`OrthonormalCoframe`, `LapseMetric`), perfect fluid & scalar field characterizations, Raychaudhuri focusing theorem |
| `Solutions.SchwarzschildDeSitter` | Proved (0 sorry) | 18.0s | default | Issue #17: 4D Schwarzschild–de Sitter (Kottler): `Ric = Λ g`, `R = 4 Λ`, `G + Λ g = 0`, `K = GB = 48 M²/r⁶ + 8/3 Λ²`, `Λ = 0` Schwarzschild limit |
| `Solutions.KerrTetrad` & `Solutions.Kerr` | Proved (0 sorry) | 45.0s | default | Issue #17: 4D Kerr spacetime in Boyer–Lindquist coordinates via Carter orthonormal tetrad: Cartan structure equations, `Ric = 0`, `R = 0`, `G = 0`, exact Kretschmann scalar $48 M^2 (r^6 - 15 r^4 a^2 \cos^2\theta + 15 r^2 a^4 \cos^4\theta - a^6 \cos^6\theta)/\Sigma^6$ |
| `Test.Audit` | Proved (0 sorry) | — | default | Integration tests + `#print axioms` on 316 headline theorems |

## Work Packages (WP0–WP10) & Further Targets
- [x] **WP0 — Housekeeping:** Apache-2.0 `LICENSE` (added in `v0.1.0`), `COMPAT_4_33_1.md` (Lean 4.36.0 ↔ 4.33.1 Mathlib API map), `ChernGaussBonnet.lean` split into 10 submodules (< 675 lines each, public API unchanged), `Solutions/TimeFunctions.lean` (1D time-function bridges for Ricci scalar, Einstein components, Kretschmann scalar, plus domain point existence; Gauss–Bonnet time-function bridges completed in WP6).
- [x] **WP1 — A lapse (`LapseMetric`):** Zero-shift metric $ds^2 = s N^2 dt^2 + h_{ij} dx^i dx^j$ with $N > 0$ depending on all coordinates (`Hypersurface/Lapse.lean`, `LapseCurvature.lean`, `LapseCosmology.lean`). Proved Christoffel split, $K_{ij} = \frac{1}{2N}\partial_0 h_{ij}$, Gauss, Codazzi, $R_{00}$, Hamiltonian & momentum constraints, $\sqrt{|g|} R$ density identity with explicit Lorentzian ($s = -1$) signs, specializations to FLRW, Kantowski–Sachs, and Bianchi I with $N(t)$, and $N = 1$ recovery of Gaussian-normal theorems. *(Note: zero shift only; general cuts are in WP8.)*
- [x] **WP2 — Boundary terms and first variations:** `ParamCalculus.lean`, `PalatiniVariation.lean`, `FirstVariation.lean`, `Minisuperspace.lean`. Proved Palatini identity, pointwise & box-integrated first variation of Einstein–Hilbert, lapse face term via $\pi^{ij} = \sqrt{|h|}(K^{ij} - K h^{ij})$, GHY face cancellation, $n$-dim & 4D York split ($-\frac{4}{3} K \delta\sqrt{|h|}$, EH + $\frac{1}{3}$ GHY), one-parameter EH + $g\cdot$GHY family, FLRW/KS GHY minisuperspace corollaries, and $\partial L/\partial N = (2V/N^2) G_{00}$ for FLRW, KS, and Bianchi I. *(Note: `firstVariation_ehBox` integrates the pointwise parameter variation $\delta(\sqrt{|g|} R)$ over the box; face decomposition is in zero-shift lapse form.)*
- [x] **WP3 — Standard matter:** `Matter/StressEnergy.lean`, `Matter/CosmologyMatter.lean`. Proved perfect fluid & minimally coupled scalar stress-energy tensors, traces, Einstein trace identity ($R = \frac{2n}{n-2}\Lambda - \frac{2}{n-2}\kappa^2 T$, 4D $R = 4\Lambda - \kappa^2 T$), $\nabla^\mu T^\phi_{\mu\nu} = (\Box\phi - V'(\phi))\partial_\nu\phi$, homogeneous scalar $\mathcal{L} = p$, continuity and Klein–Gordon equations on FLRW, Kantowski–Sachs, and Bianchi I (unit & general lapse $N(t)$), and `friedmann_iff` with lapse $N(t)$ and a list of non-interacting fluid components. *(No fluid on-shell Lagrangian included.)*
- [x] **WP4 — Kantowski–Sachs with matter:** `Matter/KantowskiSachsMatter.lean`. Proved explicit Einstein components for general $C^2$ $a(t), b(t)$ with lapse $N(t)$, `ks_fluid_iff` & `ks_dust_iff` with $\Lambda$ (unit & lapse), $VR = 2\ddot{V} - VQ + V\,^3R$ for Kantowski–Sachs and Bianchi I, first integral $b(\dot{b}^2+1) - \Lambda b^3/3 = \text{const}$ of the vacuum-direction equation, and $\ddot{V} - 3\frac{d}{dt}(ab\dot{b}) = a$ on solutions.
- [x] **WP5 — Raychaudhuri in general:** `Hypersurface/CongruenceKinematics.lean`, `Hypersurface/GeneralRaychaudhuri.lean`. Proved expansion $\theta$, shear $\sigma$, vorticity $\omega$, acceleration $a$ for any $C^2$ unit timelike vector field $u$ in any chart; general Raychaudhuri equation, divergence form $R_{\mu\nu}u^\mu u^\nu = \nabla_\mu(a^\mu - \theta u^\mu) + \frac{n-2}{n-1}\theta^2 - \sigma^2 + \omega^2$, box-integrated form via `integral_volDensity_divVector_box`, and recovery of the Gaussian-normal Raychaudhuri theorem.
- [x] **WP6 — Gauss–Bonnet on standard solutions:** `Solutions/GaussBonnetSolutions.lean`, `Integral/ChernGaussBonnet/MyersCosmology.lean`. Proved closed-form `gaussBonnetDensity` (plus 1D time-function bridges) for FLRW ($24\ddot{a}(\dot{a}^2+k)/a^3$), Bianchi I, Kantowski–Sachs, Schwarzschild ($= K$), Reissner–Nordström, de Sitter, and anti-de Sitter; FLRW Myers density $8\dot{a}(\dot{a}^2 + 3k)$ and its time derivative $= a^3 \mathcal{G}$; general 3D Gaussian-normal expansion–shear split of $\det K - \hat{G}_{ij}K^{ij}$; and periodic spatial side-flux cancellation on a coordinate box.
- [x] **WP7 — Scalar-tensor building blocks:** `Matter/DoubleDualRiemann.lean`, `Matter/ScalarTensorFLRW.lean`. Proved double-dual Riemann tensor $P^{\mu\nu\alpha\beta}$ symmetries and vanishing divergence $\nabla_\mu P^{\mu\nu\alpha\beta} = 0$, FLRW lapse contractions $G^{\mu\nu}\partial_\mu\phi\partial_\nu\phi$ and $P^{\mu\nu\alpha\beta}\partial_\mu\phi\partial_\alpha\phi\nabla_\nu\nabla_\beta\phi$, FLRW lapse $\mathcal{G}$, the 4 reduced scalar-tensor Lagrangians up to stated total derivatives, exact $N$-derivatives, and unit-lapse $(a, \phi)$ Euler–Lagrange polynomials. *(Pure geometry and variational calculus; no self-tuning or physics claims.)*
- [x] **WP8 — Beyond one slicing:** `Basic/Diffeomorphism.lean`, `Hypersurface/LevelSet.lean`, `Hypersurface/ChartTransport.lean`. Proved $C^3$ diffeomorphism invariance of `scalarCurvature` and tensoriality of `riemann`, `riemannLower`, `ricci`, `einstein`; general level-set hypersurfaces with unit normal $n$, $K_{ij} = e_i^\mu e_j^\nu \nabla_\mu n_\nu$, Gauss & Weingarten formulas, and Gauss & Codazzi without Gaussian-normal coordinates; and $C^3$ chart transport of Gaussian-normal constraints, Gauss, Codazzi, and Raychaudhuri.
- [x] **WP9 — Bianchi class A (at least type IX):** `Frame/BianchiClassA.lean`, `Solutions/BianchiIX.lean`. Proved general Bianchi Class A coframe curvature via Cartan's structure equations (`connForm_unique`, `curvForm_eq_riemann`), SU(2) left-invariant coframe in Euler angles, Bianchi IX $^3R$, $R$, $G_{00} = Q/2 + \,^3R/2$, Hamiltonian constraint, $VR = 2\ddot{V} - VQ + V\,^3R$, and closed FLRW ($k = +1$) agreement at $a_1 = a_2 = a_3 = a$.
- [x] **WP10 — Whole histories (ODE & analysis):** `Analysis/BangToCrunch.lean`, `Analysis/EndpointLimits.lean`. Proved simple-zero integrability, existence of a $C^2$ bang-to-crunch solution of $a^2\dot{a}^2 = P(a)$ rising $0 \to a_m$ and returning symmetrically across the turnaround, change-of-variables $\int_0^{2 t_m} f(a(t))\,dt = 2\int_0^{a_m} f(u) u/\sqrt{P(u)}\,du$, and endpoint limits of $a^2\dot{a}$ at dust/radiation bangs ($\to 0$) and kinetic-scalar ends ($(a^2\dot{a})^2 \to \kappa^2 (a^3\dot{\phi})^2/6$).
- [x] **Issue #18 — FLRW ergonomic API:** Explicit `ha : ContDiff ℝ 2 a` variants (`flrw_ricci_00'`, `flrw_scalarCurvature'`, `flrw_einstein_00'`, `flrw_einstein_spatial'`, `flrw_kretschmann'`), free-coupling Friedmann `flrw_friedmann_kappa_iff`, and `flrwDomain_exists_point`.
- [x] **Issue #17 — Further targets:** Geodesics & Killing conserved quantities (`Basic/Geodesic.lean`), classical energy conditions & Raychaudhuri focusing (`Matter/EnergyConditions.lean`), 4D Schwarzschild–de Sitter (`Solutions/SchwarzschildDeSitter.lean`), and 4D Kerr spacetime via the Carter orthonormal tetrad (`Solutions/KerrTetrad.lean`, `Solutions/Kerr.lean`).

## Notes & Deferred Items
- **Signature note in Chern–Gauss–Bonnet:** In general signature $(s, +, +, +)$ ($s^2 = 1$), the Myers–Chern boundary term is $8\sqrt{|h|}(\det K + s\,\hat{G}_{ab} K^{ab})$, which specializes to $8\sqrt{|h|}(\det K - \hat{G}_{ab} K^{ab})$ in Lorentzian signature ($s = -1$) and $8\sqrt{|h|}(\det K + \hat{G}_{ab} K^{ab})$ in Riemannian signature ($s = +1$).


