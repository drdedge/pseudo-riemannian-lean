# Kerr: frame route vs coordinate route (timing experiment)

**Question.** The library proves that Kerr is a vacuum solution through the *frame route*: an
orthonormal coframe, the Cartan connection and curvature forms, then
`curvForm_eq_riemann` (`Solutions/KerrTetrad.lean`, `Solutions/Kerr.lean`). Would the
*coordinate route* (`Γ` from `g` and `∂g`, then `R_{μν}` by contraction) also be feasible under
the project rule of default heartbeats?

**Short answer.** We did not build a complete coordinate-route proof. We measured one piece of it:
the pure algebra for three of the Ricci components, with no calculus bookkeeping. For one of the
three (`R_11`), our `field_simp; ring` script **does not finish within the default 200 000
heartbeats**. This shows that this particular script fails at default heartbeats; it is not a lower
bound on every possible coordinate-route proof (a different normalisation or a split into lemmas
might succeed). With the limit
removed, the three algebraic identities take about 28 s of elaboration in total. By comparison,
the complete frame-route development (connection, curvature, `R_{μν} = 0`, `G_{μν} = 0`,
Kretschmann) takes about 17–40 s of elaboration across two modules, at default heartbeats. The
frame route is the right choice for Kerr under the current rules. The timings are noisy (see
"Caveats").

## Setup

| Item | Value |
| --- | --- |
| Commit | `ff8fa92` on `feat/v0.5-improvements` (timings taken on that tree) |
| Lean / Mathlib | `4.36.0` (x86_64-w64-windows-gnu) / `fc4f59e5` |
| Machine | AMD Ryzen AI 9 HX 470 (24 logical CPUs), 64 GB RAM, Windows 11 |
| Load | an unrelated single-threaded process was running throughout. Other desktop applications were open. |

All dependencies were built first (`lake build`). The timings are the wall-clock times of single
`lake env lean <file>` invocations, measured with PowerShell's `Measure-Command`. They include
loading the imported `.olean` files, so each table also gives an import-only baseline: a file
containing just the same `import` lines.

## Frame route (what the library does)

Commands:

```
lake env lean PseudoRiemannian/Solutions/KerrTetrad.lean
lake env lean PseudoRiemannian/Solutions/Kerr.lean
```

| File | Lines | Run 1 | Run 2 | Run 3 | Import-only baseline |
| --- | --- | --- | --- | --- | --- |
| `Solutions/KerrTetrad.lean` (coframe, metric, Cartan connection) | 935 | 18.7 s | 30.1 s | 29.9 s | 10.5 / 11.2 s |
| `Solutions/Kerr.lean` (curvature forms, Ricci, Einstein, Kretschmann) | 1088 | 19.0 s | 31.1 s | 32.0 s | 10.7 / 11.3 s |

Net elaboration is roughly 8–21 s per file, so about 17–40 s for the full Kerr result at
default heartbeats. Lean elaborates independent theorems in parallel, so the summed per-tactic profiler
times (`-Dprofiler=true`) exceed the wall-clock time. The profile shows many `simp` calls of
about 1–3 s each and no single dominant step.

## Coordinate route probe

`bench/gen_kerr_coordinate_probe.py` (requires `sympy`) computes every Christoffel symbol of Kerr
in Boyer–Lindquist coordinates, and their `r`/`θ` derivatives, as closed-form rational functions
of `r`, `c = cos θ`, `s = sin θ`. It then writes `bench/KerrCoordinateProbe.lean`. For each
chosen component, that file contains one theorem stating that the **unsimplified** contracted sum

`R_{σν} = ∂_ρ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{ρσ} + Γ^ρ_{ρλ} Γ^λ_{νσ} - Γ^ρ_{νλ} Γ^λ_{ρσ}`

is zero, given `s ≠ 0`, `c ≠ 0`, `Σ ≠ 0`, `Δ ≠ 0`. Each theorem is proved by `field_simp; ring`.
The generator reduces numerators modulo `s² = 1 - c²` and asserts with sympy that each sum
vanishes. Separately, we evaluated the reduced sums at a rational point where `s` is free (not tied
to `c`) and got 0. This is strong evidence that they vanish as rational functions, so `ring` is
the right closing tactic, and Lean confirms it for all three.

Some version of this algebra is unavoidable on the coordinate route, but the probe measures only
one way of doing it (`field_simp; ring` on the unsimplified sum), so its cost is indicative rather
than a proven lower bound for that route. It is also incomplete, because it omits:

* the calculus layer: `partialDeriv` lemmas for every non-zero metric entry, the explicit inverse
  metric, and `Γ` and `∂Γ` as functions on the chart, each needing smoothness side conditions;
* the other 7 of the 10 independent Ricci components;
* the work of connecting these closed forms to `MetricField.christoffel` and `riemann`.

Commands:

```
python bench/gen_kerr_coordinate_probe.py --out bench/KerrCoordinateProbe.lean 00 11 03
lake env lean bench/KerrCoordinateProbe.lean                      # default heartbeats
lake env lean '-DmaxHeartbeats=0' bench/KerrCoordinateProbe.lean  # limit removed (bench only)
```

| Measurement | Result |
| --- | --- |
| sympy generation (3 components; 18 + 22 + 18 non-zero terms) | 75–136 s |
| Probe file size | about 18 kB, 3 theorems |
| Default heartbeats, wall-clock (3 runs) | 23.9 / 27.2 / 27.4 s. `R_00` and `R_03` succeed; **`R_11` fails** with a deterministic timeout (`whnf`, 200 000 heartbeats) |
| Heartbeats unlimited, wall-clock (3 runs) | 51.8 (with profiler) / 41.3 / 41.7 s. All three succeed |
| Import-only baseline (`import Mathlib.Tactic`) | 13.1 / 13.0 s |
| Profile of `R_11` with the limit removed | `field_simp` 10.9 s, `ring` 2.8 s, type checking 4.0 s, linting 7.1 s |

Net elaboration for the three identities with the limit removed is about 28–39 s. That is
already comparable to the *entire* frame-route development, while covering 3 of the 10
components and none of the calculus.

### Pitfalls found while building the probe

These are relevant to anyone attempting the coordinate route:

* Large polynomial statements with untyped numeral exponents (`x^2`) fail to *elaborate*: the
  default-instance search for `HPow ℝ ?_ ?_` hits `maxRecDepth`, and the statement alone
  exceeds 200 000 heartbeats. Writing `x^(2:ℕ)` fixes this.
* `field_simp` rewrites `Δ = r² - 2Mr + a²` to its own normal form (`-(M * r * 2) + a ^ 2 + r ^ 2`)
  before discharging the non-vanishing side goals. A hypothesis in any other syntactic form is
  not found, and the inverses stay in the goal.
* sympy's `simplify` introduces `sin 2θ`, `cos 2θ` and `tan θ`, which have to be expanded back
  (`expand_trig`, `tan → s/c`) before the expressions can be stated over `r, c, s`.

## Caveats

* Run-to-run variance is large: the frame-route files took 18–19 s in the first run and
  30–32 s in the second and third. The machine was not idle (see Setup). Treat the numbers as
  order-of-magnitude.
* The probe measures only the algebraic core. A real coordinate-route proof would be longer and
  slower.
* No file from this experiment is part of the default build or of CI. `bench/` is not a Lake
  library root, `bench/KerrCoordinateProbe.lean` does not compile at default heartbeats (`R_11`),
  and the heartbeat override is passed on the command line only. The library's
  no-heartbeat-override rule applies to `PseudoRiemannian/`.
