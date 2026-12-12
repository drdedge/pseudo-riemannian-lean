# Verification report

This branch is a snapshot of the research branch at commit `db41880`, without its history or internal notes. Its Lean sources (`*.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`) are byte-identical to commit `0926c31`, where the full verification below was run on 2026-12-12.

Changes since the previous snapshot (`v0.5.0-research.8c1eb6b`, doi:10.5281/zenodo.25122818):
- A new module, `PseudoRiemannian/Solutions/KerrNewmanThresholdMonotone.lean`. It formalises the Kerr–Newman onset location and the monotonicity of the critical spin in the charge (Paper C, Proposition 6).
- Additions to `KerrNewmanThresholdConverse.lean`.
- 27 new `Test/Audit.lean` entries.
- The updated `research/papers/C/check_paper_C.py` (79 checks).

## Toolchain

- Lean: `leanprover/lean4:v4.36.0` (from `lean-toolchain`)
- Mathlib and dependencies: pinned in `lake-manifest.json` (Mathlib `fc4f59e`)

## Results at 0926c31

| Check | Command | Result |
|---|---|---|
| Build | `lake build PseudoRiemannian PseudoRiemannian.Test.Audit PseudoRiemannian.Test.FullAudit` | OK, 7,688 jobs, 0 errors |
| Axiom audit | `PseudoRiemannian/Test/Audit.lean` (`#print axioms`) | 1,467 declarations; every one depends only on `propext`, `Classical.choice` and `Quot.sound`; no `sorryAx`. Full output: `verification-report/axiom_audit_output.txt` |
| Full audit | `PseudoRiemannian/Test/FullAudit.lean` | OK: 9,270 constants from 170 modules, each checked individually |
| Kernel replay | `python scripts/kernel_replay.py --jobs 3` | OK: `leanchecker` replayed all 162 leaf modules, one process per module (36 min); 9 import-only umbrella modules skipped. List: `verification-report/kernel_replay_modules.txt` |

No `sorry`, `admit`, custom `axiom`, `native_decide` or heartbeat increases appear in the sources checked.

## Symbolic and numerical checks

The SymPy scripts in `research/verification/` and `research/programmes/{B,C,D}/verification/` are unchanged since the previous snapshot. Their results are listed in that snapshot's report. `research/papers/C/check_paper_C.py` now passes 79/79.

Numerical code for the Paper C asymptotics is in `research/experiments/A22_critical_coupling/`. It holds the finite-element solver, the scans, the convergence study, the fits and an independent Laguerre Rayleigh–Ritz cross-check.

## Reproduce

```
lake exe cache get
lake build PseudoRiemannian PseudoRiemannian.Test.Audit PseudoRiemannian.Test.FullAudit
python scripts/kernel_replay.py --jobs 3
python research/papers/C/check_paper_C.py
```