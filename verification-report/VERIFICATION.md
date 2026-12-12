# Verification report

This branch is a snapshot of the research branch at commit `8c1eb6b`, without its history or internal notes.

The Lean sources (`*.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`) in this archive are byte-identical to commit `a7a290d`, where the full verification below was run on 2026-12-12. The commits after `a7a290d` add only Python scripts and documentation.

## Toolchain

- Lean: `leanprover/lean4:v4.36.0` (from `lean-toolchain`)
- Mathlib and dependencies: pinned in `lake-manifest.json`
- SymPy 1.14.0, Python 3.12

## Results at a7a290d

| Check | Command | Result |
|---|---|---|
| Build | `lake build PseudoRiemannian PseudoRiemannian.Test.Audit PseudoRiemannian.Test.FullAudit` | OK, 7,686 jobs, 0 errors |
| Axiom audit | `PseudoRiemannian/Test/Audit.lean` (`#print axioms`) | 1,440 declarations; every one depends only on `propext`, `Classical.choice` and `Quot.sound`; no `sorryAx`. Full output: `verification-report/axiom_audit_output.txt` |
| Full audit | `PseudoRiemannian/Test/FullAudit.lean` | OK: 9,197 constants from 169 modules, each checked individually |
| Kernel replay | `python scripts/kernel_replay.py --jobs 3` | OK: `leanchecker` replayed all 161 leaf modules, one process per module (26 min); 9 import-only umbrella modules skipped. List: `verification-report/kernel_replay_modules.txt` |

No `sorry`, `admit`, custom `axiom`, `native_decide` or heartbeat increases appear in the sources checked.

## Symbolic and numerical checks

The SymPy scripts in `research/verification/` and `research/programmes/{B,C,D}/verification/` each print a pass count. They passed on 2026-12-12 with SymPy 1.14.0:

| Script | Result |
|---|---|
| `scripts/verify_sympy.py` | all passed |
| `A01_sympy_check.py` | 15/15 |
| `E07_kn_mixed_invariant.py` | 30/30 |
| `E08_kn_mixed_threshold.py` | 41/41 |
| `G_np_conventions_check.py` | 29/0 |
| HIJ scripts | 28/0, 26/0, 20/0, 19/0, 25/0 |
| `Z_zeta_calculus_check.py` | pass |
| `B02_carter_canonical.py`, `B04_kerr_separation.py` | pass |
| `C_lean_forms_check.py` | 21/0 |
| `D_cubic_invariant_check.py` | 10/10 |
| `D_kerr_geodesics_check.py` | 33/33 |
| `research/papers/C/check_paper_C.py` | 72/72 |

Numerical code for the Paper C asymptotics is in `research/experiments/A22_critical_coupling/`. It holds the finite-element solver, the scans, the convergence study and the fits. It also holds an independent Laguerre Rayleigh–Ritz cross-check, which agrees with the tabulated values to 3.3·10⁻¹⁰ relative.

## Reproduce

```
lake exe cache get
lake build PseudoRiemannian PseudoRiemannian.Test.Audit PseudoRiemannian.Test.FullAudit
python scripts/kernel_replay.py --jobs 3
python research/verification/E08_kn_mixed_threshold.py   # and so on for the other scripts
```
