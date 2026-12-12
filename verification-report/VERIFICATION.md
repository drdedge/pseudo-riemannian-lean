# Research snapshot 74a325d · verification report

David S. Edgeley, 12 December 2026

The source revision is `74a325d138454648f0059ae9a9117bee04a032ca`. All 183 tracked Lean sources, toolchain and Lake files and the replay script match that revision byte for byte in Git. The snapshot omits internal material and research history.

## Verification at this revision

| Check | Outcome |
|---|---|
| Lean v4.36.0, Mathlib pinned in lake-manifest.json | 7,704 build jobs completed successfully |
| Named audit | 1,491 checks on 1,483 distinct declarations. [Dependencies](axiom_audit_output.txt) |
| Full audit | 9,352 constants from 173 modules checked individually, 63,755 constants visited in the dependency closure, no unresolved names |
| Axioms found | propext, Classical.choice and Quot.sound |
| Kernel replay | 165 of 165 leaf modules passed, 9 import-only umbrella files checked for eligibility and skipped. [Replay output](kernel_replay_modules.txt) |

From the extracted archive, with the pinned Lean toolchain available, run

    lake exe cache get
    lake build PseudoRiemannian PseudoRiemannian.Test.Audit PseudoRiemannian.Test.FullAudit
    python -I scripts/kernel_replay.py --jobs 3

The replay runs leanchecker separately on each leaf module. Build counts and elapsed times may vary by installation.

## Changes since the [previous snapshot](https://doi.org/10.5281/zenodo.25128119)

- [Charge regularity](../PseudoRiemannian/Solutions/KerrNewmanCriticalSpinRegularity.lean) formalises real analyticity in signed charge below the Reissner–Nordström threshold and the implicit derivative of the critical spin.
- [Mixed Maxwell threshold](../PseudoRiemannian/Solutions/KerrNewmanMaxwellThreshold.lean) proves the Carter-frame contraction and the criterion for a positive point in the open exterior.
- [Stealth angular determinant](../PseudoRiemannian/Matter/Horndeski/StealthAngular.lean) proves the sign boundary, transition radius and an obstruction to real splitting along a crossing line. It takes the reduced angular matrix as input.
- The archive adds the charged finite-element runs and the symbolic checks of the coupled characteristic. The variational estimates, the field-equation reduction and the general slicing criterion are analytical arguments outside Lean.

## Independent calculations

Use Python 3 with SymPy, mpmath, NumPy and SciPy installed. The following scripts add the Python user site in isolated mode. Run from the archive root.

    python -I -B research/papers/C/check_paper_C.py
    python -I -B research/programmes/P1/check_maxwell.py
    python -I -B research/programmes/P1/rn_laguerre.py
    python -I -B research/programmes/P1/check_sharp.py
    python -I -B research/programmes/P2/luminal_symbol.py
    python -I -B research/programmes/P2/class_ia_symbol.py

The baseline paper checks (79), mixed Maxwell checks (11), radial Laguerre calculation, charged coefficient algebra and five extrapolations passed. The luminal model checks (30) and general class Ia checks (12) passed, including checks with deliberate errors. These programs test identities and specific symbolic or numerical cases. The preprints state the assumptions and the remaining proof obligations.

For new finite-element runs, save the output under new filenames.

    python -I -B research/programmes/P1/checkpoint_fem.py > checkpoint_repeat.csv
    python -I -B research/programmes/P1/mixed_fem.py > mixed_repeat.csv

Compare with the two CSVs in `research/programmes/P1/`. Both meshes enter the checks. The original Kerr solver and scans remain in `research/experiments/A22_critical_coupling/`. Approximation differences are numerical diagnostics, without certified continuum error bars.
