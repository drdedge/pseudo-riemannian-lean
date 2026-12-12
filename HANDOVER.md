# Penrose research handover

Base revision c737a8acaa6784122ea5ec7d92d94a4463895c25 includes PRs 56–58.
Read [the assumption ledger](docs/PENROSE_EQUIVALENCE.md), [the proof guide](docs/PENROSE_INTRINSIC.md)
and [current status](STATUS.md) before extending either comparison.
Work on the research/penrose-classical-bridges branch. Preserve existing
uncommitted work and cached Lean objects. Keep unrelated research checkouts independent.

## Recovery and verification

Use Lean 4.36.0 and the pinned Mathlib. Run these commands from the repository root.

```sh
lake build PseudoRiemannian PseudoRiemannian.Test.Instantiation PseudoRiemannian.Test.Audit PseudoRiemannian.Test.FullAudit
python scripts/kernel_replay.py --jobs 3
python scripts/verify_sympy.py
python scripts/verify_adm.py
```

Compare the named axiom output against all declarations in Test/Audit.lean
using the CI parser. The full audit must include the new modules. Require
independent mathematical review, source hygiene, successful kernel replay
and green CI on the reviewed head before any merge.

## Research order

1. Establish the precise implications from conventional metric, timelike crossing,
   spacelike embedding, expansion and curvature data. Preserve both estimates.
2. Separate global causal compactness from local geodesic replacement. To remove
   compact diamonds from the Cauchy-only statement, prove the required limit
   result, or bypass it in the frontier proof. An inclusion of relations does
   not imply compactness of the smaller diamonds.
3. Keep smooth orthogonal splitting, Hawking and Hawking–Penrose separate until
   the classical Penrose scope has been settled.
