# Compatibility Guide: Lean 4.36.0 ↔ Lean 4.33.1

This repository targets **Lean `v4.36.0`** with **Mathlib `v4.36.0`** (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

Downstream cosmology projects may compile against **Lean `v4.33.1`** with **Mathlib commit `0df444a3…`**. This file lists every Mathlib lemma name and signature used in `pseudo-riemannian-lean` that changed between those two releases, so that porting any module (or maintaining a compatibility branch) is mechanical.

## 1. Toolchain files

To build against Lean `v4.33.1` / Mathlib `0df444a3…`:
- Set `lean-toolchain` to `leanprover/lean4:v4.33.1`.
- Pin `mathlib` in `lakefile.toml` to `rev = "0df444a3..."` (the exact 40-character commit SHA).

## 2. Mathlib lemma & signature differences

Every item below was verified against the codebase via `rg`:

| Category | Lean 4.36.0 / Mathlib `v4.36.0` (used here) | Lean 4.33.1 / Mathlib `0df444a3…` | Where used |
|---|---|---|---|
| Fréchet derivative of lambda expressions | `fderiv_fun_add`, `fderiv_fun_sub`, `fderiv_fun_const_smul`, `fderiv_fun_mul` | `fderiv_add`, `fderiv_sub`, `fderiv_const_smul`, `fderiv_mul` (in `v4.36.0`, the non-`fun_` versions take point-free `f + g`, while lambda `fun y => f y + g y` uses `fderiv_fun_*`) | `Basic/PartialDeriv.lean` |
| Differentiability of lambda expressions | `DifferentiableAt.fun_add`, `.fun_sub`, `.fun_mul`, `.fun_div`, `.fun_neg`, `.fun_pow`, `.fun_sum` | `DifferentiableAt.add`, `.sub`, `.mul`, `.div`, `.neg`, `.pow`, `.sum` (in `v4.36.0`, `.fun_*` is required for `fun y => ...` lambdas) | Across all directories (`Basic/`, `Diagonal/`, `Frame/`, `Hypersurface/`, `Integral/`, `Matter/`, `Solutions/`, `Analysis/`, `Test/`) |
| `ContDiffOn.differentiableOn` smoothness bound | Takes `(hn : n ≠ 0)` (e.g. `one_ne_zero`, `(by decide : (2 : WithTop ℕ∞) ≠ 0)`) | Takes `(hn : 1 ≤ n)` (e.g. `le_rfl`, `by norm_num`) | Across all directories (`Basic/`, `Diagonal/`, `Frame/`, `Hypersurface/`, `Integral/`, `Matter/`, `Solutions/`, `Analysis/`, `Test/`) |
| `ContDiffAt.differentiableAt` smoothness bound | Takes `(hn : n ≠ 0)` | Takes `(hn : 1 ≤ n)` | Same as above |
| `ContinuousLinearMap` apply lemmas | `add_apply`, `smul_apply` (or `ContinuousLinearMap.add_apply` / `.smul_apply`, deprecated in `v4.36.0`) | `ContinuousLinearMap.add_apply`, `ContinuousLinearMap.smul_apply` | `Basic/PartialDeriv.lean`, `Integral/VolumeDivergence.lean` |
| `Pi.single` motive in `Matrix.updateRow` | Explicit motive annotation `Pi.single (M := fun _ : Fin n => ℝ) μ 1` | Often inferred without explicit `M :=`, though explicit annotation also compiles | `Integral/VolumeDivergence.lean` |
| `Matrix.transpose_nonsing_inv` direction | `(A⁻¹)ᵀ = Aᵀ⁻¹` | Same in both; check `rw [← Matrix.transpose_nonsing_inv]` vs `rw [Matrix.transpose_nonsing_inv]` | `Basic/MetricField.lean`, `Frame/Coframe.lean` |
| `WithTop ℕ∞` smoothness coercions | `ContDiffOn ℝ (k : WithTop ℕ∞)` / `2` / `3` / `⊤` | `WithTop ℕ∞` was introduced in Mathlib around Lean 4.16+ (`ContDiffOn ℝ n`); `ContDiffOn.of_le` works identically once `n ≠ 0` vs `1 ≤ n` is adjusted | All `ContDiffOn` hypotheses |

## 3. Quick mechanical scan commands

When porting to `v4.33.1`, run the following `rg` commands from the repo root to find every call site:

```bash
rg -n "fderiv_fun_" PseudoRiemannian/
rg -n "\.fun_(add|sub|mul|div|neg|pow|sum)" PseudoRiemannian/
rg -n "\.differentiableOn|\.differentiableAt" PseudoRiemannian/
```

No other `v4.36.0`-specific Lean core syntax (e.g. `module` system, `grind`) is relied upon anywhere in `PseudoRiemannian/`.
