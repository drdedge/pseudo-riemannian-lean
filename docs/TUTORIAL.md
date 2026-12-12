# Tutorial: adding your own metric

This tutorial walks through adding a new spacetime chart to the library. The running example is
Schwarzschild in **ingoing Eddington–Finkelstein (EF) coordinates**. Every step below has
compiled Lean in
[`PseudoRiemannian/Examples/AddYourOwnMetric.lean`](../PseudoRiemannian/Examples/AddYourOwnMetric.lean)
(namespace `PseudoRiemannian.IngoingEF`), so you can open that file next to this one.

This tutorial works with chart metrics on open subsets of ℝⁿ. It makes
no claim about maximal extensions. For a global example on a spacetime
manifold, see [the intrinsic Minkowski model](../PseudoRiemannian/Examples/PenroseMinkowski.lean).
Both examples build with `lake build`.

## 0. Conventions

| Item | Convention |
| --- | --- |
| Coordinates | `x : Fin n → ℝ`; for 4D spacetimes `x 0` is the time-like coordinate (`t` or `v`), then `x 1 = r`, `x 2 = θ`, `x 3 = φ` |
| Signature | `(-,+,+,+)`. Orthonormal coframes use `η = diag(s, 1, …, 1)` with `s = -1` (`sigDiag`, `OrthonormalCoframe n g (-1)`) |
| Partial derivative | `partialDeriv μ f x = fderiv ℝ f x (Pi.single μ 1)` |
| Christoffel | `Γ^ρ_{μν} = g^{ρσ} Γ_{σμν}` (`christoffel ρ μ ν`) |
| Riemann | `R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ}Γ^λ_{νσ} - Γ^ρ_{νλ}Γ^λ_{μσ}` (`riemann ρ σ μ ν`), the MTW / Wald sign convention |
| Ricci, scalar, Einstein | `R_{σν} = R^ρ_{σρν}`, `R = g^{σν}R_{σν}`, `G_{μν} = R_{μν} - ½ R g_{μν}` |
| Field equations | `G_{μν} + Λ g_{μν} = κ² T_{μν}` (the coupling is written `κ ^ 2`) |

The definitions are in `Basic/PartialDeriv.lean`, `Basic/Christoffel.lean`, `Basic/Riemann.lean`
and `Basic/CurvatureDefs.lean`. `PseudoRiemannian/MainResults.lean` lists the definitions a
reviewer has to trust.

The EF line element is

```
ds² = -(1 - 2M/r) dv² + 2 dv dr + r² dθ² + r² sin²θ dφ²
```

## 1. Choose an open domain

The domain is where you will prove that the metric is non-degenerate and smooth. Make it as large
as the formulas allow, because every later theorem is restricted to it.

```lean
def efDomain : Set (Fin 4 → ℝ) := {x | 0 < x 1 ∧ Real.sin (x 2) ≠ 0}
theorem isOpen_efDomain : IsOpen efDomain
```

`r > 0` keeps `2M/r` finite, and `sin θ ≠ 0` keeps `det g ≠ 0` (see step 3). Unlike
`schwarzschildDomain M`, there is **no** `r ≠ 2M` condition: the point of EF coordinates is that
they cover the horizon.

## 2. Write the components

Use `Matrix.of` with a `match` on the indices. Listing only the non-zero entries and ending with
`| _, _ => 0` keeps `simp` fast. Pattern-matching on literals also makes symmetry a one-liner
(`fin_cases μ <;> fin_cases ν <;> rfl`).

```lean
noncomputable def efMatrix (M : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν =>
    match μ, ν with
    | 0, 0 => -(1 - 2 * M / x 1)
    | 0, 1 => 1
    | 1, 0 => 1
    | 2, 2 => x 1 ^ 2
    | 3, 3 => x 1 ^ 2 * Real.sin (x 2) ^ 2
    | _, _ => 0
```

If your metric is diagonal, use `DiagonalMetric` (`Diagonal/Basic.lean`) instead. It comes with
closed-form curvature lemmas (`Diagonal/Curvature.lean`), and Schwarzschild, Reissner–Nordström,
FLRW and Kasner are all built that way.

## 3. Non-degeneracy and the `MetricField`

Expand the determinant along row 0 (`Matrix.det_succ_row_zero`, then
`Matrix.det_fin_three`), and package the result:

```lean
theorem efMatrix_det (M : ℝ) (x : Fin 4 → ℝ) :
    (efMatrix M x).det = -(x 1 ^ 4 * Real.sin (x 2) ^ 2)

noncomputable def efMetric (M : ℝ) : MetricField 4 where
  domain := efDomain
  isOpen_domain := isOpen_efDomain
  val := efMatrix M
  symm := fun x _ => efMatrix_isSymm M x
  det_ne_zero := ...
```

## 4. Regularity

Most curvature theorems need `g.IsSmooth 2` (and `IsSmooth 3` for the Bianchi identity). Prove
`IsSmooth k` for every `k` at once; each entry is a polynomial or quotient in coordinate
projections:

```lean
theorem efMetric_isSmooth (M : ℝ) (k : WithTop ℕ∞) : (efMetric M).IsSmooth k
```

Tip: coordinate projections are smooth via
`(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff`.

## 5. Curvature: three routes

1. **General coordinate route.** Compute the inverse matrix explicitly (prove
   `g * g⁻¹ = 1` and use `Matrix.inv_eq_right_inv`), then the partial derivatives of the
   components, then `christoffel`, `riemann`, `ricci`. `Solutions/PPWave.lean` is the template
   for a non-diagonal metric. Expect a few hundred lines for a metric with many non-zero
   Christoffel symbols.
2. **Frame route.** Give an `OrthonormalCoframe 3 g (-1)`, compute the Cartan connection and
   curvature forms, and use `OrthonormalCoframe.curvForm_eq_riemann` to get back to the
   coordinate Riemann tensor. Kerr is done this way (`Solutions/KerrTetrad.lean`,
   `Solutions/Kerr.lean`). For EF a regular coframe exists across the horizon:
   `e⁰ = ½(1 + F) dv - dr`, `e¹ = ½(1 - F) dv + dr`, `e² = r dθ`, `e³ = r sin θ dφ` with
   `F = 1 - 2M/r`. This is not formalized here.
3. **Chart-transition route** (used in the example). If your metric is a known metric in new
   coordinates, build a `ChartTransition g_new g_known` (`Basic/Atlas.lean`). That means giving a
   `C³` map with non-vanishing Jacobian determinant on an open overlap, together with the
   isometry `g_new = Jᵀ (g_known ∘ Φ) J`. The library then transports everything tensorially:
   `ChartTransition.einstein_eq`, `ricci_eq`, `scalarCurvature_eq`, `kretschmann_eq`,
   `einstein_field_eq_iff`.

For EF the map is `Φ(v, r, θ, φ) = (v - r - 2M log|r - 2M|, r, θ, φ)` on
`schwarzschildDomain M` (that is, `r ≠ 2M`). Mathlib's `Real.log` is `log |·|`, so one formula
covers both the exterior and the interior.

```lean
noncomputable def efTransition (M : ℝ) : ChartTransition (efMetric M) (schwarzschild M)
theorem jacobian_efToSchwarzschild ...           -- explicit Jacobian
theorem efMetric_einstein_zero (hx : x ∈ schwarzschildDomain M) (μ ν) :
    (efMetric M).einstein μ ν x = 0
theorem efMetric_kretschmann (hx : x ∈ schwarzschildDomain M) :
    (efMetric M).kretschmann x = 48 * M ^ 2 / (x 1) ^ 6
```

The vacuum equations are proved only on the overlap, **not on the horizon**. To cover `r = 2M`
you would need the general or frame route, or a continuity argument for the Einstein tensor.
The module docstring says this explicitly. Write your docstrings to the same standard: state
exactly which set a result holds on.

## 6. Non-vacuity and the audit

A theorem with an unsatisfiable hypothesis is vacuous. For every new metric, prove at least one
statement showing that the domain is inhabited and does what you claim. For EF, the horizon
point is in the new domain but not in the Schwarzschild one, and the metric stays
non-degenerate there:

```lean
theorem horizon_mem_efDomain (hM : 0 < M) :
    ![0, 2 * M, Real.pi / 2, 0] ∈ efDomain ∧ ![0, 2 * M, Real.pi / 2, 0] ∉ schwarzschildDomain M
theorem efMetric_horizon (hM : M ≠ 0) (hx : x 1 = 2 * M) :
    (efMetric M).val x 0 0 = 0 ∧ ((efMetric M).val x).det = -(16 * M ^ 4 * Real.sin (x 2) ^ 2)
```

More examples live in `PseudoRiemannian/Test/Instantiation.lean`.

Finally, register the module and its headline theorems:

1. Import the module from `PseudoRiemannian.lean`, or from the relevant umbrella file, so that
   `lake build` builds it. (The tutorial example itself is an exception: it is not part of the
   library API, so it is imported only from `PseudoRiemannian/Test/Audit.lean`, which CI builds.)
   Declarations belong in leaf modules: an umbrella file (`X.lean` next to an `X/` directory) must
   contain only imports and comments, which `scripts/kernel_replay.py` checks.
2. Append `#print axioms PseudoRiemannian.<name>` lines at the **end** of
   `PseudoRiemannian/Test/Audit.lean`, and raise the floor in `.github/workflows/ci.yml`
   (`assert len(matches) >= N`) to the new count.
3. Check locally:

```
lake build
lake build PseudoRiemannian.Test.Audit PseudoRiemannian.Test.FullAudit
python3 scripts/paper_numbers.py --audit-log <saved build output>
```

`Test/FullAudit` checks every constant of every `PseudoRiemannian` module, not just the listed
ones, for non-standard axioms. CI also rejects the usual escape hatches (see the hygiene step in
`ci.yml`) and raised heartbeat limits. If a proof is slow, split it into lemmas rather than
raising limits.
