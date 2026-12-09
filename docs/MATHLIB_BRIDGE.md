# Bridge to Mathlib's Levi-Civita connection: status and gap analysis

**Status: not formalized.** This note records what a formal bridge would state, what Mathlib
provides at the pinned revision (`fc4f59e5`, Lean `v4.36.0`), and what is missing. No Lean code
in this repository currently depends on Mathlib's connection API.

## What the bridge should say

The library defines the Christoffel symbols of a chart metric `g : MetricField n` by the
coordinate formula (`Basic/Christoffel.lean`):

```
Γ^ρ_{μν}(x) = g^{ρσ}(x) · ½ (∂_μ g_{σν} + ∂_ν g_{σμ} - ∂_σ g_{μν})(x)
```

Everything else (`riemann`, `ricci`, `einstein`, the Cartan forms) is built on this formula. A
bridge would check it against an independent, coordinate-free definition. For a
**positive-definite** `g` that is smooth on its open domain `U`, the target statement is:

> Let `∇` be Mathlib's `CovariantDerivative.leviCivitaConnection` for the Riemannian metric on
> the manifold `U` induced by `g`. Then for coordinate vector fields,
> `∇_{∂_μ} ∂_ν (x) = ∑_ρ Γ^ρ_{μν}(x) ∂_ρ`, with `Γ = g.christoffel`.

The natural proof does not compute Mathlib's construction directly. Instead:

1. Define the candidate `∇_X Y := DY·X + Γ(X, Y)` on `U`, where `Γ` comes from
   `g.christoffel`.
2. Show that it is a `CovariantDerivative` (Leibniz rule and additivity) and that it is
   torsion-free and metric-compatible, i.e. `IsLeviCivitaConnection`. Torsion-freeness is the
   symmetry `Γ^ρ_{μν} = Γ^ρ_{νμ}` (`MetricField.christoffel_symm`). Compatibility is the
   coordinate identity `∂_λ g_{μν} = Γ_{μλν} + Γ_{νλμ}` (`MetricField.metric_compatibility`,
   `partialDeriv_val_eq_christoffel` in `Basic/Christoffel.lean`). Both are already in the
   library.
3. Conclude with `CovariantDerivative.IsLeviCivitaConnection.uniqueness`: the two connections
   agree on differentiable vector fields.

## What Mathlib provides (at `fc4f59e5`)

* `Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/Basic.lean`: `CovariantDerivative`
  (bundled, global) on a vector bundle over a manifold with corners, and
  `IsCovariantDerivativeOn`.
* `.../CovariantDerivative/Torsion.lean` and `.../Metric.lean`: torsion and compatibility with a
  bundle metric.
* `.../CovariantDerivative/LeviCivita.lean`:
  * `IsLeviCivitaConnection`;
  * the Koszul formula `IsLeviCivitaConnection.apply_eq`;
  * `IsLeviCivitaConnection.uniqueness`;
  * the construction `leviCivitaConnection` with its characterizing inner-product identity.

  The file notes that smoothness of the connection is left to future work.
* `Mathlib/Topology/VectorBundle/Riemannian.lean`: `RiemannianMetric` and `RiemannianBundle`.
  These are fibrewise inner products with `pos : 0 < inner b v v` for `v ≠ 0`, plus continuity
  and von Neumann boundedness conditions.
* `Mathlib/Geometry/Manifold/VectorBundle/Riemannian.lean` and `Geometry/Manifold/Riemannian/`:
  `IsContMDiffRiemannianBundle`, `ContMDiffRiemannianMetric`, `IsRiemannianManifold`.

## What is missing

1. **Indefinite signature.** Mathlib's metrics are inner products (`pos` is a field of
   `RiemannianMetric`). There is no pseudo-Riemannian or Lorentzian metric, and no
   Levi-Civita connection for one. A bridge can therefore only validate the library's
   definitions for `s = +1` metrics. That is still useful: the Christoffel formula is
   signature-independent, so agreement for Riemannian metrics is evidence for the shared
   formula. It is not a check of any Lorentzian-specific statement.
2. **No Christoffel symbols or curvature in Mathlib.** At this revision there is no
   coordinate expression of a connection in a chart and no Riemann curvature tensor of a
   `CovariantDerivative`. So the bridge can reach the connection level only.
   `riemann`/`ricci` cannot be compared with anything in Mathlib yet.
3. **Modelling an open set as a manifold with the right fibres.** The library's coordinates are
   `Fin n → ℝ` (sup norm), and its domains are open subsets `U`. The bridge needs:
   * the manifold structure on `U` (via `TopologicalSpace.Opens` and the model `𝓘(ℝ, Fin n → ℝ)`);
   * a `RiemannianBundle` instance on its tangent bundle whose inner product is `g`, not the
     ambient norm. Mathlib warns about exactly this diamond: build through
     `RiemannianMetric`/`Core` and do not put an inner-product structure on `Fin n → ℝ`;
   * proofs of `continuousAt` and `isVonNBounded` from positive-definiteness and continuity of
     `g`. This needs a uniform lower bound for `g` on compact neighbourhoods.
4. **Regularity translation.** The library states `g.IsSmooth k` as `ContDiffOn` of each
   entry on `g.domain`. Mathlib's statements use `MDifferentiable`/`ContMDiff` of sections of
   the tangent bundle. For an open subset of a normed space these agree, but the API glue
   (tangent bundle of `Opens`, trivialisation `TangentSpace I x = E`, `mfderiv = fderiv`) has to
   be assembled.
5. **Coordinate vector fields.** `∂_μ` must be written as a section `Π x : U, TangentSpace I x`
   and shown to be `MDifferentiable`, so that `uniqueness` applies. The candidate connection
   from step 1 must be proved `MDifferentiable` in the required arguments.

## Rough size estimate

| Piece | Estimate |
| --- | --- |
| Manifold/bundle setup on `U`, `RiemannianBundle` from a positive-definite `MetricField` (items 3–4) | 300–600 lines; the main risk is instance diamonds |
| Candidate connection as a `CovariantDerivative` (Leibniz, additivity) | 150–300 lines |
| Torsion-free and metric compatibility from `christoffel` (mostly algebra the library already has) | 100–200 lines |
| Final comparison via `uniqueness` on coordinate fields | about 100 lines |

The work is self-contained and could live in a separate module (or in `bridge-physlib/`-style
packaging) so that it cannot destabilise the core build when Mathlib's connection API changes.
Because this API is young (2025) and still moving, it is reasonable to wait for the smoothness
results announced in `LeviCivita.lean` before starting.
