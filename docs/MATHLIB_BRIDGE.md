# Comparing chart derivatives with Mathlib’s Levi-Civita connection

The comparison is local to a positive-definite chart. The input is a
`MetricField n` whose matrix entries are C¹ on its open domain and whose
values are positive definite there. For each chart point, the proof constructs
a Riemannian metric on the ambient tangent bundle that agrees with those entries
on a neighborhood. On that neighborhood Mathlib’s connection has the chart
Christoffel symbols, and agrees with `covDerivVector` for every vector field
whose components are differentiable at the point of evaluation.

The endpoint is
[`MetricField.exists_local_leviCivitaConnection`](../PseudoRiemannian/MathlibBridgeLocal.lean).
Here is a way to inspect its statement and foundational dependencies.

```lean
import PseudoRiemannian.MathlibBridgeLocal

open PseudoRiemannian
#check MetricField.exists_local_leviCivitaConnection
#print axioms MetricField.exists_local_leviCivitaConnection
```

## How the proof works

1. **Recover the coefficients.** [MathlibBridge.lean](../PseudoRiemannian/MathlibBridge.lean)
   starts with an ambient C¹ Riemannian metric whose coordinate Gram matrix agrees
   with the input. The constant coordinate fields have vanishing Lie brackets.
   Applying the Koszul formula from Mathlib to three such fields gives the
   Christoffel symbols of the first kind. Multiplying by the inverse Gram matrix
   recovers `christoffel`. Expansion of a differentiable field in the coordinate
   basis and the Leibniz rule give `leviCivitaConnection_eq_covDerivVector`.
2. **Construct the ambient metric.** [MathlibBridgeMetric.lean](../PseudoRiemannian/MathlibBridgeMetric.lean)
   constructs the continuous bilinear forms from a global C¹ positive-definite
   matrix field. Compactness of the unit sphere gives the bound needed for the
   Riemannian bundle. The new inner product lives on tangent fibres, preserving the
   existing norm on the coordinate vector space. The induced connection theorems
   no longer need a Gram-matrix agreement hypothesis.
3. **Work inside any open chart.** [MathlibBridgeLocal.lean](../PseudoRiemannian/MathlibBridgeLocal.lean)
   chooses a Euclidean ball about x inside the domain. A smooth bump f takes values
   in [0,1], equals one near x and vanishes outside the ball. The map
   r(y) = (1 − f(y)) x + f(y) y stays in the domain by convexity. The ambient
   coefficients are g(r(y)). A tensor pullback would introduce derivatives of r
   and become degenerate where r is constant. Sampling coefficients instead
   preserves positive definiteness. On the neighborhood where r is the identity,
   locality of the Christoffel symbols gives the desired comparison.

## Scope

The ambient extension may depend on the chosen point. This proves equality of
the connection coefficients and vector covariant derivatives locally. It does
not construct a global intrinsic connection on an atlas, compare curvature
operators with Mathlib, or transfer a Lorentzian metric into a positive-definite
Riemannian bundle. Kerr and other Lorentzian results continue to use the
chart calculus directly.
