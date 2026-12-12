#!/usr/bin/env python3
"""Exact pointwise checks for the full-shift ADM evolution and constraints.

Compute spacetime curvature from metric derivatives, independently of the
slice decomposition. Use two points, both normal signs and a manufactured
Lorentzian stress tensor. Also perturb that tensor to test the residuals away
from solutions. The sampled source is not a model of a specific matter field.
"""

from itertools import product

import sympy as sp


def geometry(metric, coords, point):
    """Return metric, connection, covariant Riemann and Ricci at one point.

    The second derivative formula for R_abcd avoids differentiating the
    inverse metric and does not use the ADM connection decomposition.
    """
    n = len(coords)
    idx = range(n)
    g = metric.xreplace(point)
    inv = g.inv()
    first = [metric.diff(u) for u in coords]
    dg = [d.xreplace(point) for d in first]
    dd = [[d.diff(u).xreplace(point) for u in coords] for d in first]
    lower = {(i, j): sp.Matrix([
        (dg[i][a, j] + dg[j][a, i] - dg[a][i, j]) / 2 for a in idx
    ]) for i, j in product(idx, repeat=2)}
    gamma = {ij: inv * v for ij, v in lower.items()}
    r = {}
    for a, b, c, d in product(idx, repeat=4):
        r[a, b, c, d] = (
            (dd[b][c][a, d] + dd[a][d][b, c]
             - dd[a][c][b, d] - dd[b][d][a, c]) / 2
            + lower[b, c].dot(gamma[a, d]) - lower[b, d].dot(gamma[a, c])
        )
    ric = sp.Matrix(n, n, lambda b, d: sum(
        inv[a, c] * r[a, b, c, d] for a, c in product(idx, repeat=2)))
    return g, gamma, r, ric


def check(name, actual, expected):
    if actual != expected:
        raise AssertionError(f"{name}: difference = {actual - expected}")
    print(f"  [OK] {name}")


def lie(beta, coords, tensor):
    jac = beta.jacobian(coords)
    return sum((b * tensor.diff(u) for b, u in zip(beta, coords)), sp.zeros(3)) + (
        jac.T * tensor + tensor * jac)


def run(point):
    t, x, y, z = coords = sp.symbols("t x y z")
    spatial = coords[1:]
    at = dict(zip(coords, point))
    I = range(3)
    N = 2 + t + x + y * z + z**2
    B = sp.Matrix([1 + t * x + y, -1 + x + y - z, 2 + x * z + t + y])
    # Triangular coframe with nonzero constant determinant. The slice is
    # positive definite and has off-diagonal, time-dependent coefficients.
    A = sp.Matrix([[1, x + y + t, z - t], [0, 2, 1 + y * t + x], [0, 0, 1]])
    H = A.T * A
    K = (H.diff(t) - lie(B, spatial, H)) / (2 * N)
    h, gamma, _, ric = geometry(H, spatial, at)
    lapse, beta, k = [obj.xreplace(at) for obj in (N, B, K)]
    inv = h.inv()
    kh = inv * k
    k2 = k * kh
    trace = kh.trace()
    kdot = K.diff(t).xreplace(at)
    lie_k = lie(B, spatial, K).xreplace(at)
    dN = sp.Matrix([N.diff(u).xreplace(at) for u in spatial])
    hess = sp.hessian(N, spatial).xreplace(at) - sp.Matrix(
        3, 3, lambda i, j: dN.dot(gamma[i, j]))
    dk = [K.diff(u).xreplace(at) for u in spatial]
    # D^j K_ji - D_i tr K. Metric compatibility lets us take D_i before tracing.
    def cov(a, b, c):
        return (dk[a][b, c] - gamma[a, b].dot(k[:, c])
                - gamma[a, c].dot(k[b, :]))
    momentum = sp.Matrix([sum(inv[a, b] * (cov(a, b, i) - cov(i, a, b))
                              for a, b in product(I, repeat=2)) for i in I])
    advection = sum((beta[a] * dk[a] for a in I), sp.zeros(3))
    for name, term in [("advection", advection), ("shift gradient", lie_k - advection),
                       ("lapse Hessian", hess), ("time derivative", kdot),
                       ("slice Ricci", ric), ("momentum", momentum),
                       ("trace term", trace * k), ("quadratic term", k2)]:
        if term.is_zero_matrix:
            raise AssertionError(f"degenerate fixture: {name} vanishes")
    if lapse <= 0:
        raise AssertionError("fixture outside positive-lapse chart")

    normal = sp.Matrix([1, *(-beta)]) / lapse
    for sign in (1, -1):
        print(f"Point {point}, normal sign {sign}")
        metric = sp.diag(sign * N**2, H)
        frame = sp.eye(4)
        frame[1:, 0] = B
        g, conn, curvature, ric4 = geometry(frame.T * metric * frame, coords, at)
        inv4 = g.inv()
        einstein = ric4 - (inv4 * ric4).trace() * g / 2
        # Derive K by projecting the ambient connection rather than
        # substituting its definition into the kinematic equation.
        projected = sp.Matrix(3, 3, lambda i, j: -sign * lapse * conn[i + 1, j + 1][0])
        check("metric evolution", H.diff(t).xreplace(at),
              lie(B, spatial, H).xreplace(at) + 2 * lapse * projected)
        rnormal = sp.Matrix(3, 3, lambda i, j: sum(
            normal[a] * normal[b] * curvature[a, i + 1, b, j + 1]
            for a, b in product(range(4), repeat=2)))
        check("normal curvature", rnormal,
              -(kdot - lie_k) / lapse + k2 - sign * hess / lapse)
        check("spatial Ricci", ric4[1:, 1:],
              ric + sign * (rnormal + k2 - trace * k))
        ham = -sign * (inv * ric).trace() + trace**2 - (kh * kh).trace()
        check("Hamiltonian constraint", 2 * normal.dot(einstein * normal), ham)
        check("momentum constraint", (einstein * normal)[1:, :], momentum)
        if sign == 1:
            continue
        cosm, coupling = sp.Rational(3, 7), sp.Rational(5, 3)
        source = (einstein + cosm * g) / coupling**2
        perturb = sp.Matrix([[1, 2, 0, 1], [2, 0, 1, 0], [0, 1, 3, 0], [1, 0, 0, -1]])
        for label, T in [("on shell", source), ("off shell", source + perturb)]:
            residual = einstein + cosm * g - coupling**2 * T
            reverse = residual - g * (inv4 * residual).trace() / 2
            matter = cosm * h + coupling**2 * (T[1:, 1:] - h * (inv4 * T).trace() / 2)
            if matter.is_zero_matrix or not (inv4 * T).trace():
                raise AssertionError("degenerate matter fixture")
            rhs = lie_k + hess + lapse * (matter - ric + 2 * k2 - trace * k)
            check(f"evolution residual ({label})", kdot - rhs, lapse * reverse[1:, 1:])
            check(f"Hamiltonian residual ({label})", normal.dot(residual * normal),
                  ham / 2 - cosm - coupling**2 * normal.dot(T * normal))
            check(f"momentum residual ({label})", (residual * normal)[1:, :],
                  momentum - coupling**2 * (T * normal)[1:, :])


if __name__ == "__main__":
    run((0, 0, 0, 0))
    run((1, -1, sp.Rational(1, 2), 1))
    print("ALL ADM CHECKS PASSED!")
