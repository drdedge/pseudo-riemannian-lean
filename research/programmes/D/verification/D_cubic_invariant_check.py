"""Programme D: cubic curvature-operator invariant of Kerr (exact symbolic check).

Checks, for the Carter-frame Riemann table used by the Lean library (`kerrFrameR`,
`Solutions/Kerr.lean`), with eta = diag(-1, 1, 1, 1):

  O[(a,b),(c,d)] = eta_a eta_b R_{abcd}      (curvature operator on index pairs)
  tr O^2 = R_{abcd} R^{abcd} = 48 (I^2 - J^2)  (Kretschmann, library value)
  tr O^3 = R^{ab}_{cd} R^{cd}_{ef} R^{ef}_{ab} = 96 (I^3 - 3 I J^2)

and the polynomial inequality used for the ring obstruction:

  15 t^3 - 59 t^2 u + 61 t u^2 + 7 u^3 >= 0 for t, u >= 0, i.e.
  (t+u)^3 <= 8 (t-u)^2 (t+u) + 8 t (t-3u)^2   with t = I^2, u = J^2.

Independently, it recomputes tr O^2 and tr O^3 directly from the Boyer-Lindquist metric at
exact rational sample points (Riemann tensor from Christoffel symbols, no frame).

Run: python D_cubic_invariant_check.py   (SymPy is in the user site; `-I` would hide it)
"""
import itertools
import sympy as sp

PASS = []


def check(name, ok):
    PASS.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + name)


I, J = sp.symbols('I J', real=True)

# Upper-triangular table, exactly as `kerrFrameRUpper`.
upper = {
    (0, 1, 0, 1): -2 * I, (0, 1, 2, 3): 2 * J,
    (0, 2, 0, 2): I, (0, 2, 1, 3): J,
    (0, 3, 0, 3): I, (0, 3, 1, 2): -J,
    (1, 2, 0, 3): -J, (1, 2, 1, 2): -I,
    (1, 3, 0, 2): J, (1, 3, 1, 3): -I,
    (2, 3, 0, 1): 2 * J, (2, 3, 2, 3): 2 * I,
}


def sgn(p, q):
    return 1 if p < q else (-1 if q < p else 0)


def R(p, q, c, d):
    return sgn(p, q) * sgn(c, d) * upper.get((min(p, q), max(p, q), min(c, d), max(c, d)), 0)


eta = [-1, 1, 1, 1]
pairs = list(itertools.product(range(4), range(4)))
O = sp.Matrix(16, 16, lambda i, j: eta[pairs[i][0]] * eta[pairs[i][1]] *
              R(*pairs[i], *pairs[j]))

tr2 = sp.expand((O * O).trace())
tr3 = sp.expand((O * O * O).trace())
print("tr O^2 =", tr2)
print("tr O^3 =", tr3)
check("tr O^2 = 48 (I^2 - J^2)", sp.expand(tr2 - 48 * (I**2 - J**2)) == 0)
c3 = sp.Rational(96)
check("tr O^3 = 96 (I^3 - 3 I J^2)", sp.expand(tr3 - c3 * (I**3 - 3 * I * J**2)) == 0)

# Polynomial inequality.
t, u = sp.symbols('t u', nonnegative=True)
poly = sp.expand(8 * (t - u)**2 * (t + u) + 8 * t * (t - 3 * u)**2 - (t + u)**3)
check("8(t-u)^2(t+u) + 8t(t-3u)^2 - (t+u)^3 = 15t^3 - 59t^2u + 61tu^2 + 7u^3",
      sp.expand(poly - (15 * t**3 - 59 * t**2 * u + 61 * t * u**2 + 7 * u**3)) == 0)
# 15t^2 - 59tu + 61u^2 is positive definite (discriminant 59^2 - 4*15*61 < 0).
check("discriminant 59^2 - 4*15*61 < 0", 59**2 - 4 * 15 * 61 < 0)

# Independent recomputation from the BL metric at exact points.
tt, r, th, ph = sp.symbols('t r theta phi', real=True)
X = [tt, r, th, ph]


def bl_metric(M, a):
    S = r**2 + a**2 * sp.cos(th)**2
    D = r**2 - 2 * M * r + a**2
    g = sp.zeros(4, 4)
    g[0, 0] = -(1 - 2 * M * r / S)
    g[0, 3] = g[3, 0] = -2 * M * a * r * sp.sin(th)**2 / S
    g[1, 1] = S / D
    g[2, 2] = S
    g[3, 3] = (r**2 + a**2 + 2 * M * a**2 * r * sp.sin(th)**2 / S) * sp.sin(th)**2
    return g


def invariants_at(M, a, r0, cth, sth):
    g = bl_metric(M, a)
    gi = g.inv()
    dg = [[[sp.diff(g[i, j], X[k]) for k in range(4)] for j in range(4)] for i in range(4)]
    Gam = [[[sum(gi[l, s] * (dg[s][m][n] + dg[s][n][m] - dg[m][n][s]) for s in range(4)) / 2
             for n in range(4)] for m in range(4)] for l in range(4)]
    sub = {r: r0}

    def ev(e):
        e = e.subs(sub)
        e = e.subs({sp.sin(th): sth, sp.cos(th): cth})
        return sp.radsimp(sp.together(sp.expand_trig(e)))

    # Riemann R^l_{m n s} = d_n Gam^l_{m s} - d_s Gam^l_{m n} + Gam^l_{n k} Gam^k_{m s} - ...
    Gv = [[[ev(Gam[l][m][n]) for n in range(4)] for m in range(4)] for l in range(4)]
    dGv = [[[[ev(sp.diff(Gam[l][m][n], X[k])) for k in range(4)] for n in range(4)]
             for m in range(4)] for l in range(4)]
    giv = gi.applyfunc(ev)
    gv = g.applyfunc(ev)
    Rup = {}
    for l, m, n, s in itertools.product(range(4), repeat=4):
        val = dGv[l][m][s][n] - dGv[l][m][n][s]
        val += sum(Gv[l][n][k] * Gv[k][m][s] - Gv[l][s][k] * Gv[k][m][n] for k in range(4))
        Rup[l, m, n, s] = sp.simplify(val)
    Rlow = {(i, m, n, s): sp.simplify(sum(gv[i, l] * Rup[l, m, n, s] for l in range(4)))
            for i, m, n, s in itertools.product(range(4), repeat=4)}
    # Op[(a,b),(c,d)] = g^{ap} g^{bq} R_{pqcd}
    Op = sp.Matrix(16, 16, lambda i, j: sp.simplify(sum(
        giv[pairs[i][0], p] * giv[pairs[i][1], q] * Rlow[p, q, pairs[j][0], pairs[j][1]]
        for p in range(4) for q in range(4))))
    return sp.simplify((Op * Op).trace()), sp.simplify((Op * Op * Op).trace())


def IJ(M, a, r0, cth):
    S = r0**2 + a**2 * cth**2
    return (M * r0 * (r0**2 - 3 * a**2 * cth**2) / S**3,
            M * a * cth * (3 * r0**2 - a**2 * cth**2) / S**3)


points = [
    (sp.Rational(1), sp.Rational(1, 2), sp.Rational(3), sp.Rational(3, 5), sp.Rational(4, 5)),
    (sp.Rational(9, 8), sp.Rational(1), sp.Rational(1, 3), sp.Rational(5, 13), sp.Rational(12, 13)),
    # negative sheet r < 0, southern hemisphere cos(theta) < 0, M < 0 allowed by the Lean statement
    (sp.Rational(-2, 3), sp.Rational(5, 2), sp.Rational(-1, 2), sp.Rational(-3, 5), sp.Rational(4, 5)),
]
for (M, a, r0, cth, sth) in points:
    k2, k3 = invariants_at(M, a, r0, cth, sth)
    Iv, Jv = IJ(M, a, r0, cth)
    check(f"BL tr Op^2 at M={M}, a={a}, r={r0}, cos={cth}",
          sp.simplify(k2 - 48 * (Iv**2 - Jv**2)) == 0)
    check(f"BL tr Op^3 at M={M}, a={a}, r={r0}, cos={cth}",
          sp.simplify(k3 - c3 * (Iv**3 - 3 * Iv * Jv**2)) == 0)

print(f"{sum(PASS)}/{len(PASS)} checks pass")
