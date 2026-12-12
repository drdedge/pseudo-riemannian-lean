"""Programme D: independent SymPy checks (Kerr principal null geodesics, K = 0 paths,
tidal tensor along principal null directions).

Run:  python -I research/programmes/D/verification/D_kerr_geodesics_check.py
(with -I, the user site-packages directory is appended below so SymPy is found).

Evidence levels (see research/README.md):
  [EXACT-SYMBOLIC]   identity checked as a rational-function identity in all variables
  [EXACT-POINTS]     identity checked in exact rational arithmetic at sample points
  [NUMERIC]          floating point only
Everything here is independent of the Lean code: the metric is typed in from the
Boyer-Lindquist line element, not from the Lean coframe.
"""
import site
import sys

sys.path.append(site.getusersitepackages())

import sympy as sp  # noqa: E402

t, r, th, ph = sp.symbols("t r theta phi", real=True)
M, a, E, eps = sp.symbols("M a E epsilon", real=True)
X = [t, r, th, ph]
Sig = r**2 + a**2 * sp.cos(th) ** 2
Del = r**2 - 2 * M * r + a**2
s2 = sp.sin(th) ** 2
g = sp.zeros(4, 4)
g[0, 0] = -(1 - 2 * M * r / Sig)
g[0, 3] = g[3, 0] = -2 * M * a * r * s2 / Sig
g[1, 1] = Sig / Del
g[2, 2] = Sig
g[3, 3] = ((r**2 + a**2) ** 2 - Del * a**2 * s2) * s2 / Sig
ginv = sp.simplify(g.inv())

results = []


def record(name, ok, level):
    results.append((name, bool(ok), level))
    print(f"[{'PASS' if ok else 'FAIL'}] {level:16s} {name}")


# Christoffel symbols of the first kind Gamma_{s m n}
def dg(i, j, k):
    return sp.diff(g[i, j], X[k])


GamL = [[[sp.Rational(1, 2) * (dg(n, s, m) + dg(m, s, n) - dg(m, n, s)) for n in range(4)]
         for m in range(4)] for s in range(4)]

# ---------------------------------------------------------------- 1. principal null geodesics
# velocity (E (r^2+a^2)/Delta, eps E, 0, a E/Delta), eps^2 = 1; r' = eps E so d/dlam = eps E d/dr
v = [E * (r**2 + a**2) / Del, eps * E, 0, a * E / Del]
acc = [eps * E * sp.diff(vi, r) for vi in v]
low = []
for s in range(4):
    expr = sum(g[s, k] * acc[k] for k in range(4))
    expr += sum(GamL[s][m][n] * v[m] * v[n] for m in range(4) for n in range(4))
    expr = sp.simplify(sp.expand(expr).subs(eps**2, 1))
    low.append(expr)
record("principal null congruence satisfies lowered geodesic eqs (all theta0, eps=+-1)",
       all(sp.simplify(e) == 0 for e in low), "EXACT-SYMBOLIC")
null = sp.simplify(sum(g[m, n] * v[m] * v[n] for m in range(4) for n in range(4)).subs(eps**2, 1))
record("principal null congruence is null", null == 0, "EXACT-SYMBOLIC")
# covariant momenta: p_t = -E, p_phi = a E sin^2 theta0 (so L = a E sin^2 theta0)
p = [sp.simplify(sum(g[m, n] * v[n] for n in range(4))) for m in range(4)]
record("p_t = -E", sp.simplify(p[0] + E) == 0, "EXACT-SYMBOLIC")
record("p_phi = a E sin^2(theta)", sp.simplify(p[3] - a * E * s2) == 0, "EXACT-SYMBOLIC")

# ---------------------------------------------------------------- 2. equatorial L = aE
# Equatorial null geodesics with L = a E, Q = 0: radial potential R = E^2 r^4 so (r^2 r')^2 = E^2 r^4.
L, Q = sp.symbols("L Q", real=True)
Rpot = (E * (r**2 + a**2) - a * L) ** 2 - Del * ((L - a * E) ** 2 + Q)
record("equatorial L = aE, Q = 0: R(r) = E^2 r^4", sp.expand(Rpot.subs({L: a * E, Q: 0}) - E**2 * r**4) == 0,
       "EXACT-SYMBOLIC")
# BL first-order equations at theta = pi/2 reproduce the principal null velocity
tdot = ((r**2 + a**2) * (E * (r**2 + a**2) - a * L) / Del - a * (a * E - L)) / r**2
phdot = (a * (E * (r**2 + a**2) - a * L) / Del - (a * E - L)) / r**2
record("equatorial L=aE: dt/dlam = E(r^2+a^2)/Delta",
       sp.simplify(tdot.subs(L, a * E) - E * (r**2 + a**2) / Del) == 0, "EXACT-SYMBOLIC")
record("equatorial L=aE: dphi/dlam = aE/Delta",
       sp.simplify(phdot.subs(L, a * E) - a * E / Del) == 0, "EXACT-SYMBOLIC")

# ---------------------------------------------------------------- 3. explicit partial derivatives
# (the formulas proved in Lean, KerrGeodesics.lean, section `BLDerivatives`)
c, s = sp.cos(th), sp.sin(th)
lean_derivs = {
    ("r", 0, 0): 2 * M * (a**2 * c**2 - r**2) / Sig**2,
    ("th", 0, 0): 4 * M * r * a**2 * c * s / Sig**2,
    ("r", 0, 3): -2 * M * a * s**2 * (a**2 * c**2 - r**2) / Sig**2,
    ("th", 0, 3): -4 * M * a * r * s * c * (r**2 + a**2) / Sig**2,
    ("r", 1, 1): (2 * r * Del - Sig * (2 * r - 2 * M)) / Del**2,
    ("th", 1, 1): -2 * a**2 * c * s / Del,
}
for (var, i, j), formula in lean_derivs.items():
    d = sp.diff(g[i, j], r if var == "r" else th)
    record(f"d_{var} g_{i}{j} formula", sp.simplify(d - formula) == 0, "EXACT-SYMBOLIC")
# g_33 derivatives (written in Lean with A = (r^2+a^2)^2 - Delta a^2 s^2)
A = (r**2 + a**2) ** 2 - Del * a**2 * s**2
dA_r = 4 * r * (r**2 + a**2) - (2 * r - 2 * M) * a**2 * s**2
dA_th = -Del * a**2 * 2 * s * c
f33_r = (dA_r * s**2 * Sig - A * s**2 * 2 * r) / Sig**2
f33_th = ((dA_th * s**2 + A * 2 * s * c) * Sig - A * s**2 * (-2 * a**2 * c * s)) / Sig**2
record("d_r g_33 formula", sp.simplify(sp.diff(g[3, 3], r) - f33_r) == 0, "EXACT-SYMBOLIC")
record("d_th g_33 formula", sp.simplify(sp.diff(g[3, 3], th) - f33_th) == 0, "EXACT-SYMBOLIC")

# ---------------------------------------------------------------- 4. curvature along the PNDs
# Riemann R_{abcd} from the BL metric, evaluated in exact arithmetic at sample points.
print("computing Riemann tensor (BL) ...")
Gam = [[[sp.simplify(sum(ginv[l, s_] * GamL[s_][m][n] for s_ in range(4))) for n in range(4)]
        for m in range(4)] for l in range(4)]


def riem_up(l_, s_, m, n):  # R^l_{s m n}
    e = sp.diff(Gam[l_][n][s_], X[m]) - sp.diff(Gam[l_][m][s_], X[n])
    e += sum(Gam[l_][m][k] * Gam[k][n][s_] - Gam[l_][n][k] * Gam[k][m][s_] for k in range(4))
    return e


Rup = {}
for l_ in range(4):
    for s_ in range(4):
        for m in range(4):
            for n in range(m + 1, 4):
                Rup[(l_, s_, m, n)] = riem_up(l_, s_, m, n)


def Rup_full(l_, s_, m, n):
    if m == n:
        return 0
    if m < n:
        return Rup[(l_, s_, m, n)]
    return -Rup[(l_, s_, n, m)]


sample = [
    {M: 1, a: sp.Rational(1, 2), r: sp.Rational(1, 7), th: sp.acos(sp.Rational(3, 5))},
    {M: sp.Rational(9, 8), a: 1, r: sp.Rational(2, 5), th: sp.acos(sp.Rational(5, 13))},
    {M: 1, a: sp.Rational(3, 4), r: 5, th: sp.acos(sp.Rational(-8, 17))},
    {M: 2, a: 1, r: sp.Rational(-3, 2), th: sp.acos(sp.Rational(7, 25))},
]
for k_, pt in enumerate(sample):
    gnum = g.subs(pt)
    Rnum = {}
    for key in Rup:
        # exact evaluation: expand_trig turns cos(2 acos(q)) etc. into rationals; no nsimplify
        # (nsimplify guesses closed forms and produced spurious radicals in an earlier run)
        Rnum[key] = sp.radsimp(sp.simplify(sp.expand_trig(Rup[key].subs(pt))))

    def RL(a_, b_, c_, d_):  # R_{abcd} = g_{a l} R^l_{bcd}
        return sum(gnum[a_, l_] * (0 if c_ == d_ else (Rnum[(l_, b_, c_, d_)] if c_ < d_ else -Rnum[(l_, b_, d_, c_)]))
                   for l_ in range(4))

    for e_ in (1, -1):
        vv = [sp.simplify(sp.S(x).subs(pt).subs(eps, e_).subs(E, 1)) for x in v]
        vlow = [sum(gnum[m, n] * vv[n] for n in range(4)) for m in range(4)]
        T = sp.Matrix(4, 4, lambda i, j: sum(RL(i, b_, j, d_) * vv[b_] * vv[d_] for b_ in range(4) for d_ in range(4)))
        # T must be f * l_a l_c; find f from a nonzero entry
        f = sp.simplify(T[0, 0] / (vlow[0] * vlow[0]))
        ok = all(sp.simplify(T[i, j] - f * vlow[i] * vlow[j]) == 0 for i in range(4) for j in range(4))
        # f must equal -2 I * (Sigma/Delta)  [frame: T = -2I lflat lflat; l = sqrt(Sigma/Delta) (e0 + eps e1)]
        Inum = (M * r * (r**2 - 3 * a**2 * sp.cos(th) ** 2) / Sig**3).subs(pt)
        Snum, Dnum = Sig.subs(pt), Del.subs(pt)
        okf = sp.simplify(f + 2 * Inum) == 0
        if not ok:
            print("  residual T - f l l:", sp.Matrix(4, 4, lambda i, j: sp.simplify(T[i, j] - f * vlow[i] * vlow[j])))
            print("  v =", vv, " vlow =", vlow)
        record(f"point {k_} eps={e_}: R_abcd l^b l^d = f l_a l_c", ok, "EXACT-POINTS")
        record(f"point {k_} eps={e_}: f = -2 I  (coordinate l_flat, any E)", okf, "EXACT-POINTS")

# ---------------------------------------------------------------- 5. D-04: K = 0 paths as geodesics
# K vanishes on r = c a cos(theta) with c in {1, -1, 2+-sqrt3, -(2+-sqrt3)} (r != 0).
u = sp.symbols("u", real=True)  # u = cos(theta)
mu2, cc = sp.symbols("mu2 c", real=True)
y = sp.symbols("y", real=True)
Kpoly = r**6 - 15 * r**4 * y**2 + 15 * r**2 * y**4 - y**6
fac = sp.factor(Kpoly)
print("K numerator factorisation:", fac)
roots = sp.solve(sp.Eq(Kpoly.subs(r, cc * y), 0), cc)
print("K = 0 slopes c (r = c a cos theta):", roots)
record("K=0 slopes are +-1, +-(2+-sqrt3)",
       set(sp.nsimplify(z) for z in roots) == {1, -1, 2 + sp.sqrt(3), 2 - sp.sqrt(3), -2 - sp.sqrt(3), sp.sqrt(3) - 2},
       "EXACT-SYMBOLIC")
# Mino-time equations: (dr/dtau)^2 = R(r), (du/dtau)^2 = Theta_u(u) := (1-u^2) Q - u^2 (a^2 (mu2 - E^2)(1-u^2) + L^2)
# A geodesic whose (r, theta) projection moves along r = c a u on an interval needs
#   R(c a u) = c^2 a^2 Theta_u(u)   identically in u.
Rgen = (E * (r**2 + a**2) - a * L) ** 2 - Del * (mu2 * r**2 + (L - a * E) ** 2 + Q)
Thu = (1 - u**2) * Q - u**2 * (a**2 * (mu2 - E**2) * (1 - u**2) + L**2)
ident = sp.Poly(sp.expand(Rgen.subs(r, cc * a * u) - cc**2 * a**2 * Thu), u)
coeffs = ident.all_coeffs()
print("coefficients (u^4..u^0):")
for co in coeffs:
    print("   ", sp.factor(co))
# Solve with M != 0, a != 0, c != 0
sol = sp.solve(coeffs, [E, L, Q, mu2], dict=True)
print("solutions (E, L, Q, mu2):", sol)
# Pass only if solve returns at least one solution and every solution fixes all four constants
# to exactly 0 (strengthened after the fable referee: the earlier predicate also passed on E = 0
# with L free, or on an empty list).
triv = {E: 0, L: 0, Q: 0, mu2: 0}
sol_ok = len(sol) > 0 and all(all(k_ in s_ and s_[k_] == 0 for k_ in triv) for s_ in sol)
# Independent cross-check: the coefficient chain by hand (M, a, c nonzero, c^2 + 1 > 0).
chain = [sp.factor(coeffs[1] / (2 * M * a**3 * cc**3)),            # -> mu2
         sp.factor(coeffs[4] / (-a**2 * (cc**2 + 1))),             # -> Q
         sp.factor(coeffs[3] / (2 * M * a * cc)),                  # -> (L - aE)^2 + Q
         sp.factor(coeffs[0] / (a**4 * cc**2 * (cc**2 + 1)))]      # -> E^2 - mu2
chain_ok = (sp.simplify(chain[0] - mu2) == 0 and sp.simplify(chain[1] - Q) == 0
            and sp.simplify(chain[2] - ((L - a * E)**2 + Q)) == 0
            and sp.simplify(chain[3] - (E**2 - mu2)) == 0 and sp.expand(coeffs[2]) == 0)
record("no non-trivial geodesic runs along r = c a cos(theta) (c != 0, M a != 0)",
       sol_ok and chain_ok, "EXACT-SYMBOLIC")
# stationary (r, theta = const) geodesics u = d_t + Om d_phi on the locus:
Om = sp.symbols("Omega")
eq_r = sp.diff(g[0, 0], r) + 2 * Om * sp.diff(g[0, 3], r) + Om**2 * sp.diff(g[3, 3], r)
eq_th = sp.diff(g[0, 0], th) + 2 * Om * sp.diff(g[0, 3], th) + Om**2 * sp.diff(g[3, 3], th)
res = sp.resultant(sp.numer(sp.together(eq_r)), sp.numer(sp.together(eq_th)), Om)
for cval in (1, 2 + sp.sqrt(3), 2 - sp.sqrt(3)):
    rr = sp.factor(sp.simplify(res.subs(r, cval * a * sp.cos(th))))
    print(f"c = {cval}: resultant of stationary-geodesic eqs on locus =", rr)
print("(a zero of the resultant in theta in (0, pi/2) would give a circular orbit on the locus;"
      " see notes for interpretation)")

# ---------------------------------------------------------------- summary
n_fail = sum(1 for _, ok, _ in results if not ok)
print(f"\n{len(results) - n_fail}/{len(results)} checks passed")
sys.exit(1 if n_fail else 0)
