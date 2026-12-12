"""Exact SymPy check of the hidden-symmetry tower on the off-shell canonical Carter metric.

Coordinates x = (tau, r, y, psi) (indices 0..3, matching the BL slot order (t, r, theta, phi)).
Metric (Frolov-Krtous-Kubiznak, Living Rev. Rel. 20 (2017) 6, 4D canonical form):
    g = -X/S (dtau + y^2 dpsi)^2 + Y/S (dtau - r^2 dpsi)^2 + S/X dr^2 + S/Y dy^2,  S = r^2 + y^2,
with X = X(r), Y = Y(y) arbitrary.

Checks (all exact, with X, Y undefined functions):
  1. inverse metric closed form;
  2. b = 1/2 [ (y^2 - r^2) dtau - r^2 y^2 dpsi ],  h = db;
  3. h is a closed conformal Killing-Yano 2-form: nabla_c h_ab = g_ca xi_b - g_cb xi_a,
     xi_b = (1/3) nabla^c h_cb, and xi^a = d/dtau;
  4. f = *h (computed with the metric volume form) is Killing-Yano: nabla_(a f_b)c = 0;
  5. K_ab = f_ac f_b^c is a Killing tensor: nabla_(a K_bc) = 0;
  6. closed form of K_ab and of the Killing tensor's quadratic form;
  7. Kerr specialisation X = r^2 - 2Mr + a^2, Y = a^2 - y^2 pulls back to Boyer-Lindquist under
     tau = t - a phi, psi = phi/a, y = a cos(theta).

Run:  python -I research/programmes/B/verification/B02_carter_canonical.py
"""
import site
import sys

sys.path.append(site.getusersitepackages())

import itertools  # noqa: E402

import sympy as sp  # noqa: E402

tau, r, y, psi = sp.symbols("tau r y psi", real=True)
xs = [tau, r, y, psi]
X = sp.Function("X")(r)
Y = sp.Function("Y")(y)
S = r**2 + y**2
n = 4

# one-forms as coefficient lists in (dtau, dr, dy, dpsi)
w0 = [1, 0, 0, y**2]       # dtau + y^2 dpsi
w3 = [1, 0, 0, -r**2]      # dtau - r^2 dpsi
g = sp.zeros(4, 4)
for i in range(4):
    for j in range(4):
        g[i, j] = -X / S * w0[i] * w0[j] + Y / S * w3[i] * w3[j]
g[1, 1] += S / X
g[2, 2] += S / Y
g = g.applyfunc(sp.simplify)

ginv = g.inv().applyfunc(sp.simplify)

# claimed closed form of the inverse metric
v0 = [r**2, 0, 0, 1]       # r^2 d_tau + d_psi
v3 = [y**2, 0, 0, -1]      # y^2 d_tau - d_psi
ginv_claim = sp.zeros(4, 4)
for i in range(4):
    for j in range(4):
        ginv_claim[i, j] = (-v0[i] * v0[j] / X + v3[i] * v3[j] / Y) / S
ginv_claim[1, 1] += X / S
ginv_claim[2, 2] += Y / S
assert (ginv - ginv_claim).applyfunc(sp.simplify) == sp.zeros(4, 4), "inverse metric"
print("1. inverse metric closed form: OK")
print("   det g =", sp.factor(sp.simplify(g.det())))

# Christoffel symbols of the second kind
Gam = [[[sp.simplify(sum(ginv[l, s] * (sp.diff(g[s, m], xs[k]) + sp.diff(g[s, k], xs[m])
                                       - sp.diff(g[k, m], xs[s])) for s in range(4)) / 2)
         for m in range(4)] for k in range(4)] for l in range(4)]


def nabla02(T):
    """nabla_c T_ab as D[c][a][b]."""
    return [[[sp.simplify(sp.diff(T[a][b], xs[c])
                          - sum(Gam[d][c][a] * T[d][b] for d in range(4))
                          - sum(Gam[d][c][b] * T[a][d] for d in range(4)))
              for b in range(4)] for a in range(4)] for c in range(4)]


# potential b and principal tensor h = db
bform = [(y**2 - r**2) / 2, 0, 0, -r**2 * y**2 / 2]
h = [[sp.simplify(sp.diff(bform[b], xs[a]) - sp.diff(bform[a], xs[b])) for b in range(4)]
     for a in range(4)]
print("2. h = db components (a<b):",
      {(a, b): h[a][b] for a in range(4) for b in range(4) if a < b and h[a][b] != 0})

Dh = nabla02(h)
# xi_b = 1/3 g^{ca} nabla_c h_ab
xi_low = [sp.simplify(sum(ginv[c, a] * Dh[c][a][b] for a in range(4) for c in range(4)) / 3)
          for b in range(4)]
xi_up = [sp.simplify(sum(ginv[a, b] * xi_low[b] for b in range(4))) for a in range(4)]
print("   xi^a =", xi_up)
assert xi_up == [1, 0, 0, 0], "primary Killing vector should be d_tau"
for c, a, b in itertools.product(range(4), repeat=3):
    lhs = Dh[c][a][b]
    rhs = g[c, a] * xi_low[b] - g[c, b] * xi_low[a]
    assert sp.simplify(lhs - rhs) == 0, ("CCKY", c, a, b)
print("3. h is a closed conformal Killing-Yano 2-form with xi = d_tau: OK")

# Hodge dual f = *h with eps_{0123} = +sqrt|g| = S (positive on X,Y>0 region; sign is convention)
sqrtg = S  # |det g| = S^2
def eps_low(a, b, c, d):
    return sqrtg * sp.LeviCivita(a, b, c, d)

h_up = [[sp.simplify(sum(ginv[a, c] * ginv[b, d] * h[c][d] for c in range(4) for d in range(4)))
         for b in range(4)] for a in range(4)]
f = [[sp.simplify(sum(eps_low(a, b, c, d) * h_up[c][d] for c in range(4) for d in range(4)) / 2)
      for b in range(4)] for a in range(4)]
print("4. f = *h components (a<b):",
      {(a, b): sp.factor(f[a][b]) for a in range(4) for b in range(4) if a < b and f[a][b] != 0})
Df = nabla02(f)
for a, b, c in itertools.product(range(4), repeat=3):
    assert sp.simplify(Df[a][b][c] + Df[b][a][c]) == 0, ("KY", a, b, c)
print("   f is Killing-Yano: OK")

# K_ab = f_ac g^cd f_bd
K = [[sp.simplify(sum(f[a][c] * ginv[c, d] * f[b][d] for c in range(4) for d in range(4)))
      for b in range(4)] for a in range(4)]
DK = nabla02(K)
for a, b, c in itertools.product(range(4), repeat=3):
    if a <= b <= c:
        assert sp.simplify(DK[a][b][c] + DK[b][c][a] + DK[c][a][b]) == 0, ("Killing", a, b, c)
print("5. K = f.f is a Killing tensor: OK")

# closed form of K_ab: K = X y^2/S (dtau+y^2dpsi)^2 + Y r^2/S (dtau - r^2 dpsi)^2
#                       - y^2 S/X dr^2 + r^2 S/Y dy^2   (to be confirmed by the assertion)
Kc = sp.zeros(4, 4)
for i in range(4):
    for j in range(4):
        Kc[i, j] = X * y**2 / S * w0[i] * w0[j] + Y * r**2 / S * w3[i] * w3[j]
Kc[1, 1] += -y**2 * S / X
Kc[2, 2] += r**2 * S / Y
diffK = (sp.Matrix(K) - Kc).applyfunc(sp.simplify)
assert diffK == sp.zeros(4, 4), diffK
print("6. K_ab closed form matches: OK")

# 7. Kerr pullback
t, th, ph, M, a = sp.symbols("t theta phi M a", real=True)
J = sp.Matrix([[1, 0, 0, -a],              # dtau = dt - a dphi
               [0, 1, 0, 0],               # dr
               [0, 0, -a * sp.sin(th), 0],  # dy = -a sin(theta) dtheta
               [0, 0, 0, 1 / a]])          # dpsi = dphi / a
sub = {r: r, y: a * sp.cos(th)}
gK = g.subs({X: r**2 - 2 * M * r + a**2, Y: a**2 - y**2}).subs(sub)
gBL = (J.T * gK * J).applyfunc(sp.simplify)
Sig = r**2 + a**2 * sp.cos(th)**2
Dl = r**2 - 2 * M * r + a**2
BL = sp.Matrix([[-(1 - 2 * M * r / Sig), 0, 0, -2 * M * a * r * sp.sin(th)**2 / Sig],
                [0, Sig / Dl, 0, 0],
                [0, 0, Sig, 0],
                [-2 * M * a * r * sp.sin(th)**2 / Sig, 0, 0,
                 ((r**2 + a**2)**2 - Dl * a**2 * sp.sin(th)**2) * sp.sin(th)**2 / Sig]])
assert (gBL - BL).applyfunc(lambda e: sp.simplify(sp.expand_trig(e))) == sp.zeros(4, 4)
print("7. Kerr canonical metric pulls back to Boyer-Lindquist: OK")
KK = sp.Matrix(K).subs({X: r**2 - 2 * M * r + a**2, Y: a**2 - y**2})
KK = KK.subs({sp.Derivative(X, r): 2 * r - 2 * M}).subs(sub)
KBL = (J.T * KK * J).applyfunc(lambda e: sp.factor(sp.simplify(e)))
print("   Carter Killing tensor in BL (lower indices):")
for i in range(4):
    for j in range(i, 4):
        if KBL[i, j] != 0:
            print("    K_%d%d =" % (i, j), KBL[i, j])
# assert it is Carter's BL tensor as formalised in Lean (kerrCarterTensor). Since round 2 this
# pullback is also proved in Lean (`carterKerrPullback_val`, `pullback_carterKilling_eq` in
# Solutions/CarterMetricKerrPullback.lean); this check is an independent symbolic cross-check.
# K = r^2 g + Delta w (x) w - (Sigma^2/Delta) dr (x) dr,  w = dt - a sin^2(theta) dphi
wBL = sp.Matrix([1, 0, 0, -a * sp.sin(th)**2])
KCarterBL = r**2 * BL + Dl * wBL * wBL.T
KCarterBL[1, 1] += -Sig**2 / Dl
assert (KBL - KCarterBL).applyfunc(lambda e: sp.simplify(sp.expand_trig(e))) == sp.zeros(4, 4)
print("   BL pullback equals kerrCarterTensor (r^2 g + Delta w w - Sigma^2/Delta dr dr): OK")
print("ALL CHECKS PASSED")

