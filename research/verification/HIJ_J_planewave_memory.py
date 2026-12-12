"""HIJ_J_planewave_memory: geodesics, tidal tensor and memory in exact pp/plane waves.

Run:  python -I research/verification/HIJ_J_planewave_memory.py
Writes research/verification/HIJ_J_planewave_memory.log (copy of stdout).

Metric (coordinates (u, v, x, y), signature (-,+,+,+)):
   ds^2 = H du^2 + 2 du dv + dx^2 + dy^2,   plus-polarised plane wave: H = A(u) (x^2 - y^2).
Curvature convention R^a_bcd = d_c Gamma^a_db - d_d Gamma^a_cb + ..., R_abcd = g_ae R^e_bcd.
Evidence labels: exact symbolic / exact at sample points / NUMERICAL (mpmath).
"""
import site
import sys
import os
import itertools
import time

sys.path.append(site.getusersitepackages())
import sympy as sp  # noqa: E402
import mpmath as mp  # noqa: E402

LOG = os.path.splitext(os.path.abspath(__file__))[0] + ".log"
_logf = open(LOG, "w", encoding="utf-8")


def out(s=""):
    print(s, flush=True)
    _logf.write(s + "\n")
    _logf.flush()


FAILS = []
NPASS = [0]


def check(name, ok, detail="", ev="exact symbolic"):
    out(("PASS  " if ok else "FAIL  ") + "[" + ev + "] " + name + (("  | " + detail) if detail else ""))
    if ok:
        NPASS[0] += 1
    else:
        FAILS.append(name)


def zero(e):
    return sp.simplify(sp.expand(e)) == 0


T0 = time.time()
u, v, x, y = sp.symbols("u v x y", real=True)
X = [u, v, x, y]


def metric(H):
    g = sp.Matrix([[H, 1, 0, 0], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
    return g, g.inv()


def christoffel(g, ginv):
    n = 4
    dg = [[[sp.diff(g[i, j], X[k]) for k in range(n)] for j in range(n)] for i in range(n)]
    G1 = [[[(dg[e][b][c] + dg[e][c][b] - dg[b][c][e]) / 2 for c in range(n)] for b in range(n)] for e in range(n)]
    G2 = [[[sp.expand(sum(ginv[i, e] * G1[e][b][c] for e in range(n))) for c in range(n)] for b in range(n)]
          for i in range(n)]
    return G1, G2


def riemann(g, ginv):
    G1, G2 = christoffel(g, ginv)
    R = {}
    for i, b, c, d in itertools.product(range(4), repeat=4):
        val = (sp.diff(g[i, d], X[b], X[c]) + sp.diff(g[b, c], X[i], X[d])
               - sp.diff(g[i, c], X[b], X[d]) - sp.diff(g[b, d], X[i], X[c])) / 2
        val += sum(G1[f][b][c] * G2[f][i][d] - G1[f][b][d] * G2[f][i][c] for f in range(4))
        R[(i, b, c, d)] = sp.expand(val)
    return R, G2


# ------------------------------------------------------------------ (a) geodesics
out("== (a) Geodesic equations ==")
Af = sp.Function("A")
Hplus = Af(u) * (x**2 - y**2)
gP, gPinv = metric(Hplus)
RP, GP = riemann(gP, gPinv)
check("Gamma^u_ab = 0 for all a,b  =>  u'' = 0, u = tau is affine", all(GP[0][b][c] == 0 for b in range(4) for c in range(4)))
check("Gamma^x_uu = -A x and Gamma^x_ab = 0 otherwise  =>  x'' = +A(u) x",
      zero(GP[2][0][0] + Af(u) * x) and all(GP[2][b][c] == 0 for b in range(4) for c in range(4) if (b, c) != (0, 0)))
check("Gamma^y_uu = +A y and Gamma^y_ab = 0 otherwise  =>  y'' = -A(u) y",
      zero(GP[3][0][0] - Af(u) * y) and all(GP[3][b][c] == 0 for b in range(4) for c in range(4) if (b, c) != (0, 0)))
out("[info] Gamma^v: uu = " + sp.sstr(GP[1][0][0]) + ", ux = " + sp.sstr(GP[1][0][2]) + ", uy = " + sp.sstr(GP[1][0][3]))

# ------------------------------------------------------------------ (b) tidal tensor
out("")
out("== (b) Tidal tensor E_ij = R_{u i u j} ==")
E = sp.Matrix(2, 2, lambda i, j: RP[(0, 2 + i, 0, 2 + j)])
check("E_ij = R_{uiuj} = -A(u) diag(1,-1) for the plus wave", zero(E[0, 0] + Af(u)) and zero(E[1, 1] - Af(u))
      and zero(E[0, 1]))
Hg = sp.Function("H")(u, x, y)
gG, gGinv = metric(Hg)
RG, GG = riemann(gG, gGinv)
EG = sp.Matrix(2, 2, lambda i, j: RG[(0, 2 + i, 0, 2 + j)])
check("General H(u,x,y): E_ij = -1/2 d_i d_j H",
      all(zero(EG[i, j] + sp.diff(Hg, X[2 + i], X[2 + j]) / 2) for i in range(2) for j in range(2)))
check("Deviation: xi'' = -R^i_{u j u} xi^j = A diag(1,-1) xi (consistent with (a))",
      all(zero(-RP[(2 + i, 0, 2 + j, 0)] - Af(u) * sp.diag(1, -1)[i, j]) for i in range(2) for j in range(2)))

# ------------------------------------------------------------------ (c) square pulse
out("")
out("== (c) Square (sandwich) pulse A = w^2 on [0, L], 0 outside ==")
w, L, x0, y0, eps = sp.symbols("omega L x0 y0 epsilon", positive=True)
xs = x0 * sp.cosh(w * u)
ys = y0 * sp.cos(w * u)
check("x = x0 cosh(w u), y = y0 cos(w u) solve x'' = w^2 x, y'' = -w^2 y with x(0)=x0, y(0)=y0, x'(0)=y'(0)=0",
      zero(sp.diff(xs, u, 2) - w**2 * xs) and zero(sp.diff(ys, u, 2) + w**2 * ys)
      and xs.subs(u, 0) == x0 and ys.subs(u, 0) == y0 and sp.diff(xs, u).subs(u, 0) == 0
      and sp.diff(ys, u).subs(u, 0) == 0)
dxp = sp.diff(xs, u).subs(u, L)
dyp = sp.diff(ys, u).subs(u, L)
check("Velocity memory: dx' = x0 w sinh(w L), dy' = -y0 w sin(w L)",
      zero(dxp - x0 * w * sp.sinh(w * L)) and zero(dyp + y0 * w * sp.sin(w * L)))
out("[info] displacement at u = L: x(L) = x0 cosh(wL), y(L) = y0 cos(wL); afterwards "
    "x = x(L) + x'(L)(u-L), y = y(L) + y'(L)(u-L)")
nn = sp.Symbol("n", integer=True, positive=True)
check("dy' = 0 iff wL in pi Z (sin(wL) = 0); then y(L) = (-1)^n y0", sp.sin(nn * sp.pi) == 0
      and sp.simplify(ys.subs(u, nn * sp.pi / w) - (-1) ** nn * y0) == 0)
check("wL = pi: y(L) = -y0, y'(L) = 0, while dx' = x0 w sinh(pi) != 0",
      ys.subs(u, sp.pi / w) == -y0 and sp.diff(ys, u).subs(u, sp.pi / w) == 0
      and sp.simplify(dxp.subs(L, sp.pi / w)) == x0 * w * sp.sinh(sp.pi))
check("x-velocity memory never vanishes for x0 != 0, wL > 0 (sinh(wL) > 0)",
      sp.sinh(w * L).is_positive is True)
# v(u) from normalisation g(xdot,xdot) = -e (e = 1 timelike, 0 null), with u' = 1
e = sp.Symbol("e", nonnegative=True)
H_in = w**2 * (xs**2 - ys**2)
vp_in = sp.simplify(-(e + H_in + sp.diff(xs, u) ** 2 + sp.diff(ys, u) ** 2) / 2)
vp_expected = -(e + w**2 * x0**2 * sp.cosh(2 * w * u) - w**2 * y0**2 * sp.cos(2 * w * u)) / 2
check("Inside: v' = -(e + w^2 x0^2 cosh(2wu) - w^2 y0^2 cos(2wu))/2",
      zero(sp.expand(sp.expand_trig((vp_in - vp_expected).rewrite(sp.exp)))))
v0 = sp.Symbol("v0", real=True)
v_in = v0 - e * u / 2 - w * x0**2 * sp.sinh(2 * w * u) / 4 + w * y0**2 * sp.sin(2 * w * u) / 4
check("v(u) = v0 - e u/2 - (w x0^2/4) sinh(2wu) + (w y0^2/4) sin(2wu) inside the pulse (v(0)=v0)",
      zero((sp.diff(v_in, u) - vp_expected).rewrite(sp.exp)) and v_in.subs(u, 0) == v0)
# the v geodesic equation inside the pulse (A constant there)
gW, gWinv = metric(w**2 * (x**2 - y**2))
_, GW = christoffel(gW, gWinv)
traj = {x: xs, y: ys}
vel = [1, vp_expected, sp.diff(xs, u), sp.diff(ys, u)]
veq = sp.diff(vp_expected, u) + sum(GW[1][b][c].subs(traj) * vel[b] * vel[c] for b in range(4) for c in range(4))
check("v'' + Gamma^v_ab xdot^a xdot^b = 0 is satisfied inside the pulse",
      zero(sp.expand(veq.rewrite(sp.exp))))
jump0 = -(w**2 * (x0**2 - y0**2)) / 2
check("Before the pulse v' = -e/2; at u = 0 v' jumps by -w^2(x0^2 - y0^2)/2 (A is discontinuous)",
      zero(vp_expected.subs(u, 0) - (-e / 2 + jump0)))
out("[info] REGULARITY NOTE: the square pulse A(u) is piecewise constant, i.e. DISCONTINUOUS (not even C^0)."
    " The metric is then only L^infinity in u; x(u), y(u) are C^1 (piecewise C^infinity),"
    " and v(u) is only C^0 (v' jumps at u = 0 and u = L). 'C^0 only' is accurate for v, not for A.")
vp_after = -(e + dxp**2 + dyp**2) / 2
out("[info] after the pulse: v' = -(e + x0^2 w^2 sinh^2(wL) + y0^2 w^2 sin^2(wL))/2 (constant)")

# ------------------------------------------------------------------ (d) smooth bump (numerical)
out("")
out("== (d) C^2 bump A = eps b(u), b = (1 - s^2)^3, s = 2u/L - 1 on [0, L] (NUMERICAL) ==")
s = sp.Symbol("s")
Ls = sp.Integer(1)
b = (1 - (2 * u / Ls - 1) ** 2) ** 3
check("b is C^2 but not C^3 at the endpoints (b, b', b'' vanish at u=0,L; b''' != 0)",
      all(sp.diff(b, u, k).subs(u, pt) == 0 for k in range(3) for pt in (0, Ls))
      and sp.diff(b, u, 3).subs(u, 0) != 0)
Ib = sp.integrate(b, (u, 0, Ls))
check("int_0^L b du = 16 L/35", Ib == sp.Rational(16, 35))
mp.mp.dps = 40
bf = sp.lambdify(u, sp.expand(b), "mpmath")
for sign, lab in ((1, "x"), (-1, "y")):
    rows = []
    for epsv in (mp.mpf("1e-2"), mp.mpf("1e-3"), mp.mpf("1e-4")):
        f = mp.odefun(lambda uu, Y, epsv=epsv: [Y[1], sign * epsv * bf(uu) * Y[0]], 0, [mp.mpf(1), mp.mpf(0)])
        YL = f(mp.mpf(1))
        first = sign * epsv * mp.mpf(16) / 35
        rel = (YL[1] - first) / first
        rows.append((epsv, YL[1], rel))
    ok = all(abs(rr[2]) < 2 * rr[0] for rr in rows) and abs(rows[2][2] / rows[1][2] - mp.mpf("0.1")) < mp.mpf("0.01")
    out(f"[info] {lab}: " + "; ".join(f"eps={mp.nstr(e_, 2)}: d{lab}'={mp.nstr(d_, 12)}, rel.err vs 1st order="
                                     f"{mp.nstr(r_, 6)}" for e_, d_, r_ in rows))
    check(f"Velocity memory d{lab}' = {'+' if sign > 0 else '-'}{lab}0 eps int b + O(eps^2) (x0=y0=1, L=1)",
          ok, "relative error scales linearly in eps", ev="NUMERICAL (mpmath odefun, 40 digits)")

# ------------------------------------------------------------------ (e) invariant blindness
out("")
out("== (e) Curvature structure and boost rescaling for general H(u,x,y) ==")
check("All R_abcd with an index equal to v vanish (general H)",
      all(RG[k] == 0 for k in RG if 1 in k))
nonz = {k: val for k, val in RG.items() if val != 0}
check("Only R_{u i u j} (and index-symmetry images) are nonzero",
      all(k[0] == 0 or k[1] == 0 for k in nonz) and all(sorted([k[0], k[1]])[0] == 0 and sorted([k[2], k[3]])[0] == 0
                                                         for k in nonz))
# point values: H0 = H(p), Hij second derivatives; first derivatives drop out of Riemann
H0, Hxx, Hxy, Hyy = sp.symbols("H0 Hxx Hxy Hyy", real=True)
Rpt = {k: sp.expand(val).subs({sp.Derivative(Hg, x, 2): Hxx, sp.Derivative(Hg, y, 2): Hyy,
                                sp.Derivative(Hg, x, y): Hxy}) for k, val in RG.items()}
check("Riemann at a point depends only on H_ij (generic symbols Hxx, Hxy, Hyy)",
      all(val.free_symbols <= {Hxx, Hxy, Hyy} and not val.has(sp.Derivative) for val in Rpt.values()))
lam = sp.Symbol("lambda", positive=True)
gpt = sp.Matrix([[H0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
# columns: e'_u, e'_v, e'_x, e'_y in the coordinate basis
B = sp.Matrix([[lam, 0, 0, 0],
               [H0 * (1 - lam**2) / (2 * lam), 1 / lam, 0, 0],
               [0, 0, 1, 0],
               [0, 0, 0, 1]])
check("B_lambda is an isometry at the point: B^T g B = g (g_uu = H(p))", all(
    sp.simplify(vv) == 0 for vv in (B.T * gpt * B - gpt)))
pull_ok = True
for a_, b_, c_, d_ in itertools.product(range(4), repeat=4):
    val = sum(Rpt[(i, j, k, ll)] * B[i, a_] * B[j, b_] * B[k, c_] * B[ll, d_]
              for i, j, k, ll in itertools.product(range(4), repeat=4) if Rpt[(i, j, k, ll)] != 0)
    pull_ok = pull_ok and sp.simplify(val - lam**2 * Rpt[(a_, b_, c_, d_)]) == 0
check("B_lambda^* R_abcd = lambda^2 R_abcd (all 256 components, generic H_ij)", pull_ok)
# hence every scalar polynomial invariant vanishes; explicit checks:
gptinv = gpt.inv()
K = 0
Rlist = {k: v_ for k, v_ in Rpt.items() if v_ != 0}
for (i, j, k, ll), val in Rlist.items():
    up = sum(gptinv[i, p] * gptinv[j, q] * gptinv[k, r_] * gptinv[ll, s_] * Rpt[(p, q, r_, s_)]
             for p, q, r_, s_ in itertools.product(range(4), repeat=4) if Rpt[(p, q, r_, s_)] != 0)
    K += val * up
check("Kretschmann R_abcd R^abcd = 0 (explicit instance of invariant blindness)", sp.simplify(K) == 0)
out("[info] Consequence: any scalar polynomial invariant I of degree k in R_abcd (no derivatives) obeys"
    " I = lambda^{2k} I for all lambda > 0 at a fixed point, hence I = 0. (Invariants built from"
    " covariant derivatives of R are not covered by this script; pp-waves are VSI, but that is not checked here.)")

out("")
out(f"[info] total runtime {time.time() - T0:.1f}s")
out(f"SUMMARY: {NPASS[0]} PASS, {len(FAILS)} FAIL" + (("  FAILED: " + "; ".join(FAILS)) if FAILS else ""))
_logf.close()
sys.exit(1 if FAILS else 0)
