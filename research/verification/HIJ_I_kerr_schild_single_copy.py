"""HIJ_I_kerr_schild_single_copy: Kerr-Schild form of Kerr, its single and zeroth copies.

Run:  python -I research/verification/HIJ_I_kerr_schild_single_copy.py
Writes research/verification/HIJ_I_kerr_schild_single_copy.log (copy of stdout).

Flat background in spheroidal Kerr-Schild coordinates (t, r, theta, psi):
  eta = -dt^2 + dr^2 - 2 a sin^2 dr dpsi + Sigma dtheta^2 + (r^2+a^2) sin^2 dpsi^2,
  k   = dt + dr - a sin^2 dpsi,   g = eta + (2 M r/Sigma) k (x) k.
For exact rational algebra we use x = cos(theta) (dtheta^2 = dx^2/(1-x^2)); components in theta
are recovered by F_{theta mu} = -sin(theta) F_{x mu}; sqrt(-eta) = Sigma in (t,r,x,psi) and
Sigma sin(theta) in (t,r,theta,psi).  Curvature convention R^a_bcd = d_c Gamma^a_db - ... .
Every check is EXACT SYMBOLIC (all of M, a, Q, r, x symbolic) unless stated otherwise.
"""
import site
import sys
import os
import time

sys.path.append(site.getusersitepackages())
import sympy as sp  # noqa: E402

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
    return sp.cancel(sp.together(sp.expand(e))) == 0


def christoffel(g, ginv, X, simp=sp.cancel):
    n = len(X)
    dg = [[[sp.diff(g[i, j], X[k]) for k in range(n)] for j in range(n)] for i in range(n)]
    G1 = [[[(dg[e][b][c] + dg[e][c][b] - dg[b][c][e]) / 2 for c in range(n)] for b in range(n)] for e in range(n)]
    return [[[simp(sum(ginv[i, e] * G1[e][b][c] for e in range(n))) for c in range(n)] for b in range(n)]
            for i in range(n)]


def ricci(g, ginv, X, simp=sp.cancel):
    n = len(X)
    Gm = christoffel(g, ginv, X, simp)
    Ric = sp.zeros(n)
    for b in range(n):
        for d in range(b, n):
            v = sum(sp.diff(Gm[i][b][d], X[i]) - sp.diff(Gm[i][b][i], X[d]) for i in range(n))
            v += sum(Gm[i][i][e] * Gm[e][b][d] - Gm[i][d][e] * Gm[e][b][i] for i in range(n) for e in range(n))
            Ric[b, d] = Ric[d, b] = simp(v)
    return Ric, Gm


def riemann_lower(g, ginv, X, simp=sp.cancel):
    n = len(X)
    Gm = christoffel(g, ginv, X, simp)
    dg = [[[sp.diff(g[i, j], X[k]) for k in range(n)] for j in range(n)] for i in range(n)]
    G1 = [[[(dg[e][b][c] + dg[e][c][b] - dg[b][c][e]) / 2 for c in range(n)] for b in range(n)] for e in range(n)]
    R = {}
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    for k, (i, b) in enumerate(pairs):
        for (c, d) in pairs[k:]:
            v = (sp.diff(g[i, d], X[b], X[c]) + sp.diff(g[b, c], X[i], X[d])
                 - sp.diff(g[i, c], X[b], X[d]) - sp.diff(g[b, d], X[i], X[c])) / 2
            v += sum(G1[f][b][c] * Gm[f][i][d] - G1[f][b][d] * Gm[f][i][c] for f in range(n))
            R[(i, b, c, d)] = simp(v)
    return R


T0 = time.time()
M, a, Q, r = sp.symbols("M a Q r", positive=True)
x = sp.Symbol("x", real=True)
t, psi = sp.symbols("t psi", real=True)
X = [t, r, x, psi]
s2 = 1 - x**2
Sig = r**2 + a**2 * x**2
eta = sp.zeros(4)
eta[0, 0] = -1
eta[1, 1] = 1
eta[1, 3] = eta[3, 1] = -a * s2
eta[2, 2] = Sig / s2
eta[3, 3] = (r**2 + a**2) * s2
etainv = eta.inv(method="LU").applyfunc(sp.cancel)
out("== Flat background ==")
out("[info] eta^{-1} (t,r,x,psi) = " + sp.sstr(etainv))
out("[info] in theta coords eta^{thth} = 1/Sigma; eta^{rr} = (r^2+a^2)/Sigma, eta^{r psi} = a/Sigma, "
    "eta^{psi psi} = 1/(Sigma sin^2)")
check("eta^{rr} = (r^2+a^2)/Sigma, eta^{r psi} = a/Sigma, eta^{psi psi} = 1/(Sigma sin^2), eta^{xx} = sin^2/Sigma",
      zero(etainv[1, 1] - (r**2 + a**2) / Sig) and zero(etainv[1, 3] - a / Sig)
      and zero(etainv[3, 3] - 1 / (Sig * s2)) and zero(etainv[2, 2] - s2 / Sig))
detx = sp.factor(eta.det())
check("det eta (x-coords) = -Sigma^2  => sqrt(-eta) = Sigma (x), Sigma sin(theta) (theta)",
      zero(detx + Sig**2), f"det = {detx}")
Reta = riemann_lower(eta, etainv, X)
check("eta is flat: all 21 independent Riemann components vanish", all(v == 0 for v in Reta.values()))

out("")
out("== Kerr-Schild vector and metric ==")
klow = sp.Matrix([1, 1, 0, -a * s2])
kup = (etainv * klow).applyfunc(sp.cancel)
out("[info] k^mu (eta-raised) = " + sp.sstr(kup.T))
check("k^mu = (-1, 1, 0, 0)  (eta-raised)", list(kup) == [-1, 1, 0, 0])
check("k null w.r.t. eta", zero((klow.T * etainv * klow)[0]))
phiKS = 2 * M * r / Sig
g = eta + phiKS * klow * klow.T
ginv = g.inv(method="LU").applyfunc(sp.cancel)
check("g^{-1} = eta^{-1} - phi k^mu k^nu (exact KS inverse)",
      all(zero(ginv[i, j] - (etainv[i, j] - phiKS * kup[i] * kup[j])) for i in range(4) for j in range(4)))
check("k null w.r.t. g, and g-raised k^mu = eta-raised k^mu",
      zero((klow.T * ginv * klow)[0]) and all(zero(v) for v in (ginv * klow - kup)))
check("det g = det eta", zero(g.det() - eta.det()))
Geta = christoffel(eta, etainv, X)
Ric_g, Gg = ricci(g, ginv, X)
for name, Gm in (("eta", Geta), ("g", Gg)):
    acc = [sp.cancel(sum(kup[nu] * sp.diff(kup[mu], X[nu]) for nu in range(4))
                     + sum(Gm[mu][nu][rho] * kup[nu] * kup[rho] for nu in range(4) for rho in range(4)))
           for mu in range(4)]
    check(f"k geodesic (affine) w.r.t. {name}: k^nu nabla_nu k^mu = 0", all(v == 0 for v in acc))
check("g = eta + (2Mr/Sigma) k k is Ricci-flat (Kerr)", all(v == 0 for v in Ric_g))
out(f"[info] elapsed {time.time() - T0:.1f}s")

out("")
out("== Single copy: A = (Q r/Sigma) k on flat eta ==")
A = (Q * r / Sig) * klow
F = sp.zeros(4)
for i in range(4):
    for j in range(4):
        F[i, j] = sp.factor(sp.cancel(sp.diff(A[j], X[i]) - sp.diff(A[i], X[j])))
names = ["t", "r", "x", "psi"]
for i in range(4):
    for j in range(i + 1, 4):
        if F[i, j] != 0:
            out(f"[info] F_{names[i]}{names[j]} = {F[i, j]}")
out("[info] theta components: F_{theta mu} = -sin(theta) F_{x mu}; e.g. F_{t theta} = "
    + sp.sstr(sp.factor(-F[0, 2])) + " * sin(theta)")
Fup = (etainv * F * etainv.T)
sqrteta = Sig
maxw = [sp.cancel(sum(sp.diff(sqrteta * Fup[mu, nu], X[mu]) for mu in range(4))) for nu in range(4)]
check("Flat Maxwell d_mu(sqrt(-eta) F^{mu nu}) = 0 for all nu (r>0, off the ring)", all(v == 0 for v in maxw))
Fsq = sp.cancel(sum(F[i, j] * Fup[i, j] for i in range(4) for j in range(4)))
zc = Q / (r - sp.I * a * x) ** 2
check("Invariant F_ab F^ab = -2 Re[(Q/(r - i a cos)^2)^2] (Kerr-Newman/Coulomb-ring field)",
      zero(Fsq + 2 * sp.re(sp.expand_complex(zc**2))))
# a = 0
F0 = F.subs(a, 0).applyfunc(sp.cancel)
check("a=0: F_tr = +Q/r^2 is the only nonzero component (A_r = Q/r is pure gauge)",
      zero(F0[0, 1] - Q / r**2) and all(F0[i, j] == 0 for i in range(4) for j in range(4)
                                        if (i, j) not in ((0, 1), (1, 0))))
out("[info] sign: F_tr = d_t A_r - d_r A_t = +Q/r^2, i.e. E_r = F_rt = -Q/r^2 if A_mu = (-Phi, A_i); "
    "with A_t = +Q/r it is the Coulomb field of charge Q in the convention A_t = +Phi.")

out("")
out("== Zeroth copy ==")


def box_eta(f_):
    return sp.cancel(sum(sp.diff(sqrteta * sum(etainv[mu, nu] * sp.diff(f_, X[nu]) for nu in range(4)), X[mu])
                         for mu in range(4)) / sqrteta)


check("box_eta (r/Sigma) = 0 (zeroth copy, harmonic off the disc)", box_eta(r / Sig) == 0)
check("box_eta (2 M r/Sigma) = 0 (the KS profile phi itself)", box_eta(phiKS) == 0)
check("box_eta 1/(r - i a cos) = 0, and r/Sigma = Re 1/(r - i a cos)",
      zero(box_eta(1 / (r - sp.I * a * x))) and zero(sp.re(sp.expand_complex(1 / (r - sp.I * a * x))) - r / Sig))
out("[info] (not a check) the single-copy profile Q r/Sigma is Q times the zeroth copy r/Sigma by construction")

out("")
out("== Monteiro-O'Connell-White linearity (Cartesian KS, a = 0) ==")
T, Xc, Yc, Zc = sp.symbols("T X Y Z", real=True)
XX = [T, Xc, Yc, Zc]
Rr = sp.sqrt(Xc**2 + Yc**2 + Zc**2)
etaC = sp.diag(-1, 1, 1, 1)
kC = sp.Matrix([1, Xc / Rr, Yc / Rr, Zc / Rr])  # k_mu
kCup = etaC * kC


def mow_check(phiC, label, pts):
    gC = etaC + phiC * kC * kC.T
    gCinv = etaC - phiC * kCup * kCup.T  # exact KS inverse
    ok_inv = all(sp.simplify(v) == 0 for v in (gC * gCinv - sp.eye(4)))
    RicC, _ = ricci(gC, gCinv, XX, simp=lambda e: e)
    mixed = gCinv * RicC  # R^mu_nu
    # RHS with flat partial derivatives, indices raised with eta
    rhs = sp.zeros(4)
    for mu in range(4):
        for nu in range(4):
            t1 = sum(etaC[mu, mu] * sp.diff(phiC * kCup[al] * kC[nu], XX[mu], XX[al]) for al in range(4))
            t2 = sum(etaC[al, al] * sp.diff(phiC * kC[al] * kCup[mu], XX[nu], XX[al]) for al in range(4))
            t3 = sum(etaC[al, al] * sp.diff(phiC * kCup[mu] * kC[nu], XX[al], XX[al]) for al in range(4))
            rhs[mu, nu] = (t1 + t2 - t3) / 2
    ok = True
    zero_both = True
    for p in pts:
        sub = dict(zip([Xc, Yc, Zc], p))
        for mu in range(4):
            for nu in range(4):
                lv = sp.expand(mixed[mu, nu].subs(sub))
                rv = sp.expand(rhs[mu, nu].subs(sub))
                ok = ok and sp.expand(lv - rv) == 0
                zero_both = zero_both and lv == 0
    return ok_inv, ok, zero_both


# Points with rational r = |(x,y,z)| (3, 7, 9, 11).  Both sides depend at a point only on the 2-jet of
# phi there, so for each point p we use phi = c0 + c1 (r - r_p) + c2 (r - r_p)^2/2 with SYMBOLIC
# c0, c1, c2: this is equivalent to a completely generic radial profile f(r) at that point.
# Both sides are rotation-equivariant tensors, and under X -> lambda X with f rescaled accordingly the
# identity is homogeneous, so a single point already proves the a = 0 radial case for all r and all f;
# the four points are redundant cross-checks.  Scope: a = 0, radial phi, twist-free k only.
pts = [(1, 2, 2), (2, 3, 6), (1, 4, 8), (2, -6, 9)]
c0, c1, c2 = sp.symbols("c0 c1 c2")
ok_inv_all, ok_gen = True, True
for p in pts:
    rp_ = sp.sqrt(sum(sp.Integer(q) ** 2 for q in p))
    phi_jet = c0 + c1 * (Rr - rp_) + c2 * (Rr - rp_) ** 2 / 2
    ok_inv, ok_p, _ = mow_check(phi_jet, "jet", [p])
    ok_inv_all = ok_inv_all and ok_inv
    ok_gen = ok_gen and ok_p
check("Cartesian KS inverse g^{-1} = eta - phi k k (a=0)", ok_inv_all)
check("R^mu_nu(g) = 1/2[d^mu d_a(phi k^a k_nu) + d_nu d^a(phi k_a k^mu) - d^a d_a(phi k^mu k_nu)] "
      "for GENERIC radial phi = f(r), all 16 components", ok_gen,
      "symbolic 2-jet (f, f', f'') at 4 exact points with rational r",
      ev="exact at sample points, generic f")
_, ok_s, zb = mow_check(2 * M / Rr, "2M/r", pts)
check("phi = 2M/r: both sides vanish (Schwarzschild)", ok_s and zb, ev="exact at sample points")

out("")
out(f"[info] total runtime {time.time() - T0:.1f}s")
out(f"SUMMARY: {NPASS[0]} PASS, {len(FAILS)} FAIL" + (("  FAILED: " + "; ".join(FAILS)) if FAILS else ""))
_logf.close()
sys.exit(1 if FAILS else 0)
