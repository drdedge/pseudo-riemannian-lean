"""HIJ_I_weyl_double_copy: Weyl double copy Psi2 = c Phi1^2 / S for Kerr.

Run:  python -I research/verification/HIJ_I_weyl_double_copy.py
Writes research/verification/HIJ_I_weyl_double_copy.log (copy of stdout).

Conventions: signature (-,+,+,+), Boyer-Lindquist (t,r,theta,phi), implemented with x = cos(theta)
(vector components V^x = -sin(theta) V^theta).  Curvature R^a_bcd = d_c Gamma^a_db - ...
Kinnersley tetrad (l.n = -1, m.mbar = +1):
  l = ((r^2+a^2)/Delta, 1, 0, a/Delta),  n = (r^2+a^2, -Delta, 0, a)/(2 Sigma),
  m = (i a sin, 0, 1, i/sin)/(sqrt2 (r + i a cos))           [theta-components].
Weyl scalars (this script's definition, which reproduces the textbook Psi2 = -M/(r - i a cos)^3):
  Psi0 = C(l,m,l,m), Psi1 = C(l,n,l,m), Psi2 = C(l,m,mbar,n), Psi3 = C(l,n,mbar,n), Psi4 = C(n,mbar,n,mbar).
Maxwell scalar: Phi1 = 1/2 [F(l,n) + F(mbar,m)].
IMPORTANT: Psi2 is evaluated in the Kerr Kinnersley tetrad on Kerr, while Phi1 and S are evaluated
on flat space (the M = 0 Boyer-Lindquist metric, flat in oblate spheroidal coordinates) in the flat
Kinnersley tetrad.  The relation Psi2 = c Phi1^2/S is therefore a component identity between
functions of the shared coordinates (r, theta) -- a special-case identity for this
Kerr-Schild/type-D family, NOT a theory-level equivalence between gravity and gauge theory.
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





T0 = time.time()
M, a, r, Q = sp.symbols("M a r Q", positive=True)
x = sp.Symbol("x", real=True)
t, ph = sp.symbols("t phi", real=True)
X = [t, r, x, ph]
s2 = 1 - x**2
S = sp.sqrt(1 - x**2)  # sin(theta), 0 < theta < pi
Sig = r**2 + a**2 * x**2


def kerr(Mv):
    Dl = r**2 - 2 * Mv * r + a**2
    g = sp.zeros(4)
    g[0, 0] = -(1 - 2 * Mv * r / Sig)
    g[0, 3] = g[3, 0] = -2 * Mv * a * r * s2 / Sig
    g[1, 1] = Sig / Dl
    g[2, 2] = Sig / s2
    g[3, 3] = (r**2 + a**2 + 2 * Mv * a**2 * r * s2 / Sig) * s2
    return g, Dl


def riemann_lower(g, ginv, Xv):
    n = 4
    dg = [[[sp.diff(g[i, j], Xv[k]) for k in range(n)] for j in range(n)] for i in range(n)]
    G1 = [[[(dg[e][b][c] + dg[e][c][b] - dg[b][c][e]) / 2 for c in range(n)] for b in range(n)] for e in range(n)]
    G2 = [[[sp.cancel(sum(ginv[i, e] * G1[e][b][c] for e in range(n))) for c in range(n)] for b in range(n)]
          for i in range(n)]
    pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    Rc = {}
    for k, (i, b) in enumerate(pairs):
        for (c, d) in pairs[k:]:
            v = (sp.diff(g[i, d], Xv[b], Xv[c]) + sp.diff(g[b, c], Xv[i], Xv[d])
                 - sp.diff(g[i, c], Xv[b], Xv[d]) - sp.diff(g[b, d], Xv[i], Xv[c])) / 2
            v += sum(G1[f][b][c] * G2[f][i][d] - G1[f][b][d] * G2[f][i][c] for f in range(n))
            v = sp.factor(sp.cancel(v))
            Rc[(i, b, c, d)] = v
            Rc[(c, d, i, b)] = v

    def R(i, b, c, d):
        if i == b or c == d:
            return 0
        s = 1
        if i > b:
            i, b = b, i
            s = -s
        if c > d:
            c, d = d, c
            s = -s
        return s * Rc[(i, b, c, d)]
    return R


# Exact complex arithmetic is done by splitting into real and imaginary parts.
# m = mhat/(sqrt2 zeta), zeta = r + i a cos, mhat = p + i q with REAL vectors (x-components):
#   p = (0, 0, -sin, 0)  [= d_theta],   q = (a sin, 0, 0, 1/sin).
# Hence (with zeta zetabar = Sigma):
#   Psi0 = C(l,mhat,l,mhat)/(2 zeta^2), Psi1 = C(l,n,l,mhat)/(sqrt2 zeta), Psi2 = C(l,mhat,mhatbar,n)/(2 Sigma),
#   Psi3 = C(l,n,mhatbar,n)/(sqrt2 zetabar), Psi4 = C(n,mhatbar,n,mhatbar)/(2 zetabar^2),
#   Phi0 = F(l,mhat)/(sqrt2 zeta), Phi2 = F(mhatbar,n)/(sqrt2 zetabar), Phi1 = 1/2[F(l,n) + i F(p,q)/Sigma].
def tetrad(Dl):
    l = [(r**2 + a**2) / Dl, 1, 0, a / Dl]
    nn = [(r**2 + a**2) / (2 * Sig), -Dl / (2 * Sig), 0, a / (2 * Sig)]
    p = [0, 0, -S, 0]
    q = [a * S, 0, 0, 1 / S]
    zerov = [0, 0, 0, 0]
    return (l, zerov), (nn, zerov), (p, q), (p, [-c for c in q])


def contract_real(R, u1, u2, u3, u4):
    tot = 0
    for i in range(4):
        if u1[i] == 0:
            continue
        for j in range(4):
            if u2[j] == 0 or i == j:
                continue
            for k in range(4):
                if u3[k] == 0:
                    continue
                for ll in range(4):
                    if u4[ll] == 0 or k == ll:
                        continue
                    tot += R(i, j, k, ll) * u1[i] * u2[j] * u3[k] * u4[ll]
    return sp.cancel(tot)


def contractC(R, *vecs):
    """Multilinear contraction of complex vectors given as (re, im); returns (Re, Im) exactly."""
    re_, im_ = 0, 0
    for choice in __import__("itertools").product((0, 1), repeat=len(vecs)):
        if any(all(c == 0 for c in vecs[k][choice[k]]) for k in range(len(vecs))):
            continue
        val = contract_real(R, *[vecs[k][choice[k]] for k in range(len(vecs))])
        ni = sum(choice)  # power of i
        ph_ = [1, sp.I, -1, -sp.I][ni % 4]
        if ph_ == 1:
            re_ += val
        elif ph_ == -1:
            re_ -= val
        elif ph_ == sp.I:
            im_ += val
        else:
            im_ -= val
    return sp.cancel(re_), sp.cancel(im_)


def dotR(g, u, w):
    return sp.cancel(sum(g[i, j] * u[i] * w[j] for i in range(4) for j in range(4)))


zeta3 = sp.expand((r + sp.I * a * x) ** 3)
reZ3, imZ3 = sp.re(zeta3), sp.im(zeta3)  # -M/zetabar^3 = -M zeta^3/Sigma^3

# ---------------------------------------------------------------- Kerr Psi's
gK, DlK = kerr(M)
gKinv = gK.inv(method="LU").applyfunc(sp.cancel)
RK = riemann_lower(gK, gKinv, X)
out(f"[info] Kerr Riemann computed symbolically in {time.time() - T0:.1f}s")
# Psi's below are contracted from Riemann, which equals Weyl only on a Ricci-flat metric: check that.
RicK = [[sp.cancel(sum(gKinv[i, k] * RK(i, j, k, ll) for i in range(4) for k in range(4)))
         for ll in range(4)] for j in range(4)]
check("Kerr (BL) is Ricci-flat, so Riemann = Weyl and the C(...) below are Weyl components",
      all(RicK[j][ll] == 0 for j in range(4) for ll in range(4)))
lK, nK, mh, mhb = tetrad(DlK)
p, q = mh
check("Kerr Kinnersley tetrad: l.n = -1, l.l = n.n = 0, l.p = l.q = n.p = n.q = 0, p.p = q.q = Sigma, p.q = 0 "
      "(=> m.mbar = 1, m.m = 0)",
      dotR(gK, lK[0], nK[0]) == -1 and dotR(gK, lK[0], lK[0]) == 0 and dotR(gK, nK[0], nK[0]) == 0
      and all(dotR(gK, u_, w_) == 0 for u_ in (lK[0], nK[0]) for w_ in (p, q))
      and sp.cancel(dotR(gK, p, p) - Sig) == 0 and sp.cancel(dotR(gK, q, q) - Sig) == 0 and dotR(gK, p, q) == 0)
C0 = contractC(RK, lK, mh, lK, mh)
C1 = contractC(RK, lK, nK, lK, mh)
C2 = contractC(RK, lK, mh, mhb, nK)
C3 = contractC(RK, lK, nK, mhb, nK)
C4 = contractC(RK, nK, mhb, nK, mhb)
for k_, Ck in ((0, C0), (1, C1), (3, C3), (4, C4)):
    check(f"Psi{k_} = 0 (Kerr, Kinnersley)", Ck[0] == 0 and Ck[1] == 0)
Psi2_re = sp.cancel(C2[0] / (2 * Sig))
Psi2_im = sp.cancel(C2[1] / (2 * Sig))
check("Psi2 = C(l,m,mbar,n) = -M/(r - i a cos)^3  (real and imaginary parts)",
      sp.cancel(Psi2_re + M * reZ3 / Sig**3) == 0 and sp.cancel(Psi2_im + M * imZ3 / Sig**3) == 0)
out(f"[info] elapsed {time.time() - T0:.1f}s")

# ---------------------------------------------------------------- flat single and zeroth copies
g0, Dl0 = kerr(0)
g0inv = g0.inv(method="LU").applyfunc(sp.cancel)
R0 = riemann_lower(g0, g0inv, X)
check("M=0 BL metric is flat (oblate spheroidal Minkowski)",
      all(R0(i, j, k, ll) == 0 for i in range(4) for j in range(4) for k in range(4) for ll in range(4)))
l0, n0, mh0, mhb0 = tetrad(Dl0)
p0, q0 = mh0
check("Flat Kinnersley tetrad normalised (l.n=-1, null l,n, p.p=q.q=Sigma, p.q=0, l,n orthogonal to p,q)",
      dotR(g0, l0[0], n0[0]) == -1 and dotR(g0, l0[0], l0[0]) == 0 and dotR(g0, n0[0], n0[0]) == 0
      and all(dotR(g0, u_, w_) == 0 for u_ in (l0[0], n0[0]) for w_ in (p0, q0))
      and sp.cancel(dotR(g0, p0, p0) - Sig) == 0 and sp.cancel(dotR(g0, q0, q0) - Sig) == 0
      and dotR(g0, p0, q0) == 0)
Alow = [Q * r / Sig, 0, 0, -Q * r * a * s2 / Sig]
F = sp.zeros(4)
for i in range(4):
    for j in range(4):
        F[i, j] = sp.cancel(sp.diff(Alow[j], X[i]) - sp.diff(Alow[i], X[j]))
sqrtg0 = Sig  # sqrt(-g0) in (t,r,x,phi)
check("sqrt(-g_flat) = Sigma in (t,r,x,phi)", sp.cancel(g0.det() + Sig**2) == 0)
Fup = g0inv * F * g0inv.T
maxw = [sp.cancel(sum(sp.diff(sqrtg0 * Fup[mu, nu], X[mu]) for mu in range(4))) for nu in range(4)]
check("A = (Q r/Sigma)(dt - a sin^2 dphi) solves flat vacuum Maxwell", all(v_ == 0 for v_ in maxw))
# Identification with the Lean (Kerr-Schild chart) potential.  At M = 0 the KS chart (t, r, theta, psi)
# and BL (t, r, x, phi) are related by t_KS = t, psi = phi + arctan(r/a), cos(theta) = x, so
# d psi = d phi + a/(r^2+a^2) dr and d theta = -dx/sin.  Jacobian J[new][old]:
Jks = sp.zeros(4)
Jks[0, 0] = 1
Jks[1, 1] = 1
Jks[2, 2] = -1 / S
Jks[3, 3] = 1
Jks[3, 1] = a / (r**2 + a**2)
etaKS = sp.Matrix([[-1, 0, 0, 0], [0, 1, 0, -a * s2], [0, 0, Sig, 0], [0, -a * s2, 0, (r**2 + a**2) * s2]])
check("Lean ksFlatMatrix pulled back by (t, r, x, phi) -> (t, r, theta, psi) is the M = 0 BL metric",
      all(sp.cancel(v_) == 0 for v_ in (Jks.T * etaKS * Jks - g0)))
AKS = sp.Matrix([Q * r / Sig, Q * r / Sig, 0, -Q * r * a * s2 / Sig])  # Lean: (Q r/Sigma) k, k = (1,1,0,-a s)
gauge = sp.Rational(1, 2) * Q * sp.log(r**2 + a**2)
dgauge = sp.Matrix([sp.diff(gauge, X[i]) for i in range(4)])
check("Lean KS-chart potential = this BL potential + d(Q/2 log(r^2+a^2)) (pure gauge, same F)",
      all(sp.cancel(v_) == 0 for v_ in (Jks.T * AKS - sp.Matrix(Alow) - dgauge)))


def Fr(u_, w_):
    return sp.cancel(sum(F[i, j] * u_[i] * w_[j] for i in range(4) for j in range(4)))


check("Phi0 = Phi2 = 0 (F(l,p)=F(l,q)=F(p,n)=F(q,n)=0)",
      all(Fr(u_, w_) == 0 for (u_, w_) in ((l0[0], p0), (l0[0], q0), (p0, n0[0]), (q0, n0[0]))))
Phi1_re = sp.cancel(Fr(l0[0], n0[0]) / 2)
Phi1_im = sp.cancel(Fr(p0, q0) / (2 * Sig))
zeta2 = sp.expand((r + sp.I * a * x) ** 2)  # Q/(2 zetabar^2) = Q zeta^2/(2 Sigma^2)
out(f"[info] Phi1 computed: Re = {sp.factor(Phi1_re)},  Im = {sp.factor(Phi1_im)}")
plus_ok = (sp.cancel(Phi1_re - Q * sp.re(zeta2) / (2 * Sig**2)) == 0
           and sp.cancel(Phi1_im - Q * sp.im(zeta2) / (2 * Sig**2)) == 0)
minus_ok = (sp.cancel(Phi1_re + Q * sp.re(zeta2) / (2 * Sig**2)) == 0
            and sp.cancel(Phi1_im + Q * sp.im(zeta2) / (2 * Sig**2)) == 0)
check("Phi1 = 1/2[F(l,n) + F(mbar,m)] = -Q/(2 (r - i a cos)^2) exactly (MINUS sign in these conventions)",
      minus_ok and not plus_ok)
out("[info] SIGN NOTE: the expected '+Q/(2(r - i a cos)^2)' holds only up to convention: with A_t = +Q r/Sigma"
    " (charge -Q if A_mu = (-Phi, A)) and Phi1 = 1/2[F(l,n) + F(mbar,m)] one gets the minus sign; flipping"
    " Q -> -Q or using Phi1 = 1/2[F(n,l) + F(m,mbar)] restores '+'. Phi1^2, hence the double copy, is"
    " insensitive to this sign.")
zbar = r - sp.I * a * x
S0 = 1 / zbar


def box0(f_):
    return sum(sp.diff(sqrtg0 * sum(g0inv[mu, nu] * sp.diff(f_, X[nu]) for nu in range(4)), X[mu])
               for mu in range(4)) / sqrtg0


boxS = sp.expand_complex(sp.cancel(sp.together(box0(S0))))
check("Zeroth copy S = 1/(r - i a cos) satisfies box_flat S = 0",
      sp.cancel(sp.re(boxS)) == 0 and sp.cancel(sp.im(boxS)) == 0)
# Assemble complex Psi2, Phi1 from their verified exact real/imaginary parts and test the double copy
Psi2c = Psi2_re + sp.I * Psi2_im
Phi1c = Phi1_re + sp.I * Phi1_im
cdirect = sp.expand_complex(sp.together(Psi2c * S0 / Phi1c**2))
cdirect = sp.cancel(sp.re(cdirect)) + sp.I * sp.cancel(sp.im(cdirect))
out(f"[info] c := Psi2 S/Phi1^2 computed directly = {cdirect}  (independent of r, theta)")
cval = -4 * M / Q**2
resid_c = sp.expand_complex(sp.together(Psi2c - cval * Phi1c**2 / S0))
check("Psi2 = c Phi1^2/S with constant c = -4 M/Q^2 (real and imaginary parts, all r, theta)",
      sp.cancel(sp.re(resid_c)) == 0 and sp.cancel(sp.im(resid_c)) == 0)
out("[info] With the alternative normalisation Phi1 -> Q/(r - i a cos)^2 (i.e. without the 1/2) "
    "one gets Psi2 = -(M/Q^2) Phi1^2/S.")
out("[info] NOTE: Psi2 lives on Kerr (Kerr Kinnersley tetrad), Phi1 and S on flat space (flat Kinnersley"
    " tetrad); the relation is a component identity in shared (r,theta) coordinates (special-case identity,"
    " not a theory-level equivalence).")
# sample-point cross-check of Psi2 against the closed form
for (Mv, av, rv, xv) in [(1, sp.Rational(3, 5), 3, sp.Rational(1, 3)),
                         (2, sp.Rational(1, 2), sp.Rational(7, 2), sp.Rational(-2, 5))]:
    sub = {M: Mv, a: av, r: rv, x: xv}
    val = sp.expand_complex(Psi2c.subs(sub))
    expv = sp.expand_complex((-M / zbar**3).subs(sub))
    check(f"Psi2 at (M,a,r,cos)=({Mv},{av},{rv},{xv}) equals -M/(r - i a cos)^3",
          sp.simplify(val - expv) == 0, f"Psi2 = {expv}", ev="exact at sample point")

out("")
out(f"[info] total runtime {time.time() - T0:.1f}s")
out(f"SUMMARY: {NPASS[0]} PASS, {len(FAILS)} FAIL" + (("  FAILED: " + "; ".join(FAILS)) if FAILS else ""))
_logf.close()
sys.exit(1 if FAILS else 0)

