"""HIJ_H_wald_entropy: Wald entropy of the Gauss-Bonnet and Pontryagin couplings on Kerr.

Run:  python -I research/verification/HIJ_H_wald_entropy.py
Writes research/verification/HIJ_H_wald_entropy.log (copy of stdout).

Lagrangian  L = R/(16 pi) + f(phi) (lam_G G + lam_P P),
  G = R^2 - 4 R_ab R^ab + R_abcd R^abcd,
  P = *R_abcd R^abcd,  *R_abcd = 1/2 eps_ab^{ef} R_efcd   (left dual),
  eps_0123 = +1 in the oriented Carter orthonormal frame (e^0 future-directed;
  e^0^e^1^e^2^e^3 = Sigma sin(theta) dt^dr^dtheta^dphi, i.e. (t,r,theta,phi) positively oriented).
Wald:  S = -2 pi oint E^{abcd} eps_ab eps_cd dA,  E^{abcd} = dL/dR_abcd, binormal eps = e^0 ^ e^1
  (eps_01 = +1, eps_ab eps^ab = -2).  Normalisation check: Einstein-Hilbert gives A/4.
Method for dL/dR without index-symmetrisation ambiguity: delta_abcd := eps_ab eps_cd is itself an
algebraic curvature tensor (antisymmetric pairs, pair symmetric, and cyclic because eps^eps = 0), so
E^{abcd} eps_ab eps_cd = d/ds L(R + s delta)|_{s=0} exactly, with E the Riemann-symmetric
projection of dL/dR.  We compute this directional derivative on the exact frame Riemann tensor.
Riemann: computed here from the Kerr BL metric (coordinates t, r, x = cos theta, phi), fully
symbolic in (M, a, r, x), convention R^a_bcd = d_c Gamma^a_db - ..., sphere has R > 0.
Assumption (stated, not checked): phi is assumed constant on the horizon (phi_H), e.g. the
background phi = phi_0 with f'(phi_0) = 0.  A general stationary axisymmetric scalar has
phi(r_+, theta), which is theta-dependent in general; this script does not cover that case.
"""
import site
import sys
import os
import itertools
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


T0 = time.time()
M, a, r = sp.symbols("M a r", positive=True)
x = sp.Symbol("x", real=True)
t, ph = sp.symbols("t phi", real=True)
X = [t, r, x, ph]
Sig = r**2 + a**2 * x**2
Dl = r**2 - 2 * M * r + a**2
s2 = 1 - x**2
g = sp.zeros(4)
g[0, 0] = -(1 - 2 * M * r / Sig)
g[0, 3] = g[3, 0] = -2 * M * a * r * s2 / Sig
g[1, 1] = Sig / Dl
g[2, 2] = Sig / s2
g[3, 3] = (r**2 + a**2 + 2 * M * a**2 * r * s2 / Sig) * s2
ginv = g.inv(method="LU").applyfunc(sp.cancel)
n = 4
dg = [[[sp.diff(g[i, j], X[k]) for k in range(n)] for j in range(n)] for i in range(n)]
G1 = [[[(dg[e][b][c] + dg[e][c][b] - dg[b][c][e]) / 2 for c in range(n)] for b in range(n)] for e in range(n)]
G2 = [[[sp.cancel(sum(ginv[i, e] * G1[e][b][c] for e in range(n))) for c in range(n)] for b in range(n)]
      for i in range(n)]
pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
Rc = {}
for k, (i, b) in enumerate(pairs):
    for (c, d) in pairs[k:]:
        v = (sp.diff(g[i, d], X[b], X[c]) + sp.diff(g[b, c], X[i], X[d])
             - sp.diff(g[i, c], X[b], X[d]) - sp.diff(g[b, d], X[i], X[c])) / 2
        v += sum(G1[f][b][c] * G2[f][i][d] - G1[f][b][d] * G2[f][i][c] for f in range(n))
        v = sp.factor(sp.cancel(v))
        Rc[(i, b, c, d)] = v
        Rc[(c, d, i, b)] = v


def Rcoord(i, b, c, d):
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


out(f"[info] coordinate Riemann computed symbolically in {time.time() - T0:.1f}s")
# Ricci-flatness
ric_ok = True
for b in range(4):
    for d in range(b, 4):
        v = sp.cancel(sum(ginv[i, c] * Rcoord(i, b, c, d) for i in range(4) for c in range(4)))
        ric_ok = ric_ok and v == 0
check("Kerr BL metric is Ricci-flat (all 10 components)", ric_ok)

# ---------------------------------------------------------------- Carter frame
sD, sS, sX = sp.symbols("sqrtDelta sqrtSigma sintheta", positive=True)
# E_A = nrm_A * v_A  (v_A rational vectors in (t,r,x,phi)); d_theta = -sin(theta) d_x
v = [
    [r**2 + a**2, 0, 0, a],
    [0, 1, 0, 0],
    [0, 0, 1, 0],
    [a * s2, 0, 0, 1],
]
nrm = [1 / (sD * sS), sD / sS, -sX / sS, 1 / (sX * sS)]
sq = {sD**2: Dl, sS**2: Sig, sX**2: s2}


def red(e):
    e = sp.expand(e)
    for _ in range(3):
        e = e.subs(sq)
    return e


# frame orthonormality check
eta = sp.diag(-1, 1, 1, 1)
ortho = True
for A in range(4):
    for B in range(A, 4):
        val = sum(v[A][i] * v[B][j] * g[i, j] for i in range(4) for j in range(4))
        val = sp.cancel(red(nrm[A] * nrm[B]) * val)
        ortho = ortho and sp.cancel(val - eta[A, B]) == 0
check("Carter frame E_A is orthonormal w.r.t. Kerr g", ortho)

RF = {}
for k, (A, B) in enumerate(pairs):
    for (C, Dd) in pairs[k:]:
        core = sum(Rcoord(i, j, kk, ll) * v[A][i] * v[B][j] * v[C][kk] * v[Dd][ll]
                   for i in range(4) for j in range(4) for kk in range(4) for ll in range(4)
                   if v[A][i] != 0 and v[B][j] != 0 and v[C][kk] != 0 and v[Dd][ll] != 0)
        core = sp.cancel(core)
        val = 0 if core == 0 else sp.factor(sp.cancel(red(nrm[A] * nrm[B] * nrm[C] * nrm[Dd]) * core))
        RF[(A, B, C, Dd)] = val
        RF[(C, Dd, A, B)] = val


def R4(A, B, C, Dd):
    if A == B or C == Dd:
        return 0
    s = 1
    if A > B:
        A, B = B, A
        s = -s
    if C > Dd:
        C, Dd = Dd, C
        s = -s
    return s * RF[(A, B, C, Dd)]


out(f"[info] Carter-frame Riemann computed in {time.time() - T0:.1f}s")
Zc = M / (r - sp.I * a * x) ** 3
ReZ = sp.cancel(sp.re(sp.expand_complex(Zc)))
ImZ = sp.cancel(sp.im(sp.expand_complex(Zc)))
nonzero = {k: val for k, val in RF.items() if val != 0 and k[:2] <= k[2:]}
out("[info] nonzero independent Carter-frame components: " + ", ".join(
    "R_%d%d%d%d" % k for k in sorted(nonzero)))
expect = {
    (0, 1, 0, 1): -2 * ReZ, (2, 3, 2, 3): 2 * ReZ,
    (0, 2, 0, 2): ReZ, (0, 3, 0, 3): ReZ, (1, 2, 1, 2): -ReZ, (1, 3, 1, 3): -ReZ,
    (0, 1, 2, 3): None, (0, 2, 1, 3): None, (0, 3, 1, 2): None,
}
check("Only the Petrov-D canonical components are nonzero",
      set(nonzero) <= set(expect), str(sorted(set(nonzero) - set(expect))))
for k, e in expect.items():
    if e is not None:
        check("R_%d%d%d%d = %s" % (k + (sp.sstr(sp.nsimplify(e / ReZ)) + " Re Z",)), zero(R4(*k) - e))
c0123 = sp.cancel(R4(0, 1, 2, 3) / ImZ)
c0213 = sp.cancel(R4(0, 2, 1, 3) / ImZ)
c0312 = sp.cancel(R4(0, 3, 1, 2) / ImZ)
check("R_0123, R_0213, R_0312 are constant multiples of Im Z",
      all(sp.cancel(sp.diff(cc, var)) == 0 for cc in (c0123, c0213, c0312) for var in (r, x)),
      f"R_0123 = {c0123} Im Z, R_0213 = {c0213} Im Z, R_0312 = {c0312} Im Z")
out("[info] Hence with Psi2 = -M/(r - i a cos)^3 = -Z:  R_0101 = 2 Re Psi2 = -2 Re Z,  "
    f"R_0123 = {c0123} Im Z")
check("Schwarzschild limit: R_0101 = -2M/r^3", zero(R4(0, 1, 0, 1).subs(a, 0) + 2 * M / r**3))

# ---------------------------------------------------------------- scalars in the frame
eps4 = {}
for p in itertools.permutations(range(4)):
    eps4[p] = sp.combinatorics.Permutation(list(p)).signature()


def eps_low(A, B, C, Dd):
    return eps4.get((A, B, C, Dd), 0)


etad = [-1, 1, 1, 1]


def scalars(Rf):
    """Return (Ricci scalar, G, P) for a frame tensor Rf(A,B,C,D) (all lower, eta frame)."""
    idx = range(4)
    Ric = [[sum(etad[A] * Rf(A, B, A, Dd) for A in idx) for Dd in idx] for B in idx]
    Rs = sum(etad[B] * Ric[B][B] for B in idx)
    Ric2 = sum(etad[B] * etad[Dd] * Ric[B][Dd] ** 2 for B in idx for Dd in idx)
    Riem2 = 0
    Pv = 0
    for A, B, C, Dd in itertools.product(idx, repeat=4):
        rr = Rf(A, B, C, Dd)
        if rr == 0:
            continue
        up = etad[A] * etad[B] * etad[C] * etad[Dd] * rr  # R^ABCD
        Riem2 += rr * up
        # *R_ABCD = 1/2 eps_AB^{EF} R_EFCD
        dual = 0
        for E_, F_ in itertools.permutations(idx, 2):
            e = eps_low(A, B, E_, F_)
            if e:
                dual += sp.Rational(1, 2) * e * etad[E_] * etad[F_] * Rf(E_, F_, C, Dd)
        Pv += dual * up
    return Rs, Rs**2 - 4 * Ric2 + Riem2, Pv


Rs0, G0, P0 = scalars(R4)
G0 = sp.cancel(G0)
P0 = sp.cancel(P0)
check("Frame Ricci scalar = 0", sp.cancel(Rs0) == 0)
Zb2 = sp.expand_complex((M / (r + sp.I * a * x) ** 3) ** 2)  # Zbar^2
check("G = Kretschmann = 48 Re(Z^2) (= 48 Re Zbar^2)", zero(G0 - 48 * sp.re(Zb2)))
cP = sp.cancel(P0 / sp.im(Zb2))
check("P = *R R = c * Im(Zbar^2) with constant c", sp.diff(cP, r) == 0 and sp.diff(cP, x) == 0,
      f"c = {cP}; i.e. K - iP = 48 Zbar^2 with K - iP convention: "
      + ("YES" if cP == 48 else "sign differs (K + iP = 48 Zbar^2)" if cP == -48 else str(cP)))

# ---------------------------------------------------------------- Wald contractions
s = sp.Symbol("s")
epsB = {(0, 1): 1, (1, 0): -1}


def delta(A, B, C, Dd):
    return epsB.get((A, B), 0) * epsB.get((C, Dd), 0)


check("binormal normalisation eps_ab eps^ab = -2",
      sum(etad[A] * etad[B] * epsB.get((A, B), 0) ** 2 for A in range(4) for B in range(4)) == -2)
# delta is an algebraic curvature tensor (cyclic identity)
cyc = all(delta(A, B, C, Dd) + delta(A, C, Dd, B) + delta(A, Dd, B, C) == 0
          for A, B, C, Dd in itertools.product(range(4), repeat=4))
check("delta_abcd = eps_ab eps_cd satisfies the cyclic identity (so dL/dR.delta is unambiguous)", cyc)


def Rpert(A, B, C, Dd):
    return R4(A, B, C, Dd) + s * delta(A, B, C, Dd)


Rs1, G1s, P1s = scalars(Rpert)
dEH = sp.cancel(sp.diff(Rs1, s).subs(s, 0))
dG = sp.cancel(sp.diff(G1s, s).subs(s, 0))
dP = sp.cancel(sp.diff(P1s, s).subs(s, 0))
check("dR/dR_abcd eps eps = -2  =>  S_EH = -2pi (1/16pi)(-2) A = A/4", dEH == -2)
check("dG/dR_abcd eps_ab eps_cd = 8 R_0101 = -16 Re Z (Ricci-flat: R^2, Ric^2 terms drop)",
      zero(dG - 8 * R4(0, 1, 0, 1)) and zero(dG + 16 * ReZ))
check("dP/dR_abcd eps_ab eps_cd = 8 *R_0101 = 8 R_0123",
      zero(dP - 8 * R4(0, 1, 2, 3)), f"= {sp.factor(sp.cancel(dP / ImZ))} Im Z")
# Projection check: *R has Riemann symmetries on Ricci-flat Kerr (so E_P = 2 *R exactly)


def dualR(A, B, C, Dd):
    return sum(sp.Rational(1, 2) * eps_low(A, B, E_, F_) * etad[E_] * etad[F_] * R4(E_, F_, C, Dd)
               for E_ in range(4) for F_ in range(4) if eps_low(A, B, E_, F_))


pair_ok = all(zero(dualR(A, B, C, Dd) - dualR(C, Dd, A, B)) for A, B, C, Dd in itertools.product(range(4), repeat=4))
cyc_ok = all(zero(dualR(A, B, C, Dd) + dualR(A, C, Dd, B) + dualR(A, Dd, B, C))
             for A, B, C, Dd in itertools.product(range(4), repeat=4))
check("*R is pair-symmetric and cyclic on Kerr (E_P = 2 lam_P f *R^abcd needs no projection)",
      pair_ok and cyc_ok)

# ---------------------------------------------------------------- horizon integrals
rP = sp.Symbol("r_p", positive=True)
Mh = (rP**2 + a**2) / (2 * rP)
hsub = {M: Mh}
dGh = sp.cancel(dG.subs(hsub).subs(r, rP))
dPh = sp.cancel(dP.subs(hsub).subs(r, rP))
dA_dx = rP**2 + a**2  # dA = (r+^2+a^2) dx dphi
lamG, lamP, fH = sp.symbols("lambda_G lambda_P f_H")
S_G = sp.simplify(-2 * sp.pi * lamG * fH * 2 * sp.pi * sp.integrate(dGh * dA_dx, (x, -1, 1)))
S_P = sp.simplify(-2 * sp.pi * lamP * fH * 2 * sp.pi * sp.integrate(dPh * dA_dx, (x, -1, 1)))
check("S_G = 64 pi^2 f(phi_H) lam_G = 32 pi^2 f lam_G chi(S^2), independent of a and M",
      sp.simplify(S_G - 64 * sp.pi**2 * lamG * fH) == 0, f"S_G = {S_G}")
check("S_P = 0 after integration", sp.simplify(S_P) == 0, f"S_P = {S_P}")
check("S_P integrand is NOT pointwise zero (odd in cos theta, nonzero for a != 0)",
      dPh != 0 and zero(dPh + dPh.subs(x, -x)), f"integrand dP|_H = {sp.factor(dPh)}")
KGh = (rP**2 + a**2) * (rP**2 - 3 * a**2 * x**2) / (rP**2 + a**2 * x**2) ** 3
check("At r+: R_2323 = K_G (intrinsic Gaussian curvature) and dG integrand = -8 K_G",
      zero(R4(2, 3, 2, 3).subs(hsub).subs(r, rP) - KGh) and zero(dGh + 8 * KGh))
check("Jacobson-Myers match: with lam_G f = alpha/(16 pi), S_G = (alpha/2) oint ^(2)R dA = 4 pi alpha",
      sp.simplify(S_G.subs(lamG, sp.Symbol("alpha") / (16 * sp.pi * fH)) - 4 * sp.pi * sp.Symbol("alpha")) == 0,
      "JM: S = (1/4) oint (1 + 2 alpha ^(2)R) dA, ^(2)R = 2 K_G")
ImZh = sp.cancel(ImZ.subs(hsub).subs(r, rP))
ReZh = sp.cancel(ReZ.subs(hsub).subs(r, rP))
out(f"[info] horizon integrands: E_G.eps.eps = -16 lam_G f Re Z|_H ;  E_P.eps.eps = "
    f"{sp.factor(sp.cancel(dPh / ImZh))} lam_P f Im Z|_H")
check("Integrand relations hold at the horizon in terms of Z|_H",
      zero(dGh + 16 * ReZh) and sp.diff(sp.cancel(dPh / ImZh), x) == 0)

out("")
out(f"[info] total runtime {time.time() - T0:.1f}s")
out(f"SUMMARY: {NPASS[0]} PASS, {len(FAILS)} FAIL" + (("  FAILED: " + "; ".join(FAILS)) if FAILS else ""))
_logf.close()
sys.exit(1 if FAILS else 0)
