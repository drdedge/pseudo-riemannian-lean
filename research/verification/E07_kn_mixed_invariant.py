"""E-07 exact symbolic computation of G + beta P on Kerr-Newman (SymPy).

Run:  python -I research/verification/E07_kn_mixed_invariant.py

Conventions (mirroring the Lean sources):
  * Boyer-Lindquist x = (t, r, theta, phi), signature (-,+,+,+), G = c = 1, Gaussian units:
        Sigma = r^2 + a^2 cos^2 th,   Delta = r^2 - 2 M r + a^2 + Q^2.
  * Carter coframe exactly as `kerrCoframeMatrix` (KerrTetrad.lean), with Delta -> Delta_KN:
        e^0 = sqrt(Delta/Sigma) (dt - a sin^2 th dphi),  e^1 = sqrt(Sigma/Delta) dr,
        e^2 = sqrt(Sigma) dth,  e^3 = (sin th/sqrt(Sigma)) (-a dt + (r^2+a^2) dphi).
    det(e) = Sigma sin th > 0, so the orientation is e^0^e^1^e^2^e^3, lower eps_0123 = +1.
  * P = framePontryagin = sum eta.eta.eta.eta R_pqcd (*R)_pqcd with the `lorentzLeftDual`
    table of KerrInvariants.lean ((*R)_01cd = R_23cd, (*R)_23cd = -R_01cd, ...), i.e.
    (*R)_pqcd = 1/2 eps_pq^rs R_rscd with lower eps_0123 = +1 (`kerrPontryagin`).
  * G = R_abcd R^abcd - 4 R_ab R^ab + R^2 (`gaussBonnetDensity`).
  * Kerr (Q = 0, proved in Lean): K = 48 (I^2 - J^2), P = -96 I J,
        I = M r (r^2 - 3 a^2 c^2)/Sigma^3, J = M a c (3 r^2 - a^2 c^2)/Sigma^3, c = cos th.

Result checked here (zeta = r + i a cos th):
    Psi2 := -(M zeta - Q^2)/(conj(zeta)^3 zeta) = -(M zeta - Q^2) zeta^2 / Sigma^3,
    Weyl in the Carter frame has the Kerr pattern with I + iJ = -Psi2,
    G = 48 Re Psi2^2 - 8 Q^4/Sigma^4,   P = -48 Im Psi2^2,
    G + beta P = 48 Re[(1 + i beta) Psi2^2] - 8 Q^4/Sigma^4.
The conjecture as literally written, with Psi2' = conj(Psi2) = -(M conj(zeta) - Q^2)/(zeta^3
conj(zeta)), equals G - beta P in the Lean orientation (it is right for eps^0123 > 0).
"""
import cmath
import math
import site
import sys
from fractions import Fraction
from itertools import permutations

try:
    import sympy  # noqa: F401
except ModuleNotFoundError:
    sys.path.append(site.getusersitepackages())

import sympy as sp

results = []


def report(name, ok, detail=""):
    results.append((name, bool(ok)))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  -- {detail}" if detail else ""), flush=True)


def is_zero(e):
    return sp.cancel(sp.together(e)) == 0


r, c, a, M, Q, beta = sp.symbols("r c a M Q beta", real=True)
Sig = r**2 + a**2 * c**2
Del = r**2 - 2 * M * r + a**2 + Q**2
s2 = 1 - c**2  # sin^2 theta
y = a * c
zeta = r + sp.I * y

PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
ETA = [-1, 1, 1, 1]  # sigDiag 3 (-1)

# =====================================================================================
# Part 1. Symbolic coordinate Riemann tensor in x = (t, r, c, phi), c = cos theta.
#   dtheta^2 = dc^2/(1 - c^2); all components are rational in (r, c, a, M, Q).
#   Orientation: dc = -sin th dtheta, so eps_{t r c phi} = -Sigma (from eps_{t r th phi} = +Sigma sin th).
# =====================================================================================
gtt = -(Del - a**2 * s2) / Sig
gtp = -a * s2 * (r**2 + a**2 - Del) / Sig
gpp = s2 * ((r**2 + a**2) ** 2 - Del * a**2 * s2) / Sig
g = sp.Matrix(
    [[gtt, 0, 0, gtp], [0, Sig / Del, 0, 0], [0, 0, Sig / s2, 0], [gtp, 0, 0, gpp]]
).applyfunc(sp.cancel)
detTP = sp.factor(sp.cancel(gtt * gpp - gtp**2))
report("1a. g_tt g_pp - g_tp^2 == -Delta sin^2 th", is_zero(detTP + Del * s2))
ginv = sp.zeros(4, 4)
ginv[0, 0] = sp.cancel(gpp / detTP)
ginv[3, 3] = sp.cancel(gtt / detTP)
ginv[0, 3] = ginv[3, 0] = sp.cancel(-gtp / detTP)
ginv[1, 1] = sp.cancel(Del / Sig)
ginv[2, 2] = sp.cancel(s2 / Sig)
report("1b. g * g^-1 == 1", all(is_zero(v) for v in (g * ginv - sp.eye(4))))

VARS = {1: r, 2: c}


def D(f, k):
    return sp.diff(f, VARS[k]) if k in VARS else sp.Integer(0)


dg = [[[sp.cancel(D(g[i, j], k)) for j in range(4)] for i in range(4)] for k in range(4)]
Gam = [[[None] * 4 for _ in range(4)] for _ in range(4)]
for A_ in range(4):
    for b_ in range(4):
        for c_ in range(b_, 4):
            v = sum(
                ginv[A_, d_] * (dg[b_][d_][c_] + dg[c_][d_][b_] - dg[d_][b_][c_]) for d_ in range(4)
            ) / 2
            Gam[A_][b_][c_] = Gam[A_][c_][b_] = sp.cancel(v)
print("   Christoffels done", flush=True)

# R^a_{bcd} = d_c Gam^a_{db} - d_d Gam^a_{cb} + Gam^a_{ce} Gam^e_{db} - Gam^a_{de} Gam^e_{cb}
Rup = {}
for A_ in range(4):
    for b_ in range(4):
        for (c_, d_) in PAIRS:
            v = (
                D(Gam[A_][d_][b_], c_)
                - D(Gam[A_][c_][b_], d_)
                + sum(Gam[A_][c_][e] * Gam[e][d_][b_] - Gam[A_][d_][e] * Gam[e][c_][b_] for e in range(4))
            )
            Rup[(A_, b_, c_, d_)] = sp.cancel(sp.together(v))
print("   Riemann R^a_bcd done", flush=True)

# lower bivector matrix R_{(ab)(cd)}
Rlow = {}
for (A_, b_) in PAIRS:
    for (c_, d_) in PAIRS:
        Rlow[((A_, b_), (c_, d_))] = sp.cancel(sum(g[A_, e] * Rup[(e, b_, c_, d_)] for e in range(4)))
sym_ok = all(is_zero(Rlow[(P, Qp)] - Rlow[(Qp, P)]) for P in PAIRS for Qp in PAIRS)
report("1c. pair symmetry R_(ab)(cd) == R_(cd)(ab)", sym_ok)

# =====================================================================================
# Part 2. Carter-frame components (Lean coframe), via a tiny algebra for the radicals
#   SS = sqrt(Sigma), SD = sqrt(Delta), SN = sin theta, with SS^2 = Sigma, SD^2 = Delta, SN^2 = 1-c^2.
# Frame vectors (dual to kerrCoframeMatrix) in x = (t, r, c, phi); d_theta = -SN d_c:
#   e_0 = ((r^2+a^2) d_t + a d_phi)/(SD SS),  e_1 = (SD/SS) d_r,  e_2 = -(SN/SS) d_c,
#   e_3 = (a SN d_t + d_phi/SN)/SS.
# A "radical polynomial" is a dict {(i,j,k) in {0,1}^3: rational coefficient}.
# =====================================================================================
SQ = (Sig, Del, s2)


def rmul(p1, p2):
    out = {}
    for k1, v1 in p1.items():
        for k2, v2 in p2.items():
            coeff = v1 * v2
            key = []
            for idx in range(3):
                e = k1[idx] + k2[idx]
                if e == 2:
                    coeff = coeff * SQ[idx]
                key.append(e % 2)
            key = tuple(key)
            out[key] = out.get(key, 0) + coeff
    return out


def radd(p1, p2, s=1):
    out = dict(p1)
    for k, v in p2.items():
        out[k] = out.get(k, 0) + s * v
    return out


def rscale(p, f):
    return {k: v * f for k, v in p.items()}


# 1/(SD SS) = SD SS/(Delta Sigma), 1/SS = SS/Sigma, 1/SN = SN/(1-c^2)
E = [[{} for _ in range(4)] for _ in range(4)]  # E[a][mu]
E[0][0] = {(1, 1, 0): (r**2 + a**2) / (Del * Sig)}
E[0][3] = {(1, 1, 0): a / (Del * Sig)}
E[1][1] = {(1, 1, 0): sp.Integer(1) / Sig}
E[2][2] = {(1, 0, 1): -sp.Integer(1) / Sig}
E[3][0] = {(1, 0, 1): a / Sig}
E[3][3] = {(1, 0, 1): sp.Integer(1) / (Sig * s2)}


def W(ab, mn):
    (A_, b_), (m, n) = ab, mn
    return radd(rmul(E[A_][m], E[b_][n]), rmul(E[A_][n], E[b_][m]), -1)


Wt = {(ab, mn): W(ab, mn) for ab in PAIRS for mn in PAIRS}
F = {}
rad_ok = True
for AB in PAIRS:
    for CD in PAIRS:
        acc = {}
        for P in PAIRS:
            wp = Wt[(AB, P)]
            if not any(v != 0 for v in wp.values()):
                continue
            for Qp in PAIRS:
                wq = Wt[(CD, Qp)]
                if not any(v != 0 for v in wq.values()):
                    continue
                acc = radd(acc, rscale(rmul(wp, wq), Rlow[(P, Qp)]))
        val = sp.Integer(0)
        for k, v in acc.items():
            v = sp.cancel(sp.together(v))
            if k == (0, 0, 0):
                val = v
            elif v != 0:
                rad_ok = False
        F[(AB, CD)] = val
report("2a. every Carter-frame component R_(ab)(cd) is rational (radical parts cancel)", rad_ok)
print("   frame Riemann done", flush=True)


def frameR(p, q, c_, d_):
    s1 = 1 if p < q else (-1 if q < p else 0)
    s2_ = 1 if c_ < d_ else (-1 if d_ < c_ else 0)
    if s1 == 0 or s2_ == 0:
        return sp.Integer(0)
    return s1 * s2_ * F[((min(p, q), max(p, q)), (min(c_, d_), max(c_, d_)))]


# ---- Lean-literal invariants in the frame
def lorentzLeftDual(R, p, q, c_, d_):
    tab = {
        (0, 1): (1, (2, 3)), (0, 2): (-1, (1, 3)), (0, 3): (1, (1, 2)),
        (1, 2): (-1, (0, 3)), (1, 3): (1, (0, 2)), (2, 3): (-1, (0, 1)),
        (1, 0): (-1, (2, 3)), (2, 0): (1, (1, 3)), (3, 0): (-1, (1, 2)),
        (2, 1): (1, (0, 3)), (3, 1): (-1, (0, 2)), (3, 2): (1, (0, 1)),
    }
    if (p, q) not in tab:
        return sp.Integer(0)
    sg, (u, v) = tab[(p, q)]
    return sg * R(u, v, c_, d_)


def framePontryagin(R):
    tot = sp.Integer(0)
    for p in range(4):
        for q in range(4):
            if p == q:
                continue
            for c_ in range(4):
                for d_ in range(4):
                    if c_ == d_:
                        continue
                    tot += ETA[p] * ETA[q] * ETA[c_] * ETA[d_] * R(p, q, c_, d_) * lorentzLeftDual(R, p, q, c_, d_)
    return sp.cancel(sp.together(tot))


def frameInvariants(R):
    K = sum(
        ETA[p] * ETA[q] * ETA[c_] * ETA[d_] * R(p, q, c_, d_) ** 2
        for p in range(4) for q in range(4) for c_ in range(4) for d_ in range(4)
    )
    Ric = [[sp.cancel(sum(ETA[A_] * R(A_, b_, A_, d_) for A_ in range(4))) for d_ in range(4)] for b_ in range(4)]
    Rs = sp.cancel(sum(ETA[b_] * Ric[b_][b_] for b_ in range(4)))
    Ric2 = sum(ETA[A_] * ETA[b_] * Ric[A_][b_] ** 2 for A_ in range(4) for b_ in range(4))
    K = sp.cancel(sp.together(K))
    Ric2 = sp.cancel(sp.together(Ric2))
    return K, Ric, Rs, Ric2


K_f, Ric_f, R_f, Ric2_f = frameInvariants(frameR)
G_f = sp.cancel(K_f - 4 * Ric2_f + R_f**2)
P_f = framePontryagin(frameR)
print("   frame invariants done", flush=True)

# ---- closed forms
Psi2_num = sp.expand(-(M * zeta - Q**2) * zeta**2)  # Psi2 = Psi2_num / Sigma^3
re_Psi2, im_Psi2 = [sp.expand(x) / Sig**3 for x in Psi2_num.as_real_imag()]
Psi2sq_num = sp.expand(zeta**4 * (M * zeta - Q**2) ** 2)  # Psi2^2 = Psi2sq_num / Sigma^6
re_P2, im_P2 = [sp.expand(x) / Sig**6 for x in Psi2sq_num.as_real_imag()]
report(
    "2b. Psi2 := -(M zeta - Q^2)/(conj(zeta)^3 zeta) == -(M zeta - Q^2) zeta^2/Sigma^3 "
    "(checked at the level of (Psi2 * conj(zeta)^3 zeta + M zeta - Q^2) * Sigma^3 == 0)",
    sp.expand(Psi2_num * sp.expand(sp.conjugate(zeta) ** 3 * zeta) + (M * zeta - Q**2) * sp.expand(Sig**3)) == 0,
)
report(
    "2c. Psi2^2 == zeta^4 (M zeta - Q^2)^2 / Sigma^6 (Re/Im)",
    is_zero(re_Psi2**2 - im_Psi2**2 - re_P2) and is_zero(2 * re_Psi2 * im_Psi2 - im_P2),
)

# ---- Ricci (Einstein-Maxwell) bookkeeping
q4 = Q**4 / Sig**4
report("3a. scalar curvature R == 0", R_f == 0)
ric_diag = [sp.cancel(Ric_f[i][i] * Sig**2 / Q**2) for i in range(4)]
ric_off = all(Ric_f[i][j] == 0 for i in range(4) for j in range(4) if i != j)
report(
    "3b. frame Ricci R_ab == (Q^2/Sigma^2) diag(1, -1, 1, 1), off-diagonal 0",
    ric_off and ric_diag == [1, -1, 1, 1],
    f"diag * Sigma^2/Q^2 = {ric_diag}",
)
report("3c. R_ab R^ab == 4 Q^4/Sigma^4", is_zero(Ric2_f - 4 * q4))

# ---- Weyl tensor and Psi2
def frameC(p, q, c_, d_):
    eta = lambda i, j: ETA[i] if i == j else 0  # noqa: E731
    return (
        frameR(p, q, c_, d_)
        - sp.Rational(1, 2) * (eta(p, c_) * Ric_f[q][d_] - eta(p, d_) * Ric_f[q][c_]
                               - eta(q, c_) * Ric_f[p][d_] + eta(q, d_) * Ric_f[p][c_])
        + R_f / 6 * (eta(p, c_) * eta(q, d_) - eta(p, d_) * eta(q, c_))
    )


I_W = sp.cancel(-frameC(0, 1, 0, 1) / 2)
J_W = sp.cancel(frameC(0, 1, 2, 3) / 2)


def kerrPattern(I_, J_):
    return {
        ((0, 1), (0, 1)): -2 * I_, ((0, 1), (2, 3)): 2 * J_, ((0, 2), (0, 2)): I_,
        ((0, 2), (1, 3)): J_, ((0, 3), (0, 3)): I_, ((0, 3), (1, 2)): -J_,
        ((1, 2), (0, 3)): -J_, ((1, 2), (1, 2)): -I_, ((1, 3), (0, 2)): J_,
        ((1, 3), (1, 3)): -I_, ((2, 3), (0, 1)): 2 * J_, ((2, 3), (2, 3)): 2 * I_,
    }


pat = kerrPattern(I_W, J_W)
weyl_ok = all(
    is_zero(frameC(*AB, *CD) - pat.get((AB, CD), 0)) for AB in PAIRS for CD in PAIRS
)
report("4a. Carter-frame Weyl table == kerrFrameRUpper pattern with (I, J) -> (I_W, J_W)", weyl_ok)
report("4b. I_W + i J_W == -Psi2 (I_W = -Re Psi2, J_W = -Im Psi2)",
       is_zero(I_W + re_Psi2) and is_zero(J_W + im_Psi2))
C2 = sp.cancel(sp.together(sum(
    ETA[p] * ETA[q] * ETA[c_] * ETA[d_] * frameC(p, q, c_, d_) ** 2
    for p in range(4) for q in range(4) for c_ in range(4) for d_ in range(4))))
PC = framePontryagin(frameC)
report("4c. C_abcd C^abcd == 48 Re Psi2^2 == 48 (I_W^2 - J_W^2)", is_zero(C2 - 48 * re_P2) and is_zero(C2 - 48 * (I_W**2 - J_W**2)))
report("4d. Pontryagin of Weyl == Pontryagin of Riemann == -96 I_W J_W == -48 Im Psi2^2",
       is_zero(PC - P_f) and is_zero(P_f + 96 * I_W * J_W) and is_zero(P_f + 48 * im_P2))

# ---- main closed forms
report("5a. Kretschmann == 48 Re Psi2^2 + 8 Q^4/Sigma^4  (= C^2 + 2 Ric^2 - R^2/3)",
       is_zero(K_f - 48 * re_P2 - 8 * q4))
report("5b. G == 48 Re Psi2^2 - 8 Q^4/Sigma^4  (= C^2 - 2 Ric^2 + 2R^2/3; -4 Ric^2 = -16 Q^4/Sigma^4)",
       is_zero(G_f - 48 * re_P2 + 8 * q4))
report("5c. P == -48 Im Psi2^2 (no Ricci contribution)", is_zero(P_f + 48 * im_P2))
mixed = G_f + beta * P_f
rhs_correct = 48 * (re_P2 - beta * im_P2) - 8 * q4  # 48 Re[(1+i beta) Psi2^2] - 8 Q^4/Sigma^4
report("5d. G + beta P == 48 Re[(1 + i beta) Psi2^2] - 8 Q^4/Sigma^4  [Lean orientation]",
       is_zero(mixed - rhs_correct))
# explicit real polynomial form over Sigma^6
NUM = sp.expand(sp.re(sp.expand((1 + sp.I * beta) * Psi2sq_num)) * 48 - 8 * Q**4 * Sig**2)
report("5e. G + beta P == {48 Re[(1+i beta) zeta^4 (M zeta - Q^2)^2] - 8 Q^4 Sigma^2} / Sigma^6",
       is_zero(mixed - NUM / Sig**6))


def Qn(n):
    return sp.expand(sp.re(sp.expand((1 + sp.I * beta) * zeta**n)))


report("5f. numerator == 48 [M^2 Q6 - 2 M Q^2 Q5 + Q^4 Q4] - 8 Q^4 Sigma^2,  Qn = Re[(1+i beta)(r+i a c)^n]",
       sp.expand(NUM - (48 * (M**2 * Qn(6) - 2 * M * Q**2 * Qn(5) + Q**4 * Qn(4)) - 8 * Q**4 * Sig**2)) == 0)
# the conjecture as literally stated: Psi2' = -(M conj(zeta) - Q^2)/(zeta^3 conj(zeta)) = conj(Psi2)
rhs_literal = 48 * (re_P2 + beta * im_P2) - 8 * q4  # Re[(1+i b) conj(w)] = Re w + b Im w
report("5g. literal conjecture RHS (Psi2' = conj Psi2) == G - beta P, i.e. LHS - RHS == 2 beta P "
       "(conjecture holds only after beta -> -beta, i.e. for eps^0123 > 0)",
       is_zero(mixed - rhs_literal - 2 * beta * P_f) and not is_zero(P_f))

# ---- reductions
I_L = M * r * (r**2 - 3 * a**2 * c**2) / Sig**3
J_L = M * a * c * (3 * r**2 - a**2 * c**2) / Sig**3
Fq0 = {k: sp.cancel(v.subs(Q, 0)) for k, v in F.items()}
patL = kerrPattern(I_L, J_L)
report("6a. Q=0: Carter-frame Riemann == Lean kerrFrameRUpper table (same sign convention)",
       all(is_zero(Fq0[(AB, CD)] - patL.get((AB, CD), 0)) for AB in PAIRS for CD in PAIRS))
report("6b. Q=0: G == K == 48 (I^2 - J^2), P == -96 I J  (kerr_kretschmann_eq_curv, kerr_pontryagin)",
       is_zero(G_f.subs(Q, 0) - 48 * (I_L**2 - J_L**2)) and is_zero(K_f.subs(Q, 0) - 48 * (I_L**2 - J_L**2))
       and is_zero(P_f.subs(Q, 0) + 96 * I_L * J_L))
Yv = sp.symbols("Y", real=True)
mixedSextic = (r**6 - 15 * r**4 * Yv**2 + 15 * r**2 * Yv**4 - Yv**6) - beta * (
    6 * r**5 * Yv - 20 * r**3 * Yv**3 + 6 * r * Yv**5)
report("6c. Q=0: G + beta P == 48 M^2 mixedSextic(beta, r, a cos th)/Sigma^6  (kerr_gaussBonnet_add_pontryagin_eq)",
       is_zero(mixed.subs(Q, 0) - 48 * M**2 * mixedSextic.subs(Yv, a * c) / Sig**6))
report("6d. a=0 (RN): K == 48M^2/r^6 - 96MQ^2/r^7 + 56Q^4/r^8  (rn_kretschmann)",
       is_zero(K_f.subs(a, 0) - (48 * M**2 / r**6 - 96 * M * Q**2 / r**7 + 56 * Q**4 / r**8)))
report("6e. a=0 (RN): G == 48M^2/r^6 - 96MQ^2/r^7 + 40Q^4/r^8, P == 0",
       is_zero(G_f.subs(a, 0) - (48 * M**2 / r**6 - 96 * M * Q**2 / r**7 + 40 * Q**4 / r**8))
       and P_f.subs(a, 0) == 0)

# ---- coordinate-tensor cross-check of the invariants (pair formalism, eps_{t r c phi} = -Sigma).
# The symbolic 6x6 products are slow, so the coordinate contraction is evaluated exactly at
# rational points (all 5 parameters random rationals) and compared with the symbolic frame results.
def perm_sign(seq):
    seq = list(seq)
    sgn = 1
    for i in range(len(seq)):
        for j in range(i + 1, len(seq)):
            if seq[i] > seq[j]:
                sgn = -sgn
    return sgn


def coord_invariants(sub):
    gi = ginv.subs(sub)
    RL = {k: v.subs(sub) for k, v in Rlow.items()}
    X = sp.Matrix(6, 6, lambda i, j: sum(
        gi[PAIRS[i][0], m] * gi[PAIRS[i][1], n] * RL[((min(m, n), max(m, n)), PAIRS[j])] * (1 if m < n else -1)
        for m in range(4) for n in range(4) if m != n))
    Ghat = sp.Matrix(6, 6, lambda i, j: gi[PAIRS[i][0], PAIRS[j][0]] * gi[PAIRS[i][1], PAIRS[j][1]]
                     - gi[PAIRS[i][1], PAIRS[j][0]] * gi[PAIRS[i][0], PAIRS[j][1]])
    eps0123 = (-Sig).subs(sub)
    EPS = sp.Matrix(6, 6, lambda i, j: eps0123 * perm_sign(PAIRS[i] + PAIRS[j])
                    if len(set(PAIRS[i] + PAIRS[j])) == 4 else 0)
    K_c = 4 * (X * X).trace()  # R^ab_cd R^cd_ab
    V = X * Ghat * X.T  # V[A, C] = R^{A}_{B} R^{C B}
    P_c = 4 * sum(EPS[i, j] * V[i, j] for i in range(6) for j in range(6))
    return sp.nsimplify(K_c), sp.nsimplify(P_c)


rpts = [
    {r: sp.Rational(9, 4), c: sp.Rational(2, 7), M: sp.Rational(5, 6), a: sp.Rational(3, 8), Q: sp.Rational(2, 5)},
    {r: sp.Rational(-3, 5), c: sp.Rational(-4, 9), M: sp.Rational(7, 3), a: sp.Rational(-6, 5), Q: sp.Rational(5, 4)},
    {r: sp.Rational(11, 3), c: sp.Rational(1, 3), M: sp.Rational(1, 2), a: sp.Rational(9, 10), Q: sp.Rational(1, 7)},
]
ok7a = ok7b = True
for sub in rpts:
    K_c, P_c = coord_invariants(sub)
    ok7a &= K_c == K_f.subs(sub)
    ok7b &= P_c == P_f.subs(sub) and P_c != 0
report("7a. coordinate R^ab_cd R^cd_ab == frame Kretschmann (exact, 3 rational points)", ok7a)
report("7b. coordinate (1/2) eps_pqrs R^rs_cd R^pqcd (eps_{t r c phi} = -Sigma) == Lean frame P "
       "(exact, 3 rational points)", ok7b)

# =====================================================================================
# Part 3. Independent exact brute-force spot checks in x = (t, r, theta, phi) with trig,
# metric g = e^T eta e from the Lean coframe matrix, full index sums, Fraction arithmetic,
# eps_{mu nu rho sigma} = det(e) [mu nu rho sigma]. Points with rational cos/sin theta.
# =====================================================================================
th = sp.symbols("theta", real=True)
SigT = r**2 + a**2 * sp.cos(th) ** 2
DelT = Del
sS, sD = sp.sqrt(SigT), sp.sqrt(DelT)
Ecf = sp.Matrix([
    [sD / sS, 0, 0, -a * sp.sin(th) ** 2 * sD / sS],
    [0, sS / sD, 0, 0],
    [0, 0, sS, 0],
    [-a * sp.sin(th) / sS, 0, 0, (r**2 + a**2) * sp.sin(th) / sS],
])
# sqrt(Delta)^2 and sqrt(Sigma)^2 combine automatically, so g is free of radicals; no simplify
# (simplify output is hash-seed dependent).
gT = Ecf.T * sp.diag(-1, 1, 1, 1) * Ecf
detE = sp.cancel(Ecf.det())
XT = [None, r, th, None]
dgT = [[[sp.diff(gT[i, j], XT[k]) if XT[k] is not None else 0 for j in range(4)] for i in range(4)] for k in range(4)]
ddgT = [[[[sp.diff(dgT[k][i][j], XT[l]) if XT[l] is not None else 0 for j in range(4)] for i in range(4)]
          for k in range(4)] for l in range(4)]


def to_frac(v):
    v = sp.cancel(v)
    assert v.is_Rational, v
    return Fraction(int(v.p), int(v.q))


def brute(pt):
    s0 = sp.sqrt(1 - pt["c"] ** 2)
    assert s0.is_Rational and s0 > 0
    subs = {r: pt["r"], sp.cos(th): pt["c"], sp.sin(th): s0, M: pt["M"], a: pt["a"], Q: pt["Q"]}

    def ev(e):
        return to_frac(sp.sympify(e).xreplace(subs))

    gN = [[ev(gT[i, j]) for j in range(4)] for i in range(4)]
    dN = [[[ev(dgT[k][i][j]) for j in range(4)] for i in range(4)] for k in range(4)]
    ddN = [[[[ev(ddgT[l][k][i][j]) for j in range(4)] for i in range(4)] for k in range(4)] for l in range(4)]
    det_e = ev(detE)
    gm = sp.Matrix(4, 4, lambda i, j: sp.Rational(gN[i][j].numerator, gN[i][j].denominator))
    gi_ = gm.inv()
    gi = [[Fraction(int(gi_[i, j].p), int(gi_[i, j].q)) for j in range(4)] for i in range(4)]
    R4 = range(4)
    S = [[[dN[b][d][c_] + dN[c_][d][b] - dN[d][b][c_] for c_ in R4] for b in R4] for d in R4]  # S[d][b][c]
    Gm = [[[sum(gi[A_][d] * S[d][b][c_] for d in R4) / 2 for c_ in R4] for b in R4] for A_ in R4]
    dgi = [[[-sum(gi[A_][m] * dN[e][m][n] * gi[n][d] for m in R4 for n in R4) for d in R4] for A_ in R4] for e in R4]
    dS = [[[[ddN[e][b][d][c_] + ddN[e][c_][d][b] - ddN[e][d][b][c_] for c_ in R4] for b in R4] for d in R4] for e in R4]
    dGm = [[[[sum(dgi[e][A_][d] * S[d][b][c_] + gi[A_][d] * dS[e][d][b][c_] for d in R4) / 2 for c_ in R4]
             for b in R4] for A_ in R4] for e in R4]  # dGm[e][a][b][c] = d_e Gam^a_bc
    Ru = [[[[dGm[c_][A_][d][b] - dGm[d][A_][c_][b]
             + sum(Gm[A_][c_][e] * Gm[e][d][b] - Gm[A_][d][e] * Gm[e][c_][b] for e in R4)
             for d in R4] for c_ in R4] for b in R4] for A_ in R4]
    Rl = [[[[sum(gN[A_][e] * Ru[e][b][c_][d] for e in R4) for d in R4] for c_ in R4] for b in R4] for A_ in R4]
    Rmix = [[[[sum(gi[b][f] * Ru[A_][f][c_][d] for f in R4) for d in R4] for c_ in R4] for b in R4] for A_ in R4]  # R^ab_cd
    Rall = [[[[sum(Rmix[A_][b][m][n] * gi[m][c_] * gi[n][d] for m in R4 for n in R4) for d in R4] for c_ in R4]
             for b in R4] for A_ in R4]
    K = sum(Rl[A_][b][c_][d] * Rall[A_][b][c_][d] for A_ in R4 for b in R4 for c_ in R4 for d in R4)
    Ric = [[sum(Ru[A_][b][A_][d] for A_ in R4) for d in R4] for b in R4]
    Ricu = [[sum(gi[A_][m] * gi[b][n] * Ric[m][n] for m in R4 for n in R4) for b in R4] for A_ in R4]
    Rs = sum(gi[A_][b] * Ric[A_][b] for A_ in R4 for b in R4)
    Ric2 = sum(Ric[A_][b] * Ricu[A_][b] for A_ in R4 for b in R4)
    G = K - 4 * Ric2 + Rs * Rs
    # P = R^{pqcd} * (1/2) eps_{pq rs} R^{rs}_{cd}
    P = Fraction(0)
    for perm in permutations(range(4)):
        sgn = perm_sign(perm) * det_e
        p, q, u, v = perm
        P += sgn * sum(Rall[p][q][c_][d] * Rmix[u][v][c_][d] for c_ in R4 for d in R4) / 2
    return G, P, K, Ric2, Rs


points = [
    dict(r=sp.Rational(7, 2), c=sp.Rational(3, 5), M=sp.Integer(1), a=sp.Rational(3, 5), Q=sp.Rational(1, 2)),
    dict(r=sp.Rational(5, 3), c=sp.Rational(-5, 13), M=sp.Rational(2, 3), a=sp.Rational(-1, 4), Q=sp.Rational(3, 7)),
]
bval = sp.Rational(7, 3)
for k, pt in enumerate(points):
    Gb, Pb, Kb, R2b, Rsb = brute(pt)
    sub = {r: pt["r"], c: pt["c"], M: pt["M"], a: pt["a"], Q: pt["Q"]}
    cl = {n: to_frac(e.subs(sub)) for n, e in
          dict(G=48 * re_P2 - 8 * q4, P=-48 * im_P2, K=48 * re_P2 + 8 * q4, R2=4 * q4).items()}
    mix_b = Gb + Fraction(7, 3) * Pb
    mix_cl = to_frac(rhs_correct.subs(sub).subs(beta, bval))
    ok = Gb == cl["G"] and Pb == cl["P"] and Kb == cl["K"] and R2b == cl["R2"] and Rsb == 0 and mix_b == mix_cl
    report(f"8{'ab'[k]}. brute-force theta-coords exact spot check at {dict((kk, str(v)) for kk, v in pt.items())}, "
           f"beta=7/3: G, P, K, Ric^2, R, G+beta P all match closed forms", ok,
           f"G={float(Gb):.6g}, P={float(Pb):.6g}")

# =====================================================================================
# Part 4. RN horizon: G(r_+) < 0 iff Q^2/M^2 > (18 + 2 sqrt 6)/25  (exact), used in the note.
# =====================================================================================
qs = sp.symbols("q", positive=True)
w = (sp.sqrt(6) - 1) / 5  # sqrt(1 - q*^2)
qstar2 = sp.Rational(18, 25) + 2 * sp.sqrt(6) / 25
rp = 1 + w
G_rn_num = lambda rr, q2: 48 * rr**2 - 96 * q2 * rr + 40 * q2**2  # r^8 G_RN with M = 1  # noqa: E731
report("9a. RN: 1 - q*^2 == w^2 with w = (sqrt6 - 1)/5 > 0, and r^8 G_RN(r_+) == 0 at Q^2/M^2 = (18+2 sqrt6)/25",
       sp.simplify(1 - qstar2 - w**2) == 0 and sp.simplify(sp.expand(G_rn_num(rp, qstar2))) == 0)

# =====================================================================================
# Part 5. EXPLORATORY (floating point, not a proof): exterior negativity threshold chi_c(beta, q)
# with M = 1, q = Q/M, chi = |a|/M; sign(G + beta P) = sign(NUM) since Sigma^6 > 0.
# =====================================================================================


def num_f(bt, q, ch, rr, cc):
    z = complex(rr, ch * cc)
    return 48 * ((1 + 1j * bt) * z**4 * (z - q * q) ** 2).real - 8 * q**4 * (rr * rr + ch * ch * cc * cc) ** 2


def rplus(q, ch):
    return 1 + math.sqrt(max(0.0, 1 - q * q - ch * ch))


def horizon_min(bt, q, ch, n=801):
    rr = rplus(q, ch)
    return min(num_f(bt, q, ch, rr, -1 + 2 * i / (n - 1)) for i in range(n)) / rr**6


def exterior_min(bt, q, ch):
    rr0 = rplus(q, ch)
    best = float("inf")
    for i in range(60):
        rr = rr0 * (1 + 0.25 * i) if i else rr0
        for j in range(201):
            cc = -1 + j / 100
            best = min(best, num_f(bt, q, ch, rr, cc) / rr**6)
    return best


def threshold(bt, q):
    hi = math.sqrt(max(0.0, 1 - q * q))
    if horizon_min(bt, q, 0.0) < 0:
        return 0.0
    if horizon_min(bt, q, hi) >= 0:
        return None
    lo = 0.0
    for _ in range(50):
        mid = (lo + hi) / 2
        if horizon_min(bt, q, mid) < 0:
            hi = mid
        else:
            lo = mid
    return hi


print("\n[INFO] exploratory chi_c(beta, q) = inf{|a|/M : G+beta P < 0 somewhere on the KN horizon} (M=1):")
cons = True
poles = []
for bt in (0.0, 1.0, 3.0):
    row = []
    for q in (0.0, 0.2, 0.4, 0.6, 0.8, 0.9, 0.95):
        t = threshold(bt, q)
        row.append("q=%.2f: %s" % (q, "none" if t is None else "%.4f" % t))
        if t is not None and t > 0:
            # the horizon test agrees with a coarse exterior grid on either side of chi_c
            lo, hi = max(0.0, t - 2e-3), min(math.sqrt(1 - q * q), t + 2e-3)
            cons &= exterior_min(bt, q, lo) >= -1e-9 and exterior_min(bt, q, hi) < 0
            if bt > 0:  # first negative point just above threshold (a > 0): expect the pole c = +1
                rr = rplus(q, t + 1e-6)
                cmin = min((num_f(bt, q, t + 1e-6, rr, -1 + i / 400), -1 + i / 400) for i in range(801))[1]
                poles.append(cmin)
    print("   beta=%.1f  " % bt + "; ".join(row))
print("   Kerr check: chi_c(0,0) should be 0.5, chi_c(1,0) = (sqrt6-sqrt2)/4 = %.4f" % ((math.sqrt(6) - math.sqrt(2)) / 4))
print("   RN: G(r_+) < 0 iff q > q* = sqrt(18+2 sqrt6)/5 = %.5f" % (math.sqrt(18 + 2 * math.sqrt(6)) / 5))
print("   [INFO] horizon threshold consistent with exterior grid on both sides: %s" % cons)
print("   [INFO] beta > 0, a > 0: cos(theta) of the first negative horizon point above threshold: %s"
      % sorted(set(poles)))

fails = [n for n, ok in results if not ok]
print()
print(f"{len(results) - len(fails)}/{len(results)} checks passed")
sys.exit(1 if fails else 0)
