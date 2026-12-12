"""E08: exterior-negativity threshold of G + beta P on Kerr-Newman (SymPy + NumPy/SciPy).

Run:  python -I research/verification/E08_kn_mixed_threshold.py      (about 40 s; 41 checks)
Note: research/programmes/E/notes/E08_kn_threshold.md

Conventions as in E07_kn_mixed_invariant.py (Lean orientation, lower eps_0123 = +1 in the
Carter frame).  Units M = 1, q = |Q|, chi = |a|, y = a cos(theta), zeta = r + i y,
Sigma = r^2 + y^2, Delta = r^2 - 2r + chi^2 + q^2, r_+ = 1 + sqrt(1 - chi^2 - q^2).
    Sigma^6 (G + beta P) = N(r, y) = 48 Re[(1 + i beta)(zeta - q^2)^2 zeta^4] - 8 q^4 Sigma^2.
Symmetry: N(beta; r, -y) = N(-beta; r, y), and a -> -a is y -> -y, so we take a >= 0 and
beta >= 0 throughout (the onset hemisphere is sign(y) = sign(beta)).

Notation used below (all exact):
    g2(r, y)  = (zeta - q^2)^2 zeta^4 / Sigma^2   (|g2| = R := (r - q^2)^2 + y^2),
    F + i G   = (1 + i beta) g2,      K := 6 F - q^4,     N = 8 Sigma^2 K,
    W         = zeta_+ (zeta_+ - 1),  zeta_+ = r_+ + i chi  (horizon pole on the y > 0 side),
    A + i B   = W = (r_+ - q^2 - 2 chi^2) + i chi (2 r_+ - 1)   (mod Delta(r_+) = 0),
    h_pm      = K(r_+, +-chi) = 6 (A^2 - B^2) -+ 12 beta A B - q^4,
    min(h_+, h_-) = 6 (A^2 - B^2) - 12 |beta| |A| B - q^4      (B >= 0),
    theta-parametrisation: r_+ = 1 + rho cos(th), chi = rho sin(th), q^2 = 1 - rho^2,
    t = tan(th / 2).

Sections S* are exact SymPy identities; N* are numbered numerical checks (floating point).
"""
import math
import site
import sys
import time

try:
    import sympy  # noqa: F401
except ModuleNotFoundError:
    sys.path.append(site.getusersitepackages())

import numpy as np
import sympy as sp
from scipy.optimize import brentq, minimize

T0 = time.time()
results = []


def report(name, ok, detail=""):
    results.append((name, bool(ok)))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  -- {detail}" if detail else ""), flush=True)


def is_zero(e):
    # rational-function zero test (deterministic; no simplify)
    return sp.cancel(sp.together(e)) == 0


# =====================================================================================
# S. Exact identities
# =====================================================================================
r, y, q, b, chi, s, t, rho = sp.symbols("r y q beta chi s t rho", real=True)
I = sp.I
zeta = r + I * y
Sig = r**2 + y**2
R_ = (r - q**2) ** 2 + y**2
Delta = r**2 - 2 * r + chi**2 + q**2


def reim(e):
    e = sp.expand(e)
    return sp.expand(sp.re(e)), sp.expand(sp.im(e))


Zpoly = sp.expand((zeta - q**2) ** 2 * zeta**4)
N = sp.expand(48 * reim((1 + I * b) * Zpoly)[0] - 8 * q**4 * Sig**2)

# S1: re-check against E07 forms (Kerr sextic, RN Gauss-Bonnet), and the Kerr-like split
Y = sp.symbols("Y", real=True)
sextic = (r**6 - 15 * r**4 * Y**2 + 15 * r**2 * Y**4 - Y**6) - b * (6 * r**5 * Y - 20 * r**3 * Y**3 + 6 * r * Y**5)
report("S1a. q=0: N == 48 mixedSextic(beta, r, y) (Lean kerr_gaussBonnet_add_pontryagin_eq numerator)",
       sp.expand(N.subs(q, 0) - 48 * sextic.subs(Y, y)) == 0)
report("S1b. y=0: N/r^8 == 48/r^6 - 96 q^2/r^7 + 40 q^4/r^8 (G_RN, E07 6e)",
       sp.expand(N.subs(y, 0) - r**4 * (48 * r**2 - 96 * q**2 * r + 40 * q**4)) == 0)
FG = [x / Sig**2 for x in reim((1 + I * b) * Zpoly)]
F_, G_ = FG
report("S1c. N == 8 Sigma^2 (6 F - q^4), F = Re[(1 + i beta)(zeta - q^2)^2 zeta^4]/Sigma^2",
       is_zero(N - 8 * Sig**2 * (6 * F_ - q**4)))
report("S1d. F^2 + G^2 == (1 + beta^2) R^2 with R = (r - q^2)^2 + y^2  (|g2| = R)",
       is_zero(F_**2 + G_**2 - (1 + b**2) * R_**2))
report("S1e. reflection: F(beta; r, -y) == F(-beta; r, y) and F(r,-y) - F(r,y) == 2 beta Im g2(r,y)",
       is_zero(F_.subs(y, -y) - F_.subs(b, -b))
       and is_zero(F_.subs(y, -y) - F_ - 2 * b * reim(Zpoly)[1] / Sig**2))

# S2: derivative identities used in the monotonicity proof
D_ = r - q**2 + 2 * r * R_ / Sig
report("S2a. dF/dy == (2/R) [ y F - (r - q^2 + 2 r R/Sigma) G ]",
       is_zero(sp.diff(F_, y) - 2 / R_ * (y * F_ - D_ * G_)))
report("S2b. dF/dr == (2/R) [ (r - q^2) F + y (1 + 2 R/Sigma) G ]",
       is_zero(sp.diff(F_, r) - 2 / R_ * ((r - q**2) * F_ + y * (1 + 2 * R_ / Sig) * G_)))

# S3: horizon-pole reduction modulo Delta(r) = 0 (Delta monic in r)
zp = r + I * chi


def mod_delta(e):
    return sp.expand(sp.rem(sp.Poly(sp.expand(e), r), sp.Poly(Delta, r)).as_expr())


report("S3a. conj(zeta_+)(zeta_+ - 1) - (zeta_+ - q^2) == Delta(r)  at y = chi",
       sp.expand(sp.conjugate(zp) * (zp - 1) - (zp - q**2) - Delta) == 0)
Wp = sp.expand(zp * (zp - 1))
Ar, Br = reim(Wp)
Aexp, Bexp = r - q**2 - 2 * chi**2, chi * (2 * r - 1)
report("S3b. W = zeta_+(zeta_+ - 1) == (r - q^2 - 2 chi^2) + i chi (2r - 1)  mod Delta",
       mod_delta(Ar - Aexp) == 0 and sp.expand(Br - Bexp) == 0)
Nplus = N.subs(y, chi)
Sigp = r**2 + chi**2
hp = 6 * (Aexp**2 - Bexp**2) - 12 * b * Aexp * Bexp - q**4
hm = 6 * (Aexp**2 - Bexp**2) + 12 * b * Aexp * Bexp - q**4
report("S3c. N(r_+, +chi) == 8 Sigma_+^2 h_+ ,  h_+ = 6(A^2 - B^2) - 12 beta A B - q^4   (mod Delta)",
       mod_delta(Nplus - 8 * Sigp**2 * hp) == 0)
report("S3d. N(r_+, -chi) == 8 Sigma_+^2 h_- ,  h_- = 6(A^2 - B^2) + 12 beta A B - q^4   (mod Delta)",
       mod_delta(N.subs(y, -chi) - 8 * Sigp**2 * hm) == 0)
report("S3e. Sigma_+ == 2 r_+ - q^2 and |zeta_+ - q^2|^2 == (1 - q^2) Sigma_+  (mod Delta)",
       mod_delta(Sigp - (2 * r - q**2)) == 0
       and mod_delta(sp.expand((r - q**2) ** 2 + chi**2 - (1 - q**2) * Sigp)) == 0)

# S4: theta / half-angle parametrisation, Kerr reduction, rational boundary surface
ct, st = (1 - t**2) / (1 + t**2), 2 * t / (1 + t**2)
sub_th = {r: 1 + rho * ct, chi: rho * st, q: sp.sqrt(1 - rho**2)}
eth = ct + I * st
Cs, Ss = [sp.cancel(x) for x in reim(eth**2 * (1 + rho * eth) ** 2)]
report("S4a. theta-param solves Delta(r_+) = 0 and Sigma_+ == |1 + rho e^{i th}|^2 == 1 + 2 rho cos th + rho^2",
       is_zero(Delta.subs(sub_th)) and is_zero(Sigp.subs(sub_th) - (1 + 2 * rho * ct + rho**2)))
report("S4b. W == rho e^{i th} (1 + rho e^{i th}), hence h_+ == 6 rho^2 Re[(1 + i beta) e^{2 i th}(1 + rho e^{i th})^2] - (1 - rho^2)^2",
       is_zero(Aexp.subs(sub_th) + I * Bexp.subs(sub_th) - rho * eth * (1 + rho * eth))
       and is_zero(hp.subs(sub_th) - (6 * rho**2 * (Cs - b * Ss) - (1 - rho**2) ** 2)))
beta_c = sp.factor(sp.cancel((6 * rho**2 * Cs - (1 - rho**2) ** 2) / (6 * rho**2 * Ss)))
report("S4c. rational parametrisation of the boundary surface: h_+(chi(t,rho), q(rho), beta_c(t,rho)) == 0",
       is_zero(hp.subs(sub_th).subs(b, beta_c)), f"beta_c(t, rho) = {beta_c}")
cot6 = (1 - 15 * t**2 + 15 * t**4 - t**6) / (6 * t - 20 * t**3 + 6 * t**5)
report("S4d. Kerr (rho = 1): beta_c(t, 1) == cot(6 phi), t = tan(phi) = chi/r_+  (A-01 criterion)",
       is_zero(beta_c.subs(rho, 1) - cot6))
report("S4e. Kerr (rho = 1): h_+ == 24 cos^2(th/2) Re[(1 + i beta) e^{3 i th}]",
       is_zero(hp.subs(sub_th).subs(rho, 1) - 24 / (1 + t**2) * reim((1 + I * b) * eth**3)[0]))
lim_tb = sp.factor(sp.limit(t * beta_c, t, 0))
cq = (1 + rho) * (6 * rho**2 - (1 - rho) ** 2) / (12 * rho * (1 + 2 * rho))
report("S4f. large beta: beta * chi_c -> c(q) = (1+rho)(6 rho^2 - (1-rho)^2) / (12 rho (1 + 2 rho))  [lim t beta_c * 2 rho]",
       is_zero(2 * rho * lim_tb - cq), f"lim_(t->0) t beta_c = {lim_tb}")

# S5: RN endpoint q_RN
w = (sp.sqrt(6) - 1) / 5
qRN2 = (18 + 2 * sp.sqrt(6)) / 25
report("S5a. chi = 0: h == 6 (r_+ - q^2)^2 - q^4 == 0 at q^2 = (18 + 2 sqrt6)/25, r_+ = 1 + (sqrt6 - 1)/5; rho_RN = 1/(1 + sqrt6)",
       sp.simplify(1 - qRN2 - w**2) == 0
       and sp.simplify(sp.expand(hp.subs({chi: 0, r: 1 + w, q: sp.sqrt(qRN2)}))) == 0
       and sp.simplify(w - 1 / (1 + sp.sqrt(6))) == 0
       and sp.simplify(cq.subs(rho, w)) == 0,
       f"q_RN = sqrt(18 + 2 sqrt6)/5 = {sp.N(sp.sqrt(qRN2), 15)}")

# S6: eliminate the square root: polynomial boundary relation Pi(chi, q, beta) = 0
As_, Bs_ = 1 + s - q**2 - 2 * chi**2, chi * (1 + 2 * s)
hs = sp.Poly(sp.expand(6 * (As_**2 - Bs_**2) - 12 * b * As_ * Bs_ - q**4), s)
hs = sp.rem(hs, sp.Poly(s**2 - (1 - q**2 - chi**2), s))
F0, F1 = hs.coeff_monomial(1), hs.coeff_monomial(s)
Pi = sp.expand(F0**2 - (1 - q**2 - chi**2) * F1**2)
report("S6a. h_+ == F0 + s F1 (s = r_+ - 1) and Pi := F0^2 - s^2 F1^2 at q = 0 == 144 chi^2 [(1+beta^2) chi^2 (3-4chi^2)^2 - 1] (A-01 eq. 6)",
       sp.expand(Pi.subs(q, 0) - 144 * chi**2 * ((1 + b**2) * chi**2 * (3 - 4 * chi**2) ** 2 - 1)) == 0)
bnum, bden = sp.fraction(sp.cancel(beta_c))
Pi_b = sp.Poly(Pi.subs({chi: rho * st, q: sp.sqrt(1 - rho**2)}), b)  # quadratic in beta
Pi_param = sum(sp.cancel(cf) * bnum**k * bden ** (Pi_b.degree() - k)
               for (k,), cf in Pi_b.terms())  # homogenised: Pi(beta_c) * bden^2
report("S6b. Pi(chi, q, beta) vanishes on the rational parametrisation (S4c)", is_zero(Pi_param))
print("      Pi(chi, q, beta) =", sp.collect(Pi, b), flush=True)

# S7: d h_+/dq along the horizon at fixed chi, and the beta = 0 small-q slope
ssq = sp.sqrt(1 - q**2 - chi**2)
h_s = 6 * (As_**2 - Bs_**2) - 12 * b * As_ * Bs_ - q**4  # reduced form, s = r_+ - 1
h_q = h_s.subs(s, ssq)
zps = 1 + s + I * chi
claim_s = 12 * reim((1 + I * b) * zps * (zps - 1) * (2 * zps - 1))[0] * (-q) - 4 * q**3 * s  # = s * claim
# total d/dq at fixed chi with ds/dq = -q/s; multiply by s and reduce mod s^2 = 1 - q^2 - chi^2
lhs_s = sp.expand(s * sp.diff(h_s, q) - q * sp.diff(h_s, s))
rel = sp.Poly(s**2 - (1 - q**2 - chi**2), s)
report("S7a. d h_+/dq |_chi == 12 Re[(1 + i beta) W (2 zeta_+ - 1)] * (-q/(r_+ - 1)) - 4 q^3  (times s, mod s^2 = 1-q^2-chi^2)",
       sp.rem(sp.Poly(sp.expand(lhs_s - claim_s), s), rel).is_zero)
Q2 = sp.symbols("Q2", real=True)
h_Q2 = h_q.subs(b, 0).subs(q, sp.sqrt(Q2))
slope = sp.simplify((-sp.diff(h_Q2, Q2) / sp.diff(h_Q2, chi)).subs({Q2: 0, chi: sp.Rational(1, 2)}))
report("S7b. beta = 0: chi_c(q) = 1/2 - ((3 - sqrt3)/6) q^2 + O(q^4)  (implicit derivative at the Kerr point)",
       sp.simplify(h_Q2.subs({Q2: 0, chi: sp.Rational(1, 2)})) == 0
       and sp.simplify(slope + (3 - sp.sqrt(3)) / 6) == 0, f"slope = {sp.nsimplify(slope)} = {float(slope):.6f}")
print(f"   [time] symbolic part {time.time() - T0:.1f} s", flush=True)

# =====================================================================================
# N. Numerics (float64; SciPy).  M = 1, a >= 0, beta >= 0.
# =====================================================================================
QRN = math.sqrt(18 + 2 * math.sqrt(6)) / 5
BETAS = [0.0, 0.5, 1.0, 2.0, 5.0, 20.0, 100.0]


def rplus(q_, c_):
    return 1 + math.sqrt(max(0.0, 1 - q_ * q_ - c_ * c_))


def hpm(bt, q_, c_):
    """min over the two horizon poles of K = N / (8 Sigma^2)."""
    rp = rplus(q_, c_)
    A_, B_ = rp - q_ * q_ - 2 * c_ * c_, c_ * (2 * rp - 1)
    return 6 * (A_ * A_ - B_ * B_) - 12 * abs(bt) * abs(A_) * B_ - q_**4


def h_theta(bt, rho_, th):
    e_ = complex(math.cos(th), math.sin(th))
    return 6 * rho_**2 * ((1 + 1j * bt) * e_**2 * (1 + rho_ * e_) ** 2).real - (1 - rho_**2) ** 2


def chi_c(bt, q_):
    """threshold from the horizon-pole criterion (unique root in th in (0, pi/4))."""
    if q_ >= QRN:
        return 0.0
    rho_ = math.sqrt(1 - q_ * q_)
    th = brentq(lambda x: h_theta(bt, rho_, x), 0.0, math.pi / 4, xtol=1e-17, rtol=1e-15, maxiter=500)
    return rho_ * math.sin(th)


def fN(bt, q_, rr, yy):
    """Sigma^3 (G + beta P) = N / Sigma^3 (bounded on the exterior, same sign as G + beta P)."""
    z = rr + 1j * yy
    S_ = rr * rr + yy * yy
    return (48 * ((1 + 1j * bt) * z**4 * (z - q_ * q_) ** 2).real - 8 * q_**4 * S_ * S_) / S_**3


def ext_scan(bt, q_, c_, nu=400, nc=401, refine=8):
    """min of fN over the closed exterior r >= r_+, |y| <= chi via (u = r_+/r, c = y/chi) grid +
    L-BFGS-B refinement from the `refine` lowest grid local minima. Returns sorted local minima
    [(value, r, c)]."""
    rp = rplus(q_, c_)
    U = np.linspace(0.0, 1.0, nu + 1)[1:]
    C = np.linspace(-1.0, 1.0, nc)
    UU, CC = np.meshgrid(U, C, indexing="ij")
    Fv = fN(bt, q_, rp / UU, c_ * CC)
    P = np.pad(Fv, 1, constant_values=np.inf)
    core = P[1:-1, 1:-1]
    loc = np.ones_like(core, dtype=bool)
    for di in (-1, 0, 1):
        for dj in (-1, 0, 1):
            if di or dj:
                loc &= core <= P[1 + di:P.shape[0] - 1 + di, 1 + dj:P.shape[1] - 1 + dj]
    idx = np.argwhere(loc)
    idx = sorted(idx.tolist(), key=lambda ij: Fv[ij[0], ij[1]])[:refine]
    out = []
    for i, j in idx:
        res = minimize(lambda x: fN(bt, q_, rp / x[0], c_ * x[1]), [UU[i, j], CC[i, j]],
                       bounds=[(1e-9, 1.0), (-1.0, 1.0)], method="L-BFGS-B",
                       options=dict(ftol=1e-16, gtol=1e-13, maxiter=500))
        v, x = (res.fun, res.x) if res.fun <= Fv[i, j] else (Fv[i, j], [UU[i, j], CC[i, j]])
        out.append((float(v), rp / x[0], float(x[1])))
    return sorted(out)


# N1: thresholds table; Kerr column vs A-01; E07 table
print("\n[N1] chi_c(q; beta) from the horizon-pole criterion (M = 1):", flush=True)
QS = [0.0, 0.2, 0.4, 0.6, 0.8, 0.9, 0.95, 0.955, 0.957]
table = {}
for bt in BETAS:
    table[bt] = [chi_c(bt, qq) for qq in QS]
    print(f"   beta={bt:6.1f}  " + "  ".join(f"{v:.6f}" for v in table[bt]), flush=True)
print("   (columns q = " + ", ".join(str(qq) for qq in QS) + f";  q_RN = {QRN:.9f})")
kerr_err = max(abs(chi_c(bt, 0.0) - math.sin(math.pi / 6 - math.atan(bt) / 3)) for bt in BETAS)
report("N1a. q = 0 column == sin(pi/6 - arctan(beta)/3) (Lean A-01)", kerr_err < 1e-12, f"max err {kerr_err:.1e}")
e07 = {0.0: [0.5000, 0.4914, 0.4641, 0.4116, 0.3103, 0.2049, 0.0766],
       1.0: [0.2588, 0.2544, 0.2403, 0.2129, 0.1579, 0.0970, 0.0222]}
e07err = max(abs(chi_c(bt, qq) - v) for bt, row in e07.items() for qq, v in zip([0, .2, .4, .6, .8, .9, .95], row))
report("N1b. reproduces the E07 exploratory table (4 d.p.)", e07err < 6e-5, f"max diff {e07err:.1e}")

# N2: region map: sign of the exterior minimum (direct minimisation) vs the horizon-pole criterion
print("\n[N2] region map, direct exterior minimisation vs min-pole criterion:", flush=True)
mism, tested, skipped = 0, 0, 0
worst = None
NG = 25
for bt in BETAS:
    for qq in np.linspace(0.0, 0.999, NG):
        cmax = math.sqrt(max(0.0, 1 - qq * qq))
        for cc in np.linspace(0.0, cmax, NG):
            hv = hpm(bt, qq, cc)
            kerr_ext = (qq == 0.0 and abs(cc - 1) < 1e-12 and bt == 0.0)  # extremal Kerr, beta = 0
            if abs(hv) < 1e-6 and not kerr_ext:
                skipped += 1
                continue
            m = ext_scan(bt, qq, cc, nu=160, nc=161, refine=3)[0][0]
            neg_pred = hv < 0 or kerr_ext
            tested += 1
            if (m < 0) != neg_pred:
                mism += 1
                worst = (bt, qq, cc, hv, m)
report("N2a. sign(min over closed exterior) agrees with min(h_+, h_-) < 0 [plus the extremal-Kerr beta=0 exception]",
       mism == 0, f"{tested} grid points (7 betas x {NG} q x {NG} chi), {skipped} within 1e-6 of the boundary skipped, "
                  f"mismatches {mism} {worst if worst else ''}")
print(f"   [time] {time.time() - T0:.1f} s", flush=True)

# N3: onset location at the threshold: global minimum ~ 0 at the horizon pole, all other local
#     minima strictly positive; below threshold min > 0, above min < 0
print("\n[N3] onset location at chi = chi_c(q; beta), 63 grid + 40 random (beta, q) cases "
      "(grid 400x401 in (r_+/r, cos th) + refinement of 8 local minima):", flush=True)
ok_at, ok_loc, ok_gap, ok_side = True, True, True, True
gaps = []
rng3 = np.random.default_rng(8)
cases = [(bt, qq) for bt in [0.0, 0.5, 1.0, 2.0, 5.0, 20.0, 100.0]
         for qq in [0.0, 0.3, 0.6, 0.8, 0.9, 0.94, 0.955, QRN - 1e-3, QRN - 1e-5]]
cases += [(float(10 ** rng3.uniform(-2, 3)), float(rng3.uniform(0, QRN))) for _ in range(40)]
for bt, qq in cases:
        cc = chi_c(bt, qq)
        rp = rplus(qq, cc)
        mins = ext_scan(bt, qq, cc)
        v0, r0, c0 = mins[0]
        poles = [1.0] if bt > 0 else [1.0, -1.0]
        ok_at &= abs(v0) < 1e-9
        ok_loc &= abs(r0 - rp) < 1e-5 * rp and min(abs(c0 - p) for p in poles) < 1e-5
        others = [m for m in mins if not (abs(m[1] - rp) < 1e-3 and min(abs(m[2] - p) for p in poles) < 1e-3)]
        gap = min([m[0] for m in others], default=float("inf"))
        gaps.append((gap, bt, qq))
        ok_gap &= gap > 0
        lo = ext_scan(bt, qq, cc * (1 - 1e-3), nu=200, nc=201, refine=4)[0][0]
        hi = ext_scan(bt, qq, min(cc * (1 + 1e-3), math.sqrt(1 - qq * qq)), nu=200, nc=201, refine=4)[0][0]
        ok_side &= lo > 0 and hi < 0
gaps.sort()
report("N3a. at threshold the exterior minimum of Sigma^3(G+beta P) is 0 (|min| < 1e-9)", ok_at)
report("N3b. ... attained at r = r_+, cos(theta) = +1 (beta > 0) / both poles (beta = 0)", ok_loc)
report("N3c. every other local minimum found is > 0 (onset point unique up to the beta = 0 mirror)", ok_gap,
       f"smallest other local minimum {gaps[0][0]:.3e} at beta={gaps[0][1]}, q={gaps[0][2]:.4f}")
report("N3d. min > 0 at chi_c (1 - 1e-3) and min < 0 at chi_c (1 + 1e-3)", ok_side)
print(f"   [time] {time.time() - T0:.1f} s", flush=True)

# N4: monotonicity of chi_c in q, and the sign facts used in the proof of it
print("\n[N4] monotonicity in q:", flush=True)
ok_mono, ok_reW, ok_th = True, True, True
maxdiff = -1.0
for bt in BETAS + [1e3]:
    qg = np.concatenate([np.linspace(0.0, 0.95, 400), np.linspace(0.95, QRN * (1 - 1e-9), 200)[1:]])
    vals = np.array([chi_c(bt, qq) for qq in qg])
    d = np.diff(vals)
    maxdiff = max(maxdiff, float(d.max()))
    ok_mono &= bool(np.all(d < 0))
    for qq, cc in zip(qg, vals):
        rp = rplus(qq, cc)
        zp_ = complex(rp, cc)
        Wv = zp_ * (zp_ - 1)
        ok_reW &= ((1 + 1j * bt) * Wv * (2 * zp_ - 1)).real > 0
        tol = 1e-12 if qq == 0 else 0.0  # q = 0: arg W = pi/4 - gamma/2 exactly at threshold
        ok_th &= cc * cc < (1 - qq * qq) / 2 + tol and math.atan2(Wv.imag, Wv.real) < math.pi / 4 + tol
report("N4a. chi_c(q; beta) strictly decreasing on 599 q-points in [0, q_RN) for beta in {0,...,100,1000}", ok_mono,
       f"max consecutive difference {maxdiff:.2e}")
report("N4b. on the boundary Re[(1+i beta) W (2 zeta_+ - 1)] > 0 (so d h_+/dq < 0 for q > 0, S7a)", ok_reW)
report("N4c. on the boundary arg W < pi/4 and chi_c^2 < (1 - q^2)/2, strict for q > 0 (boundary stays off extremality)",
       ok_th)
ok_qbig = all(hpm(bt, qq, cc) < 0 for bt in BETAS for qq in np.linspace(QRN + 1e-6, 1.0, 50)
              for cc in np.linspace(0, math.sqrt(max(0.0, 1 - qq * qq)), 50))
report("N4d. q > q_RN: min-pole h < 0 for every chi in [0, sqrt(1-q^2)] (incl. RN and extremal)", ok_qbig)
ok_chi = True
for bt in BETAS:
    for qq in np.linspace(0.0, 0.999, 40):
        cg = np.linspace(0.0, math.sqrt(1 - qq * qq), 400)
        neg = [hpm(bt, qq, cc) < 0 or (qq == 0 and bt == 0 and abs(cc - 1) < 1e-12) for cc in cg]
        k = neg.index(True) if True in neg else len(neg)
        ok_chi &= all(neg[k:])
report("N4e. at fixed (q, beta) the negative set in chi is an up-set [chi_c, sqrt(1-q^2)]", ok_chi)

# N5: random sampling of the inequalities used in the proof (sub-threshold parameters only)
rng = np.random.default_rng(20261212)
ok_dy, ok_dr, ok_refl, n_s = True, True, True, 0
while n_s < 20000:
    bt = float(rng.choice([0.0, 0.3, 1.0, 3.0, 30.0]))
    qq = float(rng.uniform(0, QRN))
    cc = float(rng.uniform(0, chi_c(bt, qq)))
    rp = rplus(qq, cc)
    rr = rp * (1 + float(rng.exponential(0.5)))
    if rng.random() < 0.2:
        rr = rp
    yy = cc * float(rng.uniform(0, 1))
    z = complex(rr, yy)
    S_ = rr * rr + yy * yy
    Rr = (rr - qq * qq) ** 2 + yy * yy
    g2 = (1 + 1j * bt) * (z - qq * qq) ** 2 * z**4 / S_**2
    Fv, Gv = g2.real, g2.imag
    dFy = 2 / Rr * (yy * Fv - (rr - qq * qq + 2 * rr * Rr / S_) * Gv)
    dFr = 2 / Rr * ((rr - qq * qq) * Fv + yy * (1 + 2 * Rr / S_) * Gv)
    gm = ((1 - 1j * bt) * (z - qq * qq) ** 2 * z**4 / S_**2).real
    if yy > 1e-12:
        ok_dy &= dFy < 0
    ok_dr &= dFr > 0
    ok_refl &= gm >= Fv - 1e-12 * abs(Fv)
    n_s += 1
report("N5a. sub-threshold, r >= r_+, 0 < y <= chi: dF/dy < 0 (20000 random points)", ok_dy)
report("N5b. sub-threshold, r >= r_+, 0 <= y <= chi: dF/dr > 0", ok_dr)
report("N5c. sub-threshold: F(r, -y) >= F(r, y) for y >= 0, beta >= 0 (the y > 0 hemisphere is the worse one)", ok_refl)

# N6: large beta
bt = 1e4
err6 = max(abs(chi_c(bt, qq) * bt - float(cq.subs(rho, math.sqrt(1 - qq * qq)))) /
           float(cq.subs(rho, math.sqrt(1 - qq * qq))) for qq in [0.0, 0.3, 0.6, 0.9, 0.95])
report("N6a. beta = 1e4: beta chi_c(q) == c(q) of S4f to rel. 1e-3", err6 < 1e-3, f"max rel err {err6:.1e}")
report("N6b. q = 0: c(0) == 1/3 (Kerr: chi_c ~ 1/(3 beta))", abs(float(cq.subs(rho, 1)) - 1 / 3) < 1e-15)

# N7: beta_c(t, rho) graph reproduces the thresholds
bcf = sp.lambdify((t, rho), beta_c, "math")
err7 = 0.0
for bt0 in [0.5, 2.0, 20.0]:
    for qq in [0.2, 0.7, 0.93]:
        cc = chi_c(bt0, qq)
        rho_ = math.sqrt(1 - qq * qq)
        th = math.asin(cc / rho_)
        err7 = max(err7, abs(bcf(math.tan(th / 2), rho_) - bt0) / bt0)
report("N7a. beta_c(tan(th_c/2), rho) == beta at the numerically found thresholds", err7 < 1e-8, f"max rel err {err7:.1e}")

print(f"\n   [time] total {time.time() - T0:.1f} s")
fails = [n for n, ok in results if not ok]
print(f"{len(results) - len(fails)}/{len(results)} checks passed")
sys.exit(1 if fails else 0)
