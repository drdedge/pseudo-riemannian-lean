"""HIJ_H_kerr_thermo: exact checks of Kerr horizon thermodynamics and horizon geometry.

Run:  python -I research/verification/HIJ_H_kerr_thermo.py
Writes research/verification/HIJ_H_kerr_thermo.log (copy of stdout).

Conventions: signature (-,+,+,+); Kerr Boyer-Lindquist (t,r,theta,phi);
Sigma = r^2 + a^2 cos^2 theta, Delta = r^2 - 2 M r + a^2, r+ = M + sqrt(M^2 - a^2).
For rational algebra we use x = cos(theta) as the polar coordinate
(d theta^2 = dx^2/(1-x^2)), and the horizon radius rp as a primary positive symbol with
M = (rp^2 + a^2)/(2 rp), which is equivalent to Delta(rp) = 0; sub-extremal <=> rp > a.
Evidence for every check below is EXACT SYMBOLIC unless stated otherwise.
"""
import site
import sys
import os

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


# ------------------------------------------------------------------ (a) thermodynamics
out("== (a) Smarr formula and first law ==")
# Rational parametrisation of the sub-extremal family by (rp, a), rp > a > 0:
#   M = (rp^2 + a^2)/(2 rp),  D := rp - M = (rp^2 - a^2)/(2 rp) > 0,  and M^2 - a^2 = D^2,
# so rp = M + sqrt(M^2 - a^2) exactly (the bijection (rp,a) <-> (M,a) on 0 < a < M).
rp, a = sp.symbols("r_p a", positive=True)
M = (rp**2 + a**2) / (2 * rp)
D = rp - M
check("D^2 = M^2 - a^2 and D > 0 for rp > a (so rp = M + sqrt(M^2-a^2))",
      zero(D**2 - (M**2 - a**2)) and zero(D - (rp - a) * (rp + a) / (2 * rp)))
Dl_rp = rp**2 - 2 * M * rp + a**2
check("Delta(r+) = 0", zero(Dl_rp))
check("r+^2 + a^2 = 2 M r+", zero(rp**2 + a**2 - 2 * M * rp))
kappa = (rp - M) / (rp**2 + a**2)
check("kappa = (r+ - M)/(r+^2+a^2) = D/(2 M r+)", zero(kappa - D / (2 * M * rp)))
OmH = a / (rp**2 + a**2)
Area = 4 * sp.pi * (rp**2 + a**2)
T = kappa / (2 * sp.pi)
S = Area / 4
J = M * a
check("Smarr: M = 2 T S + 2 Omega_H J", zero(2 * T * S + 2 * OmH * J - M),
      "kappa*A/(4 pi) + 2 Omega_H J - M reduces to 0")
# First law via the Jacobian of (rp,a) -> (M,a):
#   d/dM|_a = (1/M_rp) d/drp|_a ;  d/da|_M = d/da|_rp - (M_a/M_rp) d/drp|_a
M_rp, M_a = sp.diff(M, rp), sp.diff(M, a)


def dM(F_):
    return sp.diff(F_, rp) / M_rp


def da(F_):
    return sp.diff(F_, a) - M_a / M_rp * sp.diff(F_, rp)


check("Jacobian sanity: dM/dM = 1, dM/da|_M = 0, da/dM|_a = 0", zero(dM(M) - 1) and zero(da(M)) and zero(dM(a)))
check("First law (M): T dS/dM + Omega_H dJ/dM = 1", zero(T * dM(S) + OmH * dM(J) - 1))
check("First law (a): T dS/da + Omega_H dJ/da = 0", zero(T * da(S) + OmH * da(J)))
# (M, a) -> (S, J) is a local diffeomorphism on the open sub-extremal region, so the 1-form identity
# dM = T dS + Omega_H dJ can be read as T = dM/dS|_J (referee remark, REFEREE_fable_HJ.md item 1).
jacSJ = dM(S) * da(J) - da(S) * dM(J)
check("Jacobian d(S,J)/d(M,a) = 2 pi M (r+ + M + (M^2+a^2)/sqrt(M^2-a^2)) > 0",
      zero(jacSJ - 2 * sp.pi * M * (rp + M + (M**2 + a**2) / D)),
      "every factor is positive for rp > a > 0")
# independent spot check using sqrt(M^2-a^2) and direct differentiation in (M,a)
Ms, as_ = sp.symbols("M_s a_s", positive=True)
rps = Ms + sp.sqrt(Ms**2 - as_**2)
Ss = sp.pi * (rps**2 + as_**2)
Ts = (rps - Ms) / (rps**2 + as_**2) / (2 * sp.pi)
Os = as_ / (rps**2 + as_**2)
flM = Ts * sp.diff(Ss, Ms) + Os * as_ - 1
fla = Ts * sp.diff(Ss, as_) + Os * Ms
for (Mv, av) in [(1, sp.Rational(3, 5)), (2, sp.Rational(1, 3)), (1, sp.Rational(1, 2))]:
    e1 = sp.radsimp(sp.nsimplify(flM.subs({Ms: Mv, as_: av})))
    e2 = sp.radsimp(sp.nsimplify(fla.subs({Ms: Mv, as_: av})))
    check(f"First law residuals (sqrt form) vanish at (M,a)=({Mv},{av})",
          sp.simplify(e1) == 0 and sp.simplify(e2) == 0, ev="exact at sample point")

# ------------------------------------------------------------------ (b) geometry
out("")
out("== (b) Geometric cross-checks from the BL metric ==")
rP, aa = sp.symbols("r_p a", positive=True)  # horizon radius, spin
r = sp.Symbol("r", positive=True)
x = sp.Symbol("x", real=True)  # cos theta
t, ph = sp.symbols("t phi", real=True)
MM = (rP**2 + aa**2) / (2 * rP)  # Delta(rP) = 0
Sig = r**2 + aa**2 * x**2
Dl = r**2 - 2 * MM * r + aa**2
s2 = 1 - x**2
check("Parametrisation: Delta = (r - r+)(r - a^2/r+)",
      zero(Dl - (r - rP) * (r - aa**2 / rP)))
X = [t, r, x, ph]
g = sp.zeros(4)
g[0, 0] = -(1 - 2 * MM * r / Sig)
g[0, 3] = g[3, 0] = -2 * MM * aa * r * s2 / Sig
g[1, 1] = Sig / Dl
g[2, 2] = Sig / s2
g[3, 3] = (r**2 + aa**2 + 2 * MM * aa**2 * r * s2 / Sig) * s2
ginv = g.inv(method="LU").applyfunc(sp.cancel)

# horizon cross-section (theta,phi) block in theta-coordinates: g_thth = Sigma, g_phph
gthth = Sig
gphph = g[3, 3]
det_hor = sp.cancel((gthth * gphph).subs(r, rP))
check("det(theta,phi block) at r+ = (r+^2+a^2)^2 sin^2(theta)",
      zero(det_hor - (rP**2 + aa**2) ** 2 * s2))
area = sp.integrate(sp.integrate((rP**2 + aa**2), (x, -1, 1)), (ph, 0, 2 * sp.pi))
check("Area = 4 pi (r+^2+a^2) (integral of sqrt det)", zero(area - 4 * sp.pi * (rP**2 + aa**2)))
Om_geo = sp.cancel((-g[0, 3] / g[3, 3]).subs(r, rP))
OmH2 = aa / (rP**2 + aa**2)
check("Omega_H = -g_tphi/g_phiphi at r+ = a/(r+^2+a^2)", zero(Om_geo - OmH2))

# Surface gravity: kappa^2 = -1/2 (nabla_a chi_b)(nabla^a chi^b) on the horizon.
# chi = d_t + Omega_H d_phi is a constant-coefficient combination of coordinate Killing
# fields, hence Killing; for Killing chi, nabla_a chi_b is antisymmetric and equals
# d_[a chi_b] = 1/2(d_a chi_b - d_b chi_a). The scalar is smooth across r+; we compute it
# as an exact rational function of (r, x, r+, a), cancel, then set r = r+ (exact limit).
# chi_b has only t, phi components and depends on (r, x) only, so the nonzero F_ab = d_[a chi_b]
# are F_{iA} = 1/2 d_i chi_A (i in {r,x}, A in {t,phi}) and
#   F_ab F^ab = 2 sum_i g^{ii} sum_{A,B} g^{AB} F_iA F_iB.
chiA = {0: sp.cancel(g[0, 0] + OmH2 * g[0, 3]), 3: sp.cancel(g[3, 0] + OmH2 * g[3, 3])}
inv2 = 0
for i in (1, 2):
    FiA = {A: sp.diff(chiA[A], X[i]) / 2 for A in (0, 3)}
    Bi = sp.cancel(sum(ginv[A, B] * FiA[A] * FiA[B] for A in (0, 3) for B in (0, 3)))
    inv2 += sp.cancel(2 * ginv[i, i] * Bi)
inv2 = sp.cancel(inv2)
num, den = sp.fraction(inv2)
check("-1/2 (nabla chi)^2 is regular at r = r+ (denominator nonzero there after exact cancellation)",
      sp.cancel(den.subs(r, rP)) != 0)
kap2_geo = sp.cancel(-sp.Rational(1, 2) * num.subs(r, rP) / den.subs(r, rP))
kappa_formula = (rP - MM) / (rP**2 + aa**2)
check("kappa^2 = lim_{r->r+} -1/2 (nabla chi)^2 equals ((r+-M)/(r+^2+a^2))^2, all theta",
      zero(kap2_geo - kappa_formula**2),
      "kappa = (r+^2 - a^2)/(2 r+ (r+^2+a^2))")
check("chi null on the horizon: g(chi,chi)|_{r+} = 0",
      zero((g[0, 0] + 2 * OmH2 * g[0, 3] + OmH2**2 * g[3, 3]).subs(r, rP)))

# ------------------------------------------------------------------ (c) Gauss-Bonnet on horizon
out("")
out("== (c) Horizon Gaussian curvature and the complex integral of Z ==")
SigP = rP**2 + aa**2 * x**2
E = SigP / s2  # h_xx
Gm = (rP**2 + aa**2) ** 2 * s2 / SigP  # h_phiphi
sqrtEG = rP**2 + aa**2
check("E*G = (r+^2+a^2)^2 for the cross-section metric in (x,phi)", zero(E * Gm - sqrtEG**2))
# Gaussian curvature of E dx^2 + G dphi^2 (E,G functions of x only)
KG = sp.cancel(-1 / (2 * sqrtEG) * sp.diff(sp.diff(Gm, x) / sqrtEG, x))
KG_smarr = (rP**2 + aa**2) * (rP**2 - 3 * aa**2 * x**2) / SigP**3
check("K_G = (r+^2+a^2)(r+^2 - 3 a^2 cos^2)/Sigma+^3 (Smarr 1973)", zero(KG - KG_smarr))
Zc = MM / (rP - sp.I * aa * x) ** 3
ReZ = sp.cancel(sp.re(sp.expand_complex(Zc)))
ImZ = sp.cancel(sp.im(sp.expand_complex(Zc)))
check("K_G = 2 Re Z at r+ (Z = M/(r+ - i a cos)^3)", zero(KG - 2 * ReZ))
intK = sp.simplify(2 * sp.pi * sp.integrate(KG * sqrtEG, (x, -1, 1)))
check("Gauss-Bonnet: oint K_G dA = 4 pi", zero(intK - 4 * sp.pi), f"got {intK}")
intRe = sp.simplify(2 * sp.pi * sp.integrate(ReZ * sqrtEG, (x, -1, 1)))
intIm = sp.simplify(2 * sp.pi * sp.integrate(ImZ * sqrtEG, (x, -1, 1)))
check("oint Re Z dA = 2 pi", zero(intRe - 2 * sp.pi), f"got {intRe}")
check("oint Im Z dA = 0 (Im Z odd in cos theta)", zero(intIm) and zero(ImZ + ImZ.subs(x, -x)))
# direct complex antiderivative: int_{-1}^{1} (r - i a x)^-3 dx = 2 r/(r^2+a^2)^2
w = sp.Symbol("w")
anti = (rP - sp.I * aa * w) ** (-2) / (2 * sp.I * aa)
check("d/dx [(r - i a x)^-2/(2 i a)] = (r - i a x)^-3", zero(sp.diff(anti, w) - (rP - sp.I * aa * w) ** (-3)))
cint = sp.simplify(sp.expand_complex(MM * (anti.subs(w, 1) - anti.subs(w, -1)) * sqrtEG * 2 * sp.pi))
check("oint Z dA = 2 pi exactly (complex)", sp.simplify(cint - 2 * sp.pi) == 0, f"got {cint}")
# Schwarzschild limit sanity
check("a=0: K_G = 1/r+^2", zero(KG.subs(aa, 0) - 1 / rP**2))

out("")
out(f"SUMMARY: {NPASS[0]} PASS, {len(FAILS)} FAIL" + (("  FAILED: " + "; ".join(FAILS)) if FAILS else ""))
_logf.close()
sys.exit(1 if FAILS else 0)
