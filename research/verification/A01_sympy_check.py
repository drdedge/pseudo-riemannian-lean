"""A-01 exact symbolic verification (SymPy + mpmath).

Run:  python -I research/verification/A01_sympy_check.py

Checks (see research/notes/A01_mixed_threshold.md, sections 1 and 4):
  1. I + iJ = M (r+iy)^3 / Sigma^3 and I^2 + J^2 = M^2 / Sigma^3
  2. K + beta P = 48 M^2 Re[(1+i beta)(r+iy)^6]/Sigma^6 and the sextic Q_beta
  3. threshold algebra 3s - 4s^3 = 1/sqrt(1+beta^2), s(0), s(1)
  4. horizon geometry a/r_+ = tan(alpha/2)
  5. criterion (6) versus a direct sextic-minimum test on 2000 random (chi, beta)

Definitions mirror the Lean sources:
  kerrSigma a r th = r^2 + a^2 cos^2 th
  kerrCurvI M a r th = M r (r^2 - 3 a^2 c^2)/Sigma^3
  kerrCurvJ M a r th = M a c (3 r^2 - a^2 c^2)/Sigma^3
  K = 48 (I^2 - J^2)   (kerr_kretschmann_eq_curv)
  P = -96 I J          (kerr_pontryagin)
"""
import random
import site
import sys
from fractions import Fraction

# `python -I` ignores the per-user site directory, where SymPy/mpmath may be installed.
try:
    import sympy  # noqa: F401
except ModuleNotFoundError:
    sys.path.append(site.getusersitepackages())

import mpmath as mp
import sympy as sp

results = []


def report(name, ok, detail=""):
    results.append((name, bool(ok)))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  -- {detail}" if detail else ""))


M, a, r, c = sp.symbols("M a r c", real=True)
beta = sp.symbols("beta", real=True)
y = a * c
Sigma = r**2 + a**2 * c**2
I_ = M * r * (r**2 - 3 * a**2 * c**2) / Sigma**3
J_ = M * a * c * (3 * r**2 - a**2 * c**2) / Sigma**3
K_ = 48 * (I_**2 - J_**2)
P_ = -96 * I_ * J_

# ---------------------------------------------------------------- check 1
Zc = M * (r + sp.I * y) ** 3 / Sigma**3
d_re = sp.simplify(sp.expand(sp.re(sp.expand(Zc))) - I_) if False else None
Zexp = sp.expand(M * (r + sp.I * y) ** 3)
re_part = sp.expand(sp.re(Zexp))
im_part = sp.expand(sp.im(Zexp))
c1a = sp.simplify(re_part / Sigma**3 - I_)
c1b = sp.simplify(im_part / Sigma**3 - J_)
c1c = sp.simplify(sp.together(I_**2 + J_**2 - M**2 / Sigma**3))
report("1a. Re[M (r+iy)^3/Sigma^3] == I and Im == J", c1a == 0 and c1b == 0)
report("1b. I^2 + J^2 == M^2/Sigma^3", c1c == 0)

# ---------------------------------------------------------------- check 2
Zsq6 = sp.expand((1 + sp.I * beta) * (r + sp.I * y) ** 6)
ReZ6 = sp.expand(sp.re(Zsq6))
lhs = K_ + beta * P_
rhs = 48 * M**2 * ReZ6 / Sigma**6
c2a = sp.simplify(sp.together(lhs - rhs))
report("2a. K + beta P == 48 M^2 Re[(1+i beta)(r+iy)^6]/Sigma^6", c2a == 0)

# also via Z = I + iJ directly: K = 48 Re Z^2, P = -48 Im Z^2
Zz = I_ + sp.I * J_
Z2 = sp.expand(Zz**2)
c2a2 = sp.simplify(sp.together(sp.re(Z2) * 48 - K_)) == 0 and sp.simplify(
    sp.together(-48 * sp.im(Z2) - P_)
) == 0
report("2a'. K = 48 Re Z^2, P = -48 Im Z^2 with Z = I + iJ", c2a2)

Yv = sp.symbols("Y", real=True)
Q = (r**6 - 15 * r**4 * Yv**2 + 15 * r**2 * Yv**4 - Yv**6) - beta * (
    6 * r**5 * Yv - 20 * r**3 * Yv**3 + 6 * r * Yv**5
)
ReQ = sp.expand(sp.re(sp.expand((1 + sp.I * beta) * (r + sp.I * Yv) ** 6)))
report("2b. Q_beta(r,y) sextic == Re[(1+i beta)(r+iy)^6]", sp.expand(Q - ReQ) == 0)
report(
    "2c. M^2 Q_beta(r, a c)*48/Sigma^6 == K + beta P",
    sp.simplify(sp.together(48 * M**2 * Q.subs(Yv, y) / Sigma**6 - lhs)) == 0,
)

# ---------------------------------------------------------------- check 3
b = sp.symbols("b", real=True)
x = sp.symbols("x", real=True)
# generic triple-angle identity, then the specialisation 3x = pi/2 - atan(b)
id3 = sp.simplify(sp.expand_trig(sp.sin(3 * x)) - (3 * sp.sin(x) - 4 * sp.sin(x) ** 3))
xs = sp.pi / 6 - sp.atan(b) / 3
sin3 = sp.simplify(sp.sin(sp.pi / 2 - sp.atan(b)))  # = cos(atan b)
cos_atan = sp.simplify(sin3 - 1 / sp.sqrt(1 + b**2))
sym_ok = id3 == 0 and cos_atan == 0 and sp.simplify(3 * xs - (sp.pi / 2 - sp.atan(b))) == 0
report(
    "3a. 3s-4s^3 = 1/sqrt(1+beta^2), s=sin(pi/6-atan(beta)/3) (symbolic chain: "
    "sin3x identity, 3x = pi/2 - atan b, cos(atan b))",
    sym_ok,
)

mp.mp.dps = 70
rnd = random.Random(20240601)
bad = 0
maxerr = mp.mpf(0)
smax_ok = True
for k in range(50):
    bq = Fraction(rnd.randint(0, 400), rnd.randint(1, 40))
    bm = mp.mpf(bq.numerator) / bq.denominator
    s = mp.sin(mp.pi / 6 - mp.atan(bm) / 3)
    err = abs(3 * s - 4 * s**3 - 1 / mp.sqrt(1 + bm**2))
    maxerr = max(maxerr, err)
    if err > mp.mpf(10) ** -60:
        bad += 1
    if not (0 < s <= mp.mpf(1) / 2):
        smax_ok = False
report(
    "3b. numeric: 50 rational beta, 70-digit mpmath, |3s-4s^3-1/sqrt(1+b^2)| < 1e-60",
    bad == 0,
    f"max error {mp.nstr(maxerr, 3)}",
)
report("3c. s in (0, 1/2] on those 50 beta", smax_ok)

s0 = sp.simplify(sp.sin(sp.pi / 6 - sp.atan(0) / 3))
s1 = sp.sin(sp.pi / 6 - sp.atan(1) / 3)
target = (sp.sqrt(6) - sp.sqrt(2)) / 4
report("3d. s(0) == 1/2 exactly", s0 == sp.Rational(1, 2))
d1 = sp.simplify(sp.expand(sp.expand_trig(sp.sin(sp.pi / 12)) - target))
d1b = sp.simplify(s1 - target)
d1c = sp.minimal_polynomial(sp.nsimplify(s1 - target), sp.Symbol("z")) if False else None
report(
    "3e. s(1) == (sqrt6 - sqrt2)/4 exactly",
    (d1 == 0 or sp.simplify(sp.sin(sp.pi / 12) - target) == 0) and d1b == 0,
)

# ---------------------------------------------------------------- check 4
t = sp.symbols("t", positive=True)  # t = tan(alpha/2), alpha in (0, pi/2] <=> t in (0, 1]
sin_al = 2 * t / (1 + t**2)
cos_al = (1 - t**2) / (1 + t**2)
Msym = sp.symbols("M", positive=True)
a_h = Msym * sin_al
rad = sp.factor(sp.simplify(Msym**2 - a_h**2))
# rad = M^2 (1-t^2)^2/(1+t^2)^2 is a perfect square, root is M(1-t^2)/(1+t^2) for t <= 1
root_sq_ok = sp.simplify(rad - (Msym * cos_al) ** 2) == 0
rplus = Msym + Msym * cos_al  # sqrt(M^2-a^2) = M cos(alpha) >= 0 since t <= 1
ratio = sp.simplify(a_h / rplus - t)
trig_ok = sp.simplify(sp.sin(2 * sp.atan(t)) - sin_al) == 0 and sp.simplify(
    sp.cos(2 * sp.atan(t)) - cos_al
) == 0
al = sp.symbols("alpha", real=True)
w = sp.symbols("w", real=True)  # w = alpha/2; sin(2w)/(1+cos(2w)) = tan(w)
ratio_trig = sp.simplify(
    sp.simplify(sp.expand_trig(sp.sin(2 * w)) / (1 + sp.expand_trig(sp.cos(2 * w))))
    - sp.tan(w)
)
report(
    "4a. a/r_+ = t exactly under sin(alpha)=2t/(1+t^2), cos(alpha)=(1-t^2)/(1+t^2), "
    "(M^2-a^2 is the perfect square (M cos alpha)^2, t in (0,1])",
    root_sq_ok and ratio == 0 and trig_ok,
)
report("4b. sin(alpha)/(1+cos(alpha)) == tan(alpha/2) symbolically", ratio_trig == 0)

# numeric guard on the sqrt branch: direct sqrt(M^2-a^2) at 30 alpha in (0, pi/2]
mp.mp.dps = 50
ok4 = True
for k in range(1, 31):
    alpha = mp.pi / 2 * k / 30
    Mv = mp.mpf(3)
    av = Mv * mp.sin(alpha)
    rp = Mv + mp.sqrt(Mv**2 - av**2)
    if abs(av / rp - mp.tan(alpha / 2)) > mp.mpf(10) ** -40:
        ok4 = False
report("4c. direct numeric a/(M+sqrt(M^2-a^2)) == tan(alpha/2), 30 alphas incl. pi/2", ok4)

# ---------------------------------------------------------------- check 5
u = sp.symbols("u", real=True)
q_gen = sp.expand(sp.re(sp.expand((1 + sp.I * beta) * (1 + sp.I * u) ** 6)))
dq_gen = sp.diff(q_gen, u)


def criterion(chi, bt):
    return chi > Fraction(1, 2) or (1 + bt * bt) * chi * chi * (3 - 4 * chi * chi) ** 2 > 1


def exact_min_q(chi, bt):
    """min over [-t, t] of q_beta(u); returns (min value as mpf, grid min as mpf)."""
    mp.mp.dps = 80
    chim = mp.mpf(chi.numerator) / chi.denominator
    tt = chim / (1 + mp.sqrt(1 - chim**2))
    bsp = sp.Rational(bt.numerator, bt.denominator)
    qpoly = sp.Poly(q_gen.subs(beta, bsp), u)
    dpoly = sp.Poly(dq_gen.subs(beta, bsp), u)
    coeffs = [mp.mpf(int(cf.p)) / int(cf.q) for cf in qpoly.all_coeffs()]
    cands = [-tt, tt]
    # critical points: exact real-root isolation (CRootOf), then refined to 80 digits
    for rt in sp.real_roots(dpoly):
        v = mp.mpf(str(sp.N(rt, 85)))
        if -tt <= v <= tt:
            cands.append(v)
    vals = [mp.polyval(coeffs, v) for v in cands]
    exact_min = min(vals)
    # fine grid cross-check (801 points)
    grid_min = min(mp.polyval(coeffs, -tt + 2 * tt * mp.mpf(i) / 800) for i in range(801))
    return exact_min, grid_min


rng = random.Random(7)
N = 2000
mismatch = []
undecided = []
tie_ok = []
grid_inconsistent = []
neg_count = 0
for i in range(N):
    bt = Fraction(rng.randint(-60, 60), rng.randint(1, 12))
    if i % 2 == 0:
        chi = Fraction(rng.randint(1, 1000), 1000)
    else:
        # concentrate near the threshold chi_c(beta) to stress the criterion
        mp.mp.dps = 50
        bm = mp.mpf(abs(bt.numerator)) / bt.denominator
        chic = mp.sin(mp.pi / 6 - mp.atan(bm) / 3)
        chi = Fraction(int(chic * 10**6) + rng.randint(-3, 3), 10**6)
        chi = min(max(chi, Fraction(1, 10**6)), Fraction(1))
    cr = criterion(chi, bt)
    mn, gm = exact_min_q(chi, bt)
    if abs(mn) < mp.mpf(10) ** -50:
        # exact tie: the minimum is 0 (not negative). Consistent iff the criterion is
        # False AND the exact rational tie holds ((1+b^2)chi^2(3-4chi^2)^2 == 1, chi <= 1/2).
        tie = chi <= Fraction(1, 2) and (1 + bt * bt) * chi * chi * (3 - 4 * chi * chi) ** 2 == 1
        if tie and not cr:
            tie_ok.append((chi, bt))
        else:
            undecided.append((chi, bt, mn))
        continue
    neg = mn < 0
    neg_count += neg
    if gm < mn - mp.mpf(10) ** -60:  # grid found something lower than the 'exact' min
        grid_inconsistent.append((chi, bt))
    if neg != cr:
        mismatch.append((chi, bt, mp.nstr(mn, 8), cr))

report(
    f"5. criterion (6) vs sextic minimum on [-t,t], {N} random rational (chi,beta)",
    not mismatch and not grid_inconsistent and not undecided,
    f"negative-min cases {neg_count}/{N}; mismatches {len(mismatch)}; "
    f"exact-tie cases (min=0, criterion False) {len(tie_ok)}; "
    f"undecided {len(undecided)}; grid-below-min {len(grid_inconsistent)}",
)
for m in mismatch[:10]:
    print("    MISMATCH chi=%s beta=%s min=%s criterion=%s" % m)
for m in undecided[:10]:
    print("    UNDECIDED chi=%s beta=%s min=%s" % (m[0], m[1], mp.nstr(m[2], 5)))

# ---------------------------------------------------------------- summary
fails = [n for n, ok in results if not ok]
print()
print(f"{len(results) - len(fails)}/{len(results)} checks passed")
sys.exit(1 if fails else 0)
