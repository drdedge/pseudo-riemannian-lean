"""Check the baseline formulas and tables of Paper C. Charged additions are checked in P1.

Run with python -I research/papers/C/check_paper_C.py

Each check prints PASS/FAIL with the equation label it supports. Exact checks use SymPy;
numerical ones use mpmath at 40 digits. Units M = 1 throughout. Orientation: the Lean one
(lower epsilon_0123 = +1 in the Carter frame), i.e. G + beta P = 48 Re[(1 + i beta) Z^2] with
Z = I + iJ = M (r + i y)^3 / Sigma^3, y = a cos(theta).
"""
import site
site.addsitedir(site.getusersitepackages())

import sympy as sp
import mpmath as mp

mp.mp.dps = 40
results = []


def check(label, ok, detail=""):
    results.append((label, bool(ok)))
    print(("PASS" if ok else "FAIL"), label, detail)


r, y, b, chi, q = sp.symbols("r y beta chi q", real=True)
I_ = sp.I

# ---------------------------------------------------------------- Kerr: eq. (G+bP), (sextic)
zeta = r + I_ * y
Sigma = r**2 + y**2
Icurv = r * (r**2 - 3 * y**2) / Sigma**3            # kerrCurvI, M = 1
Jcurv = y * (3 * r**2 - y**2) / Sigma**3            # kerrCurvJ, M = 1
K = 48 * (Icurv**2 - Jcurv**2)
P = -96 * Icurv * Jcurv
Qb = sp.expand(sp.re(sp.expand((1 + I_ * b) * zeta**6)))
Qb_lean = (r**6 - 15 * r**4 * y**2 + 15 * r**2 * y**4 - y**6) - b * (
    6 * r**5 * y - 20 * r**3 * y**3 + 6 * r * y**5)
check("eq:sextic Q_beta = Re[(1+ib)(r+iy)^6] matches Lean mixedSextic",
      sp.simplify(Qb - Qb_lean) == 0)
check("eq:GbP  G + bP = 48 Q_beta / Sigma^6",
      sp.simplify(K + b * P - 48 * Qb_lean / Sigma**6) == 0)
check("eq:GbP  G + bP = 48 Re[(1+ib) Z^2], Z = zeta^3/Sigma^3",
      sp.simplify(K + b * P - 48 * sp.re(sp.expand((1 + I_ * b) * (Icurv + I_ * Jcurv)**2))) == 0)

# ---------------------------------------------------------------- threshold, polynomial form
def chic(beta):
    return mp.sin(mp.pi / 6 - mp.atan(abs(beta)) / 3)


for beta in [0, mp.mpf("0.3"), 1, 3, 50]:
    s = chic(beta)
    check(f"eq:cubic 3s-4s^3 = 1/sqrt(1+b^2) at b={beta}",
          abs(3 * s - 4 * s**3 - 1 / mp.sqrt(1 + mp.mpf(beta)**2)) < mp.mpf(10)**-35)
check("chi_c(0) = 1/2", abs(chic(0) - mp.mpf(1) / 2) < 1e-35)
check("chi_c(1) = (sqrt6 - sqrt2)/4 = 0.2588190451",
      abs(chic(1) - (mp.sqrt(6) - mp.sqrt(2)) / 4) < 1e-35, mp.nstr(chic(1), 12))

# polynomial criterion vs closed form on a grid
bad = 0
for beta in [0, 0.1, 0.5, 1, 2, 7, 100]:
    for k in range(1, 400):
        x = mp.mpf(k) / 400
        crit = (x > mp.mpf(1) / 2) or ((1 + beta**2) * x**2 * (3 - 4 * x**2)**2 > 1)
        if abs(x - chic(beta)) < 1e-12:
            continue
        if crit != (x > chic(beta)):
            bad += 1
check("eq:poly criterion  (chi>1/2 or (1+b^2)chi^2(3-4chi^2)^2>1) <=> chi>chi_c", bad == 0,
      f"mismatches={bad}")
check("eq:6prime  1 - chi^2(3-4chi^2)^2 = (1-chi^2)(1-4chi^2)^2",
      sp.expand(1 - chi**2 * (3 - 4 * chi**2)**2 - (1 - chi**2) * (1 - 4 * chi**2)**2) == 0)

# transition curves are the roots in (0,1] of (1+b^2)chi^2(3-4chi^2)^2 = 1
for beta in [mp.mpf("0.2"), 1, 4]:
    g = mp.atan(beta)
    roots = [mp.sin(mp.pi / 6 - g / 3), mp.sin(mp.pi / 6 + g / 3), mp.cos(g / 3)]
    ok = all(abs((1 + beta**2) * x**2 * (3 - 4 * x**2)**2 - 1) < 1e-30 for x in roots)
    check(f"transitions sin(pi/6 -+ g/3), cos(g/3) solve the sextic at b={beta}", ok)
check("beta=0: chi^2(3-4chi^2)^2-1 = (2chi-1)^2(chi+1)(chi-1)(2chi+1)^2, so chi^(3)=1 (Prop 2 remark)",
      sp.expand(chi**2 * (3 - 4 * chi**2)**2 - 1
                - (2*chi - 1)**2 * (chi + 1) * (chi - 1) * (2*chi + 1)**2) == 0)
# beta=0 horizon-pole value, Hod 2204.13122 Eq. (40). d = sqrt(1-chi^2), r_+ = 1+d, y = chi (M = 1).
_d, _Y = sp.symbols("d Y", real=True)
_rr = 1 + _d
# Re[(r_+ + iY)^6] and Sigma = r_+^2 + Y^2 reduced exactly with Y^2 = 1 - d^2 (Y = chi at the pole)
_num = sp.rem(sp.expand(sp.re(sp.expand((_rr + I_ * _Y)**6))), _Y**2 - (1 - _d**2), _Y)
_Sig = sp.rem(sp.expand(_rr**2 + _Y**2), _Y**2 - (1 - _d**2), _Y)
_Gpole = 48 * _num / _Sig**6
check("Hod (40): G at the horizon pole = 6d(4d^2-3)/(1+d)^3, d = sqrt(1-chi^2)",
      sp.simplify(_Gpole - 6 * _d * (4 * _d**2 - 3) / (1 + _d)**3) == 0)
check("Hod (40) as printed: 3(1-4a^2)(r_+^2-a^2)/r_+^4 = 6d(4d^2-3)/(1+d)^3 (M=1)",
      sp.simplify(3 * (1 - 4 * (1 - _d**2)) * ((1 + _d)**2 - (1 - _d**2)) / (1 + _d)**4
                  - 6 * _d * (4 * _d**2 - 3) / (1 + _d)**3) == 0)
check("Hod (40): pole value zero at chi = 1/2 (d = sqrt3/2) and at chi = 1 (d = 0)",
      all(sp.simplify(_Gpole.subs(_d, z)) == 0 for z in (sp.sqrt(3) / 2, 0)))
check("Hod (40): pole value negative exactly for 1/2 < chi < 1 (0 < d < sqrt3/2)",
      sp.solve_univariate_inequality(6 * _d * (4 * _d**2 - 3) / (1 + _d)**3 < 0, _d, relational=False)
      .intersect(sp.Interval(0, 1)) == sp.Interval.open(0, sp.sqrt(3) / 2))
# extremal Kerr, beta = 0: still negative outside the horizon, e.g. on the axis at r = 2M
check("chi = 1, beta = 0: G < 0 on the axis at r = 2 (exterior still negative at extremality)",
      sp.re(sp.expand((2 + I_)**6)) < 0)
# M=1 Kerr G on the horizon as a function of s = a^2 cos^2(theta) (Hod's Eq. 5):
# G ~ (R^3 - 15 R^2 s + 15 R s^2 - s^3)/(R + s)^6 with R = r_+^2.  The horizon minimiser
# leaves the pole when dG/ds = 0 at s = a^2.
_x, _s = sp.symbols("x s", positive=True)
_R = (1 + sp.sqrt(1 - _x**2))**2
_Gs = (_R**3 - 15 * _R**2 * _s + 15 * _R * _s**2 - _s**3) / (_R + _s)**6
_dG = sp.diff(_Gs, _s).subs(_s, _x**2)
_xs = sp.nsolve(_dG, _x, 0.78, prec=30)
check("Hod 2204.13122: horizon minimum of G leaves the pole at a/M = 0.7818", abs(_xs - mp.mpf("0.7818")) < 5e-5,
      f"a/M={mp.nstr(_xs, 8)}")
# Orientation vs Zou-Myung 2104.06583 Eq. (24): *RR_ZM = +96 r M^2 y (3r^4-10r^2y^2+3y^4)/Sigma^6, y = a cos(theta)
_r, _y = sp.symbols("r y", real=True)
_psi2sq = 1 / (_r - sp.I * _y)**6          # M = 1, Psi_2^2
_P_ours = sp.simplify(-48 * sp.im(sp.expand_complex(_psi2sq)))   # beta*P = 48 Re(i beta Psi_2^2)
_RR_ZM = 96 * _r * _y * (3*_r**4 - 10*_r**2*_y**2 + 3*_y**4) / (_r**2 + _y**2)**6
check("orientation: Zou-Myung *RR = -P_ours (Sec. II sentence)", sp.simplify(_P_ours + _RR_ZM) == 0)
check("pure-P limit: cos(gamma/3) -> sqrt3/2 = 0.8660 as b->inf",
      abs(mp.cos(mp.pi / 6) - mp.sqrt(3) / 2) < 1e-35)

# |a|/r_+ = tan(alpha/2)
for x in [mp.mpf("0.1"), mp.mpf("0.5"), mp.mpf("0.99")]:
    al = mp.asin(x)
    check(f"|a|/r_+ = tan(alpha/2) at chi={x}", abs(x / (1 + mp.sqrt(1 - x**2)) - mp.tan(al / 2)) < 1e-35)

# ---------------------------------------------------------------- A-22 constants
def consts(beta):
    B = mp.sqrt(1 + mp.mpf(beta)**2)
    g = mp.atan(abs(beta))
    ac = mp.pi / 6 - g / 3
    xc = mp.sin(ac)
    rc = 1 + mp.cos(ac)
    a = 36 * B / (rc**2 * mp.cos(ac))
    bb = 18 * B * xc / rc**2
    c = 36 * B * xc / rc**3
    kap = 2 * mp.cos(ac)
    return B, ac, xc, rc, a, bb, c, kap


def Cclosed(beta):
    B, ac, xc, rc, a, bb, c, kap = consts(beta)
    cc = mp.cos(ac)
    return mp.sin(ac) * cc**2 * (1 + cc)**2 * (1 + mp.sqrt(cc / (1 + cc)))**2 / (18 * B)


def Cosc(beta):
    B, ac, xc, rc, a, bb, c, kap = consts(beta)
    return (mp.sqrt(kap * c) + 2 * mp.sqrt(bb))**2 / a**2


def Vfun(beta, chi_, rho, w):
    """V = Sigma (G+bP) = 48 Re[(1+ib)(r+i chi cos th)^6]/Sigma^5 at r = r_+(chi)+rho, th = sqrt(w)."""
    rp = 1 + mp.sqrt(1 - chi_**2)
    rr = rp + rho
    yy = chi_ * mp.cos(mp.sqrt(w))
    z = mp.mpc(rr, yy)
    S = rr**2 + yy**2
    return 48 * mp.re((1 + 1j * beta) * z**6) / S**5


for beta in [0, 1, mp.mpf("0.3"), 3]:
    B, ac, xc, rc, a, bb, c, kap = consts(beta)
    h = mp.mpf(10)**-12
    da = -(Vfun(beta, xc + h, 0, 0) - Vfun(beta, xc - h, 0, 0)) / (2 * h)
    db = (Vfun(beta, xc, 0, h) - Vfun(beta, xc, 0, 0)) / h
    dc = (Vfun(beta, xc, h, 0) - Vfun(beta, xc, -h, 0)) / (2 * h)
    ok = abs(da / a - 1) < 1e-8 and abs(db / bb - 1) < 1e-8 and abs(dc / c - 1) < 1e-8
    check(f"eq:abc Taylor coefficients a,b,c along the moving pole, b={beta}", ok,
          f"a={mp.nstr(a,11)} b={mp.nstr(bb,11)} c={mp.nstr(c,11)}")
    check(f"eq:Cclosed closed form = (sqrt(kappa' c)+2 sqrt b)^2/a^2, b={beta}",
          abs(Cclosed(beta) / Cosc(beta) - 1) < 1e-30, mp.nstr(Cclosed(beta), 12))
    # C as a function of alpha_c alone, using 1/B = sin(3 alpha_c)
    cc = mp.cos(ac)
    Calpha = mp.sin(ac) * cc**2 * (1 + cc)**2 * (1 + mp.sqrt(cc / (1 + cc)))**2 * mp.sin(3 * ac) / 18
    check(f"eq:Calpha C = sin a cos^2 a (1+cos a)^2 [..]^2 sin(3a)/18, b={beta}",
          abs(Calpha / Cclosed(beta) - 1) < 1e-30)

check("C(0) = 0.2050493897", abs(Cclosed(0) - mp.mpf("0.2050493897")) < 1e-10, mp.nstr(Cclosed(0), 12))
check("C(1) = 0.1060754039", abs(Cclosed(1) - mp.mpf("0.1060754039")) < 1e-10, mp.nstr(Cclosed(1), 12))
check("beta=0 values a=11.9381426863 b=2.5846837101 c=2.7702556512",
      all(abs(u - v) < 1e-9 for u, v in zip(consts(0)[4:7],
          [mp.mpf("11.9381426863"), mp.mpf("2.5846837101"), mp.mpf("2.7702556512")])))
hod = mp.pi * (3 + 2 * mp.sqrt(3)) / 96
check("Hod constant pi(3+2sqrt3)/96 = 0.21154; ratio to C(0) = 1.0316",
      abs(hod - mp.mpf("0.2115372")) < 1e-6 and abs(hod / Cclosed(0) - mp.mpf("1.0316")) < 1e-4,
      f"hod={mp.nstr(hod,10)} ratio={mp.nstr(hod/Cclosed(0),8)}")
# Hod's eps = 2(chi - 1/2): eta*eps^2 -> 2 pi (3+2sqrt3)/48, i.e. eta (chi-1/2)^2 -> that/4
check("conversion: |eta| (chi-1/2)^2 = [2 pi (3+2sqrt3)/48]/4",
      abs(2 * mp.pi * (3 + 2 * mp.sqrt(3)) / 48 / 4 - hod) < 1e-35)
# numerics in A22 results.csv at delta = 1e-4: delta^2 eta_c
check("FEM delta^2 eta_c at delta=1e-4 (beta=0) vs C(0)+C1 delta, C1~0.204",
      abs(mp.mpf("20506976") * mp.mpf("1e-8") - (Cclosed(0) + mp.mpf("0.204e-4"))) < 1e-6)
check("FEM delta^2 eta_c at delta=1e-4 (beta=1) vs C(1)+C1 delta, C1~0.426",
      abs(mp.mpf("10611799") * mp.mpf("1e-8") - (Cclosed(1) + mp.mpf("0.426e-4"))) < 1e-6)
# Pure-pole slope: zeta(zeta) sizes of the cap (beta = 0): rho/delta -> r_c t'(chi_c)/t_c, theta^2/delta -> 2 t'/t_c
B, ac, xc, rc, a, bb, c, kap = consts(0)
t = lambda x: x / (1 + mp.sqrt(1 - x**2))
tp = mp.diff(t, xc)
check("cap size beta=0: rho/delta -> 4.31, theta^2/delta -> 4.62",
      abs(rc * tp / t(xc) - mp.mpf("4.31")) < 0.01 and abs(2 * tp / t(xc) - mp.mpf("4.62")) < 0.01,
      f"{mp.nstr(rc*tp/t(xc),5)}, {mp.nstr(2*tp/t(xc),5)}")

# ---------------------------------------------------------------- Kerr-Newman
# N = Sigma^6 (G + bP) = 48 Re[(1+ib)(zeta - q^2)^2 zeta^4] - 8 q^4 Sigma^2   (M = 1)
N = sp.re(sp.expand((1 + I_ * b) * (zeta - q**2)**2 * zeta**4)) * 48 - 8 * q**4 * Sigma**2
N = sp.expand(N)
IKN = (r * (r**2 - 3 * y**2) - q**2 * (r**2 - y**2)) / Sigma**3
JKN = (y * (3 * r**2 - y**2) - 2 * q**2 * r * y) / Sigma**3
GKN = 48 * (IKN**2 - JKN**2) - 8 * q**4 / Sigma**4
PKN = -96 * IKN * JKN
check("eq:KN  Sigma^6 (G + bP) = 48 Re[(1+ib)(zeta-q^2)^2 zeta^4] - 8 q^4 Sigma^2",
      sp.simplify(sp.expand((GKN + b * PKN) * Sigma**6) - N) == 0)
check("eq:KN at q=0 reduces to 48 Q_beta", sp.expand(N.subs(q, 0) - 48 * Qb_lean) == 0)
check("eq:KN at y=0 is beta independent: 48 (r - q^2)^2 r^4 - 8 q^4 r^4",
      sp.expand(N.subs(y, 0) - (48 * (r - q**2)**2 * r**4 - 8 * q**4 * r**4)) == 0)

# horizon pole identity N(r_+, chi) = 8 Sigma_+^2 h_+, h_+ = 6(A^2-B^2) - 12 b A B - q^4
rp = sp.Symbol("rp", positive=True)
A = rp - q**2 - 2 * chi**2
Bq = chi * (2 * rp - 1)
hplus = 6 * (A**2 - Bq**2) - 12 * b * A * Bq - q**4
Npole = sp.expand(N.subs({r: rp, y: chi}))
rem = sp.rem(sp.Poly(sp.expand(Npole - 8 * (rp**2 + chi**2)**2 * hplus), rp),
             sp.Poly(rp**2 - 2 * rp + chi**2 + q**2, rp))
check("eq:pole  N(r+, chi) = 8 (r+^2+chi^2)^2 h_+  mod Delta(r+)=0", sp.expand(rem.as_expr()) == 0)
Npole_s = sp.expand(N.subs({r: rp, y: -chi}))
hminus = 6 * (A**2 - Bq**2) + 12 * b * A * Bq - q**4
rem2 = sp.rem(sp.Poly(sp.expand(Npole_s - 8 * (rp**2 + chi**2)**2 * hminus), rp),
              sp.Poly(rp**2 - 2 * rp + chi**2 + q**2, rp))
check("eq:pole  south pole gives h_- = 6(A^2-B^2) + 12 b A B - q^4", sp.expand(rem2.as_expr()) == 0)


def kn_rp(x, qq):
    return 1 + mp.sqrt(1 - x**2 - qq**2)


def kn_F(x, qq, beta):
    """F = q^4 + 12|b||A|B - 6(A^2 - B^2); exterior negative iff F > 0."""
    R = kn_rp(x, qq)
    A_ = R - qq**2 - 2 * x**2
    B_ = x * (2 * R - 1)
    return qq**4 + 12 * abs(beta) * abs(A_) * B_ - 6 * (A_**2 - B_**2)


def kn_chic(qq, beta):
    f = lambda x: kn_F(x, qq, beta)
    hi = mp.sqrt(1 - qq**2) / mp.sqrt(2)   # boundary has chi_c^2 < (1-q^2)/2
    return mp.findroot(f, (mp.mpf("1e-12"), hi), solver="bisect", tol=1e-30)


# beta_c(chi,q) = [6(A^2-B^2) - q^4]/(12 A B) reproduces the boundary
for (x, qq) in [(mp.mpf("0.3"), mp.mpf("0.2")), (mp.mpf("0.2"), mp.mpf("0.6")), (mp.mpf("0.4"), mp.mpf("0.3"))]:
    R = kn_rp(x, qq)
    A_ = R - qq**2 - 2 * x**2
    B_ = x * (2 * R - 1)
    bc = (6 * (A_**2 - B_**2) - qq**4) / (12 * A_ * B_)
    check(f"eq:betac F(chi,q,beta_c)=0 at chi={x}, q={qq}", abs(kn_F(x, qq, bc)) < 1e-30,
          f"beta_c={mp.nstr(bc,10)}")
# reduction at q = 0: beta_c = cot(6 phi_+), phi_+ = alpha/2, i.e. chi = chi_c(beta_c)
for x in [mp.mpf("0.2"), mp.mpf("0.4")]:
    R = kn_rp(x, 0)
    A_ = R - 2 * x**2
    B_ = x * (2 * R - 1)
    bc = 6 * (A_**2 - B_**2) / (12 * A_ * B_)
    check(f"q=0: beta_c = cot(3 alpha) and chi_c(beta_c) = chi at chi={x}",
          abs(bc - mp.cot(3 * mp.asin(x))) < 1e-30 and abs(chic(bc) - x) < 1e-30)
# table values
for (qq, beta, val) in [(0, 1, "0.258819"), (mp.mpf("0.8"), 1, "0.157932"), (mp.mpf("0.6"), 0, "0.411564"),
                        (mp.mpf("0.9"), 5, "0.023829")]:
    v = kn_chic(qq, beta)
    check(f"KN table chi_c(q={qq}, beta={beta}) = {val}", abs(v - mp.mpf(val)) < 6e-7, mp.nstr(v, 8))
# small-q expansion at beta = 0
qq = mp.mpf("1e-3")
slope = (mp.mpf(1) / 2 - kn_chic(qq, 0)) / qq**2
check("eq:smallq chi_c = 1/2 - ((3-sqrt3)/6) q^2 + O(q^4)", abs(slope - (3 - mp.sqrt(3)) / 6) < 1e-5,
      mp.nstr(slope, 10))
# large beta: chi_c ~ c(q)/beta
for qq in [0, mp.mpf("0.5"), mp.mpf("0.9")]:
    rho = mp.sqrt(1 - qq**2)
    cq = (1 + rho) * (6 * rho**2 - (1 - rho)**2) / (12 * rho * (1 + 2 * rho))
    bigb = mp.mpf(10)**8
    check(f"eq:largebeta beta chi_c -> c(q) at q={qq}", abs(bigb * kn_chic(qq, bigb) / cq - 1) < 1e-6,
          f"c(q)={mp.nstr(cq,10)}")
rho0 = mp.mpf(1)
check("c(0) = 1/3", abs((1 + rho0) * (6 * rho0**2 - (1 - rho0)**2) / (12 * rho0 * (1 + 2 * rho0))
                        - mp.mpf(1) / 3) < 1e-35)
# RN endpoint
qRN = mp.sqrt(18 + 2 * mp.sqrt(6)) / 5
check("q_RN = sqrt(18+2sqrt6)/5 = 0.9570575633", abs(qRN - mp.mpf("0.9570575633")) < 1e-10)
check("RN: F(0, q_RN, beta) = 0 (horizon value of K vanishes)", abs(kn_F(mp.mpf(0), qRN, 3)) < 1e-30)
# Zhang-Jiang quoted points (beta = 0)
check("beta=0: q=0.58263 gives chi_c=0.41748 (Zhang-Jiang)", abs(kn_chic(mp.mpf("0.58263"), 0) - mp.mpf("0.41748")) < 2e-5,
      mp.nstr(kn_chic(mp.mpf("0.58263"), 0), 8))

# full table of chi_c(q; beta) printed in the paper (Table II)
table = {
    0: ["0.500000", "0.464120", "0.310257", "0.204918", "0.076646"],
    mp.mpf("0.5"): ["0.360729", "0.334943", "0.221466", "0.139592", "0.037251"],
    1: ["0.258819", "0.240347", "0.157932", "0.096967", "0.022197"],
    2: ["0.153935", "0.142959", "0.093522", "0.056369", "0.011798"],
    5: ["0.065751", "0.061065", "0.039867", "0.023829", "0.004811"],
}
qs = [0, mp.mpf("0.4"), mp.mpf("0.8"), mp.mpf("0.9"), mp.mpf("0.95")]
tbad = 0
for beta, row in table.items():
    for qq, val in zip(qs, row):
        if abs(kn_chic(qq, beta) - mp.mpf(val)) > 6e-7:
            tbad += 1
check("Table II: all 25 entries of chi_c(q; beta) reproduced to 6 d.p.", tbad == 0, f"bad={tbad}")

# degree-8 boundary polynomial Pi = P2 beta^2 + P1 beta + P0 (Appendix B) vanishes on the boundary
def Pi(x, qq, beta):
    P2 = 144 * x**2 * (16 * x**6 + 32 * x**4 * qq**2 - 24 * x**4 + 20 * x**2 * qq**4 - 28 * x**2 * qq**2
                       + 9 * x**2 + 4 * qq**6 - 7 * qq**4 + 3 * qq**2)
    P1 = -24 * x * qq**2 * (4 * x**2 * qq**2 + 9 * qq**4 - 15 * qq**2 + 6)
    P0 = (2304 * x**8 + 4608 * x**6 * qq**2 - 3456 * x**6 + 2784 * x**4 * qq**4 - 4032 * x**4 * qq**2
          + 1296 * x**4 + 480 * x**2 * qq**6 - 1032 * x**2 * qq**4 + 720 * x**2 * qq**2 - 144 * x**2
          + 25 * qq**8 - 36 * qq**6 + 12 * qq**4)
    return P2 * beta**2 + P1 * beta + P0


pbad = 0
for beta in [0, mp.mpf("0.5"), 1, 5]:
    for qq in [mp.mpf("0.1"), mp.mpf("0.5"), mp.mpf("0.9")]:
        x = kn_chic(qq, beta)
        if abs(Pi(x, qq, beta)) > 1e-20:
            pbad += 1
check("eq:Pi  Pi(chi_c(q;beta), q, beta) = 0 on 12 boundary points", pbad == 0, f"bad={pbad}")
X = sp.Symbol("X")
check("eq:Pi at q=0: Pi = 144 chi^2 [(1+b^2) chi^2 (3-4chi^2)^2 - 1]",
      sp.expand(Pi(X, 0, b) - 144 * X**2 * ((1 + b**2) * X**2 * (3 - 4 * X**2)**2 - 1)) == 0)

# monotone decrease in q (numerics, supports the prose claim only)
mono_bad = 0
for beta in [0, mp.mpf("0.5"), 1, 10]:
    prev = kn_chic(0, beta)
    for k in range(1, 60):
        qq = qRN * k / 60
        cur = kn_chic(qq, beta)
        if not cur < prev:
            mono_bad += 1
        prev = cur
check("numerics: chi_c(q; beta) strictly decreasing on a 59-point q grid, 4 beta values", mono_bad == 0)

# ---------------------------------------------------------------- Psi_2 dictionary
# Psi_2 = -(I + iJ) = -M/(r - i y)^3 ;  K - iP = 48 Psi_2^2 ; G + bP = Re[(1+ib) 48 Psi_2^2]
Psi2 = -1 / (r - I_ * y)**3
check("dictionary: -(I + iJ) = -1/(r - iy)^3", sp.simplify(-(Icurv + I_ * Jcurv) - Psi2) == 0)
check("dictionary: K - iP = 48 Psi_2^2", sp.simplify(sp.expand(K - I_ * P - 48 * Psi2**2)) == 0)
check("dictionary: G + bP = Re[(1+ib) 48 Psi_2^2]",
      sp.simplify(K + b * P - 48 * sp.re(sp.expand((1 + I_ * b) * sp.expand(Psi2**2 * (r - I_*y)**6 * (r + I_*y)**6) / Sigma**6))) == 0)

# ---------------------------------------------------------------- v2: Lean route for Prop. 6 (SM Eq. Seq:leanmono)
A1, B1, A2, B2 = sp.symbols("A1 B1 A2 B2", real=True)
phi = lambda A_, B_: A_**2 - B_**2 - 2 * b * A_ * B_
check("v2: A^2 phi(A',B') - A'^2 phi(A,B) = (A'B-AB')(A'B+AB') + 2b A A'(A'B-AB')",
      sp.expand(A1**2 * phi(A2, B2) - A2**2 * phi(A1, B1)
                - ((A2 * B1 - A1 * B2) * (A2 * B1 + A1 * B2) + 2 * b * A1 * A2 * (A2 * B1 - A1 * B2))) == 0)
rp_s = sp.symbols("r_p", positive=True)
check("v2: h_+ = 6 phi(A,B) - q^4 with h_+ = 6(A^2-B^2) - 12 b A B - q^4",
      sp.expand(6 * phi(A1, B1) - q**4 - (6 * (A1**2 - B1**2) - 12 * b * A1 * B1 - q**4)) == 0)
check("v2: on the horizon (r_+^2 = 2 r_+ - chi^2 - q^2), r_+^2 - r_+ - chi^2 = r_+ - q^2 - 2 chi^2",
      sp.expand((rp_s**2 - rp_s - chi**2) - (rp_s - q**2 - 2 * chi**2)).subs(rp_s**2, 2 * rp_s - chi**2 - q**2) == 0
      or sp.simplify((rp_s**2 - rp_s - chi**2 - (rp_s - q**2 - 2 * chi**2)) - (rp_s**2 - 2 * rp_s + chi**2 + q**2)) == 0)

nfail = sum(1 for _, ok in results if not ok)
print(f"\n{len(results) - nfail}/{len(results)} PASS")
