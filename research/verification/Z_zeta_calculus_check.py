"""Z: exact verification of the zeta-calculus claims for Kerr / Kerr-(A)dS.

Run:  python -I research/verification/Z_zeta_calculus_check.py
Claims 1-6 are independent; each prints PASS/FAIL lines; exit code 1 on any FAIL.
"""
import site
import sys
import itertools

try:
    import sympy  # noqa: F401
except ModuleNotFoundError:
    sys.path.append(site.getusersitepackages())

import sympy as sp
import mpmath as mp

FAILS = []


def check(name, ok, detail=""):
    print(("PASS  " if ok else "FAIL  ") + name + (("  | " + detail) if detail else ""))
    if not ok:
        FAILS.append(name)


# ---------------------------------------------------------------- Kerr BL
M, a, r, th = sp.symbols("M a r theta", positive=True)
x = sp.Symbol("x", real=True)  # cos(theta)
s2 = sp.sin(th) ** 2
y = a * sp.cos(th)
Sig = r**2 + y**2
Dl = r**2 - 2 * M * r + a**2

g = sp.zeros(4, 4)
g[0, 0] = -(1 - 2 * M * r / Sig)
g[0, 3] = g[3, 0] = -2 * M * a * r * s2 / Sig
g[1, 1] = Sig / Dl
g[2, 2] = Sig
g[3, 3] = (r**2 + a**2 + 2 * M * a**2 * r * s2 / Sig) * s2


def to_x(e):
    """Replace theta by x = cos(theta) and clear denominators."""
    e = sp.sympify(e).subs({sp.sin(th): sp.sqrt(1 - x**2), sp.cos(th): x})
    return sp.cancel(sp.together(e))


def Z0(e):
    """Exact zero test: theta -> x, together, cancel (no heuristic simplify)."""
    return sp.cancel(sp.together(sp.expand(to_x(e)))) == 0


def is_zero(e):
    return sp.simplify(to_x(e)) == 0


ginv = g.inv()
ginv = ginv.applyfunc(lambda e: sp.simplify(to_x(e)))
# keep a theta-version of ginv for contractions
ginv_x = ginv  # entries already in x
g_x = g.applyfunc(to_x)
check("0. g * g^{-1} = identity (BL metric, exact)",
      (g_x * ginv_x).applyfunc(sp.cancel) == sp.eye(4))
print("      g^rr =", sp.factor(ginv_x[1, 1]), "; g^thth =", sp.factor(ginv_x[2, 2]))

zeta = r + sp.I * y
zbar = r - sp.I * y
Fp = sp.Symbol("Fp")
Fpb = sp.Symbol("Fpb")


def contract(du, dv):
    """g^{ab} du_a dv_b with gradient given in (t, r, theta, phi) components, theta->x done."""
    du = sp.Matrix([to_x(c) for c in du])
    dv = sp.Matrix([to_x(c) for c in dv])
    return sp.cancel(sp.together((du.T * ginv_x * dv)[0, 0]))


# ---------------------------------------------------------------- Claim 1
print("\n== Claim 1: g^{ab} dF dF = -g_tt F'^2 = F'^2 (Sigma-2Mr)/Sigma")
target1 = lambda Fp_: Fp_**2 * (to_x(Sig) - 2 * M * r) / to_x(Sig)
gtt_x = to_x(g[0, 0])
for k in (-3, -6, 1, 2):
    F = zeta**k
    grad = [0, sp.diff(F, r), sp.diff(F, th), 0]
    val = contract(grad, grad)
    Fprime = sp.diff(zeta**k, r)  # = k zeta^(k-1)
    ok = Z0(val - to_x(-g[0, 0] * Fprime**2))
    ok2 = Z0(val - target1(Fprime))
    check(f"1. F = zeta^{k}: g^ab dF dF = -g_tt F'^2 = F'^2 (S-2Mr)/S", ok and ok2)
grad = [0, Fp, -sp.I * a * sp.sin(th) * Fp, 0]  # d_theta zeta = -i a sin(theta)
val = contract(grad, grad)
check("1. generic F (F' symbol): = -g_tt F'^2", Z0(val + gtt_x * Fp**2))
check("1. generic F: = F'^2 (Sigma-2Mr)/Sigma", Z0(val - target1(Fp)))

# ---------------------------------------------------------------- Claim 2
print("\n== Claim 2: g^{ab} dF dFbar = |F'|^2 (Delta + a^2 sin^2) / Sigma")
gradb = [0, Fpb, sp.I * a * sp.sin(th) * Fpb, 0]  # conj: d_theta zbar = + i a sin
val = contract(grad, gradb)
tgt = Fp * Fpb * to_x(Dl + a**2 * s2) / to_x(Sig)
check("2. generic F: g^ab dF dFbar = F' conj(F') (Delta + a^2 sin^2)/Sigma",
      Z0(val - tgt))
# also: Delta + a^2 sin^2 = r^2 - 2Mr + a^2 + a^2 sin^2 ; note it is NOT Sigma - 2Mr
print("      (Delta + a^2 sin^2) =", sp.expand(to_x(Dl + a**2 * s2)))

# ---------------------------------------------------------------- Claim 3
print("\n== Claim 3: Gram determinant of grad K, grad P")
I_ = M * r * (r**2 - 3 * y**2) / Sig**3
J_ = M * y * (3 * r**2 - y**2) / Sig**3
Kf = 48 * (I_**2 - J_**2)
Pf = -96 * I_ * J_
Z = M / (r - sp.I * y) ** 3
Z2 = 48 * Z**2
zz = sp.simplify(to_x(I_ + sp.I * J_ - Z))
check("3a. I + iJ = Z = M/(r - i y)^3", zz == 0)
re2 = sp.simplify(to_x(Kf - sp.re(sp.expand_complex(Z2))))
check("3b. K = 48 Re Z^2 (K = 48(I^2-J^2))", re2 == 0)
im2 = sp.simplify(to_x(Pf + sp.im(sp.expand_complex(Z2))))
check("3c. P = -48 Im Z^2 (P = -96 I J)", im2 == 0)
# K + iP = 48 M^2 / zeta^6 ?
Fbig = 48 * M**2 * zeta ** (-6)
check("3d. K + i P = F := 48 M^2 zeta^-6",
      sp.simplify(to_x(Kf + sp.I * Pf - Fbig)) == 0)

gK = [0, sp.diff(Kf, r), sp.diff(Kf, th), 0]
gP = [0, sp.diff(Pf, r), sp.diff(Pf, th), 0]
KK = contract(gK, gK)
PP = contract(gP, gP)
KP = contract(gK, gP)
H = sp.cancel(sp.together(KK * PP - KP**2))
Hfac = sp.factor(H)
print("      H (direct from K,P formulas) =", Hfac)
Sx = to_x(Sig)
Dx = to_x(Dl)
Fprime = -288 * M**2 * zeta**-7
absFp2 = sp.cancel(to_x(sp.expand_complex(Fprime * sp.conjugate(Fprime))))
# |F'|^2 = 288^2 M^4 / Sigma^7
check("3e. |F'|^2 = 288^2 M^4 / Sigma^7", sp.simplify(absFp2 - 288**2 * M**4 / Sx**7) == 0)
H_pred = 288**4 * M**8 * Dx * a**2 * (1 - x**2) / Sx**16
check("3f. H = |F'|^4 Delta a^2 sin^2/Sigma^2 (constant 1) = 288^4 M^8 Delta a^2 sin^2 / Sigma^16",
      sp.simplify(H - H_pred) == 0)
# The BL formula with Gram of (Re u, Im u): H = (B^2-|A|^2)/4 = |F'|^4 Delta a^2 sin^2/Sigma^2
const = sp.simplify(H / (absFp2**2 * Dx * a**2 * (1 - x**2) / Sx**2))
print("      ratio H / (|F'|^4 Delta a^2 sin^2 / Sigma^2) =", const)
check("3g. H/(|F'|^4 Delta a^2 sin^2 / Sigma^2) = 1 exactly", const == 1)
# factor structure: H = c * M^8 a^2 * Delta * sin^2 / Sigma^16, c = 288^4 > 0
check("3h. H proportional to Delta*sin^2(theta) times positive function (c M^8 a^2/Sigma^16)",
      sp.simplify(H / (Dx * (1 - x**2)) - 288**4 * M**8 * a**2 / Sx**16) == 0,
      "288^4 = %d" % 288**4)
# also |A|, B route
A = Fp**2 * (Sx - 2 * M * r) / Sx
B = Fp * Fpb * to_x(Dl + a**2 * s2) / Sx
Hc = sp.simplify((B**2 - A * A.subs({Fp: Fpb})) / 4)  # |A|^2 = A * conj(A) with conj(Fp)=Fpb
check("3i. (B^2 - |A|^2)/4 = |F'|^4 Delta a^2 sin^2/Sigma^2 (derivation via claims 1,2)",
      sp.simplify(Hc - Fp**2 * Fpb**2 * Dx * a**2 * (1 - x**2) / Sx**2) == 0)

# ---------------------------------------------------------------- Claim 4
print("\n== Claim 4: horizon Gaussian curvature")
rp, aa = sp.symbols("r_p a", positive=True)
Mh = (rp**2 + aa**2) / (2 * rp)  # Delta(r_p)=0
tt = sp.Symbol("t")
Sg = rp**2 + aa**2 * sp.cos(tt) ** 2
E = Sg
G = (rp**2 + aa**2) ** 2 * sp.sin(tt) ** 2 / Sg
# check g_phiphi at Delta=0 equals that
gphi_full = (rp**2 + aa**2 + 2 * Mh * aa**2 * rp * sp.sin(tt) ** 2 / Sg) * sp.sin(tt) ** 2
check("4a. g_phiphi|_{r+} = (r+^2+a^2)^2 sin^2/Sigma+",
      sp.simplify(gphi_full.subs(sp.cos(tt), sp.cos(tt)) - G) == 0)
KG = -1 / (2 * sp.sqrt(E * G)) * sp.diff(sp.diff(G, tt) / sp.sqrt(E * G), tt)
KG = sp.simplify(KG)
Ihor = Mh * rp * (rp**2 - 3 * aa**2 * sp.cos(tt) ** 2) / Sg**3
print("      K_Gauss =", sp.factor(sp.simplify(KG)))
check("4b. K_Gauss = (r+^2+a^2)(r+^2-3a^2cos^2)/Sigma+^3",
      sp.simplify(KG - (rp**2 + aa**2) * (rp**2 - 3 * aa**2 * sp.cos(tt) ** 2) / Sg**3) == 0)
check("4c. K_Gauss = 2 Re Z|_{r+} = 2 I|_{r+}  (no extra normalisation)",
      sp.simplify(KG - 2 * Ihor) == 0)
# negativity at poles
chi = sp.Symbol("chi", positive=True)
s = sp.sqrt(1 - chi**2)
rpc = 1 + s  # M = 1
KG_pole = (rpc**2 - 3 * chi**2) / (rpc**2 + chi**2) ** 2  # theta = 0
KG_pole_sym = sp.simplify(KG.subs(tt, 0).subs({rp: rpc, aa: chi}))
check("4d. pole value (r+^2-3a^2)/(r+^2+a^2)^2",
      sp.simplify(KG_pole_sym - KG_pole) == 0)
check("4e. K_Gauss(pole) = 0 exactly at chi = sqrt(3)/2",
      sp.simplify(KG_pole.subs(chi, sp.sqrt(3) / 2)) == 0)
check("4f. K_Gauss(pole) > 0 at chi=0.86, < 0 at chi=0.87 (threshold 0.8660...)",
      KG_pole.subs(chi, sp.Rational(86, 100)).evalf(30) > 0 and KG_pole.subs(chi, sp.Rational(87, 100)).evalf(30) < 0)
sol = sp.solve(sp.Eq(rpc**2 - 3 * chi**2, 0), chi)
check("4g. r+^2 = 3 a^2 has unique root chi=sqrt(3)/2 in (0,1]", [sp.simplify(q) for q in sol] == [sp.sqrt(3) / 2], str(sol))
# monotonic: (r+^2 - 3a^2) decreasing in chi on (0,1)
dd = sp.diff(rpc**2 - 3 * chi**2, chi)
check("4h. r+^2-3a^2 strictly decreasing in chi on (0,1)",
      all(dd.subs(chi, sp.Rational(k, 100)).evalf() < 0 for k in range(1, 100)))
# equator also check sign: at equator K_G = (r+^2+a^2) r+^2/r+^6 > 0
check("4i. K_Gauss(equator) > 0 for all chi in (0,1]",
      all(sp.simplify(KG.subs(tt, sp.pi / 2).subs({rp: rpc, aa: chi}).subs(chi, sp.Rational(k, 100))) > 0 for k in range(1, 100)))
# Gauss-Bonnet total curvature check 4 pi
dA = (rp**2 + aa**2) * sp.sin(tt)  # sqrt(E*G) exactly (E*G = (r+^2+a^2)^2 sin^2)
mp.mp.dps = 30
for (rpv, av_) in ((2, 1), (sp.Rational(3, 2), sp.Rational(1, 2))):
    integrand = sp.lambdify(tt, (KG * dA).subs({rp: rpv, aa: av_}), "mpmath")
    totv = 2 * mp.pi * mp.quad(integrand, [0, mp.pi])
    check(f"4j. int K dA = 4 pi (Gauss-Bonnet on horizon sphere), r+={rpv}, a={av_}",
          abs(totv - 4 * mp.pi) < mp.mpf("1e-25"), mp.nstr(totv, 20))

# ---------------------------------------------------------------- Claim 5
print("\n== Claim 5: threshold family Re[e^{i gamma} Z^n] < 0 somewhere on exterior iff chi > sin((pi-2gamma)/(3n))")
mp.mp.dps = 40


def val(chi_, gam, n, r_, th_):
    a_ = chi_
    Zv = 1 / (mp.mpc(r_, -a_ * mp.cos(th_))) ** 3
    return (mp.e ** (1j * gam) * Zv**n).real


def minval(chi_, gam, n, full=True):
    rp_ = 1 + mp.sqrt(1 - chi_**2)
    rs = [rp_ * (1 + mp.mpf(j) / 10) for j in range(0, 31 if full else 2)] + ([rp_ * 10, rp_ * 1000] if full else [])
    N = 200 if full else 40
    ths = [mp.pi / 2 * mp.mpf(i) / N for i in range(N + 1)]  # theta in [0, pi/2] (symmetry y -> -y is worse for gamma>=0? checked below)
    ths += [-t for t in ths[1:]] if full else []
    return min(val(chi_, gam, n, rr, t) for rr in rs for t in ths)


gammas = [mp.mpf(0), mp.pi / 12, mp.pi / 6, mp.pi / 4, mp.pi / 3, mp.mpf("0.45") * mp.pi]
gnames = ["0", "pi/12", "pi/6", "pi/4", "pi/3", "0.45pi"]
for n in (1, 2, 3):
    for gam, gn in zip(gammas, gnames):
        thr = mp.sin((mp.pi - 2 * gam) / (3 * n))
        eps = mp.mpf("1e-6")
        lo = minval(thr * (1 - eps), gam, n)
        hi = minval(thr * (1 + eps), gam, n)
        ok = (lo >= 0) and (hi < 0) if thr * (1 + eps) <= 1 else (lo >= 0)
        # bisection of the critical chi (cheap grid: horizon points suffice, see reasoning)
        a_, b_ = mp.mpf(0), mp.mpf(1)
        for _ in range(120):
            m_ = (a_ + b_) / 2
            if minval(m_, gam, n, full=False) < 0:
                b_ = m_
            else:
                a_ = m_
        # grid in bisection is coarse in theta only through the endpoint theta=0, which is exact
        crit = (a_ + b_) / 2
        ok2 = abs(crit - thr) < mp.mpf("1e-30")
        check(f"5. n={n} gamma={gn}: threshold sin((pi-2g)/(3n)) = {mp.nstr(thr, 12)}",
              ok and ok2, f"min below thr = {mp.nstr(lo, 5)}, above = {mp.nstr(hi, 5)}, bisect crit = {mp.nstr(crit, 20)}")
print("      n=3, gamma=0 threshold  sin(pi/9) =", mp.nstr(mp.sin(mp.pi / 9), 30))

# symbolic: at chi = sin(2 p), a/r+ = tan p and the phase gamma + 3 n p = pi/2
p = sp.Symbol("p", positive=True)
Mval, avar = 1, sp.sin(2 * p)
rplus = 1 + sp.cos(2 * p)  # sqrt(1 - sin^2 2p) = cos 2p for 0<2p<=pi/2
check("5s1. r+ = 1+cos 2p solves Delta = 0 with a = sin 2p, M = 1 (r^2-2r+a^2=0)",
      sp.simplify(sp.expand(rplus**2 - 2 * rplus + avar**2)) == 0)
check("5s2. a / r+ = tan p  (so psi_max = arctan(a/r+) = p, chi = sin 2 psi_max)",
      sp.simplify(avar / rplus - sp.tan(p)) == 0)
# phase at horizon pole: arg Z^n e^{i g} = g + 3 n psi ; threshold p0 = (pi/2 - g)/(3n) gives phase pi/2
gsym = sp.Symbol("g", real=True)
for n in (1, 2, 3):
    p0 = (sp.pi / 2 - gsym) / (3 * n)
    check(f"5s3. n={n}: phase g + 3 n p0 = pi/2 and chi_crit = sin(2 p0) = sin((pi-2g)/(3n))",
          sp.simplify(gsym + 3 * n * p0 - sp.pi / 2) == 0 and sp.simplify(sp.sin(2 * p0) - sp.sin((sp.pi - 2 * gsym) / (3 * n))) == 0)
check("5s4. sin(pi/9) is the n=3,g=0 value: 2*(pi/2)/(2*9)...",
      sp.simplify(sp.sin(2 * ((sp.pi / 2) / 9)) - sp.sin(sp.pi / 9)) == 0)
print("      Note: 2 psi_max = alpha with sin alpha = chi; psi in [-psi_max, psi_max] on the exterior;")
print("            sign(Re[e^{ig} Z^n]) = sign cos(g + 3 n psi), so negative iff g + 3 n psi_max > pi/2 (g in [0, pi/2)).")

# ---------------------------------------------------------------- Claim 6
print("\n== Claim 6: Kerr-(A)dS  G + beta P = 48 M^2 sqrt(1+b^2) cos(6 psi + arctan b)/Sigma^3 + 8 Lambda^2/3")
rr_, xx_, = sp.symbols("rr xx")


def kds_metric(Mv, av, Lv):
    Xi = 1 + Lv * av**2 / 3
    Dr = (rr_**2 + av**2) * (1 - Lv * rr_**2 / 3) - 2 * Mv * rr_
    Dt = 1 + Lv * av**2 * xx_**2 / 3
    rho2 = rr_**2 + av**2 * xx_**2
    sn = 1 - xx_**2
    gm = sp.zeros(4, 4)  # (t, r, x, phi), x = cos(theta)
    gm[0, 0] = -Dr / rho2 + Dt * sn * av**2 / rho2
    gm[0, 3] = gm[3, 0] = Dr * av * sn / (Xi * rho2) - Dt * sn * av * (rr_**2 + av**2) / (Xi * rho2)
    gm[3, 3] = -Dr * av**2 * sn**2 / (Xi**2 * rho2) + Dt * sn * (rr_**2 + av**2) ** 2 / (Xi**2 * rho2)
    gm[1, 1] = rho2 / Dr
    gm[2, 2] = rho2 / (Dt * sn)
    return gm.applyfunc(sp.cancel)


def curvature_data(gm, pts):
    """Return list of (G, P_x, Kretschmann, Ricci^2, R) at each (r,x) point; P_x uses eps^{t r x phi}=+1/sqrt|g|."""
    co = [None, rr_, xx_, None]
    gi = gm.inv().applyfunc(sp.cancel)
    Gam = [[[0] * 4 for _ in range(4)] for _ in range(4)]
    dg = lambda i, j, k: (sp.diff(gm[i, j], co[k]) if co[k] is not None else 0)
    for A, B, C in itertools.product(range(4), repeat=3):
        e = 0
        for D in range(4):
            if gi[A, D] != 0:
                e += gi[A, D] * (dg(D, C, B) + dg(D, B, C) - dg(B, C, D))
        Gam[A][B][C] = sp.cancel(e / 2)
    d = lambda e, k: sp.sympify(sp.diff(e, co[k]) if co[k] is not None else 0)
    out = []
    detg = sp.cancel(gm.det())
    for (rv, xv) in pts:
        sub = {rr_: rv, xx_: xv}
        gnum = gm.subs(sub)
        ginum = gi.subs(sub)
        Gn = [[[Gam[A][B][C].subs(sub) for C in range(4)] for B in range(4)] for A in range(4)]
        # R^a_{bcd} = d_c G^a_{db} - d_d G^a_{cb} + G^a_{ce} G^e_{db} - G^a_{de} G^e_{cb}
        Rup = {}
        for A, B, C, D in itertools.product(range(4), repeat=4):
            e = (d(Gam[A][D][B], C) - d(Gam[A][C][B], D)).subs(sub)
            e += sum(Gn[A][C][E] * Gn[E][D][B] - Gn[A][D][E] * Gn[E][C][B] for E in range(4))
            Rup[(A, B, C, D)] = sp.nsimplify(sp.cancel(e)) if False else sp.cancel(e)
        Rdn = {}
        for A, B, C, D in itertools.product(range(4), repeat=4):
            Rdn[(A, B, C, D)] = sum(gnum[A, E] * Rup[(E, B, C, D)] for E in range(4))
        # all-up-first-pair: R_{ab}^{ef} = R_{abcd} g^{ce} g^{df}
        Rdd_uu = {}
        for A, B, E, F in itertools.product(range(4), repeat=4):
            Rdd_uu[(A, B, E, F)] = sum(Rdn[(A, B, C, D)] * ginum[C, E] * ginum[D, F] for C in range(4) for D in range(4))
        Rmix = {}
        for A, B, C, D in itertools.product(range(4), repeat=4):
            Rmix[(A, B, C, D)] = sum(ginum[A, E] * ginum[B, F] * Rdn[(E, F, C, D)] for E in range(4) for F in range(4))
        Kret = sum(Rmix[(A, B, C, D)] * Rdd_uu[(A, B, C, D)] for A, B, C, D in itertools.product(range(4), repeat=4))
        Ric = sp.zeros(4, 4)
        for B, D in itertools.product(range(4), repeat=2):
            Ric[B, D] = sum(Rup[(A, B, A, D)] for A in range(4))
        Rs = sum(ginum[B, D] * Ric[B, D] for B in range(4) for D in range(4))
        Ricm = ginum * Ric
        Ric2 = sum(Ricm[i, j] * Ricm[j, i] for i in range(4) for j in range(4))
        # Pontryagin: P = (1/2) eps^{abcd} R_{ab}^{ef} R_{cdef}
        sq = sp.sqrt(-detg.subs(sub))
        Pn = 0
        for perm in itertools.permutations(range(4)):
            sgn = sp.combinatorics.Permutation(list(perm)).signature()
            A, B, C, D = perm
            Pn += sgn * sum(Rdd_uu[(A, B, E, F)] * Rdn[(C, D, E, F)] for E in range(4) for F in range(4))
        Pn = sp.Rational(1, 2) * Pn / sq
        out.append((sp.nsimplify(Kret - 4 * Ric2 + Rs**2), sp.simplify(Pn), sp.simplify(Kret), sp.simplify(Ric2), sp.simplify(Rs)))
    return out


params = [
    (sp.Integer(1), sp.Rational(1, 2), sp.Integer(0)),          # Kerr sanity
    (sp.Integer(1), sp.Rational(1, 2), sp.Rational(1, 10)),     # Kerr-dS
    (sp.Rational(3, 2), sp.Rational(2, 5), sp.Rational(-1, 5)), # Kerr-AdS
]
pts = [(sp.Integer(3), sp.Rational(1, 3)), (sp.Rational(5, 2), sp.Rational(-3, 5))]
betas = [sp.Integer(0), sp.Integer(1), sp.Rational(1, 2), sp.Integer(-2), sp.Rational(3, 7)]

summary_signs = []
for (Mv, av, Lv) in params:
    gm = kds_metric(Mv, av, Lv)
    data = curvature_data(gm, pts)
    for (rv, xv), (Gb, Px, Kret, Ric2, Rs) in zip(pts, data):
        yv = av * xv
        Sv = rv**2 + yv**2
        zt = rv + sp.I * yv
        # Weyl^2-like quantity
        Kerr_K = 48 * Mv**2 * sp.re(sp.expand((zt) ** 6)) / Sv**6
        Kerr_P = -48 * Mv**2 * sp.im(sp.expand(zt**6)) / Sv**6  # P = -48 Im Z^2, Z^2 = M^2 zeta^6/Sigma^6
        tag = f"M={Mv},a={av},L={Lv}, (r,cos)=({rv},{xv})"
        check(f"6a. Ricci = Lambda g: R = 4L, Ric^2 = 4L^2  [{tag}]",
              sp.simplify(Rs - 4 * Lv) == 0 and sp.simplify(Ric2 - 4 * Lv**2) == 0)
        check(f"6b. Kretschmann = 48 M^2 Re zeta^6/Sigma^6 + 8 L^2/3  [{tag}]",
              sp.simplify(Kret - Kerr_K - sp.Rational(8, 3) * Lv**2) == 0)
        check(f"6c. Gauss-Bonnet G = 48 M^2 Re zeta^6/Sigma^6 + 8 L^2/3  [{tag}]",
              sp.simplify(Gb - Kerr_K - sp.Rational(8, 3) * Lv**2) == 0)
        # Standard convention eps_{t r theta phi} = +sqrt(-g)  =>  eps^{t r theta phi} = -1/sqrt(-g).
        # x = cos(theta) reverses the orientation of (t,r,x,phi), so this equals +Px, where Px was
        # computed with eps^{t r x phi} = +[abcd]/sqrt(-g).  (The opposite convention flips P -> -P.)
        P_theta = Px
        sgn_match = (sp.simplify(P_theta - Kerr_P) == 0, sp.simplify(P_theta + Kerr_P) == 0)
        mag = sp.simplify(P_theta / Kerr_P) if Kerr_P != 0 else None
        summary_signs.append((tag, mag))
        check(f"6d. Pontryagin P (eps_{{t r theta phi}} = +sqrt(-g), P=(1/2)eps^abcd R_ab^ef R_cdef) = -96 I J = -48 Im Z^2, ratio={mag} [{tag}]",
              sgn_match[0])
        for b in betas:
            lhs = Gb + b * P_theta
            psi = sp.arg(zt)  # arg zeta
            rhs = 48 * Mv**2 * sp.sqrt(1 + b**2) * sp.cos(6 * psi + sp.atan(b)) / Sv**3 + sp.Rational(8, 3) * Lv**2
            d1 = sp.N(lhs - rhs, 40)
            rhs_wrong = 48 * Mv**2 * sp.sqrt(1 + b**2) * sp.cos(psi + sp.atan(b)) / Sv**3 + sp.Rational(8, 3) * Lv**2
            d2 = sp.N(lhs - rhs_wrong, 40)
            # exact: Re[(1+i b) zeta^6]/Sigma^6 version
            rhs_ex = 48 * Mv**2 * sp.re(sp.expand((1 + sp.I * b) * zt**6)) / Sv**6 + sp.Rational(8, 3) * Lv**2
            ex = sp.simplify(lhs - rhs_ex) == 0
            check(f"6e. G+bP = 48M^2 Re[(1+ib)zeta^6]/Sigma^6 + 8L^2/3, b={b}  [{tag}]", ex)
            check(f"6f. ... = 48M^2 sqrt(1+b^2) cos(6*arg(zeta)+arctan b)/Sigma^3 + 8L^2/3, b={b}  [{tag}]",
                  abs(d1) < 1e-30, f"diff={sp.N(d1, 5)}")
            if b == 1 and (rv, xv) == pts[0]:
                print(f"      (with psi = arg zeta literally: cos(psi + arctan b) version differs by {sp.N(d2, 8)} -> psi must mean 6 arg zeta)")

print("\nP ratios (P_theta-orientation / (-48 Im Z^2)):")
for t, m in summary_signs:
    print("   ", t, "->", m)

print()
if FAILS:
    print("SOME CHECKS FAILED:")
    for f in FAILS:
        print("  -", f)
    sys.exit(1)
print("ALL CHECKS PASSED")



