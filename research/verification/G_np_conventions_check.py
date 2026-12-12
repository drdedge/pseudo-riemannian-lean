"""Programme G: exact SymPy checks of the Newman-Penrose conventions used in PseudoRiemannian/NP.

Independent of the Lean proofs. Checks:
  1. Kerr Carter-frame table (Solutions/Kerr.lean, kerrFrameRUpper) in the standard tetrad
     l=(e0+e1)/sqrt2, n=(e0-e1)/sqrt2, m=(e2+i e3)/sqrt2:
     Psi0=Psi1=Psi3=Psi4=0, Psi2 = -(I+iJ) = -M/(r - i a cos th)^3.
  2. K - iP = 48 Psi2^2 with K = 48(I^2-J^2), P = -96 I J (repo orientation eps_0123=+1),
     and I_NP = (K - iP)/16, J_NP = -Psi2^3, I^3 = 27 J^2.
  3. The full frame contraction F.F and F.*F (lorentzLeftDual) of the Kerr table equal K and P.
  4. Generic Weyl-like frame tensor (general solution of the linear Weyl-symmetry and trace-free
     constraints, random rational and symbolic 10-parameter family): I_NP = (F.F - i F.*F)/16.
  5. Vacuum pp-wave (Brinkmann u,v,x,y): coordinate tetrad l=d_v, n=-d_u+(H/2)d_v, m=(d_x+i d_y)/sqrt2
     is a null tetrad; Psi0..Psi3 = 0, Psi4 = -((H_xx - H_yy) - i(H_xy + H_yx))/4 (= -A(u) for H=A(u)(x^2-y^2)).
Run:  python -I research/verification/G_np_conventions_check.py
"""
import site, sys
sys.path.append(site.getusersitepackages())
import itertools
import sympy as sp

PASS = 0
FAIL = 0


def check(name, expr):
    global PASS, FAIL
    ok = sp.simplify(sp.expand(expr)) == 0
    print(("PASS " if ok else "FAIL ") + name)
    if ok:
        PASS += 1
    else:
        FAIL += 1
        print("   residual:", sp.simplify(expr))


R4 = list(itertools.product(range(4), repeat=4))
eta = sp.diag(-1, 1, 1, 1)


def ev(W, u, v, w, z):
    return sp.expand(sum(W[a][b][c][d] * u[a] * v[b] * w[c] * z[d] for a, b, c, d in R4))


def psis(W, l, n, m):
    mb = [sp.conjugate(x) for x in m]
    return [ev(W, l, m, l, m), ev(W, l, n, l, m), ev(W, l, m, mb, n), ev(W, l, n, mb, n),
            ev(W, n, mb, n, mb)]


def invI(p):
    return p[0] * p[4] - 4 * p[1] * p[3] + 3 * p[2] ** 2


def invJ(p):
    return p[0] * p[2] * p[4] + 2 * p[1] * p[2] * p[3] - p[2] ** 3 - p[0] * p[3] ** 2 - p[1] ** 2 * p[4]


def dual(W):
    # lorentzLeftDual from Solutions/KerrInvariants.lean (eps_0123 = +1, signature -+++)
    D = [[[[0] * 4 for _ in range(4)] for _ in range(4)] for _ in range(4)]
    tab = {(0, 1): (1, (2, 3)), (0, 2): (-1, (1, 3)), (0, 3): (1, (1, 2)), (1, 2): (-1, (0, 3)),
           (1, 3): (1, (0, 2)), (2, 3): (-1, (0, 1))}
    for (p, q), (s, (i, j)) in tab.items():
        for c in range(4):
            for d in range(4):
                D[p][q][c][d] = s * W[i][j][c][d]
                D[q][p][c][d] = -s * W[i][j][c][d]
    return D


def contract(A, B):
    sg = [-1, 1, 1, 1]
    return sp.expand(sum(sg[a] * sg[b] * sg[c] * sg[d] * A[a][b][c][d] * B[a][b][c][d] for a, b, c, d in R4))


def from_upper(up):
    W = [[[[0] * 4 for _ in range(4)] for _ in range(4)] for _ in range(4)]
    for (p, q, c, d), val in up.items():
        for (pp, qq, s1) in [(p, q, 1), (q, p, -1)]:
            for (cc, dd, s2) in [(c, d, 1), (d, c, -1)]:
                W[pp][qq][cc][dd] = s1 * s2 * val
    return W


s = 1 / sp.sqrt(2)
lstd = [s, s, 0, 0]
nstd = [s, -s, 0, 0]
mstd = [0, 0, s, sp.I * s]

# ---- 1-3: Kerr table ----
M, a, r, th = sp.symbols('M a r theta', real=True)
c = sp.cos(th)
Sig = r ** 2 + a ** 2 * c ** 2
I_ = M * r * (r ** 2 - 3 * a ** 2 * c ** 2) / Sig ** 3
J_ = M * a * c * (3 * r ** 2 - a ** 2 * c ** 2) / Sig ** 3
up = {(0, 1, 0, 1): -2 * I_, (0, 1, 2, 3): 2 * J_, (0, 2, 0, 2): I_, (0, 2, 1, 3): J_,
      (0, 3, 0, 3): I_, (0, 3, 1, 2): -J_, (1, 2, 0, 3): -J_, (1, 2, 1, 2): -I_,
      (1, 3, 0, 2): J_, (1, 3, 1, 3): -I_, (2, 3, 0, 1): 2 * J_, (2, 3, 2, 3): 2 * I_}
WK = from_upper(up)
p = psis(WK, lstd, nstd, mstd)
for k in (0, 1, 3, 4):
    check(f"Kerr Psi{k} = 0", p[k])
check("Kerr Psi2 = -(I + iJ)", p[2] + I_ + sp.I * J_)
check("Kerr Psi2 = -M/(r - i a cos)^3", sp.simplify(p[2] * (r - sp.I * a * c) ** 3 + M))
K = 48 * (I_ ** 2 - J_ ** 2)
P = -96 * I_ * J_
check("K - iP = 48 Psi2^2", K - sp.I * P - 48 * p[2] ** 2)
check("I_NP = (K - iP)/16", invI(p) - (K - sp.I * P) / 16)
check("J_NP = -Psi2^3", invJ(p) + p[2] ** 3)
check("I^3 = 27 J^2 (Kerr)", invI(p) ** 3 - 27 * invJ(p) ** 2)
check("frame contraction F.F = K", contract(WK, WK) - K)
check("frame contraction F.*F = P", contract(WK, dual(WK)) - P)

# ---- 4: generic Weyl-like tensor: general solution of the linear symmetry constraints ----
# Build the most general real frame Weyl tensor numerically: solve the linear symmetry constraints.
syms = sp.symbols('w0:256')
Wg = [[[[syms[64 * a_ + 16 * b + 4 * c_ + d] for d in range(4)] for c_ in range(4)] for b in range(4)]
      for a_ in range(4)]
eqs = []
for a_, b, c_, d in R4:
    eqs.append(Wg[a_][b][c_][d] + Wg[b][a_][c_][d])
    eqs.append(Wg[a_][b][c_][d] + Wg[a_][b][d][c_])
    eqs.append(Wg[a_][b][c_][d] - Wg[c_][d][a_][b])
    eqs.append(Wg[a_][b][c_][d] + Wg[a_][c_][d][b] + Wg[a_][d][b][c_])
for b, d in itertools.product(range(4), repeat=2):
    eqs.append(sum([-1, 1, 1, 1][a_] * Wg[a_][b][a_][d] for a_ in range(4)))
sol = sp.solve(eqs, syms, dict=True)[0]
free = sorted({x for v in sol.values() for x in sp.sympify(v).free_symbols} |
              {x for x in syms if x not in sol}, key=lambda t: int(str(t)[1:]))
print("independent components of a Weyl-like frame tensor:", len(free))
import random
random.seed(1)
vals = {x: sp.Rational(random.randint(-9, 9), random.randint(1, 5)) for x in free}
Wn = [[[[sp.sympify(sol.get(Wg[a_][b][c_][d], Wg[a_][b][c_][d])).subs(vals) for d in range(4)]
        for c_ in range(4)] for b in range(4)] for a_ in range(4)]
pn = psis(Wn, lstd, nstd, mstd)
check("generic: I_NP = (F.F - i F.*F)/16", invI(pn) - (contract(Wn, Wn) - sp.I * contract(Wn, dual(Wn))) / 16)
# symbolic version on the full 10-parameter family
Ws = [[[[sp.sympify(sol.get(Wg[a_][b][c_][d], Wg[a_][b][c_][d])) for d in range(4)]
        for c_ in range(4)] for b in range(4)] for a_ in range(4)]
ps = psis(Ws, lstd, nstd, mstd)
check("generic symbolic: I_NP = (F.F - i F.*F)/16",
      invI(ps) - (contract(Ws, Ws) - sp.I * contract(Ws, dual(Ws))) / 16)
# Q-matrix check: Q = E - iB, E_ab = W_{a0b0}, B_ab = (*W)_{a0b0}
Dn = dual(Ws)
E = sp.Matrix(3, 3, lambda i, j: Ws[i + 1][0][j + 1][0])
B = sp.Matrix(3, 3, lambda i, j: Dn[i + 1][0][j + 1][0])
Q = E - sp.I * B
check("generic: I_NP = 1/2 tr Q^2", invI(ps) - (Q * Q).trace() / 2)
check("generic: J_NP = -1/2 det Q", invJ(ps) + Q.det() / 2)

# ---- 5: pp-wave ----
u, v, x, y = sp.symbols('u v x y', real=True)
Hf = sp.Function('H')(u, x, y)
X = [u, v, x, y]
g = sp.Matrix([[Hf, 1, 0, 0], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
gi = g.inv()
Gam = [[[sum(gi[r_, l_] * (sp.diff(g[l_, m_], X[n_]) + sp.diff(g[l_, n_], X[m_]) - sp.diff(g[m_, n_], X[l_]))
             for l_ in range(4)) / 2 for n_ in range(4)] for m_ in range(4)] for r_ in range(4)]
# repo convention: R^r_{s m n} = d_m Gam^r_{n s} - d_n Gam^r_{m s} + Gam^r_{m l} Gam^l_{n s} - Gam^r_{n l} Gam^l_{m s}
Rup = [[[[sp.simplify(sp.diff(Gam[r_][n_][s_], X[m_]) - sp.diff(Gam[r_][m_][s_], X[n_]) +
                      sum(Gam[r_][m_][l_] * Gam[l_][n_][s_] - Gam[r_][n_][l_] * Gam[l_][m_][s_] for l_ in range(4)))
          for n_ in range(4)] for m_ in range(4)] for s_ in range(4)] for r_ in range(4)]
Rlo = [[[[sp.expand(sum(g[a_, r_] * Rup[r_][s_][m_][n_] for r_ in range(4))) for n_ in range(4)]
         for m_ in range(4)] for s_ in range(4)] for a_ in range(4)]
lpp = [0, 1, 0, 0]
npp = [-1, Hf / 2, 0, 0]
mpp = [0, 0, s, sp.I * s]
mbpp = [sp.conjugate(z) for z in mpp]


def gb(p_, q_):
    return sp.expand(sum(g[i, j] * p_[i] * q_[j] for i in range(4) for j in range(4)))


check("pp: l.l=0", gb(lpp, lpp)); check("pp: n.n=0", gb(npp, npp)); check("pp: l.n=-1", gb(lpp, npp) + 1)
check("pp: m.m=0", gb(mpp, mpp)); check("pp: m.mbar=1", gb(mpp, mbpp) - 1)
check("pp: l.m=0", gb(lpp, mpp)); check("pp: n.m=0", gb(npp, mpp))
ppsi = psis(Rlo, lpp, npp, mpp)
for k in range(4):
    check(f"pp Psi{k} = 0 (Riemann; = Weyl in vacuum)", ppsi[k])
Hxx, Hyy, Hxy = sp.diff(Hf, x, 2), sp.diff(Hf, y, 2), sp.diff(Hf, x, y)
check("pp Psi4 = -(Hxx - Hyy - 2i Hxy)/4", ppsi[4] + (Hxx - Hyy - 2 * sp.I * Hxy) / 4)
A = sp.Function('A')(u)
check("plane wave Psi4 = -A(u)", (ppsi[4] + A).subs(Hf, A * (x ** 2 - y ** 2)).doit())

print(f"\n{PASS} PASS, {FAIL} FAIL")
sys.exit(1 if FAIL else 0)
