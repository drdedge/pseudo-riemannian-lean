"""Exact SymPy cross-check of the statements of PseudoRiemannian/Solutions/KerrGradientInvariants.lean.

Independent of the zeta route used in the Lean proofs: starts from the full 4x4 Boyer-Lindquist
Kerr metric, inverts it symbolically, takes K = 48(I^2 - J^2) and P = -96 I J (the Lean-verified
`kerr_kretschmann_eq_curv`, `kerr_pontryagin`), differentiates directly in (r, theta), and compares
with each closed form stated in the Lean module.

Run:  python -I research/programmes/C/verification/C_lean_forms_check.py
"""
import site
import sys

sys.path.append(site.getusersitepackages())

import sympy as sp  # noqa: E402

t, r, th, ph = sp.symbols("t r theta phi", real=True)
M, a = sp.symbols("M a", real=True)
c, s = sp.cos(th), sp.sin(th)
Sig = r**2 + a**2 * c**2
Del = r**2 - 2 * M * r + a**2
X = [t, r, th, ph]

g = sp.zeros(4, 4)
g[0, 0] = -(1 - 2 * M * r / Sig)
g[0, 3] = g[3, 0] = -2 * M * a * r * s**2 / Sig
g[1, 1] = Sig / Del
g[2, 2] = Sig
g[3, 3] = ((r**2 + a**2) ** 2 - Del * a**2 * s**2) * s**2 / Sig
ginv = sp.simplify(g.inv())

I_ = M * r * (r**2 - 3 * a**2 * c**2) / Sig**3
J_ = M * a * c * (3 * r**2 - a**2 * c**2) / Sig**3
K = 48 * (I_**2 - J_**2)
P = -96 * I_ * J_

results = []


def check(name, expr):
    z = sp.simplify(sp.expand_trig(sp.together(expr)).subs(s**2, 1 - c**2))
    if z != 0:
        z = sp.simplify(sp.factor(sp.together(sp.expand(expr.rewrite(sp.cos)))))
    ok = z == 0
    results.append((name, ok))
    print(("PASS " if ok else "FAIL ") + name + ("" if ok else f"   residual: {z}"))


def grad_inner(f, h):
    return sum(ginv[i, j] * sp.diff(f, X[i]) * sp.diff(h, X[j]) for i in range(4) for j in range(4))


# inverse metric entries used in Lean
check("g^rr = Delta/Sigma", ginv[1, 1] - Del / Sig)
check("g^thth = 1/Sigma", ginv[2, 2] - 1 / Sig)
for (i, j) in [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)]:
    check(f"g^({i}{j}) = 0", ginv[i, j])

# Lean: kerrFDeriv_re / kerrFDeriv_im (y = a cos theta)
y = a * c
A = -288 * M**2 * (r**7 - 21 * r**5 * y**2 + 35 * r**3 * y**4 - 7 * r * y**6) / Sig**7
B = 288 * M**2 * (7 * r**6 * y - 35 * r**4 * y**3 + 21 * r**2 * y**5 - y**7) / Sig**7

# Lean: partialDeriv_{one,two}_{kretschmann,pontryagin}
check("d_r K = A", sp.diff(K, r) - A)
check("d_th K = a sin(th) B", sp.diff(K, th) - a * s * B)
check("d_r P = B", sp.diff(P, r) - B)
check("d_th P = -a sin(th) A", sp.diff(P, th) + a * s * A)
check("A^2 + B^2 = 288^2 M^4 / Sigma^7", A**2 + B**2 - 288**2 * M**4 / Sig**7)

KK = grad_inner(K, K)
PP = grad_inner(P, P)
KP = grad_inner(K, P)
check("gradK.gradK", KK - (Del * A**2 + a**2 * s**2 * B**2) / Sig)
check("gradP.gradP", PP - (Del * B**2 + a**2 * s**2 * A**2) / Sig)
check("gradK.gradP", KP - (Del - a**2 * s**2) * A * B / Sig)
check("sum", KK + PP - 288**2 * M**4 * (Del + a**2 * s**2) / Sig**8)
check("diff = -g_tt (A^2 - B^2)", KK - PP - (-g[0, 0]) * (A**2 - B**2))
check("cross = -g_tt A B", KP - (-g[0, 0]) * A * B)
check("Gram H", KK * PP - KP**2 - 288**4 * M**8 * a**2 * Del * s**2 / Sig**16)
check("Delta - a^2 sin^2 = Sigma - 2 M r", Del - a**2 * s**2 - (Sig - 2 * M * r))
check("a = 0: gradK.gradK = 288^2 M^4 Delta / r^16",
      (KK - 288**2 * M**4 * Del / r**16).subs(a, 0))

nfail = sum(1 for _, ok in results if not ok)
print(f"\n{len(results) - nfail} PASS, {nfail} FAIL")
sys.exit(1 if nfail else 0)
