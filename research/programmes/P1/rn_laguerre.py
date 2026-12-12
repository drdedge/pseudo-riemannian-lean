"""Exact algebra for the leading RN model (Hod 2303.16926v1).

From the worktree root, run python -I research/programmes/P1/rn_laguerre.py
"""

import site

site.addsitedir(site.getusersitepackages())

import sympy as sp


def check(expr):
    residual = sp.simplify(sp.expand(expr))
    if residual != 0:
        raise AssertionError(residual)


# M = 1. u = q^2, x = r/r_+ - 1, eps = q/q_RN - 1.
s = sp.sqrt(6)
r, u, x, eps = sp.symbols("r u x eps")
u0 = (18 + 2*s) / 25
r0 = (4 + s) / 5
b = 2 + s
d = s - 2
check(r0**2 - 2*r0 + u0)
check(r0 - (1 + 1/s)*u0)  # outer GB zero at threshold
# r_+'(0) from differentiating Delta(r_+) = 0.
drp = -u0 / (r0 - 1)
check(drp + s*r0)
rp = sp.symbols("rp", positive=True)
delta = r**2 - 2*r + u
check(delta.subs({r: rp*(1 + x), u: 2*rp - rp**2}) / rp**2
      - x*(x + 2 - 2/rp))
check(2 - 2/r0 - d)

# Eq. (9) and Eq. (15). Differentiate at fixed x or fixed eps.
W = 8*(6*r**2 - 12*u*r + 5*u**2) / r**6
check(W - (48/r**4 - 96*u/r**5 + 40*u**2/r**6))
origin = {r: r0, u: u0}
check(W.subs(origin))
Wx = sp.radsimp((r0*W.diff(r)).subs(origin)).expand()
We = (drp*W.diff(r) + 2*u0*W.diff(u)).subs(origin)
check(We + b*Wx)
A = sp.radsimp(Wx/d).expand()
# Independent normalisation checks from V/h (31) and V/h^2 (33).
check(Wx/r0**2 - (15204*s - 37236))
check(We/r0**2 + (16752 - 6828*s))
check(A/r0**2 - 6*(1396 - 569*s))
check(A*b**2 - 4*(96 + 6*s))

# k = sqrt(lambda), B = b*eps. Check arbitrary function substitution.
k, B, z = sp.symbols("k B z", positive=True)
f = sp.Function("f")(z)
nu = (k*B - 1)/2


def model(R):
    return x*R.diff(x, 2) + R.diff(x) + k**2*(B - x)*R


R = (sp.exp(-z/2)*f).subs(z, 2*k*x)
laguerre = z*f.diff(z, 2) + (1-z)*f.diff(z) + nu*f
check(model(R) - 2*k*sp.exp(-k*x)*laguerre.subs(z, 2*k*x))
for j in range(6):
    mode = sp.exp(-k*x)*sp.laguerre(j, 2*k*x)
    check(mode.subs(x, 0) - 1)
    check(model(mode).subs(B, (2*j + 1)/k))

n = sp.symbols("n", integer=True, nonnegative=True)
C = (2*n + 1)**2 / (A*b**2)  # (-eta_bar)*eps^2
check(C - (n + sp.Rational(1, 2))**2/(96 + 6*s))
print("PASS: RN expansion, Hod (31), (33), Laguerre operator, modes 0..5, (38), (40)")
print("lambda/(-eta_bar) =", A)
print("(-eta_bar)*eps^2 for n=0 =", sp.N(C.subs(n, 0), 16))
