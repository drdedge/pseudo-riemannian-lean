"""Exact SymPy checks for B-04 / B-05 (Kerr, Boyer-Lindquist (t, r, theta, phi)).

For an arbitrary tangent vector u at a point of the Kerr chart define
    E = -g(d_t, u),  L = g(d_phi, u),  mu2 = -g(u, u),  Kc = K(u, u)
with Carter's tensor K = r^2 g + Delta w0 w0 - (Sigma^2/Delta) dr dr,  w0 = dt - a sin^2 dphi.
Checks:
  (1) radial separation   Sigma^2 (u^r)^2     = R(r)   := ((r^2+a^2)E - aL)^2 - Delta (Kc + mu2 r^2)
  (2) polar separation    Sigma^2 (u^th)^2    = Theta  := Kc - mu2 a^2 cos^2 - (a E sin - L/sin)^2
  (3) Carter Q:  Q := Kc - (L - aE)^2 gives Theta = Q + cos^2 (a^2 (E^2 - mu2) - L^2/sin^2)
  (4) t, phi equations:  Sigma u^phi = a/Delta ((r^2+a^2)E - aL) - (aE - L/sin^2),
                          Sigma u^t   = (r^2+a^2)/Delta ((r^2+a^2)E - aL) - a(a E sin^2 - L)
  (5) spherical photon orbits (mu2 = 0, E = 1): with xi = L/E, eta = Q/E^2,
      xi  = (r^2(3M - r) - a^2(r + M)) / (a (r - M)),
      eta = r^3 (4 a^2 M - r (r - 3M)^2) / (a^2 (r - M)^2)
      solve R(r) = 0 and R'(r) = 0  (Bardeen's critical curve).
  (6) a = 0: Kc = r^4 ((u^th)^2 + sin^2 (u^phi)^2)  (total angular momentum squared).
Run: python -I research/programmes/B/verification/B04_kerr_separation.py
"""
import site
import sys

sys.path.append(site.getusersitepackages())

import sympy as sp  # noqa: E402

r, th, M, a = sp.symbols("r theta M a", real=True)
u = sp.symbols("u0:4", real=True)
s, c = sp.sin(th), sp.cos(th)
S = r**2 + a**2 * c**2
D = r**2 - 2 * M * r + a**2
g = sp.Matrix([[-(1 - 2 * M * r / S), 0, 0, -2 * M * a * r * s**2 / S],
               [0, S / D, 0, 0],
               [0, 0, S, 0],
               [-2 * M * a * r * s**2 / S, 0, 0, ((r**2 + a**2)**2 - D * a**2 * s**2) * s**2 / S]])
w0 = sp.Matrix([1, 0, 0, -a * s**2])
K = r**2 * g + D * w0 * w0.T
K[1, 1] -= S**2 / D
U = sp.Matrix(u)
E = -(g * U)[0]
L = (g * U)[3]
mu2 = -(U.T * g * U)[0]
Kc = (U.T * K * U)[0]


def z(e):
    return sp.simplify(sp.expand_trig(sp.together(e))) == 0


R = ((r**2 + a**2) * E - a * L)**2 - D * (Kc + mu2 * r**2)
assert z(S**2 * u[1]**2 - R), "radial"
print("(1) radial separation: OK")
Th = Kc - mu2 * a**2 * c**2 - (a * E * s - L / s)**2
assert z(S**2 * u[2]**2 - Th), "polar"
print("(2) polar separation: OK")
Q = Kc - (L - a * E)**2
assert z(Th - (Q + c**2 * (a**2 * (E**2 - mu2) - L**2 / s**2))), "Q form"
print("(3) Carter Q form of Theta: OK")
P = (r**2 + a**2) * E - a * L
assert z(S * u[3] - (a / D * P - (a * E - L / s**2))), "phi eq"
assert z(S * u[0] - ((r**2 + a**2) / D * P - a * (a * E * s**2 - L))), "t eq"
print("(4) t and phi first-order equations: OK")
xi_, eta_ = sp.symbols("xi eta", real=True)
Rn = ((r**2 + a**2) - a * xi_)**2 - D * (eta_ + (xi_ - a)**2)
xi0 = (r**2 * (3 * M - r) - a**2 * (r + M)) / (a * (r - M))
eta0 = r**3 * (4 * a**2 * M - r * (r - 3 * M)**2) / (a**2 * (r - M)**2)
assert sp.simplify(Rn.subs({xi_: xi0, eta_: eta0})) == 0
assert sp.simplify(sp.diff(Rn, r).subs({xi_: xi0, eta_: eta0})) == 0
print("(5) Bardeen critical parameters solve R = R' = 0: OK")
K0 = Kc.subs(a, 0)
assert z(K0 - r**4 * (u[2]**2 + s**2 * u[3]**2)), "a=0"
print("(6) a = 0: Carter constant = total angular momentum squared: OK")
print("ALL CHECKS PASSED")
