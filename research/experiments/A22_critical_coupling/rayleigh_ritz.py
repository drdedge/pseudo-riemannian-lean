"""Independent Rayleigh-Ritz cross-check of eta_c near threshold (Paper C, Sec. IV C).

Shares no code with a22_solver.py. Only the quadratic form is common:
    q_eta[v] = D[v] + eta W[v],  D = int (Delta v_r^2 + v_theta^2) sin(theta),
    W = int V v^2 sin(theta),    V = 48 Re[(1+i beta)(r + i chi cos theta)^6] / Sigma^5   (M = 1).
eta_c = 1/nu_max for the pencil (-W) x = nu D x. A Rayleigh-Ritz space gives nu_RR <= nu_max, so
eta_RR >= eta_c (an upper bound that decreases as the basis grows).

Basis at the horizon pole (rho = r - r_+):
    phi_ij = L_i(2 p rho) L_j(2 q theta^2) exp(-p rho - q theta^2),  0 <= i, j < nb,
with p, q set by the harmonic-oscillator scales of the cap at eta_0 = C(beta)/delta^2.
Integrals use Gauss-Laguerre quadrature in x = 2 p rho and y = 2 q theta^2. The basis is cut off
at theta = pi, where it is negligible for delta <= 0.01.

Adapted from an independent referee check (R-013) of the A-22 proof draft.
It compares with results.csv (rows with delta <= 0.01, beta = 0 and 1) and prints the relative
differences. Requires numpy and scipy. Run from this folder:  python rayleigh_ritz.py
"""
import csv
import os

import numpy as np
from numpy.polynomial import laguerre as Lg
from scipy.linalg import eigh


def constants(beta):
    """Oscillator constants of Paper C, Eq. (abc), and the closed form C(beta)."""
    B = np.sqrt(1 + beta**2)
    ac = np.pi/6 - np.arctan(abs(beta))/3
    chic, cac = np.sin(ac), np.cos(ac)
    rc = 1 + cac
    c_theta = 18*B*chic/rc**2
    c_rho = 36*B*chic/rc**3
    C = chic*cac**2*(1 + cac)**2*(1 + np.sqrt(cac/(1 + cac)))**2/(18*B)
    return chic, c_theta, c_rho, C


def potential(r, th, chi, beta):
    y = chi*np.cos(th)
    z = r + 1j*y
    return 48*np.real((1 + 1j*beta)*z**6)/(r*r + y*y)**5


def eta_ritz(beta, delta, nb=14, nq=90):
    chic, c_theta, c_rho, C = constants(beta)
    chi = chic + delta
    rp = 1 + np.sqrt(1 - chi**2)
    kap = 2*np.sqrt(1 - chi**2)
    eta0 = C/delta**2
    p = np.sqrt(eta0*c_rho/kap)
    q = np.sqrt(eta0*c_theta)/2
    x, wx = Lg.laggauss(nq)
    y, wy = Lg.laggauss(nq)

    def basis(t):
        eye = np.eye(nb)
        L = np.array([Lg.lagval(t, eye[i]) for i in range(nb)])
        dL = np.array([Lg.lagval(t, Lg.lagder(eye[i])) for i in range(nb)])
        return L, dL - 0.5*L          # d/dt of L(t) e^{-t/2}, with e^{-t/2} moved into the weight

    Lx, Dx = basis(x)
    Ly, Dy = basis(y)
    X, Y = np.meshgrid(x, y, indexing='ij')
    W2 = np.outer(wx, wy)
    rho = X/(2*p)
    th = np.sqrt(Y/(2*q))
    inside = th < np.pi
    sinc = np.where(inside, np.sin(th)/np.where(th > 0, th, 1), 0.0)
    jac = sinc*W2/(8*p*q)             # sin(theta) d rho d theta in terms of dx dy
    Delta = rho*(rho + kap)
    V = np.where(inside, potential(rp + rho, np.minimum(th, np.pi), chi, beta), 0.0)
    k_r = jac*Delta*(2*p)**2
    k_t = jac*8*q*Y
    k_v = jac*V
    Dm = (np.einsum('ia,jb,ka,lb,ab->ijkl', Dx, Ly, Dx, Ly, k_r)
          + np.einsum('ia,jb,ka,lb,ab->ijkl', Lx, Dy, Lx, Dy, k_t))
    Wm = np.einsum('ia,jb,ka,lb,ab->ijkl', Lx, Ly, Lx, Ly, k_v)
    n = nb*nb
    nu = eigh(-Wm.reshape(n, n), Dm.reshape(n, n), eigvals_only=True)[-1]
    return 1/nu


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    rows = []
    with open(os.path.join(here, 'results.csv'), newline='') as fh:
        for r in csv.DictReader(fh):
            if r['kind'] == 'near-threshold' and float(r['delta']) <= 0.01:
                rows.append((float(r['beta']), float(r['delta']), float(r['eta_c'])))
    worst = 0.0
    print(f"{'beta':>5} {'delta':>8} {'eta_c (FEM)':>16} {'eta_RR nb=10':>16} {'eta_RR nb=14':>16} {'rel(nb=14)':>11}")
    for beta, delta, fem in rows:
        e10 = eta_ritz(beta, delta, nb=10)
        e14 = eta_ritz(beta, delta, nb=14)
        rel = e14/fem - 1
        worst = max(worst, abs(rel))
        print(f"{beta:5.1f} {delta:8.4g} {fem:16.10g} {e10:16.10g} {e14:16.10g} {rel:+11.2e}")
    print(f"max |eta_RR/eta_FEM - 1| at nb = 14 over {len(rows)} points: {worst:.2e}")


if __name__ == '__main__':
    main()
