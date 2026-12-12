"""Kerr-Newman adaptation of the A-22 axisymmetric FEM (M = 1).
Q_eta = D + eta P, P weighted by Sigma*(Gauss-Bonnet + beta*Pontryagin).
See V_pot for the charged expression. The checkpoint covers beta = 0,
q = 0.3 and 0.6, with a positive onset spin. No RN endpoint assumption.

eta_c = inf { eta > 0 : inf_v Q_eta[v] < 0 } = inf_{P[v] < 0} D[v] / (-P[v]) = 1 / nu_max,
where nu_max is the largest eigenvalue of the symmetric-definite pencil  (-P) x = nu D x.

Discretisation
--------------
Compactified radial coordinate  xi in [0, 1):
    rho = r - r_+ = L xi^2 / (1 - xi^2).
Near xi = 0, xi ~ sqrt(rho/L) is the "2D polar radius" in which Delta v_r^2 dr ~ xi v_xi^2 dxi is
regular (horizon = zero-capacity point, natural/Neumann condition, nothing imposed).
Near xi = 1, 1 - xi ~ L/(2 r): the zero-energy 1/r tail is linear in (1 - xi), and v = 0 is imposed
at xi = 1 (r = infinity).  So the whole exterior r in (r_+, infinity) is discretised; there is no
truncation radius.  theta in [0, pi] with natural conditions at both poles.

Tensor-product continuous Lagrange finite elements of degree p (GLL nodes) on geometrically graded
meshes (graded towards xi = 0 and theta = 0, pi), Gauss quadrature with p + 4 points per element.
"""
from __future__ import annotations

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla
from numpy.polynomial import legendre as npleg


# ----------------------------------------------------------------------------- Kerr-Newman data
def horizons(chi: float, q: float = 0.0):
    s = np.sqrt(1.0 - chi * chi - q * q)
    return 1.0 + s, 1.0 - s


def V_pot(r, theta, chi, beta, q=0.0):
    """KN (M=1): V = Sigma*(G + beta P) = (48 Re[(1+i beta) z^4 (z-q^2)^2] - 8 q^4 Sigma^2)/Sigma^5,
    z = r + i chi cos(theta), Sigma = |z|^2  (E07 note, Lean kn_gaussBonnet_add_pontryagin_eq_re).
    q = 0 reduces to the A22 Kerr form 48 Re[(1+i beta) z^6]/Sigma^5."""
    z = r + 1j * chi * np.cos(theta)
    Sig = np.abs(z) ** 2
    return (48.0 * np.real((1.0 + 1j * beta) * z ** 4 * (z - q * q) ** 2) - 8.0 * q ** 4 * Sig ** 2) / Sig ** 5


def chi_c(beta: float, q: float = 0.0) -> float:
    """Onset spin: root in chi of the horizon-pole value V(r_+, theta=0 [beta>=0]) (E-08 criterion)."""
    from scipy.optimize import brentq
    th = 0.0 if beta >= 0 else np.pi

    def f(chi):
        return V_pot(horizons(chi, q)[0], th, chi, beta, q)
    hi = np.sqrt(1.0 - q * q) * (1 - 1e-12)
    grid = np.linspace(1e-9, hi, 4001)
    vals = np.array([f(x) for x in grid])
    k = int(np.argmax(vals < 0))  # first negative value: smallest onset spin
    assert vals[k] < 0 and k > 0
    return float(brentq(f, grid[k - 1], grid[k], xtol=1e-15, rtol=1e-15))


# ----------------------------------------------------------------------------- 1D FE
def gll_nodes(p):
    if p == 1:
        return np.array([-1.0, 1.0])
    c = np.zeros(p + 1)
    c[p] = 1.0
    inner = np.sort(np.real(npleg.legroots(npleg.legder(c))))
    return np.concatenate([[-1.0], inner, [1.0]])


def lagrange_eval(nodes, x):
    n = len(nodes)
    val = np.zeros((len(x), n))
    der = np.zeros((len(x), n))
    for j in range(n):
        oth = np.delete(nodes, j)
        den = np.prod(nodes[j] - oth)
        diff = x[:, None] - oth[None, :]
        val[:, j] = np.prod(diff, axis=1) / den
        d = np.zeros(len(x))
        for k in range(n - 1):
            d += np.prod(np.delete(diff, k, axis=1), axis=1)
        der[:, j] = d / den
    return val, der


class FE1D:
    """Continuous degree-p Lagrange FE on given breakpoints; quadrature data and eval matrices."""

    def __init__(self, breaks, p, nq=None, drop_right=False):
        breaks = np.asarray(breaks, float)
        nel = len(breaks) - 1
        nq = nq or (p + 4)
        gx, gw = npleg.leggauss(nq)
        ref = gll_nodes(p)
        phi, dphi = lagrange_eval(ref, gx)
        a, b = breaks[:-1], breaks[1:]
        h = b - a
        self.x = (0.5 * (a[:, None] + b[:, None]) + 0.5 * h[:, None] * gx[None, :]).ravel()
        self.w = (0.5 * h[:, None] * gw[None, :]).ravel()
        ndof = nel * p + 1
        rows, cols, vB, vD = [], [], [], []
        for e in range(nel):
            r0 = e * nq
            for i in range(nq):
                for j in range(p + 1):
                    rows.append(r0 + i)
                    cols.append(e * p + j)
                    vB.append(phi[i, j])
                    vD.append(dphi[i, j] * 2.0 / h[e])
        B = sp.csr_matrix((vB, (rows, cols)), shape=(nel * nq, ndof))
        dB = sp.csr_matrix((vD, (rows, cols)), shape=(nel * nq, ndof))
        if drop_right:
            B, dB = B[:, :-1], dB[:, :-1]
        self.B, self.dB = B.tocsr(), dB.tocsr()
        self.ndof = self.B.shape[1]
        self.nodes = np.concatenate([(0.5 * (a[e] + b[e]) + 0.5 * h[e] * ref)[: (p if e < nel - 1 else p + 1)]
                                     for e in range(nel)])


def graded_mesh(x0, x1, core, n_core, q, hmax, hmin_core=None):
    """Breakpoints on [x0, x1]: n_core uniform elements on [x0, x0+core], then geometric growth
    (ratio q) capped at hmax up to x1."""
    pts = list(np.linspace(x0, x0 + core, n_core + 1))
    h = core / n_core
    x = pts[-1]
    while x < x1 - 1e-14:
        h = min(h * q, hmax)
        x = x + h
        if x > x1 - 0.3 * h:
            x = x1
        pts.append(x)
    pts[-1] = x1
    return np.array(pts)


def theta_mesh(core, n_core, q, hmax, both_poles=True):
    half = graded_mesh(0.0, np.pi / 2, core, n_core, q, hmax)
    if both_poles:
        return np.concatenate([half, (np.pi - half[::-1])[1:]])
    # only north pole graded: continue geometric/hmax towards pi
    rest = graded_mesh(np.pi / 2, np.pi, hmax, 1, 1.0, hmax)
    return np.concatenate([half, rest[1:]])


# ----------------------------------------------------------------------------- assembly / solve
class Problem:
    def __init__(self, chi, beta, xi_breaks, th_breaks, p=4, L=1.0, nq=None, q=0.0):
        self.chi, self.beta, self.L, self.p, self.q = chi, beta, L, p, q
        rp, rm = horizons(chi, q)
        self.rp, self.rm = rp, rm
        kap = rp - rm
        fx = FE1D(xi_breaks, p, nq=nq, drop_right=True)  # v = 0 at xi = 1 (r = infinity)
        ft = FE1D(th_breaks, p, nq=nq)
        self.fx, self.ft = fx, ft
        xi, th = fx.x, ft.x
        rho = L * xi ** 2 / (1 - xi ** 2)
        J = 2 * L * xi / (1 - xi ** 2) ** 2  # d rho / d xi
        Delta = rho * (rho + kap)
        st = np.sin(th)
        Kx = (fx.dB.T @ sp.diags(fx.w * Delta / J) @ fx.dB).tocsr()
        MxJ = (fx.B.T @ sp.diags(fx.w * J) @ fx.B).tocsr()
        Mt = (ft.B.T @ sp.diags(ft.w * st) @ ft.B).tocsr()
        Kt = (ft.dB.T @ sp.diags(ft.w * st) @ ft.dB).tocsr()
        self.D = (sp.kron(Kx, Mt) + sp.kron(MxJ, Kt)).tocsc()
        self.M = sp.kron(MxJ, Mt).tocsc()  # plain L^2(sin theta dr dtheta) weight
        Vq = V_pot(rp + rho[:, None], th[None, :], chi, beta, q)
        self.Vmin = Vq.min()
        Wq = (np.outer(fx.w * J, ft.w * st) * Vq).ravel()
        Bt = sp.kron(fx.B, ft.B).tocsr()
        self.P = (Bt.T @ sp.diags(Wq) @ Bt).tocsc()
        self.N = self.D.shape[0]

    def nu_max(self, v0=None, tol=1e-12, sigma=None):
        """Largest eigenvalue of (-P) x = nu D x.

        sigma=None: ARPACK regular-inverse mode (fine when nu_max is not tiny).
        sigma>0:    shift-invert about sigma, which must exceed nu_max (then nu_max is the eigenvalue
                    nearest sigma).  The determinant parity is a heuristic check only for
                    (-P - sigma D): its number of positive eigenvalues = #{nu > sigma}, and
                    sign det = (-1)^(N - #{nu > sigma}); we require the parity to be even (= 0 expected).
        """
        if sigma is None:
            Dlu = spla.splu(self.D)
            Minv = spla.LinearOperator(self.D.shape, matvec=Dlu.solve, dtype=float)
            vals, vecs = spla.eigsh(-self.P, k=1, M=self.D, Minv=Minv, which="LA", v0=v0, tol=tol,
                                    maxiter=20000)
            self.nu_others = None
            return vals[0], vecs[:, 0]
        while True:
            A = (-self.P - sigma * self.D).tocsc()
            lu = spla.splu(A)
            OP = spla.LinearOperator(A.shape, matvec=lu.solve, dtype=float)
            vals, vecs = spla.eigsh(-self.P, k=3, M=self.D, sigma=sigma, which="LM", OPinv=OP,
                                    v0=v0, tol=tol)
            i = int(np.argmax(vals))
            if vals[i] >= sigma:
                sigma = 2.0 * vals[i]
                continue
            n_above_parity = _det_sign_parity(lu, A.shape[0])
            if n_above_parity != 0:
                sigma *= 2.0
                continue
            self.nu_others = np.sort(vals)[::-1][1:]
            self.sigma_used = sigma
            return vals[i], vecs[:, i]

    def eta_c(self, **kw):
        nu, x = self.nu_max(**kw)
        self.vec = x
        return 1.0 / nu if nu > 0 else np.inf

    def lowest_Q_eig(self, eta):
        """Lowest eigenvalue of D + eta P relative to the L^2 weight M (sanity check of the sign)."""
        A = (self.D + eta * self.P).tocsc()
        sigma = 2.0 * eta * self.Vmin - 1.0  # below the spectrum
        vals = spla.eigsh(A, k=1, M=self.M, sigma=sigma, which="LM", return_eigenvectors=False)
        return vals[0]

    def profile(self, x=None):
        """Nodal values of eigenvector reshaped (n_xi, n_theta)."""
        x = self.vec if x is None else x
        return x.reshape(self.fx.ndof, self.ft.ndof)


def _perm_parity(perm):
    perm = np.asarray(perm)
    seen = np.zeros(len(perm), bool)
    parity = 0
    for s in range(len(perm)):
        if seen[s]:
            continue
        j, n = s, 0
        while not seen[j]:
            seen[j] = True
            j = perm[j]
            n += 1
        parity ^= (n - 1) & 1
    return parity


def _det_sign_parity(lu, N):
    """For symmetric A = -P - sigma D with SuperLU factors A = Pr^T L U Pc^T (L unit diagonal):
    returns parity of #{positive eigenvalues of A} = #{nu > sigma}."""
    neg_u = int(np.sum(lu.U.diagonal() < 0))
    sign_parity = (neg_u + _perm_parity(lu.perm_r) + _perm_parity(lu.perm_c)) & 1  # 1 => det < 0
    n_neg_parity = sign_parity  # det sign = (-1)^(#negative eigenvalues)
    return (N - n_neg_parity) & 1


# ----------------------------------------------------------------------------- shift guess
def shift_scale(beta, q, h=1e-5):
    """SOLVER SHIFT ONLY (not a claimed result): local finite-difference constants at the horizon pole
    giving a rough guess Cg = (sqrt(kappa c) + 2 sqrt b)^2 / a^2 used to choose the shift-invert sigma.
    The parity diagnostic can miss an even number of higher modes. See checkpoint_fem.py."""
    xc = chi_c(beta, q)

    def Vh(chi, rho, th):
        return V_pot(horizons(chi, q)[0] + rho, th, chi, beta, q)

    a = -(Vh(xc + h, 0, 0) - Vh(xc - h, 0, 0)) / (2 * h)
    c = 2 * (Vh(xc, h, 0) - Vh(xc, 0, 0)) / h - (Vh(xc, 2 * h, 0) - Vh(xc, 0, 0)) / (2 * h)
    hh = 1e-3
    b = (Vh(xc, 0, hh) + Vh(xc, 0, -hh) - 2 * Vh(xc, 0, 0)) / (2 * hh ** 2)
    rp, rm = horizons(xc, q)
    return dict(a=a, b=b, c=c, kappa=rp - rm, Cguess=(np.sqrt((rp - rm) * c) + 2 * np.sqrt(b)) ** 2 / a ** 2)


# ----------------------------------------------------------------------------- default meshes
def default_problem(chi, beta, level=1, p=4, L=1.0, core_scale=None, R=None, half=None, q=0.0):
    """Build a Problem with meshes adapted to the cap size.
    delta = chi - chi_c sets the cap scale: rho ~ delta, theta ~ delta^(1/2) (so xi ~ (delta/L)^(1/2)).
    level scales the number of elements (h-refinement).
    R: if given, truncate at r = R with v(R) = 0 (domain-size test); default None = whole exterior."""
    d = chi - chi_c(beta, q)
    d_eff = min(max(d, 1e-4), 0.3) if core_scale is None else core_scale
    th_core = min(4.0 * np.sqrt(d_eff), 0.8)
    xi_core = min(np.sqrt(8.0 * d_eff / L), 0.6)
    n_core = 6 * level
    gq = 1.0 + 0.35 / level
    xi_end = 1.0
    if R is not None:
        rho_R = R - horizons(chi, q)[0]
        xi_end = np.sqrt(rho_R / (rho_R + L))
    xi_b = graded_mesh(0.0, xi_end, min(xi_core, 0.6 * xi_end), n_core, gq, 0.08 / level)
    if half is None:
        half = beta == 0.0
    if half:
        # beta = 0: the problem is symmetric under theta -> pi - theta; the extremal (positive) eigenfunction
        # is even, so solve on [0, pi/2] with the natural (Neumann) condition at the equator.  This also
        # removes the (exponentially near) degeneracy of the two polar caps.
        th_b = graded_mesh(0.0, np.pi / 2, th_core, n_core, gq, 0.12 / level)
    else:
        th_b = theta_mesh(th_core, n_core, gq, 0.12 / level, both_poles=True)
    return Problem(chi, beta, xi_b, th_b, p=p, L=L, q=q)


def solve_eta_c(chi, beta, level=2, p=4, q=0.0, **kw):
    """eta_c with automatic choice of eigen-solver: shift-invert about sigma = 2 delta^2 / C_HO
    (intended to exceed nu_max, with parity diagnostic) near threshold,
    ARPACK regular mode otherwise.  Returns (eta_c, problem)."""
    pr = default_problem(chi, beta, level=level, p=p, q=q, **kw)
    d = chi - chi_c(beta, q)
    if d <= 0.05:
        sigma = 2.0 * d * d / shift_scale(beta, q)["Cguess"]
        e = pr.eta_c(sigma=sigma)
    else:
        e = pr.eta_c()
    return e, pr
