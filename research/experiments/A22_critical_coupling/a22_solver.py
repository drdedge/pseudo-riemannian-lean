"""A-22 numerics: critical coupling eta_c(chi, beta) for the axisymmetric (m = 0) form on Kerr.

Form (spin-induced sign; tachyonic where I_beta < 0):
    Q_eta[v] = D[v] + eta * P[v],
    D[v] = int int (Delta v_r^2 + v_theta^2) sin(theta) dtheta dr,
    P[v] = int int Sigma I_beta v^2 sin(theta) dtheta dr,
    I_beta = 48 Re[(1 + i beta)(r + i chi cos theta)^6] / Sigma^6.
(The task statement writes "- eta P"; with eta > 0 that would make I_beta > 0 tachyonic,
contradicting "tachyonic where I_beta < 0" and the threshold chi_c(beta).  We use "+ eta P",
i.e. mu^2_eff = eta I_beta, which reproduces the threshold.  See README.)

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


# ----------------------------------------------------------------------------- Kerr data
def chi_c(beta: float) -> float:
    return float(np.sin(np.pi / 6 - np.arctan(abs(beta)) / 3))


def horizons(chi: float):
    s = np.sqrt(1.0 - chi * chi)
    return 1.0 + s, 1.0 - s


def V_pot(r, theta, chi, beta):
    """V = Sigma * I_beta = 48 Re[(1 + i beta) z^6] / Sigma^5 = 48 Re[(1 + i beta) z / conj(z)^5]."""
    z = r + 1j * chi * np.cos(theta)
    return 48.0 * np.real((1.0 + 1j * beta) * z / np.conj(z) ** 5)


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
    def __init__(self, chi, beta, xi_breaks, th_breaks, p=4, L=1.0, nq=None):
        self.chi, self.beta, self.L, self.p = chi, beta, L, p
        rp, rm = horizons(chi)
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
        Vq = V_pot(rp + rho[:, None], th[None, :], chi, beta)
        self.Vmin = Vq.min()
        Wq = (np.outer(fx.w * J, ft.w * st) * Vq).ravel()
        Bt = sp.kron(fx.B, ft.B).tocsr()
        self.P = (Bt.T @ sp.diags(Wq) @ Bt).tocsc()
        self.N = self.D.shape[0]

    def nu_max(self, v0=None, tol=1e-12, sigma=None):
        """Largest eigenvalue of (-P) x = nu D x.

        sigma=None: ARPACK regular-inverse mode (fine when nu_max is not tiny).
        sigma>0:    shift-invert about sigma, which must exceed nu_max (then nu_max is the eigenvalue
                    nearest sigma).  The claim nu_max < sigma is checked via the determinant sign of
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


# ----------------------------------------------------------------------------- harmonic-oscillator constant
def ho_constants(beta, h=1e-5):
    """Near-threshold constants at chi = chi_c(beta), north horizon pole (sign beta >= 0):
    V(rho, theta; chi) ~ -a (chi - chi_c) + b theta^2 + c rho.
    Returns a, b, c, kappa' = r_+ - r_-, and C_HO = (sqrt(kappa' c) + 2 sqrt b)^2 / a^2,
    the predicted lim (chi - chi_c)^2 eta_c from the 4D harmonic-oscillator model."""
    xc = chi_c(beta)

    def Vh(chi, rho, th):
        return V_pot(horizons(chi)[0] + rho, th, chi, beta)

    a = -(Vh(xc + h, 0, 0) - Vh(xc - h, 0, 0)) / (2 * h)
    c = (Vh(xc, h, 0) - Vh(xc, 0, 0)) / h  # one-sided (rho >= 0); refine with Richardson
    c2 = (Vh(xc, 2 * h, 0) - Vh(xc, 0, 0)) / (2 * h)
    c = 2 * c - c2
    hh = 1e-3
    b = (Vh(xc, 0, hh) + Vh(xc, 0, -hh) - 2 * Vh(xc, 0, 0)) / (2 * hh ** 2)
    rp, rm = horizons(xc)
    kap = rp - rm
    C = (np.sqrt(kap * c) + 2 * np.sqrt(b)) ** 2 / a ** 2
    return dict(a=a, b=b, c=c, kappa=kap, C_HO=C, V0=Vh(xc, 0, 0), C_closed=C_closed(beta))


def C_closed(beta):
    """Closed form of C_HO.  With alpha_c = pi/6 - arctan|beta|/3, chi_c = sin alpha_c,
    r_+ = 1 + cos alpha_c, K = 72 sqrt(1+beta^2)/r_+^2:
        a = K/(2 cos alpha_c),  b = K chi_c/4,  c = K chi_c/(2 r_+),  kappa' = 2 cos alpha_c,
        C = sin(a_c) cos^2(a_c) (1 + cos a_c)^2 [1 + sqrt(cos a_c/(1 + cos a_c))]^2 / (18 sqrt(1 + beta^2))."""
    al = np.pi / 6 - np.arctan(abs(beta)) / 3
    ca = np.cos(al)
    return np.sin(al) * ca ** 2 * (1 + ca) ** 2 * (1 + np.sqrt(ca / (1 + ca))) ** 2 / (18 * np.sqrt(1 + beta ** 2))


# ----------------------------------------------------------------------------- default meshes
def default_problem(chi, beta, level=1, p=4, L=1.0, core_scale=None, R=None, half=None):
    """Build a Problem with meshes adapted to the cap size.
    delta = chi - chi_c sets the cap scale: rho ~ delta, theta ~ delta^(1/2) (so xi ~ (delta/L)^(1/2)).
    level scales the number of elements (h-refinement).
    R: if given, truncate at r = R with v(R) = 0 (domain-size test); default None = whole exterior."""
    d = chi - chi_c(beta)
    d_eff = min(max(d, 1e-4), 0.3) if core_scale is None else core_scale
    th_core = min(4.0 * np.sqrt(d_eff), 0.8)
    xi_core = min(np.sqrt(8.0 * d_eff / L), 0.6)
    n_core = 6 * level
    q = 1.0 + 0.35 / level
    xi_end = 1.0
    if R is not None:
        rho_R = R - horizons(chi)[0]
        xi_end = np.sqrt(rho_R / (rho_R + L))
    xi_b = graded_mesh(0.0, xi_end, min(xi_core, 0.6 * xi_end), n_core, q, 0.08 / level)
    if half is None:
        half = beta == 0.0
    if half:
        # beta = 0: the problem is symmetric under theta -> pi - theta; the extremal (positive) eigenfunction
        # is even, so solve on [0, pi/2] with the natural (Neumann) condition at the equator.  This also
        # removes the (exponentially near) degeneracy of the two polar caps.
        th_b = graded_mesh(0.0, np.pi / 2, th_core, n_core, q, 0.12 / level)
    else:
        th_b = theta_mesh(th_core, n_core, q, 0.12 / level, both_poles=True)
    return Problem(chi, beta, xi_b, th_b, p=p, L=L)


def solve_eta_c(chi, beta, level=2, p=4, **kw):
    """eta_c with automatic choice of eigen-solver: shift-invert about sigma = 2 delta^2 / C_HO
    (> nu_max with a large margin, checked by the determinant-parity test) near threshold,
    ARPACK regular mode otherwise.  Returns (eta_c, problem)."""
    pr = default_problem(chi, beta, level=level, p=p, **kw)
    d = chi - chi_c(beta)
    if d <= 0.05:
        sigma = 2.0 * d * d / ho_constants(beta)["C_HO"]
        e = pr.eta_c(sigma=sigma)
    else:
        e = pr.eta_c()
    return e, pr
