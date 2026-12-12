"""Fixed-charge finite-element calculation. Run python -I research/programmes/P1/checkpoint_fem.py.

Uses the A22 adaptation kn_solver.py. Prints CSV on stdout. No files overwritten.
"""
import os
import site
import sys
from pathlib import Path

for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
site.addsitedir(site.getusersitepackages())
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mpmath as mp
import numpy as np
from scipy.sparse.linalg import splu
from kn_solver import chi_c, default_problem


def zhang_jiang(q, seed):
    # arXiv:2211.03650 (2.6), (3.12), (3.16)-(3.24), (3.30), M=1.
    # Keep q fixed but differentiate r_+(a,q) in (3.18)-(3.19).
    with mp.workdps(45):
        q = mp.mpf(str(q))
        def rp(a):
            return 1 + mp.sqrt(1 - q*q - a*a)

        def V(r, a):
            z = r + 1j*a
            S = r*r + a*a
            return (48*mp.re(z**4*(z-q*q)**2) - 8*q**4*S**2)/S**5

        a = mp.findroot(lambda t: V(rp(t), t), seed)
        r = rp(a)
        c = mp.diff(lambda t: V(t, a), r)
        b = -mp.diff(lambda t: V(rp(t), t), a)
        assert abs(float(a) - seed) < 1e-13 and b > 0 and c > 0
        w1 = 2*(r-1)/r
        w2 = c/(2*mp.pi*r)
        w3 = a*b/(2*mp.pi*r*r)
        return float(a*a*w1*w2/(r*r*w3*w3))


def estimate(q, a, d, level):
    problem = default_problem(a+d, 0., level=level, p=4, q=q)
    # All shifts chosen independently of the sought limiting constant.
    start = np.random.default_rng(20261212).standard_normal(problem.N)
    nu, v = problem.nu_max(sigma=16*d*d, v0=start)
    # Numerically bracket the largest generalized eigenvalue. The vector gives
    # a lower bound via its Rayleigh quotient. Check positive definiteness just
    # above it using symmetric ordering and unpivoted elimination on D*upper+P.
    # This avoids relying solely on the parity of the determinant.
    rq = -float(v @ (problem.P @ v)) / float(v @ (problem.D @ v))
    assert rq > 0 and abs(rq / nu - 1) < 1e-8
    upper = rq * (1 + 1e-7)
    lu = splu((problem.D*upper + problem.P).tocsc(), permc_spec="MMD_AT_PLUS_A",
              diag_pivot_thresh=0., options={"SymmetricMode": True, "Equil": False})
    assert np.array_equal(lu.perm_r, lu.perm_c) and np.all(lu.U.diagonal() > 0)
    return d*d/nu


if __name__ == "__main__":
    assert abs(zhang_jiang(0., 0.5)-0.21153723068932) < 1e-13
    ds = np.array([.005, .003, .002, .001, .0005, .0002, .0001])
    print("q,chi_c,ZJ330,level,delta,delta2_eta,fit4_quad,fit6_cubic,fit7_quartic")
    for q in (0.3, 0.6):
        a = chi_c(0., q)
        zj = zhang_jiang(q, a)
        for level in (1, 2):
            values = [estimate(q, a, d, level) for d in ds]
            fits = [float(np.polynomial.Polynomial.fit(ds[-n:], values[-n:], deg)(0))
                    for n, deg in ((4, 2), (6, 3), (7, 4))]
            for d, v in zip(ds, values):
                print(q, a, zj, level, d, v, *fits, sep=",", flush=True)
