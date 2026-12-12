"""Extra FEM checks. Run python -I -B research/programmes/P1/mixed_fem.py > NEW.csv.
Use the existing KN solver on both hemispheres for nonzero mixing.
"""
import os
import site
import sys
from pathlib import Path

for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
site.addsitedir(site.getusersitepackages())
sys.path.insert(0, str(Path(__file__).resolve().parent))
import numpy as np
from scipy.sparse.linalg import splu
from kn_solver import chi_c, default_problem, Problem, graded_mesh


def solve(pr, shift):
    start = np.random.default_rng(20261212).standard_normal(pr.N)
    nu, v = pr.nu_max(sigma=shift, v0=start)
    rq = -float(v @ (pr.P @ v)) / float(v @ (pr.D @ v))
    assert rq > 0 and abs(rq/nu - 1) < 1e-8
    lu = splu((pr.D*(rq*(1+1e-7)) + pr.P).tocsc(), permc_spec="MMD_AT_PLUS_A",
              diag_pivot_thresh=0., options={"SymmetricMode": True, "Equil": False})
    assert np.array_equal(lu.perm_r, lu.perm_c) and np.all(lu.U.diagonal() > 0)
    return 1/nu


def run():
    print("path,q,beta,chi,increment,level,eta,scaled", flush=True)
    for q, beta in ((.6, 1.), (.9, .2)):
        t = chi_c(beta, q)
        for level in (1, 2):
            for d in (.003, .002, .001, .0005, .0002, .0001):
                pr = default_problem(t+d, beta, level=level, p=4, q=q, half=False)
                eta = solve(pr, 60*d*d)
                print("spin", q, beta, t+d, d, level, eta, d*d*eta, sep=",", flush=True)
    q0 = np.sqrt(18+2*np.sqrt(6))/5
    for level in (1, 2):
        for e in (.001, .0005, .0002, .0001, .00005, .00002):
            q = q0*(1+e)
            xi = graded_mesh(0., 1., np.sqrt(10*e), 8*level, 1+.35/level, .08/level)
            pr = Problem(0., 0., xi, np.linspace(0., np.pi/2, 3), p=5, q=q)
            eta = solve(pr, 800*e*e)
            print("RN", q, 0, 0, e, level, eta, e*e*eta, sep=",", flush=True)


if __name__ == "__main__":
    run()
