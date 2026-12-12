"""Convergence study for eta_c: h-refinement, p-refinement, radial map parameter L, mesh core size,
and truncation radius R (vs the compactified whole-exterior discretisation).
Writes convergence.csv."""
import csv
import sys
import time

from a22_solver import chi_c, solve_eta_c

CASES = [
    (0.0, 0.60),
    (0.0, 0.95),
    (0.0, chi_c(0.0) + 0.02),
    (0.0, chi_c(0.0) + 0.005),
    (1.0, chi_c(1.0) + 0.02),
    (1.0, chi_c(1.0) + 0.005),
    (0.0, chi_c(0.0) + 0.001),
    (1.0, chi_c(1.0) + 0.001),
]


def run(beta, chi, **kw):
    t = time.time()
    e, pr = solve_eta_c(chi, beta, **kw)
    return pr.N, e, time.time() - t


def main(out="convergence.csv"):
    rows = []
    for beta, chi in CASES:
        d = chi - chi_c(beta)
        d_eff = min(max(d, 1e-4), 0.3)
        tests = []
        for lev in (1, 2, 3, 4):
            tests.append(("h", dict(level=lev, p=4)))
        for p in (3, 5, 6, 7):
            tests.append(("p", dict(level=2, p=p)))
        for L in (0.25, 4.0):
            tests.append(("L", dict(level=3, p=5, L=L)))
        for f in (0.5, 2.0):
            tests.append(("core", dict(level=3, p=5, core_scale=f * d_eff)))
        for R in (20.0, 50.0, 100.0, 200.0, 400.0):
            tests.append(("R", dict(level=3, p=5, R=R)))
        tests.append(("ref", dict(level=4, p=6)))
        if beta == 0.0:
            tests.append(("full_theta", dict(level=2, p=4, half=False)))
        for kind, kw in tests:
            N, e, dt = run(beta, chi, **kw)
            row = dict(beta=beta, chi=f"{chi:.10f}", delta=f"{d:.6g}", test=kind, level=kw.get("level"),
                       p=kw.get("p"), L=kw.get("L", 1.0), core_scale=kw.get("core_scale", ""),
                       R=kw.get("R", "inf"), half_theta=kw.get("half", beta == 0.0), N=N,
                       eta_c=f"{e:.15g}", seconds=round(dt, 2), lam_Q_below="", lam_Q_above="")
            rows.append(row)
            print(row, flush=True)
        # Definition check: lowest eigenvalue of Q_eta = D + eta P w.r.t. the L^2(sin theta dr dtheta)
        # weight changes sign at eta_c (computed at a moderate resolution).
        if d >= 0.005:
            t = time.time()
            e, pr = solve_eta_c(chi, beta, level=2, p=4)
            lo, hi = pr.lowest_Q_eig(e * (1 - 1e-3)), pr.lowest_Q_eig(e * (1 + 1e-3))
            row = dict(beta=beta, chi=f"{chi:.10f}", delta=f"{d:.6g}", test="Qsign", level=2, p=4, L=1.0,
                       core_scale="", R="inf", half_theta=beta == 0.0, N=pr.N, eta_c=f"{e:.15g}",
                       seconds=round(time.time() - t, 2), lam_Q_below=f"{lo:.6e}", lam_Q_above=f"{hi:.6e}")
            rows.append(row)
            print(row, flush=True)
    with open(out, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)


if __name__ == "__main__":
    main(*sys.argv[1:])
