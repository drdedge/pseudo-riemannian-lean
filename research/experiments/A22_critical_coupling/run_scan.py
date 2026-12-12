"""Scan eta_c(chi, beta) near threshold (beta = 0, 1) and sanity points well above threshold.
Each point is computed at two resolutions (level 2/p = 4 and level 3/p = 5; the finer one is reported); the difference is
reported as the discretisation-error estimate.  Writes results.csv."""
import csv
import sys
import time

from a22_solver import chi_c, ho_constants, solve_eta_c

DELTAS = [0.2, 0.1, 0.05, 0.03, 0.02, 0.01, 0.005, 0.003, 0.002, 0.001, 0.0005, 0.0002, 0.0001]


def solve(beta, chi):
    t = time.time()
    ea, pa = solve_eta_c(chi, beta, level=2, p=4)
    eb, pb = solve_eta_c(chi, beta, level=3, p=5)
    # location of the eigenfunction maximum (diagnostic: should sit at the horizon pole)
    prof = abs(pb.profile())
    i, j = divmod(int(prof.argmax()), prof.shape[1])
    return ea, eb, pb.N, pb.fx.nodes[i], pb.ft.nodes[j], time.time() - t


def main(out="results.csv"):
    rows = []
    pts = []
    for beta in (0.0, 1.0):
        for d in DELTAS:
            pts.append((beta, chi_c(beta) + d, "near-threshold"))
    for chi in (0.6, 0.8, 0.95):
        pts.append((0.0, chi, "sanity"))
    for chi in (0.6, 0.8, 0.95):
        pts.append((1.0, chi, "sanity"))
    for beta, chi, kind in pts:
        ea, eb, N, xi_max, th_max, dt = solve(beta, chi)
        d = chi - chi_c(beta)
        C = ho_constants(beta)["C_HO"]
        row = dict(beta=beta, chi=f"{chi:.10f}", chi_c=f"{chi_c(beta):.10f}", delta=f"{d:.6g}", kind=kind,
                   eta_c=f"{eb:.10g}", eta_c_coarse=f"{ea:.10g}", rel_diff=f"{abs(ea - eb) / eb:.2e}",
                   delta2_eta_c=f"{d * d * eb:.8f}", C_HO=f"{C:.8f}", N_fine=N,
                   argmax_xi=f"{xi_max:.4g}", argmax_theta=f"{th_max:.4g}", seconds=round(dt, 1))
        rows.append(row)
        print(row, flush=True)
    with open(out, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)


if __name__ == "__main__":
    main(*sys.argv[1:])
