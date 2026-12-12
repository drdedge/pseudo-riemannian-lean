"""Fit the near-threshold scaling of eta_c from results.csv.  Writes fits.txt (and prints it).

Models (delta = chi - chi_c):
  (A) local exponent p_loc = -dlog eta_c / dlog delta between neighbouring points;
  (B) free power law  log eta_c = log C - p log delta  on windows of the smallest-delta points;
  (C) free power law with analytic correction  log eta_c = log C - p log delta + k1 delta (+ k2 delta^2);
  (D) p = 2 fixed:  delta^2 eta_c = C + C1 delta + C2 delta^2 (+ C3 delta^3);
  (E) p = 2 with a log correction:  delta^2 eta_c = C (log 1/delta)^gamma (1 + k delta),
      and  delta^2 eta_c = C + k / log(1/delta) + C1 delta;  gamma, k should vanish if no logs.
"""
import csv
import sys

import numpy as np
from scipy.optimize import curve_fit

from a22_solver import ho_constants


def load(path):
    with open(path) as fh:
        rows = [r for r in csv.DictReader(fh) if r["kind"] == "near-threshold"]
    out = {}
    for r in rows:
        out.setdefault(float(r["beta"]), []).append((float(r["delta"]), float(r["eta_c"]), float(r["rel_diff"])))
    return {b: np.array(sorted(v)) for b, v in out.items()}


def main(path="results.csv", out="fits.txt"):
    lines = []
    P = lines.append
    for beta, arr in load(path).items():
        d, e, rel = arr[:, 0], arr[:, 1], arr[:, 2]
        ho = ho_constants(beta)
        P(f"===== beta = {beta} =====")
        P(f"HO constants at chi_c: a={ho['a']:.8f} b={ho['b']:.8f} c={ho['c']:.8f} kappa'={ho['kappa']:.8f}")
        P(f"C_HO = (sqrt(kappa' c) + 2 sqrt b)^2 / a^2 = {ho['C_HO']:.8f} (finite differences), {ho['C_closed']:.10f} (closed form)")
        P("delta        eta_c              delta^2 eta_c    rel.discr.err   p_loc(to next larger delta)")
        for i in range(len(d)):
            ploc = ""
            if i + 1 < len(d):
                ploc = f"{-np.log(e[i + 1] / e[i]) / np.log(d[i + 1] / d[i]):.6f}"
            P(f"{d[i]:<12.6g} {e[i]:<18.10g} {d[i] ** 2 * e[i]:<16.10f} {rel[i]:<15.1e} {ploc}")

        # (B) free power law on windows of the smallest points
        P("-- (B) free power law on the k smallest deltas")
        for k in (3, 4, 5, 6, 8):
            if k > len(d):
                continue
            A = np.vstack([np.ones(k), -np.log(d[:k])]).T
            sol, *_ = np.linalg.lstsq(A, np.log(e[:k]), rcond=None)
            P(f"  k={k} (delta <= {d[k - 1]:.4g}):  p = {sol[1]:.5f},  C = {np.exp(sol[0]):.5f}")

        # (C) free p with analytic corrections
        P("-- (C) free p with analytic corrections, log eta = log C - p log d + k1 d (+ k2 d^2)")
        for k, nc in ((6, 1), (8, 1), (8, 2), (len(d), 2), (len(d), 3)):
            if k > len(d):
                continue
            cols = [np.ones(k), -np.log(d[:k])] + [d[:k] ** j for j in range(1, nc + 1)]
            A = np.vstack(cols).T
            sol, res, *_ = np.linalg.lstsq(A, np.log(e[:k]), rcond=None)
            r = np.log(e[:k]) - A @ sol
            P(f"  k={k:2d}, {nc} corr. terms: p = {sol[1]:.6f},  C = {np.exp(sol[0]):.6f},  max|resid| = {abs(r).max():.1e}")

        # (D) p = 2 fixed, polynomial in delta
        P("-- (D) p = 2 fixed: delta^2 eta_c = C + C1 d + C2 d^2 + ...")
        y = d ** 2 * e
        Cs = []
        for k, deg in ((5, 1), (6, 2), (8, 2), (8, 3), (len(d) - 1, 3), (len(d), 4)):
            if k > len(d):
                continue
            c = np.polyfit(d[:k], y[:k], deg)
            r = y[:k] - np.polyval(c, d[:k])
            Cs.append(c[-1])
            P(f"  k={k:2d} (delta <= {d[k - 1]:.4g}), deg {deg}: C = {c[-1]:.9f}, C1 = {c[-2]:.5f}, C2 = {(c[-3] if deg >= 2 else 0.0):.4f},"
              f" max|resid| = {abs(r).max():.1e}")
        P(f"  spread of C over fits: {min(Cs):.9f} .. {max(Cs):.9f};  C_HO = {ho['C_closed']:.9f};"
          f"  rel. deviation of median from C_HO = {(np.median(Cs) - ho['C_closed']) / ho['C_closed']:.1e}")

        # (E) log corrections
        P("-- (E) log / non-analytic correction tests (8 smallest deltas, delta <= 0.01)")
        k = min(8, len(d))
        x, yy = d[:k], y[:k]

        def m0(x, C, k1, k2):
            return C * (1 + k1 * x + k2 * x * x)

        def m1(x, C, g, k1, k2):
            return C * np.log(1 / x) ** g * (1 + k1 * x + k2 * x * x)

        def m2(x, C, kk, k1, k2):
            return C + kk / np.log(1 / x) + k1 * x + k2 * x * x

        def m3(x, C, kk, k1, k2):
            return C + k1 * x + kk * x * np.log(1 / x) + k2 * x * x

        def m4(x, C, kh, k1, k2):
            return C + kh * x ** 0.5 + k1 * x + k2 * x * x

        def m5(x, C, kh, k1, k2):
            return C + k1 * x + kh * x ** 1.5 + k2 * x * x

        for name, f, p0 in (("C (1 + k1 d + k2 d^2)              ", m0, [0.2, 1, 0]),
                            ("C log(1/d)^g (1 + k1 d + k2 d^2)   ", m1, [0.2, 0, 1, 0]),
                            ("C + k/log(1/d) + k1 d + k2 d^2     ", m2, [0.2, 0, 1, 0]),
                            ("C + k1 d + k d log(1/d) + k2 d^2   ", m3, [0.2, 0, 1, 0]),
                            ("C + k d^(1/2) + k1 d + k2 d^2      ", m4, [0.2, 0, 1, 0]),
                            ("C + k1 d + k d^(3/2) + k2 d^2      ", m5, [0.2, 0, 1, 0])):
            popt, pcov = curve_fit(f, x, yy, p0=p0, maxfev=20000)
            r = yy - f(x, *popt)
            perr = np.sqrt(np.diag(pcov))
            P(f"  {name}: params = {np.array2string(popt, precision=6)} +- {np.array2string(perr, precision=2)},"
              f" rms resid = {np.sqrt(np.mean(r ** 2)):.1e}")
        P("")
    txt = "\n".join(lines)
    print(txt)
    with open(out, "w") as fh:
        fh.write(txt + "\n")


if __name__ == "__main__":
    main(*sys.argv[1:])
