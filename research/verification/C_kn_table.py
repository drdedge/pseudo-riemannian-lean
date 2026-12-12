"""Generate Paper C, Table II (tab:kn): critical spin chi_c(q; beta) on Kerr-Newman (M = 1).

chi_c is the root in chi of the exact horizon-pole criterion, Paper C Eq. (kncrit) with equality:
    F(chi, q, beta) = q^4 + 12|beta| |A| B - 6(A^2 - B^2) = 0,
    A = r_+ - q^2 - 2 chi^2,  B = chi (2 r_+ - 1),  r_+ = 1 + sqrt(1 - chi^2 - q^2).
The exterior has a region where G + beta P < 0 iff F > 0. The root is bracketed in
(0, sqrt((1 - q^2)/2)) (Proposition 6(b)) and found by bisection at 40 digits.

Prints the table in the paper's layout and checks it against the printed six-decimal values.
Requires mpmath. Run:  python research/verification/C_kn_table.py
"""
import mpmath as mp

mp.mp.dps = 40

BETAS = ["0", "0.5", "1", "2", "5"]
QS = ["0", "0.4", "0.8", "0.9", "0.95"]
PRINTED = {  # Paper C, Table II
    "0":   ["0.500000", "0.464120", "0.310257", "0.204918", "0.076646"],
    "0.5": ["0.360729", "0.334943", "0.221466", "0.139592", "0.037251"],
    "1":   ["0.258819", "0.240347", "0.157932", "0.096967", "0.022197"],
    "2":   ["0.153935", "0.142959", "0.093522", "0.056369", "0.011798"],
    "5":   ["0.065751", "0.061065", "0.039867", "0.023829", "0.004811"],
}


def F(chi, q, beta):
    rp = 1 + mp.sqrt(1 - chi**2 - q**2)
    A = rp - q**2 - 2*chi**2
    B = chi*(2*rp - 1)
    return q**4 + 12*abs(beta)*abs(A)*B - 6*(A**2 - B**2)


def chi_c(q, beta):
    hi = mp.sqrt((1 - q**2)/2)
    return mp.findroot(lambda x: F(x, q, beta), (mp.mpf("1e-12"), hi), solver="bisect", tol=1e-35)


def main():
    bad = 0
    print("beta \\ q " + "".join(f"{q:>11}" for q in QS))
    for b in BETAS:
        vals = [chi_c(mp.mpf(q), mp.mpf(b)) for q in QS]
        print(f"{b:>8} " + "".join(f"{float(v):11.6f}" for v in vals))
        for v, s in zip(vals, PRINTED[b]):
            if f"{float(v):.6f}" != s:
                bad += 1
                print(f"   MISMATCH beta={b}: computed {float(v):.8f}, printed {s}")
    # the q = 0 column is chi_c(beta) = sin(pi/6 - arctan|beta|/3)
    col0 = max(abs(chi_c(mp.mpf(0), mp.mpf(b)) - mp.sin(mp.pi/6 - mp.atan(mp.mpf(b))/3)) for b in BETAS)
    print(f"q = 0 column vs sin(pi/6 - arctan|beta|/3): max diff {mp.nstr(col0, 3)}")
    print("RESULT:", "PASS (all 25 entries match the paper)" if bad == 0 and col0 < 1e-25 else f"FAIL ({bad} mismatches)")


if __name__ == "__main__":
    main()
