#!/usr/bin/env python3
"""
Independent SymPy cross-check of all Phase 2 exact solutions, Phase 5 4D
Chern-Gauss-Bonnet / Myers boundary term formulas, WP1-WP9 cosmological
lapse / minisuperspace / matter / Gauss-Bonnet / scalar-tensor / Bianchi IX
identities, and Issue #17 Schwarzschild-de Sitter & Kerr formulas against
MTW / Wald conventions.

Conventions (matching PseudoRiemannian Lean 4 library):
  Gamma^rho_{mu nu} = 1/2 g^{rho sigma} (d_mu g_{nu sigma} + d_nu g_{mu sigma} - d_sigma g_{mu nu})
  R^rho_{sigma mu nu} = d_mu Gamma^rho_{nu sigma} - d_nu Gamma^rho_{mu sigma}
                        + Gamma^rho_{mu lam} Gamma^lam_{nu sigma}
                        - Gamma^rho_{nu lam} Gamma^lam_{mu sigma}
  R_{sigma nu} = R^rho_{sigma rho nu}
  R = g^{sigma nu} R_{sigma nu}
  G_{mu nu} = R_{mu nu} - 1/2 R g_{mu nu}
  K = R^{alpha beta mu nu} R_{alpha beta mu nu}
  G_GB = K - 4 R_{mu nu} R^{mu nu} + R^2
"""

from itertools import combinations

import sympy as sp


def compute_curvature(coords, g):
    n = len(coords)
    g_inv = g.inv()

    # Christoffel symbols Gamma[rho][mu][nu]
    Gamma = [[[sp.Integer(0) for _ in range(n)] for _ in range(n)] for _ in range(n)]
    for rho in range(n):
        for mu in range(n):
            for nu in range(n):
                val = sp.Integer(0)
                for sig in range(n):
                    if g_inv[rho, sig] != 0:
                        val += g_inv[rho, sig] * (
                            sp.diff(g[nu, sig], coords[mu])
                            + sp.diff(g[mu, sig], coords[nu])
                            - sp.diff(g[mu, nu], coords[sig])
                        )
                Gamma[rho][mu][nu] = sp.simplify(sp.Rational(1, 2) * val)

    # Riemann R^rho_{sigma mu nu}
    Riem = [[[[sp.Integer(0) for _ in range(n)] for _ in range(n)] for _ in range(n)] for _ in range(n)]
    for rho in range(n):
        for sig in range(n):
            for mu in range(n):
                for nu in range(n):
                    val = sp.diff(Gamma[rho][nu][sig], coords[mu]) - sp.diff(Gamma[rho][mu][sig], coords[nu])
                    for lam in range(n):
                        val += Gamma[rho][mu][lam] * Gamma[lam][nu][sig] - Gamma[rho][nu][lam] * Gamma[lam][mu][sig]
                    Riem[rho][sig][mu][nu] = sp.simplify(val)

    # Ricci R_{sig nu} = sum_rho R^rho_{sig rho nu}
    Ric = sp.zeros(n, n)
    for sig in range(n):
        for nu in range(n):
            Ric[sig, nu] = sp.simplify(sum(Riem[rho][sig][rho][nu] for rho in range(n)))

    # Scalar curvature
    R_scalar = sp.simplify(sum(g_inv[i, j] * Ric[i, j] for i in range(n) for j in range(n)))

    # Einstein tensor
    G = sp.simplify(Ric - sp.Rational(1, 2) * R_scalar * g)

    # Ricci norm R_{mu nu} R^{mu nu}: always the full contraction. A diagonal metric can have
    # off-diagonal Ricci components (e.g. g = exp(2(x+y)) I_4), so no diagonal shortcut here.
    RicSq = sp.simplify((g_inv * Ric * g_inv * Ric).trace())

    # Kretschmann K (diagonal shortcut is valid for K when g is diagonal, else full)
    is_diag = all(g[i, j] == 0 for i in range(n) for j in range(n) if i != j)
    if is_diag:
        K = sp.simplify(
            sum(
                g[rho, rho] * g_inv[sig, sig] * g_inv[mu, mu] * g_inv[nu, nu] * Riem[rho][sig][mu][nu] ** 2
                for rho in range(n)
                for sig in range(n)
                for mu in range(n)
                for nu in range(n)
                if Riem[rho][sig][mu][nu] != 0
            )
        )
    else:
        # Fully lowered R_{a b c d} = sum_rho g_{a rho} R^rho_{b c d}
        R_down = [
            [
                [
                    [
                        sp.simplify(sum(g[a, rho] * Riem[rho][b][c][d] for rho in range(n) if g[a, rho] != 0 and Riem[rho][b][c][d] != 0))
                        for d in range(n)
                    ]
                    for c in range(n)
                ]
                for b in range(n)
            ]
            for a in range(n)
        ]
        # Fully raised R^{a b c d} = sum_{sig,mu,nu} g^{b sig} g^{c mu} g^{d nu} R^a_{sig mu nu}
        R_up = [
            [
                [
                    [
                        sp.simplify(
                            sum(
                                g_inv[b, sig] * g_inv[c, mu] * g_inv[d, nu] * Riem[a][sig][mu][nu]
                                for sig in range(n)
                                if g_inv[b, sig] != 0
                                for mu in range(n)
                                if g_inv[c, mu] != 0
                                for nu in range(n)
                                if g_inv[d, nu] != 0 and Riem[a][sig][mu][nu] != 0
                            )
                        )
                        for d in range(n)
                    ]
                    for c in range(n)
                ]
                for b in range(n)
            ]
            for a in range(n)
        ]
        K = sp.simplify(
            sum(
                R_down[a][b][c][d] * R_up[a][b][c][d]
                for a in range(n)
                for b in range(n)
                for c in range(n)
                for d in range(n)
                if R_down[a][b][c][d] != 0 and R_up[a][b][c][d] != 0
            )
        )

    GB =sp.simplify(K - 4 * RicSq + R_scalar ** 2)
    return Gamma, Riem, Ric, R_scalar, G, K, GB


def check_eq(label, actual, expected):
    diff = sp.simplify(actual - expected)
    ok = (diff == sp.zeros(*diff.shape)) if isinstance(diff, sp.MatrixBase) else (diff == 0)
    assert ok, f"MISMATCH in {label}: got {actual}, expected {expected}, diff={diff}"
    print(f"  [OK] {label}")


def curvature_on_pairs_at(coords, g, point, pairs):
    """Lowered coordinate Riemann tensor at an exact point, using the metric's 2-jet."""
    # Differentiate before substitution. This avoids a symbolic inverse of the Kerr
    # metric and does not use the frame connection or the proposed curvature table.
    idx = range(len(coords))
    inv = g.subs(point).inv()
    dg = [g.diff(x) for x in coords]
    ddg = [[v.diff(x).subs(point) for x in coords] for v in dg]
    dg = [v.subs(point) for v in dg]

    def gamma(i, j):
        return sp.Matrix([(dg[i][p, j] + dg[j][p, i] - dg[p][i, j]) / 2 for p in idx])

    def riemann(a, b, c, d):
        linear = (ddg[b][c][a, d] + ddg[a][d][b, c] - ddg[b][d][a, c] - ddg[a][c][b, d]) / 2
        return linear + gamma(a, d).dot(inv * gamma(b, c)) - gamma(a, c).dot(inv * gamma(b, d))

    return sp.Matrix([[riemann(a, b, c, d) for c, d in pairs] for a, b in pairs])


def main():
    t, r, th, ph, x, y, z = sp.symbols("t r theta phi x y z", real=True)
    M, Q, H, L, k = sp.symbols("M Q H L k", real=True)

    print("1. de Sitter (flat slicing):")
    g_dS = sp.diag(-1, sp.exp(2 * H * t), sp.exp(2 * H * t), sp.exp(2 * H * t))
    _, _, Ric, R, G, K, GB = compute_curvature([t, x, y, z], g_dS)
    check_eq("dS Ric = 3 H^2 g", Ric, 3 * H ** 2 * g_dS)
    check_eq("dS R = 12 H^2", R, 12 * H ** 2)
    check_eq("dS G + 3 H^2 g = 0", G + 3 * H ** 2 * g_dS, sp.zeros(4, 4))
    check_eq("dS K = 24 H^4", K, 24 * H ** 4)
    check_eq("dS GB = 24 H^4", GB, 24 * H ** 4)
    # Check Lorentzian Myers boundary term: 8 sqrt|h| (det K - Ghat_{ab} K^{ab}) = 8 e^{3Ht} H^3
    myers_dS = 8 * sp.exp(3 * H * t) * (H ** 3 - 0)
    check_eq("dS d/dt(myers) = sqrt|g| * GB", sp.diff(myers_dS, t), sp.exp(3 * H * t) * GB)

    print("2. anti-de Sitter (Poincare patch):")
    g_AdS = sp.diag(-(L / z) ** 2, (L / z) ** 2, (L / z) ** 2, (L / z) ** 2)
    _, _, Ric, R, G, K, _ = compute_curvature([t, x, y, z], g_AdS)
    check_eq("AdS Ric = -3/L^2 g", Ric, -(3 / L ** 2) * g_AdS)
    check_eq("AdS R = -12/L^2", R, -12 / L ** 2)
    check_eq("AdS G - 3/L^2 g = 0", G - (3 / L ** 2) * g_AdS, sp.zeros(4, 4))
    check_eq("AdS K = 24/L^4", K, 24 / L ** 4)

    print("3. FLRW (curvature k):")
    a = sp.Function("a")(t)
    ap, app = sp.diff(a, t), sp.diff(a, t, 2)
    g_FLRW = sp.diag(-1, a ** 2 / (1 - k * r ** 2), a ** 2 * r ** 2, a ** 2 * r ** 2 * sp.sin(th) ** 2)
    _, _, Ric, R, G, K, GB_FLRW = compute_curvature([t, r, th, ph], g_FLRW)
    check_eq("FLRW R_00", Ric[0, 0], -3 * app / a)
    check_eq("FLRW R", R, 6 * (app / a + ap ** 2 / a ** 2 + k / a ** 2))
    check_eq("FLRW G_00", G[0, 0], 3 * (ap ** 2 + k) / a ** 2)
    check_eq("FLRW G_11/g_11", G[1, 1] / g_FLRW[1, 1], -(2 * app / a + (ap ** 2 + k) / a ** 2))
    check_eq("FLRW K", K, 12 * ((app / a) ** 2 + ((ap ** 2 + k) / a ** 2) ** 2))

    print("4. Schwarzschild:")
    f_S = 1 - 2 * M / r
    g_S = sp.diag(-f_S, 1 / f_S, r ** 2, r ** 2 * sp.sin(th) ** 2)
    _, _, Ric, R, G, K, GB = compute_curvature([t, r, th, ph], g_S)
    check_eq("Schwarzschild Ric = 0", Ric, sp.zeros(4, 4))
    check_eq("Schwarzschild R = 0", R, 0)
    check_eq("Schwarzschild G = 0", G, sp.zeros(4, 4))
    check_eq("Schwarzschild K = 48 M^2 / r^6", K, 48 * M ** 2 / r ** 6)
    check_eq("Schwarzschild GB = 48 M^2 / r^6", GB, 48 * M ** 2 / r ** 6)

    print("5. Reissner-Nordstrom:")
    f_RN = 1 - 2 * M / r + Q ** 2 / r ** 2
    g_RN = sp.diag(-f_RN, 1 / f_RN, r ** 2, r ** 2 * sp.sin(th) ** 2)
    _, _, Ric, R, G, K, GB_RN = compute_curvature([t, r, th, ph], g_RN)
    check_eq("RN R_00 = f Q^2 / r^4", Ric[0, 0], f_RN * Q ** 2 / r ** 4)
    check_eq("RN R_11 = -Q^2 / (f r^4)", Ric[1, 1], -Q ** 2 / (f_RN * r ** 4))
    check_eq("RN R_22 = Q^2 / r^2", Ric[2, 2], Q ** 2 / r ** 2)
    check_eq("RN R = 0", R, 0)
    check_eq("RN G = Ric", G, Ric)
    check_eq("RN K", K, 48 * M ** 2 / r ** 6 - 96 * M * Q ** 2 / r ** 7 + 56 * Q ** 4 / r ** 8)

    print("6. Kasner (p1=-1/3, p2=2/3, p3=2/3):")
    p1, p2, p3 = sp.Rational(-1, 3), sp.Rational(2, 3), sp.Rational(2, 3)
    t_pos = sp.Symbol("t_pos", positive=True)
    g_Kas = sp.diag(-1, t_pos ** (2 * p1), t_pos ** (2 * p2), t_pos ** (2 * p3))
    _, _, Ric, R, G, K, _ = compute_curvature([t_pos, x, y, z], g_Kas)
    check_eq("Kasner Ric = 0", Ric, sp.zeros(4, 4))
    check_eq("Kasner G = 0", G, sp.zeros(4, 4))
    check_eq("Kasner K = -16 p1 p2 p3 / t^4", K, -16 * p1 * p2 * p3 / t_pos ** 4)

    print("7. Kantowski-Sachs:")
    A = sp.Function("A")(t)
    B = sp.Function("B")(t)
    Ap, App = sp.diff(A, t), sp.diff(A, t, 2)
    Bp, Bpp = sp.diff(B, t), sp.diff(B, t, 2)
    g_KS = sp.diag(-1, A ** 2, B ** 2, B ** 2 * sp.sin(th) ** 2)
    _, _, Ric, R, G, K, GB_KS = compute_curvature([t, r, th, ph], g_KS)
    check_eq("KS R", R, 2 * App / A + 4 * Bpp / B + 4 * Ap * Bp / (A * B) + 2 * (1 + Bp ** 2) / B ** 2)
    check_eq("KS G_00", G[0, 0], 2 * Ap * Bp / (A * B) + (1 + Bp ** 2) / B ** 2)
    check_eq(
        "KS K",
        K,
        4 * ((App / A) ** 2 + 2 * (Bpp / B) ** 2 + 2 * (Ap * Bp / (A * B)) ** 2 + ((1 + Bp ** 2) / B ** 2) ** 2),
    )

    print("8. WP1 Lapse Cosmologies (FLRW, KS, Bianchi I with lapse N(t)):")
    N = sp.Function("N")(t)
    Np = sp.diff(N, t)
    # 8a. FLRW with lapse N(t)
    g_FLRW_N = sp.diag(-N ** 2, a ** 2 / (1 - k * r ** 2), a ** 2 * r ** 2, a ** 2 * r ** 2 * sp.sin(th) ** 2)
    _, _, Ric_FN, R_FN, G_FN, _, GB_FN = compute_curvature([t, r, th, ph], g_FLRW_N)
    check_eq(
        "FLRW(N) N a^3 R = 6 d/dt(a^2 a'/N) - 6 a a'^2/N + 6 k N a",
        N * a ** 3 * R_FN,
        6 * sp.diff(a ** 2 * ap / N, t) - 6 * a * ap ** 2 / N + 6 * k * N * a,
    )
    check_eq("FLRW(N) G_00 = 3 (a'^2/a^2 + k N^2/a^2)", G_FN[0, 0], 3 * (ap ** 2 / a ** 2 + k * N ** 2 / a ** 2))

    # 8b. Kantowski-Sachs with lapse N(t)
    g_KS_N = sp.diag(-N ** 2, A ** 2, B ** 2, B ** 2 * sp.sin(th) ** 2)
    _, _, _, R_KSN, G_KSN, _, _ = compute_curvature([t, r, th, ph], g_KS_N)
    check_eq(
        "KS(N) N A B^2 R = 2 d/dt((A' B^2 + 2 A B B')/N) - 2 (2 A' B B' + A B'^2)/N + 2 N A",
        N * A * B ** 2 * R_KSN,
        2 * sp.diff((Ap * B ** 2 + 2 * A * B * Bp) / N, t) - 2 * (2 * Ap * B * Bp + A * Bp ** 2) / N + 2 * N * A,
    )
    check_eq("KS(N) G_00", G_KSN[0, 0], 2 * Ap * Bp / (A * B) + Bp ** 2 / B ** 2 + N ** 2 / B ** 2)

    # 8c. Bianchi I with lapse N(t)
    a1, a2, a3 = sp.Function("a1")(t), sp.Function("a2")(t), sp.Function("a3")(t)
    a1p, a2p, a3p = sp.diff(a1, t), sp.diff(a2, t), sp.diff(a3, t)
    g_BI_N = sp.diag(-N ** 2, a1 ** 2, a2 ** 2, a3 ** 2)
    _, _, _, R_BIN, G_BIN, _, _ = compute_curvature([t, x, y, z], g_BI_N)
    V_BI = a1 * a2 * a3
    check_eq(
        "BianchiI(N) N V R = 2 d/dt(V'/N) - 2 V (H1 H2 + H2 H3 + H3 H1)/N",
        N * V_BI * R_BIN,
        2 * sp.diff(sp.diff(V_BI, t) / N, t) - 2 * (a1p * a2p * a3 + a2p * a3p * a1 + a3p * a1p * a2) / N,
    )
    check_eq("BianchiI(N) G_00", G_BIN[0, 0], a1p * a2p / (a1 * a2) + a2p * a3p / (a2 * a3) + a3p * a1p / (a3 * a1))

    print("9. WP2 Minisuperspace Lapse Derivatives (dL/dN = (2V/N^2) G_00):")
    L_FLRW = -6 * a * ap ** 2 / N + 6 * k * N * a
    check_eq("FLRW dL/dN = (2 a^3 / N^2) G_00", sp.diff(L_FLRW, N), 2 * a ** 3 / N ** 2 * G_FN[0, 0])
    L_KS = -2 * (2 * Ap * B * Bp + A * Bp ** 2) / N + 2 * N * A
    check_eq("KS dL/dN = (2 A B^2 / N^2) G_00", sp.diff(L_KS, N), 2 * A * B ** 2 / N ** 2 * G_KSN[0, 0])
    L_BI = -2 * (a1p * a2p * a3 + a2p * a3p * a1 + a3p * a1p * a2) / N
    check_eq("BianchiI dL/dN = (2 V / N^2) G_00", sp.diff(L_BI, N), 2 * V_BI / N ** 2 * G_BIN[0, 0])

    print("10. WP3 Standard Matter on FLRW(N):")
    check_eq(
        "FLRW(N) G_11/g_11",
        G_FN[1, 1] / g_FLRW_N[1, 1],
        -(2 * app / (N ** 2 * a) - 2 * ap * Np / (N ** 3 * a) + ap ** 2 / (N ** 2 * a ** 2) + k / a ** 2),
    )
    phi = sp.Function("phi")(t)
    phip = sp.diff(phi, t)
    sqrt_g_FN = N * a ** 3 * r ** 2 * sp.sin(th) / sp.sqrt(1 - k * r ** 2)
    box_phi_FN = sp.diff(sqrt_g_FN * (-1 / N ** 2) * phip, t) / sqrt_g_FN
    check_eq("FLRW(N) Box phi = -d/dt(a^3 phi'/N) / (N a^3)", box_phi_FN, -sp.diff(a ** 3 * phip / N, t) / (N * a ** 3))

    print("11. WP4 Kantowski-Sachs with Matter & Volume Identities:")
    check_eq(
        "KS(N) G_11/g_11",
        G_KSN[1, 1] / g_KS_N[1, 1],
        -(2 * Bpp / (N ** 2 * B) - 2 * Bp * Np / (N ** 3 * B) + Bp ** 2 / (N ** 2 * B ** 2) + 1 / B ** 2),
    )
    check_eq(
        "KS(N) G_22/g_22",
        G_KSN[2, 2] / g_KS_N[2, 2],
        -(App / (N ** 2 * A) + Bpp / (N ** 2 * B) - (Ap / A + Bp / B) * Np / N ** 3 + Ap * Bp / (N ** 2 * A * B)),
    )
    V_KS = A * B ** 2
    Q_KS = 2 * (2 * Ap * Bp / (A * B) + Bp ** 2 / B ** 2)
    R3_KS = 2 / B ** 2
    check_eq("KS V R = 2 V'' - V Q + V R3", V_KS * (2 * App / A + 4 * Bpp / B + 4 * Ap * Bp / (A * B) + 2 * (1 + Bp ** 2) / B ** 2), 2 * sp.diff(V_KS, t, 2) - V_KS * Q_KS + V_KS * R3_KS)
    Lam = sp.Symbol("Lam", real=True)
    I_KS = B * (Bp ** 2 + 1) - Lam * B ** 3 / 3
    check_eq("KS first integral dI/dt", sp.diff(I_KS, t), Bp * (2 * B * Bpp + Bp ** 2 + 1 - Lam * B ** 2))
    check_eq(
        "KS V'' - 3 d/dt(A B B') - A = A B^2 (G_11/g_11 - G_22/g_22)",
        sp.diff(V_KS, t, 2) - 3 * sp.diff(A * B * Bp, t) - A,
        A * B ** 2 * ((-(2 * Bpp / B + (1 + Bp ** 2) / B ** 2)) - (-(App / A + Bpp / B + Ap * Bp / (A * B)))),
    )

    print("12. WP6 Gauss-Bonnet on Standard Solutions:")
    # FLRW GB
    check_eq("FLRW GB = 24 a'' (a'^2 + k) / a^3", GB_FLRW, 24 * app * (ap ** 2 + k) / a ** 3)
    check_eq("FLRW d/dt(8 a' (a'^2 + 3k)) = a^3 * GB", sp.diff(8 * ap * (ap ** 2 + 3 * k), t), a ** 3 * GB_FLRW)
    # Bianchi I GB
    g_BI = sp.diag(-1, a1 ** 2, a2 ** 2, a3 ** 2)
    a1pp, a2pp, a3pp = sp.diff(a1, t, 2), sp.diff(a2, t, 2), sp.diff(a3, t, 2)
    _, _, _, _, _, _, GB_BI = compute_curvature([t, x, y, z], g_BI)
    check_eq("Bianchi I GB", GB_BI, 8 * (a1pp * a2p * a3p + a1p * a2pp * a3p + a1p * a2p * a3pp) / (a1 * a2 * a3))
    # Kantowski-Sachs GB
    check_eq("KS GB", GB_KS, 8 * (App * (Bp ** 2 + 1) + 2 * Ap * Bp * Bpp) / (A * B ** 2))
    # Reissner-Nordstrom GB
    check_eq("RN GB", GB_RN, 8 * (6 * M ** 2 * r ** 2 - 12 * M * Q ** 2 * r + 5 * Q ** 4) / r ** 8)

    print("13. WP7 Scalar-Tensor Building Blocks on FLRW(N):")
    ginv_FN = g_FLRW_N.inv()
    check_eq(
        "FLRW(N) N a^3 GB = d/dt(8 (a'/N)((a'/N)^2 + 3k))",
        N * a ** 3 * GB_FN,
        sp.diff(8 * (ap / N) * ((ap / N) ** 2 + 3 * k), t),
    )
    check_eq(
        "FLRW(N) G^{mu nu} d_mu phi d_nu phi",
        ginv_FN[0, 0] ** 2 * G_FN[0, 0] * phip ** 2,
        3 * (ap ** 2 + k * N ** 2) * phip ** 2 / (N ** 4 * a ** 2),
    )
    # 4 reduced Lagrangians and N-derivatives
    VG, VGp, VRp, VJ, VP = sp.symbols("VG VGp VRp VJ VP", real=True)
    H_p = ap / (N * a)
    psi_p = phip / N
    Kc_p = k / a ** 2
    L_R = -6 * VG * a * ap ** 2 / N - 6 * VGp * a ** 2 * ap * phip / N + 6 * k * N * a * VG
    L_GB = -8 * VRp * (phip * ap / N) * ((ap / N) ** 2 + 3 * k)
    L_G = 3 * VJ * a * (ap ** 2 + k * N ** 2) * phip ** 2 / N ** 3
    L_P = 3 * VP * (ap ** 2 + k * N ** 2) * ap * phip ** 3 / N ** 5
    check_eq("WP7 dL_R/dN", sp.diff(L_R, N), a ** 3 * (6 * VG * (H_p ** 2 + Kc_p) + 6 * VGp * H_p * psi_p))
    check_eq("WP7 dL_GB/dN", sp.diff(L_GB, N), a ** 3 * (24 * VRp * H_p * psi_p * (H_p ** 2 + Kc_p)))
    check_eq("WP7 dL_G/dN", sp.diff(L_G, N), a ** 3 * (-3 * VJ * psi_p ** 2 * (3 * H_p ** 2 + Kc_p)))
    check_eq("WP7 dL_P/dN", sp.diff(L_P, N), a ** 3 * (-3 * VP * H_p * psi_p ** 3 * (5 * H_p ** 2 + 3 * Kc_p)))

    print("14. WP9 Bianchi IX (SU(2) Maurer-Cartan & Curvature):")
    psi = sp.Symbol("psi", real=True)
    coords3 = [psi, th, ph]
    sig = [
        [0, sp.cos(psi) / 2, sp.sin(psi) * sp.sin(th) / 2],
        [0, -sp.sin(psi) / 2, sp.cos(psi) * sp.sin(th) / 2],
        [sp.Rational(1, 2), 0, sp.cos(th) / 2],
    ]
    for i, j, kk in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
        for mu in range(3):
            for nu in range(3):
                lhs = sp.diff(sig[i][nu], coords3[mu]) - sp.diff(sig[i][mu], coords3[nu])
                rhs = -2 * (sig[j][mu] * sig[kk][nu] - sig[j][nu] * sig[kk][mu])
                assert sp.simplify(lhs - rhs) == 0
    print("  [OK] SU(2) Maurer-Cartan d(sigma^i) = -2 sigma^j ^ sigma^k")
    c1 = (a2 ** 2 + a3 ** 2 - a1 ** 2) / (a1 * a2 * a3)
    c2 = (a3 ** 2 + a1 ** 2 - a2 ** 2) / (a1 * a2 * a3)
    c3 = (a1 ** 2 + a2 ** 2 - a3 ** 2) / (a1 * a2 * a3)
    R3_IX = 2 * ((2 * c3 * a3 / (a1 * a2) - c1 * c2) + (2 * c1 * a1 / (a2 * a3) - c2 * c3) + (2 * c2 * a2 / (a3 * a1) - c3 * c1))
    R3_IX_closed = 2 * (2 * a1 ** 2 * a2 ** 2 + 2 * a2 ** 2 * a3 ** 2 + 2 * a3 ** 2 * a1 ** 2 - a1 ** 4 - a2 ** 4 - a3 ** 4) / (a1 ** 2 * a2 ** 2 * a3 ** 2)
    check_eq("Bianchi IX 3-Ricci scalar", R3_IX, R3_IX_closed)
    check_eq("Bianchi IX 3-Ricci at a1=a2=a3=a equals 6/a^2", R3_IX_closed.subs({a1: a, a2: a, a3: a}), 6 / a ** 2)
    Q_IX = 2 * (a1p * a2p / (a1 * a2) + a2p * a3p / (a2 * a3) + a3p * a1p / (a3 * a1))
    R4_IX = 2 * (a1pp / a1 + a2pp / a2 + a3pp / a3) + Q_IX + R3_IX_closed
    check_eq("Bianchi IX V R = 2 V'' - V Q + V R3", V_BI * R4_IX, 2 * sp.diff(V_BI, t, 2) - V_BI * Q_IX + V_BI * R3_IX_closed)
    check_eq("Bianchi IX R at a1=a2=a3=a equals closed FLRW R", R4_IX.subs({a1: a, a2: a, a3: a}), 6 * (app / a + (ap / a) ** 2 + 1 / a ** 2))

    print("15. Issue #17 Schwarzschild-de Sitter & Kerr:")
    f_SdS = 1 - 2 * M / r - Lam * r ** 2 / 3
    g_SdS = sp.diag(-f_SdS, 1 / f_SdS, r ** 2, r ** 2 * sp.sin(th) ** 2)
    _, _, Ric_SdS, R_SdS, G_SdS, K_SdS, GB_SdS = compute_curvature([t, r, th, ph], g_SdS)
    check_eq("SdS Ric = Lam * g", Ric_SdS, Lam * g_SdS)
    check_eq("SdS R = 4 * Lam", R_SdS, 4 * Lam)
    check_eq("SdS G + Lam * g = 0", G_SdS + Lam * g_SdS, sp.zeros(4, 4))
    check_eq("SdS K = 48 M^2 / r^6 + 8/3 Lam^2", K_SdS, 48 * M ** 2 / r ** 6 + sp.Rational(8, 3) * Lam ** 2)
    check_eq("SdS GB = 48 M^2 / r^6 + 8/3 Lam^2", GB_SdS, 48 * M ** 2 / r ** 6 + sp.Rational(8, 3) * Lam ** 2)
    # Kerr Carter-tetrad Kretschmann algebraic identity: 48 (I^2 - J^2)
    ak = sp.Symbol("ak", real=True)
    Sig = r ** 2 + ak ** 2 * sp.cos(th) ** 2
    I_kerr = M * r * (r ** 2 - 3 * ak ** 2 * sp.cos(th) ** 2) / Sig ** 3
    J_kerr = M * ak * sp.cos(th) * (3 * r ** 2 - ak ** 2 * sp.cos(th) ** 2) / Sig ** 3
    check_eq(
        "Kerr K = 48 (I^2 - J^2)",
        48 * (I_kerr ** 2 - J_kerr ** 2),
        48 * M ** 2 * (r ** 6 - 15 * r ** 4 * ak ** 2 * sp.cos(th) ** 2 + 15 * r ** 2 * ak ** 4 * sp.cos(th) ** 4 - ak ** 6 * sp.cos(th) ** 6) / Sig ** 6,
    )

    print("16. pp-Wave (4D Brinkmann coordinates):")
    u, v = sp.symbols("u v", real=True)
    H_pp = sp.Function("H_pp")(u, x, y)
    g_pp = sp.Matrix([
        [H_pp, 1, 0, 0],
        [1, 0, 0, 0],
        [0, 0, 1, 0],
        [0, 0, 0, 1],
    ])
    _, Riem_pp, Ric_pp, R_pp, _, K_pp, GB_pp = compute_curvature([u, v, x, y], g_pp)
    Ric_pp_expected = sp.zeros(4, 4)
    Ric_pp_expected[0, 0] = -sp.Rational(1, 2) * (sp.diff(H_pp, x, 2) + sp.diff(H_pp, y, 2))
    check_eq("pp-wave Ric_00 = -1/2 (H_xx + H_yy)", Ric_pp[0, 0], Ric_pp_expected[0, 0])
    check_eq("pp-wave all other Ric_{mu nu} = 0", Ric_pp, Ric_pp_expected)
    check_eq("pp-wave R = 0", R_pp, 0)
    check_eq("pp-wave K = 0", K_pp, 0)
    check_eq("pp-wave GB = 0", GB_pp, 0)
    # Plus-polarized plane wave: H(u, x, y) = A_pp(u) * (x^2 - y^2)
    A_pp = sp.Function("A_pp")(u)
    g_pw = sp.Matrix([
        [A_pp * (x ** 2 - y ** 2), 1, 0, 0],
        [1, 0, 0, 0],
        [0, 0, 1, 0],
        [0, 0, 0, 1],
    ])
    _, Riem_pw, Ric_pw, _, _, _, _ = compute_curvature([u, v, x, y], g_pw)
    check_eq("plus-polarized plane wave Ric = 0", Ric_pw, sp.zeros(4, 4))
    check_eq("plus-polarized plane wave R^1_{202} = -A(u)", Riem_pw[1][2][0][2], -A_pp)

    print("17. Regression: diagonal metric with off-diagonal Ricci (Ricci-norm contraction):")
    # g = exp(2(x+y)) I_4 is diagonal but has R_{xy} != 0. At the origin the correct values are
    # Ric^2 = 48, K = 48, R = -12, hence GB = 48 - 4*48 + 144 = 0. A diagonal-only Ricci-norm
    # shortcut would give Ric^2 = 40 and GB = 32.
    g_conf = sp.exp(2 * (x + y)) * sp.eye(4)
    _, _, Ric_c, R_c, _, K_c, GB_c = compute_curvature([t, x, y, z], g_conf)
    at0 = {t: 0, x: 0, y: 0, z: 0}
    ginv_c = g_conf.inv()
    check_eq("conformal R_xy = 2 at origin", Ric_c[1, 2].subs(at0), 2)
    check_eq("conformal Ric^2 = 48 at origin", sp.simplify((ginv_c * Ric_c * ginv_c * Ric_c).trace().subs(at0)), 48)
    check_eq("conformal R = -12 at origin", sp.simplify(R_c.subs(at0)), -12)
    check_eq("conformal K = 48 at origin", sp.simplify(K_c.subs(at0)), 48)
    check_eq("conformal GB = 0 at origin", sp.simplify(GB_c.subs(at0)), 0)

    print("18. Kerr specification: Carter coframe (as encoded in Solutions/KerrTetrad.lean) vs Boyer-Lindquist metric:")
    # Independent specification check: rebuild g = e^T eta e from the coframe matrix transcribed
    # from `kerrCoframeMatrix` and compare with the textbook Boyer-Lindquist components
    # (MTW eq. 33.2). This detects sign/size errors in the rotation (frame dragging) that a
    # Ricci-flatness proof alone cannot.
    Del = r ** 2 - 2 * M * r + ak ** 2
    sS, sD = sp.sqrt(Sig), sp.sqrt(Del)
    e_carter = sp.Matrix([
        [sD / sS, 0, 0, -ak * sp.sin(th) ** 2 * sD / sS],
        [0, sS / sD, 0, 0],
        [0, 0, sS, 0],
        [-ak * sp.sin(th) / sS, 0, 0, (r ** 2 + ak ** 2) * sp.sin(th) / sS],
    ])
    g_from_frame = sp.simplify(e_carter.T * sp.diag(-1, 1, 1, 1) * e_carter)
    g_BL = sp.zeros(4, 4)
    g_BL[0, 0] = -(1 - 2 * M * r / Sig)
    g_BL[0, 3] = g_BL[3, 0] = -2 * M * ak * r * sp.sin(th) ** 2 / Sig
    g_BL[1, 1] = Sig / Del
    g_BL[2, 2] = Sig
    g_BL[3, 3] = (r ** 2 + ak ** 2 + 2 * M * ak ** 2 * r * sp.sin(th) ** 2 / Sig) * sp.sin(th) ** 2
    check_eq("Kerr e^T eta e = Boyer-Lindquist metric", g_from_frame, g_BL)
    kerr_pt = {M: 1, ak: sp.Rational(1, 2), r: 4, th: sp.pi / 3}
    check_eq("Kerr g_{t phi}(M=1, a=1/2, r=4, theta=pi/3) = -48/257", sp.nsimplify(sp.simplify(g_from_frame[0, 3].subs(kerr_pt))), sp.Rational(-48, 257))
    # Sign of the Weyl scalar: with Psi_2 = -M / (r - i a cos(theta))^3, the encoded
    # (kerrCurvI, kerrCurvJ) satisfy I + i J = -Psi_2 = M / (r - i a cos(theta))^3.
    check_eq("Kerr I + i J = M / (r - i a cos theta)^3", sp.simplify(sp.expand_complex(I_kerr + sp.I * J_kerr - M / (r - sp.I * ak * sp.cos(th)) ** 3)), 0)

    print("19. Kerr frame contractions, zero-K witness and Schwarzschild limit:")
    # Both index pairs are antisymmetric. Use ordered pairs 01,02,03,12,13,23.
    # The matrix below represents the proposed Carter frame curvature. Check it
    # against derivatives of the Boyer-Lindquist metric at the witness below.
    pairs = list(combinations(range(4), 2))
    I, J = sp.symbols("I J", real=True)
    frame_R = sp.Matrix([
        [-2 * I, 0, 0, 0, 0, 2 * J],
        [0, I, 0, 0, J, 0],
        [0, 0, I, -J, 0, 0],
        [0, 0, -J, -I, 0, 0],
        [0, J, 0, 0, -I, 0],
        [2 * J, 0, 0, 0, 0, 2 * I],
    ])
    # epsilon_0123 = +1, (*R)_abcd = epsilon_ab^ef R_efcd / 2. The factor
    # 1/2 disappears when summing only e < f. Each fully contracted scalar
    # needs a factor of four to restore both orders of both pairs.
    eta = (-1, 1, 1, 1)
    pair_eta = sp.diag(*(eta[i] * eta[j] for i, j in pairs))
    epsilon = sp.Matrix([[sp.LeviCivita(i, j, k, l) for k, l in pairs] for i, j in pairs])

    def contractions(curvature):
        dual = epsilon * pair_eta * curvature
        raised = pair_eta * curvature * pair_eta
        return 4 * (raised * curvature.T).trace(), 4 * (raised * dual.T).trace()

    frame_K, frame_P = contractions(frame_R)
    check_eq("Kerr R . R", frame_K, 48 * (I ** 2 - J ** 2))
    check_eq("Kerr R . (*R) with epsilon_0123 = +1", frame_P, -96 * I * J)
    amplitudes = {I: I_kerr, J: J_kerr}
    K_kerr, P_kerr = frame_K.subs(amplitudes), frame_P.subs(amplitudes)
    check_eq("Kerr I^2 + J^2", I_kerr ** 2 + J_kerr ** 2, M ** 2 / Sig ** 3)
    check_eq("Kerr K^2 + P^2", sp.factor(K_kerr ** 2 + P_kerr ** 2), 2304 * M ** 4 / Sig ** 6)

    witness = {M: sp.Rational(9, 8), ak: 1, r: sp.Rational(1, 2), th: sp.pi / 3}
    check_eq("Kerr witness (Sigma, Delta, sin theta)", sp.Matrix([Sig, Del, sp.sin(th)]).subs(witness),
             sp.Matrix([sp.Rational(1, 2), sp.Rational(1, 8), sp.sqrt(3) / 2]))
    # The 2x2 minors transform antisymmetric index pairs from coordinates to the frame.
    E = e_carter.subs(witness).inv()
    wedge_E = sp.Matrix([[E.extract(rows, cols).det() for cols in pairs] for rows in pairs])
    coord_R = curvature_on_pairs_at([t, r, th, ph], g_BL, witness, pairs)
    actual_R = wedge_E.T * coord_R * wedge_E
    check_eq("Kerr witness coordinate Riemann in Carter frame", actual_R, frame_R.subs(amplitudes).subs(witness))
    check_eq("Kerr witness frame R_0202 and coordinate R_1212", sp.Matrix([actual_R[1, 1], coord_R[3, 3]]),
             sp.Matrix([-sp.Rational(9, 4), sp.Rational(9, 2)]))
    actual_K, actual_P = contractions(actual_R)
    check_eq("Kerr witness K", actual_K, 0)
    check_eq("Kerr witness P", actual_P, 486)
    check_eq("Kerr a=0 metric on common exterior", g_from_frame.subs(ak, 0), g_S)
    check_eq("Kerr a=0 K", K_kerr.subs(ak, 0), 48 * M ** 2 / r ** 6)
    check_eq("Kerr a=0 P", P_kerr.subs(ak, 0), 0)

    print("20. Ingoing Kerr-Schild chart through both horizons:")
    # Construct the metric independently as a rank-one update in spheroidal coordinates.
    s2 = sp.sin(th) ** 2
    background = sp.diag(-1, 1, Sig, (r ** 2 + ak ** 2) * s2)
    background[1, 3] = background[3, 1] = -ak * s2
    ell = sp.Matrix([1, 1, 0, -ak * s2])
    g_KS = background + (2 * M * r / Sig) * ell * ell.T
    jac = sp.eye(4)
    jac[0, 1], jac[3, 1] = -2 * M * r / Del, -ak / Del
    check_eq("Kerr-Schild to BL Jacobian determinant", jac.det(), 1)

    # Reduce rational identities in a single angular variable before cancellation.
    s = sp.Symbol("sin_sq", real=True)

    def rational_trig(expr):
        return sp.cancel(expr.subs({s2: s, sp.cos(th) ** 2: 1 - s}))

    check_eq("Kerr-Schild pullback of BL on overlap", (jac.T * g_BL * jac - g_KS).applyfunc(rational_trig),
             sp.zeros(4))
    g_rat = g_KS.applyfunc(rational_trig)
    det_KS = sp.factor(g_rat.det(method="domain-ge"))
    check_eq("Kerr-Schild determinant", det_KS, rational_trig(-Sig ** 2 * s2))
    check_eq("Kerr-Schild inverse radial component", sp.cancel(g_rat.cofactor(1, 1) / det_KS),
             rational_trig(Del / Sig))

    # Differentiate the regular metric itself. These points are all outside
    # the Carter-coframe domain, so no overlapping BL chart is used here.
    # M = 5/4 and a = 1 give r_+ = 2 and r_- = 1/2.
    subextremal = sp.Rational(5, 4)
    for label, mass, radius, delta in [
        ("outer horizon", subextremal, 2, 0),
        ("inner horizon", subextremal, sp.Rational(1, 2), 0),
        ("between horizons", subextremal, 1, -sp.Rational(1, 2)),
        ("extremal horizon", 1, 1, 0),
    ]:
        point = {M: mass, ak: 1, r: radius, th: sp.pi / 3}
        check_eq(f"Kerr-Schild {label} Delta", Del.subs(point), delta)
        inv = g_KS.subs(point).inv()
        lower = curvature_on_pairs_at([t, r, th, ph], g_KS, point, pairs)

        def component(i, j, k, l):
            if i == j or k == l:
                return 0
            sign = (1 if i < j else -1) * (1 if k < l else -1)
            return sign * lower[pairs.index(tuple(sorted((i, j)))), pairs.index(tuple(sorted((k, l))))]

        ric = sp.Matrix([[sum(inv[i, k] * component(i, j, k, l)
                              for i in range(4) for k in range(4))
                          for l in range(4)] for j in range(4)])
        check_eq(f"Kerr-Schild {label} Ricci", ric, sp.zeros(4))
        # The inverse metric on alternating pairs has entries given by 2x2 minors.
        wedge_inv = sp.Matrix([[inv.extract(rows, cols).det() for cols in pairs] for rows in pairs])
        kretschmann = 4 * (wedge_inv * lower * wedge_inv * lower.T).trace()
        check_eq(f"Kerr-Schild {label} K", kretschmann, K_kerr.subs(point))

    print("\nALL SYMPY CROSS-CHECKS PASSED!")


if __name__ == "__main__":
    main()
