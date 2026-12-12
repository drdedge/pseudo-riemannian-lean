"""Exact class Ia frame and symbol checks. Run with python -I."""

from pathlib import Path
import runpy
import site

site.addsitedir(site.getusersitepackages())

import sympy as sp


def main():
    source = runpy.run_path(str(Path(__file__).with_name("luminal_symbol.py")))
    verify, zero = source["verify"], source["zero"]
    contract, principal_blocks = source["contract"], source["principal_blocks"]

    # Independent X jets at the background field value.
    X, lam = sp.symbols("X Lambda")
    F, Fx, Fxx, A, Ax, Axx, A3, A3x, P, Px, Pxx = sp.symbols(
        "F F_X F_XX A1 A1_X A1_XX A3 A3_X P P_X P_XX")
    jets = {F: Fx, Fx: Fxx, A: Ax, Ax: Axx, A3: A3x, P: Px, Px: Pxx}

    def d(expression):
        return expression.diff(X) + sum(expression.diff(jet) * next_jet for jet, next_jet in jets.items())

    U = F - X * A
    S = 4 * Fx - 2 * A + X * A3
    A4 = (
        4 * F * (3 * (A - 2 * Fx)**2 - 2 * A3 * F)
        - A3 * X**2 * (16 * A * Fx + A3 * F)
        + 4 * X * (3 * A * A3 * F + 16 * A**2 * Fx - 16 * A * Fx**2 - 4 * A**3 + 2 * A3 * F * Fx)
    ) / (8 * U**2)
    A5 = (2 * A - X * A3 - 4 * Fx) * (A * (2 * A + 3 * X * A3 - 4 * Fx) - 4 * A3 * F) / (8 * U**2)
    Phi = F - X * Fx - sp.Rational(3, 2) * X * A - 2 * X**2 * Ax - sp.Rational(3, 4) * X**2 * A3
    Pi = F * A3 + 2 * (Fx * A + F * Ax)
    Psi = 2 * P - 2 * X * Px + X**2 * Pxx - X**2 * P * d(d(U)) / U + X**3 / U * d(P * Phi / X**2)
    denominator = F * Phi + X**2 * Pi
    log_conformal = S / (4 * U)

    verify("class Ia lapse-velocity square completes the conformal kinetic square off shell",
           zero(X * (A3 + A4) + X**2 * A5 - 3 * X * S**2 / (8 * U)))
    acceleration = -X * (4 * Fx - 2 * A) + X**2 * A4
    curvature_boundary = 4 * X * (F - 2 * X * Fx) * log_conformal + 2 * F * X**2 * log_conformal**2
    verify("class Ia lapse-gradient term cancels the spatial conformal boundary off shell",
           zero(acceleration + curvature_boundary))
    verify("planted lapse-gradient sign error fails the off-shell cancellation",
           not zero(-acceleration + curvature_boundary))
    verify("disformal lapse ODE numerator at unit conformal factor is (F Phi + X² Pi)/U²",
           zero((F - 2 * X * Fx + F * X * log_conformal) / U - denominator / U**2))

    # C0=1 and B0=F/U are conditions at one value, after differentiation.
    B = sp.Symbol("B")
    J = denominator / U**2
    Jx = d(J) + log_conformal * J
    Bx = (B - J) / X
    Bxx = -Jx / X
    log_lapse = Bx / B
    log_lapse_x = Bxx / B - log_lapse**2
    log_volume = -sp.Rational(3, 2) * log_conformal - log_lapse / 2
    log_volume_x = -sp.Rational(3, 2) * d(log_conformal) - log_lapse_x / 2
    chi_X_inverse = -2 * B**2 / J
    chi_X_inverse_x = chi_X_inverse * (2 * log_lapse - Jx / J)
    log_ratio = d(U) / U + log_lapse - Fx / F - log_conformal
    log_ratio_x = d(d(U) / U) + log_lapse_x - d(Fx / F) - d(log_conformal)
    tensor_speed_sq = F / U

    def normalized(expression):
        return sp.factor(expression.subs(B, tensor_speed_sq))

    q_tilde_sq = -X / tensor_speed_sq
    lam_tilde = lam / tensor_speed_sq
    chi = q_tilde_sq / 2
    op = normalized(chi_X_inverse)
    op_x = normalized(chi_X_inverse_x)
    ratio_chi = op * normalized(log_ratio)
    ratio_chi_chi = op**2 * normalized(log_ratio_x + log_ratio**2) + op * op_x * normalized(log_ratio)
    G2_over_G = -ratio_chi / (2 * chi)
    G3_over_G = -ratio_chi_chi / (2 * chi) + ratio_chi / chi**2
    K1_over_G = normalized(chi_X_inverse * (Px + log_volume * P)) / F
    K2_over_G = normalized(
        chi_X_inverse**2 * (Pxx + 2 * log_volume * Px + (log_volume_x + log_volume**2) * P)
        + chi_X_inverse * chi_X_inverse_x * (Px + log_volume * P)
    ) / F
    background = {P: -2 * lam * U, Px: lam * (2 * A - 4 * X * Ax - 3 * X * A3 - 8 * Fx) / 2}
    verify("the original stealth equations map to the Horndeski stealth equations",
           zero((P / F + 2 * lam_tilde).subs(background))
           and zero((K1_over_G + 2 * q_tilde_sq * lam_tilde * G2_over_G).subs(background)))
    verify("q_tilde^4 G4_chichi/G4 = X² Pi/(F Phi + X² Pi)",
           zero(q_tilde_sq**2 * G2_over_G - X**2 * Pi / denominator))
    Z_over_G = (
        K2_over_G + 6 * lam_tilde * G2_over_G + 2 * lam_tilde * q_tilde_sq * G3_over_G
        + 4 * lam_tilde * q_tilde_sq**2 * G2_over_G**2
    )
    verify("quartic normalization jet matches 4 F³ Psi/[X²(F Phi + X² Pi)²]",
           zero((Z_over_G - 4 * F**3 * Psi / (X**2 * denominator**2)).subs(background)))

    # Independent covariant Horndeski quartic with arbitrary free jets.
    q, Lambda, b, G = sp.symbols("q_tilde Lambda_tilde b_tilde G4", positive=True)
    K2, G2, G3 = sp.symbols("K_chichi G4_chichi G4_chichichi")
    w, k, j, a = sp.symbols("omega k_r k_theta k_phi")
    covector = sp.Matrix([w, k, j, a])
    inverse = sp.diag(-1, 1, 1, 1)
    angular_sq = j**2 + a**2
    gradient = sp.Matrix([q, 0, 0, 0])
    hessian = sp.diag(0, q * (Lambda - b**2) / (2 * b), q * b, q * b)
    tidal = {
        (0, 1): -b**2,
        (0, 2): (b**2 - Lambda) / 2,
        (0, 3): (b**2 - Lambda) / 2,
        (1, 2): (Lambda - b**2) / 2,
        (1, 3): (Lambda - b**2) / 2,
        (2, 3): b**2,
    }

    def curvature(i, j, k, a):
        if i == j or k == a or {i, j} != {k, a}:
            return 0
        coefficient = tidal[tuple(sorted((i, j)))]
        return coefficient if (i, j) == (k, a) else -coefficient

    couplings = (-2 * Lambda * G, -2 * q**2 * Lambda * G2, K2, G, 0, G2, G3)
    metric_background, scalar_background = source["frame_equations"](
        inverse, gradient, hessian, curvature, couplings)
    verify("arbitrary transformed stealth jets solve the full Horndeski background equations",
           source["zero_matrix"](metric_background) and zero(scalar_background))
    _, mixed, _, scalar = principal_blocks(
        inverse, gradient, hessian, curvature, couplings, covector, sp.zeros(4))
    light = -w**2 + k**2 + angular_sq
    covariant_quartic = light * scalar - 2 / G * (
        contract(inverse * mixed * inverse, mixed) - contract(inverse, mixed)**2 / 2)
    Z = K2 + 6 * Lambda * G2 + 2 * Lambda * q**2 * G3 + 4 * Lambda * q**4 * G2**2 / G
    speed = 4 * G2 * (1 - q**4 * G2 / G) / Z
    mixing_sq = G2**2 * q**4 * (3 * b**2 - Lambda)**2 / (4 * G * b**2 * Z)
    quartic_representation = (
        (w**2 - speed * b**2 * k**2 - speed * (Lambda - b**2) * angular_sq / 2)
        * (-light) - mixing_sq * angular_sq**2
    )
    verify("arbitrary-jet Horndeski quartic equals the scalar/tensor determinant",
           zero(covariant_quartic - q**2 * Z * quartic_representation))

    # Pull back omega_tilde=omega/sqrt(F/U) and b_tilde²=b²/(F/U).
    b2 = sp.Symbol("b_original_squared", positive=True)
    q4_G2_over_G = X**2 * Pi / denominator
    Z_over_G_on_shell = 4 * F**3 * Psi / (X**2 * denominator**2)
    G2_over_G_on_shell = q4_G2_over_G / q_tilde_sq**2
    radial = 4 * G2_over_G_on_shell * (1 - q4_G2_over_G) * b2 / Z_over_G_on_shell
    mixing = (
        tensor_speed_sq**2 * G2_over_G_on_shell**2 * q_tilde_sq**2 * ((3 * b2 - lam) / tensor_speed_sq)**2
        / (4 * (b2 / tensor_speed_sq) * Z_over_G_on_shell)
    )
    verify("pulled-back radial coefficient equals the class Ia TM expression",
           zero(radial - X**2 * Phi * Pi * b2 / (Psi * U**2)))
    verify("pulled-back angular mixing equals the printed TM (4.23) expression",
           zero(mixing - X**4 * Pi**2 * (3 * b2 - lam)**2 / (16 * Psi * U**3 * b2)))
    angular = radial * (lam - b2) / (2 * b2)
    determinant_w = angular * tensor_speed_sq - mixing
    v = X**2 * Pi / (F * Phi)
    verify("general determinant has the same threshold with v replaced by X² Pi/(F Phi)",
           zero(determinant_w - X**4 * Pi**2 * (8 * b2 * (lam - b2) / v - (3 * b2 - lam)**2)
                / (16 * Psi * U**3 * b2)))


if __name__ == "__main__":
    main()
