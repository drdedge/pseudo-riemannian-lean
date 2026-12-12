"""Exact symbol of the explicit BCEL luminal stealth solution in a Horndeski frame.

Run from the worktree with python -I research/programmes/P2/luminal_symbol.py.
The TM comparison is made only after constructing the covariant symbol.
"""

from itertools import product
import site

site.addsitedir(site.getusersitepackages())

import sympy as sp


def verify(label, result):
    if result is not True and result != sp.S.true:
        raise AssertionError(label)
    print(f"PASS {label}", flush=True)


def zero(expression):
    return sp.factor(expression) == 0


def zero_matrix(matrix):
    return all(zero(entry) for entry in matrix)


def contract(first, second):
    return sum(first.multiply_elementwise(second))


def frame_equations(inverse, gradient, hessian, riemann, couplings):
    """KYY (B.2), (B.4), (B.10), (B.12), with current divergence expanded.

    Return the lower metric equation for variation in g^ab and the scalar
    variational equation. K and G derivatives use chi = -(grad phi)^2/2.
    The background variables and jets are independent here.
    """
    K, K1, K2, G, G1, G2, G3 = couplings
    metric = inverse.inv()
    upper_gradient = inverse * gradient
    ricci = sp.Matrix(4, 4, lambda a, b: sum(
        inverse[i, j] * riemann(i, a, j, b) for i, j in product(range(4), repeat=2)
        if inverse[i, j] != 0
    ))
    ricci_scalar = contract(inverse, ricci)
    tidal = sp.Matrix(4, 4, lambda a, b: sum(
        upper_gradient[i] * upper_gradient[j] * riemann(a, i, b, j)
        for i, j in product(range(4), repeat=2)
        if upper_gradient[i] != 0 and upper_gradient[j] != 0
    ))
    tr_hessian = contract(inverse, hessian)
    hessian_sq = hessian * inverse * hessian
    second_invariant = tr_hessian**2 - contract(inverse, hessian_sq)
    newton = tr_hessian * metric - hessian
    grad_chi = -hessian * upper_gradient
    upper_grad_chi = inverse * grad_chi
    flow_chi = (upper_gradient.T * grad_chi)[0]
    grad_outer = gradient * gradient.T
    ricci_flow = ricci * upper_gradient
    grad_g1 = G2 * grad_chi
    flow_g1 = G2 * flow_chi
    hessian_grad_g1 = hessian * inverse * grad_g1
    einstein = ricci - ricci_scalar * metric / 2
    metric_eq = (
        G * einstein - (K1 + G1 * ricci_scalar + G2 * second_invariant) * grad_outer / 2
        - K * metric / 2 + G1 * (hessian_sq - tr_hessian * hessian + tidal)
        + G1 * (ricci_flow * gradient.T + gradient * ricci_flow.T)
        + hessian_grad_g1 * gradient.T + gradient * hessian_grad_g1.T
        - flow_g1 * hessian
        - tr_hessian * (grad_g1 * gradient.T + gradient * grad_g1.T)
        + metric * (
            G2 * (grad_chi.T * upper_grad_chi)[0] + G1 * second_invariant / 2
            - G1 * (upper_gradient.T * ricci_flow)[0] + flow_g1 * tr_hessian
        )
        - G2 * grad_chi * grad_chi.T
    )
    scalar_eq = (
        K1 * tr_hessian + K2 * flow_chi - 2 * G1 * contract(inverse * einstein * inverse, hessian)
        + G2 * (
            ricci_scalar * flow_chi - 4 * (upper_grad_chi.T * ricci_flow)[0]
            + second_invariant * tr_hessian
            - 2 * contract(inverse * newton * inverse, hessian_sq + tidal)
        )
        + G3 * (second_invariant * flow_chi + 2 * (upper_grad_chi.T * newton * upper_grad_chi)[0])
    )
    return metric_eq, scalar_eq


def linearized_curvature(covector, amplitude):
    def riemann(a, b, c, d):
        return (
            covector[b] * covector[c] * amplitude[a, d]
            + covector[a] * covector[d] * amplitude[b, c]
            - covector[a] * covector[c] * amplitude[b, d]
            - covector[b] * covector[d] * amplitude[a, c]
        ) / 2
    return riemann


def principal_blocks(inverse, gradient, hessian, riemann, couplings, covector, amplitude):
    epsilon = sp.Symbol("epsilon")
    scalar_metric, scalar_scalar = frame_equations(
        inverse, gradient, hessian + epsilon * covector * covector.T, riemann, couplings)
    curvature_change = linearized_curvature(covector, amplitude)

    def perturbed_curvature(a, b, c, d):
        return riemann(a, b, c, d) + epsilon * curvature_change(a, b, c, d)

    metric_metric, metric_scalar = frame_equations(
        inverse, gradient, hessian, perturbed_curvature, couplings)

    def variation(expression):
        return expression.diff(epsilon).subs(epsilon, 0)

    return (
        (-variation(metric_metric)).applyfunc(sp.factor),
        (-variation(scalar_metric)).applyfunc(sp.factor),
        sp.factor(variation(metric_scalar)),
        sp.factor(variation(scalar_scalar)),
    )


def complement_determinant(gravity, mixed, scalar_from_metric, scalar_block, h_symbols, fixed_axis):
    scalar_amplitude = sp.Symbol("delta_phi")
    keep = [(a, b) for a, b in h_symbols if fixed_axis not in (a, b)]
    vars_kept = [h_symbols[pair] for pair in keep] + [scalar_amplitude]
    rows = [gravity[a, b] + mixed[a, b] * scalar_amplitude for a, b in keep]
    rows.append(scalar_from_metric + scalar_block * scalar_amplitude)
    symbol = sp.Matrix(rows).jacobian(vars_kept)
    return sp.factor(symbol.det(method="domain-ge"))


def main():
    X = sp.Symbol("X", negative=True)
    q, zeta, lam, varpi = sp.symbols("q zeta Lambda varpi", positive=True)
    B = sp.Function("B")(X)
    background = -q**2
    original_F = zeta * (1 + varpi * q / (2 * sp.sqrt(-X)))
    original_P = zeta * lam * (-2 * (1 + varpi) + varpi * q / sp.sqrt(-X))
    lapse_jacobian = B - X * B.diff(X)
    target_jacobian = 1 - 2 * X * original_F.diff(X) / original_F

    # Off-shell ADM equality for a general F(X) and positive B(X).
    F = sp.Function("F")(X)
    Z = X / B
    horndeski_F = F / sp.sqrt(B)
    horndeski_A = horndeski_F - 2 * Z * horndeski_F.diff(X) / Z.diff(X)
    verify("off shell: transformed Horndeski ADM relation reduces to the lapse ODE",
           zero(horndeski_A - F * sp.sqrt(B)
                - sp.sqrt(B) * (F - 2 * X * F.diff(X) - F * lapse_jacobian) / lapse_jacobian))

    # Check the covariant-to-ADM cancellation before imposing stealth data.
    Q, qdot, trace_k, square_k, acceleration_sq, derivative_F = sp.symbols(
        "Q qdot trK Ksq a2 FX", real=True)
    l3 = Q**2 * qdot * (-Q * trace_k - qdot)
    l4 = Q**4 * acceleration_sq - Q**2 * qdot**2
    l1 = Q**2 * square_k - 2 * Q**2 * acceleration_sq + qdot**2
    l2 = (-Q * trace_k - qdot)**2
    gauss_boundary = 4 * derivative_F * (Q * qdot * trace_k + Q**2 * acceleration_sq)
    verify("off shell: luminal GLPV Hessian terms cancel the differentiated Gauss boundary term",
           zero(gauss_boundary + 4 * derivative_F / Q**2 * (l3 - l4)))
    verify("off shell: Horndeski keeps its expected extrinsic-curvature coefficient",
           zero(gauss_boundary + 2 * derivative_F * (l1 - l2)
                - 2 * derivative_F * Q**2 * (square_k - trace_k**2)))
    verify("off-shell planted sign in the quartic DHOST term leaves uncancelled lapse derivatives",
           not zero(gauss_boundary - 4 * derivative_F / Q**2 * (l3 - l4)))

    B_jet = {B.subs(X, background): sp.S.One}
    # B - X B' = target determines the first and higher derivatives at X0.
    for order in range(1, 4):
        lead = B.diff(X, order).subs(X, background)
        ode = (lapse_jacobian - target_jacobian).diff(X, order - 1)
        constraint = ode.subs(X, background).subs(B_jet, simultaneous=True)
        B_jet[lead] = sp.factor(sp.solve(constraint, lead)[0])

    def at_background(expression):
        return sp.factor(expression.subs(X, background).subs(B_jet, simultaneous=True))

    def chi_derivative(expression):
        return -2 * expression.diff(X) / Z.diff(X)

    K = original_P / sp.sqrt(B)
    G = original_F / sp.sqrt(B)
    K0 = at_background(K)
    K1 = at_background(chi_derivative(K))
    K2 = at_background(chi_derivative(chi_derivative(K)))
    G0 = at_background(G)
    G1 = at_background(chi_derivative(G))
    G2 = at_background(chi_derivative(chi_derivative(G)))
    G3 = at_background(chi_derivative(chi_derivative(chi_derivative(G))))
    J = at_background(lapse_jacobian)
    verify("disformal lapse and scalar kinetic map are locally invertible",
           zero(J - 2 * (varpi + 1) / (varpi + 2)) and J.is_positive)
    verify("the normalized disformal map fixes the background metric and gives G4_chi=0", G1 == 0)
    D = (B - 1) / X
    verify("fixed scalar jet: metric Jacobian has the same determinant as the lapse ODE numerator",
           zero(at_background(1 - X**2 * D.diff(X)) - J))
    verify("independent transformed SdS equations give K=-2 Lambda G4 and K_chi=-2 q² Lambda G4_chichi",
           zero(K0 + 2 * lam * G0) and zero(K1 + 2 * q**2 * lam * G2))

    inverse = sp.diag(-1, 1, 1, 1)
    wave_t, radial, angular, other_angular = sp.symbols("omega k_r k_a k_b", real=True)
    xi = sp.Matrix([wave_t, radial, angular, other_angular])
    xi_up = inverse * xi
    light = (xi.T * xi_up)[0]
    b = sp.Symbol("b", positive=True)
    phi = sp.Matrix([q, 0, 0, 0])
    phi_up = inverse * phi
    H = sp.diag(0, q * (lam - b**2) / (2 * b), q * b, q * b)
    sectional = {
        (0, 1): -b**2,
        (0, 2): (b**2 - lam) / 2,
        (0, 3): (b**2 - lam) / 2,
        (1, 2): (lam - b**2) / 2,
        (1, 3): (lam - b**2) / 2,
        (2, 3): b**2,
    }

    def sds_curvature(a, c, d, e):
        if a == c or d == e or {a, c} != {d, e}:
            return 0
        value = sectional[tuple(sorted((a, c)))]
        return value if (a, c) == (d, e) else -value

    background_couplings = (K0, K1, K2, G0, G1, G2, G3)
    metric_background, scalar_background = frame_equations(
        inverse, phi, H, sds_curvature, background_couplings)
    verify("all metric and scalar residuals vanish on the SdS background",
           zero_matrix(metric_background) and zero(scalar_background))
    bad_background = (K0 - zeta * lam, K1, K2, G0, G1, G2, G3)
    bad_metric, _ = frame_equations(inverse, phi, H, sds_curvature, bad_background)
    verify("a planted bare-term perturbation fails the background equations", not zero_matrix(bad_metric))

    pairs = [(a, c) for a in range(4) for c in range(a, 4)]
    h_symbols = dict(zip(pairs, sp.symbols("h0:10")))
    h = sp.Matrix(4, 4, lambda a, c: h_symbols[(min(a, c), max(a, c))])
    gravity_block, mixed, scalar_from_metric, scalar_block = principal_blocks(
        inverse, phi, H, sds_curvature, background_couplings, xi, h)

    tr_H = contract(inverse, H)
    N = tr_H * inverse - H
    flow = (phi_up.T * xi)[0]
    nxi = N * xi_up
    closed_mix = G2 * (
        (xi_up.T * nxi)[0] * phi * phi.T
        - flow * (nxi * phi.T + phi * nxi.T)
        + flow**2 * N
    )
    verify("metric equation gives the closed covariant scalar–tensor mixing", zero_matrix(mixed - closed_mix))
    verify("principal Bianchi identity annihilates the mixing", zero_matrix(mixed * xi_up))
    altered_mix = closed_mix + G2 * flow * (nxi * phi.T + phi * nxi.T)
    verify("a planted missing Hessian-mixing term breaks Bianchi", not zero_matrix(altered_mix * xi_up))

    verify("independently varied scalar and metric equations give transposed mixed blocks",
           zero(scalar_from_metric - contract(inverse * mixed * inverse, h)))
    verify("principal divergence of the full metric block vanishes", zero_matrix(gravity_block * xi_up))
    gauge = sp.Matrix(sp.symbols("gauge0:4"))
    gauge_h = xi * gauge.T + gauge * xi.T
    gauge_values = {h_symbols[(a, c)]: gauge_h[a, c] for a, c in pairs}
    verify("principal diffeomorphism kernel annihilates both equations",
           zero_matrix(gravity_block.subs(gauge_values, simultaneous=True))
           and zero(scalar_from_metric.subs(gauge_values, simultaneous=True)))

    offshell_grad = sp.Matrix([3, 1, -1, 1])
    offshell_hessian = sp.Matrix([[1, 2, 0, -1], [2, -3, 2, 1], [0, 2, 3, 2], [-1, 1, 2, 1]])
    offshell_couplings = tuple(map(sp.S, (2, 3, 5, 7, 11, 13, 17)))

    def sample_curvature(a, c, d, e):
        return sp.sympify(sds_curvature(a, c, d, e)).subs({lam: 2, b: 3})

    offshell_gravity, offshell_mixing, offshell_scalar_metric, _ = principal_blocks(
        inverse, offshell_grad, offshell_hessian, sample_curvature,
        offshell_couplings, xi, h)
    verify("off-shell jet: independent KYY variations have the same mixed block",
           zero(offshell_scalar_metric - contract(inverse * offshell_mixing * inverse, h)))
    verify("off-shell jet: principal metric rows and both blocks have the gauge and Bianchi kernels",
           zero_matrix(offshell_gravity * xi_up) and zero_matrix(offshell_mixing * xi_up)
           and zero_matrix(offshell_gravity.subs(gauge_values, simultaneous=True))
           and zero(offshell_scalar_metric.subs(gauge_values, simultaneous=True)))

    norm = contract(inverse * mixed * inverse, mixed)
    trace = contract(inverse, mixed)
    quartic = sp.factor(light * scalar_block - 2 / G0 * (norm - trace**2 / 2))
    quartic = sp.Poly(quartic, wave_t, radial, angular, other_angular)
    normalization = sp.factor(quartic.coeff_monomial(wave_t**4))
    normalized = sp.factor(quartic.as_expr() / normalization)
    print("quartic temporal coefficient =", normalization, flush=True)
    print("scalar radial and angular principal coefficients:",
          [sp.factor(sp.Poly(scalar_block, wave_t, radial, angular, other_angular)
                     .coeff_monomial(term)) for term in (wave_t**2, radial**2, angular**2)], flush=True)

    angular_sq = angular**2 + other_angular**2
    scalar_radial = 4 * b**2 / (lam * varpi)
    scalar_angular = 2 * (lam - b**2) / (lam * varpi)
    mixing_sq = sp.factor(-normalized.subs({wave_t: 0, radial: 0, angular: 1, other_angular: 0})
                          + scalar_angular)
    model_quartic = (
        (wave_t**2 - scalar_radial * radial**2 - scalar_angular * angular_sq)
        * (wave_t**2 - radial**2 - angular_sq) - mixing_sq * angular_sq**2
    )
    verify("the covariant even quartic has the F-11 two-mode form",
           zero(normalized - model_quartic))
    print("c_SW² =", scalar_radial, "| W11/K11 =", scalar_angular, "| W12²/(K11 K22) =", mixing_sq)

    # All four components of xi remain variable at these exact background
    # points. Fixing h_ia removes the four entries for the chosen gauge.
    for point in (
        {q: 1, zeta: 2, lam: 1, b: sp.Rational(5, 4), varpi: 3},
        {q: 2, zeta: 1, lam: 2, b: 1, varpi: sp.Rational(5, 2)},
    ):
        data = [v.subs(point) for v in (gravity_block, mixed, scalar_from_metric, scalar_block)]
        expected_factor = sp.factor((-G0**6 * light * quartic.as_expr() / 32).subs(point))
        for axis in (0, 1, 2):
            determinant = complement_determinant(*data, h_symbols, axis)
            verify(f"exact gauge complement {axis} at b={point[b]} gives the same physical factors",
                   zero(determinant - xi[axis]**8 * expected_factor))

    # Compare to the printed TM symbol only after the determinant is fixed.
    F_prime = original_F.diff(X)
    A3 = -4 * F_prime / X
    tm_phi = original_F - X * F_prime - 3 * X**2 * A3 / 4
    tm_pi = original_F * A3
    tm_psi = (
        2 * original_P - 2 * X * original_P.diff(X) + X**2 * original_P.diff(X, 2)
        - X**2 * original_P * original_F.diff(X, 2) / original_F
        + X**3 / original_F * (original_P * tm_phi / X**2).diff(X)
    )
    tm_radial = at_background(q**4 * tm_phi * tm_pi / (tm_psi * original_F**2)) * b**2
    tm_mixing = at_background(q**8 * tm_pi**2 / (16 * tm_psi * original_F**3)) * (
        3 * b**2 - lam)**2 / b**2
    verify("independent quartic matches TM (4.22), (4.23), (4.27) including W12²",
           zero(tm_radial - scalar_radial)
           and zero(tm_radial * (lam - b**2) / (2 * b**2) - scalar_angular)
           and zero(tm_mixing - mixing_sq))
    verify("a planted deletion of W12 changes the physical quartic", not zero(mixing_sq))

    # Use the general 7x7 block for the F12 John model, where G4_chi is nonzero.
    bc_point = {q: 1, zeta: 1, lam: 1, b: sp.Rational(5, 4)}
    bc_u = sp.S(-1)
    bc_beta = bc_u
    bc_couplings = (
        -2 * (1 - bc_u) - bc_beta, -2 * bc_beta, sp.S.Zero,
        1 + bc_beta / 2, bc_beta, sp.S.Zero, sp.S.Zero,
    )

    def bc_curvature(a, c, d, e):
        return sp.sympify(sds_curvature(a, c, d, e)).subs(bc_point)

    bc_data = principal_blocks(
        inverse, phi.subs(bc_point), H.subs(bc_point), bc_curvature, bc_couplings, xi, h)
    bc_F = 1 + bc_u / 2
    bc_B = 1 - bc_u / 2
    bc_phi = 1 - 3 * bc_u / 2
    bc_pi = bc_u**2
    bc_psi = 2 * bc_u**2 / (2 - bc_u)
    bc_b2 = bc_point[b]**2
    bc_gw = bc_F / bc_B
    bc_scalar = bc_phi * bc_pi * bc_b2 / (bc_psi * bc_B**2)
    bc_mix_sq = bc_pi**2 * (3 * bc_b2 - 1)**2 / (16 * bc_psi * bc_B**3 * bc_b2)
    bc_q2 = wave_t**2 - bc_gw * (radial**2 + angular_sq)
    bc_q4 = (
        bc_q2 * (wave_t**2 - bc_scalar * radial**2
                 - bc_scalar * (1 - bc_b2) / (2 * bc_b2) * angular_sq)
        - bc_mix_sq * angular_sq**2
    )
    bc_determinant = complement_determinant(*bc_data, h_symbols, 0)
    bc_ratio = sp.cancel(bc_determinant / (wave_t**8 * bc_q2 * bc_q4))
    verify("the same covariant field equations reproduce the F12 BC physical determinant at u=-1",
           bool(bc_ratio.is_number) and bc_ratio != 0)

    sigma = sp.Symbol("sigma", positive=True)
    determinant_w = 2 * (1 - sigma) / varpi - (3 * sigma - 1)**2 / (4 * sigma)
    upper = (4 + 3 * varpi + 4 * sp.sqrt(1 + varpi)) / (8 + 9 * varpi)
    lower = (4 + 3 * varpi - 4 * sp.sqrt(1 + varpi)) / (8 + 9 * varpi)
    verify("angular determinant factors at the two displayed sigma roots",
           zero(4 * sigma * varpi * determinant_w
                + (8 + 9 * varpi) * (sigma - upper) * (sigma - lower)))
    verify("unique upper determinant root is between the de Sitter and maximum-A values",
           bool(determinant_w.subs(sigma, sp.Rational(1, 3)).is_positive)
           and bool(determinant_w.subs(sigma, 1).is_negative))
    print("sigma* =", upper)


if __name__ == "__main__":
    main()
