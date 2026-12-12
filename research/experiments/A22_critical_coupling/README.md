# A-22 numerics: critical coupling η_c(χ, β) for the m = 0 tachyonic instability on Kerr

Numerical evidence, not a proof. Setup from `research/notes/A20_axisymmetric_spectral.md` §1–2
(M = 1). Not Lean-verified, not refereed.

## Bottom line

- **p = 2, no logarithms.** For both β = 0 and β = 1, η_c (χ − χ_c)² converges as χ ↓ χ_c, and the
  approach is analytic in δ = χ − χ_c:
  δ² η_c = C + C₁ δ + C₂ δ² + O(δ³).
  A free exponent fit with analytic corrections gives p = 2.000000 on the best-conditioned window (δ ≤ 0.01, two
  correction terms). All such fits lie in [1.99989, 2.000000]; the one exception is a poorly fitting full-range
  β = 1 fit, which gives 1.99903.
  Fits with a log factor give γ ≈ −6·10⁻⁸ (β = 0) and −3·10⁻⁷ (β = 1). Fits with a k/log(1/δ)
  term give k ≲ 3·10⁻⁷. Both are zero to fit precision.
- **The limit is explicit.** Near threshold the problem is a 4-dimensional anisotropic harmonic
  oscillator at the horizon pole (§3). It gives

  C(β) = sin α_c cos²α_c (1 + cos α_c)² [1 + (cos α_c / (1 + cos α_c))^{1/2}]² / (18 √(1+β²)),
  α_c = π/6 − arctan|β|/3 (so χ_c = sin α_c).

  | β | C(β) closed form | C from extrapolating the numerics | C₁ | C₂ |
  |---|---|---|---|---|
  | 0 | 0.2050493897 | 0.20504939 (fits span 0.2050492–0.2050498) | 0.2038 | −0.77 |
  | 1 | 0.1060754039 | 0.10607540 (fits span 0.1060754–0.1060756) | 0.4260 | −0.41 |

  The best fits (δ ≤ 0.01, quadratic or cubic) agree with the closed form to about 10⁻⁹ relative.
- **Sanity values (β = 0):** η_c(0.6) = 21.772944384, η_c(0.8) = 2.1092316980,
  η_c(0.95) = 0.50872450086.

## 1. Problem and sign convention

Q_η[v] = D[v] + η P[v], where
- D = ∫∫ (Δ v_r² + v_θ²) sinθ dθ dr,
- P = ∫∫ V v² sinθ dθ dr,
- V = Σ I_β = 48 Re[(1+iβ)(r + iχ cosθ)⁶]/Σ⁵.

The negative directions come from where I_β < 0.

**Sign flag.** The task text writes Q_η = D − η∫ΣI_β v². With η > 0 that form would be tachyonic
where I_β > 0. That contradicts the stated "tachyonic where I_β < 0" and the threshold χ_c(β), and it
also contradicts A20 §1: μ²_eff = −ηλ_G I_β with ηλ_G < 0, so μ²_eff = |ηλ_G| I_β. The "+η" form
used here is the one that reproduces χ_c. With this sign, the horizon-pole value of V at χ_c is zero
to 10⁻¹⁶, and for χ < χ_c we find V ≥ 0 on the exterior (checked for β = 0, ±1 at δ = −0.05, −0.01, −0.001). Then −P ≤ 0, so there is no
negative direction for any η > 0.

**What is computed.** η_c = inf{η > 0 : inf Q_η < 0} = inf_{P[v]<0} D[v]/(−P[v]) = 1/ν_max, where
ν_max is the largest eigenvalue of the symmetric-definite pencil (−P)x = ν D x. Here D > 0 once v = 0
is imposed at r = ∞. This gives the crossing point directly, with no root finding. The `Qsign` rows of
`convergence.csv` check it independently: the lowest eigenvalue of D + ηP relative to the
L²(sinθ dr dθ) weight is +1.3·10⁻² at 0.999 η_c and −1.3·10⁻² at 1.001 η_c (χ = 0.6). The sign also
flips across η_c at every other point tested.

## 2. Discretisation

**Radial coordinate.** The radial coordinate is compactified as ρ = r − r₊ = L ξ²/(1 − ξ²), ξ ∈ [0, 1).
- Near ξ = 0, ξ ≈ (ρ/L)^{1/2}. In this variable the radial term Δv_r² dr ≈ κ' L ξ v_ξ² dξ is the 2D
  polar Laplacian, and the horizon is the origin of that 2D plane. It has zero capacity, so the
  natural (Neumann) condition applies and nothing is imposed there.
- Near ξ = 1, 1 − ξ ≈ L/(2r). The zero-energy tail ~1/r is linear there, and v = 0 is imposed at
  ξ = 1 (r = ∞).
- The **whole exterior** is therefore discretised, with no truncation radius.

**Angle.** θ ∈ [0, π] with natural conditions at both poles. For β = 0 we use the symmetric half
[0, π/2] with Neumann at the equator. This is exact for the extremal (positive, hence even)
eigenfunction, and it removes the near-degeneracy of the two polar caps. Full-θ runs agree to ≤ 6·10⁻¹¹.

**Elements.** Tensor-product continuous Lagrange elements of degree p (GLL nodes), with Gauss
quadrature of p + 4 points per element.
- The meshes are geometrically graded. The core region is sized to the cap: ξ_core = √(8δ/L) and
  θ_core = 4√δ.
- D is separable: K_ξ ⊗ M_θ + M_ξ ⊗ K_θ. P is assembled by quadrature.

**Eigensolver.**
- Far from threshold: ARPACK in regular-inverse mode.
- Near threshold, ν_max is tiny compared with the negative part of the pencil spectrum, so regular
  mode stalls (minutes at δ = 0.01). There we use shift-invert about σ = 2δ²/C(β).
- The condition σ > ν_max is verified rigorously, modulo floating point. The parity of
  #{ν > σ} is read from sign det(−P − σD) via the SuperLU factors (diag U and the two permutation
  parities). The solver doubles σ if the check fails.
- We tested that a deliberately wrong σ = 0.5 ν_max is detected and corrected.

## 3. Near-threshold analysis: why p = 2 exactly and C(β)

At χ = χ_c, V vanishes at the horizon pole (r₊, θ = 0; this is the north pole for β ≥ 0). Write
s = 2√ρ. Near that point:
- dr = (s/2) ds and Δ ≈ κ'ρ with κ' = r₊ − r₋, so Δ v_r² dr = κ' v_s² (s/2) ds.
- sinθ dθ ≈ θ dθ.

So (s, θ) are **two pairs of polar coordinates on R⁴**. In them the form is the anisotropic Laplacian
∫(κ'|∇_s v|² + |∇_θ v|²) dm with dm ∝ s θ ds dθ, and V is smooth and even in s and θ:

  V ≈ −a δ + b θ² + c ρ = −a δ + b θ² + (c/4) s².

The constants are:
- a = −∂_χ V|_{horizon pole}
- b = ½ ∂²_θ V
- c = ∂_r V

All are evaluated at χ_c. In closed form, with K = 72√(1+β²)/r₊²:
- a = K/(2cos α_c)
- b = Kχ_c/4
- c = Kχ_c/(2r₊)
- κ' = 2cos α_c

The ground energy of −κ'Δ_s − Δ_θ + ηV is −ηaδ + √η(√(κ'c) + 2√b). It vanishes at
η = (√(κ'c) + 2√b)²/(a²δ²). Under the rescaling x = δ^{1/2} y, the operator is exactly δ⁻¹ × (this
oscillator) + O(1). The cap is ρ ~ δ (s ~ δ^{1/2}) by θ ~ δ^{1/2}. All corrections are even in s and θ,
so they are integer powers of δ.
- This is the origin of p = 2.
- It explains why there are no logs: in s = 2√ρ the "log-critical" horizon is a regular point of R⁴.
- It explains why the corrections are analytic in δ.

A δ^{3/2} term in the fit has coefficient ~10⁻⁴ against C₁ ≈ 0.2, which is fit noise.

**Comparison with A20 §4.** The heuristic in A20 §4 keeps only the angular oscillator and treats the
radial cost as O(1) relative. That would give C = 4b/a², which is 0.0725 for β = 0 and 0.0367 for β = 1:
too small by a factor of about 2.8. The radial direction contributes a zero-point energy √(κ'c) of the
same order as the angular 2√b. Both are needed.

Rigour: the leading constant follows from a standard harmonic-approximation argument (an upper bound
by Gaussian trial functions; a lower bound by IMS localisation). That argument is **not written out
here**. The numerics confirm it to 10⁻⁹.

## 4. Convergence evidence (`convergence.csv`)

Cases tested:
- β = 0: χ = 0.6, χ = 0.95, and δ = 0.02, 0.005, 0.001.
- β = 1: δ = 0.02, 0.005, 0.001.

Each case was run with the following variations against a reference (level 4, p = 6):
- h-refinement (levels 1–4 at p = 4);
- p-refinement (p = 3…7);
- map parameter L ∈ {0.25, 1, 4};
- mesh core ×½ and ×2;
- truncation at r = R ∈ {20, …, 400} instead of compactification;
- full θ against half θ.

Results:
- **Mesh.** The relative deviation from the reference is ≤ 4·10⁻⁸ at the coarsest settings (level 1
  or p = 3) and ≤ 3·10⁻¹³ at level ≥ 3 or p ≥ 5. Exponential p-convergence holds uniformly down to
  δ = 0.001; the cap-adapted grading keeps the accuracy independent of δ.
- **L and core size.** Changes are ≤ 4·10⁻¹³.
- **Domain size.** The compactified result is the R → ∞ limit of Dirichlet truncation. For χ = 0.95
  the truncation error is 7.3·10⁻³ at R = 20, 1.4·10⁻³ at R = 100 and 3.4·10⁻⁴ at R = 400. That is
  ∝ 1/R, from the zero-energy 1/r tail. Near threshold (δ ≤ 0.02) the eigenfunction is confined to
  the cap and R has no effect, even R = 20 agrees to ≤ 3·10⁻¹³.
- **Reported values.** In `results.csv`, `eta_c` comes from level 3 / p = 5 and `eta_c_coarse` from
  level 2 / p = 4. Their relative difference `rel_diff` is ≤ 6·10⁻¹¹ for every point. The reported
  values are accurate to about 10⁻¹² relative, apart from ARPACK tolerance.

## 5. Results (`results.csv`; δ = χ − χ_c)

| δ | η_c (β=0) | δ²η_c (β=0) | η_c (β=1) | δ²η_c (β=1) |
|---|---|---|---|---|
| 0.2 | 5.35284065 | 0.2141136 | 4.386798673 | 0.1754719 |
| 0.1 | 21.77294438 | 0.2177294 | 14.46392788 | 0.1446393 |
| 0.05 | 85.32519616 | 0.2133130 | 50.54043229 | 0.1263511 |
| 0.03 | 233.8542816 | 0.2104689 | 131.6489955 | 0.1184841 |
| 0.02 | 522.0407668 | 0.2088163 | 286.0738913 | 0.1144296 |
| 0.01 | 2070.099079 | 0.2070099 | 1102.935494 | 0.1102935 |
| 0.005 | 8241.957358 | 0.2060489 | 4327.791593 | 0.1081948 |
| 0.003 | 22850.41636 | 0.2056537 | 11927.72401 | 0.1073495 |
| 0.002 | 51363.45969 | 0.2054538 | 26731.40992 | 0.1069256 |
| 0.001 | 205252.3864 | 0.2052524 | 106500.9359 | 0.1065009 |
| 0.0005 | 820604.3244 | 0.2051511 | 425153.0939 | 0.1062883 |
| 0.0002 | 5127252.815 | 0.2050901 | 2654014.415 | 0.1061606 |
| 0.0001 | 20506975.89 | 0.2050698 | 10611799.44 | 0.1061180 |
| limit | | **0.2050494** | | **0.1060754** |

χ_c(0) = 0.5 and χ_c(1) = sin 15° = 0.2588190451.

**Well above threshold.**

| χ | η_c (β=0) | η_c (β=1) |
|---|---|---|
| 0.6 | 21.772944384 | 1.758965621 |
| 0.8 | 2.1092316980 | 0.7088951152 |
| 0.95 | 0.50872450086 | 0.31062777 |

For β = 1 at χ = 0.95 the extremal eigenfunction peaks off-axis, at θ ≈ 0.65 rad.

**Fits (`fits.txt`).**
- Local exponents p_loc rise monotonically to 2: 1.99986 for β = 0 and 1.99942 for β = 1 at the
  smallest δ.
- Naive power laws on the smallest 3–8 points give p = 1.9983–1.99975 for β = 0 and 1.993–1.9990 for
  β = 1. These are biased low by the O(δ) correction (C₁ > 0).
- With analytic corrections, p = 2.000000, with a fit-window spread of about 10⁻⁴.
- In terms of the note's δ_α = α − α_c, χ − χ_c ≈ cos α_c δ_α, so η_c ≈ C cos⁻²α_c δ_α⁻².

## 6. Caveats

- Everything is for the quadratic form exactly as stated: D has no Σ factor and P carries the Σ from
  √−g g^{..}. A different normalisation of the operator (e.g. a different weight) does not change
  η_c, because η_c depends only on the forms D and P.
- The equivalence "η_c = 1/ν_max ⇔ the lowest eigenvalue crosses zero" holds for the forms. The
  spectral-theory statements (Friedrichs extension, σ_ess ⊂ [0, ∞), attainment) are those of A20 §3
  and are not checked numerically, beyond the `Qsign` rows.
- The natural condition at the horizon relies on zero capacity of r = r₊ in the s = 2√ρ variable.
  Imposing v = 0 there would converge to the same η_c only logarithmically slowly under refinement.
  This was not run.
- For β < 0 the cap moves to the south pole. η_c(χ, β) = η_c(χ, −β) by θ → π − θ; that symmetry was
  not run separately.
- The correction coefficients C₁ and C₂ are fitted, not derived.

## Files

- `a22_solver.py`: the FE discretisation, the pencil eigensolver with shift-invert and parity check,
  and the oscillator constants (`ho_constants` by finite differences, `C_closed` in closed form).
- `run_convergence.py` → `convergence.csv`: the refinement, domain and Q-sign checks. Takes about
  20 minutes on one core.
- `run_scan.py` → `results.csv`: the δ scans for β = 0 and 1, plus the sanity points. Takes about
  15 minutes.
- `fit_scaling.py` → `fits.txt`: power-law, analytic-correction and log-correction fits.
- `rayleigh_ritz.py`: an independent Laguerre × Laguerre Rayleigh–Ritz cross-check that shares no code with `a22_solver.py`. It is adapted from the R-013 referee check, uses a 14 × 14 basis at the horizon pole, and compares with `results.csv` for δ ≤ 0.01. All 16 points agree to ≤ 3.3·10⁻¹⁰ relative, which is the 10-significant-figure rounding of the CSV; the 10 × 10 and 14 × 14 bases agree to the printed digits. It takes about 100 s.

Requires numpy and scipy (tested with numpy 2.5.5, scipy 1.18.1, Python 3.15).
