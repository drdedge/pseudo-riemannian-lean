import PseudoRiemannian.Thermo.KerrHorizonCurvature
import PseudoRiemannian.Solutions.KerrInvariants
import PseudoRiemannian.NP.Kerr

/-!
# Wald entropy of `R/16π + f(φ)(λ_G 𝒢 + λ_P P)` on Kerr (Programme H, item H-02)

Wald's entropy is `S = −2π ∮_H E^{abcd} ε_ab ε_cd dA`, with `E^{abcd} = ∂L/∂R_abcd` and `ε` the
binormal of the horizon cross-section. This module formalises the algebraic and integral parts of
that computation for the Lagrangian

  `L = R/16π + f (λ_G 𝒢 + λ_P P)`,  `𝒢 = R² − 4 R_ab R^ab + R_abcd R^abcd`,  `P = R^{abcd} (⋆R)_abcd`,

with `f = f(φ_H)` a constant (the scalar is assumed constant on the horizon).

## Definitions

All curvature functionals act on tables `R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ` of components in a
Lorentzian orthonormal frame, `η = diag(−1, 1, 1, 1)` (`sigDiag 3 (-1)`). `P` is the library's
`framePontryagin` (left dual `lorentzLeftDual`, `ε₀₁₂₃ = +1`), the functional through which
`kerrPontryagin` is defined.

* `waldBinormal`: `ε = e⁰ ∧ e¹`, so `ε₀₁ = −ε₁₀ = 1`; `waldBinormalSq = ε ⊗ ε`.
* `waldContraction L R = d/ds|₀ L(R + s ε⊗ε)`: the contraction `E^{abcd} ε_ab ε_cd` as a
  directional derivative. Since `ε ⊗ ε` is itself an algebraic curvature tensor, no symmetrisation
  convention for `∂L/∂R_abcd` is involved.
* `frameRicci`, `frameScalar`, `frameKretschmann`, `frameGaussBonnet`, `waldLagrangian`.

## Main results

* `waldContraction_frameScalar`: `E_EH·εε = −2/16π` for every `R` (the normalisation that gives
  `A/4`).
* `waldContraction_waldLagrangian`: on every frame-Ricci-flat `R`,
  `E·εε = −1/8π + f (2λ_G (R₀₁₀₁ − R₀₁₁₀ − R₁₀₀₁ + R₁₀₁₀) + λ_P (3R₂₃₀₁ − 3R₂₃₁₀ − R₃₂₀₁ + R₃₂₁₀))`,
  i.e. `−1/8π + f(8λ_G R₀₁₀₁ + 8λ_P R₂₃₀₁)` for a tensor with the pair antisymmetries.
* `kerr_waldContraction_gaussBonnet`, `kerr_waldContraction_pontryagin`: on the **library's own**
  Carter-frame Riemann tensor of `kerrMetric` (`(kerrCoframe M a).frameRiemannLower x`, any `x` in
  `kerrDomain M a`), the Gauss–Bonnet and Pontryagin Wald densities are `−16 I` and `16 J`, with
  `I + iJ = M/(r − ia cos θ)³ = −Ψ₂` (`kerr_psi2`).
* `kerr_waldEntropy_pontryagin_eq_zero`: the Pontryagin contribution to the Wald entropy vanishes
  on the horizon of every Kerr black hole (`M > 0`); the integrand `16 J(r₊, θ)` does **not** vanish
  pointwise (`waldContraction_pontryagin_kerrHorizonFrameR_ne_zero`).
* `kerr_waldEntropy_gaussBonnet`: the Gauss–Bonnet contribution is the universal `64π²`.
* `kerr_waldEntropy`: `S = A/4 + 64π² λ_G f(φ_H)` for `M > 0`, `a² ≤ M²`, every `λ_P`.

## Scope (what is not formalised)

* Wald's formula itself (Noether charge, bifurcate Killing horizon) is the definition used, not
  derived. The binormal is `e⁰ ∧ e¹` of the Carter frame. It is the binormal of the horizon
  cross-section exactly at the bifurcation sphere (`a² < M²`); on any other cross-section, and for
  extremal Kerr (no bifurcation sphere), it differs from the true binormal by a null rotation about
  the generator, which leaves the density unchanged because `Ψ₀ = Ψ₁ = 0`. Both statements, and the
  cross-section independence of the area element on a non-expanding horizon, are prose
  (`research/programmes/H/H02_wald_entropy.md`); the theorems below integrate one fixed density.
* The Carter frame is singular at `Δ = 0`. On `kerrDomain` (`Δ > 0`) the densities are computed from
  the library's curvature; on the horizon `r = r₊` the entropy integrates the closed-form table
  `kerrFrameR` at `r = r₊` (`kerrHorizonFrameR`), i.e. the continuous extension of the boost-invariant
  components. `kerr_waldContraction_tendsto_horizon` proves that the Wald density of the actual
  metric (for the full `waldLagrangian`) converges to this value as `r → r₊⁺` at fixed `(t, θ, ψ)`,
  `sin θ ≠ 0`. That the density is continuous *across* the horizon in a regular chart, and that the
  fixed-`t` limit reaches the bifurcation sphere (only for `a² < M²`), are prose.
* The area element `(r₊² + a²) sin θ dθ dφ` is the one of `kerr_horizonArea_integral`.
* `f` is a constant: the result applies to Kerr with `φ ≡ φ₀`, `f'(φ₀) = 0`, or to a test coupling.
  Then `S − A/4` is a constant and the first law is unchanged.
-/

namespace PseudoRiemannian

open Real intervalIntegral Filter Topology

/-- A table of frame components of a `(0,4)` tensor. -/
abbrev FrameTensor4 := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ

/-! ## Frame curvature functionals -/

/-- The Lorentzian frame signature, `η = diag(−1, 1, 1, 1)`, as an `if`. -/
theorem sigDiag_lorentz_apply (i : Fin 4) :
    sigDiag 3 (-1) i = if i = 0 then -1 else 1 := by
  fin_cases i <;> rfl

/-- Frame Ricci tensor `R_bd = η^{ac} R_abcd`. -/
noncomputable def frameRicci (R : FrameTensor4) (b d : Fin 4) : ℝ :=
  ∑ a : Fin 4, sigDiag 3 (-1) a * R a b a d

/-- Frame scalar curvature `η^{bd} R_bd`. -/
noncomputable def frameScalar (R : FrameTensor4) : ℝ :=
  ∑ b : Fin 4, sigDiag 3 (-1) b * frameRicci R b b

/-- Frame Kretschmann scalar `R_abcd R^abcd`. -/
noncomputable def frameKretschmann (R : FrameTensor4) : ℝ :=
  ∑ p : Fin 4, ∑ q : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
    sigDiag 3 (-1) p * sigDiag 3 (-1) q * sigDiag 3 (-1) c * sigDiag 3 (-1) d * R p q c d ^ 2

/-- Frame Gauss–Bonnet scalar `𝒢 = R² − 4 R_ab R^ab + R_abcd R^abcd`. -/
noncomputable def frameGaussBonnet (R : FrameTensor4) : ℝ :=
  frameScalar R ^ 2 -
    4 * ∑ b : Fin 4, ∑ d : Fin 4, sigDiag 3 (-1) b * sigDiag 3 (-1) d * frameRicci R b d ^ 2 +
    frameKretschmann R

/-- The Lagrangian `R/16π + f (λ_G 𝒢 + λ_P P)` as a function of the frame curvature, with
`f = f(φ_H)` a constant. -/
noncomputable def waldLagrangian (lamG lamP f : ℝ) (R : FrameTensor4) : ℝ :=
  frameScalar R / (16 * π) + f * (lamG * frameGaussBonnet R + lamP * framePontryagin R)

/-! ## Binormal and Wald contraction -/

/-- The binormal `ε = e⁰ ∧ e¹`: `ε₀₁ = 1`, `ε₁₀ = −1`, other components `0`. -/
def waldBinormal (a b : Fin 4) : ℝ :=
  if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0

/-- `ε ⊗ ε`, `(ε⊗ε)_abcd = ε_ab ε_cd`. -/
def waldBinormalSq : FrameTensor4 := fun a b c d => waldBinormal a b * waldBinormal c d

/-- **Wald contraction** `E^{abcd} ε_ab ε_cd`, `E = ∂L/∂R_abcd`, as the derivative of `L` along
`ε ⊗ ε`. -/
noncomputable def waldContraction (L : FrameTensor4 → ℝ) (R : FrameTensor4) : ℝ :=
  deriv (fun s : ℝ => L (R + s • waldBinormalSq)) 0

/-- `ε_ab ε^ab = −2`, in the form `η^{ac}η^{bd} ε_ab ε_cd` summed. -/
theorem frameScalar_waldBinormalSq : frameScalar waldBinormalSq = -2 := by
  simp [frameScalar, frameRicci, Fin.sum_univ_four, waldBinormalSq, waldBinormal,
    sigDiag_lorentz_apply]
  norm_num

/-- A quadratic in `s` has derivative its linear coefficient at `0`. -/
private theorem hasDerivAt_quadratic {F : ℝ → ℝ} {A B C : ℝ}
    (hF : ∀ s, F s = A + s * B + s ^ 2 * C) : HasDerivAt F B 0 := by
  have h1 : HasDerivAt (fun s : ℝ => A + s * B) B 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const B).const_add A
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * C) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const C
  have h := h1.add h2
  rw [add_zero] at h
  rw [show F = fun s : ℝ => A + s * B + s ^ 2 * C from funext hF]
  exact h

/-! ## Expansions along a direction -/

section Expansion

variable (R E : FrameTensor4) (s : ℝ)

theorem frameRicci_add_smul (b d : Fin 4) :
    frameRicci (R + s • E) b d = frameRicci R b d + s * frameRicci E b d := by
  simp only [frameRicci, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem frameScalar_add_smul :
    frameScalar (R + s • E) = frameScalar R + s * frameScalar E := by
  simp only [frameScalar, frameRicci_add_smul, Fin.sum_univ_four]
  ring

/-- `η⁴ R E` summed: the bilinear form of the Kretschmann scalar. -/
noncomputable def frameKretschmannPair : ℝ :=
  ∑ p : Fin 4, ∑ q : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
    sigDiag 3 (-1) p * sigDiag 3 (-1) q * sigDiag 3 (-1) c * sigDiag 3 (-1) d * R p q c d * E p q c d

theorem frameKretschmann_add_smul :
    frameKretschmann (R + s • E) =
      frameKretschmann R + s * (2 * frameKretschmannPair R E) + s ^ 2 * frameKretschmann E := by
  simp only [frameKretschmann, frameKretschmannPair, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

theorem lorentzLeftDual_add_smul (p q c d : Fin 4) :
    lorentzLeftDual (R + s • E) p q c d =
      lorentzLeftDual R p q c d + s * lorentzLeftDual E p q c d := by
  fin_cases p <;> fin_cases q <;> simp [lorentzLeftDual] <;> ring

/-- The polarisation of `framePontryagin`: `η⁴ (R ⋆E + E ⋆R)` summed. -/
noncomputable def framePontryaginPair : ℝ :=
  ∑ p : Fin 4, ∑ q : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
    sigDiag 3 (-1) p * sigDiag 3 (-1) q * sigDiag 3 (-1) c * sigDiag 3 (-1) d *
      (R p q c d * lorentzLeftDual E p q c d + E p q c d * lorentzLeftDual R p q c d)

theorem framePontryagin_add_smul :
    framePontryagin (R + s • E) =
      framePontryagin R + s * framePontryaginPair R E + s ^ 2 * framePontryagin E := by
  simp only [framePontryagin, framePontryaginPair, lorentzLeftDual_add_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

/-- On a frame-Ricci-flat `R` the Ricci parts of `𝒢` are quadratic in `s`, so only the
Kretschmann part contributes at first order. -/
theorem frameGaussBonnet_add_smul_of_ricci (hR : ∀ b d, frameRicci R b d = 0) :
    frameGaussBonnet (R + s • E) =
      frameGaussBonnet R + s * (2 * frameKretschmannPair R E) +
        s ^ 2 * frameGaussBonnet E := by
  have hS : frameScalar R = 0 := by simp [frameScalar, hR]
  simp only [frameGaussBonnet, frameScalar_add_smul, frameRicci_add_smul, frameKretschmann_add_smul,
    hS, hR]
  simp only [Fin.sum_univ_four]
  ring

end Expansion

/-! ## The Wald contractions -/

theorem frameKretschmannPair_waldBinormalSq (R : FrameTensor4) :
    frameKretschmannPair R waldBinormalSq = R 0 1 0 1 - R 0 1 1 0 - R 1 0 0 1 + R 1 0 1 0 := by
  simp [frameKretschmannPair, Fin.sum_univ_four, waldBinormalSq, waldBinormal,
    sigDiag_lorentz_apply]
  ring

theorem framePontryaginPair_waldBinormalSq (R : FrameTensor4) :
    framePontryaginPair R waldBinormalSq =
      3 * R 2 3 0 1 - 3 * R 2 3 1 0 - R 3 2 0 1 + R 3 2 1 0 := by
  simp [framePontryaginPair, Fin.sum_univ_four, waldBinormalSq, waldBinormal,
    sigDiag_lorentz_apply, lorentzLeftDual]
  ring

/-- **Einstein–Hilbert normalisation:** `∂(R/16π)/∂R_abcd ε_ab ε_cd = −2/16π`, for every `R`.
With `S = −2π ∮ E·εε dA` this gives `A/4`. -/
theorem waldContraction_frameScalar (R : FrameTensor4) :
    waldContraction (fun T => frameScalar T / (16 * π)) R = -2 / (16 * π) := by
  have h : HasDerivAt (fun s : ℝ => frameScalar (R + s • waldBinormalSq) / (16 * π))
      (-2 / (16 * π)) 0 :=
    hasDerivAt_quadratic (A := frameScalar R / (16 * π)) (C := 0) fun s => by
      rw [frameScalar_add_smul, frameScalar_waldBinormalSq]
      ring
  exact h.deriv

/-- The Pontryagin Wald contraction, for every `R`. -/
theorem waldContraction_framePontryagin (R : FrameTensor4) :
    waldContraction framePontryagin R =
      3 * R 2 3 0 1 - 3 * R 2 3 1 0 - R 3 2 0 1 + R 3 2 1 0 := by
  have h : HasDerivAt (fun s : ℝ => framePontryagin (R + s • waldBinormalSq))
      (framePontryaginPair R waldBinormalSq) 0 :=
    hasDerivAt_quadratic fun s => framePontryagin_add_smul R waldBinormalSq s
  rw [waldContraction, h.deriv, framePontryaginPair_waldBinormalSq]

/-- The Gauss–Bonnet Wald contraction on a frame-Ricci-flat `R`. -/
theorem waldContraction_frameGaussBonnet {R : FrameTensor4} (hR : ∀ b d, frameRicci R b d = 0) :
    waldContraction frameGaussBonnet R =
      2 * (R 0 1 0 1 - R 0 1 1 0 - R 1 0 0 1 + R 1 0 1 0) := by
  have h : HasDerivAt (fun s : ℝ => frameGaussBonnet (R + s • waldBinormalSq))
      (2 * frameKretschmannPair R waldBinormalSq) 0 :=
    hasDerivAt_quadratic fun s => frameGaussBonnet_add_smul_of_ricci R waldBinormalSq s hR
  rw [waldContraction, h.deriv, frameKretschmannPair_waldBinormalSq]

/-- **The Wald contraction of `L = R/16π + f(λ_G 𝒢 + λ_P P)`** on a frame-Ricci-flat `R`. -/
theorem waldContraction_waldLagrangian (lamG lamP f : ℝ) {R : FrameTensor4}
    (hR : ∀ b d, frameRicci R b d = 0) :
    waldContraction (waldLagrangian lamG lamP f) R =
      -2 / (16 * π) + f * (lamG * (2 * (R 0 1 0 1 - R 0 1 1 0 - R 1 0 0 1 + R 1 0 1 0)) +
        lamP * (3 * R 2 3 0 1 - 3 * R 2 3 1 0 - R 3 2 0 1 + R 3 2 1 0)) := by
  have h : HasDerivAt (fun s : ℝ => waldLagrangian lamG lamP f (R + s • waldBinormalSq))
      (-2 / (16 * π) + f * (lamG * (2 * frameKretschmannPair R waldBinormalSq) +
        lamP * framePontryaginPair R waldBinormalSq)) 0 :=
    hasDerivAt_quadratic
      (A := waldLagrangian lamG lamP f R)
      (C := f * (lamG * frameGaussBonnet waldBinormalSq + lamP * framePontryagin waldBinormalSq))
      fun s => by
        simp only [waldLagrangian]
        rw [frameScalar_add_smul, frameGaussBonnet_add_smul_of_ricci R waldBinormalSq s hR,
          framePontryagin_add_smul, frameScalar_waldBinormalSq]
        ring
  rw [waldContraction, h.deriv, frameKretschmannPair_waldBinormalSq,
    framePontryaginPair_waldBinormalSq]

/-! ## Kerr -/

section Kerr

variable (M a : ℝ)

/-- The Carter-frame Kerr table is frame-Ricci-flat (at every point, as a table). -/
theorem kerrFrameR_frameRicci (x : Fin 4 → ℝ) (b d : Fin 4) :
    frameRicci (kerrFrameR M a x) b d = 0 := by
  fin_cases b <;> fin_cases d <;>
    simp [frameRicci, Fin.sum_univ_four, kerrFrameR, kerrFrameRUpper, sigDiag_lorentz_apply] <;>
    ring

private theorem kerrFrameR_gb_combo (x : Fin 4 → ℝ) :
    2 * (kerrFrameR M a x 0 1 0 1 - kerrFrameR M a x 0 1 1 0 - kerrFrameR M a x 1 0 0 1 +
      kerrFrameR M a x 1 0 1 0) = -16 * kerrCurvI M a (x 1) (x 2) := by
  simp [kerrFrameR, kerrFrameRUpper]
  ring

private theorem kerrFrameR_p_combo (x : Fin 4 → ℝ) :
    3 * kerrFrameR M a x 2 3 0 1 - 3 * kerrFrameR M a x 2 3 1 0 - kerrFrameR M a x 3 2 0 1 +
      kerrFrameR M a x 3 2 1 0 = 16 * kerrCurvJ M a (x 1) (x 2) := by
  simp [kerrFrameR, kerrFrameRUpper]
  ring

theorem waldContraction_gaussBonnet_kerrFrameR (x : Fin 4 → ℝ) :
    waldContraction frameGaussBonnet (kerrFrameR M a x) = -16 * kerrCurvI M a (x 1) (x 2) := by
  rw [waldContraction_frameGaussBonnet (kerrFrameR_frameRicci M a x), kerrFrameR_gb_combo]

theorem waldContraction_pontryagin_kerrFrameR (x : Fin 4 → ℝ) :
    waldContraction framePontryagin (kerrFrameR M a x) = 16 * kerrCurvJ M a (x 1) (x 2) := by
  rw [waldContraction_framePontryagin, kerrFrameR_p_combo]

theorem waldContraction_waldLagrangian_kerrFrameR (lamG lamP f : ℝ) (x : Fin 4 → ℝ) :
    waldContraction (waldLagrangian lamG lamP f) (kerrFrameR M a x) =
      -2 / (16 * π) + f * (lamG * (-16 * kerrCurvI M a (x 1) (x 2)) +
        lamP * (16 * kerrCurvJ M a (x 1) (x 2))) := by
  rw [waldContraction_waldLagrangian lamG lamP f (kerrFrameR_frameRicci M a x),
    kerrFrameR_gb_combo, kerrFrameR_p_combo]

variable {M a} {x : Fin 4 → ℝ}

/-- **Gauss–Bonnet Wald density of Kerr from the library's curvature:** on `kerrDomain`, with the
Carter-frame Riemann tensor of `kerrMetric`, `∂𝒢/∂R_abcd ε_ab ε_cd = −16 I = −16 Re Z`. -/
theorem kerr_waldContraction_gaussBonnet (hx : x ∈ kerrDomain M a) :
    waldContraction frameGaussBonnet ((kerrCoframe M a).frameRiemannLower x) =
      -16 * kerrCurvI M a (x 1) (x 2) := by
  rw [kerr_frameRiemannLower_eq M a hx, waldContraction_gaussBonnet_kerrFrameR]

/-- **Pontryagin Wald density of Kerr from the library's curvature:** on `kerrDomain`,
`∂P/∂R_abcd ε_ab ε_cd = 8 R₀₁₂₃ = 16 J = 16 Im Z`, nonzero for `M a cos θ ≠ 0` off the zeros
of `3r² − a² cos² θ`. -/
theorem kerr_waldContraction_pontryagin (hx : x ∈ kerrDomain M a) :
    waldContraction framePontryagin ((kerrCoframe M a).frameRiemannLower x) =
      16 * kerrCurvJ M a (x 1) (x 2) := by
  rw [kerr_frameRiemannLower_eq M a hx, waldContraction_pontryagin_kerrFrameR]

/-- The Pontryagin Wald density is `−16 Im Ψ₂` in the Carter null tetrad. -/
theorem kerr_waldContraction_pontryagin_eq_psi2 (hx : x ∈ kerrDomain M a) :
    waldContraction framePontryagin ((kerrCoframe M a).frameRiemannLower x) =
      -16 * ((kerrNullTetrad M a hx).psi2 ((kerrMetric M a).weylT x)).im := by
  rw [kerr_waldContraction_pontryagin hx, kerr_psi2]
  simp

/-- The full Wald contraction of `L` on Kerr, from the library's curvature. -/
theorem kerr_waldContraction (lamG lamP f : ℝ) (hx : x ∈ kerrDomain M a) :
    waldContraction (waldLagrangian lamG lamP f) ((kerrCoframe M a).frameRiemannLower x) =
      -2 / (16 * π) + f * (lamG * (-16 * kerrCurvI M a (x 1) (x 2)) +
        lamP * (16 * kerrCurvJ M a (x 1) (x 2))) := by
  rw [kerr_frameRiemannLower_eq M a hx, waldContraction_waldLagrangian_kerrFrameR]

end Kerr

/-! ## The horizon -/

section Horizon

variable {M a : ℝ}

/-- The closed-form Carter-frame table `kerrFrameR` evaluated at `r = r₊` (it depends only on
`θ`); the limit of the actual density from `r > r₊` (`kerr_waldContraction_tendsto_horizon`). -/
noncomputable def kerrHorizonFrameR (M a θ : ℝ) : FrameTensor4 :=
  kerrFrameR M a ![0, kerrRPlus M a, θ, 0]

/-- Wald entropy `S = −2π ∮_H E^{abcd} ε_ab ε_cd dA` of a frame Lagrangian on the Kerr horizon,
area element `(r₊² + a²) sin θ dθ dφ`. -/
noncomputable def kerrWaldEntropy (L : FrameTensor4 → ℝ) (M a : ℝ) : ℝ :=
  -2 * π * ∫ _φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π,
    waldContraction L (kerrHorizonFrameR M a θ) * ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ)

private theorem sigma_rPlus_pos (hM : 0 < M) (θ : ℝ) : 0 < kerrSigma a (kerrRPlus M a) θ := by
  have hr := kerrRPlus_pos (a := a) hM
  unfold kerrSigma
  positivity

private theorem continuous_curvI_rPlus (hM : 0 < M) :
    Continuous fun θ => kerrCurvI M a (kerrRPlus M a) θ := by
  unfold kerrCurvI
  have hS : ∀ θ, kerrSigma a (kerrRPlus M a) θ ^ 3 ≠ 0 := fun θ =>
    pow_ne_zero 3 (sigma_rPlus_pos hM θ).ne'
  unfold kerrSigma at hS ⊢
  fun_prop (disch := exact hS _)

private theorem continuous_curvJ_rPlus (hM : 0 < M) :
    Continuous fun θ => kerrCurvJ M a (kerrRPlus M a) θ := by
  unfold kerrCurvJ
  have hS : ∀ θ, kerrSigma a (kerrRPlus M a) θ ^ 3 ≠ 0 := fun θ =>
    pow_ne_zero 3 (sigma_rPlus_pos hM θ).ne'
  unfold kerrSigma at hS ⊢
  fun_prop (disch := exact hS _)

/-- `∫₀^π (r₊² + a²) sin θ dθ = 2 (r₊² + a²)`. -/
private theorem integral_area_theta :
    ∫ θ in (0 : ℝ)..π, (kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ =
      2 * (kerrRPlus M a ^ 2 + a ^ 2) := by
  rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
  ring

/-- `∫₀^π I(r₊, θ) (r₊² + a²) sin θ dθ = 1`. -/
private theorem integral_curvI_theta (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) :
    ∫ θ in (0 : ℝ)..π, kerrCurvI M a (kerrRPlus M a) θ * ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ) =
      1 := by
  have hr := kerrRPlus_pos (a := a) hM
  have hW := kerr_rPlus_sq_add_sq h
  rw [show (fun θ => kerrCurvI M a (kerrRPlus M a) θ * ((kerrRPlus M a ^ 2 + a ^ 2) *
      Real.sin θ)) = fun θ => (kerrRPlus M a ^ 2 + a ^ 2) *
        (kerrCurvI M a (kerrRPlus M a) θ * Real.sin θ) by funext θ; ring,
    intervalIntegral.integral_const_mul, integral_kerrCurvI_sin M a hr.ne', hW]
  field_simp

/-- `∫₀^π J(r₊, θ) (r₊² + a²) sin θ dθ = 0`. -/
private theorem integral_curvJ_theta (hM : 0 < M) :
    ∫ θ in (0 : ℝ)..π, kerrCurvJ M a (kerrRPlus M a) θ * ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ) =
      0 := by
  have hr := kerrRPlus_pos (a := a) hM
  rw [show (fun θ => kerrCurvJ M a (kerrRPlus M a) θ * ((kerrRPlus M a ^ 2 + a ^ 2) *
      Real.sin θ)) = fun θ => (kerrRPlus M a ^ 2 + a ^ 2) *
        (kerrCurvJ M a (kerrRPlus M a) θ * Real.sin θ) by funext θ; ring,
    intervalIntegral.integral_const_mul, integral_kerrCurvJ_sin M a hr.ne', mul_zero]

private theorem kerrHorizonFrameR_curv (θ : ℝ) :
    kerrCurvI M a ((![0, kerrRPlus M a, θ, 0] : Fin 4 → ℝ) 1)
        ((![0, kerrRPlus M a, θ, 0] : Fin 4 → ℝ) 2) = kerrCurvI M a (kerrRPlus M a) θ ∧
      kerrCurvJ M a ((![0, kerrRPlus M a, θ, 0] : Fin 4 → ℝ) 1)
        ((![0, kerrRPlus M a, θ, 0] : Fin 4 → ℝ) 2) = kerrCurvJ M a (kerrRPlus M a) θ := by
  constructor <;> rfl

/-- **The Pontryagin term does not contribute to the Wald entropy of Kerr.** For every `M > 0`,
`−2π ∫∫ (∂P/∂R_abcd) ε_ab ε_cd (r₊² + a²) sin θ dθ dφ = 0`, the density being the closed-form
Carter-frame table at `r = r₊` (`kerrHorizonFrameR`). It is a horizon statement for `a² ≤ M²`
(extremal included); for `a² > M²` it holds trivially at the junk value `r₊ = M`. The integrand
`16 J(r₊, θ)` is odd under `θ ↦ π − θ` and nonzero off the equator when `a ≠ 0`
(`waldContraction_pontryagin_kerrHorizonFrameR_ne_zero`): the vanishing is a property of the
integral, not of the density. -/
theorem kerr_waldEntropy_pontryagin_eq_zero (hM : 0 < M) :
    kerrWaldEntropy framePontryagin M a = 0 := by
  unfold kerrWaldEntropy kerrHorizonFrameR
  simp_rw [waldContraction_pontryagin_kerrFrameR, (kerrHorizonFrameR_curv _).2]
  have h : ∫ θ in (0 : ℝ)..π, 16 * kerrCurvJ M a (kerrRPlus M a) θ *
      ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ) = 0 := by
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul, integral_curvJ_theta hM, mul_zero]
  rw [h, intervalIntegral.integral_const, smul_eq_mul, mul_zero, mul_zero]

/-- **The Pontryagin density is not pointwise zero on the horizon:** for `M > 0`, `a² ≤ M²`,
`a ≠ 0` and `cos θ ≠ 0` (off the equator), `∂P/∂R_abcd ε_ab ε_cd = 16 J(r₊, θ) ≠ 0`. -/
theorem waldContraction_pontryagin_kerrHorizonFrameR_ne_zero (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2)
    (ha : a ≠ 0) {θ : ℝ} (hc : Real.cos θ ≠ 0) :
    waldContraction framePontryagin (kerrHorizonFrameR M a θ) ≠ 0 := by
  unfold kerrHorizonFrameR
  rw [waldContraction_pontryagin_kerrFrameR, (kerrHorizonFrameR_curv θ).2]
  have hr := kerrRPlus_pos (a := a) hM
  have hrM : M ≤ kerrRPlus M a := by
    unfold kerrRPlus
    linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2)]
  have hS := sigma_rPlus_pos (a := a) hM θ
  have hc2 : Real.cos θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
  have hfac : 0 < 3 * kerrRPlus M a ^ 2 - a ^ 2 * Real.cos θ ^ 2 := by
    have h1 : a ^ 2 * Real.cos θ ^ 2 ≤ a ^ 2 := by nlinarith [sq_nonneg a]
    nlinarith
  unfold kerrCurvJ
  have : M * a * Real.cos θ * (3 * kerrRPlus M a ^ 2 - a ^ 2 * Real.cos θ ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hM.ne' ha) hc) hfac.ne'
  have hS3 : kerrSigma a (kerrRPlus M a) θ ^ 3 ≠ 0 := pow_ne_zero 3 hS.ne'
  exact mul_ne_zero (by norm_num) (div_ne_zero this hS3)

/-- **The Gauss–Bonnet term gives the universal `−2π ∮ ∂𝒢/∂R·εε dA = 64π²`** for every Kerr
black hole (`M > 0`, `a² ≤ M²`): `= 32π² χ(S²)`, independent of `M` and `a` (Jacobson–Myers).
The density is the closed-form Carter-frame table at `r = r₊` (`kerrHorizonFrameR`). -/
theorem kerr_waldEntropy_gaussBonnet (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) :
    kerrWaldEntropy frameGaussBonnet M a = 64 * π ^ 2 := by
  unfold kerrWaldEntropy kerrHorizonFrameR
  simp_rw [waldContraction_gaussBonnet_kerrFrameR, (kerrHorizonFrameR_curv _).1]
  have h' : ∫ θ in (0 : ℝ)..π, -16 * kerrCurvI M a (kerrRPlus M a) θ *
      ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ) = -16 := by
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul, integral_curvI_theta hM h, mul_one]
  rw [h', intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Wald entropy of `R/16π + f(φ_H)(λ_G 𝒢 + λ_P P)` on Kerr:**
`S = A/4 + 64π² λ_G f(φ_H)`, independent of `λ_P`, for every Kerr black hole (`M > 0`,
`a² ≤ M²`). The density is the closed-form Carter-frame table at `r = r₊` (`kerrHorizonFrameR`);
see the module scope for what this identification assumes. -/
theorem kerr_waldEntropy (lamG lamP f : ℝ) (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) :
    kerrWaldEntropy (waldLagrangian lamG lamP f) M a =
      kerrEntropy M a + 64 * π ^ 2 * lamG * f := by
  have hcI := continuous_curvI_rPlus (a := a) hM
  have hcJ := continuous_curvJ_rPlus (a := a) hM
  unfold kerrWaldEntropy kerrHorizonFrameR
  simp_rw [waldContraction_waldLagrangian_kerrFrameR, (kerrHorizonFrameR_curv _).1,
    (kerrHorizonFrameR_curv _).2]
  have hsplit : (fun θ => (-2 / (16 * π) + f * (lamG * (-16 * kerrCurvI M a (kerrRPlus M a) θ) +
      lamP * (16 * kerrCurvJ M a (kerrRPlus M a) θ))) *
        ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ)) =
      fun θ => (-2 / (16 * π)) * ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ) +
        ((-16 * f * lamG) *
            (kerrCurvI M a (kerrRPlus M a) θ * ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ)) +
          (16 * f * lamP) *
            (kerrCurvJ M a (kerrRPlus M a) θ * ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ))) := by
    funext θ; ring
  have hiA : IntervalIntegrable
      (fun θ => (-2 / (16 * π)) * ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ))
      MeasureTheory.volume 0 π :=
    (by fun_prop : Continuous fun θ =>
      (-2 / (16 * π)) * ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ)).intervalIntegrable _ _
  have hiI : IntervalIntegrable
      (fun θ => (-16 * f * lamG) *
        (kerrCurvI M a (kerrRPlus M a) θ * ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ)))
      MeasureTheory.volume 0 π :=
    (by fun_prop : Continuous fun θ => (-16 * f * lamG) *
      (kerrCurvI M a (kerrRPlus M a) θ * ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ))).intervalIntegrable
        _ _
  have hiJ : IntervalIntegrable
      (fun θ => (16 * f * lamP) *
        (kerrCurvJ M a (kerrRPlus M a) θ * ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ)))
      MeasureTheory.volume 0 π :=
    (by fun_prop : Continuous fun θ => (16 * f * lamP) *
      (kerrCurvJ M a (kerrRPlus M a) θ * ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ))).intervalIntegrable
        _ _
  have hA : ∫ θ in (0 : ℝ)..π, (-2 / (16 * π)) * ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ) =
      (-2 / (16 * π)) * (2 * (kerrRPlus M a ^ 2 + a ^ 2)) := by
    rw [intervalIntegral.integral_const_mul, integral_area_theta]
  have hI : ∫ θ in (0 : ℝ)..π, (-16 * f * lamG) *
      (kerrCurvI M a (kerrRPlus M a) θ * ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ)) =
      -16 * f * lamG := by
    rw [intervalIntegral.integral_const_mul, integral_curvI_theta hM h, mul_one]
  have hJ : ∫ θ in (0 : ℝ)..π, (16 * f * lamP) *
      (kerrCurvJ M a (kerrRPlus M a) θ * ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ)) = 0 := by
    rw [intervalIntegral.integral_const_mul, integral_curvJ_theta hM, mul_zero]
  rw [hsplit, intervalIntegral.integral_add hiA (hiI.add hiJ),
    intervalIntegral.integral_add hiI hiJ, hA, hI, hJ, intervalIntegral.integral_const,
    smul_eq_mul]
  unfold kerrEntropy kerrHorizonArea
  field_simp
  ring

/-- **The horizon value is the limit of the actual Kerr Wald density.** For `M > 0`,
`a² ≤ M²` and `sin θ ≠ 0`, the points `(t, r, θ, ψ)` with `r > r₊` close to `r₊` lie in
`kerrDomain`, and the Wald contraction of `L` evaluated on the library's Carter-frame curvature of
`kerrMetric` there tends, as `r → r₊⁺`, to the value on `kerrHorizonFrameR` used in
`kerrWaldEntropy`. -/
theorem kerr_waldContraction_tendsto_horizon (lamG lamP f : ℝ) (hM : 0 < M)
    (h : a ^ 2 ≤ M ^ 2) {θ : ℝ} (hθ : Real.sin θ ≠ 0) (t ψ : ℝ) :
    (∀ᶠ r in 𝓝[>] (kerrRPlus M a), (![t, r, θ, ψ] : Fin 4 → ℝ) ∈ kerrDomain M a) ∧
      Tendsto (fun r => waldContraction (waldLagrangian lamG lamP f)
          ((kerrCoframe M a).frameRiemannLower ![t, r, θ, ψ]))
        (𝓝[>] (kerrRPlus M a))
        (𝓝 (waldContraction (waldLagrangian lamG lamP f) (kerrHorizonFrameR M a θ))) := by
  have hr := kerrRPlus_pos (a := a) hM
  have hdom : ∀ᶠ r in 𝓝[>] (kerrRPlus M a), (![t, r, θ, ψ] : Fin 4 → ℝ) ∈ kerrDomain M a := by
    refine eventually_nhdsWithin_of_forall fun r (hr' : kerrRPlus M a < r) => ?_
    refine ⟨?_, kerrDelta_pos_of_rPlus_lt h hr', hθ⟩
    show 0 < kerrSigma a r θ
    have : 0 < r := hr.trans hr'
    unfold kerrSigma
    positivity
  refine ⟨hdom, ?_⟩
  set g : ℝ → ℝ := fun r => -2 / (16 * π) + f * (lamG * (-16 * kerrCurvI M a r θ) +
    lamP * (16 * kerrCurvJ M a r θ)) with hg
  have heq : g =ᶠ[𝓝[>] (kerrRPlus M a)] fun r => waldContraction (waldLagrangian lamG lamP f)
      ((kerrCoframe M a).frameRiemannLower ![t, r, θ, ψ]) :=
    hdom.mono fun r hx => (kerr_waldContraction lamG lamP f hx).symm
  have hval : waldContraction (waldLagrangian lamG lamP f) (kerrHorizonFrameR M a θ) =
      g (kerrRPlus M a) := by
    unfold kerrHorizonFrameR
    rw [waldContraction_waldLagrangian_kerrFrameR]
    rfl
  have hS : kerrSigma a (kerrRPlus M a) θ ^ 3 ≠ 0 :=
    pow_ne_zero 3 (sigma_rPlus_pos hM θ).ne'
  have hc : ContinuousAt g (kerrRPlus M a) := by
    rw [hg]
    unfold kerrCurvI kerrCurvJ
    unfold kerrSigma at hS ⊢
    fun_prop (disch := exact hS)
  rw [hval]
  exact (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' heq

end Horizon

end PseudoRiemannian
