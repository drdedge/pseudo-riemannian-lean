import PseudoRiemannian.Matter.DoubleDualRiemann.FLRW
import PseudoRiemannian.Matter.ScalarTensorFLRW

/-!
# The Fab Four on FLRW with the lapse kept: reduction, constraint and the self-tuning vacuum

Programme F (research branch). The four "Fab Four" terms of Charmousis–Copeland–Padilla–Saffin
(arXiv:1106.2000, 1112.4866)

* John   `V_J(φ) G^{μν} ∂_μφ ∂_νφ`,
* Paul   `V_P(φ) P^{μναβ} ∂_μφ ∂_αφ ∇_ν∇_βφ`,
* George `V_G(φ) R`,
* Ringo  `V_R(φ) 𝒢` (Gauss–Bonnet),

evaluated on the FLRW metric with lapse `ds² = -N(t)² dt² + a(t)² γ_k` and a homogeneous scalar.

## 1. Covariant → reduced Lagrangians (boundary terms explicit)
`√(-g) = N a³` per unit comoving volume. John and Paul reduce **pointwise** (no integration by
parts: neither `G^{00}` nor `P^{0i0j}` contains second time derivatives); George and
Ringo reduce up to
the exact total derivatives `d/dt(6 V_G a² ȧ / N)` and `d/dt(8 V_R (ȧ/N)((ȧ/N)² +
3k))`, which are the
`V_G`-weighted Gibbons–Hawking–York and `V_R`-weighted Myers boundary terms. The reduced
Lagrangians are the library's `stLagrangian*` (`Matter/ScalarTensorFLRW.lean`).

**Sign convention.** The library's `doubleDualRiemann` satisfies `P^{μν}{}_{μ}{}^{β} = -G^{νβ}`
(checked in `research/verification/F01_fab_four_minisuperspace.py`, C2), i.e. it is minus the
double dual used by CCPS. Hence the CCPS Paul Lagrangian is `-stLagrangianP`; `fabFourLagrangian`
below uses the CCPS sign, so that its constraint reproduces the printed Hamiltonian of
Copeland–Padilla–Saffin (arXiv:1208.3373).

## 2. The lapse (Friedmann) constraint
`∂L/∂N = -a³ ℋ(ψ, H, K)` with `H = ȧ/(N a)`, `ψ = φ̇/N`, `K = k/a²`, for every `N ≠ 0`, where `ℋ` is
`fabFourHamiltonian` (= `ℋ_J + ℋ_P + ℋ_G + ℋ_R` of 1208.3373).

## 3. The self-tuning vacuum `ȧ² = -k`, `ä = 0`
* the scalar Euler–Lagrange expression of each term vanishes identically there, for any `φ(t)`
  (`*_scalarEL_vacuum`);
* `ℋ = -6 (V_P u³ - V_J u² + V_G' u)`, `u = H φ̇`, and Ringo drops out
(`fabFourHamiltonian_vacuum`);
* for `k = 0` (Minkowski, `H = 0`) the constraint is identically `0`: no exact Minkowski self-tuning
  vacuum with homogeneous `φ` absorbs `ρ_Λ ≠ 0` (`fabFour_no_minkowski_selftuning`);
* a jump of `φ̇` at fixed `(a, ȧ, φ)` changes `a³ ℋ` by exactly `ȧ` times the jump of the momentum
  `p_a = ∂L/∂ȧ` (`fabFour_vacuum_jump_identity`), which gives the junction condition
  `[p_a] = -a³ Δρ_Λ/ȧ` for a vacuum-energy step (`fabFour_vacuum_momentum_jump`);
* fold condition and the one-sided range of John + George (`vacuumScreening_*`).

## 4. Algebraic core of the stealth-Kerr scalar sector (Programme F-06)
`stealth_effective_coupling`: from the linearised trace equation `V_G δR = 3 V_G' □δφ` and the
linearised scalar equation `V_G' δR + V_R'' 𝒢 δφ = 0`, `□δφ = -(V_G V_R''/(3 V_G'²)) 𝒢 δφ`.
The derivation of the two linear equations is prose
(`research/programmes/F/notes/F06_bh_compatibility.md`).
-/

namespace PseudoRiemannian

namespace Horndeski

open scoped ContDiff

/-! ## 1. Covariant → reduced Lagrangians -/

section Reduction

variable {a N : ℝ → ℝ} {k : ℝ} {ha : ContDiff ℝ 2 a} {hN : ContDiff ℝ 2 N}

/-- **John.** `√(-g) V_J G^{μν} ∂_μφ ∂_νφ = stLagrangianG` pointwise on FLRW with lapse. -/
theorem fabFour_john_reduction {φ VJ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) (hφ : DifferentiableAt ℝ φ (x 0)) :
    N (x 0) * a (x 0) ^ 3 * (VJ (φ (x 0)) *
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        (flrwLapseMetric a N k ha hN).toMetricField.einsteinUpper μ ν x *
          partialDeriv μ (fun y => φ (y 0)) x * partialDeriv ν (fun y => φ (y 0)) x) =
      stLagrangianG k (VJ (φ (x 0))) (a (x 0)) (deriv a (x 0)) (φ (x 0)) (deriv φ (x 0))
        (N (x 0)) := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  rw [flrwLapse_einstein_gradPhi_sq hx hφ]
  unfold stLagrangianG
  field_simp

/-- **Paul** (library sign of the double dual). `√(-g) V_P P^{μναβ} ∂_μφ ∂_αφ ∇_ν∇_βφ =
stLagrangianP` pointwise on FLRW with lapse. The CCPS Paul term is the negative of this. -/
theorem fabFour_paul_reduction {φ VP : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) (hφ : DifferentiableAt ℝ φ (x 0)) :
    N (x 0) * a (x 0) ^ 3 * (VP (φ (x 0)) *
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        (flrwLapseMetric a N k ha hN).toMetricField.doubleDualRiemann μ ν α β x *
          partialDeriv μ (fun y => φ (y 0)) x *
          partialDeriv α (fun y => φ (y 0)) x *
          (flrwLapseMetric a N k ha hN).toMetricField.hessian (fun y => φ (y 0)) ν β x) =
      stLagrangianP k (VP (φ (x 0))) (a (x 0)) (deriv a (x 0)) (φ (x 0)) (deriv φ (x 0))
        (N (x 0)) := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  rw [flrwLapse_doubleDual_gradPhi_hessPhi hx hφ]
  unfold stLagrangianP
  field_simp

/-- **George.** `√(-g) V_G(φ) R = d/dt (6 V_G a² ȧ / N) + stLagrangianR` on FLRW with lapse: the
reduced Lagrangian is exact once the (`V_G`-weighted Gibbons–Hawking–York) boundary
term is removed. -/
theorem fabFour_george_reduction {φ VG : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) (hφ : ContDiff ℝ 1 φ)
    (hVG : ContDiff ℝ 1 VG) :
    N (x 0) * a (x 0) ^ 3 * (VG (φ (x 0)) *
        (flrwLapseMetric a N k ha hN).toMetricField.scalarCurvature x) =
      deriv (fun s => 6 * VG (φ s) * a s ^ 2 * deriv a s / N s) (x 0) +
        stLagrangianR k (VG (φ (x 0))) (deriv VG (φ (x 0))) (a (x 0)) (deriv a (x 0)) (φ (x 0))
          (deriv φ (x 0)) (N (x 0)) := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have h := st_R_totalDeriv_reduction k (x 0) ha hN hφ hVG ha0 hN0
  have h2 : iteratedDeriv 2 a (x 0) = deriv (deriv a) (x 0) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2] at h
  rw [flrwLapse_scalarCurvature hx, ← h]
  ring

/-- **Ringo.** `√(-g) V_R(φ) 𝒢 = d/dt (8 V_R (ȧ/N)((ȧ/N)² + 3k)) + stLagrangianGB` on FLRW with
lapse: exact once the (`V_R`-weighted Myers) boundary term is removed. -/
theorem fabFour_ringo_reduction {φ VR : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) (hφ : ContDiff ℝ 1 φ)
    (hVR : ContDiff ℝ 1 VR) :
    N (x 0) * a (x 0) ^ 3 * (VR (φ (x 0)) *
        (flrwLapseMetric a N k ha hN).toMetricField.gaussBonnetDensity x) =
      deriv (fun s => 8 * VR (φ s) * (deriv a s / N s) * ((deriv a s / N s) ^ 2 + 3 * k)) (x 0) +
        stLagrangianGB k (deriv VR (φ (x 0))) (a (x 0)) (deriv a (x 0)) (φ (x 0))
          (deriv φ (x 0)) (N (x 0)) := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have h := st_GB_totalDeriv_reduction k (x 0) ha hN hφ hVR hN0
  have hv := flrwLapse_vol_gaussBonnetDensity hx
  rw [← h, ← hv]
  ring

end Reduction

/-! ## 2. The Fab Four reduced Lagrangian and the lapse constraint -/

/-- The reduced Fab Four Lagrangian with lapse, in the CCPS sign convention (Paul enters as
`-stLagrangianP`, see the module docstring). Arguments: curvature `k`, potentials
`V_J, V_P, V_G, V_G', V_R'` evaluated at `φ`, scale factor and velocity, scalar and
velocity, lapse. -/
noncomputable def fabFourLagrangian (k VJ VP VG VG' VR' a adot φ φdot N : ℝ) : ℝ :=
  stLagrangianG k VJ a adot φ φdot N - stLagrangianP k VP a adot φ φdot N +
    stLagrangianR k VG VG' a adot φ φdot N + stLagrangianGB k VR' a adot φ φdot N

/-- The Fab Four Hamiltonian density `ℋ = ℋ_J + ℋ_P + ℋ_G + ℋ_R` of Copeland–Padilla–Saffin
(arXiv:1208.3373), as a function of `ψ = φ̇/N`, `H = ȧ/(N a)` and `K = k/a²`. The constraint with
matter is `ℋ + ρ = 0`. -/
def fabFourHamiltonian (VJ VP VG VG' VR' ψ H K : ℝ) : ℝ :=
  3 * VJ * ψ ^ 2 * (3 * H ^ 2 + K) - 3 * VP * ψ ^ 3 * H * (5 * H ^ 2 + 3 * K) -
    6 * VG * (H ^ 2 + K) - 6 * H * VG' * ψ - 24 * VR' * ψ * H * (H ^ 2 + K)

/-- **Lapse constraint, lapse kept.** For every `N ≠ 0`,
`∂L/∂N = -a³ ℋ(φ̇/N, ȧ/(N a), k/a²)`; at `N = 1` this is the Friedmann equation of the Fab Four. -/
theorem hasDerivAt_fabFourLagrangian_N (k VJ VP VG VG' VR' a adot φ φdot N : ℝ)
    (ha : a ≠ 0) (hN : N ≠ 0) :
    HasDerivAt (fun n => fabFourLagrangian k VJ VP VG VG' VR' a adot φ φdot n)
      (-(a ^ 3) * fabFourHamiltonian VJ VP VG VG' VR' (φdot / N) (adot / (N * a)) (k / a ^ 2))
      N := by
  have hJ := hasDerivAt_stLagrangianG_N k VJ a adot φ φdot N ha hN
  have hP := hasDerivAt_stLagrangianP_N k VP a adot φ φdot N ha hN
  have hG := hasDerivAt_stLagrangianR_N k VG VG' a adot φ φdot N ha hN
  have hR := hasDerivAt_stLagrangianGB_N k VR' a adot φ φdot N ha hN
  dsimp only at hJ hP hG hR
  have h := ((hJ.sub hP).add hG).add hR
  unfold fabFourLagrangian
  convert h using 1
  unfold fabFourHamiltonian
  ring

/-! ## 3. The self-tuning vacuum -/

/-- On the self-tuning vacuum `K = -H²` (`ȧ² = -k`) the Hamiltonian density is
`-6 (V_P u³ - V_J u² + V_G' u)` with `u = H ψ`; Ringo does not contribute. -/
theorem fabFourHamiltonian_vacuum (VJ VP VG VG' VR' ψ H : ℝ) :
    fabFourHamiltonian VJ VP VG VG' VR' ψ H (-H ^ 2) =
      -6 * (VP * (H * ψ) ^ 3 - VJ * (H * ψ) ^ 2 + VG' * (H * ψ)) := by
  unfold fabFourHamiltonian
  ring

/-- Ringo's contribution to the Hamiltonian vanishes on the vacuum for every `V_R'`, `ψ`, `H`. -/
theorem ringo_hamiltonian_vacuum (VJ VP VG VG' VR₁ VR₂ ψ H : ℝ) :
    fabFourHamiltonian VJ VP VG VG' VR₁ ψ H (-H ^ 2) =
      fabFourHamiltonian VJ VP VG VG' VR₂ ψ H (-H ^ 2) := by
  rw [fabFourHamiltonian_vacuum, fabFourHamiltonian_vacuum]

/-- For `k = 0` the vacuum is Minkowski (`H = 0`, `K = 0`) and the Fab Four Hamiltonian vanishes
identically, whatever `φ̇`. -/
theorem fabFourHamiltonian_minkowski (VJ VP VG VG' VR' ψ : ℝ) :
    fabFourHamiltonian VJ VP VG VG' VR' ψ 0 0 = 0 := by
  unfold fabFourHamiltonian
  ring

/-- **No exact Minkowski self-tuning (k = 0).** If the constraint `ℋ + ρ = 0` holds on an exact
Minkowski state with homogeneous scalar, then `ρ = 0`: the Fab Four cannot absorb a non-zero
vacuum energy on the exact flat vacuum. -/
theorem fabFour_no_minkowski_selftuning (VJ VP VG VG' VR' ψ ρ : ℝ)
    (h : fabFourHamiltonian VJ VP VG VG' VR' ψ 0 0 + ρ = 0) : ρ = 0 := by
  rw [fabFourHamiltonian_minkowski] at h
  linarith

/-- The vacuum screening function `ρ(u) = 6 (V_P u³ - V_J u² + V_G' u)`: on the vacuum the
constraint is `ρ_Λ + ρ_m = ρ(u)` at `u = H φ̇`. -/
def vacuumScreening (VJ VP VG' u : ℝ) : ℝ := 6 * (VP * u ^ 3 - VJ * u ^ 2 + VG' * u)

theorem fabFourHamiltonian_vacuum_eq_neg_screening (VJ VP VG VG' VR' ψ H : ℝ) :
    fabFourHamiltonian VJ VP VG VG' VR' ψ H (-H ^ 2) = -vacuumScreening VJ VP VG' (H * ψ) := by
  rw [fabFourHamiltonian_vacuum]
  unfold vacuumScreening
  ring

/-- **Fold condition.** `dρ/du = 6 S` with `S = V_G' - 2 V_J u + 3 V_P u²`: the vacuum value of `u`
follows a continuously varying `ρ` (implicit function theorem) exactly where `S ≠ 0`. -/
theorem hasDerivAt_vacuumScreening (VJ VP VG' u : ℝ) :
    HasDerivAt (fun v => vacuumScreening VJ VP VG' v)
      (6 * (VG' - 2 * VJ * u + 3 * VP * u ^ 2)) u := by
  unfold vacuumScreening
  have h1 := ((hasDerivAt_id' u).fun_pow 3).const_mul VP
  have h2 := ((hasDerivAt_id' u).fun_pow 2).const_mul VJ
  have h3 := (hasDerivAt_id' u).const_mul VG'
  convert ((h1.sub h2).add h3).const_mul 6 using 1
  simp only [Nat.cast_ofNat]
  ring

/-- **John + George screens one side only.** Without Paul (`V_P = 0`) and with `V_J > 0`, the
vacuum can absorb only `ρ ≤ 3 V_G'² / (2 V_J)` at a given value of `φ`. -/
theorem vacuumScreening_le_of_noPaul {VJ : ℝ} (VG' u : ℝ) (hJ : 0 < VJ) :
    vacuumScreening VJ 0 VG' u ≤ 3 * VG' ^ 2 / (2 * VJ) := by
  unfold vacuumScreening
  rw [← sub_nonneg]
  have hJ' : (2 * VJ) ≠ 0 := by positivity
  have : 3 * VG' ^ 2 / (2 * VJ) - 6 * (0 * u ^ 3 - VJ * u ^ 2 + VG' * u) =
      3 * (VG' - 2 * VJ * u) ^ 2 / (2 * VJ) := by
    field_simp
    ring
  rw [this]
  positivity

/-- Mirror statement for `V_J < 0`: only `ρ ≥ 3 V_G'² / (2 V_J)` can be absorbed. -/
theorem le_vacuumScreening_of_noPaul {VJ : ℝ} (VG' u : ℝ) (hJ : VJ < 0) :
    3 * VG' ^ 2 / (2 * VJ) ≤ vacuumScreening VJ 0 VG' u := by
  unfold vacuumScreening
  rw [← sub_nonneg]
  have hJ' : VJ ≠ 0 := ne_of_lt hJ
  have : 6 * (0 * u ^ 3 - VJ * u ^ 2 + VG' * u) - 3 * VG' ^ 2 / (2 * VJ) =
      3 * (VG' - 2 * VJ * u) ^ 2 / (2 * (-VJ)) := by
    field_simp
    ring
  rw [this]
  have : 0 < 2 * (-VJ) := by linarith
  positivity

/-- The scale-factor momentum `p_a = ∂L/∂ȧ` of `fabFourLagrangian` at unit lapse. -/
def fabFourMomentumA (k VJ VP VG VG' VR' a adot φdot : ℝ) : ℝ :=
  6 * VJ * a * adot * φdot ^ 2 - 3 * VP * (3 * adot ^ 2 + k) * φdot ^ 3 -
    12 * VG * a * adot - 6 * VG' * a ^ 2 * φdot - 24 * VR' * φdot * (adot ^ 2 + k)

theorem hasDerivAt_fabFourLagrangian_adot (k VJ VP VG VG' VR' a adot φ φdot : ℝ) :
    HasDerivAt (fun x => fabFourLagrangian k VJ VP VG VG' VR' a x φ φdot 1)
      (fabFourMomentumA k VJ VP VG VG' VR' a adot φdot) adot := by
  have hJ := stLagrangianG_dL_dadot k VJ a adot φ φdot 1
  have hP := stLagrangianP_dL_dadot k VP a adot φ φdot 1
  have hG := stLagrangianR_dL_dadot k VG VG' a adot φ φdot 1
  have hR := stLagrangianGB_dL_dadot k VR' a adot φ φdot 1
  have h := ((hJ.sub hP).add hG).add hR
  unfold fabFourLagrangian
  convert h using 1
  unfold fabFourMomentumA
  ring

/-- **Jump identity on the vacuum.** At fixed `(a, ȧ, φ)` with `ȧ² = -k`, the energy
`E = -∂L/∂N|_{N=1} = a³ ℋ` and the momentum `p_a` change together under any change of `φ̇`:
`a³ (ℋ(φ̇₁) - ℋ(φ̇₀)) = ȧ (p_a(φ̇₁) - p_a(φ̇₀))`. Consequently a jump of `φ̇` that
keeps the constraint
`a³ ℋ = -a³ ρ` through a step `Δρ` produces `[p_a] = -a³ Δρ / ȧ ≠ 0`. -/
theorem fabFour_vacuum_jump_identity (k VJ VP VG VG' VR' a adot x₀ x₁ : ℝ) (ha : a ≠ 0)
    (hvac : adot ^ 2 + k = 0) :
    a ^ 3 * (fabFourHamiltonian VJ VP VG VG' VR' x₁ (adot / a) (k / a ^ 2) -
        fabFourHamiltonian VJ VP VG VG' VR' x₀ (adot / a) (k / a ^ 2)) =
      adot * (fabFourMomentumA k VJ VP VG VG' VR' a adot x₁ -
        fabFourMomentumA k VJ VP VG VG' VR' a adot x₀) := by
  have hk : k = -adot ^ 2 := by linarith
  subst hk
  unfold fabFourHamiltonian fabFourMomentumA
  field_simp
  ring

/-- Consequence of `fabFour_vacuum_jump_identity`: if the constraint holds before and after a
jump of `φ̇` while `(a, ȧ, φ)` stay on the vacuum and the vacuum energy steps from
`ρ₀` to `ρ₁`, then
the momentum `p_a` jumps by `-a³ (ρ₁ - ρ₀)/ȧ`. This is the junction condition of the scale-factor
equation: the resulting `δ(t - t⋆)` is balanced exactly by the `δ`-function pressure
`p = -(ρ₁ - ρ₀) δ(t - t⋆)/(3H)` that matter conservation assigns to the step (CCPS note
that the pressure is δ-localised, arXiv:1112.4866 §III; the coefficient is fixed by conservation), so the
CCPS jump rule is consistent; it needs `ȧ ≠ 0`. -/
theorem fabFour_vacuum_momentum_jump (k VJ VP VG VG' VR' a adot x₀ x₁ ρ₀ ρ₁ : ℝ) (ha : a ≠ 0)
    (hadot : adot ≠ 0) (hvac : adot ^ 2 + k = 0)
    (h₀ : fabFourHamiltonian VJ VP VG VG' VR' x₀ (adot / a) (k / a ^ 2) + ρ₀ = 0)
    (h₁ : fabFourHamiltonian VJ VP VG VG' VR' x₁ (adot / a) (k / a ^ 2) + ρ₁ = 0) :
    fabFourMomentumA k VJ VP VG VG' VR' a adot x₁ - fabFourMomentumA k VJ VP VG VG' VR' a adot x₀ =
      -(a ^ 3 * (ρ₁ - ρ₀)) / adot := by
  have hj := fabFour_vacuum_jump_identity k VJ VP VG VG' VR' a adot x₀ x₁ ha hvac
  rw [eq_div_iff hadot]
  have : fabFourHamiltonian VJ VP VG VG' VR' x₁ (adot / a) (k / a ^ 2) -
      fabFourHamiltonian VJ VP VG VG' VR' x₀ (adot / a) (k / a ^ 2) = -(ρ₁ - ρ₀) := by linarith
  rw [this] at hj
  linarith

/-! ### Scalar equations on the vacuum (from the library's unit-lapse Euler–Lagrange theorems) -/

section ScalarVacuum

variable (k : ℝ) {a φ : ℝ → ℝ} (t : ℝ)

/-- John's scalar Euler–Lagrange expression vanishes on the vacuum `ȧ² + k = 0`, `ä = 0`, for any
`φ(t)` and any `V_J`. -/
theorem john_scalarEL_vacuum {VJ : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hφ : ContDiff ℝ 2 φ)
    (hVJ : ContDiff ℝ 1 VJ) (hat : a t ≠ 0) (hvac : deriv a t ^ 2 + k = 0)
    (hacc : iteratedDeriv 2 a t = 0) :
    eulerLagrange
      (fun s => deriv (fun x => stLagrangianG k (VJ x) (a s) (deriv a s) x (deriv φ s) 1) (φ s))
      (fun s => deriv (fun x => stLagrangianG k (VJ (φ s)) (a s) (deriv a s) (φ s) x 1)
        (deriv φ s)) t = 0 := by
  have h := stLagrangianG_EL_phi k t ha hφ hVJ hat
  dsimp only at h
  rw [h, hacc]
  have hk : k = -deriv a t ^ 2 := by linarith
  rw [hk]
  field_simp
  ring

/-- Paul's scalar Euler–Lagrange expression vanishes on the vacuum, for any `φ(t)` and `V_P`. -/
theorem paul_scalarEL_vacuum {VP : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hφ : ContDiff ℝ 2 φ)
    (hVP : ContDiff ℝ 1 VP) (hat : a t ≠ 0) (hvac : deriv a t ^ 2 + k = 0)
    (hacc : iteratedDeriv 2 a t = 0) :
    eulerLagrange
      (fun s => deriv (fun x => stLagrangianP k (VP x) (a s) (deriv a s) x (deriv φ s) 1) (φ s))
      (fun s => deriv (fun x => stLagrangianP k (VP (φ s)) (a s) (deriv a s) (φ s) x 1)
        (deriv φ s)) t = 0 := by
  have h := stLagrangianP_EL_phi k t ha hφ hVP hat
  dsimp only at h
  rw [h, hacc]
  have hk : k = -deriv a t ^ 2 := by linarith
  rw [hk]
  field_simp
  ring

/-- George's scalar Euler–Lagrange expression (`= -V_G' a³ R`) vanishes on the vacuum. -/
theorem george_scalarEL_vacuum {VG : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hφ : ContDiff ℝ 1 φ)
    (hVG : ContDiff ℝ 2 VG) (hat : a t ≠ 0) (hvac : deriv a t ^ 2 + k = 0)
    (hacc : iteratedDeriv 2 a t = 0) :
    eulerLagrange
      (fun s => deriv (fun x => stLagrangianR k (VG x) (deriv VG x) (a s) (deriv a s) x
        (deriv φ s) 1) (φ s))
      (fun s => deriv (fun x => stLagrangianR k (VG (φ s)) (deriv VG (φ s)) (a s) (deriv a s)
        (φ s) x 1) (deriv φ s)) t = 0 := by
  have h := stLagrangianR_EL_phi k t ha hφ hVG hat
  dsimp only at h
  rw [h, hacc]
  have hk : k = -deriv a t ^ 2 := by linarith
  rw [hk]
  field_simp
  ring

/-- Ringo's scalar Euler–Lagrange expression (`= -V_R' a³ 𝒢`) vanishes on the vacuum. -/
theorem ringo_scalarEL_vacuum {VR : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hφ : ContDiff ℝ 1 φ)
    (hVR : ContDiff ℝ 2 VR) (hat : a t ≠ 0) (hvac : deriv a t ^ 2 + k = 0)
    (hacc : iteratedDeriv 2 a t = 0) :
    eulerLagrange
      (fun s => deriv (fun x => stLagrangianGB k (deriv VR x) (a s) (deriv a s) x (deriv φ s) 1)
        (φ s))
      (fun s => deriv (fun x => stLagrangianGB k (deriv VR (φ s)) (a s) (deriv a s) (φ s) x 1)
        (deriv φ s)) t = 0 := by
  have h := stLagrangianGB_EL_phi k t ha hφ hVR hat
  dsimp only at h
  rw [h, hacc]
  have hk : k = -deriv a t ^ 2 := by linarith
  rw [hk]
  field_simp
  ring

end ScalarVacuum

/-! ## 4. Algebraic core of the stealth-Kerr scalar sector -/

/-- **Effective Gauss–Bonnet coupling on a stealth Ricci-flat background.** Around a Ricci-flat
metric with constant scalar `φ₀` (so `V_R'(φ₀) = 0`), the linearised trace of the metric equation is
`V_G δR = 3 V_G' □δφ` and the linearised scalar equation is `V_G' δR + V_R'' 𝒢 δφ =
0` (John and Paul
do not contribute at linear order). If `V_G' ≠ 0` these give the closed Klein–Gordon equation
`□δφ = -η_eff 𝒢 δφ` with `η_eff = V_G V_R'' / (3 V_G'²)`. -/
theorem stealth_effective_coupling (VG VG' VR'' GB dR boxdφ dφ : ℝ) (hVG' : VG' ≠ 0)
    (htrace : VG * dR = 3 * VG' * boxdφ) (hscalar : VG' * dR + VR'' * GB * dφ = 0) :
    boxdφ = -(VG * VR'' / (3 * VG' ^ 2)) * GB * dφ := by
  have h3 : 3 * VG' ^ 2 * boxdφ + VG * VR'' * GB * dφ = 0 := by
    linear_combination VG * hscalar - VG' * htrace
  field_simp
  linear_combination h3

/-- **Degenerate case `V_G' = 0`.** Without the George mixing the linearised scalar equation on a
stealth Ricci-flat background has no derivative term at all: it is the algebraic constraint
`V_R'' 𝒢 δφ = 0`. -/
theorem stealth_degenerate (VR'' GB dR dφ : ℝ) (hscalar : 0 * dR + VR'' * GB * dφ = 0) :
    VR'' * GB * dφ = 0 := by
  simpa using hscalar

/-- **Existence of the stealth branch.** On a background where the Gauss–Bonnet density does not
vanish, the constant-scalar scalar equation `V_G'(φ₀) R + V_R'(φ₀) 𝒢 = 0` with `R = 0` forces
`V_R'(φ₀) = 0`. -/
theorem stealth_requires_ringo_critical (VG' VR' GB : ℝ) (hGB : GB ≠ 0)
    (h : VG' * 0 + VR' * GB = 0) : VR' = 0 := by
  have : VR' * GB = 0 := by simpa using h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact h1
  · exact absurd h1 hGB

end Horndeski

end PseudoRiemannian
