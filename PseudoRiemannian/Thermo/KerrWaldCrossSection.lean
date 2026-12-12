import PseudoRiemannian.Thermo.KerrWaldEntropy

/-!
# Kerr Wald density on any horizon cross-section

`Thermo/KerrWaldEntropy.lean` contracts the Wald tensor with the Carter-frame binormal `e⁰ ∧ e¹`.
That 2-form is the binormal of the bifurcation sphere. On any other cross-section of the horizon
(and on every cross-section of extremal Kerr) the normal plane still contains the generator `ℓ`,
a principal null direction, but the second null normal is rotated: the binormal is
`ℓ ∧ v` for some `v`, which is `e⁰ ∧ e¹ + ℓ ∧ X` with `X` in the screen `span(e², e³)`, the
**null rotation about `ℓ`**.

This file proves, at the level of the curvature table, that the Kerr Wald densities do not see the
difference.

## Main results

* `waldContractionAlong L ω R`: the Wald contraction `E^{abcd} ω_ab ω_cd` along an arbitrary
  2-form `ω` (`waldContractionAlong_waldBinormal`: for `ω = e⁰ ∧ e¹` it is `waldContraction`).
* `kerrFrameR_frameKretschmannPair_wedge`, `kerrFrameR_framePontryaginPair_wedge`,
  `frameScalar_twoFormSq_wedge`: for `ℓ_a = (1, σ, 0, 0)`, `σ = ±1` (a null covector along one of the
  two principal null directions of the Carter frame: `ℓ^a ∝ e₀ − σ e₁`, i.e. `e₀ ∓ e₁` for `σ = ±1`) and **every** covector `v`, the
  three Wald densities along `ℓ ∧ v` are `(v₁ − σ v₀)²` times their values along `e⁰ ∧ e¹`. This is
  the vanishing of `Ψ₀` and `Ψ₁` in the table.
* `kerr_waldContractionAlong_wedge`, `kerr_waldContractionAlong_wedge_gaussBonnet`,
  `kerr_waldContractionAlong_wedge_pontryagin`: hence for every *unit* binormal (`ω_ab ω^ab = −2`)
  of a normal plane containing `ℓ` the densities equal the Carter-frame values.
  `nullRotatedBinormal σ x y = ℓ ∧ (e¹ + x e² + y e³) = e⁰ ∧ e¹ + ℓ ∧ (x e² + y e³)` is an explicit
  family (`nullRotatedBinormal_zero`, `frameScalar_twoFormSq_nullRotatedBinormal`).
* `kerrWaldEntropyAlong`: the Wald integral with a binormal that varies over the cross-section;
  `kerr_waldEntropyAlong`, `kerr_waldEntropyAlong_pontryagin_eq_zero`,
  `kerr_waldEntropyAlong_gaussBonnet`: for every field of unit binormals containing `ℓ`,
  `S = A/4 + 64π² λ_G f`, Pontryagin part `0`, Gauss–Bonnet part `64π²`.
* `kerr_waldContraction_gaussBonnet_tendsto_horizon`,
  `kerr_waldContraction_pontryagin_tendsto_horizon`: the horizon limit for the bare Gauss–Bonnet
  and Pontryagin densities (the full Lagrangian is `kerr_waldContraction_tendsto_horizon`).

## Scope (what is still prose)

* The theorems are about the closed-form table at `r = r₊` (`kerrHorizonFrameR`), in a frame whose
  `e₀ ± e₁` are the principal null directions. That the curvature at a horizon point, in a regular
  frame adapted to the generator, is this table (boost invariance of the boost-weight-0 components)
  is prose.
* `kerrWaldEntropyAlong` keeps the area element `(r₊² + a²) sin θ dθ dφ` in generator coordinates
  `(θ, φ)`. That every cross-section of the (non-expanding) Kerr horizon has this area element is
  prose. What this file removes from the prose list is the binormal: no bifurcation sphere, and no
  particular cross-section, is needed for the density.
* Also prose: that the horizon generator is the repeated principal null direction `ℓ` (`σ = −1`
  for the future horizon, `σ = +1` for the past horizon; both are covered); Wald's formula itself on
  non-bifurcation cross-sections and for `a² = M²` (Jacobson–Kang–Myers); and everything in the
  scope of `Thermo/KerrWaldEntropy.lean` (constant `f`, the provisos of the horizon limit).
* "Vanishing of `Ψ₀` and `Ψ₁`" above also uses the frame-Ricci-flatness of the table (`Φ₀₀ = 0`).
-/

namespace PseudoRiemannian

open Real Filter Topology

/-! ## Wald contraction along an arbitrary 2-form -/

/-- `ω ⊗ ω`, `(ω⊗ω)_abcd = ω_ab ω_cd`. -/
def twoFormSq (ω : Fin 4 → Fin 4 → ℝ) : FrameTensor4 := fun a b c d => ω a b * ω c d

/-- **Wald contraction along `ω`**, `E^{abcd} ω_ab ω_cd` with `E = ∂L/∂R_abcd`, as the derivative of
`L` along `ω ⊗ ω`. -/
noncomputable def waldContractionAlong (L : FrameTensor4 → ℝ) (ω : Fin 4 → Fin 4 → ℝ)
    (R : FrameTensor4) : ℝ :=
  deriv (fun s : ℝ => L (R + s • twoFormSq ω)) 0

/-- Along `e⁰ ∧ e¹` it is the contraction of `Thermo/KerrWaldEntropy.lean`. -/
theorem waldContractionAlong_waldBinormal (L : FrameTensor4 → ℝ) (R : FrameTensor4) :
    waldContractionAlong L waldBinormal R = waldContraction L R := rfl

/-- The sign (orientation) of the binormal does not matter. -/
theorem waldContractionAlong_neg (L : FrameTensor4 → ℝ) (ω : Fin 4 → Fin 4 → ℝ)
    (R : FrameTensor4) : waldContractionAlong L (-ω) R = waldContractionAlong L ω R := by
  have : twoFormSq (-ω) = twoFormSq ω := by
    funext a b c d
    simp [twoFormSq]
  simp only [waldContractionAlong, this]

private theorem hasDerivAt_quadratic_aux {F : ℝ → ℝ} {A B C : ℝ}
    (hF : ∀ s, F s = A + s * B + s ^ 2 * C) : HasDerivAt F B 0 := by
  have h1 : HasDerivAt (fun s : ℝ => A + s * B) B 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const B).const_add A
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * C) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const C
  have h := h1.add h2
  rw [add_zero] at h
  rw [show F = fun s : ℝ => A + s * B + s ^ 2 * C from funext hF]
  exact h

/-- The Pontryagin contraction along `ω`, for every `R`. -/
theorem waldContractionAlong_framePontryagin (ω : Fin 4 → Fin 4 → ℝ) (R : FrameTensor4) :
    waldContractionAlong framePontryagin ω R = framePontryaginPair R (twoFormSq ω) :=
  (hasDerivAt_quadratic_aux fun s => framePontryagin_add_smul R (twoFormSq ω) s).deriv

/-- The Gauss–Bonnet contraction along `ω`, on a frame-Ricci-flat `R`. -/
theorem waldContractionAlong_frameGaussBonnet (ω : Fin 4 → Fin 4 → ℝ) {R : FrameTensor4}
    (hR : ∀ b d, frameRicci R b d = 0) :
    waldContractionAlong frameGaussBonnet ω R = 2 * frameKretschmannPair R (twoFormSq ω) :=
  (hasDerivAt_quadratic_aux fun s =>
    frameGaussBonnet_add_smul_of_ricci R (twoFormSq ω) s hR).deriv

/-- The contraction of `L = R/16π + f(λ_G 𝒢 + λ_P P)` along `ω`, on a frame-Ricci-flat `R`; the
Einstein–Hilbert part is `ω_ab ω^ab / 16π`. -/
theorem waldContractionAlong_waldLagrangian (lamG lamP f : ℝ) (ω : Fin 4 → Fin 4 → ℝ)
    {R : FrameTensor4} (hR : ∀ b d, frameRicci R b d = 0) :
    waldContractionAlong (waldLagrangian lamG lamP f) ω R =
      frameScalar (twoFormSq ω) / (16 * π) +
        f * (lamG * (2 * frameKretschmannPair R (twoFormSq ω)) +
          lamP * framePontryaginPair R (twoFormSq ω)) := by
  have h : HasDerivAt (fun s : ℝ => waldLagrangian lamG lamP f (R + s • twoFormSq ω))
      (frameScalar (twoFormSq ω) / (16 * π) +
        f * (lamG * (2 * frameKretschmannPair R (twoFormSq ω)) +
          lamP * framePontryaginPair R (twoFormSq ω))) 0 :=
    hasDerivAt_quadratic_aux
      (A := waldLagrangian lamG lamP f R)
      (C := f * (lamG * frameGaussBonnet (twoFormSq ω) + lamP * framePontryagin (twoFormSq ω)))
      fun s => by
        simp only [waldLagrangian]
        rw [frameScalar_add_smul, frameGaussBonnet_add_smul_of_ricci R (twoFormSq ω) s hR,
          framePontryagin_add_smul]
        ring
  exact h.deriv

/-! ## Binormals of normal planes containing a principal null direction -/

/-- The wedge product of two covectors, `(u ∧ v)_ab = u_a v_b − u_b v_a`. -/
def wedge (u v : Fin 4 → ℝ) (a b : Fin 4) : ℝ := u a * v b - u b * v a

/-- The covector `ℓ_a = (1, σ, 0, 0)` in the Carter frame. For `σ = ±1` it is null and points along
a principal null direction (`ℓ^a ∝ e₀ − σ e₁`). -/
def pndCovector (σ : ℝ) : Fin 4 → ℝ := ![1, σ, 0, 0]

/-- The null rotation of `e⁰ ∧ e¹` about `ℓ`: `ℓ ∧ (e¹ + x e² + y e³)`. -/
def nullRotatedBinormal (σ x y : ℝ) : Fin 4 → Fin 4 → ℝ :=
  wedge (pndCovector σ) ![0, 1, x, y]

/-- With no rotation it is the Carter binormal `e⁰ ∧ e¹`, for either principal null direction. -/
theorem nullRotatedBinormal_zero (σ : ℝ) : nullRotatedBinormal σ 0 0 = waldBinormal := by
  funext a b
  fin_cases a <;> fin_cases b <;> simp [nullRotatedBinormal, wedge, pndCovector, waldBinormal]

/-- `ω_ab ω^ab` of `ℓ ∧ v` is `−2 (v₁ − σ v₀)²`. -/
theorem frameScalar_twoFormSq_wedge {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (v : Fin 4 → ℝ) :
    frameScalar (twoFormSq (wedge (pndCovector σ) v)) = -2 * (v 1 - σ * v 0) ^ 2 := by
  rcases hσ with rfl | rfl <;>
    simp [frameScalar, frameRicci, Fin.sum_univ_four, twoFormSq, wedge, pndCovector,
      sigDiag_lorentz_apply] <;> ring

/-- Every null rotation of `e⁰ ∧ e¹` about `ℓ` is a unit binormal (`ω_ab ω^ab = −2`). -/
theorem frameScalar_twoFormSq_nullRotatedBinormal {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (x y : ℝ) :
    frameScalar (twoFormSq (nullRotatedBinormal σ x y)) = -2 := by
  rw [nullRotatedBinormal, frameScalar_twoFormSq_wedge hσ]
  simp

section Kerr

variable {M a : ℝ}

/-- **No `Ψ₀`, `Ψ₁`:** the Kretschmann pairing of the Kerr table with `(ℓ ∧ v)⊗(ℓ ∧ v)` is
`(v₁ − σ v₀)²` times its value `−8 I` on `e⁰ ∧ e¹`; all terms involving the screen components of
`v` cancel. -/
theorem kerrFrameR_frameKretschmannPair_wedge {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (v x : Fin 4 → ℝ) :
    frameKretschmannPair (kerrFrameR M a x) (twoFormSq (wedge (pndCovector σ) v)) =
      -8 * kerrCurvI M a (x 1) (x 2) * (v 1 - σ * v 0) ^ 2 := by
  rcases hσ with rfl | rfl <;>
    simp [frameKretschmannPair, Fin.sum_univ_four, twoFormSq, wedge, pndCovector,
      sigDiag_lorentz_apply, kerrFrameR, kerrFrameRUpper] <;> ring

/-- First half `η⁴ R ⋆E` of `framePontryaginPair`. -/
private noncomputable def pontryaginHalfA (R E : FrameTensor4) : ℝ :=
  ∑ p : Fin 4, ∑ q : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
    sigDiag 3 (-1) p * sigDiag 3 (-1) q * sigDiag 3 (-1) c * sigDiag 3 (-1) d *
      (R p q c d * lorentzLeftDual E p q c d)

/-- Second half `η⁴ E ⋆R` of `framePontryaginPair`. -/
private noncomputable def pontryaginHalfB (R E : FrameTensor4) : ℝ :=
  ∑ p : Fin 4, ∑ q : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
    sigDiag 3 (-1) p * sigDiag 3 (-1) q * sigDiag 3 (-1) c * sigDiag 3 (-1) d *
      (E p q c d * lorentzLeftDual R p q c d)

private theorem framePontryaginPair_eq_halves (R E : FrameTensor4) :
    framePontryaginPair R E = pontryaginHalfA R E + pontryaginHalfB R E := by
  simp only [framePontryaginPair, pontryaginHalfA, pontryaginHalfB, mul_add,
    Finset.sum_add_distrib]

private theorem halfA_pos (v x : Fin 4 → ℝ) :
    pontryaginHalfA (kerrFrameR M a x) (twoFormSq (wedge (pndCovector 1) v)) =
      8 * kerrCurvJ M a (x 1) (x 2) * (v 1 - 1 * v 0) ^ 2 := by
  simp [pontryaginHalfA, Fin.sum_univ_four, twoFormSq, wedge, pndCovector,
    sigDiag_lorentz_apply, kerrFrameR, kerrFrameRUpper, lorentzLeftDual]
  ring

private theorem halfA_neg (v x : Fin 4 → ℝ) :
    pontryaginHalfA (kerrFrameR M a x) (twoFormSq (wedge (pndCovector (-1)) v)) =
      8 * kerrCurvJ M a (x 1) (x 2) * (v 1 - (-1) * v 0) ^ 2 := by
  simp [pontryaginHalfA, Fin.sum_univ_four, twoFormSq, wedge, pndCovector,
    sigDiag_lorentz_apply, kerrFrameR, kerrFrameRUpper, lorentzLeftDual]
  ring

private theorem halfB_pos (v x : Fin 4 → ℝ) :
    pontryaginHalfB (kerrFrameR M a x) (twoFormSq (wedge (pndCovector 1) v)) =
      8 * kerrCurvJ M a (x 1) (x 2) * (v 1 - 1 * v 0) ^ 2 := by
  simp [pontryaginHalfB, Fin.sum_univ_four, twoFormSq, wedge, pndCovector,
    sigDiag_lorentz_apply, kerrFrameR, kerrFrameRUpper, lorentzLeftDual]
  ring

private theorem halfB_neg (v x : Fin 4 → ℝ) :
    pontryaginHalfB (kerrFrameR M a x) (twoFormSq (wedge (pndCovector (-1)) v)) =
      8 * kerrCurvJ M a (x 1) (x 2) * (v 1 - (-1) * v 0) ^ 2 := by
  simp [pontryaginHalfB, Fin.sum_univ_four, twoFormSq, wedge, pndCovector,
    sigDiag_lorentz_apply, kerrFrameR, kerrFrameRUpper, lorentzLeftDual]
  ring

/-- The Pontryagin pairing of the Kerr table with `(ℓ ∧ v)⊗(ℓ ∧ v)` is `(v₁ − σ v₀)²` times its
value `16 J` on `e⁰ ∧ e¹`. -/
theorem kerrFrameR_framePontryaginPair_wedge {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (v x : Fin 4 → ℝ) :
    framePontryaginPair (kerrFrameR M a x) (twoFormSq (wedge (pndCovector σ) v)) =
      16 * kerrCurvJ M a (x 1) (x 2) * (v 1 - σ * v 0) ^ 2 := by
  rw [framePontryaginPair_eq_halves]
  rcases hσ with rfl | rfl
  · rw [halfA_pos, halfB_pos]; ring
  · rw [halfA_neg, halfB_neg]; ring

private theorem sq_eq_one_of_unit {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {v : Fin 4 → ℝ}
    (hn : frameScalar (twoFormSq (wedge (pndCovector σ) v)) = -2) : (v 1 - σ * v 0) ^ 2 = 1 := by
  rw [frameScalar_twoFormSq_wedge hσ] at hn
  linarith

/-- **Gauss–Bonnet density, any unit binormal containing a principal null direction:**
`∂𝒢/∂R ·ωω = −16 I`, as for `e⁰ ∧ e¹`. -/
theorem kerr_waldContractionAlong_wedge_gaussBonnet {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {v : Fin 4 → ℝ} (hn : frameScalar (twoFormSq (wedge (pndCovector σ) v)) = -2)
    (x : Fin 4 → ℝ) :
    waldContractionAlong frameGaussBonnet (wedge (pndCovector σ) v) (kerrFrameR M a x) =
      waldContraction frameGaussBonnet (kerrFrameR M a x) := by
  rw [waldContractionAlong_frameGaussBonnet _ (kerrFrameR_frameRicci M a x),
    kerrFrameR_frameKretschmannPair_wedge hσ, sq_eq_one_of_unit hσ hn,
    waldContraction_gaussBonnet_kerrFrameR]
  ring

/-- **Pontryagin density, any unit binormal containing a principal null direction:**
`∂P/∂R ·ωω = 16 J`, as for `e⁰ ∧ e¹`. -/
theorem kerr_waldContractionAlong_wedge_pontryagin {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {v : Fin 4 → ℝ} (hn : frameScalar (twoFormSq (wedge (pndCovector σ) v)) = -2)
    (x : Fin 4 → ℝ) :
    waldContractionAlong framePontryagin (wedge (pndCovector σ) v) (kerrFrameR M a x) =
      waldContraction framePontryagin (kerrFrameR M a x) := by
  rw [waldContractionAlong_framePontryagin, kerrFrameR_framePontryaginPair_wedge hσ,
    sq_eq_one_of_unit hσ hn, waldContraction_pontryagin_kerrFrameR]
  ring

/-- **Full Wald density, any unit binormal containing a principal null direction** (in particular
every null rotation of `e⁰ ∧ e¹` about either principal null direction). -/
theorem kerr_waldContractionAlong_wedge (lamG lamP f : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {v : Fin 4 → ℝ} (hn : frameScalar (twoFormSq (wedge (pndCovector σ) v)) = -2)
    (x : Fin 4 → ℝ) :
    waldContractionAlong (waldLagrangian lamG lamP f) (wedge (pndCovector σ) v)
        (kerrFrameR M a x) =
      waldContraction (waldLagrangian lamG lamP f) (kerrFrameR M a x) := by
  rw [waldContractionAlong_waldLagrangian _ _ _ _ (kerrFrameR_frameRicci M a x),
    kerrFrameR_frameKretschmannPair_wedge hσ, kerrFrameR_framePontryaginPair_wedge hσ,
    sq_eq_one_of_unit hσ hn, hn, waldContraction_waldLagrangian_kerrFrameR]
  ring

end Kerr

/-! ## The entropy on an arbitrary cross-section -/

section Horizon

variable {M a : ℝ}

/-- The Wald integral on the Kerr horizon with a binormal `ω φ θ` that varies over the
cross-section, area element `(r₊² + a²) sin θ dθ dφ` in generator coordinates. -/
noncomputable def kerrWaldEntropyAlong (L : FrameTensor4 → ℝ)
    (ω : ℝ → ℝ → Fin 4 → Fin 4 → ℝ) (M a : ℝ) : ℝ :=
  -2 * π * ∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π,
    waldContractionAlong L (ω φ θ) (kerrHorizonFrameR M a θ) *
      ((kerrRPlus M a ^ 2 + a ^ 2) * Real.sin θ)

private theorem kerrWaldEntropyAlong_eq_of_pointwise (L : FrameTensor4 → ℝ)
    (ω : ℝ → ℝ → Fin 4 → Fin 4 → ℝ)
    (h : ∀ φ θ, waldContractionAlong L (ω φ θ) (kerrHorizonFrameR M a θ) =
      waldContraction L (kerrHorizonFrameR M a θ)) :
    kerrWaldEntropyAlong L ω M a = kerrWaldEntropy L M a := by
  unfold kerrWaldEntropyAlong kerrWaldEntropy
  congr 1
  refine intervalIntegral.integral_congr fun φ _ => ?_
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [h φ θ]

/-- **Wald integral with any binormal field containing the generator** (area element
`(r₊² + a²) sin θ dθ dφ` fixed; that it is the area element of an arbitrary cross-section is prose,
see the module scope): for every field `v φ θ` making `ℓ ∧ v` a unit binormal
(every null rotation of `e⁰ ∧ e¹` about the generator, at every point), with `ℓ` either principal
null direction, `S = A/4 + 64π² λ_G f(φ_H)` (`M > 0`, `a² ≤ M²`, extremal included). -/
theorem kerr_waldEntropyAlong (lamG lamP f : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (v : ℝ → ℝ → Fin 4 → ℝ)
    (hn : ∀ φ θ, frameScalar (twoFormSq (wedge (pndCovector σ) (v φ θ))) = -2)
    (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) :
    kerrWaldEntropyAlong (waldLagrangian lamG lamP f)
        (fun φ θ => wedge (pndCovector σ) (v φ θ)) M a =
      kerrEntropy M a + 64 * π ^ 2 * lamG * f := by
  rw [kerrWaldEntropyAlong_eq_of_pointwise _ _ fun φ θ =>
      kerr_waldContractionAlong_wedge lamG lamP f hσ (hn φ θ) _,
    kerr_waldEntropy lamG lamP f hM h]

/-- **The Pontryagin term does not contribute, with any binormal field containing the generator**
(area element fixed; see the module scope): for every field of unit binormals containing a
principal null direction, `M > 0`. It is a horizon statement for `a² ≤ M²`; for `a² > M²` it holds
trivially at the junk value `r₊ = M`. -/
theorem kerr_waldEntropyAlong_pontryagin_eq_zero {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (v : ℝ → ℝ → Fin 4 → ℝ)
    (hn : ∀ φ θ, frameScalar (twoFormSq (wedge (pndCovector σ) (v φ θ))) = -2) (hM : 0 < M) :
    kerrWaldEntropyAlong framePontryagin (fun φ θ => wedge (pndCovector σ) (v φ θ)) M a = 0 := by
  rw [kerrWaldEntropyAlong_eq_of_pointwise _ _ fun φ θ =>
      kerr_waldContractionAlong_wedge_pontryagin hσ (hn φ θ) _,
    kerr_waldEntropy_pontryagin_eq_zero hM]

/-- **The Gauss–Bonnet term gives `64π²` with any binormal field containing the generator**
(area element fixed; see the module scope), `M > 0`, `a² ≤ M²`. -/
theorem kerr_waldEntropyAlong_gaussBonnet {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (v : ℝ → ℝ → Fin 4 → ℝ)
    (hn : ∀ φ θ, frameScalar (twoFormSq (wedge (pndCovector σ) (v φ θ))) = -2)
    (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) :
    kerrWaldEntropyAlong frameGaussBonnet (fun φ θ => wedge (pndCovector σ) (v φ θ)) M a =
      64 * π ^ 2 := by
  rw [kerrWaldEntropyAlong_eq_of_pointwise _ _ fun φ θ =>
      kerr_waldContractionAlong_wedge_gaussBonnet hσ (hn φ θ) _,
    kerr_waldEntropy_gaussBonnet hM h]

/-! ## Horizon limits of the bare densities -/

/-- **Horizon limit of the Gauss–Bonnet density:** for `M > 0`, `a² ≤ M²`, `sin θ ≠ 0`, the
Gauss–Bonnet Wald density of the library's Kerr curvature tends to its value on
`kerrHorizonFrameR` as `r → r₊⁺` (the points lie in `kerrDomain` eventually,
`kerr_waldContraction_tendsto_horizon`). -/
theorem kerr_waldContraction_gaussBonnet_tendsto_horizon (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2)
    {θ : ℝ} (hθ : Real.sin θ ≠ 0) (t ψ : ℝ) :
    Tendsto (fun r => waldContraction frameGaussBonnet
        ((kerrCoframe M a).frameRiemannLower ![t, r, θ, ψ]))
      (𝓝[>] (kerrRPlus M a))
      (𝓝 (waldContraction frameGaussBonnet (kerrHorizonFrameR M a θ))) := by
  obtain ⟨hdom, ht⟩ := kerr_waldContraction_tendsto_horizon 1 0 1 hM h hθ t ψ
  have heq : (fun r => waldContraction (waldLagrangian 1 0 1)
        ((kerrCoframe M a).frameRiemannLower ![t, r, θ, ψ]) + 2 / (16 * π)) =ᶠ[𝓝[>] (kerrRPlus M a)]
      fun r => waldContraction frameGaussBonnet
        ((kerrCoframe M a).frameRiemannLower ![t, r, θ, ψ]) :=
    hdom.mono fun r hx => by
      simp only
      rw [kerr_waldContraction 1 0 1 hx, kerr_waldContraction_gaussBonnet hx]
      ring
  have hval : waldContraction frameGaussBonnet (kerrHorizonFrameR M a θ) =
      waldContraction (waldLagrangian 1 0 1) (kerrHorizonFrameR M a θ) + 2 / (16 * π) := by
    unfold kerrHorizonFrameR
    rw [waldContraction_gaussBonnet_kerrFrameR, waldContraction_waldLagrangian_kerrFrameR]
    ring
  rw [hval]
  exact (ht.add_const _).congr' heq

/-- **Horizon limit of the Pontryagin density:** for `M > 0`, `a² ≤ M²`, `sin θ ≠ 0`, the
Pontryagin Wald density `16 J` of the library's Kerr curvature tends to its value on
`kerrHorizonFrameR` as `r → r₊⁺`. -/
theorem kerr_waldContraction_pontryagin_tendsto_horizon (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2)
    {θ : ℝ} (hθ : Real.sin θ ≠ 0) (t ψ : ℝ) :
    Tendsto (fun r => waldContraction framePontryagin
        ((kerrCoframe M a).frameRiemannLower ![t, r, θ, ψ]))
      (𝓝[>] (kerrRPlus M a))
      (𝓝 (waldContraction framePontryagin (kerrHorizonFrameR M a θ))) := by
  obtain ⟨hdom, ht⟩ := kerr_waldContraction_tendsto_horizon 0 1 1 hM h hθ t ψ
  have heq : (fun r => waldContraction (waldLagrangian 0 1 1)
        ((kerrCoframe M a).frameRiemannLower ![t, r, θ, ψ]) + 2 / (16 * π)) =ᶠ[𝓝[>] (kerrRPlus M a)]
      fun r => waldContraction framePontryagin
        ((kerrCoframe M a).frameRiemannLower ![t, r, θ, ψ]) :=
    hdom.mono fun r hx => by
      simp only
      rw [kerr_waldContraction 0 1 1 hx, kerr_waldContraction_pontryagin hx]
      ring
  have hval : waldContraction framePontryagin (kerrHorizonFrameR M a θ) =
      waldContraction (waldLagrangian 0 1 1) (kerrHorizonFrameR M a θ) + 2 / (16 * π) := by
    unfold kerrHorizonFrameR
    rw [waldContraction_pontryagin_kerrFrameR, waldContraction_waldLagrangian_kerrFrameR]
    ring
  rw [hval]
  exact (ht.add_const _).congr' heq

end Horizon

end PseudoRiemannian
