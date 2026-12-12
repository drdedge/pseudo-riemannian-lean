import PseudoRiemannian.Solutions.PPWave
import PseudoRiemannian.Basic.Geodesic

/-!
# Geodesic equations of pp-waves and plane waves (Programme J, item J-01)

For `ds² = H(u, x, y) du² + 2 du dv + dx² + dy²` (`ppWave H`, coordinates `(u, v, x, y)`), the
geodesic equations reduce to

* `u'' = 0` (so `u` is an affine parameter up to scale),
* `x'' = ½ ∂ₓH · u'²`, `y'' = ½ ∂ᵧH · u'²`,
* `v'' = −(½ ∂ᵤH u'² + ∂ₓH u' x' + ∂ᵧH u' y')`

(`ppWave_isGeodesicAt_iff`; valid for every profile `H`, no smoothness needed, because the library
Christoffel symbols of `ppWave H` are exact for all `H`). For the plus-polarised plane wave
`H = A(u)(x² − y²)` the transverse equations are **linear**:
`x'' = A(u) u'² x`, `y'' = −A(u) u'² y` (`planeWave_isGeodesicAt_iff`). Linearity means the
transverse separation of two geodesics with the same `u(s)` obeys the same equation: this is the
exact (not linearised) geodesic deviation / Jacobi equation `ξ'' = −E ξ` with the tidal tensor
`E = −A diag(1, −1)` of `PseudoRiemannian.Waves.InvariantBlindness` (`planeWave_tidal_22`).
-/

namespace PseudoRiemannian

/-- **Geodesic equations of a pp-wave.** -/
theorem ppWave_isGeodesicAt_iff (H : ℝ → ℝ → ℝ → ℝ) (γ : ℝ → Fin 4 → ℝ) (s : ℝ) :
    (ppWave H).IsGeodesicAt γ s ↔
      curveAcc γ 0 s = 0 ∧
      curveAcc γ 1 s + ((1 / 2 : ℝ) * partialDeriv 0 (ppWaveProfile H) (γ s) * curveVel γ 0 s ^ 2 +
        partialDeriv 2 (ppWaveProfile H) (γ s) * curveVel γ 0 s * curveVel γ 2 s +
        partialDeriv 3 (ppWaveProfile H) (γ s) * curveVel γ 0 s * curveVel γ 3 s) = 0 ∧
      curveAcc γ 2 s = (1 / 2 : ℝ) * partialDeriv 2 (ppWaveProfile H) (γ s) * curveVel γ 0 s ^ 2 ∧
      curveAcc γ 3 s = (1 / 2 : ℝ) * partialDeriv 3 (ppWaveProfile H) (γ s) * curveVel γ 0 s ^ 2 := by
  unfold MetricField.IsGeodesicAt
  have h : ∀ lam : Fin 4, (∑ μ : Fin 4, ∑ ν : Fin 4,
      (ppWave H).christoffel lam μ ν (γ s) * curveVel γ μ s * curveVel γ ν s) =
      match lam with
      | 1 => (1 / 2 : ℝ) * partialDeriv 0 (ppWaveProfile H) (γ s) * curveVel γ 0 s ^ 2 +
          partialDeriv 2 (ppWaveProfile H) (γ s) * curveVel γ 0 s * curveVel γ 2 s +
          partialDeriv 3 (ppWaveProfile H) (γ s) * curveVel γ 0 s * curveVel γ 3 s
      | 2 => -(1 / 2 : ℝ) * partialDeriv 2 (ppWaveProfile H) (γ s) * curveVel γ 0 s ^ 2
      | 3 => -(1 / 2 : ℝ) * partialDeriv 3 (ppWaveProfile H) (γ s) * curveVel γ 0 s ^ 2
      | _ => 0 := by
    intro lam
    simp only [Fin.sum_univ_four, ppWave_christoffel]
    fin_cases lam <;> simp <;> ring
  simp only [h]
  constructor
  · intro hg
    refine ⟨by simpa using hg 0, by simpa using hg 1, ?_, ?_⟩
    · have := hg 2
      simp only at this
      linarith
    · have := hg 3
      simp only at this
      linarith
  · rintro ⟨h0, h1, h2, h3⟩ lam
    fin_cases lam
    · simpa using h0
    · simpa using h1
    · change curveAcc γ 2 s +
          -(1 / 2 : ℝ) * partialDeriv 2 (ppWaveProfile H) (γ s) * curveVel γ 0 s ^ 2 = 0
      linarith
    · change curveAcc γ 3 s +
          -(1 / 2 : ℝ) * partialDeriv 3 (ppWaveProfile H) (γ s) * curveVel γ 0 s ^ 2 = 0
      linarith

private theorem planeWave_partialDeriv_2 {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A) (p : Fin 4 → ℝ) :
    partialDeriv 2 (ppWaveProfile (planeWaveProfile A)) p = 2 * A (p 0) * p 2 := by
  have hproj : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y μ) p := fun μ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).differentiableAt
  have hdA : DifferentiableAt ℝ A (p 0) := (hA.differentiable (by norm_num)).differentiableAt
  have hdA0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => A (y 0)) p := hdA.comp p (hproj 0)
  have hd2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (y 2) ^ 2) p := (hproj 2).pow 2
  have hd3 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (y 3) ^ 2) p := (hproj 3).pow 2
  have hpA : partialDeriv 2 (fun y : Fin 4 → ℝ => A (y 0)) p = 0 := by
    rw [partialDeriv_comp_coord 2 0 hdA]
    simp
  have hp2 : partialDeriv 2 (fun y : Fin 4 → ℝ => (y 2) ^ 2) p = 2 * p 2 := by
    have h : HasDerivAt (fun t : ℝ => t ^ 2) (2 * p 2) (p 2) := by
      simpa using hasDerivAt_pow 2 (p 2)
    rw [partialDeriv_comp_coord_of_hasDerivAt 2 2 h]
    simp
  have hp3 : partialDeriv 2 (fun y : Fin 4 → ℝ => (y 3) ^ 2) p = 0 := by
    have h : HasDerivAt (fun t : ℝ => t ^ 2) (2 * p 3) (p 3) := by
      simpa using hasDerivAt_pow 2 (p 3)
    rw [partialDeriv_comp_coord_of_hasDerivAt 2 3 h]
    simp
  change partialDeriv 2 (fun y : Fin 4 → ℝ => A (y 0) * ((y 2) ^ 2 - (y 3) ^ 2)) p = _
  rw [partialDeriv_mul 2 hdA0 (hd2.fun_sub hd3), partialDeriv_sub 2 hd2 hd3, hpA, hp2, hp3]
  ring

private theorem planeWave_partialDeriv_3 {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A) (p : Fin 4 → ℝ) :
    partialDeriv 3 (ppWaveProfile (planeWaveProfile A)) p = -2 * A (p 0) * p 3 := by
  have hproj : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y μ) p := fun μ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).differentiableAt
  have hdA : DifferentiableAt ℝ A (p 0) := (hA.differentiable (by norm_num)).differentiableAt
  have hdA0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => A (y 0)) p := hdA.comp p (hproj 0)
  have hd2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (y 2) ^ 2) p := (hproj 2).pow 2
  have hd3 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (y 3) ^ 2) p := (hproj 3).pow 2
  have hpA : partialDeriv 3 (fun y : Fin 4 → ℝ => A (y 0)) p = 0 := by
    rw [partialDeriv_comp_coord 3 0 hdA]
    simp
  have hp2 : partialDeriv 3 (fun y : Fin 4 → ℝ => (y 2) ^ 2) p = 0 := by
    have h : HasDerivAt (fun t : ℝ => t ^ 2) (2 * p 2) (p 2) := by
      simpa using hasDerivAt_pow 2 (p 2)
    rw [partialDeriv_comp_coord_of_hasDerivAt 3 2 h]
    simp
  have hp3 : partialDeriv 3 (fun y : Fin 4 → ℝ => (y 3) ^ 2) p = 2 * p 3 := by
    have h : HasDerivAt (fun t : ℝ => t ^ 2) (2 * p 3) (p 3) := by
      simpa using hasDerivAt_pow 2 (p 3)
    rw [partialDeriv_comp_coord_of_hasDerivAt 3 3 h]
    simp
  change partialDeriv 3 (fun y : Fin 4 → ℝ => A (y 0) * ((y 2) ^ 2 - (y 3) ^ 2)) p = _
  rw [partialDeriv_mul 3 hdA0 (hd2.fun_sub hd3), partialDeriv_sub 3 hd2 hd3, hpA, hp2, hp3]
  ring

/-- **Transverse geodesic equations of the plus-polarised plane wave are linear**: a curve with
`u'' = 0` satisfies the `x` and `y` geodesic equations iff `x'' = A(u) u'² x` and
`y'' = −A(u) u'² y`. -/
theorem planeWave_transverse_geodesic_iff {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A)
    (γ : ℝ → Fin 4 → ℝ) (s : ℝ) :
    (curveAcc γ 2 s =
        (1 / 2 : ℝ) * partialDeriv 2 (ppWaveProfile (planeWaveProfile A)) (γ s) *
          curveVel γ 0 s ^ 2 ↔
      curveAcc γ 2 s = A (γ s 0) * curveVel γ 0 s ^ 2 * γ s 2) ∧
    (curveAcc γ 3 s =
        (1 / 2 : ℝ) * partialDeriv 3 (ppWaveProfile (planeWaveProfile A)) (γ s) *
          curveVel γ 0 s ^ 2 ↔
      curveAcc γ 3 s = -A (γ s 0) * curveVel γ 0 s ^ 2 * γ s 3) := by
  rw [planeWave_partialDeriv_2 hA, planeWave_partialDeriv_3 hA]
  constructor <;> constructor <;> intro h <;> rw [h] <;> ring

/-- **Plane-wave geodesics.** A curve is a geodesic of `planeWave A` at `s` iff `u'' = 0`, the
transverse equations `x'' = A(u) u'² x`, `y'' = −A(u) u'² y` hold, and the `v` equation holds. -/
theorem planeWave_isGeodesicAt_iff {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A) (γ : ℝ → Fin 4 → ℝ)
    (s : ℝ) :
    (planeWave A).IsGeodesicAt γ s ↔
      curveAcc γ 0 s = 0 ∧
      curveAcc γ 1 s + ((1 / 2 : ℝ) * partialDeriv 0 (ppWaveProfile (planeWaveProfile A)) (γ s) *
          curveVel γ 0 s ^ 2 +
        2 * A (γ s 0) * γ s 2 * curveVel γ 0 s * curveVel γ 2 s -
        2 * A (γ s 0) * γ s 3 * curveVel γ 0 s * curveVel γ 3 s) = 0 ∧
      curveAcc γ 2 s = A (γ s 0) * curveVel γ 0 s ^ 2 * γ s 2 ∧
      curveAcc γ 3 s = -A (γ s 0) * curveVel γ 0 s ^ 2 * γ s 3 := by
  unfold planeWave
  rw [ppWave_isGeodesicAt_iff, (planeWave_transverse_geodesic_iff hA γ s).1,
    (planeWave_transverse_geodesic_iff hA γ s).2, planeWave_partialDeriv_2 hA,
    planeWave_partialDeriv_3 hA]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h0, by linarith, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h0, by linarith, h2, h3⟩

end PseudoRiemannian
