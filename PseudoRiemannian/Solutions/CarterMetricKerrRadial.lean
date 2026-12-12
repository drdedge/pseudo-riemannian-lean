import PseudoRiemannian.Solutions.CarterMetricKerr
import PseudoRiemannian.Solutions.CarterMetricKerrSeparation

/-!
# Separated first-order Kerr geodesic equations along geodesics

Combines the pointwise separation identities of `CarterMetricKerrSeparation` with the conservation
of energy, axial angular momentum, `g(γ', γ')` and the Carter constant (`CarterMetricKerr`) to
obtain Carter's first-order equations along every affinely parametrised geodesic of the verified
Kerr metric, with constants of motion evaluated at an arbitrary reference parameter `s₀`:

* `kerr_radial_equation`: `Σ² (r')² = ((r² + a²) E - a L)² - Δ (𝒦 + μ² r²)`;
* `kerr_polar_equation`: `Σ² (θ')² = 𝒦 - μ² a² cos²θ - (a² E² sin²θ - 2 a E L + L² / sin²θ)`.

Bridges: `kerrCarterMatrix_eq_kerrCarterTensor` identifies the two presentations of Carter's tensor,
and `kerrEnergy_eq_killingInner`, `kerrAngMom_eq_killingInner`, `kerrMassSq_eq_curveNormSq`,
`kerrCarterQuad_eq_killingTensorInner` identify the pointwise quantities with the conserved ones.
-/

namespace PseudoRiemannian

variable {M a : ℝ}

/-- The two presentations of Carter's tensor agree everywhere. -/
theorem kerrCarterMatrix_eq_kerrCarterTensor (y : Fin 4 → ℝ) (i j : Fin 4) :
    kerrCarterMatrix M a y i j = kerrCarterTensor M a y i j := by
  have hs : Real.sin (y 2) ^ 2 = 1 - Real.cos (y 2) ^ 2 := Real.sin_sq (y 2)
  fin_cases i <;> fin_cases j <;>
    simp [kerrCarterMatrix, kerrBoyerLindquistMatrix, kerrCarterTensor, CarterKerr.kT,
      CarterKerr.gT, CarterKerr.xT, kerrSigma, kerrDelta, hs] <;> ring

/-- The pointwise Carter quantity along a curve is the Killing-tensor quantity. -/
theorem kerrCarterQuad_eq_killingTensorInner (γ : ℝ → Fin 4 → ℝ) (s : ℝ) :
    kerrCarterQuad M a (γ s) (fun μ => curveVel γ μ s) =
      MetricField.killingTensorInner (kerrCarterTensor M a) γ s := by
  unfold kerrCarterQuad quadForm4 MetricField.killingTensorInner
  simp only [kerrCarterMatrix_eq_kerrCarterTensor]

/-- On the chart, `E = -g(∂_t, γ')`. -/
theorem kerrEnergy_eq_killingInner {γ : ℝ → Fin 4 → ℝ} {s : ℝ} (hx : γ s ∈ kerrDomain M a) :
    kerrEnergy M a (γ s) (fun μ => curveVel γ μ s) =
      -(kerrMetric M a).killingInner (fun _ => Pi.single (M := fun _ : Fin 4 => ℝ) 0 1) γ s := by
  unfold kerrEnergy MetricField.killingInner
  rw [kerrMetric_eq_boyerLindquist M a hx]
  simp [Fin.sum_univ_four, Pi.single_apply]

/-- On the chart, `L = g(∂_φ, γ')`. -/
theorem kerrAngMom_eq_killingInner {γ : ℝ → Fin 4 → ℝ} {s : ℝ} (hx : γ s ∈ kerrDomain M a) :
    kerrAngMom M a (γ s) (fun μ => curveVel γ μ s) =
      (kerrMetric M a).killingInner (fun _ => Pi.single (M := fun _ : Fin 4 => ℝ) 3 1) γ s := by
  unfold kerrAngMom MetricField.killingInner
  rw [kerrMetric_eq_boyerLindquist M a hx]
  simp [Fin.sum_univ_four, Pi.single_apply]

/-- On the chart, `μ² = -g(γ', γ')`. -/
theorem kerrMassSq_eq_curveNormSq {γ : ℝ → Fin 4 → ℝ} {s : ℝ} (hx : γ s ∈ kerrDomain M a) :
    kerrMassSq M a (γ s) (fun μ => curveVel γ μ s) = -(kerrMetric M a).curveNormSq γ s := by
  unfold kerrMassSq quadForm4 MetricField.curveNormSq
  rw [kerrMetric_eq_boyerLindquist M a hx]

section AlongGeodesics

variable {γ : ℝ → Fin 4 → ℝ} {I : Set ℝ}

/-- The four constants of motion take the same values at any two parameters of a geodesic. -/
theorem kerr_constants_of_motion (hI : Convex ℝ I)
    (hγ : ∀ s ∈ I, ∀ μ : Fin 4, ContDiffAt ℝ 2 (fun t => γ t μ) s)
    (hgeo : (kerrMetric M a).IsGeodesic γ I) {s₀ s : ℝ} (hs₀ : s₀ ∈ I) (hs : s ∈ I) :
    kerrEnergy M a (γ s) (fun μ => curveVel γ μ s) =
        kerrEnergy M a (γ s₀) (fun μ => curveVel γ μ s₀) ∧
      kerrAngMom M a (γ s) (fun μ => curveVel γ μ s) =
        kerrAngMom M a (γ s₀) (fun μ => curveVel γ μ s₀) ∧
      kerrMassSq M a (γ s) (fun μ => curveVel γ μ s) =
        kerrMassSq M a (γ s₀) (fun μ => curveVel γ μ s₀) ∧
      kerrCarterQuad M a (γ s) (fun μ => curveVel γ μ s) =
        kerrCarterQuad M a (γ s₀) (fun μ => curveVel γ μ s₀) := by
  have hx : γ s ∈ kerrDomain M a := (hgeo s hs).1
  have hx₀ : γ s₀ ∈ kerrDomain M a := (hgeo s₀ hs₀).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [kerrEnergy_eq_killingInner hx, kerrEnergy_eq_killingInner hx₀,
      kerr_energy_const hI hγ hgeo hs hs₀]
  · rw [kerrAngMom_eq_killingInner hx, kerrAngMom_eq_killingInner hx₀,
      kerr_angularMomentum_const hI hγ hgeo hs hs₀]
  · rw [kerrMassSq_eq_curveNormSq hx, kerrMassSq_eq_curveNormSq hx₀,
      (kerrMetric M a).geodesic_normSq_const hI (kerrMetric_isSmooth_one M a) hγ hgeo hs hs₀]
  · rw [kerrCarterQuad_eq_killingTensorInner, kerrCarterQuad_eq_killingTensorInner,
      kerr_carterConstant_const hI hγ hgeo hs hs₀]

/-- **Carter's radial equation along Kerr geodesics.** For an affinely parametrised `C²`
geodesic of `kerrMetric M a` on a convex interval `I` and any `s₀, s ∈ I`, with
`E, L, μ², 𝒦` evaluated at `s₀`,
`Σ² (r'(s))² = ((r² + a²) E - a L)² - Δ(r) (𝒦 + μ² r²)` at `r = r(s)`. -/
theorem kerr_radial_equation (hI : Convex ℝ I)
    (hγ : ∀ s ∈ I, ∀ μ : Fin 4, ContDiffAt ℝ 2 (fun t => γ t μ) s)
    (hgeo : (kerrMetric M a).IsGeodesic γ I) {s₀ s : ℝ} (hs₀ : s₀ ∈ I) (hs : s ∈ I) :
    kerrSigma a (γ s 1) (γ s 2) ^ 2 * curveVel γ 1 s ^ 2 =
      ((γ s 1 ^ 2 + a ^ 2) * kerrEnergy M a (γ s₀) (fun μ => curveVel γ μ s₀) -
          a * kerrAngMom M a (γ s₀) (fun μ => curveVel γ μ s₀)) ^ 2 -
        kerrDelta M a (γ s 1) * (kerrCarterQuad M a (γ s₀) (fun μ => curveVel γ μ s₀) +
          kerrMassSq M a (γ s₀) (fun μ => curveVel γ μ s₀) * γ s 1 ^ 2) := by
  obtain ⟨hE, hL, hm, hK⟩ := kerr_constants_of_motion hI hγ hgeo hs₀ hs
  rw [← hE, ← hL, ← hm, ← hK]
  exact kerr_radial_separation (hgeo s hs).1 (fun μ => curveVel γ μ s)

/-- **Carter's polar equation along Kerr geodesics.** With `E, L, μ², 𝒦` evaluated at `s₀`,
`Σ² (θ'(s))² = 𝒦 - μ² a² cos²θ - (a² E² sin²θ - 2 a E L + L² / sin²θ)` at `θ = θ(s)`. -/
theorem kerr_polar_equation (hI : Convex ℝ I)
    (hγ : ∀ s ∈ I, ∀ μ : Fin 4, ContDiffAt ℝ 2 (fun t => γ t μ) s)
    (hgeo : (kerrMetric M a).IsGeodesic γ I) {s₀ s : ℝ} (hs₀ : s₀ ∈ I) (hs : s ∈ I) :
    kerrSigma a (γ s 1) (γ s 2) ^ 2 * curveVel γ 2 s ^ 2 =
      kerrCarterQuad M a (γ s₀) (fun μ => curveVel γ μ s₀) -
        kerrMassSq M a (γ s₀) (fun μ => curveVel γ μ s₀) * a ^ 2 * Real.cos (γ s 2) ^ 2 -
        (a ^ 2 * kerrEnergy M a (γ s₀) (fun μ => curveVel γ μ s₀) ^ 2 * Real.sin (γ s 2) ^ 2 -
          2 * a * kerrEnergy M a (γ s₀) (fun μ => curveVel γ μ s₀) *
            kerrAngMom M a (γ s₀) (fun μ => curveVel γ μ s₀) +
          kerrAngMom M a (γ s₀) (fun μ => curveVel γ μ s₀) ^ 2 / Real.sin (γ s 2) ^ 2) := by
  obtain ⟨hE, hL, hm, hK⟩ := kerr_constants_of_motion hI hγ hgeo hs₀ hs
  rw [← hE, ← hL, ← hm, ← hK]
  exact kerr_polar_separation (hgeo s hs).1 (fun μ => curveVel γ μ s)

end AlongGeodesics

end PseudoRiemannian
