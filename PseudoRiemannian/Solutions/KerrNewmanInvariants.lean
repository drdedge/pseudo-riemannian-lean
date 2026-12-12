import PseudoRiemannian.Solutions.KerrNewman
import PseudoRiemannian.Solutions.KerrMixedInvariant
import PseudoRiemannian.Solutions.KerrGradientInvariants

/-!
# The mixed invariant `G + β P` on Kerr–Newman

For the Kerr–Newman chart `knMetric M a Q` we compute the Gauss–Bonnet density `G` and the
Chern–Pontryagin contraction `P` in the Carter-frame orientation (lower `ε₀₁₂₃ = +1`, the same
convention as `kerrPontryagin`; see the header of `KerrMixedInvariant.lean`).

With the Carter curvature functions `I = knCurvI`, `J = knCurvJ`:

* `kn_ricci_contract`: `R_{μν} R^{μν} = 4 Q⁴ / Σ⁴`.
* `kn_gaussBonnetDensity`: `G = 48 (I² - J²) - 8 Q⁴ / Σ⁴`.
* `kn_pontryagin`: `P = -96 I J`. The trace-free Ricci part does not contribute.
* `kn_gaussBonnet_add_pontryagin_eq`:
  `G + β P = 48 ((I² - J²) - 2 β I J) - 8 Q⁴ / Σ⁴`.
* `knCurv_complex`: `I + i J = (M ζ - Q²) ζ² / Σ³` with `ζ = r + i a cos θ` (`kerrZeta`).
* `kn_gaussBonnet_add_pontryagin_eq_re`:
  `G + β P = 48 Re[(1 + i β)(I + i J)²] - 8 Q⁴ / Σ⁴`.
* `kn_gaussBonnet_add_pontryagin_eq_poly`: the closed form `knMixedPoly β M Q r (a cos θ) / Σ⁶`
  with `knMixedPoly = 48 Re[(1 + i β)(M ζ - Q²)² ζ⁴] - 8 Q⁴ Σ²`.
* Limits: `knMixedPoly_charge_zero` (`Q = 0` gives Kerr's `48 M² Q_β(r, y)`, compare
  `kerr_gaussBonnet_add_pontryagin_eq`) and `kn_gaussBonnet_add_pontryagin_zero_spin`
  (`a = 0` gives the Reissner–Nordström value `(48 (M r - Q²)² - 8 Q⁴) / r⁸`, with no `β`).

Everything holds on the whole chart `knDomain M a Q`, for all real `M, a, Q, β`.
-/

namespace PseudoRiemannian

open scoped ComplexConjugate

/-! ### 1. Ricci contraction and Gauss–Bonnet density -/

private theorem sum_four_contract_inner (G E : Fin 4 → Fin 4 → ℝ) (w : Fin 4 → ℝ)
    (μ ν : Fin 4) :
    ∑ α : Fin 4, ∑ β : Fin 4, G μ α * G ν β * (∑ c : Fin 4, w c * (E c α * E c β)) =
      ∑ c : Fin 4, w c * ((∑ α : Fin 4, G μ α * E c α) * (∑ β : Fin 4, G ν β * E c β)) := by
  simp only [Fin.sum_univ_four]
  ring

private theorem sum_four_contract_outer (E F : Fin 4 → Fin 4 → ℝ) (w v : Fin 4 → ℝ) :
    ∑ μ : Fin 4, ∑ ν : Fin 4,
        (∑ b : Fin 4, w b * (E b μ * E b ν)) * (∑ c : Fin 4, v c * (F μ c * F ν c)) =
      ∑ b : Fin 4, ∑ c : Fin 4,
        w b * v c * ((∑ μ : Fin 4, E b μ * F μ c) * (∑ ν : Fin 4, E b ν * F ν c)) := by
  simp only [Fin.sum_univ_four]
  ring

/-- Abstract form of the Ricci-square computation: if `Ric = ρ ∑_b w_b e^b ⊗ e^b` with
`w = (1, -1, 1, 1)`, `g⁻¹ e^c = s_c E_c` and `e^b(E_c) = δ^b_c` with `s_c² = 1`, then
`Ric_{μν} Ric^{μν} = 4 ρ²`. -/
private theorem ricci_contract_generic (G E F Ric : Fin 4 → Fin 4 → ℝ) (ρ : ℝ)
    (s : Fin 4 → ℝ)
    (hric : ∀ μ ν, Ric μ ν =
      ρ * (E 0 μ * E 0 ν - E 1 μ * E 1 ν + E 2 μ * E 2 ν + E 3 μ * E 3 ν))
    (hF : ∀ μ c, ∑ α : Fin 4, G μ α * E c α = s c * F μ c)
    (hD : ∀ b c, ∑ μ : Fin 4, E b μ * F μ c = if b = c then 1 else 0)
    (hs : ∀ c, s c ^ 2 = 1) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      G μ α * G ν β * Ric μ ν * Ric α β = 4 * ρ ^ 2 := by
  let w : Fin 4 → ℝ := ![1, -1, 1, 1]
  have hric' : ∀ μ ν, Ric μ ν = ρ * ∑ b : Fin 4, w b * (E b μ * E b ν) := by
    intro μ ν
    rw [hric μ ν, Fin.sum_univ_four]
    congr 1
    simp [w]
    ring
  have step1 : ∀ μ ν : Fin 4,
      ∑ α : Fin 4, ∑ β : Fin 4, G μ α * G ν β * Ric μ ν * Ric α β =
        ρ * Ric μ ν * ∑ c : Fin 4, w c * (F μ c * F ν c) := by
    intro μ ν
    have h1 : ∑ α : Fin 4, ∑ β : Fin 4, G μ α * G ν β * Ric μ ν * Ric α β =
        ρ * Ric μ ν *
          ∑ α : Fin 4, ∑ β : Fin 4, G μ α * G ν β * (∑ c : Fin 4, w c * (E c α * E c β)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hric' α β]
      ring
    rw [h1, sum_four_contract_inner G E w μ ν]
    simp_rw [hF]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    have := hs c
    linear_combination (w c * F μ c * F ν c) * this
  rw [Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => step1 μ ν]
  have h2 : ∑ μ : Fin 4, ∑ ν : Fin 4, ρ * Ric μ ν * ∑ c : Fin 4, w c * (F μ c * F ν c) =
      ρ ^ 2 * ∑ μ : Fin 4, ∑ ν : Fin 4,
        (∑ b : Fin 4, w b * (E b μ * E b ν)) * (∑ c : Fin 4, w c * (F μ c * F ν c)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [hric' μ ν]
    ring
  rw [h2, sum_four_contract_outer E F w w]
  simp_rw [hD]
  simp [Fin.sum_univ_four, w]
  ring

/-- **Kerr–Newman Ricci square**: `R_{μν} R^{μν} = 4 Q⁴ / Σ⁴` on `knDomain M a Q`. -/
theorem kn_ricci_contract (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      (knMetric M a Q).inv x μ α * (knMetric M a Q).inv x ν β *
        (knMetric M a Q).ricci μ ν x * (knMetric M a Q).ricci α β x =
      4 * Q ^ 4 / kerrSigma a (x 1) (x 2) ^ 4 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  have hcf : (knCoframe M a Q).coframe x = knCoframeMatrix M a Q x := rfl
  have h := ricci_contract_generic ((knMetric M a Q).inv x) (knCoframeMatrix M a Q x)
    ((knCoframe M a Q).frame x) (fun μ ν => (knMetric M a Q).ricci μ ν x)
    (Q ^ 2 / kerrSigma a (x 1) (x 2) ^ 2) (sigDiag 3 (-1))
    (fun μ ν => kn_ricci_eq M a Q hx μ ν)
    (fun μ c => by
      have h := (knCoframe M a Q).sum_inv_mul_coframe hx μ c
      rw [hcf] at h
      exact h)
    (fun b c => by
      have h := (knCoframe M a Q).sum_coframe_mul_frame hx b c
      rw [hcf] at h
      exact h)
    (fun c => by
      have hs0 : sigDiag 3 (-1) 0 = -1 := rfl
      have hs1 : sigDiag 3 (-1) 1 = 1 := rfl
      have hs2 : sigDiag 3 (-1) 2 = 1 := rfl
      have hs3 : sigDiag 3 (-1) 3 = 1 := rfl
      fin_cases c <;> simp [hs0, hs1, hs2, hs3])
  rw [h]
  field_simp
/-- **Kerr–Newman Gauss–Bonnet density**: `G = 48 (I² - J²) - 8 Q⁴ / Σ⁴` on `knDomain M a Q`.
Equivalently `G = C_{abcd} C^{abcd} - 8 Q⁴ / Σ⁴`. -/
theorem kn_gaussBonnetDensity (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    (knMetric M a Q).gaussBonnetDensity x =
      48 * (knCurvI M a Q (x 1) (x 2) ^ 2 - knCurvJ M a Q (x 1) (x 2) ^ 2) -
        8 * Q ^ 4 / kerrSigma a (x 1) (x 2) ^ 4 := by
  unfold MetricField.gaussBonnetDensity
  rw [kn_kretschmann M a Q hx, kn_ricci_contract M a Q hx, kn_scalarCurvature_zero M a Q hx]
  ring

/-! ### 2. The Chern–Pontryagin contraction -/

/-- Chern–Pontryagin scalar of Kerr–Newman in the orientation defined by the Carter frame
(lower `ε₀₁₂₃ = +1`), as for `kerrPontryagin`. Since
`e⁰ ∧ e¹ ∧ e² ∧ e³ = Σ sin θ dt ∧ dr ∧ dθ ∧ dφ`, this is the coordinate orientation
`(t, r, θ, φ)` exactly where `sin θ > 0`. -/
noncomputable def knPontryagin (M a Q : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  framePontryagin ((knCoframe M a Q).frameRiemannLower x)

/-- The coordinate Riemann tensor evaluated on the Carter frame is `knFrameR`. -/
theorem kn_frameRiemannLower_eq (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    (knCoframe M a Q).frameRiemannLower x = knFrameR M a Q x :=
  (knCoframe M a Q).frameRiemannLower_eq_of_curvFormLower hx (knCoframe_isSmooth M a Q)
    _ (kn_curvFormLower_eq M a Q hx)

private def knPontryaginPairEq (M a Q : ℝ) (x : Fin 4 → ℝ) (p q : Fin 4) : Prop :=
    ∑ c : Fin 4, ∑ d : Fin 4,
      sigDiag 3 (-1) p * sigDiag 3 (-1) q * sigDiag 3 (-1) c * sigDiag 3 (-1) d *
        knFrameR M a Q x p q c d * lorentzLeftDual (knFrameR M a Q x) p q c d =
      (if p = q then (0 : ℝ)
      else if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2)
        then -16 else -4) * knCurvI M a Q (x 1) (x 2) * knCurvJ M a Q (x 1) (x 2)

private theorem knSign (i : Fin 4) :
    sigDiag 3 (-1) i = if i = 0 then -1 else 1 := by
  fin_cases i <;> rfl

-- Split the finite contraction by row to keep each proof small.
private theorem kn_pontryagin_pair_0 (M a Q : ℝ) (x : Fin 4 → ℝ) (q : Fin 4) :
    knPontryaginPairEq M a Q x 0 q := by
  fin_cases q <;>
    simp [knPontryaginPairEq, Fin.sum_univ_four, lorentzLeftDual, knFrameR, knFrameRUpper,
      knSign] <;> ring

private theorem kn_pontryagin_pair_1 (M a Q : ℝ) (x : Fin 4 → ℝ) (q : Fin 4) :
    knPontryaginPairEq M a Q x 1 q := by
  fin_cases q <;>
    simp [knPontryaginPairEq, Fin.sum_univ_four, lorentzLeftDual, knFrameR, knFrameRUpper,
      knSign] <;> ring

private theorem kn_pontryagin_pair_2 (M a Q : ℝ) (x : Fin 4 → ℝ) (q : Fin 4) :
    knPontryaginPairEq M a Q x 2 q := by
  fin_cases q <;>
    simp [knPontryaginPairEq, Fin.sum_univ_four, lorentzLeftDual, knFrameR, knFrameRUpper,
      knSign] <;> ring

private theorem kn_pontryagin_pair_3 (M a Q : ℝ) (x : Fin 4 → ℝ) (q : Fin 4) :
    knPontryaginPairEq M a Q x 3 q := by
  fin_cases q <;>
    simp [knPontryaginPairEq, Fin.sum_univ_four, lorentzLeftDual, knFrameR, knFrameRUpper,
      knSign] <;> ring

private theorem kn_pontryagin_pair (M a Q : ℝ) (x : Fin 4 → ℝ) (p q : Fin 4) :
    ∑ c : Fin 4, ∑ d : Fin 4,
      sigDiag 3 (-1) p * sigDiag 3 (-1) q * sigDiag 3 (-1) c * sigDiag 3 (-1) d *
        knFrameR M a Q x p q c d * lorentzLeftDual (knFrameR M a Q x) p q c d =
      (if p = q then (0 : ℝ)
      else if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2)
        then -16 else -4) * knCurvI M a Q (x 1) (x 2) * knCurvJ M a Q (x 1) (x 2) := by
  fin_cases p
  · exact kn_pontryagin_pair_0 M a Q x q
  · exact kn_pontryagin_pair_1 M a Q x q
  · exact kn_pontryagin_pair_2 M a Q x q
  · exact kn_pontryagin_pair_3 M a Q x q

/-- **Kerr–Newman Chern–Pontryagin scalar**: `P = -96 I J` on `knDomain M a Q`. The trace-free
Ricci part (`Q² / Σ²` in `R_{0101}` and `R_{2323}`) cancels from the contraction. -/
theorem kn_pontryagin (M a Q : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    knPontryagin M a Q x = -96 * knCurvI M a Q (x 1) (x 2) * knCurvJ M a Q (x 1) (x 2) := by
  unfold knPontryagin
  rw [kn_frameRiemannLower_eq M a Q hx]
  unfold framePontryagin
  simp_rw [kn_pontryagin_pair]
  simp only [Fin.sum_univ_four]
  norm_num
  ring

/-! ### 3. The mixed invariant -/

/-- **Kerr–Newman mixed invariant**:
`G + β P = 48 ((I² - J²) - 2 β I J) - 8 Q⁴ / Σ⁴` on `knDomain M a Q`. -/
theorem kn_gaussBonnet_add_pontryagin_eq (β M a Q : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ knDomain M a Q) :
    (knMetric M a Q).gaussBonnetDensity x + β * knPontryagin M a Q x =
      48 * ((knCurvI M a Q (x 1) (x 2) ^ 2 - knCurvJ M a Q (x 1) (x 2) ^ 2) -
          2 * β * knCurvI M a Q (x 1) (x 2) * knCurvJ M a Q (x 1) (x 2)) -
        8 * Q ^ 4 / kerrSigma a (x 1) (x 2) ^ 4 := by
  rw [kn_gaussBonnetDensity M a Q hx, kn_pontryagin M a Q hx]
  ring

/-- `I + i J = (M ζ - Q²) ζ² / Σ³` with `ζ = r + i a cos θ`. Compare `kerr_curv_complex`
(`M ζ⁻³ = I - i J` for Kerr). -/
theorem knCurv_complex (M a Q r θ : ℝ) (hS : 0 < kerrSigma a r θ) :
    (⟨knCurvI M a Q r θ, knCurvJ M a Q r θ⟩ : ℂ) =
      ((M : ℂ) * kerrZeta a r θ - ((Q ^ 2 : ℝ) : ℂ)) * kerrZeta a r θ ^ 2 /
        ((kerrSigma a r θ ^ 3 : ℝ) : ℂ) := by
  have hS' : kerrSigma a r θ ≠ 0 := ne_of_gt hS
  have hS3 : ((kerrSigma a r θ ^ 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 3 hS'
  have hz : kerrZeta a r θ = ⟨r, a * Real.cos θ⟩ := Complex.ext (by simp) (by simp)
  rw [eq_div_iff hS3, hz]
  apply Complex.ext <;>
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im] <;>
    unfold knCurvI knCurvJ <;>
    field_simp <;>
    unfold kerrSigma <;>
    ring

/-- `G + β P = 48 Re[(1 + i β)(I + i J)²] - 8 Q⁴ / Σ⁴` on `knDomain M a Q`. -/
theorem kn_gaussBonnet_add_pontryagin_eq_re (β M a Q : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ knDomain M a Q) :
    (knMetric M a Q).gaussBonnetDensity x + β * knPontryagin M a Q x =
      48 * ((1 + (β : ℂ) * Complex.I) *
          (⟨knCurvI M a Q (x 1) (x 2), knCurvJ M a Q (x 1) (x 2)⟩ : ℂ) ^ 2).re -
        8 * Q ^ 4 / kerrSigma a (x 1) (x 2) ^ 4 := by
  rw [kn_gaussBonnet_add_pontryagin_eq β M a Q hx]
  simp [sq, Complex.mul_re, Complex.mul_im]
  ring

/-- The numerator of `G + β P` on Kerr–Newman, a real polynomial in `(r, y)`:
`48 Re[(1 + i β)(M ζ - Q²)² ζ⁴] - 8 Q⁴ (r² + y²)²` with `ζ = r + i y`. -/
noncomputable def knMixedPoly (β M Q r y : ℝ) : ℝ :=
  48 * ((1 + (β : ℂ) * Complex.I) *
      (((M : ℂ) * Complex.mk r y - ((Q ^ 2 : ℝ) : ℂ)) ^ 2 * Complex.mk r y ^ 4)).re -
    8 * Q ^ 4 * (r ^ 2 + y ^ 2) ^ 2

/-- `(M ζ - Q²) ζ² = A + i B` with `A = Σ³ I`, `B = Σ³ J` written as polynomials. -/
private theorem knCurv_numerator (M Q r y : ℝ) :
    ((M : ℂ) * Complex.mk r y - ((Q ^ 2 : ℝ) : ℂ)) * Complex.mk r y ^ 2 =
      Complex.mk (M * r * (r ^ 2 - 3 * y ^ 2) - Q ^ 2 * (r ^ 2 - y ^ 2))
        (y * (M * (3 * r ^ 2 - y ^ 2) - 2 * Q ^ 2 * r)) := by
  apply Complex.ext <;>
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im] <;>
    ring

/-- The polynomial form of `knMixedPoly`. -/
theorem knMixedPoly_eq (β M Q r y : ℝ) :
    knMixedPoly β M Q r y =
      48 * (((M * r * (r ^ 2 - 3 * y ^ 2) - Q ^ 2 * (r ^ 2 - y ^ 2)) ^ 2 -
            (y * (M * (3 * r ^ 2 - y ^ 2) - 2 * Q ^ 2 * r)) ^ 2) -
          2 * β * (M * r * (r ^ 2 - 3 * y ^ 2) - Q ^ 2 * (r ^ 2 - y ^ 2)) *
            (y * (M * (3 * r ^ 2 - y ^ 2) - 2 * Q ^ 2 * r))) -
        8 * Q ^ 4 * (r ^ 2 + y ^ 2) ^ 2 := by
  unfold knMixedPoly
  have h : ((M : ℂ) * Complex.mk r y - ((Q ^ 2 : ℝ) : ℂ)) ^ 2 * Complex.mk r y ^ 4 =
      (((M : ℂ) * Complex.mk r y - ((Q ^ 2 : ℝ) : ℂ)) * Complex.mk r y ^ 2) ^ 2 := by ring
  rw [h, knCurv_numerator]
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

/-- **Closed form**: `G + β P = knMixedPoly β M Q r (a cos θ) / Σ⁶` on `knDomain M a Q`. -/
theorem kn_gaussBonnet_add_pontryagin_eq_poly (β M a Q : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ knDomain M a Q) :
    (knMetric M a Q).gaussBonnetDensity x + β * knPontryagin M a Q x =
      knMixedPoly β M Q (x 1) (a * Real.cos (x 2)) / kerrSigma a (x 1) (x 2) ^ 6 := by
  have hS : kerrSigma a (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  rw [kn_gaussBonnet_add_pontryagin_eq β M a Q hx, knMixedPoly_eq]
  unfold knCurvI knCurvJ
  rw [show x 1 ^ 2 + (a * Real.cos (x 2)) ^ 2 = kerrSigma a (x 1) (x 2) by
    unfold kerrSigma; ring]
  field_simp

/-- With `Q = 0` the numerator is Kerr's `48 M² Q_β(r, y)` (`mixedSextic`), so the closed form
reduces to `kerr_gaussBonnet_add_pontryagin_eq`. -/
theorem knMixedPoly_charge_zero (β M r y : ℝ) :
    knMixedPoly β M 0 r y = 48 * M ^ 2 * mixedSextic β r y := by
  rw [knMixedPoly_eq]
  unfold mixedSextic
  ring
/-- With `a = 0` the Pontryagin term vanishes and `G + β P` is the Reissner–Nordström
Gauss–Bonnet density `(48 (M r - Q²)² - 8 Q⁴) / r⁸`, independent of `β`. -/
theorem kn_gaussBonnet_add_pontryagin_zero_spin (β M Q : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ knDomain M 0 Q) :
    (knMetric M 0 Q).gaussBonnetDensity x + β * knPontryagin M 0 Q x =
      (48 * (M * x 1 - Q ^ 2) ^ 2 - 8 * Q ^ 4) / x 1 ^ 8 := by
  have hS : kerrSigma 0 (x 1) (x 2) ≠ 0 := ne_of_gt hx.1
  have hr : x 1 ≠ 0 := by
    intro h
    apply hS
    simp [kerrSigma, h]
  rw [kn_gaussBonnet_add_pontryagin_eq β M 0 Q hx]
  unfold knCurvI knCurvJ kerrSigma
  field_simp
  ring

end PseudoRiemannian
