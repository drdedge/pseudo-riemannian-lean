import PseudoRiemannian.Integral.ChernGaussBonnet.LeviCivita4
import PseudoRiemannian.Solutions.FLRW
import PseudoRiemannian.Solutions.BianchiKasner
import PseudoRiemannian.Solutions.KantowskiSachs
import PseudoRiemannian.Solutions.Schwarzschild
import PseudoRiemannian.Solutions.ReissnerNordstrom
import PseudoRiemannian.Solutions.DeSitter
import PseudoRiemannian.Solutions.SchwarzschildDeSitter

/-!
# 4D Gauss–Bonnet Density on Standard Exact Solutions

This file proves a diagonal reduction lemma `DiagonalMetric.gaussBonnetDensity_diag` for the 4D
Gauss–Bonnet (Euler) scalar curvature density
`𝒢 = R_{αβμν} R^{αβμν} - 4 R_{μν} R^{μν} + R²`,
and evaluates it in closed form on seven standard 4D exact solutions:

1. **FLRW** (`flrw a k ha`):
   `𝒢 = 24 a'' (a'² + k) / a³`
2. **Bianchi I** (`bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃`):
   `𝒢 = 8 (a₁'' a₂' a₃' + a₁' a₂'' a₃' + a₁' a₂' a₃'') / (a₁ a₂ a₃)`
3. **Kantowski–Sachs** (`kantowskiSachs a b ha hb`):
   `𝒢 = 8 (a'' (b'² + 1) + 2 a' b' b'') / (a b²)`
4. **Schwarzschild** (`schwarzschild M`):
   `𝒢 = 48 M² / r⁶ = K`
5. **Reissner–Nordström** (`reissnerNordstrom M Q`):
   `𝒢 = 8 (6 M² r² - 12 M Q² r + 5 Q⁴) / r⁸`
6. **de Sitter** (`deSitter H`) and **anti-de Sitter** (`antiDeSitter L hL`):
   `𝒢 = 24 H⁴` and `𝒢 = 24 / L⁴`.
7. **Schwarzschild–de Sitter** (`schwarzschildDeSitter M Λ`):
   `𝒢 = 48 M² / r⁶ + (8 / 3) Λ²`.
-/

namespace PseudoRiemannian

open scoped ContDiff

/-! ### Diagonal Reduction Helper -/

/-- For a 4D diagonal metric whose Ricci tensor is diagonal at `x ∈ d.domain`, the 4D Gauss–Bonnet
density simplifies to `K - 4 ∑ μ, (d_μ⁻¹)² (R_{μμ})² + R²`. -/
theorem DiagonalMetric.gaussBonnetDensity_diag (d : DiagonalMetric 4) {x : Fin 4 → ℝ}
    (hx : x ∈ d.domain)
    (hric : ∀ μ ν : Fin 4, μ ≠ ν → d.toMetricField.ricci μ ν x = 0) :
    d.toMetricField.gaussBonnetDensity x =
      d.toMetricField.kretschmann x -
        4 * (∑ μ : Fin 4, ((d.diag μ x)⁻¹) ^ 2 * (d.toMetricField.ricci μ μ x) ^ 2) +
        (d.toMetricField.scalarCurvature x) ^ 2 := by
  unfold MetricField.gaussBonnetDensity
  have hsum :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        d.toMetricField.inv x μ α * d.toMetricField.inv x ν β *
          d.toMetricField.ricci μ ν x * d.toMetricField.ricci α β x) =
      ∑ μ : Fin 4, ((d.diag μ x)⁻¹) ^ 2 * (d.toMetricField.ricci μ μ x) ^ 2 := by
    simp_rw [d.toMetricField_inv_apply hx]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hinner : ∀ ν : Fin 4,
        (∑ α : Fin 4, ∑ β : Fin 4,
          (if μ = α then (d.diag μ x)⁻¹ else 0) *
            (if ν = β then (d.diag ν x)⁻¹ else 0) *
            d.toMetricField.ricci μ ν x * d.toMetricField.ricci α β x) =
        if ν = μ then ((d.diag μ x)⁻¹) ^ 2 * (d.toMetricField.ricci μ μ x) ^ 2 else 0 := by
      intro ν
      have hαβ :
          (∑ α : Fin 4, ∑ β : Fin 4,
            (if μ = α then (d.diag μ x)⁻¹ else 0) *
              (if ν = β then (d.diag ν x)⁻¹ else 0) *
              d.toMetricField.ricci μ ν x * d.toMetricField.ricci α β x) =
          (d.diag μ x)⁻¹ * (d.diag ν x)⁻¹ *
            d.toMetricField.ricci μ ν x * d.toMetricField.ricci μ ν x := by
        simp [Finset.sum_ite_eq]
      rw [hαβ]
      by_cases hνμ : ν = μ
      · subst hνμ
        simp only [↓reduceIte]
        ring
      · simp only [hνμ, ↓reduceIte, hric μ ν (Ne.symm hνμ), mul_zero]
    simp_rw [hinner]
    simp
  rw [hsum]

private lemma iteratedDeriv_two_eq (f : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv 2 f t = deriv (deriv f) t := by
  simp [iteratedDeriv_succ]

/-! ### 1. FLRW Spacetime -/

section FLRW

/-- The 4D FLRW Gauss–Bonnet scalar density as a function of cosmic time `t`:
`𝒢(t) = 24 a''(t) (a'(t)² + k) / a(t)³`. -/
noncomputable def flrwGaussBonnetDensity (a : ℝ → ℝ) (k t : ℝ) : ℝ :=
  24 * iteratedDeriv 2 a t * (deriv a t ^ 2 + k) / a t ^ 3

/-- Closed-form 4D Gauss–Bonnet density of FLRW spacetime on `flrwDomain a k`:
`𝒢(x) = 24 a''(t) (a'(t)² + k) / a(t)³` where `t = x 0`. -/
theorem flrw_gaussBonnetDensity {a : ℝ → ℝ} {k : ℝ} {ha : ContDiff ℝ 2 a}
    {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k) :
    (flrw a k ha).gaussBonnetDensity x =
      24 * iteratedDeriv 2 a (x 0) * (deriv a (x 0) ^ 2 + k) / a (x 0) ^ 3 := by
  have ha0 : a (x 0) ≠ 0 := hx.1
  have hd1 : (flrwDiag a k ha).diag 1 x ≠ 0 := (flrwDiag a k ha).diag_ne_zero x hx 1
  have hd2 : (flrwDiag a k ha).diag 2 x ≠ 0 := (flrwDiag a k ha).diag_ne_zero x hx 2
  have hd3 : (flrwDiag a k ha).diag 3 x ≠ 0 := (flrwDiag a k ha).diag_ne_zero x hx 3
  rw [flrw, DiagonalMetric.gaussBonnetDensity_diag _ hx (fun μ ν hμν => flrw_ricci_offDiag hx hμν)]
  change (flrw a k ha).kretschmann x -
      4 * (∑ μ : Fin 4, ((flrwDiag a k ha).diag μ x)⁻¹ ^ 2 * ((flrw a k ha).ricci μ μ x) ^ 2) +
      ((flrw a k ha).scalarCurvature x) ^ 2 = _
  rw [Fin.sum_univ_four, flrw_kretschmann hx, flrw_scalarCurvature hx,
      flrw_ricci_00 hx,
      flrw_ricci_spatial hx (by decide : (1 : Fin 4) ≠ 0),
      flrw_ricci_spatial hx (by decide : (2 : Fin 4) ≠ 0),
      flrw_ricci_spatial hx (by decide : (3 : Fin 4) ≠ 0),
      flrwDiag_diag_0, iteratedDeriv_two_eq]
  simp only [flrw, DiagonalMetric.toMetricField_val_diag]
  field_simp [ha0, hd1, hd2, hd3]
  ring

/-- Bridge theorem: the FLRW Gauss–Bonnet density at `x ∈ (flrw a k ha).domain` with `x 0 = t`
equals `flrwGaussBonnetDensity a k t`. -/
theorem flrw_gaussBonnetDensity_eq_timeFn {a : ℝ → ℝ} {k t : ℝ} {ha : ContDiff ℝ 2 a}
    {x : Fin 4 → ℝ} (hx : x ∈ (flrw a k ha).domain) (ht : x 0 = t) :
    (flrw a k ha).gaussBonnetDensity x = flrwGaussBonnetDensity a k t := by
  rw [flrw_gaussBonnetDensity hx, ht]
  rfl

end FLRW

/-! ### 2. Bianchi I Spacetime -/

section BianchiI

/-- The 4D Bianchi I Gauss–Bonnet scalar density as a function of cosmic time `t`:
`𝒢(t) = 8 (a₁'' a₂' a₃' + a₁' a₂'' a₃' + a₁' a₂' a₃'') / (a₁ a₂ a₃)`. -/
noncomputable def bianchiIGaussBonnetDensity (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  8 * (iteratedDeriv 2 a₁ t * deriv a₂ t * deriv a₃ t +
       deriv a₁ t * iteratedDeriv 2 a₂ t * deriv a₃ t +
       deriv a₁ t * deriv a₂ t * iteratedDeriv 2 a₃ t) /
    (a₁ t * a₂ t * a₃ t)

/-- Closed-form 4D Gauss–Bonnet density of Bianchi I spacetime on `bianchiIDomain a₁ a₂ a₃`:
`𝒢(x) = 8 (a₁'' a₂' a₃' + a₁' a₂'' a₃' + a₁' a₂' a₃'') / (a₁ a₂ a₃)` evaluated at `t = x 0`. -/
theorem bianchiI_gaussBonnetDensity {a₁ a₂ a₃ : ℝ → ℝ}
    {ha₁ : ContDiff ℝ 2 a₁} {ha₂ : ContDiff ℝ 2 a₂} {ha₃ : ContDiff ℝ 2 a₃}
    {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).gaussBonnetDensity x =
      8 * (iteratedDeriv 2 a₁ (x 0) * deriv a₂ (x 0) * deriv a₃ (x 0) +
           deriv a₁ (x 0) * iteratedDeriv 2 a₂ (x 0) * deriv a₃ (x 0) +
           deriv a₁ (x 0) * deriv a₂ (x 0) * iteratedDeriv 2 a₃ (x 0)) /
        (a₁ (x 0) * a₂ (x 0) * a₃ (x 0)) := by
  have ha1 : a₁ (x 0) ≠ 0 := hx.1
  have ha2 : a₂ (x 0) ≠ 0 := hx.2.1
  have ha3 : a₃ (x 0) ≠ 0 := hx.2.2
  rw [bianchiI, DiagonalMetric.gaussBonnetDensity_diag _ hx
      (fun μ ν hμν => bianchiI_ricci_offDiag hx hμν)]
  change (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).kretschmann x -
      4 * (∑ μ : Fin 4,
        ((bianchiIDiag a₁ a₂ a₃ ha₁ ha₂ ha₃).diag μ x)⁻¹ ^ 2 *
          ((bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).ricci μ μ x) ^ 2) +
      ((bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).scalarCurvature x) ^ 2 = _
  have hd0 : (bianchiIDiag a₁ a₂ a₃ ha₁ ha₂ ha₃).diag 0 x = -1 := rfl
  have hd1 : (bianchiIDiag a₁ a₂ a₃ ha₁ ha₂ ha₃).diag 1 x = a₁ (x 0) ^ 2 := rfl
  have hd2 : (bianchiIDiag a₁ a₂ a₃ ha₁ ha₂ ha₃).diag 2 x = a₂ (x 0) ^ 2 := rfl
  have hd3 : (bianchiIDiag a₁ a₂ a₃ ha₁ ha₂ ha₃).diag 3 x = a₃ (x 0) ^ 2 := rfl
  rw [Fin.sum_univ_four, bianchiI_kretschmann hx, bianchiI_scalarCurvature hx,
      bianchiI_ricci_00 hx, bianchiI_ricci_11 hx, bianchiI_ricci_22 hx, bianchiI_ricci_33 hx,
      hd0, hd1, hd2, hd3, iteratedDeriv_two_eq, iteratedDeriv_two_eq, iteratedDeriv_two_eq]
  field_simp [ha1, ha2, ha3]
  ring

/-- Bridge theorem: the Bianchi I Gauss–Bonnet density at `x ∈ (bianchiI ...).domain` with
`x 0 = t` equals `bianchiIGaussBonnetDensity a₁ a₂ a₃ t`. -/
theorem bianchiI_gaussBonnetDensity_eq_timeFn {a₁ a₂ a₃ : ℝ → ℝ} {t : ℝ}
    {ha₁ : ContDiff ℝ 2 a₁} {ha₂ : ContDiff ℝ 2 a₂} {ha₃ : ContDiff ℝ 2 a₃}
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).domain) (ht : x 0 = t) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).gaussBonnetDensity x =
      bianchiIGaussBonnetDensity a₁ a₂ a₃ t := by
  rw [bianchiI_gaussBonnetDensity hx, ht]
  rfl

end BianchiI

/-! ### 3. Kantowski–Sachs Spacetime -/

section KantowskiSachs

/-- The 4D Kantowski–Sachs Gauss–Bonnet scalar density as a function of cosmic time `t`:
`𝒢(t) = 8 (a'' (b'² + 1) + 2 a' b' b'') / (a b²)`. -/
noncomputable def ksGaussBonnetDensity (a b : ℝ → ℝ) (t : ℝ) : ℝ :=
  8 * (iteratedDeriv 2 a t * (deriv b t ^ 2 + 1) +
       2 * deriv a t * deriv b t * iteratedDeriv 2 b t) /
    (a t * b t ^ 2)

/-- Closed-form 4D Gauss–Bonnet density of Kantowski–Sachs spacetime on `ksDomain a b`:
`𝒢(x) = 8 (a'' (b'² + 1) + 2 a' b' b'') / (a b²)` evaluated at `t = x 0`. -/
theorem ks_gaussBonnetDensity {a b : ℝ → ℝ} {ha : ContDiff ℝ 2 a} {hb : ContDiff ℝ 2 b}
    {x : Fin 4 → ℝ} (hx : x ∈ ksDomain a b) :
    (kantowskiSachs a b ha hb).gaussBonnetDensity x =
      8 * (iteratedDeriv 2 a (x 0) * (deriv b (x 0) ^ 2 + 1) +
           2 * deriv a (x 0) * deriv b (x 0) * iteratedDeriv 2 b (x 0)) /
        (a (x 0) * b (x 0) ^ 2) := by
  have ha0 : a (x 0) ≠ 0 := hx.1
  have hb0 : b (x 0) ≠ 0 := hx.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  rw [kantowskiSachs, DiagonalMetric.gaussBonnetDensity_diag _ hx
      (fun μ ν hμν => ks_ricci_offDiag hx hμν)]
  change (kantowskiSachs a b ha hb).kretschmann x -
      4 * (∑ μ : Fin 4,
        ((ksDiag a b ha hb).diag μ x)⁻¹ ^ 2 * ((kantowskiSachs a b ha hb).ricci μ μ x) ^ 2) +
      ((kantowskiSachs a b ha hb).scalarCurvature x) ^ 2 = _
  rw [Fin.sum_univ_four, ks_kretschmann hx, ks_scalarCurvature hx,
      ks_ricci_0_0 hx, ks_ricci_1_1 hx, ks_ricci_2_2 hx, ks_ricci_3_3 hx,
      ksDiag_diag_0, ksDiag_diag_1, ksDiag_diag_2, ksDiag_diag_3,
      iteratedDeriv_two_eq, iteratedDeriv_two_eq]
  field_simp [ha0, hb0, hsin]
  ring

/-- Bridge theorem: the Kantowski–Sachs Gauss–Bonnet density at `x ∈ (kantowskiSachs ...).domain`
with `x 0 = t` equals `ksGaussBonnetDensity a b t`. -/
theorem ks_gaussBonnetDensity_eq_timeFn {a b : ℝ → ℝ} {t : ℝ}
    {ha : ContDiff ℝ 2 a} {hb : ContDiff ℝ 2 b}
    {x : Fin 4 → ℝ} (hx : x ∈ (kantowskiSachs a b ha hb).domain) (ht : x 0 = t) :
    (kantowskiSachs a b ha hb).gaussBonnetDensity x = ksGaussBonnetDensity a b t := by
  rw [ks_gaussBonnetDensity hx, ht]
  rfl

end KantowskiSachs

/-! ### 4. Schwarzschild Spacetime -/

section Schwarzschild

/-- Because Schwarzschild spacetime is Ricci-flat (`R_{μν} = 0`, `R = 0`), its 4D Gauss–Bonnet
density equals its Kretschmann scalar `K`. -/
theorem schwarzschild_gaussBonnetDensity_eq_kretschmann {M : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).gaussBonnetDensity x = (schwarzschild M).kretschmann x := by
  rw [schwarzschild, DiagonalMetric.gaussBonnetDensity_diag _ hx
      (fun μ ν _ => schwarzschild_ricci_zero hx μ ν)]
  change (schwarzschild M).kretschmann x -
      4 * (∑ μ : Fin 4,
        ((schwarzschildDiag M).diag μ x)⁻¹ ^ 2 * ((schwarzschild M).ricci μ μ x) ^ 2) +
      ((schwarzschild M).scalarCurvature x) ^ 2 = (schwarzschild M).kretschmann x
  simp [schwarzschild_ricci_zero hx, schwarzschild_scalarCurvature_zero hx]

/-- Closed-form 4D Gauss–Bonnet density of Schwarzschild spacetime on `schwarzschildDomain M`:
`𝒢(x) = 48 M² / r⁶`. -/
theorem schwarzschild_gaussBonnetDensity {M : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain M) :
    (schwarzschild M).gaussBonnetDensity x = 48 * M ^ 2 / (x 1) ^ 6 := by
  rw [schwarzschild_gaussBonnetDensity_eq_kretschmann hx, schwarzschild_kretschmann hx]

end Schwarzschild

/-! ### 5. Reissner–Nordström Spacetime -/

section ReissnerNordstrom

/-- Closed-form 4D Gauss–Bonnet density of Reissner–Nordström spacetime on `rnDomain M Q`:
`𝒢(x) = 8 (6 M² r² - 12 M Q² r + 5 Q⁴) / r⁸`. -/
theorem rn_gaussBonnetDensity {M Q : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).gaussBonnetDensity x =
      8 * (6 * M ^ 2 * (x 1) ^ 2 - 12 * M * Q ^ 2 * (x 1) + 5 * Q ^ 4) / (x 1) ^ 8 := by
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : rnF M Q (x 1) ≠ 0 := hx.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
  rw [reissnerNordstrom, DiagonalMetric.gaussBonnetDensity_diag _ hx
      (fun μ ν hμν => rn_ricci_offDiag hx hμν)]
  change (reissnerNordstrom M Q).kretschmann x -
      4 * (∑ μ : Fin 4,
        ((rnDiag M Q).diag μ x)⁻¹ ^ 2 * ((reissnerNordstrom M Q).ricci μ μ x) ^ 2) +
      ((reissnerNordstrom M Q).scalarCurvature x) ^ 2 = _
  rw [Fin.sum_univ_four, rn_kretschmann hx, rn_scalarCurvature_zero hx,
      rn_ricci_0_0 hx, rn_ricci_1_1 hx, rn_ricci_2_2 hx, rn_ricci_3_3 hx,
      rnDiag_diag_0, rnDiag_diag_1, rnDiag_diag_2, rnDiag_diag_3]
  field_simp [hr, hf, hsin]
  ring

end ReissnerNordstrom

/-! ### 6. de Sitter and anti-de Sitter Spacetimes -/

section DeSitter

/-- The 4D de Sitter Gauss–Bonnet scalar density as a constant function of cosmic time `t`:
`𝒢(t) = 24 H⁴`. -/
def deSitterGaussBonnetDensity (H _t : ℝ) : ℝ :=
  24 * H ^ 4

/-- Closed-form 4D Gauss–Bonnet density of de Sitter spacetime: `𝒢(x) = 24 H⁴`. -/
theorem deSitter_gaussBonnetDensity_eq (H : ℝ) (x : Fin 4 → ℝ) :
    (deSitter H).gaussBonnetDensity x = 24 * H ^ 4 := by
  have hric_off : ∀ μ ν : Fin 4, μ ≠ ν → (deSitter H).ricci μ ν x = 0 := by
    intro μ ν hμν
    rw [deSitter_ricci H μ ν x, deSitter, DiagonalMetric.toMetricField_val_offDiag _ x hμν,
        mul_zero]
  rw [deSitter, DiagonalMetric.gaussBonnetDensity_diag _ (Set.mem_univ x) hric_off]
  change (deSitter H).kretschmann x -
      4 * (∑ μ : Fin 4, ((deSitterDiag H).diag μ x)⁻¹ ^ 2 * ((deSitter H).ricci μ μ x) ^ 2) +
      ((deSitter H).scalarCurvature x) ^ 2 = _
  have hterm : ∀ μ : Fin 4,
      ((deSitterDiag H).diag μ x)⁻¹ ^ 2 * ((deSitter H).ricci μ μ x) ^ 2 = 9 * H ^ 4 := by
    intro μ
    have hμ : (deSitterDiag H).diag μ x ≠ 0 := (deSitterDiag H).diag_ne_zero x (Set.mem_univ x) μ
    rw [deSitter_ricci H μ μ x, deSitter, DiagonalMetric.toMetricField_val_diag]
    field_simp [hμ]
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_four, deSitter_kretschmann H x, deSitter_scalarCurvature H x]
  ring

/-- Bridge theorem: the de Sitter Gauss–Bonnet density at `x` with `x 0 = t` equals
`deSitterGaussBonnetDensity H t`. -/
theorem deSitter_gaussBonnetDensity_eq_timeFn (H t : ℝ) {x : Fin 4 → ℝ}
    (_hx : x ∈ (deSitter H).domain) (_ht : x 0 = t) :
    (deSitter H).gaussBonnetDensity x = deSitterGaussBonnetDensity H t :=
  deSitter_gaussBonnetDensity_eq H x

/-- The 4D anti-de Sitter Gauss–Bonnet scalar density as a constant function of coordinate time `t`:
`𝒢(t) = 24 / L⁴`. -/
noncomputable def antiDeSitterGaussBonnetDensity (L _t : ℝ) : ℝ :=
  24 / L ^ 4

/-- Closed-form 4D Gauss–Bonnet density of anti-de Sitter spacetime on `antiDeSitterDomain`:
`𝒢(x) = 24 / L⁴`. -/
theorem antiDeSitter_gaussBonnetDensity_eq (L : ℝ) (hL : L ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ antiDeSitterDomain) :
    (antiDeSitter L hL).gaussBonnetDensity x = 24 / L ^ 4 := by
  have hric_off : ∀ μ ν : Fin 4, μ ≠ ν → (antiDeSitter L hL).ricci μ ν x = 0 := by
    intro μ ν hμν
    rw [antiDeSitter_ricci L hL hx μ ν, antiDeSitter,
        DiagonalMetric.toMetricField_val_offDiag _ x hμν, mul_zero]
  rw [antiDeSitter, DiagonalMetric.gaussBonnetDensity_diag _ hx hric_off]
  change (antiDeSitter L hL).kretschmann x -
      4 * (∑ μ : Fin 4,
        ((antiDeSitterDiag L hL).diag μ x)⁻¹ ^ 2 * ((antiDeSitter L hL).ricci μ μ x) ^ 2) +
      ((antiDeSitter L hL).scalarCurvature x) ^ 2 = _
  have hterm : ∀ μ : Fin 4,
      ((antiDeSitterDiag L hL).diag μ x)⁻¹ ^ 2 * ((antiDeSitter L hL).ricci μ μ x) ^ 2 =
        9 / L ^ 4 := by
    intro μ
    have hμ : (antiDeSitterDiag L hL).diag μ x ≠ 0 :=
      (antiDeSitterDiag L hL).diag_ne_zero x hx μ
    rw [antiDeSitter_ricci L hL hx μ μ, antiDeSitter, DiagonalMetric.toMetricField_val_diag]
    field_simp [hL, hμ]
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_four, antiDeSitter_kretschmann L hL hx, antiDeSitter_scalarCurvature L hL hx]
  field_simp [hL]
  ring

/-- Bridge theorem: the anti-de Sitter Gauss–Bonnet density at `x ∈ (antiDeSitter L hL).domain`
with `x 0 = t` equals `antiDeSitterGaussBonnetDensity L t`. -/
theorem antiDeSitter_gaussBonnetDensity_eq_timeFn (L : ℝ) (hL : L ≠ 0) (t : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ (antiDeSitter L hL).domain) (_ht : x 0 = t) :
    (antiDeSitter L hL).gaussBonnetDensity x = antiDeSitterGaussBonnetDensity L t :=
  antiDeSitter_gaussBonnetDensity_eq L hL hx

end DeSitter

/-! ### 7. Schwarzschild–de Sitter Spacetime -/

section SchwarzschildDeSitter

/-- The 4D Gauss–Bonnet (Euler) scalar curvature density of Schwarzschild–de Sitter spacetime
equals its Kretschmann scalar: `𝒢 = 48 M² / r⁶ + (8 / 3) Λ²`. -/
theorem sds_gaussBonnetDensity {M Λ : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ sdsDomain M Λ) :
    (schwarzschildDeSitter M Λ).gaussBonnetDensity x =
      48 * M ^ 2 / (x 1) ^ 6 + 8 / 3 * Λ ^ 2 := by
  have hric_off : ∀ μ ν : Fin 4, μ ≠ ν → (schwarzschildDeSitter M Λ).ricci μ ν x = 0 := by
    intro μ ν hμν
    rw [sds_ricci hx μ ν, schwarzschildDeSitter,
        DiagonalMetric.toMetricField_val_offDiag _ x hμν, mul_zero]
  rw [schwarzschildDeSitter, DiagonalMetric.gaussBonnetDensity_diag _ hx hric_off]
  change (schwarzschildDeSitter M Λ).kretschmann x -
      4 * (∑ μ : Fin 4,
        ((sdsDiag M Λ).diag μ x)⁻¹ ^ 2 * ((schwarzschildDeSitter M Λ).ricci μ μ x) ^ 2) +
      ((schwarzschildDeSitter M Λ).scalarCurvature x) ^ 2 = _
  have hterm : ∀ μ : Fin 4,
      ((sdsDiag M Λ).diag μ x)⁻¹ ^ 2 * ((schwarzschildDeSitter M Λ).ricci μ μ x) ^ 2 = Λ ^ 2 := by
    intro μ
    have hμ : (sdsDiag M Λ).diag μ x ≠ 0 := (sdsDiag M Λ).diag_ne_zero x hx μ
    rw [sds_ricci hx μ μ, schwarzschildDeSitter, DiagonalMetric.toMetricField_val_diag]
    field_simp [hμ]
  simp_rw [hterm]
  rw [Fin.sum_univ_four, sds_kretschmann hx, sds_scalarCurvature hx]
  ring

end SchwarzschildDeSitter

end PseudoRiemannian
