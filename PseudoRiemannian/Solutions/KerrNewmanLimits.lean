import PseudoRiemannian.Basic.Atlas
import PseudoRiemannian.Solutions.KerrNewmanMetric
import PseudoRiemannian.Solutions.ReissnerNordstromMaxwell
import PseudoRiemannian.Solutions.Schwarzschild

/-!
# The Kerr–Newman specialisation lattice (metric level)

The Kerr–Newman family `knMetric M a Q` (Carter coframe, Boyer–Lindquist coordinates)
specialises as follows:

```
            KN(M, a, Q)
     Q = 0 ↙          ↘ a = 0
   Kerr(M, a)        RN(M, Q)
     a = 0 ↘          ↙ Q = 0
          Schwarzschild(M)
                 ↓ M = 0
          flat (Riemann = 0)
```

* `knMetric_charge_zero` (in `KerrNewmanMetric`): `knMetric M a 0 = kerrMetric M a`, an
  equality of `MetricField`s (same domain, same components).
* `knMetric_zero_spin_eq_rn`: at `a = 0` the Carter chart and the Reissner–Nordström chart
  have different domains (the Carter chart allows `r < 0`; the RN chart allows `Δ < 0`). On
  their common region `knRNRegion M Q = {r > 0, Δ > 0, sin θ ≠ 0}` the metrics agree, hence
  so do the connection, curvature and Einstein tensor (`kn_einstein_zero_spin`, …).
* `reissnerNordstrom_charge_zero`: `reissnerNordstrom M 0 = schwarzschild M` as `MetricField`s,
  and the RN potential vanishes (`rnPotential_charge_zero`).
* `kerrMetric_zero_eq_schwarzschild` (existing, `KerrSpecification`) closes the square on the
  Schwarzschild exterior.
* `schwarzschild_zero_mass_riemann`: at `M = 0` every Riemann component vanishes. This is
  flatness in spherical coordinates; we do **not** construct the coordinate change to the
  Cartesian `minkowski` metric.
-/

namespace PseudoRiemannian

private theorem matrix_four_eq' (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A = !![A 0 0, A 0 1, A 0 2, A 0 3;
           A 1 0, A 1 1, A 1 2, A 1 3;
           A 2 0, A 2 1, A 2 2, A 2 3;
           A 3 0, A 3 1, A 3 2, A 3 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-! ### Zero spin: Kerr–Newman → Reissner–Nordström -/

/-- The common region of the zero-spin Carter chart and the Reissner–Nordström chart:
`r > 0`, `Δ = r² - 2Mr + Q² > 0`, `sin θ ≠ 0`. -/
def knRNRegion (M Q : ℝ) : Set (Fin 4 → ℝ) :=
  {x | 0 < x 1 ∧ 0 < knDelta M 0 Q (x 1) ∧ Real.sin (x 2) ≠ 0}

theorem knDelta_zero_spin (M Q r : ℝ) (hr : r ≠ 0) : knDelta M 0 Q r = r ^ 2 * rnF M Q r := by
  unfold knDelta rnF
  field_simp
  ring

/-- The zero-spin Carter chart meets the RN chart exactly in `knRNRegion M Q`. -/
theorem knDomain_zero_inter_rnDomain (M Q : ℝ) :
    knDomain M 0 Q ∩ rnDomain M Q = knRNRegion M Q := by
  ext x
  constructor
  · rintro ⟨hk, hr⟩
    exact ⟨hr.1, hk.2.1, hk.2.2⟩
  · intro hx
    have hr : x 1 ≠ 0 := hx.1.ne'
    refine ⟨⟨?_, hx.2.1, hx.2.2⟩, hx.1, ?_, hx.2.2⟩
    · simpa [kerrSigma] using pow_pos hx.1 2
    · intro hf
      have h := hx.2.1
      rw [knDelta_zero_spin M Q _ hr, hf, mul_zero] at h
      exact lt_irrefl 0 h

theorem isOpen_knRNRegion (M Q : ℝ) : IsOpen (knRNRegion M Q) := by
  rw [← knDomain_zero_inter_rnDomain]
  exact (isOpen_knDomain M 0 Q).inter (isOpen_rnDomain M Q)

variable {M Q : ℝ} {x : Fin 4 → ℝ}

/-- At zero spin the Carter construction gives the Reissner–Nordström metric throughout the
common region. -/
theorem knMetric_zero_spin_eq_rn (hx : x ∈ knRNRegion M Q) :
    (knMetric M 0 Q).val x = (reissnerNordstrom M Q).val x := by
  have hk : x ∈ knDomain M 0 Q ∩ rnDomain M Q := by
    rwa [knDomain_zero_inter_rnDomain]
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : rnF M Q (x 1) ≠ 0 := hk.2.2.1
  have hSig : kerrSigma 0 (x 1) (x 2) = x 1 ^ 2 := by unfold kerrSigma; ring
  have hD := knDelta_zero_spin M Q (x 1) hr
  have h30 := ((knMetric M 0 Q).symm_apply hk.1 3 0).trans (knMetric_val_03 M 0 Q hk.1)
  rw [matrix_four_eq' ((knMetric M 0 Q).val x), knMetric_val_00 M 0 Q hk.1,
    knMetric_val_03 M 0 Q hk.1, knMetric_val_11 M 0 Q hk.1, knMetric_val_22 M 0 Q hk.1,
    h30, knMetric_val_33 M 0 Q hk.1]
  simp only [knMetric, Matrix.of_apply, Fin.sum_univ_four, knCoframeMatrix, mul_zero,
    zero_mul, add_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reissnerNordstrom, DiagonalMetric.toMetricField_val_apply, rnDiag_diag_0,
      rnDiag_diag_1, rnDiag_diag_2, rnDiag_diag_3, hSig, hD]
  all_goals first | (field_simp; done) | (unfold rnF; field_simp; done) |
    (unfold rnF; field_simp; ring)

/-- The Levi-Civita connection specialises componentwise at zero spin. -/
theorem kn_christoffel_zero_spin (hx : x ∈ knRNRegion M Q) (l μ ν : Fin 4) :
    (knMetric M 0 Q).christoffel l μ ν x = (reissnerNordstrom M Q).christoffel l μ ν x :=
  MetricField.christoffel_eq_of_eqOn (isOpen_knRNRegion M Q) hx
    (fun _ hy => knMetric_zero_spin_eq_rn hy) l μ ν

/-- The mixed Riemann tensor specialises componentwise at zero spin. -/
theorem kn_riemann_zero_spin (hx : x ∈ knRNRegion M Q) (l μ ν σ : Fin 4) :
    (knMetric M 0 Q).riemann l μ ν σ x = (reissnerNordstrom M Q).riemann l μ ν σ x :=
  MetricField.riemann_eq_of_eqOn (isOpen_knRNRegion M Q) hx
    (fun _ hy => knMetric_zero_spin_eq_rn hy) l μ ν σ

/-- The Einstein tensor specialises componentwise at zero spin. -/
theorem kn_einstein_zero_spin (hx : x ∈ knRNRegion M Q) (μ ν : Fin 4) :
    (knMetric M 0 Q).einstein μ ν x = (reissnerNordstrom M Q).einstein μ ν x :=
  MetricField.einstein_eq_of_eqOn (isOpen_knRNRegion M Q) hx
    (fun _ hy => knMetric_zero_spin_eq_rn hy) μ ν

/-! ### Zero charge: Reissner–Nordström → Schwarzschild -/

theorem rnF_charge_zero (M r : ℝ) : rnF M 0 r = 1 - 2 * M / r := by
  unfold rnF
  ring

theorem rnDomain_charge_zero (M : ℝ) : rnDomain M 0 = schwarzschildDomain M := by
  ext x
  simp [rnDomain, schwarzschildDomain, rnF_charge_zero]

private theorem staticSphericalDiag_congr {f f' : ℝ → ℝ} (hf : ContinuousOn f {r | 0 < r})
    (hf' : ContinuousOn f' {r | 0 < r}) (h : f = f') :
    staticSphericalDiag f hf = staticSphericalDiag f' hf' := by
  subst h
  rfl

/-- At zero charge the Reissner–Nordström metric *is* the Schwarzschild metric. -/
theorem reissnerNordstrom_charge_zero (M : ℝ) : reissnerNordstrom M 0 = schwarzschild M := by
  unfold reissnerNordstrom schwarzschild rnDiag schwarzschildDiag
  rw [staticSphericalDiag_congr _ _ (funext (rnF_charge_zero M))]

/-- At zero charge the Reissner–Nordström potential vanishes identically. -/
theorem rnPotential_charge_zero : rnPotential 0 = fun _ _ => 0 := by
  funext y μ
  simp [rnPotential]

/-! ### Zero mass: Schwarzschild → flat -/

/-- At `M = 0` the Schwarzschild metric (flat space in spherical coordinates) has vanishing
Riemann tensor on its whole domain. -/
theorem schwarzschild_zero_mass_riemann (hx : x ∈ schwarzschildDomain 0) (ρ σ μ ν : Fin 4) :
    (schwarzschild 0).riemann ρ σ μ ν x = 0 := by
  by_cases h : ρ = σ ∨ μ = ν ∨ (¬(ρ = μ ∧ σ = ν) ∧ ¬(ρ = ν ∧ σ = μ))
  · exact schwarzschild_riemann_eq_zero hx h
  -- the remaining components are `R^ρ_{σρσ}` and `R^ρ_{σσρ} = -R^ρ_{σρσ}` with `ρ ≠ σ`
  have key : ∀ ρ σ : Fin 4, ρ ≠ σ → (schwarzschild 0).riemann ρ σ ρ σ x = 0 := by
    intro ρ σ hρσ
    fin_cases ρ <;> fin_cases σ <;> simp at hρσ <;>
      simp [schwarzschild_riemann_0_1_0_1 hx, schwarzschild_riemann_0_2_0_2 hx,
        schwarzschild_riemann_0_3_0_3 hx, schwarzschild_riemann_1_2_1_2 hx,
        schwarzschild_riemann_1_3_1_3 hx, schwarzschild_riemann_2_3_2_3 hx,
        schwarzschild_riemann_1_0_1_0 hx, schwarzschild_riemann_2_0_2_0 hx,
        schwarzschild_riemann_3_0_3_0 hx, schwarzschild_riemann_2_1_2_1 hx,
        schwarzschild_riemann_3_1_3_1 hx, schwarzschild_riemann_3_2_3_2 hx]
  have hρσ : ρ ≠ σ := fun e => h (Or.inl e)
  by_cases h1 : ρ = μ ∧ σ = ν
  · obtain ⟨rfl, rfl⟩ := h1
    exact key ρ σ hρσ
  · have h2 : ρ = ν ∧ σ = μ := by
      by_contra h2
      exact h (Or.inr (Or.inr ⟨h1, h2⟩))
    obtain ⟨rfl, rfl⟩ := h2
    rw [MetricField.riemann_antisymm_last, key ρ σ hρσ, neg_zero]

/-- Corollary: the fully uncharged, non-rotating, massless member of the Kerr–Newman family is
flat on the common region of the Carter and Schwarzschild charts. -/
theorem kn_trivial_riemann (hx : x ∈ knRNRegion 0 0) (ρ σ μ ν : Fin 4) :
    (knMetric 0 0 0).riemann ρ σ μ ν x = 0 := by
  rw [kn_riemann_zero_spin hx, reissnerNordstrom_charge_zero]
  have hx' : x ∈ schwarzschildDomain 0 := by
    rw [← rnDomain_charge_zero]
    exact ((knDomain_zero_inter_rnDomain 0 0).symm ▸ hx : x ∈ knDomain 0 0 0 ∩ rnDomain 0 0).2
  exact schwarzschild_zero_mass_riemann hx' ρ σ μ ν

end PseudoRiemannian
