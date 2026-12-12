import PseudoRiemannian.Solutions.CarterMetricKerrNewmanTower
import PseudoRiemannian.Solutions.KerrNewmanMaxwell
import PseudoRiemannian.Symmetry.LorentzForce

/-!
# Carter's constant for charged particles in Kerr–Newman

A test particle with charge-to-mass ratio `e` in the Kerr–Newman field `F = dA`,
`A = knPotential a Q` (Programme E, `Solutions/KerrNewmanMaxwell.lean`), obeys
`γ'' + Γ γ' γ' = e g⁻¹ F γ'` (`MetricField.IsLorentzCurve`). Carter's constant
`K_{ab} γ'^a γ'^b` is conserved along it.

## Main results

* `sum_knGT_mul_lT`: `g · L = K` for Kerr–Newman, where `L = CarterKerr.lT` is the same polynomial
  mixed tensor as for Kerr (`L = r² δ - V ⊗ w - Σ ∂_r ⊗ dr`, independent of `M` and `Q`).
* `lT_knFaraday_symm`: `L^c_b F_{cd} + L^c_d F_{cb} = 0`, i.e. the Kerr–Newman field is aligned
  with Carter's tensor (in the Carter frame both are block-diagonal on `{e⁰, e¹}`, `{e², e³}`, and
  `L` is a multiple of the identity on each block).
* `kn_lorentz_alignment`: hence the Lorentz force does no `K`-work.
* **`kn_carterConstant_const_charged`**: conservation of `K(γ', γ')` along every `C²` charged
  particle trajectory in `knDomain M a Q` (`a ≠ 0`).
-/

namespace PseudoRiemannian

open CarterKerr MetricField CarterKN

variable {M a Q : ℝ}

/-- Index raising check `g · L = K` for the Kerr–Newman Carter tensor. -/
theorem CarterKN.sum_knGT_mul_lT (M a Q r c : ℝ) (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0)
    (d b : Fin 4) :
    ∑ e : Fin 4, knGT M a Q r c d e * lT a r c e b = knKT M a Q r c d b := by
  fin_cases d <;> fin_cases b <;>
    simp only [Fin.sum_univ_four, knGT, lT, knKT, knXT,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    field_simp <;> ring

/-- Symmetry of the Kerr–Newman Carter tensor table. -/
theorem CarterKN.knKT_symm (M a Q r c : ℝ) (i j : Fin 4) : knKT M a Q r c i j = knKT M a Q r c j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- **Alignment of the Kerr–Newman field with Carter's tensor**:
`L^c_b F_{cd} + L^c_d F_{cb} = 0` for `L = lT`, `F = knFaraday`. -/
theorem lT_knFaraday_symm (a Q r θ : ℝ) (hS : kerrSigma a r θ ≠ 0) (b d : Fin 4) :
    ∑ c : Fin 4, lT a r (Real.cos θ) c b * knFaraday a Q r θ c d +
      ∑ c : Fin 4, lT a r (Real.cos θ) c d * knFaraday a Q r θ c b = 0 := by
  have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
  unfold kerrSigma at hS
  fin_cases b <;> fin_cases d <;>
    simp [Fin.sum_univ_four, lT, knFaraday, antisymm6, kerrSigma] <;>
    field_simp <;> (try rw [hs]) <;> ring

/-- On `knDomain`, the Lorentz force of the Kerr–Newman field does no work on Carter's
quadratic form. -/
theorem kn_lorentz_alignment {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) (v : Fin 4 → ℝ) :
    ∑ i : Fin 4, ∑ j : Fin 4, knCarterTensor M a Q x i j *
      ((∑ c : Fin 4, ∑ d : Fin 4,
          (knMetric M a Q).inv x i c * faraday (knPotential a Q) x c d * v d) * v j +
        v i * (∑ c : Fin 4, ∑ d : Fin 4,
          (knMetric M a Q).inv x j c * faraday (knPotential a Q) x c d * v d)) = 0 := by
  have hS : x 1 ^ 2 + a ^ 2 * Real.cos (x 2) ^ 2 ≠ 0 := hx.1.ne'
  refine (knMetric M a Q).lorentz_alignment_of_mixed (K := knCarterTensor M a Q x)
    (L := fun c b => lT a (x 1) (Real.cos (x 2)) c b)
    (F := fun c d => faraday (knPotential a Q) x c d) hx ?_ ?_ ?_ v
  · intro i j
    rw [Finset.sum_congr rfl fun c _ => by rw [knMetric_val_eq_knGT hx]]
    exact (sum_knGT_mul_lT M a Q _ _ hS i j).symm
  · intro i j
    exact knKT_symm M a Q _ _ i j
  · intro b d
    simp only [faraday_knPotential a Q hx.1]
    exact lT_knFaraday_symm a Q (x 1) (x 2) hx.1.ne' b d

/-- **Conservation of Carter's constant for charged particles in Kerr–Newman.** Along every
`C²` solution `γ` of the Lorentz-force equation `γ'' + Γ γ' γ' = e g⁻¹ F γ'` in `knDomain M a Q`
(`F = dA`, `A = knPotential a Q`, `a ≠ 0`) on a convex parameter set, `K_{ab} γ'^a γ'^b` is
constant. -/
theorem kn_carterConstant_const_charged (ha : a ≠ 0) {e : ℝ} {γ : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hγ : ∀ s ∈ I, ∀ μ : Fin 4, ContDiffAt ℝ 2 (fun t => γ t μ) s)
    (hcurve : (knMetric M a Q).IsLorentzCurve (faraday (knPotential a Q)) e γ I)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    killingTensorInner (knCarterTensor M a Q) γ s₁ =
      killingTensorInner (knCarterTensor M a Q) γ s₂ :=
  (knMetric M a Q).killingTensorInner_const_lorentz hI
    (fun s hs => differentiableAt_knCarterTensor (hcurve s hs).1) hγ
    (fun s hs => kn_isKillingTensorAt_carter ha (hcurve s hs).1) hcurve
    (fun s hs v => kn_lorentz_alignment (hcurve s hs).1 v) hs₁ hs₂

end PseudoRiemannian
