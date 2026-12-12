import PseudoRiemannian.Solutions.ReissnerNordstrom
import PseudoRiemannian.Maxwell.Conservation

/-!
# Reissner–Nordström as a full Einstein–Maxwell solution

`Solutions/ReissnerNordstrom.lean` proves `G_{μν} = 8π T_{μν}` for a *prescribed* radial field
`rnFaraday Q`. Here the field is derived from the Coulomb potential `A = -(Q / r) dt`, and both
halves of the Einstein–Maxwell system are proved on `rnDomain M Q`:

* `faraday_rnPotential`: `dA = rnFaraday Q` (so `F_{tr} = -Q / r²`);
* `rn_emStress_eq`: the stress tensor built from `dA` is the one used in `rn_electrovacuum`;
* `rn_einstein_eq_emStress`: `G_{μν} = 8π T_{μν}[dA]`;
* `rn_volDensity`: `√|det g| = r² |sin θ|`;
* `rn_maxwellDiv_eq_zero`: the source-free Maxwell equations `∇_μ F^{μν} = 0`, via the
  Voss–Weyl form `∂_μ (√|g| F^{μν}) = 0` (`√|g| F^{tr} = Q |sin θ|` depends on `θ` only);
* `rn_faraday_bianchi`: the homogeneous equation `dF = 0`;
* `rn_isEinsteinMaxwell`: the packaged statement `IsEinsteinMaxwell`;
* `rn_divTensor02_emStress`: conservation `∇^μ T_{μν} = 0` of the Maxwell stress tensor.
-/

namespace PseudoRiemannian

open scoped ContDiff

/-- A partial derivative in a coordinate direction `μ` of a function of another coordinate `k`
alone vanishes (no differentiability needed). -/
theorem partialDeriv_comp_coord_of_ne {n : ℕ} (φ : ℝ → ℝ) {k μ : Fin n} (h : k ≠ μ)
    (x : Fin n → ℝ) :
    partialDeriv μ (fun y : Fin n → ℝ => φ (y k)) x = 0 := by
  by_cases hd : DifferentiableAt ℝ (fun y : Fin n → ℝ => φ (y k)) x
  · have h1 := hasDerivAt_line_partialDeriv μ hd
    have hconst : (fun t : ℝ => φ ((x + t • (Pi.single μ (1 : ℝ) : Fin n → ℝ)) k)) =
        fun _ => φ (x k) := by
      ext t
      simp [h]
    rw [hconst] at h1
    exact h1.unique (hasDerivAt_const (0 : ℝ) (φ (x k)))
  · simp [partialDeriv, fderiv_zero_of_not_differentiableAt hd]

/-- The Coulomb potential `A = -(Q / r) dt` of the Reissner–Nordström field. -/
noncomputable def rnPotential (Q : ℝ) (y : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  if μ = 0 then -Q / y 1 else 0

private theorem rnPotential_zero (Q : ℝ) :
    (fun y : Fin 4 → ℝ => rnPotential Q y 0) = fun y => (fun r : ℝ => -Q / r) (y 1) := by
  funext y; simp [rnPotential]

private theorem rnPotential_ne_zero (Q : ℝ) {ν : Fin 4} (hν : ν ≠ 0) :
    (fun y : Fin 4 → ℝ => rnPotential Q y ν) = fun _ => (0 : ℝ) := by
  funext y; simp [rnPotential, hν]

/-- The Coulomb potential is smooth on `{r ≠ 0}`. -/
theorem contDiffOn_rnPotential (Q : ℝ) (k : WithTop ℕ∞) (ν : Fin 4) :
    ContDiffOn ℝ k (fun y => rnPotential Q y ν) {y : Fin 4 → ℝ | y 1 ≠ 0} := by
  by_cases hν : ν = 0
  · subst hν
    rw [rnPotential_zero]
    exact contDiffOn_const.div
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).contDiff.contDiffOn
      fun y hy => hy
  · rw [rnPotential_ne_zero Q hν]
    exact contDiffOn_const

/-- The Coulomb potential is smooth on the Reissner–Nordström chart. -/
theorem contDiffOn_rnPotential_domain (M Q : ℝ) (k : WithTop ℕ∞) (ν : Fin 4) :
    ContDiffOn ℝ k (fun y => rnPotential Q y ν) (reissnerNordstrom M Q).domain :=
  (contDiffOn_rnPotential Q k ν).mono fun _ hy => hy.1.ne'

private theorem partialDeriv_rnPotential (Q : ℝ) {x : Fin 4 → ℝ} (hx : x 1 ≠ 0) (μ ν : Fin 4) :
    partialDeriv μ (fun y => rnPotential Q y ν) x =
      if ν = 0 ∧ μ = 1 then Q / (x 1) ^ 2 else 0 := by
  by_cases hν : ν = 0
  · subst hν
    rw [rnPotential_zero]
    have hd : HasDerivAt (fun r : ℝ => -Q / r) (Q / (x 1) ^ 2) (x 1) := by
      have h := (hasDerivAt_inv hx).const_mul (-Q)
      convert h using 1
      · funext r; simp [div_eq_mul_inv]
      · field_simp
    rw [partialDeriv_comp_coord_of_hasDerivAt μ 1 hd]
    by_cases hμ : μ = 1
    · subst hμ; simp
    · simp [hμ, Ne.symm hμ]
  · rw [rnPotential_ne_zero Q hν]
    simp [hν]

/-- The field strength of the Coulomb potential is the radial field `rnFaraday Q`:
`F_{tr} = -Q / r²`, `F_{rt} = Q / r²`, all other components zero. -/
theorem faraday_rnPotential (Q : ℝ) {x : Fin 4 → ℝ} (hx : x 1 ≠ 0) (μ ν : Fin 4) :
    faraday (rnPotential Q) x μ ν = rnFaraday Q μ ν x := by
  unfold faraday
  rw [partialDeriv_rnPotential Q hx, partialDeriv_rnPotential Q hx]
  unfold rnFaraday
  fin_cases μ <;> fin_cases ν <;> simp [neg_div]

variable {M Q : ℝ} {x : Fin 4 → ℝ}

/-- The stress tensor of `F = dA` for the Coulomb potential is the electromagnetic stress tensor
`rnEMStressEnergy` used in `rn_electrovacuum`. -/
theorem rn_emStress_eq (hx : x ∈ rnDomain M Q) (μ ν : Fin 4) :
    (reissnerNordstrom M Q).emStress (faraday (rnPotential Q)) μ ν x =
      rnEMStressEnergy M Q μ ν x := by
  rw [(reissnerNordstrom M Q).emStress_congr
    (F' := fun y a b => rnFaraday Q a b y) (fun a b => faraday_rnPotential Q hx.1.ne' a b)]
  rfl

/-- **Einstein equations with the field derived from the potential**:
`G_{μν} = 8π T_{μν}[dA]` on `rnDomain M Q` for `A = -(Q / r) dt`. -/
theorem rn_einstein_eq_emStress (hx : x ∈ rnDomain M Q) (μ ν : Fin 4) :
    (reissnerNordstrom M Q).einstein μ ν x =
      8 * Real.pi * (reissnerNordstrom M Q).emStress (faraday (rnPotential Q)) μ ν x := by
  rw [rn_emStress_eq hx, rn_electrovacuum hx]

/-- The Reissner–Nordström volume density: `√|det g| = r² |sin θ|`. -/
theorem rn_volDensity (hx : x ∈ rnDomain M Q) :
    (reissnerNordstrom M Q).volDensity x = (x 1) ^ 2 * |Real.sin (x 2)| := by
  have hf : rnF M Q (x 1) ≠ 0 := hx.2.1
  have hdet : ((reissnerNordstrom M Q).val x).det = -((x 1) ^ 2 * |Real.sin (x 2)|) ^ 2 := by
    rw [reissnerNordstrom, DiagonalMetric.toMetricField_val, Matrix.det_diagonal,
      Fin.prod_univ_four]
    simp only [rnDiag_diag_0, rnDiag_diag_1, rnDiag_diag_2, rnDiag_diag_3]
    rw [mul_pow, sq_abs]
    field_simp
  unfold MetricField.volDensity
  rw [hdet, abs_neg, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- `√|g| F^{μν}` for the Coulomb field, as a function of `θ` alone. -/
private noncomputable def rnFluxDensity (Q : ℝ) (μ ν : Fin 4) (θ : ℝ) : ℝ :=
  if μ = 0 ∧ ν = 1 then Q * |Real.sin θ| else if μ = 1 ∧ ν = 0 then -Q * |Real.sin θ| else 0

private theorem rn_volDensity_mul_faradayUp {y : Fin 4 → ℝ} (hy : y ∈ rnDomain M Q)
    (μ ν : Fin 4) :
    (reissnerNordstrom M Q).volDensity y *
        (reissnerNordstrom M Q).faradayUp (faraday (rnPotential Q)) y μ ν =
      rnFluxDensity Q μ ν (y 2) := by
  have hr : y 1 ≠ 0 := hy.1.ne'
  have hf : rnF M Q (y 1) ≠ 0 := hy.2.1
  have hinv : ∀ i j : Fin 4, (reissnerNordstrom M Q).inv y i j =
      if i = j then ((rnDiag M Q).diag i y)⁻¹ else 0 :=
    fun i j => (rnDiag M Q).toMetricField_inv_apply hy i j
  rw [rn_volDensity hy]
  unfold MetricField.faradayUp
  simp only [hinv, faraday_rnPotential Q hr, Fin.sum_univ_four]
  unfold rnFluxDensity rnFaraday
  fin_cases μ <;> fin_cases ν <;>
    simp [rnDiag_diag_0, rnDiag_diag_1] <;> field_simp

/-- **Source-free Maxwell equations** on Reissner–Nordström: `∇_μ F^{μν} = 0` for `F = dA`,
`A = -(Q / r) dt`, everywhere on `rnDomain M Q`. -/
theorem rn_maxwellDiv_eq_zero (hx : x ∈ rnDomain M Q) (ν : Fin 4) :
    (reissnerNordstrom M Q).maxwellDiv (faraday (rnPotential Q)) ν x = 0 := by
  set g := reissnerNordstrom M Q with hgdef
  have hg : g.IsSmooth 1 := rn_isSmooth M Q 1
  have hA : ∀ b : Fin 4, ContDiffOn ℝ 2 (fun y => rnPotential Q y b) g.domain :=
    fun b => contDiffOn_rnPotential_domain M Q 2 b
  have hFd : ∀ a b : Fin 4, DifferentiableAt ℝ (fun y => faraday (rnPotential Q) y a b) x := by
    intro a b
    unfold faraday
    exact (differentiableAt_partialDeriv a g.isOpen_domain hx le_rfl (hA b)).fun_sub
      (differentiableAt_partialDeriv b g.isOpen_domain hx le_rfl (hA a))
  have hVW := g.volDensity_mul_maxwellDiv hx hg hFd
    (fun a b => faraday_antisymm (rnPotential Q) x a b) ν
  have hterm : ∀ μ : Fin 4,
      partialDeriv μ (fun y => g.volDensity y * g.faradayUp (faraday (rnPotential Q)) y μ ν) x =
        0 := by
    intro μ
    rw [partialDeriv_congr_on μ g.isOpen_domain hx
      (g := fun y => rnFluxDensity Q μ ν (y 2)) (fun y hy => rn_volDensity_mul_faradayUp hy μ ν)]
    by_cases hμ : (2 : Fin 4) = μ
    · subst hμ
      have hzero : (fun y : Fin 4 → ℝ => rnFluxDensity Q 2 ν (y 2)) = fun _ => (0 : ℝ) := by
        funext y; simp [rnFluxDensity]
      rw [hzero, partialDeriv_const]
    · exact partialDeriv_comp_coord_of_ne (rnFluxDensity Q μ ν) hμ x
  rw [Finset.sum_eq_zero fun μ _ => hterm μ] at hVW
  rcases mul_eq_zero.mp hVW with h | h
  · exact absurd h (g.volDensity_ne_zero hx)
  · exact h

/-- **Homogeneous Maxwell equation** `dF = 0` on Reissner–Nordström. -/
theorem rn_faraday_bianchi (hx : x ∈ rnDomain M Q) (l μ ν : Fin 4) :
    partialDeriv l (fun y => faraday (rnPotential Q) y μ ν) x +
      partialDeriv μ (fun y => faraday (rnPotential Q) y ν l) x +
      partialDeriv ν (fun y => faraday (rnPotential Q) y l μ) x = 0 :=
  faraday_bianchi (reissnerNordstrom M Q).isOpen_domain hx
    (fun b => contDiffOn_rnPotential_domain M Q 2 b) l μ ν

/-- **Reissner–Nordström is a source-free Einstein–Maxwell solution** with the Coulomb potential
`A = -(Q / r) dt`, for all `M Q : ℝ`, on `rnDomain M Q`. -/
theorem rn_isEinsteinMaxwell (M Q : ℝ) :
    (reissnerNordstrom M Q).IsEinsteinMaxwell (rnPotential Q) :=
  ⟨rn_isSmooth M Q 2, fun b => contDiffOn_rnPotential_domain M Q 2 b,
    fun _ hx => ⟨rn_einstein_eq_emStress hx, rn_maxwellDiv_eq_zero hx⟩⟩

/-- **Energy–momentum conservation** of the Coulomb field on Reissner–Nordström:
`∇^μ T_{μν} = 0`. -/
theorem rn_divTensor02_emStress (hx : x ∈ rnDomain M Q) (ν : Fin 4) :
    (reissnerNordstrom M Q).divTensor02
        (fun y a b => (reissnerNordstrom M Q).emStress (faraday (rnPotential Q)) a b y) ν x = 0 :=
  (rn_isEinsteinMaxwell M Q).divTensor02_emStress hx ν

end PseudoRiemannian
