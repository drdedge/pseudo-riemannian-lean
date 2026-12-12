import PseudoRiemannian.Solutions.Schwarzschild
import PseudoRiemannian.Basic.Atlas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Worked example: adding your own metric (Schwarzschild in ingoing Eddington–Finkelstein form)

This module is the compiled companion of `docs/TUTORIAL.md`. It adds a new chart metric to the
library and proves the standard facts about it, in the order a new contributor would:

1. **Domain.** Pick an open set of coordinate values on which the metric is non-degenerate.
2. **Components.** Write `g_{μν}(x)` as an explicit `Matrix (Fin 4) (Fin 4) ℝ`.
3. **Non-degeneracy.** Compute the determinant and package everything as a `MetricField 4`.
4. **Regularity.** Prove `IsSmooth k` on the domain.
5. **Curvature.** Here we use the *chart-transition route*: a `ChartTransition` to the existing
   Schwarzschild chart transports the vacuum equations and the Kretschmann scalar. (The general
   coordinate route and the frame route are described in the tutorial.)
6. **Non-vacuity.** Check that the new chart really does something the old one did not: its
   domain contains points on the horizon `r = 2M`, where `g_{vv} = 0` but `det g ≠ 0`.

Coordinates are `x = (v, r, θ, φ)` with `x 0 = v`, `x 1 = r`, `x 2 = θ`, `x 3 = φ`, signature
`(-,+,+,+)`, and the line element is

`ds² = -(1 - 2M/r) dv² + 2 dv dr + r² dθ² + r² sin²θ dφ²`.

## Scope

Everything is chart-level. The vacuum equations and the Kretschmann formula are proved on the
overlap with the Schwarzschild chart, that is, away from `r = 2M`. On the horizon itself the
chart-transition argument does not apply, and this module does not prove the vacuum equations
there; a direct coordinate computation (or a continuity argument for the Einstein tensor) would
be needed.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

namespace IngoingEF

/-! ## Step 1. The coordinate domain -/

/-- The ingoing Eddington–Finkelstein chart domain: `r > 0` and `sin θ ≠ 0`. Unlike
`schwarzschildDomain`, it does **not** exclude `r = 2M`. -/
def efDomain : Set (Fin 4 → ℝ) := {x | 0 < x 1 ∧ Real.sin (x 2) ≠ 0}

/-- The EF domain is open. -/
theorem isOpen_efDomain : IsOpen efDomain := by
  have h1 : Continuous fun p : Fin 4 → ℝ => p 1 := continuous_apply 1
  have h2 : Continuous fun p : Fin 4 → ℝ => Real.sin (p 2) :=
    Real.continuous_sin.comp (continuous_apply 2)
  show IsOpen ({x : Fin 4 → ℝ | 0 < x 1} ∩ {x | Real.sin (x 2) ≠ 0})
  exact (isOpen_lt continuous_const h1).inter (isOpen_ne_fun h2 continuous_const)

/-! ## Step 2. The metric components -/

/-- The ingoing EF metric matrix `g_{μν}(v, r, θ, φ)`. -/
noncomputable def efMatrix (M : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν =>
    match μ, ν with
    | 0, 0 => -(1 - 2 * M / x 1)
    | 0, 1 => 1
    | 1, 0 => 1
    | 2, 2 => x 1 ^ 2
    | 3, 3 => x 1 ^ 2 * Real.sin (x 2) ^ 2
    | _, _ => 0

/-- The EF metric matrix is symmetric. -/
theorem efMatrix_isSymm (M : ℝ) (x : Fin 4 → ℝ) : (efMatrix M x).IsSymm := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> rfl

/-! ## Step 3. Non-degeneracy and the `MetricField` -/

/-- `det g = -r⁴ sin²θ`, independent of `M`: in particular it does not vanish at `r = 2M`. -/
theorem efMatrix_det (M : ℝ) (x : Fin 4 → ℝ) :
    (efMatrix M x).det = -(x 1 ^ 4 * Real.sin (x 2) ^ 2) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove, efMatrix]
  ring

/-- Schwarzschild in ingoing Eddington–Finkelstein coordinates, as a `MetricField 4`. -/
noncomputable def efMetric (M : ℝ) : MetricField 4 where
  domain := efDomain
  isOpen_domain := isOpen_efDomain
  val := efMatrix M
  symm := fun x _ => efMatrix_isSymm M x
  det_ne_zero := fun x hx => by
    rw [efMatrix_det]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hx.1.ne') (pow_ne_zero _ hx.2))

@[simp]
theorem efMetric_domain (M : ℝ) : (efMetric M).domain = efDomain := rfl

theorem efMetric_val (M : ℝ) (x : Fin 4 → ℝ) : (efMetric M).val x = efMatrix M x := rfl

/-! ## Step 4. Regularity -/

private theorem contDiff_coord {k : WithTop ℕ∞} (i : Fin 4) :
    ContDiff ℝ k (fun y : Fin 4 → ℝ => y i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff

/-- The EF metric is `C^k` on its domain for every `k`. -/
theorem efMetric_isSmooth (M : ℝ) (k : WithTop ℕ∞) : (efMetric M).IsSmooth k := by
  have hr : ContDiffOn ℝ k (fun y : Fin 4 → ℝ => y 1) efDomain := (contDiff_coord 1).contDiffOn
  have hs : ContDiffOn ℝ k (fun y : Fin 4 → ℝ => Real.sin (y 2)) efDomain :=
    (Real.contDiff_sin.comp (contDiff_coord 2)).contDiffOn
  have h00 : ContDiffOn ℝ k (fun y : Fin 4 → ℝ => -(1 - 2 * M / y 1)) efDomain :=
    (contDiffOn_const.sub (contDiffOn_const.div hr fun y hy => hy.1.ne')).neg
  intro μ ν
  fin_cases μ <;> fin_cases ν
  all_goals simp only [efMetric, efMatrix, Matrix.of_apply]
  all_goals first
    | exact contDiffOn_const
    | exact h00
    | exact hr.pow 2
    | exact (hr.pow 2).mul (hs.pow 2)

/-! ## Step 5. Curvature via a chart transition to Schwarzschild coordinates -/

/-- Schwarzschild time as a function of EF coordinates:
`t = v - r - 2M log |r - 2M|` (Mathlib's `Real.log` is `log |·|`). -/
noncomputable def schwarzschildTime (M : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  x 0 - x 1 - 2 * M * Real.log (x 1 - 2 * M)

/-- The coordinate change `(v, r, θ, φ) ↦ (t, r, θ, φ)` from EF to Schwarzschild coordinates. -/
noncomputable def efToSchwarzschild (M : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  Function.update x 0 (schwarzschildTime M x)

theorem efToSchwarzschild_apply (M : ℝ) (x : Fin 4 → ℝ) (i : Fin 4) :
    efToSchwarzschild M x i = if i = 0 then schwarzschildTime M x else x i := by
  simp [efToSchwarzschild, Function.update_apply]

private theorem r_sub_ne_zero {M : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ schwarzschildDomain M) :
    x 1 - 2 * M ≠ 0 := by
  obtain ⟨hr, hF, -⟩ := hx
  intro h
  apply hF
  rw [show 2 * M = x 1 by linarith, div_self hr.ne']
  ring

/-- The radial part `-r - 2M log |r - 2M|` of Schwarzschild time. -/
private noncomputable def radialPart (M s : ℝ) : ℝ := -s - 2 * M * Real.log (s - 2 * M)

/-- Radial derivative of `t(v, r)`: `∂t/∂r = -1 - 2M/(r - 2M) = -(1 - 2M/r)⁻¹`. -/
private theorem hasDerivAt_timeRadial {M r : ℝ} (hr : r ≠ 0) (hne : r - 2 * M ≠ 0) :
    HasDerivAt (radialPart M) (-(1 - 2 * M / r)⁻¹) r := by
  have h1 : HasDerivAt (fun s : ℝ => s - 2 * M) 1 r := by
    simpa using (hasDerivAt_id r).sub_const (2 * M)
  have h2 : HasDerivAt (fun s : ℝ => Real.log (s - 2 * M)) (1 / (r - 2 * M)) r :=
    HasDerivAt.log h1 hne
  have h3 := HasDerivAt.sub (HasDerivAt.neg (hasDerivAt_id' r)) (HasDerivAt.const_mul (2 * M) h2)
  convert h3 using 1
  · funext s
    simp [radialPart]
  have hF : 1 - 2 * M / r = (r - 2 * M) / r := by field_simp
  rw [hF, inv_div]
  field_simp
  ring

private theorem partialDeriv_schwarzschildTime {M : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain M) (μ : Fin 4) :
    partialDeriv μ (schwarzschildTime M) x =
      (if (0 : Fin 4) = μ then 1 else 0) +
        (if (1 : Fin 4) = μ then -(1 - 2 * M / x 1)⁻¹ else 0) := by
  have hφ := hasDerivAt_timeRadial (M := M) hx.1.ne' (r_sub_ne_zero hx)
  have hfun : schwarzschildTime M =
      fun y : Fin 4 → ℝ => y 0 + radialPart M (y 1) := by
    funext y
    simp only [schwarzschildTime, radialPart]
    ring
  have hd0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).differentiableAt
  have hd1' : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).differentiableAt
  have hd1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => radialPart M (y 1)) x :=
    DifferentiableAt.comp (g := radialPart M) x hφ.differentiableAt hd1'
  rw [hfun, partialDeriv_add μ hd0 hd1, partialDeriv_coord μ 0 x,
    partialDeriv_comp_coord_of_hasDerivAt μ 1 hφ]

/-- The Jacobian of the EF-to-Schwarzschild map. -/
theorem jacobian_efToSchwarzschild {M : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ schwarzschildDomain M) :
    jacobian (efToSchwarzschild M) x =
      Matrix.of fun α μ =>
        if α = 0 then
          (if (0 : Fin 4) = μ then 1 else 0) +
            (if (1 : Fin 4) = μ then -(1 - 2 * M / x 1)⁻¹ else 0)
        else if α = μ then 1 else 0 := by
  ext α μ
  simp only [jacobian, Matrix.of_apply, efToSchwarzschild_apply]
  by_cases hα : α = 0
  · subst hα
    simp only [ite_true]
    exact partialDeriv_schwarzschildTime hx μ
  · simp only [hα, ite_false]
    exact partialDeriv_coord μ α x

private theorem schwarzschild_val_apply (M : ℝ) (y : Fin 4 → ℝ) (i j : Fin 4) :
    (schwarzschild M).val y i j = if i = j then (schwarzschildDiag M).diag i y else 0 :=
  DiagonalMetric.toMetricField_val_apply _ y i j

/-- The coordinate change from ingoing EF to Schwarzschild coordinates, on the overlap
`r > 0`, `r ≠ 2M`, `sin θ ≠ 0` (both the exterior and the interior region). It is an isometry:
`g_EF = Jᵀ (g_Schw ∘ Φ) J`. -/
noncomputable def efTransition (M : ℝ) : ChartTransition (efMetric M) (schwarzschild M) where
  toFun := efToSchwarzschild M
  overlap := schwarzschildDomain M
  isOpen_overlap := isOpen_schwarzschildDomain M
  subset_domain := fun _ hx => ⟨hx.1, hx.2.2⟩
  mapsTo := fun x hx => by
    simpa [schwarzschild_domain, schwarzschildDomain, efToSchwarzschild_apply] using hx
  smooth := by
    refine contDiffOn_pi.2 fun i => ?_
    simp only [efToSchwarzschild_apply]
    by_cases hi : i = 0
    · subst hi
      simp only [ite_true, schwarzschildTime]
      exact ((contDiff_coord 0).contDiffOn.sub (contDiff_coord 1).contDiffOn).sub
        (contDiffOn_const.mul (ContDiffOn.log ((contDiff_coord 1).contDiffOn.sub contDiffOn_const)
          fun y hy => r_sub_ne_zero hy))
    · simp only [hi, ite_false]
      exact (contDiff_coord i).contDiffOn
  det_ne_zero := fun x hx => by
    rw [jacobian_efToSchwarzschild hx, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
  isometry := fun x hx => by
    have hr : x 1 ≠ 0 := hx.1.ne'
    have hF : 1 - 2 * M / x 1 ≠ 0 := hx.2.1
    have hne : x 1 - 2 * M ≠ 0 := r_sub_ne_zero hx
    rw [jacobian_efToSchwarzschild hx]
    ext μ ν
    simp only [efMetric_val, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      schwarzschild_val_apply]
    fin_cases μ <;> fin_cases ν <;> simp [efMatrix, efToSchwarzschild_apply]
    all_goals
      rw [show 2 * M / x 1 - 1 = -(1 - 2 * M / x 1) by ring]
      field_simp
    ring

@[simp]
theorem efTransition_overlap (M : ℝ) : (efTransition M).overlap = schwarzschildDomain M := rfl

@[simp]
theorem efTransition_toFun (M : ℝ) : (efTransition M).toFun = efToSchwarzschild M := rfl

/-- **Vacuum.** The ingoing EF metric solves `G_{μν} = 0` on the overlap with the Schwarzschild
chart (`r ≠ 2M`), by tensorial transport of `schwarzschild_einstein_zero`. -/
theorem efMetric_einstein_zero {M : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ schwarzschildDomain M)
    (μ ν : Fin 4) : (efMetric M).einstein μ ν x = 0 := by
  rw [(efTransition M).einstein_eq hx (schwarzschild_isSmooth M 2) μ ν]
  have h : efToSchwarzschild M x ∈ schwarzschildDomain M := (efTransition M).mapsTo hx
  simp [schwarzschild_einstein_zero h]

/-- The Ricci tensor of the ingoing EF metric vanishes on the overlap. -/
theorem efMetric_ricci_zero {M : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ schwarzschildDomain M)
    (μ ν : Fin 4) : (efMetric M).ricci μ ν x = 0 := by
  rw [(efTransition M).ricci_eq hx (schwarzschild_isSmooth M 2) μ ν]
  have h : efToSchwarzschild M x ∈ schwarzschildDomain M := (efTransition M).mapsTo hx
  simp [schwarzschild_ricci_zero h]

/-- The overlap of the transition contains the whole Schwarzschild exterior `r > 2M` (and also
the interior `0 < r < 2M`); only the horizon `r = 2M` is left out. -/
theorem schwarzschildExterior_subset_overlap (M : ℝ) :
    schwarzschildExterior M ⊆ (efTransition M).overlap :=
  schwarzschildExterior_subset_domain M

/-- The scalar curvature of the ingoing EF metric vanishes on the overlap. -/
theorem efMetric_scalarCurvature_zero {M : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain M) : (efMetric M).scalarCurvature x = 0 := by
  rw [(efTransition M).scalarCurvature_eq hx (schwarzschild_isSmooth M 2)]
  exact schwarzschild_scalarCurvature_zero ((efTransition M).mapsTo hx)

/-- **Kretschmann scalar.** `K = 48 M² / r⁶` on the overlap, by chart invariance. -/
theorem efMetric_kretschmann {M : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ schwarzschildDomain M) :
    (efMetric M).kretschmann x = 48 * M ^ 2 / (x 1) ^ 6 := by
  rw [(efTransition M).kretschmann_eq hx (schwarzschild_isSmooth M 2),
    schwarzschild_kretschmann ((efTransition M).mapsTo hx)]
  simp [efToSchwarzschild_apply]

/-! ## Step 6. Non-vacuity: the new chart reaches the horizon -/

/-- For `M > 0`, the point `(v, r, θ, φ) = (0, 2M, π/2, 0)` on the horizon lies in the EF
domain but not in the Schwarzschild chart domain. -/
theorem horizon_mem_efDomain {M : ℝ} (hM : 0 < M) :
    (![0, 2 * M, Real.pi / 2, 0] : Fin 4 → ℝ) ∈ efDomain ∧
      (![0, 2 * M, Real.pi / 2, 0] : Fin 4 → ℝ) ∉ schwarzschildDomain M := by
  refine ⟨⟨by simp; linarith, by simp⟩, fun h => h.2.1 ?_⟩
  have h1 : (![0, 2 * M, Real.pi / 2, 0] : Fin 4 → ℝ) 1 = 2 * M := rfl
  rw [h1, div_self (by positivity)]
  ring

/-- On the horizon `r = 2M` the EF metric has `g_{vv} = 0` yet stays non-degenerate:
`det g = -16 M⁴ sin²θ`. -/
theorem efMetric_horizon {M : ℝ} {x : Fin 4 → ℝ} (hM : M ≠ 0) (hx : x 1 = 2 * M) :
    (efMetric M).val x 0 0 = 0 ∧
      ((efMetric M).val x).det = -(16 * M ^ 4 * Real.sin (x 2) ^ 2) := by
  refine ⟨?_, ?_⟩
  · simp only [efMetric_val, efMatrix, Matrix.of_apply, hx]
    rw [div_self (by simpa using hM)]
    ring
  · rw [efMetric_val, efMatrix_det, hx]
    ring

end IngoingEF

end PseudoRiemannian
