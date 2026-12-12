import PseudoRiemannian.DoubleCopy.KerrSchildSingleCopy
import PseudoRiemannian.Solutions.Minkowski
import PseudoRiemannian.Basic.Atlas

/-!
# The single-copy background `η` is flat (Programme I, I-01)

`ksFlatMatrix a` (the background of `DoubleCopy/KerrSchildSingleCopy.lean`) is Minkowski space in
oblate spheroidal coordinates: it is the pull-back of the Cartesian Minkowski metric by

  `T = t`, `X + iY = (r + ia) e^{iψ} sin θ`, `Z = r cos θ`.

We package `ksFlatMatrix a` as a `MetricField 4` on the single-copy domain
`{Σ > 0, sin θ ≠ 0}`, build the `ChartTransition` to `minkowski 3`, and read off `R^ρ_{σμν} = 0`
from the library's tensorial transformation law `ChartTransition.riemann_eq`. Hence the Maxwell
equations of `ksSingleCopy_maxwell` are the Maxwell equations of flat spacetime.

The construction mirrors the upstream zero-mass Kerr–Schild background (PR #52,
`kerrSchild_zero_mass_flat`), which is not imported here; this file depends only on the library's
own `Atlas` and `Minkowski` modules. No global injectivity of the coordinate map is claimed: the
transition is local (non-zero Jacobian determinant), which is all `riemann_eq` needs.
-/

namespace PseudoRiemannian

open scoped Matrix ContDiff

/-- The single-copy background as a metric field on `{Σ > 0, sin θ ≠ 0}`. -/
noncomputable def ksFlatMetric (a : ℝ) : MetricField 4 where
  domain := ksSingleCopyDomain a
  isOpen_domain := isOpen_ksSingleCopyDomain a
  val := ksFlatMatrix a
  symm := fun x _ => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ksFlatMatrix]
  det_ne_zero := fun x hx => by
    rw [ksFlatMatrix_det]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hx.1.ne') (pow_ne_zero 2 hx.2))

theorem ksFlatMetric_val (a : ℝ) (x : Fin 4 → ℝ) : (ksFlatMetric a).val x = ksFlatMatrix a x :=
  rfl

/-- Oblate spheroidal to Cartesian coordinates:
`(t, r, θ, ψ) ↦ (t, (r cos ψ − a sin ψ) sin θ, (r sin ψ + a cos ψ) sin θ, r cos θ)`. -/
noncomputable def ksCartesian (a : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0,
    (x 1 * Real.cos (x 3) - a * Real.sin (x 3)) * Real.sin (x 2),
    (x 1 * Real.sin (x 3) + a * Real.cos (x 3)) * Real.sin (x 2),
    x 1 * Real.cos (x 2)]

/-- Jacobian of `ksCartesian` before the rotation of the `XY` plane through `ψ`. -/
private noncomputable def ksSpheroidalJac (a : ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let s := Real.sin (x 2)
  let c := Real.cos (x 2)
  !![1, 0, 0, 0;
     0, s, r * c, -a * s;
     0, 0, a * c, r * s;
     0, c, -r * s, 0]

private theorem ksCartesian_jac (a : ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) :
    let B := ksSpheroidalJac a x
    let J := jacobian (ksCartesian a) x
    J 0 μ = B 0 μ ∧
    J 1 μ = Real.cos (x 3) * B 1 μ - Real.sin (x 3) * B 2 μ ∧
    J 2 μ = Real.sin (x 3) * B 1 μ + Real.cos (x 3) * B 2 μ ∧
    J 3 μ = B 3 μ := by
  have hr : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y 1) x := by fun_prop
  have hs (i : Fin 4) : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => Real.sin (y i)) x := by
    fun_prop
  have hc (i : Fin 4) : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => Real.cos (y i)) x := by
    fun_prop
  have ds (i : Fin 4) := partialDeriv_comp_coord_of_hasDerivAt (x := x) μ i
    (Real.hasDerivAt_sin (x i))
  have dc (i : Fin 4) := partialDeriv_comp_coord_of_hasDerivAt (x := x) μ i
    (Real.hasDerivAt_cos (x i))
  have hrc : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y 1 * Real.cos (y 3)) x := hr.mul (hc 3)
  have hrs : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y 1 * Real.sin (y 3)) x := hr.mul (hs 3)
  have hX : DifferentiableAt ℝ
      (fun y : Fin 4 → ℝ => y 1 * Real.cos (y 3) - a * Real.sin (y 3)) x :=
    hrc.sub ((hs 3).const_mul a)
  have hY : DifferentiableAt ℝ
      (fun y : Fin 4 → ℝ => y 1 * Real.sin (y 3) + a * Real.cos (y 3)) x :=
    hrs.add ((hc 3).const_mul a)
  intro B J
  refine ⟨?_, ?_, ?_, ?_⟩
  · change partialDeriv μ (fun y : Fin 4 → ℝ => y 0) x = _
    rw [partialDeriv_coord]
    fin_cases μ <;> simp [B, ksSpheroidalJac]
  · change partialDeriv μ (fun y : Fin 4 → ℝ =>
      (y 1 * Real.cos (y 3) - a * Real.sin (y 3)) * Real.sin (y 2)) x = _
    rw [partialDeriv_mul μ hX (hs 2),
      partialDeriv_sub μ hrc ((hs 3).const_mul a),
      partialDeriv_mul μ hr (hc 3), partialDeriv_const_mul μ a (hs 3),
      partialDeriv_coord, dc, ds, ds]
    fin_cases μ <;> simp [B, ksSpheroidalJac] <;> ring
  · change partialDeriv μ (fun y : Fin 4 → ℝ =>
      (y 1 * Real.sin (y 3) + a * Real.cos (y 3)) * Real.sin (y 2)) x = _
    rw [partialDeriv_mul μ hY (hs 2),
      partialDeriv_add μ hrs ((hc 3).const_mul a),
      partialDeriv_mul μ hr (hs 3), partialDeriv_const_mul μ a (hc 3),
      partialDeriv_coord, ds, dc, ds]
    fin_cases μ <;> simp [B, ksSpheroidalJac] <;> ring
  · change partialDeriv μ (fun y : Fin 4 → ℝ => y 1 * Real.cos (y 2)) x = _
    rw [partialDeriv_mul μ hr (hc 2), partialDeriv_coord, dc]
    fin_cases μ <;> simp [B, ksSpheroidalJac]

private theorem ks_rotate_xy (ψ p q u v : ℝ) :
    (Real.cos ψ * p - Real.sin ψ * q) * (Real.cos ψ * u - Real.sin ψ * v) +
      (Real.sin ψ * p + Real.cos ψ * q) * (Real.sin ψ * u + Real.cos ψ * v) =
      p * u + q * v := by
  linear_combination (p * u + q * v) * Real.sin_sq_add_cos_sq ψ

private theorem ks_minkowski_pullback_apply (J : Matrix (Fin 4) (Fin 4) ℝ)
    (y : Fin 4 → ℝ) (μ ν : Fin 4) :
    (Jᵀ * (minkowski 3).val y * J) μ ν =
      -(J 0 μ * J 0 ν) + (J 1 μ * J 1 ν + J 2 μ * J 2 ν) + J 3 μ * J 3 ν := by
  have hm (i j : Fin 4) : (minkowski 3).val y i j =
      if i = j then (minkowskiDiag 3).diag i y else 0 :=
    DiagonalMetric.toMetricField_val_apply _ y i j
  have h0 : (minkowskiDiag 3).diag 0 y = -1 := rfl
  have h1 : (minkowskiDiag 3).diag 1 y = 1 := rfl
  have h2 : (minkowskiDiag 3).diag 2 y = 1 := rfl
  have h3 : (minkowskiDiag 3).diag 3 y = 1 := rfl
  simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, hm, h0, h1, h2, h3]
  ring

/-- **`η` is the pull-back of Cartesian Minkowski space** by `ksCartesian` (every `x`). -/
theorem ksFlatMatrix_eq_minkowski_pullback (a : ℝ) (x : Fin 4 → ℝ) :
    ksFlatMatrix a x =
      (jacobian (ksCartesian a) x)ᵀ * (minkowski 3).val (ksCartesian a x) *
        jacobian (ksCartesian a) x := by
  ext μ ν
  obtain ⟨hp, hq, hr, hs⟩ := ksCartesian_jac a x μ
  obtain ⟨hp', hq', hr', hs'⟩ := ksCartesian_jac a x ν
  rw [ks_minkowski_pullback_apply, hp, hq, hr, hs, hp', hq', hr', hs', ks_rotate_xy]
  fin_cases μ <;> fin_cases ν <;>
    simp [ksFlatMatrix, ksSpheroidalJac, kerrSigma] <;>
    first | ring1 | linear_combination -Real.sin_sq_add_cos_sq (x 2) |
      linear_combination -(x 1 ^ 2) * Real.sin_sq_add_cos_sq (x 2)

/-- The local chart transition from the single-copy background to Minkowski space. -/
noncomputable def ksFlatMinkowskiTransition (a : ℝ) :
    ChartTransition (ksFlatMetric a) (minkowski 3) where
  toFun := ksCartesian a
  overlap := ksSingleCopyDomain a
  isOpen_overlap := isOpen_ksSingleCopyDomain a
  subset_domain := fun _ h => h
  mapsTo := fun _ _ => Set.mem_univ _
  smooth := by
    refine contDiffOn_pi.2 fun i => ?_
    fin_cases i <;> simp [ksCartesian] <;> fun_prop
  det_ne_zero := by
    intro x hx h
    apply (ksFlatMetric a).det_ne_zero x hx
    rw [ksFlatMetric_val, ksFlatMatrix_eq_minkowski_pullback, Matrix.det_mul, h, mul_zero]
  isometry := fun x _ => ksFlatMatrix_eq_minkowski_pullback a x

/-- **The single-copy background is flat**: `R^ρ_{σμν}(η) = 0` on `{Σ > 0, sin θ ≠ 0}`. -/
theorem ksFlatMetric_riemann_zero (a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ ksSingleCopyDomain a)
    (ρ σ μ ν : Fin 4) : (ksFlatMetric a).riemann ρ σ μ ν x = 0 := by
  rw [(ksFlatMinkowskiTransition a).riemann_eq hx (minkowski_isSmooth 3 2)]
  simp [minkowski_riemann_zero]

/-- The Jacobian of the spheroidal map is invertible on the domain. -/
theorem ksCartesian_jacobian_det_ne_zero (a : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ ksSingleCopyDomain a) : (jacobian (ksCartesian a) x).det ≠ 0 :=
  (ksFlatMinkowskiTransition a).det_ne_zero x hx

end PseudoRiemannian
