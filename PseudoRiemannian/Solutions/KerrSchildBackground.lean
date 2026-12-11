import PseudoRiemannian.Solutions.KerrSchild
import PseudoRiemannian.Solutions.Minkowski
import PseudoRiemannian.Basic.Atlas

/-!
# The flat background of the ingoing Kerr–Schild chart

The zero-mass metric is Minkowski space in oblate spheroidal coordinates.
The map `X + iY = (r + ia) exp(iψ) sin θ`, `Z = r cos θ` is a local chart
transition on the entire ingoing domain. No global injectivity is assumed.
-/

namespace PseudoRiemannian

open scoped Matrix ContDiff

/-- Spheroidal to Cartesian coordinates for the flat background. -/
noncomputable def kerrSchildCartesian (a : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0,
    (x 1 * Real.cos (x 3) - a * Real.sin (x 3)) * Real.sin (x 2),
    (x 1 * Real.sin (x 3) + a * Real.cos (x 3)) * Real.sin (x 2),
    x 1 * Real.cos (x 2)]

/-- Jacobian before rotating the Cartesian XY plane through ψ. -/
private noncomputable def spheroidalJac (a : ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let s := Real.sin (x 2)
  let c := Real.cos (x 2)
  !![1, 0, 0, 0;
     0, s, r * c, -a * s;
     0, 0, a * c, r * s;
     0, c, -r * s, 0]

private theorem ks_cartesian_jac (a : ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) :
    let B := spheroidalJac a x
    let J := jacobian (kerrSchildCartesian a) x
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
  have hx : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y 1 * Real.cos (y 3) - a * Real.sin (y 3)) x :=
    hrc.sub ((hs 3).const_mul a)
  have hy : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y 1 * Real.sin (y 3) + a * Real.cos (y 3)) x :=
    hrs.add ((hc 3).const_mul a)
  intro B J
  refine ⟨?_, ?_, ?_, ?_⟩
  · change partialDeriv μ (fun y : Fin 4 → ℝ => y 0) x = _
    rw [partialDeriv_coord]
    fin_cases μ <;> simp [B, spheroidalJac]
  · change partialDeriv μ (fun y : Fin 4 → ℝ =>
      (y 1 * Real.cos (y 3) - a * Real.sin (y 3)) * Real.sin (y 2)) x = _
    rw [partialDeriv_mul μ hx (hs 2),
      partialDeriv_sub μ hrc ((hs 3).const_mul a),
      partialDeriv_mul μ hr (hc 3), partialDeriv_const_mul μ a (hs 3),
      partialDeriv_coord, dc, ds, ds]
    fin_cases μ <;> simp [B, spheroidalJac] <;> ring
  · change partialDeriv μ (fun y : Fin 4 → ℝ =>
      (y 1 * Real.sin (y 3) + a * Real.cos (y 3)) * Real.sin (y 2)) x = _
    rw [partialDeriv_mul μ hy (hs 2),
      partialDeriv_add μ hrs ((hc 3).const_mul a),
      partialDeriv_mul μ hr (hs 3), partialDeriv_const_mul μ a (hc 3),
      partialDeriv_coord, ds, dc, ds]
    fin_cases μ <;> simp [B, spheroidalJac] <;> ring
  · change partialDeriv μ (fun y : Fin 4 → ℝ => y 1 * Real.cos (y 2)) x = _
    rw [partialDeriv_mul μ hr (hc 2), partialDeriv_coord, dc]
    fin_cases μ <;> simp [B, spheroidalJac]

private theorem ks_rotate_xy (ψ p q u v : ℝ) :
    (Real.cos ψ * p - Real.sin ψ * q) * (Real.cos ψ * u - Real.sin ψ * v) +
      (Real.sin ψ * p + Real.cos ψ * q) * (Real.sin ψ * u + Real.cos ψ * v) =
      p * u + q * v := by
  linear_combination (p * u + q * v) * Real.sin_sq_add_cos_sq ψ

private theorem ks_minkowski_mul (J : Matrix (Fin 4) (Fin 4) ℝ)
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

/-- The zero-mass background is the pullback of the Cartesian Minkowski metric. -/
theorem kerrSchild_minkowski_pullback (a : ℝ) (x : Fin 4 → ℝ) :
    (kerrSchildMetric 0 a).val x =
      (jacobian (kerrSchildCartesian a) x)ᵀ * (minkowski 3).val (kerrSchildCartesian a x) *
        jacobian (kerrSchildCartesian a) x := by
  ext μ ν
  obtain ⟨hp, hq, hr, hs⟩ := ks_cartesian_jac a x μ
  obtain ⟨hp', hq', hr', hs'⟩ := ks_cartesian_jac a x ν
  rw [ks_minkowski_mul, hp, hq, hr, hs, hp', hq', hr', hs', ks_rotate_xy]
  fin_cases μ <;> fin_cases ν <;>
    simp [kerrSchildMetric, kerrSchildMatrix, spheroidalJac, kerrSigma] <;>
    first | ring1 | linear_combination -Real.sin_sq_add_cos_sq (x 2) |
      linear_combination -(x 1 ^ 2) * Real.sin_sq_add_cos_sq (x 2)

/-- The local transition from the zero-mass spheroidal chart to Minkowski space.
Nondegeneracy of the pullback forces the Jacobian to be invertible. -/
noncomputable def kerrSchildMinkowskiTransition (a : ℝ) :
    ChartTransition (kerrSchildMetric 0 a) (minkowski 3) where
  toFun := kerrSchildCartesian a
  overlap := kerrSchildDomain a
  isOpen_overlap := isOpen_kerrSchildDomain a
  subset_domain := fun _ h => h
  mapsTo := fun _ _ => Set.mem_univ _
  smooth := by
    refine contDiffOn_pi.2 fun i => ?_
    fin_cases i <;> simp [kerrSchildCartesian] <;> fun_prop
  det_ne_zero := by
    intro x hx h
    apply (kerrSchildMetric 0 a).det_ne_zero x hx
    rw [kerrSchild_minkowski_pullback, Matrix.det_mul, h, mul_zero]
  isometry := fun x _ => kerrSchild_minkowski_pullback a x

/-- The full mixed Riemann tensor of the spheroidal background vanishes. -/
theorem kerrSchild_zero_mass_flat (a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrSchildDomain a)
    (l μ ν σ : Fin 4) : (kerrSchildMetric 0 a).riemann l μ ν σ x = 0 := by
  rw [(kerrSchildMinkowskiTransition a).riemann_eq hx (minkowski_isSmooth 3 2)]
  simp [minkowski_riemann_zero]

end PseudoRiemannian
