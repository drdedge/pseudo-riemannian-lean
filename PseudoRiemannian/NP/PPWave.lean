import PseudoRiemannian.NP.Metric
import PseudoRiemannian.Solutions.PPWave

/-!
# pp-waves are Petrov type N or O at every point; the plus-polarised plane wave is type N

Brinkmann coordinates `(u, v, x, y)`, `ds² = H du² + 2 du dv + dx² + dy²` (`Solutions/PPWave.lean`).
The coordinate null tetrad

  `l = ∂_v`,  `n = -∂_u + (H/2) ∂_v`,  `m = (∂_x + i ∂_y)/√2`

is a null tetrad of the metric at every point (`ppWaveTetrad`). At **every** point (no field
equation: the trace `∂ₓ²H + ∂ᵧ²H` enters only the Ricci tensor `R_uu`, and the scalar curvature
vanishes) the Weyl scalars are

  `Ψ₀ = Ψ₁ = Ψ₂ = Ψ₃ = 0`,  `Ψ₄ = -((H_xx - H_yy) - i (H_xy + H_yx)) / 4`,

so the point is of type N iff the trace-free transverse Hessian of `H` is nonzero
(`ppWave_isPetrovN_iff`), and of type O otherwise (`ppWave_isPetrovO`: the Weyl tensor vanishes;
this direction uses the symmetry of second derivatives, `H` being `C²`). At a vacuum point the
Weyl tensor equals the Riemann tensor (`ppWave_weylT_eq`).
For the plus-polarised plane wave `H = A(u)(x² - y²)` this gives `Ψ₄ = -A(u)`: type N wherever
`A(u) ≠ 0`, and conformally flat (type O) wherever `A(u) = 0`.

Informal remark (not formalised): this tetrad has `ε(l, n, m, m̄) = -i` in the coordinate
orientation `(u, v, x, y)`. Orientation plays no role in the type. The dichotomy "N or O" and the
exclusion of type D are stated in `NP/WeylBridge.lean` (`ppWave_isPetrovN_or_isPetrovO`,
`ppWave_not_isPetrovD`).
-/

namespace PseudoRiemannian

open NP Complex

variable {H : ℝ → ℝ → ℝ → ℝ}

/-- Second partial derivatives of the pp-wave profile. -/
noncomputable def ppHess (H : ℝ → ℝ → ℝ → ℝ) (i j : Fin 4) (p : Fin 4 → ℝ) : ℝ :=
  partialDeriv i (partialDeriv j (ppWaveProfile H)) p

private theorem bilin_ppWave (p : Fin 4 → ℝ) (u v : Fin 4 → ℂ) :
    bilin ((ppWave H).val p) u v =
      (ppWaveProfile H p : ℂ) * u 0 * v 0 + u 0 * v 1 + u 1 * v 0 + u 2 * v 2 + u 3 * v 3 := by
  simp only [bilin, ppWave_val, ppWaveMatrix, Fin.sum_univ_four, Matrix.of_apply]
  simp

/-- The Brinkmann null tetrad `l = ∂_v`, `n = -∂_u + (H/2)∂_v`, `m = (∂_x + i∂_y)/√2`. -/
noncomputable def ppWaveTetrad (H : ℝ → ℝ → ℝ → ℝ) (p : Fin 4 → ℝ) :
    NullTetrad ((ppWave H).val p) where
  l := ![0, 1, 0, 0]
  n := ![-1, ppWaveProfile H p / 2, 0, 0]
  m := ![0, 0, (isqrt2 : ℂ), (isqrt2 : ℂ) * I]
  l_null := by rw [bilin_ppWave]; simp [toC]
  n_null := by rw [bilin_ppWave]; simp [toC]; ring
  l_n := by rw [bilin_ppWave]; simp [toC]
  m_null := by
    rw [bilin_ppWave]; simp
    ring_nf; rw [I_sq]; ring
  m_mbar := by
    rw [bilin_ppWave]; simp [cconj]
    ring_nf; rw [I_sq]; linear_combination 2 * isqrt2_sq_C
  l_m := by rw [bilin_ppWave]; simp [toC]
  n_m := by rw [bilin_ppWave]; simp [toC]

section Riemann

variable (hH : ContDiff ℝ 2 (ppWaveProfile H)) (p : Fin 4 → ℝ)
include hH

/-- `R_{v σ μ ν} = 0`: the covariant Riemann tensor vanishes with `∂_v` in the first slot. -/
theorem ppWave_riemannLower_one (σ μ ν : Fin 4) : (ppWave H).riemannLower 1 σ μ ν p = 0 := by
  simp [MetricField.riemannLower, Fin.sum_univ_four, ppWave_val, ppWaveMatrix, ppWave_riemann hH]

/-- `R_{α σ v ν} = 0`: the covariant Riemann tensor vanishes with `∂_v` in the third slot. -/
theorem ppWave_riemannLower_third_one (α σ ν : Fin 4) :
    (ppWave H).riemannLower α σ 1 ν p = 0 := by
  simp [MetricField.riemannLower, ppWave_riemann hH]

/-- `R_{u i u j} = -½ ∂ᵢ∂ⱼH` for transverse `i, j ∈ {x, y}`. -/
theorem ppWave_riemannLower_0b0d {b d : Fin 4} (hb : b = 2 ∨ b = 3) (hd : d = 2 ∨ d = 3) :
    (ppWave H).riemannLower 0 b 0 d p = -(1 / 2 : ℝ) * ppHess H b d p := by
  rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;>
    simp [MetricField.riemannLower, ppWave_val, ppWaveMatrix, ppWave_riemann hH, ppHess]

end Riemann

section Scalars

variable (hH : ContDiff ℝ 2 (ppWaveProfile H)) {p : Fin 4 → ℝ}
include hH

/-- The Weyl tensor vanishes with `∂_v` in the first slot (no field equation needed: the Ricci part
of the Weyl decomposition only involves `R_uu`, and the scalar curvature vanishes). -/
private theorem eval_l_first (v w z : Fin 4 → ℂ) :
    eval4 ((ppWave H).weylT p) (toC ![0, 1, 0, 0]) v w z = 0 := by
  rw [eval4_nested]
  simp [toC, Fin.sum_univ_four, MetricField.weylT, MetricField.weyl,
    ppWave_scalarCurvature_zero hH, ppWave_ricci hH, ppWave_riemannLower_one hH, ppWave_val,
    ppWaveMatrix]

theorem ppWave_psi0 : (ppWaveTetrad H p).psi0 ((ppWave H).weylT p) = 0 :=
  eval_l_first hH _ _ _
theorem ppWave_psi1 : (ppWaveTetrad H p).psi1 ((ppWave H).weylT p) = 0 :=
  eval_l_first hH _ _ _
theorem ppWave_psi2 : (ppWaveTetrad H p).psi2 ((ppWave H).weylT p) = 0 :=
  eval_l_first hH _ _ _
theorem ppWave_psi3 : (ppWaveTetrad H p).psi3 ((ppWave H).weylT p) = 0 :=
  eval_l_first hH _ _ _

/-- `Ψ₄ = -((H_xx - H_yy) - i (H_xy + H_yx)) / 4` at every point (no vacuum hypothesis: the trace
`H_xx + H_yy` only enters the Ricci tensor). -/
theorem ppWave_psi4 : (ppWaveTetrad H p).psi4 ((ppWave H).weylT p) =
    -(((ppHess H 2 2 p - ppHess H 3 3 p : ℝ) : ℂ) - ((ppHess H 2 3 p + ppHess H 3 2 p : ℝ) : ℂ) * I)
      / 4 := by
  have h2 := isqrt2_sq_C
  simp only [NullTetrad.psi4, NullTetrad.mbar, ppWaveTetrad]
  rw [eval4_nested]
  simp [toC, cconj, Fin.sum_univ_four, MetricField.weylT, MetricField.weyl,
    ppWave_scalarCurvature_zero hH, ppWave_ricci hH, ppWave_val, ppWaveMatrix,
    ppWave_riemannLower_one hH, ppWave_riemannLower_third_one hH,
    ppWave_riemannLower_0b0d hH p (Or.inl rfl) (Or.inl rfl),
    ppWave_riemannLower_0b0d hH p (Or.inl rfl) (Or.inr rfl),
    ppWave_riemannLower_0b0d hH p (Or.inr rfl) (Or.inl rfl),
    ppWave_riemannLower_0b0d hH p (Or.inr rfl) (Or.inr rfl), ppHess]
  ring_nf
  rw [I_sq, h2]
  ring

/-- **Every pp-wave point with nonzero trace-free transverse Hessian is of Petrov type N**
(`H_xx ≠ H_yy` or `H_xy + H_yx ≠ 0`); no field equation is assumed. -/
theorem ppWave_isPetrovN (hne : ppHess H 2 2 p - ppHess H 3 3 p ≠ 0 ∨
      ppHess H 2 3 p + ppHess H 3 2 p ≠ 0) :
    (ppWave H).IsPetrovN p := by
  refine ⟨ppWaveTetrad H p, ppWave_psi0 hH, ppWave_psi1 hH, ppWave_psi2 hH,
    ppWave_psi3 hH, ?_⟩
  rw [ppWave_psi4 hH]
  intro h
  have h' : ((ppHess H 2 2 p - ppHess H 3 3 p : ℝ) : ℂ) -
      ((ppHess H 2 3 p + ppHess H 3 2 p : ℝ) : ℂ) * I = 0 := by
    linear_combination (-4 : ℂ) * h
  have hre := congrArg Complex.re h'
  have him := congrArg Complex.im h'
  simp at hre him
  rcases hne with hne | hne
  · exact hne (by linarith)
  · exact hne (by linarith)

/- Componentwise vanishing of the pp-wave Weyl tensor when the trace-free transverse Hessian
vanishes, split by the first two indices to keep each proof small. -/
private theorem pp_wz_0_0 (μ ν : Fin 4) :
    (ppWave H).weyl 0 0 μ ν p = 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [MetricField.weyl, MetricField.riemannLower, ppWave_scalarCurvature_zero hH,
      ppWave_ricci hH, ppWave_riemann hH, Fin.sum_univ_four, ppWave_val, ppWaveMatrix]

private theorem pp_wz_0_1 (μ ν : Fin 4) :
    (ppWave H).weyl 0 1 μ ν p = 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [MetricField.weyl, MetricField.riemannLower, ppWave_scalarCurvature_zero hH,
      ppWave_ricci hH, ppWave_riemann hH, ppWave_val, ppWaveMatrix]

private theorem pp_wz_0_2
    (e23 : partialDeriv 2 (partialDeriv 3 (ppWaveProfile H)) p = 0)
    (e33 : partialDeriv 3 (partialDeriv 3 (ppWaveProfile H)) p =
      partialDeriv 2 (partialDeriv 2 (ppWaveProfile H)) p) (μ ν : Fin 4) :
    (ppWave H).weyl 0 2 μ ν p = 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [MetricField.weyl, MetricField.riemannLower, ppWave_scalarCurvature_zero hH,
      ppWave_ricci hH, ppWave_riemann hH, ppWave_val, ppWaveMatrix] <;>
    linarith

private theorem pp_wz_0_3
    (e32 : partialDeriv 3 (partialDeriv 2 (ppWaveProfile H)) p = 0)
    (e33 : partialDeriv 3 (partialDeriv 3 (ppWaveProfile H)) p =
      partialDeriv 2 (partialDeriv 2 (ppWaveProfile H)) p) (μ ν : Fin 4) :
    (ppWave H).weyl 0 3 μ ν p = 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [MetricField.weyl, MetricField.riemannLower, ppWave_scalarCurvature_zero hH,
      ppWave_ricci hH, ppWave_riemann hH, ppWave_val, ppWaveMatrix] <;>
    linarith

private theorem pp_wz_1_0 (μ ν : Fin 4) :
    (ppWave H).weyl 1 0 μ ν p = 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [MetricField.weyl, MetricField.riemannLower, ppWave_scalarCurvature_zero hH,
      ppWave_ricci hH, ppWave_riemann hH, Fin.sum_univ_four, ppWave_val, ppWaveMatrix]

private theorem pp_wz_1_1 (μ ν : Fin 4) :
    (ppWave H).weyl 1 1 μ ν p = 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [MetricField.weyl, MetricField.riemannLower, ppWave_scalarCurvature_zero hH,
      ppWave_ricci hH, ppWave_riemann hH, ppWave_val, ppWaveMatrix]

private theorem pp_wz_1_2 (μ ν : Fin 4) :
    (ppWave H).weyl 1 2 μ ν p = 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [MetricField.weyl, MetricField.riemannLower, ppWave_scalarCurvature_zero hH,
      ppWave_ricci hH, ppWave_riemann hH, ppWave_val, ppWaveMatrix]

private theorem pp_wz_1_3 (μ ν : Fin 4) :
    (ppWave H).weyl 1 3 μ ν p = 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [MetricField.weyl, MetricField.riemannLower, ppWave_scalarCurvature_zero hH,
      ppWave_ricci hH, ppWave_riemann hH, ppWave_val, ppWaveMatrix]

private theorem pp_wz_2_0
    (e23 : partialDeriv 2 (partialDeriv 3 (ppWaveProfile H)) p = 0)
    (e33 : partialDeriv 3 (partialDeriv 3 (ppWaveProfile H)) p =
      partialDeriv 2 (partialDeriv 2 (ppWaveProfile H)) p) (μ ν : Fin 4) :
    (ppWave H).weyl 2 0 μ ν p = 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [MetricField.weyl, MetricField.riemannLower, ppWave_scalarCurvature_zero hH,
      ppWave_ricci hH, ppWave_riemann hH, Fin.sum_univ_four, ppWave_val, ppWaveMatrix] <;>
    linarith

private theorem pp_wz_2_1 (μ ν : Fin 4) :
    (ppWave H).weyl 2 1 μ ν p = 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [MetricField.weyl, MetricField.riemannLower, ppWave_scalarCurvature_zero hH,
      ppWave_ricci hH, ppWave_riemann hH, ppWave_val, ppWaveMatrix]

private theorem pp_wz_2_2 (μ ν : Fin 4) :
    (ppWave H).weyl 2 2 μ ν p = 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [MetricField.weyl, MetricField.riemannLower, ppWave_scalarCurvature_zero hH,
      ppWave_ricci hH, ppWave_riemann hH, ppWave_val, ppWaveMatrix]

private theorem pp_wz_2_3 (μ ν : Fin 4) :
    (ppWave H).weyl 2 3 μ ν p = 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [MetricField.weyl, MetricField.riemannLower, ppWave_scalarCurvature_zero hH,
      ppWave_ricci hH, ppWave_riemann hH, ppWave_val, ppWaveMatrix]

private theorem pp_wz_3_0
    (e32 : partialDeriv 3 (partialDeriv 2 (ppWaveProfile H)) p = 0)
    (e33 : partialDeriv 3 (partialDeriv 3 (ppWaveProfile H)) p =
      partialDeriv 2 (partialDeriv 2 (ppWaveProfile H)) p) (μ ν : Fin 4) :
    (ppWave H).weyl 3 0 μ ν p = 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [MetricField.weyl, MetricField.riemannLower, ppWave_scalarCurvature_zero hH,
      ppWave_ricci hH, ppWave_riemann hH, Fin.sum_univ_four, ppWave_val, ppWaveMatrix] <;>
    linarith

private theorem pp_wz_3_1 (μ ν : Fin 4) :
    (ppWave H).weyl 3 1 μ ν p = 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [MetricField.weyl, MetricField.riemannLower, ppWave_scalarCurvature_zero hH,
      ppWave_ricci hH, ppWave_riemann hH, ppWave_val, ppWaveMatrix]

private theorem pp_wz_3_2 (μ ν : Fin 4) :
    (ppWave H).weyl 3 2 μ ν p = 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [MetricField.weyl, MetricField.riemannLower, ppWave_scalarCurvature_zero hH,
      ppWave_ricci hH, ppWave_riemann hH, ppWave_val, ppWaveMatrix]

private theorem pp_wz_3_3 (μ ν : Fin 4) :
    (ppWave H).weyl 3 3 μ ν p = 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [MetricField.weyl, MetricField.riemannLower, ppWave_scalarCurvature_zero hH,
      ppWave_ricci hH, ppWave_riemann hH, ppWave_val, ppWaveMatrix]

/-- **Type O, no field equation:** where the trace-free transverse Hessian vanishes
(`H_xx = H_yy`, `H_xy + H_yx = 0`) the Weyl tensor vanishes. -/
theorem ppWave_isPetrovO (h1 : ppHess H 2 2 p - ppHess H 3 3 p = 0)
    (h2 : ppHess H 2 3 p + ppHess H 3 2 p = 0) : (ppWave H).IsPetrovO p := by
  have hsym : ppHess H 2 3 p = ppHess H 3 2 p :=
    partialDeriv_comm 2 3 isOpen_univ (Set.mem_univ p) hH.contDiffOn
  have e23 : partialDeriv 2 (partialDeriv 3 (ppWaveProfile H)) p = 0 := by
    change ppHess H 2 3 p = 0; linarith
  have e32 : partialDeriv 3 (partialDeriv 2 (ppWaveProfile H)) p = 0 := by
    change ppHess H 3 2 p = 0; linarith
  have e33 : partialDeriv 3 (partialDeriv 3 (ppWaveProfile H)) p =
      partialDeriv 2 (partialDeriv 2 (ppWaveProfile H)) p := by
    change ppHess H 3 3 p = ppHess H 2 2 p; linarith
  funext α σ μ ν
  fin_cases α <;> fin_cases σ
  · exact pp_wz_0_0 hH μ ν
  · exact pp_wz_0_1 hH μ ν
  · exact pp_wz_0_2 hH e23 e33 μ ν
  · exact pp_wz_0_3 hH e32 e33 μ ν
  · exact pp_wz_1_0 hH μ ν
  · exact pp_wz_1_1 hH μ ν
  · exact pp_wz_1_2 hH μ ν
  · exact pp_wz_1_3 hH μ ν
  · exact pp_wz_2_0 hH e23 e33 μ ν
  · exact pp_wz_2_1 hH μ ν
  · exact pp_wz_2_2 hH μ ν
  · exact pp_wz_2_3 hH μ ν
  · exact pp_wz_3_0 hH e32 e33 μ ν
  · exact pp_wz_3_1 hH μ ν
  · exact pp_wz_3_2 hH μ ν
  · exact pp_wz_3_3 hH μ ν

/-- **Every pp-wave point is of type N or O:** it is of type N iff the trace-free transverse
Hessian of `H` is nonzero, and of type O otherwise (`ppWave_isPetrovO`). No field equation is
assumed. -/
theorem ppWave_isPetrovN_iff : (ppWave H).IsPetrovN p ↔
    (ppHess H 2 2 p - ppHess H 3 3 p ≠ 0 ∨ ppHess H 2 3 p + ppHess H 3 2 p ≠ 0) := by
  refine ⟨fun hN => ?_, ppWave_isPetrovN hH⟩
  by_contra hne
  rw [not_or, not_not, not_not] at hne
  exact IsTypeN.not_typeO hN (ppWave_isPetrovO hH hne.1 hne.2)

end Scalars

section Vacuum

variable (hH : ContDiff ℝ 2 (ppWaveProfile H)) {p : Fin 4 → ℝ}
  (hvac : ppHess H 2 2 p + ppHess H 3 3 p = 0)
include hH hvac

theorem ppWave_ricci_zero_of_vac (μ ν : Fin 4) : (ppWave H).ricci μ ν p = 0 := by
  rw [ppWave_ricci hH]
  unfold ppHess at hvac
  split_ifs <;> simp [hvac]

theorem ppWave_weylT_eq : (ppWave H).weylT p = (ppWave H).riemannT p :=
  (ppWave H).weylT_eq_riemannT_of_ricci_zero (ppWave_ricci_zero_of_vac hH hvac)

end Vacuum

/-! ## The plus-polarised plane wave -/

private theorem pw_hproj (p : Fin 4 → ℝ) (μ : Fin 4) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y μ) p :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).differentiableAt

section PlaneWave

variable {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A) (p : Fin 4 → ℝ)
include hA

private theorem pw_dA0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => A (y 0)) p :=
  ((hA.differentiable (by norm_num)).differentiableAt).comp p (pw_hproj p 0)

private theorem pw_partialDeriv_2 :
    partialDeriv 2 (ppWaveProfile (planeWaveProfile A)) p = 2 * A (p 0) * p 2 := by
  have hdA : DifferentiableAt ℝ A (p 0) := (hA.differentiable (by norm_num)).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (y 2) ^ 2) p := (pw_hproj p 2).pow 2
  have hd3 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (y 3) ^ 2) p := (pw_hproj p 3).pow 2
  have hpA : partialDeriv 2 (fun y : Fin 4 → ℝ => A (y 0)) p = 0 := by
    rw [partialDeriv_comp_coord 2 0 hdA]; simp
  have hp2 : partialDeriv 2 (fun y : Fin 4 → ℝ => (y 2) ^ 2) p = 2 * p 2 := by
    have h : HasDerivAt (fun t : ℝ => t ^ 2) (2 * p 2) (p 2) := by
      simpa using hasDerivAt_pow 2 (p 2)
    rw [partialDeriv_comp_coord_of_hasDerivAt 2 2 h]; simp
  have hp3 : partialDeriv 2 (fun y : Fin 4 → ℝ => (y 3) ^ 2) p = 0 := by
    have h : HasDerivAt (fun t : ℝ => t ^ 2) (2 * p 3) (p 3) := by
      simpa using hasDerivAt_pow 2 (p 3)
    rw [partialDeriv_comp_coord_of_hasDerivAt 2 3 h]; simp
  change partialDeriv 2 (fun y : Fin 4 → ℝ => A (y 0) * ((y 2) ^ 2 - (y 3) ^ 2)) p = _
  rw [partialDeriv_mul 2 (pw_dA0 hA p) (hd2.fun_sub hd3), partialDeriv_sub 2 hd2 hd3, hpA, hp2,
    hp3]
  ring

private theorem pw_partialDeriv_3 :
    partialDeriv 3 (ppWaveProfile (planeWaveProfile A)) p = -2 * A (p 0) * p 3 := by
  have hdA : DifferentiableAt ℝ A (p 0) := (hA.differentiable (by norm_num)).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (y 2) ^ 2) p := (pw_hproj p 2).pow 2
  have hd3 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (y 3) ^ 2) p := (pw_hproj p 3).pow 2
  have hpA : partialDeriv 3 (fun y : Fin 4 → ℝ => A (y 0)) p = 0 := by
    rw [partialDeriv_comp_coord 3 0 hdA]; simp
  have hp2 : partialDeriv 3 (fun y : Fin 4 → ℝ => (y 2) ^ 2) p = 0 := by
    have h : HasDerivAt (fun t : ℝ => t ^ 2) (2 * p 2) (p 2) := by
      simpa using hasDerivAt_pow 2 (p 2)
    rw [partialDeriv_comp_coord_of_hasDerivAt 3 2 h]; simp
  have hp3 : partialDeriv 3 (fun y : Fin 4 → ℝ => (y 3) ^ 2) p = 2 * p 3 := by
    have h : HasDerivAt (fun t : ℝ => t ^ 2) (2 * p 3) (p 3) := by
      simpa using hasDerivAt_pow 2 (p 3)
    rw [partialDeriv_comp_coord_of_hasDerivAt 3 3 h]; simp
  change partialDeriv 3 (fun y : Fin 4 → ℝ => A (y 0) * ((y 2) ^ 2 - (y 3) ^ 2)) p = _
  rw [partialDeriv_mul 3 (pw_dA0 hA p) (hd2.fun_sub hd3), partialDeriv_sub 3 hd2 hd3, hpA, hp2,
    hp3]
  ring

/-- Second derivatives of the plane-wave profile `A(u)(x² - y²)` at `p`, entry by entry. -/
private theorem pw_hess (i j : Fin 4) (hi : i = 2 ∨ i = 3) (hj : j = 2 ∨ j = 3) :
    ppHess (planeWaveProfile A) i j p =
      if i = 2 ∧ j = 2 then 2 * A (p 0) else if i = 3 ∧ j = 3 then -2 * A (p 0) else 0 := by
  have hfun2 : partialDeriv 2 (ppWaveProfile (planeWaveProfile A)) =
      fun y : Fin 4 → ℝ => (2 * A (y 0)) * y 2 :=
    funext fun y => by rw [pw_partialDeriv_2 hA y]
  have hfun3 : partialDeriv 3 (ppWaveProfile (planeWaveProfile A)) =
      fun y : Fin 4 → ℝ => (-2 * A (y 0)) * y 3 :=
    funext fun y => by rw [pw_partialDeriv_3 hA y]
  have hdA : DifferentiableAt ℝ A (p 0) := (hA.differentiable (by norm_num)).differentiableAt
  have hc : ∀ (k : Fin 4) (c : ℝ), k ≠ 0 →
      partialDeriv k (fun y : Fin 4 → ℝ => c * A (y 0)) p = 0 := by
    intro k c hk
    rw [partialDeriv_const_mul k c (pw_dA0 hA p), partialDeriv_comp_coord k 0 hdA]
    simp [Ne.symm hk]
  unfold ppHess
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · rw [hfun2, partialDeriv_mul 2 ((pw_dA0 hA p).const_mul 2) (pw_hproj p 2),
      hc 2 2 (by decide), partialDeriv_coord]; simp
  · rw [hfun3, partialDeriv_mul 2 ((pw_dA0 hA p).const_mul (-2)) (pw_hproj p 3),
      hc 2 (-2) (by decide), partialDeriv_coord]; simp
  · rw [hfun2, partialDeriv_mul 3 ((pw_dA0 hA p).const_mul 2) (pw_hproj p 2),
      hc 3 2 (by decide), partialDeriv_coord]; simp
  · rw [hfun3, partialDeriv_mul 3 ((pw_dA0 hA p).const_mul (-2)) (pw_hproj p 3),
      hc 3 (-2) (by decide), partialDeriv_coord]; simp

private theorem pw_vac :
    ppHess (planeWaveProfile A) 2 2 p + ppHess (planeWaveProfile A) 3 3 p = 0 := by
  rw [pw_hess hA p 2 2 (Or.inl rfl) (Or.inl rfl), pw_hess hA p 3 3 (Or.inr rfl) (Or.inr rfl)]
  norm_num

/-- **Plane wave:** `Ψ₀ = … = Ψ₃ = 0` and `Ψ₄ = -A(u)` in the Brinkmann tetrad. -/
theorem planeWave_psi :
    (ppWaveTetrad (planeWaveProfile A) p).psi0 ((planeWave A).weylT p) = 0 ∧
    (ppWaveTetrad (planeWaveProfile A) p).psi1 ((planeWave A).weylT p) = 0 ∧
    (ppWaveTetrad (planeWaveProfile A) p).psi2 ((planeWave A).weylT p) = 0 ∧
    (ppWaveTetrad (planeWaveProfile A) p).psi3 ((planeWave A).weylT p) = 0 ∧
    (ppWaveTetrad (planeWaveProfile A) p).psi4 ((planeWave A).weylT p) = -(A (p 0) : ℂ) := by
  have hH := planeWaveProfile_contDiff hA
  refine ⟨ppWave_psi0 hH, ppWave_psi1 hH, ppWave_psi2 hH, ppWave_psi3 hH, ?_⟩
  change (ppWaveTetrad (planeWaveProfile A) p).psi4 ((ppWave (planeWaveProfile A)).weylT p) = _
  rw [ppWave_psi4 hH, pw_hess hA p 2 2 (Or.inl rfl) (Or.inl rfl),
    pw_hess hA p 3 3 (Or.inr rfl) (Or.inr rfl), pw_hess hA p 2 3 (Or.inl rfl) (Or.inr rfl),
    pw_hess hA p 3 2 (Or.inr rfl) (Or.inl rfl)]
  simp
  ring

/-- **The plus-polarised plane wave is Petrov type N** wherever `A(u) ≠ 0`. -/
theorem planeWave_isPetrovN (hAp : A (p 0) ≠ 0) : (planeWave A).IsPetrovN p := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := planeWave_psi hA p
  refine ⟨ppWaveTetrad (planeWaveProfile A) p, h0, h1, h2, h3, fun h => hAp ?_⟩
  have h' : -(A (p 0) : ℂ) = 0 := h4.symm.trans h
  exact_mod_cast neg_eq_zero.mp h'

/-- Where `A(u) = 0` the plane wave is conformally flat at that point (type O); indeed its whole
Riemann tensor vanishes there. -/
theorem planeWave_isPetrovO (hAp : A (p 0) = 0) : (planeWave A).IsPetrovO p := by
  have hH := planeWaveProfile_contDiff hA
  have hv := pw_vac hA p
  show (ppWave (planeWaveProfile A)).weylT p = 0
  rw [ppWave_weylT_eq hH hv]
  funext α σ μ ν
  simp only [MetricField.riemannT, MetricField.riemannLower, Pi.zero_apply]
  refine Finset.sum_eq_zero fun ρ _ => ?_
  rw [ppWave_riemann hH]
  have hz : ∀ i j : Fin 4, (i = 2 ∨ i = 3) → (j = 2 ∨ j = 3) →
      partialDeriv i (partialDeriv j (ppWaveProfile (planeWaveProfile A))) p = 0 := by
    intro i j hi hj
    have := pw_hess hA p i j hi hj
    unfold ppHess at this
    rw [this, hAp]
    split_ifs <;> ring
  split_ifs with h1 h2 h3 h4
  · rw [hz _ _ h1.2.1 h1.2.2.2]; ring
  · rw [hz _ _ h2.2.1 h2.2.2.1]; ring
  · rw [hz _ _ h3.1 h3.2.2.1]; ring
  · rw [hz _ _ h4.1 h4.2.2.2]; ring
  · ring

end PlaneWave

end PseudoRiemannian
