import PseudoRiemannian

/-!
# Non-Vacuity & End-to-End Instantiation Tests

This module proves that the main structures and theorems across Phases 2–5, WP0–WP10, and
Issue #17 are inhabited on concrete physical examples and evaluate to the exact expected values:

1. **Phase 2 (Exact-solution domains)**: explicit points inhabiting `schwarzschildExterior M`,
   `schwarzschildInterior M`, `antiDeSitterDomain`, `kasnerDomain`, and `rnDomain M Q`.
2. **Phase 3 (`OrthonormalCoframe` and `curvForm_eq_riemann`)**: explicit orthonormal coframe
   `deSitterCoframe H` for 4D flat-sliced de Sitter spacetime, its positivity of determinant and
   smoothness, and direct instantiation of `OrthonormalCoframe.curvForm_eq_riemann`.
3. **Phase 4 (`GaussianNormalMetric`, `hamiltonian_constraint`, `raychaudhuri_equation`)**:
   explicit Gaussian normal representation `deSitterGaussianNormal H`, identification with
   `deSitter H`, computation of `extCurvMixed`, `meanCurv = 3 * H`, and direct instantiation of
   `hamiltonian_constraint` (`G_{00} = 3 H²`) and `raychaudhuri_equation` (`∂_0 (3 H) = 0`).
4. **Phase 5 (`IsAdaptedCoframe`, `myersTransgression_eq_myers_lorentzian`, Gauss–Bonnet check)**:
   adapted coframe `deSitterAdaptedCoframe H`, instantiation of
   `myersTransgression_eq_myers_lorentzian` yielding `8 exp(3 H t) H³`, computation of
   `(deSitter H).gaussBonnetDensity x = 24 H⁴`, and verification of the exact time-derivative
   relation `∂_0 (8 exp(3 H t) H³) = √|det g| · 𝒢`.
5. **WP0–WP10 & Issue #17**: concrete instantiations of cosmological time-function bridges, lapse
   metrics, first variations and York split, standard matter, Kantowski–Sachs identities, general
   Raychaudhuri, Gauss–Bonnet solutions, scalar-tensor contractions, diffeomorphism invariance,
   Bianchi IX, bang-to-crunch ODE histories, geodesics, energy conditions, Schwarzschild–de Sitter,
   and Kerr spacetime.
-/

namespace PseudoRiemannian.Test

open scoped ContDiff Matrix

/-! ## 1. Inhabited exact-solution domains -/

section InhabitedDomains

/-- Concrete point `(0, 3M, π/2, 0)` belonging to the Schwarzschild exterior region `r > 2M`
for any `M > 0`. -/
theorem mem_schwarzschildExterior {M : ℝ} (hM : 0 < M) :
    (![0, 3 * M, Real.pi / 2, 0] : Fin 4 → ℝ) ∈ schwarzschildExterior M := by
  refine ⟨?_, ?_, ?_⟩
  · change 2 * M < 3 * M
    linarith
  · change 0 < 3 * M
    linarith
  · change Real.sin (Real.pi / 2) ≠ 0
    rw [Real.sin_pi_div_two]
    norm_num

/-- Concrete point `(0, M, π/2, 0)` belonging to the Schwarzschild interior region `0 < r < 2M`
for any `M > 0`. -/
theorem mem_schwarzschildInterior {M : ℝ} (hM : 0 < M) :
    (![0, M, Real.pi / 2, 0] : Fin 4 → ℝ) ∈ schwarzschildInterior M := by
  refine ⟨?_, ?_, ?_⟩
  · change 0 < M
    exact hM
  · change M < 2 * M
    linarith
  · change Real.sin (Real.pi / 2) ≠ 0
    rw [Real.sin_pi_div_two]
    norm_num

/-- Concrete point `(0, 0, 0, 1)` belonging to the anti-de Sitter Poincaré-patch domain `z > 0`. -/
theorem mem_antiDeSitterDomain :
    (![0, 0, 0, 1] : Fin 4 → ℝ) ∈ antiDeSitterDomain := by
  change (0 : ℝ) < 1
  norm_num

/-- Concrete point `(1, 0, 0, 0)` belonging to the Kasner coordinate domain `t > 0`. -/
theorem mem_kasnerDomain :
    (![1, 0, 0, 0] : Fin 4 → ℝ) ∈ kasnerDomain := by
  change (0 : ℝ) < 1
  norm_num

/-- Concrete point `(0, 2|M| + 1, π/2, 0)` belonging to the Reissner–Nordström coordinate domain
`rnDomain M Q` for arbitrary mass `M` and charge `Q`. -/
theorem mem_rnDomain (M Q : ℝ) :
    (![0, 2 * |M| + 1, Real.pi / 2, 0] : Fin 4 → ℝ) ∈ rnDomain M Q := by
  have hr : 0 < 2 * |M| + 1 := by positivity
  refine ⟨hr, ?_, ?_⟩
  · change rnF M Q (2 * |M| + 1) ≠ 0
    unfold rnF
    have hM : 2 * M < 2 * |M| + 1 := by linarith [le_abs_self M]
    have h1 : 2 * M / (2 * |M| + 1) < 1 := (div_lt_one hr).mpr hM
    have h2 : 0 ≤ Q ^ 2 / (2 * |M| + 1) ^ 2 := by positivity
    linarith
  · change Real.sin (Real.pi / 2) ≠ 0
    rw [Real.sin_pi_div_two]
    norm_num

end InhabitedDomains

/-! ## 2. Phase 3 non-vacuity: `OrthonormalCoframe` and `curvForm_eq_riemann` -/

section Phase3DeSitterCoframe

/-- Explicit diagonal orthonormal coframe `e = diag(1, exp(H t), exp(H t), exp(H t))` for 4D
flat-sliced de Sitter spacetime `deSitter H` in Lorentzian signature `s = -1`. -/
noncomputable def deSitterCoframe (H : ℝ) : OrthonormalCoframe 3 (deSitter H) (-1) where
  hs := by norm_num
  coframe x := Matrix.diagonal ![1, Real.exp (H * x 0), Real.exp (H * x 0), Real.exp (H * x 0)]
  det_ne_zero x _ := by
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    positivity
  metric_eq x _ μ ν := by
    rw [deSitter, DiagonalMetric.toMetricField_val_apply, Fin.sum_univ_four]
    have h1 : sigDiag 3 (-1) 1 = 1 := sigDiag_succ 3 (-1) 0
    have h2 : sigDiag 3 (-1) 2 = 1 := sigDiag_succ 3 (-1) 1
    have h3 : sigDiag 3 (-1) 3 = 1 := sigDiag_succ 3 (-1) 2
    fin_cases μ <;> fin_cases ν <;>
      simp [deSitterDiag, sigDiag_zero, h1, h2, h3] <;>
      (rw [← Real.exp_add]; congr 1; ring)

/-- The determinant of `deSitterCoframe H` equals `exp(3 H t)`. -/
theorem deSitterCoframe_det (H : ℝ) (x : Fin 4 → ℝ) :
    ((deSitterCoframe H).coframe x).det = Real.exp (3 * H * x 0) := by
  change (Matrix.diagonal ![1, Real.exp (H * x 0), Real.exp (H * x 0), Real.exp (H * x 0)]).det = _
  rw [Matrix.det_diagonal, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- `deSitterCoframe H` is positively oriented everywhere: `0 < det(e(x))`. -/
theorem deSitterCoframe_det_pos (H : ℝ) (x : Fin 4 → ℝ) :
    0 < ((deSitterCoframe H).coframe x).det := by
  rw [deSitterCoframe_det]
  exact Real.exp_pos _

/-- `deSitterCoframe H` is `C^k` for every smoothness order `k : WithTop ℕ∞`. -/
theorem deSitterCoframe_isSmooth (H : ℝ) (k : WithTop ℕ∞) :
    (deSitterCoframe H).IsSmooth k := by
  have hexp : ContDiffOn ℝ k (fun x : Fin 4 → ℝ => Real.exp (H * x 0)) Set.univ :=
    Real.contDiff_exp.contDiffOn.comp
      (contDiffOn_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).contDiffOn)
      (fun _ _ => Set.mem_univ _)
  intro a μ
  fin_cases a <;> fin_cases μ <;>
    simp only [deSitterCoframe, deSitter_domain, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte]
  all_goals first | exact contDiffOn_const | exact hexp

/-- Phase 3 instantiation: Cartan's curvature 2-form of `deSitterCoframe H` equals the
frame-transformed coordinate Riemann tensor of `deSitter H`. -/
theorem deSitterCoframe_curvForm_eq_riemann (H : ℝ) (a b μ ν : Fin 4) (x : Fin 4 → ℝ) :
    (deSitterCoframe H).curvForm a b μ ν x =
      ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (deSitterCoframe H).coframe x a ρ * (deSitter H).riemann ρ σ μ ν x *
          (deSitterCoframe H).frame x σ b :=
  (deSitterCoframe H).curvForm_eq_riemann (Set.mem_univ x) (deSitterCoframe_isSmooth H 2) a b μ ν

end Phase3DeSitterCoframe

/-! ## 3. Phase 4 non-vacuity: `GaussianNormalMetric`, Hamiltonian constraint, Raychaudhuri -/

section Phase4DeSitterGaussianNormal

/-- 4D flat-sliced de Sitter spacetime packaged as a Lorentzian `GaussianNormalMetric 3 (-1)` on
`Set.univ` with spatial slice metric `h_{ij}(x) = exp(2 H x_0) δ_{ij}`. -/
noncomputable def deSitterGaussianNormal (H : ℝ) : GaussianNormalMetric 3 (-1) where
  hs := by norm_num
  domain := Set.univ
  isOpen_domain := isOpen_univ
  h x := Matrix.diagonal (fun _ : Fin 3 => Real.exp (2 * H * x 0))
  h_symm _ _ := Matrix.isSymm_diagonal _
  h_det_ne_zero x _ := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    positivity

/-- The ambient metric tensor of `deSitterGaussianNormal H` coincides pointwise with `deSitter H`. -/
theorem deSitterGaussianNormal_toMetricField_val (H : ℝ) (x : Fin 4 → ℝ) :
    (deSitterGaussianNormal H).toMetricField.val x = (deSitter H).val x := by
  ext μ ν
  rw [deSitter, DiagonalMetric.toMetricField_val_apply]
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · simp [deSitterDiag]
  · simp [Ne.symm (Fin.succ_ne_zero j)]
  · simp [Fin.succ_ne_zero i]
  · simp [deSitterGaussianNormal, deSitterDiag, Matrix.diagonal_apply, Fin.succ_ne_zero i]

/-- As a `MetricField 4`, `(deSitterGaussianNormal H).toMetricField` equals `deSitter H`. -/
theorem deSitterGaussianNormal_toMetricField_eq (H : ℝ) :
    (deSitterGaussianNormal H).toMetricField = deSitter H := by
  have hval : (deSitterGaussianNormal H).toMetricField.val = (deSitter H).val :=
    funext (deSitterGaussianNormal_toMetricField_val H)
  have hdom : (deSitterGaussianNormal H).toMetricField.domain = (deSitter H).domain := rfl
  rcases h1 : (deSitterGaussianNormal H).toMetricField with ⟨d1, o1, v1, s1, n1⟩
  rcases h2 : deSitter H with ⟨d2, o2, v2, s2, n2⟩
  rw [h1, h2] at hdom hval
  subst hdom
  subst hval
  rfl

/-- `(deSitterGaussianNormal H).toMetricField` is `C^k` for every `k : WithTop ℕ∞`. -/
theorem deSitterGaussianNormal_isSmooth (H : ℝ) (k : WithTop ℕ∞) :
    (deSitterGaussianNormal H).toMetricField.IsSmooth k := by
  rw [deSitterGaussianNormal_toMetricField_eq]
  exact deSitter_isSmooth H k

/-- The inverse spatial metric of `deSitterGaussianNormal H` is `diag(exp(2 H t)⁻¹, …)`. -/
theorem deSitterGaussianNormal_hInv (H : ℝ) (x : Fin 4 → ℝ) :
    (deSitterGaussianNormal H).hInv x =
      Matrix.diagonal (fun _ : Fin 3 => (Real.exp (2 * H * x 0))⁻¹) := by
  unfold GaussianNormalMetric.hInv
  refine Matrix.inv_eq_right_inv ?_
  change Matrix.diagonal (fun _ : Fin 3 => Real.exp (2 * H * x 0)) *
      Matrix.diagonal (fun _ : Fin 3 => (Real.exp (2 * H * x 0))⁻¹) = 1
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  simp [Matrix.diagonal_apply, Matrix.one_apply]

/-- The extrinsic curvature of `deSitterGaussianNormal H` is `K_{ij} = H exp(2 H t) δ_{ij}`. -/
theorem deSitterGaussianNormal_extCurv (H : ℝ) (i j : Fin 3) (x : Fin 4 → ℝ) :
    (deSitterGaussianNormal H).extCurv i j x =
      if i = j then H * Real.exp (2 * H * x 0) else 0 := by
  unfold GaussianNormalMetric.extCurv
  by_cases hij : i = j
  · subst hij
    have hfun : (fun y : Fin 4 → ℝ => (deSitterGaussianNormal H).h y i i) =
        fun y : Fin 4 → ℝ => Real.exp (2 * H * y 0) := by
      ext y
      simp [deSitterGaussianNormal]
    have hderiv : HasDerivAt (fun s : ℝ => Real.exp (2 * H * s))
        (2 * H * Real.exp (2 * H * x 0)) (x 0) := by
      have h1 : HasDerivAt (fun s : ℝ => 2 * H * s) (2 * H) (x 0) := by
        simpa [mul_one] using (hasDerivAt_id (x 0)).const_mul (2 * H)
      convert h1.exp using 1
      ring
    rw [hfun, partialDeriv_comp_coord (φ := fun s => Real.exp (2 * H * s)) 0 0
          hderiv.differentiableAt, hderiv.deriv]
    simp
    ring
  · have hfun : (fun y : Fin 4 → ℝ => (deSitterGaussianNormal H).h y i j) = fun _ => (0 : ℝ) := by
      ext y
      simp [deSitterGaussianNormal, hij]
    rw [hfun, partialDeriv_const]
    simp [hij]

/-- The mixed extrinsic curvature of `deSitterGaussianNormal H` is `K^i_j = H δ^i_j`. -/
theorem deSitterGaussianNormal_extCurvMixed (H : ℝ) (i j : Fin 3) (x : Fin 4 → ℝ) :
    (deSitterGaussianNormal H).extCurvMixed i j x = if i = j then H else 0 := by
  unfold GaussianNormalMetric.extCurvMixed
  rw [deSitterGaussianNormal_hInv]
  simp_rw [deSitterGaussianNormal_extCurv]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, ↓reduceIte]
      have hexp : Real.exp (2 * H * x 0) ≠ 0 := Real.exp_ne_zero _
      field_simp [hexp]
    · simp [hij]
  · intro k _ hki
    simp [Matrix.diagonal_apply_ne _ hki.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The mean curvature (expansion) of `deSitterGaussianNormal H` is `K = 3 H`. -/
theorem deSitterGaussianNormal_meanCurv (H : ℝ) (x : Fin 4 → ℝ) :
    (deSitterGaussianNormal H).meanCurv x = 3 * H := by
  unfold GaussianNormalMetric.meanCurv
  simp only [deSitterGaussianNormal_extCurvMixed, ↓reduceIte]
  rw [Fin.sum_univ_three]
  ring

/-- The squared norm of the extrinsic curvature of `deSitterGaussianNormal H` is `3 H²`. -/
theorem deSitterGaussianNormal_extCurvNormSq (H : ℝ) (x : Fin 4 → ℝ) :
    (deSitterGaussianNormal H).extCurvNormSq x = 3 * H ^ 2 := by
  unfold GaussianNormalMetric.extCurvNormSq
  simp_rw [deSitterGaussianNormal_extCurvMixed]
  rw [Fin.sum_univ_three]
  simp
  ring

/-- The mixed shear tensor of `deSitterGaussianNormal H` vanishes identically. -/
theorem deSitterGaussianNormal_shearMixed (H : ℝ) (i j : Fin 3) (x : Fin 4 → ℝ) :
    (deSitterGaussianNormal H).shearMixed i j x = 0 := by
  rw [(deSitterGaussianNormal H).shearMixed_eq (Set.mem_univ x) i j,
      deSitterGaussianNormal_extCurvMixed, deSitterGaussianNormal_meanCurv]
  split_ifs <;> ring

/-- The squared shear norm of `deSitterGaussianNormal H` vanishes identically. -/
theorem deSitterGaussianNormal_shearNormSq (H : ℝ) (x : Fin 4 → ℝ) :
    (deSitterGaussianNormal H).shearNormSq x = 0 := by
  unfold GaussianNormalMetric.shearNormSq
  simp [deSitterGaussianNormal_shearMixed]

/-- Each constant-`t` slice of `deSitterGaussianNormal H` has vanishing Christoffel symbols. -/
private theorem deSitterGaussianNormal_slice_christoffel (H t : ℝ) (i j k : Fin 3)
    (y : Fin 3 → ℝ) :
    ((deSitterGaussianNormal H).sliceMetric t).christoffel i j k y = 0 := by
  have hlow : ∀ a b c : Fin 3,
      ((deSitterGaussianNormal H).sliceMetric t).christoffelLower a b c y = 0 := by
    intro a b c
    unfold MetricField.christoffelLower
    have hconst : ∀ p q : Fin 3,
        (fun z : Fin 3 → ℝ => ((deSitterGaussianNormal H).sliceMetric t).val z p q) =
          fun _ => if p = q then Real.exp (2 * H * t) else 0 := by
      intro p q
      ext z
      simp [deSitterGaussianNormal, GaussianNormalMetric.sliceMetric, Matrix.diagonal_apply]
    simp_rw [hconst, partialDeriv_const]
    ring
  unfold MetricField.christoffel
  simp [hlow]

/-- Each constant-`t` slice of `deSitterGaussianNormal H` has vanishing Riemann tensor. -/
private theorem deSitterGaussianNormal_slice_riemann (H t : ℝ) (a b c d : Fin 3)
    (y : Fin 3 → ℝ) :
    ((deSitterGaussianNormal H).sliceMetric t).riemann a b c d y = 0 := by
  unfold MetricField.riemann
  have hchr : ∀ p q r : Fin 3,
      ((deSitterGaussianNormal H).sliceMetric t).christoffel p q r = fun _ => 0 := fun p q r =>
    funext (deSitterGaussianNormal_slice_christoffel H t p q r)
  simp_rw [hchr, partialDeriv_const]
  simp

/-- Each constant-`t` slice of `deSitterGaussianNormal H` has vanishing Ricci tensor. -/
private theorem deSitterGaussianNormal_slice_ricci (H t : ℝ) (i j : Fin 3) (y : Fin 3 → ℝ) :
    ((deSitterGaussianNormal H).sliceMetric t).ricci i j y = 0 := by
  unfold MetricField.ricci
  simp [deSitterGaussianNormal_slice_riemann]

/-- Each constant-`t` slice of `deSitterGaussianNormal H` has vanishing scalar curvature. -/
theorem deSitterGaussianNormal_slice_scalarCurvature (H t : ℝ) (y : Fin 3 → ℝ) :
    ((deSitterGaussianNormal H).sliceMetric t).scalarCurvature y = 0 := by
  unfold MetricField.scalarCurvature
  simp [deSitterGaussianNormal_slice_ricci]

/-- Each constant-`t` slice of `deSitterGaussianNormal H` has vanishing Einstein tensor. -/
theorem deSitterGaussianNormal_slice_einstein (H t : ℝ) (i j : Fin 3) (y : Fin 3 → ℝ) :
    ((deSitterGaussianNormal H).sliceMetric t).einstein i j y = 0 := by
  unfold MetricField.einstein
  simp [deSitterGaussianNormal_slice_ricci, deSitterGaussianNormal_slice_scalarCurvature]

/-- Phase 4 instantiation of `hamiltonian_constraint`: for `deSitterGaussianNormal H`,
`G_{00} = 3 H²`. -/
theorem deSitterGaussianNormal_hamiltonian_constraint (H : ℝ) (x : Fin 4 → ℝ) :
    (deSitterGaussianNormal H).toMetricField.einstein 0 0 x = 3 * H ^ 2 := by
  rw [(deSitterGaussianNormal H).hamiltonian_constraint (Set.mem_univ x)
        (deSitterGaussianNormal_isSmooth H 2),
      deSitterGaussianNormal_slice_scalarCurvature,
      deSitterGaussianNormal_meanCurv,
      deSitterGaussianNormal_extCurvNormSq]
  ring

/-- Phase 4 instantiation of `raychaudhuri_equation`: for `deSitterGaussianNormal H`,
the expansion `θ = 3 H` satisfies `∂_0 θ = 0`. -/
theorem deSitterGaussianNormal_raychaudhuri_equation (H : ℝ) (x : Fin 4 → ℝ) :
    partialDeriv 0 (deSitterGaussianNormal H).expansion x = 0 := by
  rw [(deSitterGaussianNormal H).raychaudhuri_equation (by decide : 1 ≤ 3)
        (Set.mem_univ x) (deSitterGaussianNormal_isSmooth H 2)]
  have hric : (deSitterGaussianNormal H).toMetricField.ricci 0 0 x = -3 * H ^ 2 := by
    rw [deSitterGaussianNormal_toMetricField_eq, deSitter_ricci]
    simp [deSitter, deSitterDiag, DiagonalMetric.toMetricField]
  change -(deSitterGaussianNormal H).toMetricField.ricci 0 0 x -
      (1 / (3 : ℝ)) * ((deSitterGaussianNormal H).meanCurv x) ^ 2 -
      (deSitterGaussianNormal H).shearNormSq x = 0
  rw [hric, deSitterGaussianNormal_meanCurv, deSitterGaussianNormal_shearNormSq]
  ring

end Phase4DeSitterGaussianNormal

/-! ## 4. Phase 5 non-vacuity: `IsAdaptedCoframe`, Myers transgression, Gauss–Bonnet check -/

section Phase5MyersAndGaussBonnet

/-- Explicit adapted orthonormal coframe `e = diag(1, exp(H t), exp(H t), exp(H t))` for
`(deSitterGaussianNormal H).toMetricField`. -/
noncomputable def deSitterAdaptedCoframe (H : ℝ) :
    OrthonormalCoframe 3 (deSitterGaussianNormal H).toMetricField (-1) where
  hs := by norm_num
  coframe x := Matrix.diagonal ![1, Real.exp (H * x 0), Real.exp (H * x 0), Real.exp (H * x 0)]
  det_ne_zero x _ := by
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    positivity
  metric_eq x hx μ ν := by
    rw [deSitterGaussianNormal_toMetricField_val]
    exact (deSitterCoframe H).metric_eq x hx μ ν

/-- `deSitterAdaptedCoframe H` is adapted to the Gaussian-normal foliation of
`deSitterGaussianNormal H`. -/
theorem deSitterAdaptedCoframe_isAdapted (H : ℝ) :
    (deSitterGaussianNormal H).IsAdaptedCoframe (deSitterAdaptedCoframe H) := by
  intro x _
  refine ⟨?_, ?_, ?_⟩
  · simp [deSitterAdaptedCoframe]
  · intro i
    simp [deSitterAdaptedCoframe, Ne.symm (Fin.succ_ne_zero i)]
  · intro i
    simp [deSitterAdaptedCoframe, Fin.succ_ne_zero i]

/-- `deSitterAdaptedCoframe H` is positively oriented everywhere: `0 < det(e(x))`. -/
theorem deSitterAdaptedCoframe_det_pos (H : ℝ) (x : Fin 4 → ℝ) :
    0 < ((deSitterAdaptedCoframe H).coframe x).det :=
  deSitterCoframe_det_pos H x

/-- `deSitterAdaptedCoframe H` is `C^k` for every smoothness order `k : WithTop ℕ∞`. -/
theorem deSitterAdaptedCoframe_isSmooth (H : ℝ) (k : WithTop ℕ∞) :
    (deSitterAdaptedCoframe H).IsSmooth k :=
  deSitterCoframe_isSmooth H k

/-- Phase 5 instantiation of `myersTransgression_eq_myers_lorentzian`: for
`deSitterGaussianNormal H` with `deSitterAdaptedCoframe H`, the Myers–Chern transgression
density evaluates to `8 exp(3 H t) H³`. -/
theorem deSitterGaussianNormal_myersTransgression (H : ℝ) (x : Fin 4 → ℝ) :
    (deSitterGaussianNormal H).myersTransgression (deSitterAdaptedCoframe H) x =
      8 * Real.exp (3 * H * x 0) * H ^ 3 := by
  rw [(deSitterGaussianNormal H).myersTransgression_eq_myers_lorentzian
        (deSitterAdaptedCoframe_isAdapted H) (Set.mem_univ x)
        (deSitterAdaptedCoframe_isSmooth H 2) (deSitterAdaptedCoframe_det_pos H x)]
  have hdet_h : ((deSitterGaussianNormal H).h x).det = (Real.exp (3 * H * x 0)) ^ 2 := by
    simp only [deSitterGaussianNormal, Matrix.det_diagonal, Fin.prod_univ_three]
    rw [← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add]
    congr 1
    ring
  have hsqrt : Real.sqrt |((deSitterGaussianNormal H).h x).det| = Real.exp (3 * H * x 0) := by
    rw [hdet_h, abs_of_pos (sq_pos_of_pos (Real.exp_pos _)),
        Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
  have hdet_K : (Matrix.of fun i j : Fin 3 =>
      (deSitterGaussianNormal H).extCurvMixed i j x).det = H ^ 3 := by
    have hmat : (Matrix.of fun i j : Fin 3 =>
        (deSitterGaussianNormal H).extCurvMixed i j x) = Matrix.diagonal (fun _ : Fin 3 => H) := by
      ext i j
      simp [deSitterGaussianNormal_extCurvMixed, Matrix.diagonal_apply]
    rw [hmat, Matrix.det_diagonal, Fin.prod_univ_three]
    ring
  simp_rw [deSitterGaussianNormal_slice_einstein, zero_mul, Finset.sum_const_zero]
  rw [hsqrt, hdet_K]
  ring

/-- The volume density of 4D de Sitter spacetime is `√|det g| = exp(3 H t)`. -/
theorem deSitter_volDensity (H : ℝ) (x : Fin 4 → ℝ) :
    (deSitter H).volDensity x = Real.exp (3 * H * x 0) := by
  rw [← (deSitterCoframe H).det_eq_volDensity (Set.mem_univ x) (deSitterCoframe_det_pos H x),
      deSitterCoframe_det]

/-- The 4D Gauss–Bonnet scalar density of de Sitter spacetime is `𝒢 = 24 H⁴`. -/
theorem deSitter_gaussBonnetDensity (H : ℝ) (x : Fin 4 → ℝ) :
    (deSitter H).gaussBonnetDensity x = 24 * H ^ 4 :=
  deSitter_gaussBonnetDensity_eq H x

/-- Exact Chern–Gauss–Bonnet time-derivative check on 4D de Sitter spacetime:
`∂_0 (8 exp(3 H t) H³) = √|det g| · 𝒢 = 24 exp(3 H t) H⁴`. -/
theorem deSitter_partialDeriv_myersTransgression (H : ℝ) (x : Fin 4 → ℝ) :
    partialDeriv 0 (fun y : Fin 4 → ℝ => 8 * Real.exp (3 * H * y 0) * H ^ 3) x =
      (deSitter H).volDensity x * (deSitter H).gaussBonnetDensity x := by
  have hderiv : HasDerivAt (fun s : ℝ => 8 * Real.exp (3 * H * s) * H ^ 3)
      (24 * Real.exp (3 * H * x 0) * H ^ 4) (x 0) := by
    have h1 : HasDerivAt (fun s : ℝ => 3 * H * s) (3 * H) (x 0) := by
      simpa [mul_one] using (hasDerivAt_id (x 0)).const_mul (3 * H)
    have h2 : HasDerivAt (fun s : ℝ => 8 * Real.exp (3 * H * s))
        (8 * (Real.exp (3 * H * x 0) * (3 * H))) (x 0) :=
      h1.exp.const_mul 8
    convert h2.mul_const (H ^ 3) using 1
    ring
  rw [partialDeriv_comp_coord (φ := fun s => 8 * Real.exp (3 * H * s) * H ^ 3) 0 0
        hderiv.differentiableAt, hderiv.deriv, deSitter_volDensity, deSitter_gaussBonnetDensity]
  simp
  ring

end Phase5MyersAndGaussBonnet

section WP0TimeFunctions

/-- WP0 instantiation: FLRW with `a(t) = exp(t)` and `k = 0` has a valid chart point at `t = 0`
and its `scalarCurvature` agrees with `flrwRicciScalar`. -/
example : ∃ x ∈ (flrw Real.exp 0 Real.contDiff_exp).domain,
    x 0 = 0 ∧ (flrw Real.exp 0 Real.contDiff_exp).scalarCurvature x =
      flrwRicciScalar Real.exp 0 0 := by
  obtain ⟨x, hx, h0⟩ := flrw_exists_point_of_ne_zero (k := 0) Real.contDiff_exp (Real.exp_ne_zero 0)
  exact ⟨x, hx, h0, flrw_scalarCurvature_eq_timeFn hx h0⟩

/-- WP0 instantiation: Kantowski–Sachs with `a(t) = 1, b(t) = 1` has a valid chart point at `t = 0`
and its `scalarCurvature` agrees with `ksRicciScalar`. -/
example : ∃ x ∈ (kantowskiSachs (fun _ => 1) (fun _ => 1) contDiff_const contDiff_const).domain,
    x 0 = 0 ∧ (kantowskiSachs (fun _ => 1) (fun _ => 1) contDiff_const contDiff_const).scalarCurvature x =
      ksRicciScalar (fun _ => 1) (fun _ => 1) 0 := by
  obtain ⟨x, hx, h0⟩ := ks_exists_point_of_ne_zero (t := 0) contDiff_const contDiff_const ⟨one_ne_zero, one_ne_zero⟩
  exact ⟨x, hx, h0, ks_scalarCurvature_eq_timeFn hx h0⟩

end WP0TimeFunctions

section WP1Lapse

/-- WP1 instantiation: FLRW with non-trivial lapse `N(t) = 2`, `a(t) = exp(t)`, `k = 0` has a
valid chart point at `t = 0` satisfying `flrwLapse_density_identity`. -/
example : ∃ x ∈ (flrwLapseMetric Real.exp (fun _ => 2) 0 Real.contDiff_exp contDiff_const).domain,
    x 0 = 0 ∧
    (2 : ℝ) * Real.exp (x 0) ^ 3 *
      (flrwLapseMetric Real.exp (fun _ => 2) 0 Real.contDiff_exp contDiff_const).toMetricField.scalarCurvature x =
      6 * deriv (fun t => Real.exp t ^ 2 * deriv Real.exp t / (2 : ℝ)) (x 0) -
        6 * Real.exp (x 0) * deriv Real.exp (x 0) ^ 2 / 2 + 6 * 0 * 2 * Real.exp (x 0) := by
  obtain ⟨x, hx, h0⟩ := flrwLapse_exists_point (a := Real.exp) (N := fun _ => (2 : ℝ)) (k := 0)
    (ha := Real.contDiff_exp) (hN := contDiff_const)
    (by norm_num : (0 : ℝ) < 2) (Real.exp_ne_zero 0)
  exact ⟨x, hx, h0, flrwLapse_density_identity hx⟩

/-- WP1 instantiation: Kantowski–Sachs with lapse `N(t) = 2`, `a(t) = 1`, `b(t) = 1` has a valid
chart point at `t = 0` satisfying `ksLapse_einstein_00`. -/
example : ∃ x ∈ (ksLapseMetric (fun _ => 1) (fun _ => 1) (fun _ => 2)
      contDiff_const contDiff_const contDiff_const).domain,
    x 0 = 0 ∧
    (ksLapseMetric (fun _ => 1) (fun _ => 1) (fun _ => 2)
      contDiff_const contDiff_const contDiff_const).toMetricField.einstein 0 0 x = 4 := by
  obtain ⟨x, hx, h0⟩ := ksLapse_exists_point (a := fun _ => (1 : ℝ)) (b := fun _ => (1 : ℝ))
    (N := fun _ => (2 : ℝ)) (t := 0) (ha := contDiff_const) (hb := contDiff_const)
    (hN := contDiff_const) (by norm_num : (0 : ℝ) < 2) one_ne_zero one_ne_zero
  refine ⟨x, hx, h0, ?_⟩
  rw [ksLapse_einstein_00 hx]
  simp [deriv_const]
  norm_num

/-- WP1 instantiation: Bianchi I with lapse `N(t) = 2` and `a₁ = a₂ = a₃ = 1` has a valid chart
point at `t = 0` with `G_{00} = 0`. -/
example : ∃ x ∈ (bianchiILapseMetric (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 2)
      contDiff_const contDiff_const contDiff_const contDiff_const).domain,
    x 0 = 0 ∧
    (bianchiILapseMetric (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 2)
      contDiff_const contDiff_const contDiff_const contDiff_const).toMetricField.einstein 0 0 x = 0 := by
  obtain ⟨x, hx, h0⟩ := bianchiILapse_exists_point (a₁ := fun _ => (1 : ℝ)) (a₂ := fun _ => (1 : ℝ))
    (a₃ := fun _ => (1 : ℝ)) (N := fun _ => (2 : ℝ)) (t := 0) (ha₁ := contDiff_const)
    (ha₂ := contDiff_const) (ha₃ := contDiff_const) (hN := contDiff_const)
    (by norm_num : (0 : ℝ) < 2) one_ne_zero one_ne_zero one_ne_zero
  refine ⟨x, hx, h0, ?_⟩
  rw [bianchiILapse_einstein_00 hx]
  simp [deriv_const]

end WP1Lapse

section WP2Variations

/-- WP2 non-vacuity: concrete one-parameter family of 4D Lorentzian lapse metrics
`ds² = -(1 + λ²)² dt² + exp(2 (1 + λ) t) δ_{ij} dx^i dx^j` on `Set.univ`. -/
noncomputable def deSitterLapseFamily : LapseFamily 3 (-1) where
  hs := by norm_num
  domain := Set.univ
  isOpen_domain := isOpen_univ
  N := fun lam _ => 1 + lam ^ 2
  N_pos := fun lam _ _ => by positivity
  h := fun lam x => Matrix.diagonal (fun _ : Fin 3 => Real.exp (2 * (1 + lam) * x 0))
  h_symm := fun _ _ _ => Matrix.isSymm_diagonal _
  h_det_ne_zero := fun lam x _ => by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => Real.exp_ne_zero _

/-- WP2 instantiation: `deSitterLapseFamily` has non-empty domain and satisfies `york_split_4d`. -/
example (x : Fin 4 → ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3,
        deSitterLapseFamily.canonicalMomentum i j x * deSitterLapseFamily.deltaH i j x =
      deSitterLapseFamily.sliceVolDensity 0 x *
          ∑ i : Fin 3, ∑ j : Fin 3,
            deSitterLapseFamily.traceFreeExtCurv i j x * deSitterLapseFamily.deltaHConf i j x -
        (4 / 3 : ℝ) * (deSitterLapseFamily.atParam 0).meanCurv x *
          deSitterLapseFamily.deltaSliceVolDensity x := by
  have hsmooth : deSitterLapseFamily.toMetricFamily.IsSmooth 1 := by
    intro μ ν
    refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
    · have h00 : ContDiffOn ℝ 1
          (fun p : ℝ × (Fin 4 → ℝ) => (-1 : ℝ) * (1 + p.1 ^ 2) ^ 2)
          (Set.univ ×ˢ deSitterLapseFamily.toMetricFamily.domain) :=
        contDiffOn_const.mul ((contDiffOn_const.add (contDiffOn_fst.pow 2)).pow 2)
      exact h00.congr fun p _ => by
        simp [deSitterLapseFamily, LapseFamily.toMetricFamily, LapseFamily.atParam]
    · exact (contDiffOn_const (c := (0 : ℝ))).congr fun p _ => by
        simp [deSitterLapseFamily, LapseFamily.toMetricFamily, LapseFamily.atParam]
    · exact (contDiffOn_const (c := (0 : ℝ))).congr fun p _ => by
        simp [deSitterLapseFamily, LapseFamily.toMetricFamily, LapseFamily.atParam]
    · by_cases hij : i = j
      · subst hij
        have hproj : ContDiff ℝ 1 (fun p : ℝ × (Fin 4 → ℝ) => p.2 0) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (0 : Fin 4)).contDiff.comp contDiff_snd
        have hexp : ContDiff ℝ 1 (fun p : ℝ × (Fin 4 → ℝ) => Real.exp (2 * (1 + p.1) * p.2 0)) :=
          ((contDiff_const.mul (contDiff_const.add contDiff_fst)).mul hproj).exp
        exact hexp.contDiffOn.congr fun p _ => by
          simp [deSitterLapseFamily, LapseFamily.toMetricFamily, LapseFamily.atParam]
      · exact (contDiffOn_const (c := (0 : ℝ))).congr fun p _ => by
          simp [deSitterLapseFamily, LapseFamily.toMetricFamily, LapseFamily.atParam, hij]
  exact deSitterLapseFamily.york_split_4d (Set.mem_univ x) hsmooth

/-- WP2 instantiation: `deriv_flrwReducedLagrangian_N_eq_hamiltonian` on `a(t) = exp(t), N(t) = 2`. -/
example : ∃ x ∈ (flrwLapseMetric Real.exp (fun _ => 2) 0 Real.contDiff_exp contDiff_const).domain,
    x 0 = 0 ∧
    deriv (fun n => flrwReducedLagrangian 0 (Real.exp 0) (deriv Real.exp 0) n) 2 =
      (2 * Real.exp 0 ^ 3 / (2 : ℝ) ^ 2) *
        (flrwLapseMetric Real.exp (fun _ => 2) 0 Real.contDiff_exp contDiff_const).toMetricField.einstein 0 0 x := by
  obtain ⟨x, hx, h0⟩ := flrwLapse_exists_point (a := Real.exp) (N := fun _ => (2 : ℝ)) (k := 0)
    (ha := Real.contDiff_exp) (hN := contDiff_const) (by norm_num : (0 : ℝ) < 2) (Real.exp_ne_zero 0)
  exact ⟨x, hx, h0, deriv_flrwReducedLagrangian_N_eq_hamiltonian hx h0⟩

end WP2Variations

section WP3Matter

/-- WP3 instantiation: homogeneous scalar field `φ(t) = t` with `V(φ) = 0` on flat FLRW with
lapse `N(t) = 1` has Lagrangian density equal to pressure `1/2`. -/
example : ∃ x ∈ (flrwLapseMetric (fun _ => 1) (fun _ => 1) 0 contDiff_const contDiff_const).domain,
    x 0 = 0 ∧
    (flrwLapseMetric (fun _ => 1) (fun _ => 1) 0 contDiff_const contDiff_const).toMetricField.scalarLagrangian
      (fun y => y 0) (fun _ => 0) x = (1 / 2 : ℝ) := by
  obtain ⟨x, hx, h0⟩ := flrwLapse_exists_point (a := fun _ => (1 : ℝ)) (N := fun _ => (1 : ℝ))
    (k := 0) (t := 0) (ha := contDiff_const) (hN := contDiff_const) zero_lt_one one_ne_zero
  refine ⟨x, hx, h0, ?_⟩
  rw [(flrwLapseMetric (fun _ => 1) (fun _ => 1) 0 contDiff_const contDiff_const).homogeneousScalar_lagrangian_eq_pressure
    (f := fun t : ℝ => t) hx differentiableAt_id]
  have hN : (flrwLapseMetric (fun _ => 1) (fun _ => 1) 0 contDiff_const contDiff_const).N x = 1 := rfl
  rw [hN, deriv_id'']
  norm_num

/-- WP3 instantiation: two-component dust + radiation `FluidComponent` list is non-empty and
satisfies `multiFluidStress_eq_perfectFluidStress`. -/
example : ∃ x ∈ (flrw Real.exp 0 Real.contDiff_exp).domain,
    (flrw Real.exp 0 Real.contDiff_exp).multiFluidStress
      [⟨fun _ => 1, fun _ => 0⟩, ⟨fun _ => 3, fun _ => 1⟩]
      (fun _ => Fin.cases 1 (fun _ => 0)) 0 0 x =
    (flrw Real.exp 0 Real.contDiff_exp).perfectFluidStress
      (fun _ => 4) (fun _ => 1) (fun _ => Fin.cases 1 (fun _ => 0)) 0 0 x := by
  obtain ⟨x, hx, _⟩ := flrw_exists_point_of_ne_zero (k := 0) Real.contDiff_exp (Real.exp_ne_zero 0)
  refine ⟨x, hx, ?_⟩
  rw [MetricField.multiFluidStress_eq_perfectFluidStress]
  simp [MetricField.perfectFluidStress]
  norm_num

end WP3Matter

section WP4KantowskiSachs

/-- WP4 instantiation: Nariai-type static Kantowski–Sachs `a(t) = 1, b(t) = 1` with `Λ = 1`
satisfies the volume-curvature identity `V R = 2 V̈ - V Q + V · ³R` (both sides equal `2`). -/
example :
    ksVolume (fun _ => 1) (fun _ => 1) 0 * ksRicciScalar (fun _ => 1) (fun _ => 1) 0 =
      2 * iteratedDeriv 2 (ksVolume (fun _ => 1) (fun _ => 1)) 0 -
        ksVolume (fun _ => 1) (fun _ => 1) 0 * ksShearQuad (fun _ => 1) (fun _ => 1) 0 +
        ksVolume (fun _ => 1) (fun _ => 1) 0 * ksSpatialRicciScalar (fun _ => 1) 0 :=
  ks_volume_ricci_identity contDiff_const contDiff_const one_ne_zero one_ne_zero

/-- WP4 instantiation: `ksFirstIntegral` is constant on `Set.univ` for `b(t) = 1, Λ = 1`. -/
example (t₁ t₂ : ℝ) :
    ksFirstIntegral (fun _ => 1) 1 t₁ = ksFirstIntegral (fun _ => 1) 1 t₂ := by
  refine ksFirstIntegral_const_on_interval contDiff_const convex_univ (fun _ _ => one_ne_zero)
    (fun t _ => ?_) t₁ (Set.mem_univ t₁) t₂ (Set.mem_univ t₂)
  simp [deriv_const, iteratedDeriv_const]

end WP4KantowskiSachs

section WP5Raychaudhuri

/-- WP5 instantiation: `deSitterGaussianNormal H` with `normalUnit` recovers the Gaussian-normal
Raychaudhuri equation from `MetricField.general_raychaudhuri`. -/
example (H : ℝ) (x : Fin 4 → ℝ) :
    partialDeriv 0 (deSitterGaussianNormal H).expansion x =
      -(deSitterGaussianNormal H).toMetricField.ricci 0 0 x -
        (1 / (3 : ℝ)) * ((deSitterGaussianNormal H).expansion x) ^ 2 -
        (deSitterGaussianNormal H).shearNormSq x :=
  (deSitterGaussianNormal H).gaussianNormal_raychaudhuri_from_general
    (by decide : (1 : ℕ) ≤ 3) (Set.mem_univ x) (deSitterGaussianNormal_isSmooth H 2)

end WP5Raychaudhuri

section WP6GaussBonnet

/-- WP6 instantiation: flat FLRW with `a(t) = exp(t)` has `gaussBonnetDensity = 24`. -/
example : ∃ x ∈ (flrw Real.exp 0 Real.contDiff_exp).domain,
    (flrw Real.exp 0 Real.contDiff_exp).gaussBonnetDensity x = 24 := by
  obtain ⟨x, hx, _⟩ := flrw_exists_point_of_ne_zero (k := 0) Real.contDiff_exp (Real.exp_ne_zero 0)
  refine ⟨x, hx, ?_⟩
  rw [flrw_gaussBonnetDensity hx]
  have h1 : deriv Real.exp (x 0) = Real.exp (x 0) := congrFun Real.deriv_exp (x 0)
  have h2 : iteratedDeriv 2 Real.exp (x 0) = Real.exp (x 0) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_exp, Real.deriv_exp]
  rw [h1, h2]
  have hexp : Real.exp (x 0) ≠ 0 := Real.exp_ne_zero _
  field_simp [hexp]
  ring

/-- WP6 instantiation: `deSitterGaussianNormal H` satisfies `myers_expansion_shear_split_hamiltonian`. -/
example (H : ℝ) (x : Fin 4 → ℝ) :
    (Matrix.of fun i j : Fin 3 => (deSitterGaussianNormal H).extCurvMixed i j x).det -
        ∑ i : Fin 3, ∑ j : Fin 3,
          ((deSitterGaussianNormal H).sliceMetric (x 0)).einstein i j (Fin.tail x) *
            (∑ l : Fin 3, (deSitterGaussianNormal H).hInv x i l *
              (deSitterGaussianNormal H).extCurvMixed j l x) =
      (deSitterGaussianNormal H).hubbleParam x *
          ((deSitterGaussianNormal H).toMetricField.einstein 0 0 x -
            2 * ((deSitterGaussianNormal H).hubbleParam x) ^ 2) +
        (Matrix.of fun i j : Fin 3 => (deSitterGaussianNormal H).shearMixed i j x).det -
        ∑ i : Fin 3, ∑ j : Fin 3,
          (deSitterGaussianNormal H).traceFreeSliceRicci i j x *
            (deSitterGaussianNormal H).shearUpper i j x :=
  (deSitterGaussianNormal H).myers_expansion_shear_split_hamiltonian
    (Set.mem_univ x) (deSitterGaussianNormal_isSmooth H 2)

end WP6GaussBonnet

section WP7ScalarTensor

/-- WP7 instantiation: `deSitter H` satisfies `div_doubleDualRiemann_zero`. -/
example (H : ℝ) (ν α β : Fin 4) (x : Fin 4 → ℝ) :
    ∑ μ : Fin 4, (deSitter H).covDerivTensor40 (deSitter H).doubleDualRiemann μ μ ν α β x = 0 :=
  (deSitter H).div_doubleDualRiemann_zero (Set.mem_univ x) (deSitter_isSmooth H 3) ν α β

/-- WP7 instantiation: flat FLRW with `a(t) = exp(t)`, `N(t) = 1`, `φ(t) = t` satisfies
`flrwLapse_doubleDual_gradPhi_hessPhi` evaluating to `3`. -/
example : ∃ x ∈ (flrwLapseMetric Real.exp (fun _ => 1) 0 Real.contDiff_exp contDiff_const).domain,
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      (flrwLapseMetric Real.exp (fun _ => 1) 0 Real.contDiff_exp contDiff_const).toMetricField.doubleDualRiemann
        μ ν α β x *
      partialDeriv μ (fun y => y 0) x * partialDeriv α (fun y => y 0) x *
      (flrwLapseMetric Real.exp (fun _ => 1) 0 Real.contDiff_exp contDiff_const).toMetricField.hessian
        (fun y => y 0) ν β x = 3 := by
  obtain ⟨x, hx, _⟩ := flrwLapse_exists_point (a := Real.exp) (N := fun _ => (1 : ℝ)) (k := 0)
    (t := 0) (ha := Real.contDiff_exp) (hN := contDiff_const) zero_lt_one (Real.exp_ne_zero 0)
  refine ⟨x, hx, ?_⟩
  rw [flrwLapse_doubleDual_gradPhi_hessPhi (φ := fun t => t) hx differentiableAt_id]
  have h1 : deriv Real.exp (x 0) = Real.exp (x 0) := congrFun Real.deriv_exp (x 0)
  rw [h1, deriv_id'']
  have hexp : Real.exp (x 0) ≠ 0 := Real.exp_ne_zero _
  field_simp [hexp]
  ring

end WP7ScalarTensor

section WP8DiffeoSlicing

/-- WP8 instantiation: pulling back `deSitter H` by the scaling diffeomorphism `Φ x = 2 • x`
preserves `scalarCurvature = 12 H^2` by `MetricField.pullback_scalarCurvature`. -/
example (H : ℝ) (x : Fin 4 → ℝ) :
    have hJ : ∀ y ∈ (Set.univ : Set (Fin 4 → ℝ)),
        (jacobian (fun z : Fin 4 → ℝ => (2 : ℝ) • z) y).det ≠ 0 := by
      intro y _
      have hmat : jacobian (fun z : Fin 4 → ℝ => (2 : ℝ) • z) y =
          Matrix.diagonal (fun _ : Fin 4 => (2 : ℝ)) := by
        ext α μ
        unfold jacobian
        have hd : HasDerivAt (fun s : ℝ => (2 : ℝ) * s) 2 (y α) := by
          simpa using (hasDerivAt_id (y α)).const_mul (2 : ℝ)
        rw [Matrix.diagonal_apply]
        simpa [Pi.smul_apply, smul_eq_mul] using
          partialDeriv_comp_coord (φ := fun s : ℝ => (2 : ℝ) * s) μ α hd.differentiableAt
      rw [hmat, Matrix.det_diagonal, Fin.prod_univ_four]
      norm_num
    ((deSitter H).pullback (fun z : Fin 4 → ℝ => (2 : ℝ) • z) Set.univ isOpen_univ
      (fun _ _ => Set.mem_univ _) hJ).scalarCurvature x = 12 * H ^ 2 := by
  intro hJ
  have hΦ : ContDiffOn ℝ 3 (fun z : Fin 4 → ℝ => (2 : ℝ) • z) Set.univ :=
    (contDiff_id.const_smul (2 : ℝ)).contDiffOn
  rw [(deSitter H).pullback_scalarCurvature (fun z : Fin 4 → ℝ => (2 : ℝ) • z) Set.univ
        isOpen_univ (fun _ _ => Set.mem_univ _) hJ (Set.mem_univ x) (deSitter_isSmooth H 2) hΦ,
      deSitter_scalarCurvature]

end WP8DiffeoSlicing

section WP9BianchiIX

/-- WP9 instantiation: isotropic static Bianchi IX (`a₁ = a₂ = a₃ = 1`) has a valid chart point at
`t = 0` with `scalarCurvature = 6` and `G_{00} = 3`, matching closed FLRW (`k = 1`). -/
example : ∃ x ∈ (bianchiIXMetric (fun _ => 1) (fun _ => 1) (fun _ => 1)
      contDiff_const contDiff_const contDiff_const).domain,
    x 0 = 0 ∧
    (bianchiIXMetric (fun _ => 1) (fun _ => 1) (fun _ => 1)
      contDiff_const contDiff_const contDiff_const).scalarCurvature x = 6 ∧
    (bianchiIXMetric (fun _ => 1) (fun _ => 1) (fun _ => 1)
      contDiff_const contDiff_const contDiff_const).einstein 0 0 x = 3 := by
  obtain ⟨x, hx, h0⟩ := bianchiIX_exists_point (a₁ := fun _ => (1 : ℝ)) (a₂ := fun _ => (1 : ℝ))
    (a₃ := fun _ => (1 : ℝ)) (ha₁ := contDiff_const) (ha₂ := contDiff_const) (ha₃ := contDiff_const)
    (t := 0) ⟨one_ne_zero, one_ne_zero, one_ne_zero⟩
  refine ⟨x, hx, h0, ?_, ?_⟩
  · rw [bianchiIX_scalarCurvature hx, bianchiIX_closed_flrw_scalarCurvature one_ne_zero]
    simp [flrwRicciScalar, deriv_const]
  · rw [bianchiIX_einstein_00 hx, bianchiIX_closed_flrw_einstein_00 one_ne_zero]
    simp [flrwEinstein00, deriv_const]

end WP9BianchiIX

section WP10WholeHistories

/-- WP10 instantiation: `P(u) = u * (1 - u)` on `[0, 1]` has simple zeros at `0` and `1` and
admits a `C^2` bang-to-crunch solution of `a² ȧ² = a (1 - a)` via
`exists_bang_to_crunch_solution_of_simple_zeros`. -/
example : ∃ t_m : ℝ, 0 < t_m ∧ ∃ a : ℝ → ℝ,
    a 0 = 0 ∧ a t_m = 1 ∧ a (2 * t_m) = 0 ∧
    (∀ t ∈ Set.Ioo 0 (2 * t_m), a t ^ 2 * deriv a t ^ 2 = a t * (1 - a t)) ∧
    ContDiffOn ℝ 2 a (Set.Ioo 0 (2 * t_m)) := by
  let P : ℝ → ℝ := fun u => u * (1 - u)
  have hP_cont : ContinuousOn P (Set.Icc 0 1) := (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  have hP_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < P x := fun x hx => mul_pos hx.1 (sub_pos.mpr hx.2)
  have hP_C1 : ContDiffOn ℝ 1 P (Set.Ioo 0 1) := (contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn
  have hP_1 : P 1 = 0 := by simp [P]
  have hP_deriv : ∀ u : ℝ, HasDerivAt P (1 - 2 * u) u := fun u => by
    have h1 : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 * (1 - u) + u * (0 - 1)) u :=
      (hasDerivAt_id u).fun_mul ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u))
    convert h1 using 1
    ring
  have hP_1_deriv : HasDerivAt P (-1) 1 := by
    convert hP_deriv 1 using 1; norm_num
  have hP_0_deriv : HasDerivWithinAt P 1 (Set.Ici 0) 0 := by
    convert (hP_deriv 0).hasDerivWithinAt using 1; norm_num
  have hP_deriv_cont : ContinuousWithinAt (deriv P) (Set.Iic 1) 1 := by
    have heq : deriv P = fun u => 1 - 2 * u := funext fun u => (hP_deriv u).deriv
    rw [heq]
    exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousWithinAt
  obtain ⟨t_m, a, ht_m, _, ha0, ham, ha2m, _, _, _, _, hode, hC2, _, _⟩ :=
    Analysis.exists_bang_to_crunch_solution_of_simple_zeros
      (P := P) (a_m := 1) (d_m := -1) zero_lt_one hP_cont hP_pos hP_C1 hP_1
      (by norm_num) hP_1_deriv hP_deriv_cont (Or.inr ⟨by simp [P], 1, zero_lt_one, hP_0_deriv⟩)
  exact ⟨t_m, ht_m, a, ha0, ham, ha2m, hode, hC2⟩

end WP10WholeHistories

section Issue17FurtherTargets

/-- Issue #17 instantiation: Schwarzschild circular equatorial orbit at `r₀ = 4, M = 1, α = 1, ω = 1/8`
satisfies the geodesic equation (`ω² r₀³ = (1/64)·64 = 1 = M α²`). -/
example (s : ℝ) :
    (schwarzschild 1).IsGeodesicAt (fun t => ![1 * t, 4, Real.pi / 2, (1 / 8 : ℝ) * t]) s := by
  rw [schwarzschild_circular_geodesic_iff 1 1 (1 / 8) 4 s (by norm_num) (by norm_num)]
  norm_num

/-- Issue #17 instantiation: FLRW comoving observer on `a(t) = exp(t), k = 0` is a geodesic. -/
example : ∃ x ∈ (flrw Real.exp 0 Real.contDiff_exp).domain,
    (flrw Real.exp 0 Real.contDiff_exp).IsGeodesicAt (fun t => ![t, x 1, x 2, x 3]) (x 0) := by
  obtain ⟨x, hx, _⟩ := flrw_exists_point_of_ne_zero (k := 0) Real.contDiff_exp (Real.exp_ne_zero 0)
  have hx' : (![x 0, x 1, x 2, x 3] : Fin 4 → ℝ) ∈ flrwDomain Real.exp 0 := by
    have hxeq : (![x 0, x 1, x 2, x 3] : Fin 4 → ℝ) = x := by funext i; fin_cases i <;> rfl
    rw [hxeq]
    exact hx
  exact ⟨x, hx, flrw_comoving_isGeodesic Real.contDiff_exp (x 1) (x 2) (x 3) (x 0) hx'⟩

/-- Issue #17 instantiation: 4D Schwarzschild–de Sitter with `M = 1, Λ = 1/100` has a valid
chart point at `r = 4, θ = π/2` satisfying `G + Λ g = 0` and `R = 4 Λ`. -/
example : ∃ x ∈ (schwarzschildDeSitter 1 (1 / 100)).domain,
    (schwarzschildDeSitter 1 (1 / 100)).scalarCurvature x = 4 * (1 / 100 : ℝ) ∧
    ∀ μ ν, (schwarzschildDeSitter 1 (1 / 100)).einstein μ ν x +
      (1 / 100 : ℝ) * (schwarzschildDeSitter 1 (1 / 100)).val x μ ν = 0 := by
  refine ⟨![0, 4, Real.pi / 2, 0], ?_, ?_, ?_⟩
  · simp [schwarzschildDeSitter, sdsDiag, staticSphericalDomain, sdsF, Real.sin_pi_div_two]
    norm_num
  · apply sds_scalarCurvature
    simp [sdsDomain, sdsF, Real.sin_pi_div_two]; norm_num
  · intro μ ν
    apply sds_einstein
    simp [sdsDomain, sdsF, Real.sin_pi_div_two]; norm_num

/-- Issue #17 instantiation: 4D Kerr spacetime with `M = 1, a = 1/2` has a valid chart point at
`r = 4` satisfying `Ric = 0` and `R = 0`. -/
example : ∃ x ∈ (kerrMetric 1 (1 / 2)).domain,
    x 1 = 4 ∧ (kerrMetric 1 (1 / 2)).scalarCurvature x = 0 ∧
    ∀ μ ν, (kerrMetric 1 (1 / 2)).ricci μ ν x = 0 := by
  have hr : |(1 : ℝ)| + Real.sqrt ((1 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) + 1 < 4 := by
    have hsq : Real.sqrt ((1 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    rw [abs_of_pos zero_lt_one]
    linarith
  obtain ⟨x, hx, hx1⟩ := kerr_exists_point 1 (1 / 2) 4 hr
  exact ⟨x, hx, hx1, kerr_scalarCurvature_zero 1 (1 / 2) hx,
    fun μ ν => kerr_ricci_zero 1 (1 / 2) hx μ ν⟩

/-- Issue #17 instantiation: dust (`ρ = 1, p = 0`) on 4D de Sitter spacetime satisfies DEC, WEC,
NEC, and 4D SEC via `deSitterCoframe`. -/
example (H : ℝ) (x : Fin 4 → ℝ) :
    (deSitter H).SatisfiesDEC ((deSitter H).perfectFluidStress (fun _ => 1) (fun _ => 0)
      (fun _ => Pi.single 0 1)) x ∧
    (deSitter H).SatisfiesSEC ((deSitter H).perfectFluidStress (fun _ => 1) (fun _ => 0)
      (fun _ => Pi.single 0 1)) x := by
  have hu : (deSitter H).IsUnitTimelike (fun _ => Pi.single 0 1) x := by
    simp [MetricField.IsUnitTimelike, deSitter, deSitterDiag, DiagonalMetric.toMetricField,
      Pi.single_apply]
  have hrcs := (deSitterCoframe H).reverseCauchySchwarz (Set.mem_univ x)
  constructor
  · exact (deSitter H).perfectFluid_dec (Set.mem_univ x) hu hrcs (by norm_num)
  · exact (deSitter H).perfectFluid_sec_4d (Set.mem_univ x) hu hrcs ⟨by norm_num, by norm_num⟩

end Issue17FurtherTargets

section V020Additions

/-- v0.2.0 instantiation: plus-polarized gravitational plane wave `H(u,x,y) = x^2 - y^2` is
vacuum (`G = 0`), has vanishing Kretschmann and Gauss–Bonnet invariants (`K = 0`, `𝒢 = 0`),
and is genuinely curved (`R¹₂₀₂ = -1 ≠ 0`). -/
example (p : Fin 4 → ℝ) :
    (∀ μ ν, (planeWave (fun _ => 1)).einstein μ ν p = 0) ∧
    (planeWave (fun _ => 1)).kretschmann p = 0 ∧
    (planeWave (fun _ => 1)).gaussBonnetDensity p = 0 ∧
    (planeWave (fun _ => 1)).riemann 1 2 0 2 p ≠ 0 :=
  ⟨fun μ ν => planeWave_einstein_zero contDiff_const μ ν p,
   planeWave_kretschmann_zero contDiff_const p,
   planeWave_gaussBonnetDensity_zero contDiff_const p,
   planeWave_riemann_nonzero contDiff_const one_ne_zero⟩

/-- v0.2.0 instantiation: `null_raychaudhuri_focusing_of_nec_4d` applies to a constant null
geodesic congruence `k = ![1, 1, 0, 0]` on 4D Minkowski spacetime (via `deSitterCoframe 0`). -/
example (x : Fin 4 → ℝ) :
    ∑ μ : Fin 4, (![1, 1, 0, 0] : Fin 4 → ℝ) μ *
        partialDeriv μ ((deSitter 0).nullExpansion (fun _ => ![1, 1, 0, 0])) x ≤
      -((deSitter 0).nullExpansion (fun _ => ![1, 1, 0, 0]) x) ^ 2 / 2 := by
  have hsmooth : (deSitter 0).IsSmooth 2 := deSitter_isSmooth 0 2
  have hk_smooth : ∀ μ, ContDiffOn ℝ 2 (fun _ : Fin 4 → ℝ => (![1, 1, 0, 0] : Fin 4 → ℝ) μ)
      (deSitter 0).domain := fun _ => contDiffOn_const
  have hk_null : ∀ y ∈ (deSitter 0).domain, (deSitter 0).IsNull y (![1, 1, 0, 0]) := by
    intro y _
    simp [MetricField.IsNull, MetricField.inner, deSitter, deSitterDiag,
      DiagonalMetric.toMetricField, Fin.sum_univ_four]
  have hchr : ∀ y : Fin 4 → ℝ, ∀ ρ μ ν : Fin 4, (deSitter 0).christoffel ρ μ ν y = 0 := by
    intro y ρ μ ν
    have hpd : ∀ σ α β, partialDeriv σ (fun z => (deSitter 0).val z α β) y = 0 := by
      intro σ α β
      have hfun : (fun z : Fin 4 → ℝ => (deSitter 0).val z α β) =
          fun _ => (if α = β then (if α = 0 then (-1 : ℝ) else 1) else 0) := by
        funext z
        simp [deSitter, deSitterDiag, DiagonalMetric.toMetricField, Matrix.diagonal_apply]
      rw [hfun]
      exact partialDeriv_const _ _ _
    simp [MetricField.christoffel, MetricField.christoffelLower, hpd]
  have hcov : ∀ y : Fin 4 → ℝ, ∀ α β : Fin 4,
      (deSitter 0).covDerivVector (fun _ => ![1, 1, 0, 0]) α β y = 0 := by
    intro y α β
    simp [MetricField.covDerivVector, partialDeriv_const, hchr]
  refine (deSitter 0).null_raychaudhuri_focusing_of_nec_4d (deSitterCoframe 0)
    (T := fun _ _ _ => 0) (Λ := 0) (κ := 1) (Set.mem_univ x) hsmooth hk_smooth hk_null
    (by intro h0; have := congrFun h0 0; norm_num at this)
    (by intro y _ μ; simp [hcov])
    (by intro α β; simp [hcov])
    (by intro μ ν; have he := deSitter_einstein 0 μ ν x; norm_num at he; linarith)
    (by intro v _; simp [MetricField.contract02])

end V020Additions

section V030Additions

/-- v0.3.0 instantiation: concrete 4D Lorentzian ADM metric with non-zero shift
`N = 2`, `shift = ![1, 0, 0]`, `h = I₃` has shift-independent volume density `√|det g| = 2`. -/
noncomputable def shiftedMinkowskiADM : ADMMetric 3 (-1) where
  hs := by norm_num
  domain := Set.univ
  isOpen_domain := isOpen_univ
  N := fun _ => 2
  N_pos := fun _ _ => by norm_num
  shift := fun _ => ![1, 0, 0]
  h := fun _ => 1
  h_symm := fun _ _ => Matrix.isSymm_one
  h_det_ne_zero := fun _ _ => by simp

example (x : Fin 4 → ℝ) : shiftedMinkowskiADM.toMetricField.volDensity x = 2 := by
  rw [shiftedMinkowskiADM.adm_volDensity (Set.mem_univ x)]
  simp [shiftedMinkowskiADM]

/-- v0.3.0 instantiation: concrete `ChartTransition` between `deSitter H` and its pullback under
`Φ x = 2 • x` preserves both `kretschmann` and `gaussBonnetDensity` (`= 24 H⁴`). -/
example (H : ℝ) (x : Fin 4 → ℝ) :
    have hJ : ∀ y ∈ (Set.univ : Set (Fin 4 → ℝ)),
        (jacobian (fun z : Fin 4 → ℝ => (2 : ℝ) • z) y).det ≠ 0 := by
      intro y _
      have hmat : jacobian (fun z : Fin 4 → ℝ => (2 : ℝ) • z) y =
          Matrix.diagonal (fun _ : Fin 4 => (2 : ℝ)) := by
        ext α μ
        unfold jacobian
        have hd : HasDerivAt (fun s : ℝ => (2 : ℝ) * s) 2 (y α) := by
          simpa using (hasDerivAt_id (y α)).const_mul (2 : ℝ)
        rw [Matrix.diagonal_apply]
        simpa [Pi.smul_apply, smul_eq_mul] using
          partialDeriv_comp_coord (φ := fun s : ℝ => (2 : ℝ) * s) μ α hd.differentiableAt
      rw [hmat, Matrix.det_diagonal, Fin.prod_univ_four]
      norm_num
    let g₁ := (deSitter H).pullback (fun z : Fin 4 → ℝ => (2 : ℝ) • z) Set.univ isOpen_univ
      (fun _ _ => Set.mem_univ _) hJ
    g₁.kretschmann x = 24 * H ^ 4 ∧ g₁.gaussBonnetDensity x = 24 * H ^ 4 := by
  intro hJ g₁
  let τ : ChartTransition g₁ (deSitter H) :=
    { toFun := fun z => (2 : ℝ) • z
      overlap := Set.univ
      isOpen_overlap := isOpen_univ
      subset_domain := fun _ _ => Set.mem_univ _
      mapsTo := fun _ _ => Set.mem_univ _
      smooth := (contDiff_id.const_smul (2 : ℝ)).contDiffOn
      det_ne_zero := hJ
      isometry := fun _ _ => rfl }
  exact ⟨by rw [τ.kretschmann_eq (Set.mem_univ x) (deSitter_isSmooth H 2), deSitter_kretschmann],
         by rw [τ.gaussBonnetDensity_eq (Set.mem_univ x) (deSitter_isSmooth H 2),
                deSitter_gaussBonnetDensity_eq]⟩

/-- v0.3.0 instantiation: `riccati_no_extension_past_caustic` gives the sharp bound `T < 3`
for `θ(t) = -1 / (1 - t / 3)` on `[0, T]` (`d = 3, θ₀ = -1`). -/
example {T : ℝ} (hT : 0 ≤ T) (hT3 : T < 3) :
    T < -(3 : ℝ) / (-1 : ℝ) := by
  let θ : ℝ → ℝ := fun t => -1 / (1 - t / 3)
  have hdiff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ θ t := by
    intro t ht
    have hne : 1 - t / 3 ≠ 0 := by linarith [ht.2]
    exact (differentiableAt_const (-1 : ℝ)).div
      ((differentiableAt_const (1 : ℝ)).sub (differentiableAt_id.div_const 3)) hne
  have hle : ∀ t ∈ Set.Icc 0 T, deriv θ t ≤ -(θ t) ^ 2 / 3 := by
    intro t ht
    have hne : 1 - t / 3 ≠ 0 := by linarith [ht.2]
    have hd : HasDerivAt θ (-1 / (3 * (1 - t / 3) ^ 2)) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s / 3) (0 - 1 / 3) t :=
        (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const 3)
      have h2 := (hasDerivAt_const t (-1 : ℝ)).div h1 hne
      convert h2 using 1
      field_simp [hne]; ring
    rw [hd.deriv]
    simp only [θ]
    field_simp [hne]
    linarith
  have h0 : θ 0 = -1 := by simp [θ]
  have hres := riccati_no_extension_past_caustic (d := 3) (T := T) (θ := θ)
    (by norm_num) hT hdiff (by rw [h0]; norm_num) hle
  rwa [h0] at hres

end V030Additions

/-! ### v0.4.0 Additions: Schwarzschild Interior Trapped Null Pair & Shifted ADM Constraints -/

section V040Additions

/-- v0.4.0 instantiation: concrete point `(0, 1, π/2, 0)` inside the Schwarzschild interior
`0 < r < 2M` for `M = 1` lies in the open interior region carrying the trapped null pair (not a
closed trapped surface), with both radial null expansions equal to `-2`. -/
example :
    let x : Fin 4 → ℝ := ![0, 1, Real.pi / 2, 0]
    x ∈ schwarzschildInterior 1 ∧
      (schwarzschild 1).nullExpansion (schwarzschildNullPlus 1) x = -2 ∧
      (schwarzschild 1).nullExpansion (schwarzschildNullMinus 1) x = -2 := by
  intro x
  have hx : x ∈ schwarzschildInterior 1 := by
    refine ⟨?_, ?_, ?_⟩
    · show (0 : ℝ) < 1; norm_num
    · show (1 : ℝ) < 2 * 1; norm_num
    · show Real.sin (Real.pi / 2) ≠ 0; simp
  have hxdom : x ∈ schwarzschildDomain 1 := by
    refine ⟨?_, ?_, ?_⟩
    · show (0 : ℝ) < 1; norm_num
    · show (1 : ℝ) - 2 * 1 / 1 ≠ 0; norm_num
    · show Real.sin (Real.pi / 2) ≠ 0; simp
  refine ⟨hx, ?_, ?_⟩
  · rw [schwarzschildNullPlus_expansion 1 hxdom]; show -2 / (1 : ℝ) = -2; norm_num
  · rw [schwarzschildNullMinus_expansion 1 hxdom]; show -2 / (1 : ℝ) = -2; norm_num

/-- v0.4.0 instantiation: `schwarzschild_interior_trapped_null_pair` is inhabited for `M = 1`. -/
example :
    (schwarzschild 1).IsTrappedNullPair (schwarzschildInterior 1)
      (schwarzschildNullPlus 1) (schwarzschildNullMinus 1) :=
  (schwarzschild_interior_trapped_null_pair 1).1

/-- Kerr rotation specification witness: from the Carter coframe, `g_{tφ} = -2 M a r sin²θ / Σ`
evaluates to `-48 / 257` at `M = 1, a = 1/2, r = 4, θ = π/3`. -/
example :
    (kerrMetric 1 (1 / 2)).val ![0, 4, Real.pi / 3, 0] 0 3 = -48 / 257 := by
  have hx : (![0, 4, Real.pi / 3, 0] : Fin 4 → ℝ) ∈ kerrDomain 1 (1 / 2) := by
    refine ⟨?_, ?_, ?_⟩
    · show 0 < (4 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 * Real.cos (Real.pi / 3) ^ 2
      rw [Real.cos_pi_div_three]; norm_num
    · show 0 < (4 : ℝ) ^ 2 - 2 * 1 * 4 + (1 / 2 : ℝ) ^ 2; norm_num
    · show Real.sin (Real.pi / 3) ≠ 0
      rw [Real.sin_pi_div_three]; positivity
  rw [kerrMetric_val_03 1 (1 / 2) hx]
  show -2 * 1 * (1 / 2 : ℝ) * 4 * Real.sin (Real.pi / 3) ^ 2 /
      ((4 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 * Real.cos (Real.pi / 3) ^ 2) = -48 / 257
  rw [Real.sin_pi_div_three, Real.cos_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

end V040Additions

end PseudoRiemannian.Test

/- Check both routes at the advertised type. In particular no auxiliary
existence proof or additional causal or geometric input may be supplied. -/
namespace PseudoRiemannian.Test.ClassicalPenrose

open PseudoRiemannian.Penrose
open PseudoRiemannian.Penrose.C4Metric

open Set
open scoped Manifold ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "Iₘ" => 𝓘(ℝ, V)
local notation "Iₛ" => 𝓘(ℝ, B)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold Iₘ ∞ M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace B S] [IsManifold Iₛ 3 S]
  (g : C4Metric M) (hg : LorentzSignature g.form) (W : g.TimeOrientation)
  (embed : S → M) (he : Topology.IsEmbedding embed) (hr : ContMDiff Iₛ Iₘ 3 embed)
  (hpos : g.Spacelike embed)

variable [T2Space M] [SecondCountableTopology M] [PreconnectedSpace M]
  [Nonempty S] [CompactSpace S] {C : Set M} [NoncompactSpace C]
  (hC : g.TimelikeCauchy W C)
  (hn : g.NullRicciConvergence)
  (htrap : ∀ s, let H := g.embeddedMeanCurvature hg W embed he hr hpos s
                g.form (embed s) H H < 0 ∧ 0 < g.form (embed s) H (W.field (embed s)))

include hC hn htrap

example : g.TangentNullIncompleteness hg W embed he hr hpos :=
  g.penrose_direct hg W embed he hr hpos hC hn htrap

example : g.TangentNullIncompleteness hg W embed he hr hpos :=
  g.penrose_optical hg W embed he hr hpos hC hn htrap

omit htrap in
example (hθ : g.NegativeNormalizedExpansions hg W embed he hr hpos) :
    ¬ g.FutureNullComplete W :=
  g.penrose_not_complete_direct W hg embed he hr hpos hC hn hθ

omit htrap in
example (hθ : g.NegativeNormalizedExpansions hg W embed he hr hpos) :
    ¬ g.FutureNullComplete W :=
  g.penrose_not_complete_optical W hg embed he hr hpos hC hn hθ

end PseudoRiemannian.Test.ClassicalPenrose
