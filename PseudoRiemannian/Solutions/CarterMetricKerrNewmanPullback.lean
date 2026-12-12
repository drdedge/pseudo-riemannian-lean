import PseudoRiemannian.Solutions.CarterMetricKerrPullback
import PseudoRiemannian.Solutions.KerrNewmanMetric

/-!
# The canonical Kerr–Newman metric pulls back to Programme E's Boyer–Lindquist `knMetric`

The same coordinate change as for Kerr, `Φ(t, r, θ, φ) = (t - a φ, r, a cos θ, φ / a)`
(`kerrToCarter`, `a ≠ 0`), maps the Boyer–Lindquist Kerr–Newman domain `knDomain M a Q` into the
canonical chart of `carterKerrNewmanMetric M a Q` (structure functions
`X = r² - 2 M r + a² + Q²`, `Y = a² - y²`).

## Main results

* `CarterKN.knMetric_val_eq_knGT`: Programme E's `knMetric M a Q` is the `(r, cos θ)` table `knGT` on its
  domain (a local helper; E's API gives the five non-zero components separately).
* `carterKerrNewmanPullback_val`: `Φ^* (carterKerrNewmanMetric M a Q) = knMetric M a Q` on
  `knDomain M a Q`.
* `pullback_carterKilling_kn_eq`: Carter's canonical tensor pulls back to
  `knCarterTensor M a Q`, `K = r² g + Δ w ⊗ w - (Σ²/Δ) dr ⊗ dr`, `w = dt - a sin²θ dφ`,
  `Δ = r² - 2 M r + a² + Q²`.
* `pullback_carterXi_kn_eq`: `ξ = g(·, ∂_τ)` pulls back to `g(·, ∂_t)`. The principal tensor and
  the Killing–Yano form do not depend on `X, Y`, so their pullbacks are the Kerr ones
  (`pullback_carterPrincipal_eq`, `pullback_carterKY_eq`).
* `knGT_charge_zero`, `knCarterTensor_charge_zero`: at `Q = 0` the tables are the Kerr tables
  `CarterKerr.gT`, `kerrCarterTensor` (everywhere).
-/

namespace PseudoRiemannian

open CarterKerr

/-! ## Boyer–Lindquist tables for Kerr–Newman in `(r, c = cos θ)` -/

/-- Kerr–Newman metric components in Boyer–Lindquist coordinates as a table in `(r, cos θ)`. -/
noncomputable def CarterKN.knGT (M a Q r c : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => -(1 - (2 * M * r - Q ^ 2) / (r ^ 2 + a ^ 2 * c ^ 2))
  | 0, 3 => -a * (2 * M * r - Q ^ 2) * (1 - c ^ 2) / (r ^ 2 + a ^ 2 * c ^ 2)
  | 3, 0 => -a * (2 * M * r - Q ^ 2) * (1 - c ^ 2) / (r ^ 2 + a ^ 2 * c ^ 2)
  | 1, 1 => (r ^ 2 + a ^ 2 * c ^ 2) / (r ^ 2 - 2 * M * r + a ^ 2 + Q ^ 2)
  | 2, 2 => r ^ 2 + a ^ 2 * c ^ 2
  | 3, 3 => ((r ^ 2 + a ^ 2) ^ 2 - (r ^ 2 - 2 * M * r + a ^ 2 + Q ^ 2) * a ^ 2 * (1 - c ^ 2)) *
      (1 - c ^ 2) / (r ^ 2 + a ^ 2 * c ^ 2)
  | _, _ => 0

/-- The part `Δ w ⊗ w - (Σ² / Δ) dr ⊗ dr` of the Kerr–Newman Carter tensor. -/
noncomputable def CarterKN.knXT (M a Q r c : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => r ^ 2 - 2 * M * r + a ^ 2 + Q ^ 2
  | 0, 3 => -(r ^ 2 - 2 * M * r + a ^ 2 + Q ^ 2) * a * (1 - c ^ 2)
  | 3, 0 => -(r ^ 2 - 2 * M * r + a ^ 2 + Q ^ 2) * a * (1 - c ^ 2)
  | 1, 1 => -(r ^ 2 + a ^ 2 * c ^ 2) ^ 2 / (r ^ 2 - 2 * M * r + a ^ 2 + Q ^ 2)
  | 3, 3 => (r ^ 2 - 2 * M * r + a ^ 2 + Q ^ 2) * a ^ 2 * (1 - c ^ 2) ^ 2
  | _, _ => 0

/-- Kerr–Newman Carter tensor table `K = r² g + Δ w ⊗ w - (Σ²/Δ) dr ⊗ dr`. -/
noncomputable def CarterKN.knKT (M a Q r c : ℝ) (i j : Fin 4) : ℝ :=
  r ^ 2 * knGT M a Q r c i j + knXT M a Q r c i j

open CarterKN

/-- **Carter's Killing tensor of Kerr–Newman** in Boyer–Lindquist coordinates (lower indices). -/
noncomputable def knCarterTensor (M a Q : ℝ) (y : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  knKT M a Q (y 1) (Real.cos (y 2)) i j

/-- At `Q = 0` the Kerr–Newman metric table is the Kerr table. -/
theorem CarterKN.knGT_charge_zero (M a r c : ℝ) (i j : Fin 4) : knGT M a 0 r c i j = gT M a r c i j := by
  fin_cases i <;> fin_cases j <;> simp [knGT, gT] <;> ring

/-- At `Q = 0` the Kerr–Newman Carter tensor is Kerr's (`kerrCarterTensor`), everywhere. -/
theorem knCarterTensor_charge_zero (M a : ℝ) : knCarterTensor M a 0 = kerrCarterTensor M a := by
  funext y i j
  unfold knCarterTensor kerrCarterTensor knKT kT
  rw [knGT_charge_zero]
  congr 1
  fin_cases i <;> fin_cases j <;> simp [knXT, xT]

/-! ## Programme E's metric as a table -/

variable {M a Q : ℝ}

/-- On `knDomain`, Programme E's `knMetric` is the table `knGT` (local helper: E's API provides
the five non-zero components; the zero components are read off the coframe). -/
theorem CarterKN.knMetric_val_eq_knGT {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) (i j : Fin 4) :
    (knMetric M a Q).val x i j = knGT M a Q (x 1) (Real.cos (x 2)) i j := by
  have hs : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := Real.sin_sq (x 2)
  have hsym : (knMetric M a Q).val x 3 0 = (knMetric M a Q).val x 0 3 :=
    ((knMetric M a Q).symm x hx).apply 0 3
  fin_cases i <;> fin_cases j
  · show (knMetric M a Q).val x 0 0 = knGT M a Q (x 1) (Real.cos (x 2)) 0 0
    rw [knMetric_val_00 M a Q hx]; simp [knGT, kerrSigma]
  · simp [knMetric, Fin.sum_univ_four, knCoframeMatrix, knGT]
  · simp [knMetric, Fin.sum_univ_four, knCoframeMatrix, knGT]
  · show (knMetric M a Q).val x 0 3 = knGT M a Q (x 1) (Real.cos (x 2)) 0 3
    rw [knMetric_val_03 M a Q hx]; simp [knGT, kerrSigma, hs]
  · simp [knMetric, Fin.sum_univ_four, knCoframeMatrix, knGT]
  · show (knMetric M a Q).val x 1 1 = knGT M a Q (x 1) (Real.cos (x 2)) 1 1
    rw [knMetric_val_11 M a Q hx]; simp [knGT, kerrSigma, knDelta]
  · simp [knMetric, Fin.sum_univ_four, knCoframeMatrix, knGT]
  · simp [knMetric, Fin.sum_univ_four, knCoframeMatrix, knGT]
  · simp [knMetric, Fin.sum_univ_four, knCoframeMatrix, knGT]
  · simp [knMetric, Fin.sum_univ_four, knCoframeMatrix, knGT]
  · show (knMetric M a Q).val x 2 2 = knGT M a Q (x 1) (Real.cos (x 2)) 2 2
    rw [knMetric_val_22 M a Q hx]; simp [knGT, kerrSigma]
  · simp [knMetric, Fin.sum_univ_four, knCoframeMatrix, knGT]
  · show (knMetric M a Q).val x 3 0 = knGT M a Q (x 1) (Real.cos (x 2)) 3 0
    rw [hsym, knMetric_val_03 M a Q hx]; simp [knGT, kerrSigma, hs]
  · simp [knMetric, Fin.sum_univ_four, knCoframeMatrix, knGT]
  · simp [knMetric, Fin.sum_univ_four, knCoframeMatrix, knGT]
  · show (knMetric M a Q).val x 3 3 = knGT M a Q (x 1) (Real.cos (x 2)) 3 3
    rw [knMetric_val_33 M a Q hx]; simp [knGT, kerrSigma, knDelta, hs]

/-! ## The coordinate change on the Kerr–Newman domain -/

/-- `Φ` maps the Boyer–Lindquist Kerr–Newman domain into the canonical chart. -/
theorem kerrToCarter_mem_kn (ha : a ≠ 0) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    kerrToCarter a x ∈ (carterKerrNewmanMetric M a Q).domain := by
  show carterKerrNewmanX M a Q (x 1) ≠ 0 ∧ carterKerrY a (a * Real.cos (x 2)) ≠ 0 ∧
    x 1 ^ 2 + (a * Real.cos (x 2)) ^ 2 ≠ 0
  refine ⟨?_, ?_, ?_⟩
  · have h := hx.2.1
    unfold knDelta at h
    unfold carterKerrNewmanX
    exact h.ne'
  · rw [carterKerrY_cos]
    exact mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hx.2.2)
  · have h := hx.1
    unfold kerrSigma at h
    rw [mul_pow]
    exact h.ne'

/-- `Set.MapsTo` form of `kerrToCarter_mem_kn`. -/
theorem mapsTo_kerrToCarter_kn (ha : a ≠ 0) :
    Set.MapsTo (kerrToCarter a) (knDomain M a Q) (carterKerrNewmanMetric M a Q).domain :=
  fun _ hx => kerrToCarter_mem_kn ha hx

/-- The Jacobian of `Φ` is invertible on the Kerr–Newman domain. -/
theorem jacobian_kerrToCarter_det_ne_zero_kn (ha : a ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ knDomain M a Q) : (jacobian (kerrToCarter a) x).det ≠ 0 := by
  rw [jacobian_kerrToCarter, det_kerrToCarterJ ha]
  exact neg_ne_zero.mpr hx.2.2

/-- **The pullback of the canonical Kerr–Newman metric** on `knDomain M a Q`. -/
noncomputable def carterKerrNewmanPullback (M a Q : ℝ) (ha : a ≠ 0) : MetricField 4 :=
  (carterKerrNewmanMetric M a Q).pullback (kerrToCarter a) (knDomain M a Q)
    (isOpen_knDomain M a Q) (mapsTo_kerrToCarter_kn ha)
    (fun _ hx => jacobian_kerrToCarter_det_ne_zero_kn ha hx)

/-! ## Algebraic pullbacks -/

/-- **Metric.** `Jᵀ g_can J = g_BL` for Kerr–Newman. -/
theorem pbAlg_carterG_kn {M a Q r c s Xv Yv : ℝ} (ha : a ≠ 0) (hc : 1 - c ^ 2 ≠ 0)
    (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0) (hs : s ^ 2 = 1 - c ^ 2)
    (hX : Xv = r ^ 2 - 2 * M * r + a ^ 2 + Q ^ 2)
    (hY : Yv = a ^ 2 * (1 - c ^ 2)) (i j : Fin 4) :
    pbAlg (kerrToCarterJ a s) (carterG r (a * c) Xv Yv) i j = knGT M a Q r c i j := by
  subst hX hY
  fin_cases i <;> fin_cases j <;>
    simp [pbAlg, Fin.sum_univ_four, kerrToCarterJ, carterG, knGT, mul_pow] <;>
    field_simp <;> (try rw [hs]) <;> ring

/-- **Carter's tensor.** `Jᵀ K_can J = K_BL` for Kerr–Newman. -/
theorem pbAlg_carterK_kn {M a Q r c s Xv Yv : ℝ} (ha : a ≠ 0) (hc : 1 - c ^ 2 ≠ 0)
    (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0) (hs : s ^ 2 = 1 - c ^ 2)
    (hX : Xv = r ^ 2 - 2 * M * r + a ^ 2 + Q ^ 2)
    (hY : Yv = a ^ 2 * (1 - c ^ 2)) (i j : Fin 4) :
    pbAlg (kerrToCarterJ a s) (carterK r (a * c) Xv Yv) i j = knKT M a Q r c i j := by
  subst hX hY
  fin_cases i <;> fin_cases j <;>
    simp [pbAlg, Fin.sum_univ_four, kerrToCarterJ, carterK, knKT, knGT, knXT, mul_pow] <;>
    field_simp <;> (try rw [hs]) <;> ring

private theorem sigma_ne_kn {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    x 1 ^ 2 + a ^ 2 * Real.cos (x 2) ^ 2 ≠ 0 :=
  hx.1.ne'

/-! ## The pullback metric is Programme E's Kerr–Newman metric -/

/-- **`Φ^* (carterKerrNewmanMetric M a Q) = knMetric M a Q`** on the Boyer–Lindquist domain. -/
theorem carterKerrNewmanPullback_val (ha : a ≠ 0) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    (carterKerrNewmanPullback M a Q ha).val x = (knMetric M a Q).val x := by
  ext i j
  rw [carterKerrNewmanPullback, MetricField.pullback_val, knMetric_val_eq_knGT hx,
    jacobian_kerrToCarter]
  exact pbAlg_carterG_kn ha (by rw [← Real.sin_sq]; exact pow_ne_zero 2 hx.2.2) (sigma_ne_kn hx) (Real.sin_sq (x 2)) rfl
    (by rw [kerrToCarter_two, carterKerrY_cos, Real.sin_sq]) i j

/-- The pulled-back Carter tensor is `knCarterTensor` on the Kerr–Newman domain. -/
theorem pullback_carterKilling_kn_eq (ha : a ≠ 0) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q)
    (i j : Fin 4) :
    ∑ α : Fin 4, ∑ β : Fin 4, jacobian (kerrToCarter a) x α i * jacobian (kerrToCarter a) x β j *
      carterKilling (carterKerrNewmanX M a Q) (carterKerrY a) (kerrToCarter a x) α β =
      knCarterTensor M a Q x i j := by
  rw [jacobian_kerrToCarter]
  exact pbAlg_carterK_kn ha (by rw [← Real.sin_sq]; exact pow_ne_zero 2 hx.2.2) (sigma_ne_kn hx) (Real.sin_sq (x 2)) rfl
    (by rw [kerrToCarter_two, carterKerrY_cos, Real.sin_sq]) i j

/-- The pulled-back witness `ξ = g_can(·, ∂_τ)` is `g_BL(·, ∂_t)` on the Kerr–Newman domain. -/
theorem pullback_carterXi_kn_eq (ha : a ≠ 0) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q)
    (μ : Fin 4) :
    ∑ α : Fin 4, jacobian (kerrToCarter a) x α μ *
      (carterKerrNewmanMetric M a Q).val (kerrToCarter a x) α 0 = (knMetric M a Q).val x μ 0 := by
  rw [← carterKerrNewmanPullback_val ha hx, carterKerrNewmanPullback, MetricField.pullback_val,
    jacobian_kerrToCarter]
  exact pbAlg_xi a _ _ μ

end PseudoRiemannian
