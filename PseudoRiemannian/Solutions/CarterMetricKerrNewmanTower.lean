import PseudoRiemannian.Solutions.CarterMetricKerrNewmanPullback
import PseudoRiemannian.Solutions.CarterMetricKerrTower

/-!
# Hidden symmetries and the Carter constant on Programme E's Kerr–Newman metric

Transport of the off-shell canonical tower (`CarterMetricHiddenSymmetry.lean`, instance
`carterKerrNewmanMetric`) to the Boyer–Lindquist Kerr–Newman metric `knMetric M a Q` of
`Solutions/KerrNewmanMetric.lean` (Programme E, proved there to solve Einstein–Maxwell with the
potential `knPotential`), through `Φ(t, r, θ, φ) = (t - a φ, r, a cos θ, φ / a)` (`a ≠ 0`).

## Main results (every point of `knDomain M a Q`, `a ≠ 0`)

* `kn_isKillingTensorAt_carter`: Carter's tensor `knCarterTensor M a Q` is a Killing tensor of
  `knMetric M a Q`.
* `kn_carterConstant_const`: along every `C²` affinely parametrised geodesic of `knMetric M a Q`
  on a convex parameter set, `K_{ab} γ'^a γ'^b` is constant. The charged-particle (Lorentz-force)
  version is `kn_carterConstant_const_charged` in `CarterMetricKerrNewmanCharged.lean`.
* Scope: every result here needs `a ≠ 0` (`Φ` contains `φ/a`), so Reissner–Nordström is not
  covered, although the statements are true there; the chart is `knDomain` (`Σ > 0`, `Δ > 0`,
  `sin θ ≠ 0`: exterior and `r < r₋`, not the band between the horizons, not the axis).
* `kn_isClosedCKYAt_principal`: the Boyer–Lindquist 2-form `kerrPrincipalBL a` (the same 2-form as
  for Kerr: `h` does not depend on `M, Q`) is a closed conformal Killing–Yano form of `knMetric`
  with `ξ = g(·, ∂_t)` (the principal tensor; its non-degeneracy is not stated here).
* `kn_isKillingYanoAt`: `kerrKYBL a` is Killing–Yano for `knMetric`;
  `knCarterTensor_eq_kySquare`: `K = f g⁻¹ fᵀ`; `kn_isKillingTensorAt_carter_of_killingYano`:
  a second proof of the Killing property from the Killing–Yano square.
* `kerr_carterConstant_const_of_kn`: consistency check at `Q = 0` (`knMetric_charge_zero`,
  `knCarterTensor_charge_zero`): recovers the `a ≠ 0` case of Kerr's `kerr_carterConstant_const`
  (which itself needs no `a ≠ 0`).
-/

namespace PseudoRiemannian

open MetricField CarterKN

variable {M a Q : ℝ}

private theorem differentiableAt_carterPrincipal' (x : Fin 4 → ℝ) (α β : Fin 4) :
    DifferentiableAt ℝ (fun z => carterPrincipal z α β) x := by
  unfold carterPrincipal
  fin_cases α <;> fin_cases β <;> simp [carterH] <;> fun_prop

private theorem differentiableAt_carterKY' (x : Fin 4 → ℝ) (α β : Fin 4) :
    DifferentiableAt ℝ (fun z => carterKY z α β) x := by
  unfold carterKY
  fin_cases α <;> fin_cases β <;> simp [carterF] <;> fun_prop

private theorem differentiableAt_kerrKYBL' (a : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    DifferentiableAt ℝ (fun z => kerrKYBL a z i j) x := by
  unfold kerrKYBL
  fin_cases i <;> fin_cases j <;> simp [fBL] <;> fun_prop

private theorem carterKerrNewmanMetric_isSmooth_one (M a Q : ℝ) :
    (carterKerrNewmanMetric M a Q).IsSmooth 1 :=
  carterMetric_isSmooth_one (contDiff_carterKerrNewmanX M a Q) (contDiff_carterKerrY a)

/-- Programme E's Kerr–Newman metric is `C¹` on its domain (from `knCoframe_isSmooth`). -/
theorem CarterKN.knMetric_isSmooth_one (M a Q : ℝ) : (knMetric M a Q).IsSmooth 1 :=
  (knCoframe M a Q).metric_isSmooth ((knCoframe_isSmooth M a Q).of_le (by norm_num))

/-- The Kerr–Newman Carter tensor is differentiable on `knDomain`. -/
theorem differentiableAt_knCarterTensor {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q)
    (i j : Fin 4) : DifferentiableAt ℝ (fun y => knCarterTensor M a Q y i j) x := by
  have hS : x 1 ^ 2 + a ^ 2 * Real.cos (x 2) ^ 2 ≠ 0 := hx.1.ne'
  have hD : x 1 ^ 2 - 2 * M * x 1 + a ^ 2 + Q ^ 2 ≠ 0 := hx.2.1.ne'
  unfold knCarterTensor knKT
  fin_cases i <;> fin_cases j <;>
    simp only [knGT, knXT, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    fun_prop (disch := assumption)

/-- **Carter's tensor is a Killing tensor of the Boyer–Lindquist Kerr–Newman metric**
`knMetric M a Q`, transported from the off-shell canonical tower. -/
theorem kn_isKillingTensorAt_carter (ha : a ≠ 0) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    (knMetric M a Q).IsKillingTensorAt (knCarterTensor M a Q) x := by
  have hcan : (carterKerrNewmanMetric M a Q).IsKillingTensorAt
      (carterKilling (carterKerrNewmanX M a Q) (carterKerrY a)) (kerrToCarter a x) :=
    carterMetric_isKillingTensorAt (contDiff_carterKerrNewmanX M a Q) (contDiff_carterKerrY a)
      (kerrToCarter_mem_kn ha hx)
  have hpb := hcan.pullback (knDomain M a Q) (isOpen_knDomain M a Q) (mapsTo_kerrToCarter_kn ha)
    (fun _ hy => jacobian_kerrToCarter_det_ne_zero_kn ha hy)
    hx (carterKerrNewmanMetric_isSmooth_one M a Q) (contDiff_kerrToCarter a).contDiffOn
    (differentiableAt_carterKilling (contDiff_carterKerrNewmanX M a Q) (contDiff_carterKerrY a)
      (kerrToCarter_mem_kn ha hx))
  have hK := hpb.of_eqOn (g₁ := knMetric M a Q) (isOpen_knDomain M a Q) hx
    (fun y hy => (carterKerrNewmanPullback_val ha hy).symm)
  have hT : ∀ y ∈ knDomain M a Q,
      pullbackTensor02 (kerrToCarter a)
          (carterKilling (carterKerrNewmanX M a Q) (carterKerrY a)) y =
        knCarterTensor M a Q y := by
    intro y hy
    funext i j
    exact pullback_carterKilling_kn_eq ha hy i j
  intro p q r
  have e := fun l μ ν => (knMetric M a Q).covDerivTensor02_congr_of_eqOn
    (isOpen_knDomain M a Q) hx hT l μ ν
  rw [← e, ← e, ← e]
  exact hK p q r

/-- **Conservation of the Carter constant along Kerr–Newman geodesics.** Along every geodesic
`γ` of `knMetric M a Q` (`a ≠ 0`) on a convex parameter set `I`, with `C²` coordinate components,
`K_{ab} γ'^a γ'^b` is constant. For charged particles see `kn_carterConstant_const_charged`. -/
theorem kn_carterConstant_const (ha : a ≠ 0) {γ : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hγ : ∀ s ∈ I, ∀ μ : Fin 4, ContDiffAt ℝ 2 (fun t => γ t μ) s)
    (hgeo : (knMetric M a Q).IsGeodesic γ I) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    MetricField.killingTensorInner (knCarterTensor M a Q) γ s₁ =
      MetricField.killingTensorInner (knCarterTensor M a Q) γ s₂ :=
  (knMetric M a Q).killingTensorInner_const hI
    (fun s hs => differentiableAt_knCarterTensor (hgeo s hs).1) hγ
    (fun s hs => kn_isKillingTensorAt_carter ha (hgeo s hs).1) hgeo hs₁ hs₂

/-- **Principal tensor of Kerr–Newman** (closed CKY equation; non-degeneracy not stated).
`kerrPrincipalBL a` is a closed conformal Killing–Yano 2-form of `knMetric M a Q`, with
`ξ = g(·, ∂_t)`. -/
theorem kn_isClosedCKYAt_principal (ha : a ≠ 0) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    (knMetric M a Q).IsClosedCKYAt (kerrPrincipalBL a)
      (fun z b => (knMetric M a Q).val z b 0) x := by
  have hcan : (carterKerrNewmanMetric M a Q).IsClosedCKYAt carterPrincipal
      (fun z b => (carterKerrNewmanMetric M a Q).val z b 0) (kerrToCarter a x) :=
    carterMetric_isClosedCKYAt_principal (contDiff_carterKerrNewmanX M a Q)
      (contDiff_carterKerrY a) (kerrToCarter_mem_kn ha hx)
  have hpb := hcan.pullback (knDomain M a Q) (isOpen_knDomain M a Q) (mapsTo_kerrToCarter_kn ha)
    (fun _ hy => jacobian_kerrToCarter_det_ne_zero_kn ha hy) hx
    (carterKerrNewmanMetric_isSmooth_one M a Q) (contDiff_kerrToCarter a).contDiffOn
    (differentiableAt_carterPrincipal' _)
  have hK := hpb.of_eqOn (g₁ := knMetric M a Q) (isOpen_knDomain M a Q) hx
    (fun y hy => (carterKerrNewmanPullback_val ha hy).symm)
  rw [← kerrPrincipalBL_eq_pullback ha] at hK
  intro c i j
  rw [hK c i j]
  have hxi : ∀ b, pullbackCovector (kerrToCarter a)
      (fun z b => (carterKerrNewmanMetric M a Q).val z b 0) x b = (knMetric M a Q).val x b 0 :=
    fun b => pullback_carterXi_kn_eq ha hx b
  rw [hxi, hxi]

/-- **Killing–Yano form of Kerr–Newman.** `kerrKYBL a` is a Killing–Yano form of `knMetric M a Q`. -/
theorem kn_isKillingYanoAt (ha : a ≠ 0) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q) :
    (knMetric M a Q).IsKillingYanoAt (kerrKYBL a) x := by
  have hcan : (carterKerrNewmanMetric M a Q).IsKillingYanoAt carterKY (kerrToCarter a x) :=
    carterMetric_isKillingYanoAt (contDiff_carterKerrNewmanX M a Q) (contDiff_carterKerrY a)
      (kerrToCarter_mem_kn ha hx)
  have hpb := hcan.pullback (knDomain M a Q) (isOpen_knDomain M a Q) (mapsTo_kerrToCarter_kn ha)
    (fun _ hy => jacobian_kerrToCarter_det_ne_zero_kn ha hy) hx
    (carterKerrNewmanMetric_isSmooth_one M a Q) (contDiff_kerrToCarter a).contDiffOn
    (differentiableAt_carterKY' _)
  have hK := hpb.of_eqOn (g₁ := knMetric M a Q) (isOpen_knDomain M a Q) hx
    (fun y hy => (carterKerrNewmanPullback_val ha hy).symm)
  rwa [← kerrKYBL_eq_pullback ha] at hK

/-- **Carter's tensor of Kerr–Newman is the Killing–Yano square** `f g⁻¹ fᵀ`, `f = kerrKYBL a`. -/
theorem knCarterTensor_eq_kySquare (ha : a ≠ 0) {x : Fin 4 → ℝ} (hx : x ∈ knDomain M a Q)
    (i j : Fin 4) :
    knCarterTensor M a Q x i j = (knMetric M a Q).kySquare (kerrKYBL a) x i j := by
  have hinv : (knMetric M a Q).inv x = (carterKerrNewmanPullback M a Q ha).inv x :=
    inv_eq_of_eqOn hx (fun y hy => (carterKerrNewmanPullback_val ha hy).symm)
  have hsq : (knMetric M a Q).kySquare (kerrKYBL a) x i j =
      (carterKerrNewmanPullback M a Q ha).kySquare (kerrKYBL a) x i j := by
    unfold kySquare
    rw [hinv]
  rw [hsq, kerrKYBL_eq_pullback ha, carterKerrNewmanPullback,
    kySquare_pullback _ _ _ _ _ _ hx, ← pullback_carterKilling_kn_eq ha hx]
  unfold pullbackTensor02
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [carterKilling_eq_kySquare (contDiff_carterKerrNewmanX M a Q) (contDiff_carterKerrY a)
    (kerrToCarter_mem_kn ha hx) α β]
  rfl

/-- Second proof that Carter's tensor is Killing for Kerr–Newman: the Killing–Yano square of
`kerrKYBL a` on `knMetric` itself. -/
theorem kn_isKillingTensorAt_carter_of_killingYano (ha : a ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ knDomain M a Q) :
    (knMetric M a Q).IsKillingTensorAt (knCarterTensor M a Q) x := by
  have hsq := MetricField.IsKillingYanoAt.isKillingTensorAt_kySquare (g := knMetric M a Q) hx
    (knMetric_isSmooth_one M a Q) (differentiableAt_kerrKYBL' a x) (kn_isKillingYanoAt ha hx)
  have hT : ∀ y ∈ knDomain M a Q,
      knCarterTensor M a Q y = (knMetric M a Q).kySquare (kerrKYBL a) y := by
    intro y hy
    funext i j
    exact knCarterTensor_eq_kySquare ha hy i j
  intro p q r
  have e := fun l μ ν => (knMetric M a Q).covDerivTensor02_congr_of_eqOn
    (isOpen_knDomain M a Q) hx hT l μ ν
  rw [e, e, e]
  exact hsq p q r

/-- **Consistency check at `Q = 0`.** The Kerr–Newman conservation theorem, with
`knMetric M a 0 = kerrMetric M a` (Programme E's `knMetric_charge_zero`) and
`knCarterTensor M a 0 = kerrCarterTensor M a`, recovers the `a ≠ 0` case of Kerr's
`kerr_carterConstant_const` (which holds without `a ≠ 0`). -/
theorem kerr_carterConstant_const_of_kn (ha : a ≠ 0) {γ : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hγ : ∀ s ∈ I, ∀ μ : Fin 4, ContDiffAt ℝ 2 (fun t => γ t μ) s)
    (hgeo : (kerrMetric M a).IsGeodesic γ I) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    MetricField.killingTensorInner (kerrCarterTensor M a) γ s₁ =
      MetricField.killingTensorInner (kerrCarterTensor M a) γ s₂ := by
  rw [← knMetric_charge_zero] at hgeo
  have h := kn_carterConstant_const (Q := 0) ha hI hγ hgeo hs₁ hs₂
  rwa [knCarterTensor_charge_zero] at h

end PseudoRiemannian
