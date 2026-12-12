import PseudoRiemannian.Solutions.CarterMetricKerrPullback
import PseudoRiemannian.Symmetry.Pullback
import PseudoRiemannian.Symmetry.KillingYanoTheorems

/-!
# The principal-tensor tower on the verified Boyer–Lindquist Kerr metric

Combining the off-shell canonical tower (`Solutions/CarterMetricHiddenSymmetry.lean`), the
pullback `Φ^* (carterKerrMetric M a) = kerrMetric M a` (`Solutions/CarterMetricKerrPullback.lean`)
and diffeomorphism covariance of the covariant derivative (`Symmetry/Pullback.lean`), we obtain,
for the library's verified `kerrMetric M a` (`a ≠ 0`) at every point of `kerrDomain M a`:

* `kerr_isClosedCKYAt_principal`: the Boyer–Lindquist principal tensor `kerrPrincipalBL a` is a
  closed conformal Killing–Yano 2-form with `ξ = g(·, ∂_t)`;
* `kerr_isKillingYanoAt`: the Boyer–Lindquist 2-form `kerrKYBL a` is Killing–Yano;
* `kerrCarterTensor_eq_kySquare`: Carter's tensor `kerrCarterTensor M a` is the Killing–Yano
  square `f g⁻¹ fᵀ` of `kerrKYBL a`;
* `kerr_isKillingTensorAt_carter_of_pullback`, `kerr_isKillingTensorAt_carter_of_killingYano`:
  two further proofs that Carter's tensor is a Killing tensor of `kerrMetric`: the canonical
  Killing property transported through `Φ`, and the Killing–Yano square of `kerrKYBL` on
  `kerrMetric` itself (the first proof, `kerr_isKillingTensorAt_carter`, is a direct
  Boyer–Lindquist computation).

General helpers: `MetricField.kySquare_pullback` (the Killing–Yano square commutes with
pullback) and `MetricField.covDerivTensor02_congr_of_eqOn` (locality in the tensor).
-/

namespace PseudoRiemannian

open scoped Matrix

namespace MetricField

variable {n : ℕ}

/-- `pullbackTensor02` in matrix form: `(Φ^* T)(x) = Jᵀ T(Φ x) J`. -/
theorem pullbackTensor02_eq_mul (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (T : (Fin n → ℝ) → Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    pullbackTensor02 Φ T x i j =
      ((jacobian Φ x)ᵀ * Matrix.of (fun α β => T (Φ x) α β) * jacobian Φ x) i j := by
  simp only [pullbackTensor02, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

/-- A double contraction `∑_{c d} A_{ic} B_{cd} A_{jd}` is the entry of `A B Aᵀ`. -/
private theorem sum_sum_eq_mul (A B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ∑ c : Fin n, ∑ d : Fin n, A i c * B c d * A j d = (A * B * Aᵀ) i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Matrix form of the inverse of a pullback metric: `(Φ^* g)⁻¹ = J⁻¹ g⁻¹ J⁻ᵀ`. -/
private theorem pullback_inv_eq (g : MetricField n) (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hmaps : Set.MapsTo Φ U g.domain)
    (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0) {x : Fin n → ℝ} (hx : x ∈ U) :
    (g.pullback Φ U hU hmaps hJ).inv x =
      (jacobian Φ x)⁻¹ * g.inv (Φ x) * (jacobian Φ x)⁻¹ᵀ := by
  ext μ ν
  rw [g.pullback_inv Φ U hU hmaps hJ hx μ ν]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

/-- **The Killing–Yano square commutes with pullback**:
`kySquare_{Φ^* g} (Φ^* f) = Φ^* (kySquare_g f)` on `U`. -/
theorem kySquare_pullback (g : MetricField n) (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hmaps : Set.MapsTo Φ U g.domain)
    (hJ : ∀ x ∈ U, (jacobian Φ x).det ≠ 0) {x : Fin n → ℝ} (hx : x ∈ U)
    (f : (Fin n → ℝ) → Fin n → Fin n → ℝ) (a b : Fin n) :
    (g.pullback Φ U hU hmaps hJ).kySquare (pullbackTensor02 Φ f) x a b =
      pullbackTensor02 Φ (g.kySquare f) x a b := by
  set J := jacobian Φ x with hJdef
  set F : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun α β => f (Φ x) α β) with hF
  have hu : IsUnit J.det := isUnit_iff_ne_zero.mpr (hJ x hx)
  have hP : ∀ i j, pullbackTensor02 Φ f x i j = (Jᵀ * F * J) i j :=
    fun i j => pullbackTensor02_eq_mul Φ f x i j
  have hL : (g.pullback Φ U hU hmaps hJ).kySquare (pullbackTensor02 Φ f) x a b =
      ((Jᵀ * F * J) * (J⁻¹ * g.inv (Φ x) * J⁻¹ᵀ) * (Jᵀ * F * J)ᵀ) a b := by
    unfold kySquare
    rw [pullback_inv_eq g Φ U hU hmaps hJ hx, ← sum_sum_eq_mul]
    simp only [hP]
    rfl
  have hKF : Matrix.of (fun α β => g.kySquare f (Φ x) α β) = F * g.inv (Φ x) * Fᵀ := by
    ext α β
    rw [Matrix.of_apply, ← sum_sum_eq_mul]
    rfl
  rw [hL, pullbackTensor02_eq_mul, hKF]
  have h1 : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hu
  have h2 : J⁻¹ᵀ * Jᵀ = 1 := by
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  have hM : (Jᵀ * F * J) * (J⁻¹ * g.inv (Φ x) * J⁻¹ᵀ) * (Jᵀ * F * J)ᵀ =
      Jᵀ * (F * g.inv (Φ x) * Fᵀ) * J := by
    calc (Jᵀ * F * J) * (J⁻¹ * g.inv (Φ x) * J⁻¹ᵀ) * (Jᵀ * F * J)ᵀ
        = Jᵀ * F * (J * J⁻¹) * g.inv (Φ x) * (J⁻¹ᵀ * Jᵀ) * Fᵀ * J := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Jᵀ * (F * g.inv (Φ x) * Fᵀ) * J := by
          rw [h1, h2]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hM]

/-- **Locality of `∇` in the tensor**: tensors agreeing on an open set have the same covariant
derivative there. -/
theorem covDerivTensor02_congr_of_eqOn (g : MetricField n)
    {T₁ T₂ : (Fin n → ℝ) → Fin n → Fin n → ℝ} {U : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hU : IsOpen U) (hx : x ∈ U) (hT : ∀ y ∈ U, T₁ y = T₂ y) (lam μ ν : Fin n) :
    g.covDerivTensor02 T₁ lam μ ν x = g.covDerivTensor02 T₂ lam μ ν x := by
  unfold covDerivTensor02
  rw [partialDeriv_congr_on lam hU hx fun y hy => congrFun (congrFun (hT y hy) μ) ν,
    hT x hx]

end MetricField

/-! ## The tower on `kerrMetric` -/

open MetricField

variable {M a : ℝ}

private theorem differentiableAt_carterPrincipal (x : Fin 4 → ℝ) (α β : Fin 4) :
    DifferentiableAt ℝ (fun z => carterPrincipal z α β) x := by
  unfold carterPrincipal
  fin_cases α <;> fin_cases β <;> simp [carterH] <;> fun_prop

private theorem differentiableAt_carterKY (x : Fin 4 → ℝ) (α β : Fin 4) :
    DifferentiableAt ℝ (fun z => carterKY z α β) x := by
  unfold carterKY
  fin_cases α <;> fin_cases β <;> simp [carterF] <;> fun_prop

private theorem carterKerrMetric_isSmooth_one (M a : ℝ) : (carterKerrMetric M a).IsSmooth 1 :=
  carterMetric_isSmooth_one (contDiff_carterKerrX M a) (contDiff_carterKerrY a)

/-- `kerrPrincipalBL` is the pullback of the canonical principal tensor (everywhere). -/
theorem kerrPrincipalBL_eq_pullback (ha : a ≠ 0) :
    kerrPrincipalBL a = pullbackTensor02 (kerrToCarter a) carterPrincipal := by
  funext x i j
  exact (pullback_carterPrincipal_eq ha x i j).symm

/-- `kerrKYBL` is the pullback of the canonical Killing–Yano form (everywhere). -/
theorem kerrKYBL_eq_pullback (ha : a ≠ 0) :
    kerrKYBL a = pullbackTensor02 (kerrToCarter a) carterKY := by
  funext x i j
  exact (pullback_carterKY_eq ha x i j).symm

/-- **The Boyer–Lindquist principal tensor of Kerr is a closed conformal Killing–Yano 2-form**
of the verified `kerrMetric M a`, with `ξ = g(·, ∂_t)`:
`∇_c h_{ab} = g_{ca} ξ_b - g_{cb} ξ_a`. -/
theorem kerr_isClosedCKYAt_principal (ha : a ≠ 0) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).IsClosedCKYAt (kerrPrincipalBL a)
      (fun z b => (kerrMetric M a).val z b 0) x := by
  have hcan : (carterKerrMetric M a).IsClosedCKYAt carterPrincipal
      (fun z b => (carterKerrMetric M a).val z b 0) (kerrToCarter a x) :=
    carterMetric_isClosedCKYAt_principal (contDiff_carterKerrX M a) (contDiff_carterKerrY a)
      (kerrToCarter_mem ha hx)
  have hpb := hcan.pullback (kerrDomain M a) (isOpen_kerrDomain M a) (mapsTo_kerrToCarter ha)
    (fun _ hy => jacobian_kerrToCarter_det_ne_zero ha hy) hx (carterKerrMetric_isSmooth_one M a)
    (contDiff_kerrToCarter a).contDiffOn (differentiableAt_carterPrincipal _)
  have hK := hpb.of_eqOn (g₁ := kerrMetric M a) (isOpen_kerrDomain M a) hx
    (fun y hy => (carterKerrPullback_val ha hy).symm)
  rw [← kerrPrincipalBL_eq_pullback ha] at hK
  intro c i j
  rw [hK c i j]
  have hxi : ∀ b, pullbackCovector (kerrToCarter a)
      (fun z b => (carterKerrMetric M a).val z b 0) x b = (kerrMetric M a).val x b 0 :=
    fun b => pullback_carterXi_eq ha hx b
  rw [hxi, hxi]

/-- **The Boyer–Lindquist 2-form `kerrKYBL` is a Killing–Yano form** of the verified
`kerrMetric M a`: `∇_a f_{bc} + ∇_b f_{ac} = 0`. -/
theorem kerr_isKillingYanoAt (ha : a ≠ 0) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).IsKillingYanoAt (kerrKYBL a) x := by
  have hcan : (carterKerrMetric M a).IsKillingYanoAt carterKY (kerrToCarter a x) :=
    carterMetric_isKillingYanoAt (contDiff_carterKerrX M a) (contDiff_carterKerrY a)
      (kerrToCarter_mem ha hx)
  have hpb := hcan.pullback (kerrDomain M a) (isOpen_kerrDomain M a) (mapsTo_kerrToCarter ha)
    (fun _ hy => jacobian_kerrToCarter_det_ne_zero ha hy) hx (carterKerrMetric_isSmooth_one M a)
    (contDiff_kerrToCarter a).contDiffOn (differentiableAt_carterKY _)
  have hK := hpb.of_eqOn (g₁ := kerrMetric M a) (isOpen_kerrDomain M a) hx
    (fun y hy => (carterKerrPullback_val ha hy).symm)
  rwa [← kerrKYBL_eq_pullback ha] at hK

/-- `kerrKYBL` is antisymmetric. -/
theorem kerrKYBL_antisymm (a : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    kerrKYBL a x i j = -kerrKYBL a x j i := by
  unfold kerrKYBL
  fin_cases i <;> fin_cases j <;> simp [fBL]

/-- `kerrPrincipalBL` is antisymmetric. -/
theorem kerrPrincipalBL_antisymm (a : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    kerrPrincipalBL a x i j = -kerrPrincipalBL a x j i := by
  unfold kerrPrincipalBL
  fin_cases i <;> fin_cases j <;> simp [hBL]

/-- **Carter's tensor is the Killing–Yano square** on the verified Kerr metric:
`K_{ab} = f_{ac} g^{cd} f_{bd}` with `f = kerrKYBL a`. -/
theorem kerrCarterTensor_eq_kySquare (ha : a ≠ 0) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (i j : Fin 4) :
    kerrCarterTensor M a x i j = (kerrMetric M a).kySquare (kerrKYBL a) x i j := by
  have hinv : (kerrMetric M a).inv x = (carterKerrPullback M a ha).inv x :=
    inv_eq_of_eqOn hx (fun y hy => (carterKerrPullback_val ha hy).symm)
  have hsq : (kerrMetric M a).kySquare (kerrKYBL a) x i j =
      (carterKerrPullback M a ha).kySquare (kerrKYBL a) x i j := by
    unfold kySquare
    rw [hinv]
  rw [hsq, kerrKYBL_eq_pullback ha, carterKerrPullback,
    kySquare_pullback _ _ _ _ _ _ hx, ← pullback_carterKilling_eq ha hx]
  unfold pullbackTensor02
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [carterKilling_eq_kySquare (contDiff_carterKerrX M a) (contDiff_carterKerrY a)
    (kerrToCarter_mem ha hx) α β]
  rfl

/-- **Second proof that Carter's tensor is a Killing tensor of `kerrMetric`**, independent of the
direct Boyer–Lindquist computation `kerr_isKillingTensorAt_carter`: the canonical Killing property
`carterMetric_isKillingTensorAt` transported through `Φ`. -/
theorem kerr_isKillingTensorAt_carter_of_pullback (ha : a ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).IsKillingTensorAt (kerrCarterTensor M a) x := by
  have hcan : (carterKerrMetric M a).IsKillingTensorAt
      (carterKilling (carterKerrX M a) (carterKerrY a)) (kerrToCarter a x) :=
    carterMetric_isKillingTensorAt (contDiff_carterKerrX M a) (contDiff_carterKerrY a)
      (kerrToCarter_mem ha hx)
  have hpb := hcan.pullback (kerrDomain M a) (isOpen_kerrDomain M a) (mapsTo_kerrToCarter ha)
    (fun _ hy => jacobian_kerrToCarter_det_ne_zero ha hy) hx (carterKerrMetric_isSmooth_one M a)
    (contDiff_kerrToCarter a).contDiffOn
    (differentiableAt_carterKilling (contDiff_carterKerrX M a) (contDiff_carterKerrY a)
      (kerrToCarter_mem ha hx))
  have hK := hpb.of_eqOn (g₁ := kerrMetric M a) (isOpen_kerrDomain M a) hx
    (fun y hy => (carterKerrPullback_val ha hy).symm)
  have hT : ∀ y ∈ kerrDomain M a,
      pullbackTensor02 (kerrToCarter a) (carterKilling (carterKerrX M a) (carterKerrY a)) y =
        kerrCarterTensor M a y := by
    intro y hy
    funext i j
    exact pullback_carterKilling_eq ha hy i j
  intro p q r
  have e := fun l μ ν => (kerrMetric M a).covDerivTensor02_congr_of_eqOn
    (isOpen_kerrDomain M a) hx hT l μ ν
  rw [← e, ← e, ← e]
  exact hK p q r

private theorem differentiableAt_kerrKYBL (a : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    DifferentiableAt ℝ (fun z => kerrKYBL a z i j) x := by
  unfold kerrKYBL
  fin_cases i <;> fin_cases j <;> simp [fBL] <;> fun_prop

/-- **Third proof, through the tower on `kerrMetric` itself**: the Boyer–Lindquist Killing–Yano
form `f` (`kerr_isKillingYanoAt`) squares to a Killing tensor (`isKillingTensorAt_kySquare`), and
that square is Carter's tensor (`kerrCarterTensor_eq_kySquare`). -/
theorem kerr_isKillingTensorAt_carter_of_killingYano (ha : a ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).IsKillingTensorAt (kerrCarterTensor M a) x := by
  have hsq := MetricField.IsKillingYanoAt.isKillingTensorAt_kySquare (g := kerrMetric M a) hx
    (kerrMetric_isSmooth_one M a) (differentiableAt_kerrKYBL a x) (kerr_isKillingYanoAt ha hx)
  have hT : ∀ y ∈ kerrDomain M a,
      kerrCarterTensor M a y = (kerrMetric M a).kySquare (kerrKYBL a) y := by
    intro y hy
    funext i j
    exact kerrCarterTensor_eq_kySquare ha hy i j
  intro p q r
  have e := fun l μ ν => (kerrMetric M a).covDerivTensor02_congr_of_eqOn
    (isOpen_kerrDomain M a) hx hT l μ ν
  rw [e, e, e]
  exact hsq p q r

end PseudoRiemannian
