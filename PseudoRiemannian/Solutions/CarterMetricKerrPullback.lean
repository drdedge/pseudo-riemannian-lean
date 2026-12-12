import PseudoRiemannian.Solutions.CarterMetricHiddenSymmetry
import PseudoRiemannian.Solutions.CarterMetricKerr
import PseudoRiemannian.Basic.Diffeomorphism.Basic

/-!
# The canonical Carter chart pulls back to the verified Boyer–Lindquist Kerr metric

The coordinate change from Boyer–Lindquist `(t, r, θ, φ)` to the canonical Carter chart
`(τ, r, y, ψ)` is
`Φ(t, r, θ, φ) = (t - a φ, r, a cos θ, φ / a)` (`kerrToCarter`, `a ≠ 0`).

## Main results

* `jacobian_kerrToCarter`: the Jacobian of `Φ` in closed form; `det_kerrToCarterJ`: `det J = -sin θ`.
* `kerrToCarter_mem`: `Φ` maps `kerrDomain M a` into the canonical chart of `carterKerrMetric M a`.
* `carterKerrPullback M a ha`: the pullback metric `Φ^* (carterKerrMetric M a)` on `kerrDomain M a`
  (the library's `MetricField.pullback`), and **`carterKerrPullback_val`: it equals the verified
  `kerrMetric M a`** at every point of `kerrDomain M a`.
* Pullbacks of the hidden-symmetry tensors (`pbAlg J T = Jᵀ T J`, componentwise):
  `pbAlg_carterK` (Carter's tensor pulls back to `kerrCarterTensor`), `pbAlg_carterH` (the
  principal tensor pulls back to `kerrPrincipalBL`), `pbAlg_carterF` (the Killing–Yano form pulls
  back to `kerrKYBL`), and `pbAlg_xi` (the witness `ξ = g(·, ∂_τ)` pulls back to `g(·, ∂_t)`).

This replaces the SymPy-only check `research/programmes/B/verification/B02_carter_canonical.py`,
§7, by kernel-checked statements.
-/

namespace PseudoRiemannian

open CarterKerr

/-! ## The coordinate change and its Jacobian -/

/-- The map from Boyer–Lindquist `(t, r, θ, φ)` to canonical Carter coordinates `(τ, r, y, ψ)`:
`τ = t - a φ`, `y = a cos θ`, `ψ = φ / a`. -/
noncomputable def kerrToCarter (a : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0 - a * x 3, x 1, a * Real.cos (x 2), x 3 / a]

@[simp] theorem kerrToCarter_one (a : ℝ) (x : Fin 4 → ℝ) : kerrToCarter a x 1 = x 1 := rfl

@[simp] theorem kerrToCarter_two (a : ℝ) (x : Fin 4 → ℝ) :
    kerrToCarter a x 2 = a * Real.cos (x 2) := rfl

/-- The Jacobian matrix `J^α_μ = ∂_μ Φ^α` of `kerrToCarter a` with `s = sin θ`. -/
noncomputable def kerrToCarterJ (a s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, -a;
     0, 1, 0, 0;
     0, 0, -(a * s), 0;
     0, 0, 0, 1 / a]

/-- The Jacobian of `kerrToCarter a` in closed form. -/
theorem jacobian_kerrToCarter (a : ℝ) (x : Fin 4 → ℝ) :
    jacobian (kerrToCarter a) x = kerrToCarterJ a (Real.sin (x 2)) := by
  ext α μ
  unfold jacobian
  fin_cases α
  · show partialDeriv μ (fun y : Fin 4 → ℝ => y 0 - a * y 3) x = _
    rw [partialDeriv_sub μ (by fun_prop) (by fun_prop), partialDeriv_coord,
      partialDeriv_const_mul μ a (by fun_prop), partialDeriv_coord]
    fin_cases μ <;> simp [kerrToCarterJ]
  · show partialDeriv μ (fun y : Fin 4 → ℝ => y 1) x = _
    rw [partialDeriv_coord]
    fin_cases μ <;> simp [kerrToCarterJ]
  · show partialDeriv μ (fun y : Fin 4 → ℝ => a * Real.cos (y 2)) x = _
    rw [partialDeriv_comp_coord_of_hasDerivAt (φ := fun u => a * Real.cos u) μ 2
      ((Real.hasDerivAt_cos (x 2)).const_mul a)]
    fin_cases μ <;> simp [kerrToCarterJ]
  · show partialDeriv μ (fun y : Fin 4 → ℝ => y 3 / a) x = _
    rw [partialDeriv_comp_coord_of_hasDerivAt (φ := fun u => u / a) μ 3
      ((hasDerivAt_id' (x 3)).div_const a)]
    fin_cases μ <;> simp [kerrToCarterJ]

/-- `det J = -sin θ` (for `a ≠ 0`). -/
theorem det_kerrToCarterJ {a : ℝ} (ha : a ≠ 0) (s : ℝ) : (kerrToCarterJ a s).det = -s := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [kerrToCarterJ, Matrix.det_fin_three, Fin.succAbove]
  field_simp

/-- `kerrToCarter a` is smooth (`C²` suffices for the pullback theorems). -/
theorem contDiff_kerrToCarter (a : ℝ) : ContDiff ℝ 2 (kerrToCarter a) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · show ContDiff ℝ 2 (fun y : Fin 4 → ℝ => y 0 - a * y 3)
    fun_prop
  · show ContDiff ℝ 2 (fun y : Fin 4 → ℝ => y 1)
    fun_prop
  · show ContDiff ℝ 2 (fun y : Fin 4 → ℝ => a * Real.cos (y 2))
    fun_prop
  · show ContDiff ℝ 2 (fun y : Fin 4 → ℝ => y 3 / a)
    fun_prop

/-- `Y(a cos θ) = a² sin² θ` for the Kerr structure function `Y(y) = a² - y²`. -/
theorem carterKerrY_cos (a θ : ℝ) :
    carterKerrY a (a * Real.cos θ) = a ^ 2 * Real.sin θ ^ 2 := by
  unfold carterKerrY
  rw [Real.sin_sq]
  ring

/-- `Φ` maps the Boyer–Lindquist Kerr domain into the canonical chart. -/
theorem kerrToCarter_mem {M a : ℝ} (ha : a ≠ 0) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    kerrToCarter a x ∈ (carterKerrMetric M a).domain := by
  show carterKerrX M a (x 1) ≠ 0 ∧ carterKerrY a (a * Real.cos (x 2)) ≠ 0 ∧
    x 1 ^ 2 + (a * Real.cos (x 2)) ^ 2 ≠ 0
  refine ⟨?_, ?_, ?_⟩
  · have h := hx.2.1
    unfold kerrDelta at h
    unfold carterKerrX
    exact h.ne'
  · rw [carterKerrY_cos]
    exact mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hx.2.2)
  · have h := hx.1
    unfold kerrSigma at h
    rw [mul_pow]
    exact h.ne'

/-- `Φ` maps `kerrDomain M a` into the canonical chart (`Set.MapsTo` form). -/
theorem mapsTo_kerrToCarter {M a : ℝ} (ha : a ≠ 0) :
    Set.MapsTo (kerrToCarter a) (kerrDomain M a) (carterKerrMetric M a).domain :=
  fun _ hx => kerrToCarter_mem ha hx

/-- The Jacobian of `Φ` is invertible on the Kerr domain. -/
theorem jacobian_kerrToCarter_det_ne_zero {M a : ℝ} (ha : a ≠ 0) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) : (jacobian (kerrToCarter a) x).det ≠ 0 := by
  rw [jacobian_kerrToCarter, det_kerrToCarterJ ha]
  exact neg_ne_zero.mpr hx.2.2

/-- **The pullback of the canonical Kerr metric** `Φ^* (carterKerrMetric M a)` on the
Boyer–Lindquist domain `kerrDomain M a` (library construction `MetricField.pullback`). -/
noncomputable def carterKerrPullback (M a : ℝ) (ha : a ≠ 0) : MetricField 4 :=
  (carterKerrMetric M a).pullback (kerrToCarter a) (kerrDomain M a) (isOpen_kerrDomain M a)
    (mapsTo_kerrToCarter ha) (fun _ hx => jacobian_kerrToCarter_det_ne_zero ha hx)

/-! ## Algebraic pullbacks `Jᵀ T J` -/

/-- Componentwise `(Jᵀ T J)_{ij} = ∑_{α β} J^α_i J^β_j T_{αβ}`. -/
def pbAlg (J T : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, J α i * J β j * T α β


/-- **Metric.** `Jᵀ g_can J = g_BL` (in the `(r, cos θ)` table `gT`). -/
theorem pbAlg_carterG {M a r c s Xv Yv : ℝ} (ha : a ≠ 0) (hc : 1 - c ^ 2 ≠ 0)
    (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0) (hs : s ^ 2 = 1 - c ^ 2) (hX : Xv = r ^ 2 - 2 * M * r + a ^ 2)
    (hY : Yv = a ^ 2 * (1 - c ^ 2)) (i j : Fin 4) :
    pbAlg (kerrToCarterJ a s) (carterG r (a * c) Xv Yv) i j = gT M a r c i j := by
  subst hX hY
  fin_cases i <;> fin_cases j <;>
    simp [pbAlg, Fin.sum_univ_four, kerrToCarterJ, carterG, gT, mul_pow] <;>
    field_simp <;> (try rw [hs]) <;> ring

/-- **Carter's tensor.** `Jᵀ K_can J = K_BL` (the table `kT` of `kerrCarterTensor`). -/
theorem pbAlg_carterK {M a r c s Xv Yv : ℝ} (ha : a ≠ 0) (hc : 1 - c ^ 2 ≠ 0)
    (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0) (hs : s ^ 2 = 1 - c ^ 2) (hX : Xv = r ^ 2 - 2 * M * r + a ^ 2)
    (hY : Yv = a ^ 2 * (1 - c ^ 2)) (i j : Fin 4) :
    pbAlg (kerrToCarterJ a s) (carterK r (a * c) Xv Yv) i j = kT M a r c i j := by
  subst hX hY
  fin_cases i <;> fin_cases j <;>
    simp [pbAlg, Fin.sum_univ_four, kerrToCarterJ, carterK, kT, gT, xT, mul_pow] <;>
    field_simp <;> (try rw [hs]) <;> ring

/-- Principal tensor of Kerr in Boyer–Lindquist coordinates, as a table in `(r, c = cos θ,
s = sin θ)`:
`h = r dt∧dr + a² sinθ cosθ dt∧dθ + a r sin²θ dr∧dφ + a (r² + a²) sinθ cosθ dθ∧dφ`
(with `sin² θ` written `1 - c²`). -/
def hBL (a r c s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, r, a ^ 2 * s * c, 0;
     -r, 0, 0, a * r * (1 - c ^ 2);
     -(a ^ 2 * s * c), 0, 0, a * (r ^ 2 + a ^ 2) * s * c;
     0, -(a * r * (1 - c ^ 2)), -(a * (r ^ 2 + a ^ 2) * s * c), 0]

/-- Killing–Yano form of Kerr in Boyer–Lindquist coordinates:
`f = a cosθ dr∧(dt - a sin²θ dφ) - r sinθ dθ∧(a dt - (r² + a²) dφ)`. -/
def fBL (a r c s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -(a * c), a * r * s, 0;
     a * c, 0, 0, -(a ^ 2 * c * (1 - c ^ 2));
     -(a * r * s), 0, 0, r * (r ^ 2 + a ^ 2) * s;
     0, a ^ 2 * c * (1 - c ^ 2), -(r * (r ^ 2 + a ^ 2) * s), 0]

/-- The principal tensor field of Kerr in Boyer–Lindquist coordinates. -/
noncomputable def kerrPrincipalBL (a : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  hBL a (x 1) (Real.cos (x 2)) (Real.sin (x 2)) i j

/-- The Killing–Yano form field of Kerr in Boyer–Lindquist coordinates. -/
noncomputable def kerrKYBL (a : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  fBL a (x 1) (Real.cos (x 2)) (Real.sin (x 2)) i j

/-- **Principal tensor.** `Jᵀ h_can J = h_BL`. -/
theorem pbAlg_carterH {a r c s : ℝ} (ha : a ≠ 0) (i j : Fin 4) :
    pbAlg (kerrToCarterJ a s) (carterH r (a * c)) i j = hBL a r c s i j := by
  fin_cases i <;> fin_cases j <;>
    simp [pbAlg, Fin.sum_univ_four, kerrToCarterJ, carterH, hBL] <;>
    field_simp <;> ring

/-- **Killing–Yano form.** `Jᵀ f_can J = f_BL`. -/
theorem pbAlg_carterF {a r c s : ℝ} (ha : a ≠ 0) (i j : Fin 4) :
    pbAlg (kerrToCarterJ a s) (carterF r (a * c)) i j = fBL a r c s i j := by
  fin_cases i <;> fin_cases j <;>
    simp [pbAlg, Fin.sum_univ_four, kerrToCarterJ, carterF, fBL] <;>
    field_simp <;> ring

/-- **Witness covector.** `∑_α J^α_μ (g_can)_{α τ} = (Jᵀ g_can J)_{μ t}`: the pullback of
`ξ = g(·, ∂_τ)` is `g_BL(·, ∂_t)`, since `J e_t = e_τ`. -/
theorem pbAlg_xi (a s : ℝ) (T : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4) :
    ∑ α : Fin 4, kerrToCarterJ a s α μ * T α 0 = pbAlg (kerrToCarterJ a s) T μ 0 := by
  simp [pbAlg, Fin.sum_univ_four, kerrToCarterJ]

/-! ## The pullback metric is the verified Kerr metric -/

variable {M a : ℝ}

/-- **`Φ^* (carterKerrMetric M a) = kerrMetric M a`** on the Boyer–Lindquist domain. -/
theorem carterKerrPullback_val (ha : a ≠ 0) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    (carterKerrPullback M a ha).val x = (kerrMetric M a).val x := by
  ext i j
  rw [carterKerrPullback, MetricField.pullback_val, val_eq hx, jacobian_kerrToCarter]
  exact pbAlg_carterG ha (by rw [← Real.sin_sq]; exact pow_ne_zero 2 hx.2.2) (sigma_ne hx)
    (Real.sin_sq (x 2)) rfl
    (by rw [kerrToCarter_two, carterKerrY_cos, Real.sin_sq]) i j

/-- Pointwise form on the whole domain (as needed for locality arguments). -/
theorem carterKerrPullback_eqOn (ha : a ≠ 0) :
    ∀ y ∈ kerrDomain M a, (carterKerrPullback M a ha).val y = (kerrMetric M a).val y :=
  fun _ hy => carterKerrPullback_val ha hy

/-- The pulled-back Carter tensor is `kerrCarterTensor` on the Kerr domain. -/
theorem pullback_carterKilling_eq (ha : a ≠ 0) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (i j : Fin 4) :
    ∑ α : Fin 4, ∑ β : Fin 4, jacobian (kerrToCarter a) x α i * jacobian (kerrToCarter a) x β j *
      carterKilling (carterKerrX M a) (carterKerrY a) (kerrToCarter a x) α β =
      kerrCarterTensor M a x i j := by
  rw [jacobian_kerrToCarter]
  exact pbAlg_carterK ha (by rw [← Real.sin_sq]; exact pow_ne_zero 2 hx.2.2) (sigma_ne hx)
    (Real.sin_sq (x 2)) rfl
    (by rw [kerrToCarter_two, carterKerrY_cos, Real.sin_sq]) i j

/-- The pulled-back principal tensor is `kerrPrincipalBL` (everywhere). -/
theorem pullback_carterPrincipal_eq (ha : a ≠ 0) (x : Fin 4 → ℝ) (i j : Fin 4) :
    ∑ α : Fin 4, ∑ β : Fin 4, jacobian (kerrToCarter a) x α i * jacobian (kerrToCarter a) x β j *
      carterPrincipal (kerrToCarter a x) α β = kerrPrincipalBL a x i j := by
  rw [jacobian_kerrToCarter]
  exact pbAlg_carterH ha i j

/-- The pulled-back Killing–Yano form is `kerrKYBL` (everywhere). -/
theorem pullback_carterKY_eq (ha : a ≠ 0) (x : Fin 4 → ℝ) (i j : Fin 4) :
    ∑ α : Fin 4, ∑ β : Fin 4, jacobian (kerrToCarter a) x α i * jacobian (kerrToCarter a) x β j *
      carterKY (kerrToCarter a x) α β = kerrKYBL a x i j := by
  rw [jacobian_kerrToCarter]
  exact pbAlg_carterF ha i j

/-- The pulled-back witness `ξ = g_can(·, ∂_τ)` is `g_BL(·, ∂_t)` on the Kerr domain. -/
theorem pullback_carterXi_eq (ha : a ≠ 0) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (μ : Fin 4) :
    ∑ α : Fin 4, jacobian (kerrToCarter a) x α μ *
      (carterKerrMetric M a).val (kerrToCarter a x) α 0 = (kerrMetric M a).val x μ 0 := by
  rw [← carterKerrPullback_val ha hx, carterKerrPullback, MetricField.pullback_val,
    jacobian_kerrToCarter]
  exact pbAlg_xi a _ _ μ

end PseudoRiemannian
