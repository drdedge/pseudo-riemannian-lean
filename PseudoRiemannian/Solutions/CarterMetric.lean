import PseudoRiemannian.Solutions.KerrTetrad
import PseudoRiemannian.Symmetry.LowerCovDeriv
import PseudoRiemannian.Basic.Geodesic

/-!
# The off-shell canonical Carter metric

The four-dimensional canonical (Carter / Plebański) metric in coordinates
`x = (τ, r, y, ψ) = (x 0, x 1, x 2, x 3)`, with two arbitrary functions `X = X(r)`, `Y = Y(y)`
and `Σ = r² + y²` (Frolov–Krtouš–Kubizňák, Living Rev. Relativ. 20 (2017) 6, §3.2, eq. (3.9)):

`g = -X/Σ (dτ + y² dψ)² + Y/Σ (dτ - r² dψ)² + Σ/X dr² + Σ/Y dy²`.

No field equation is imposed ("off-shell"): `X` and `Y` are arbitrary `C²` functions. Kerr,
Kerr–Newman and Kerr–NUT–(A)dS are the special cases recorded at the end of the file.

## Design

All component formulas are first stated purely algebraically, as explicit matrices of real
numbers in the variables `r, y` and the values `Xr = X r`, `dX = X' r`, `Yy = Y y`,
`dY = Y' y` (`carterG`, `carterGInv`, `carterGr`, `carterGy`, `carterDG`, `carterGamma`).
The metric `carterMetric X Y hX hY` is then `x ↦ carterG (x 1) (x 2) (X (x 1)) (Y (x 2))`
on the open chart `carterDomain X Y = {X(r) ≠ 0, Y(y) ≠ 0, r² + y² ≠ 0}`. The smoothness
hypotheses `hX : ContDiff ℝ 2 X`, `hY : ContDiff ℝ 2 Y` are bundled into the metric (they give
openness of the chart and `C²` regularity of the metric, as required by the geodesic theorems);
any polynomial `X, Y` qualifies.

## Main results

* `carterMetric_inv`: the inverse metric in closed form (no symbolic inversion needed later).
* `carterMetric_det`: `det g = -Σ²`.
* `carterMetric_isSmooth`: the metric is `C²` on its chart.
* `carterMetric_partialDeriv`: the full table of coordinate partial derivatives of `g_{μν}`.
* `carterMetric_christoffelLower`: the first-kind Christoffel symbols in closed form.
* `carterMetric_isKillingAt_tau`, `carterMetric_isKillingAt_psi`: `∂_τ`, `∂_ψ` are Killing.
* Specialisations `carterKerrX`/`carterKerrY` (Kerr), `carterKerrNewmanX` (Kerr–Newman),
  `carterKerrNUTAdSX`/`carterKerrNUTAdSY` (Kerr–NUT–(A)dS, any `Λ`) with their `C²` regularity.
-/

namespace PseudoRiemannian

open scoped ContDiff

/-! ## Algebraic component tables -/

/-- Components of the canonical Carter metric in terms of `r, y` and the values `Xr = X r`,
`Yy = Y y` (coordinate order `(τ, r, y, ψ)`, `Σ = r² + y²`). -/
noncomputable def carterG (r y Xr Yy : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(Yy - Xr) / (r ^ 2 + y ^ 2), 0, 0, -(Xr * y ^ 2 + Yy * r ^ 2) / (r ^ 2 + y ^ 2);
     0, (r ^ 2 + y ^ 2) / Xr, 0, 0;
     0, 0, (r ^ 2 + y ^ 2) / Yy, 0;
     -(Xr * y ^ 2 + Yy * r ^ 2) / (r ^ 2 + y ^ 2), 0, 0,
       (Yy * r ^ 4 - Xr * y ^ 4) / (r ^ 2 + y ^ 2)]

/-- Closed-form inverse of `carterG`:
`g⁻¹ = (-(r² ∂_τ + ∂_ψ)² / X + (y² ∂_τ - ∂_ψ)² / Y + X ∂_r² + Y ∂_y²) / Σ`. -/
noncomputable def carterGInv (r y Xr Yy : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(Xr * y ^ 4 - Yy * r ^ 4) / (Xr * Yy * (r ^ 2 + y ^ 2)), 0, 0,
       -(Yy * r ^ 2 + Xr * y ^ 2) / (Xr * Yy * (r ^ 2 + y ^ 2));
     0, Xr / (r ^ 2 + y ^ 2), 0, 0;
     0, 0, Yy / (r ^ 2 + y ^ 2), 0;
     -(Yy * r ^ 2 + Xr * y ^ 2) / (Xr * Yy * (r ^ 2 + y ^ 2)), 0, 0,
       (Xr - Yy) / (Xr * Yy * (r ^ 2 + y ^ 2))]

/-- `r`-derivatives of the components of `carterG` (with `dX = X' r`), in quotient-rule form. -/
noncomputable def carterGr (r y Xr dX Yy : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(-dX * (r ^ 2 + y ^ 2) - (Yy - Xr) * (2 * r)) / (r ^ 2 + y ^ 2) ^ 2, 0, 0,
       -((dX * y ^ 2 + Yy * (2 * r)) * (r ^ 2 + y ^ 2) - (Xr * y ^ 2 + Yy * r ^ 2) * (2 * r)) /
         (r ^ 2 + y ^ 2) ^ 2;
     0, (2 * r * Xr - (r ^ 2 + y ^ 2) * dX) / Xr ^ 2, 0, 0;
     0, 0, 2 * r / Yy, 0;
     -((dX * y ^ 2 + Yy * (2 * r)) * (r ^ 2 + y ^ 2) - (Xr * y ^ 2 + Yy * r ^ 2) * (2 * r)) /
         (r ^ 2 + y ^ 2) ^ 2, 0, 0,
       ((Yy * (4 * r ^ 3) - dX * y ^ 4) * (r ^ 2 + y ^ 2) - (Yy * r ^ 4 - Xr * y ^ 4) * (2 * r)) /
         (r ^ 2 + y ^ 2) ^ 2]

/-- `y`-derivatives of the components of `carterG` (with `dY = Y' y`), in quotient-rule form. -/
noncomputable def carterGy (r y Xr Yy dY : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(dY * (r ^ 2 + y ^ 2) - (Yy - Xr) * (2 * y)) / (r ^ 2 + y ^ 2) ^ 2, 0, 0,
       -((Xr * (2 * y) + dY * r ^ 2) * (r ^ 2 + y ^ 2) - (Xr * y ^ 2 + Yy * r ^ 2) * (2 * y)) /
         (r ^ 2 + y ^ 2) ^ 2;
     0, 2 * y / Xr, 0, 0;
     0, 0, (2 * y * Yy - (r ^ 2 + y ^ 2) * dY) / Yy ^ 2, 0;
     -((Xr * (2 * y) + dY * r ^ 2) * (r ^ 2 + y ^ 2) - (Xr * y ^ 2 + Yy * r ^ 2) * (2 * y)) /
         (r ^ 2 + y ^ 2) ^ 2, 0, 0,
       ((dY * r ^ 4 - Xr * (4 * y ^ 3)) * (r ^ 2 + y ^ 2) - (Yy * r ^ 4 - Xr * y ^ 4) * (2 * y)) /
         (r ^ 2 + y ^ 2) ^ 2]

/-- The table `∂_λ g_{μν}`: zero for `λ = τ, ψ`, `carterGr` for `λ = r`, `carterGy` for
`λ = y`. -/
noncomputable def carterDG (r y Xr dX Yy dY : ℝ) (lam μ ν : Fin 4) : ℝ :=
  ![0, carterGr r y Xr dX Yy μ ν, carterGy r y Xr Yy dY μ ν, 0] lam

/-- First-kind Christoffel symbols of the canonical Carter metric,
`Γ_{σ, μν} = ½ (∂_μ g_{νσ} + ∂_ν g_{μσ} - ∂_σ g_{μν})`, from the table `carterDG`. -/
noncomputable def carterGamma (r y Xr dX Yy dY : ℝ) (σ μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * (carterDG r y Xr dX Yy dY μ ν σ + carterDG r y Xr dX Yy dY ν μ σ -
    carterDG r y Xr dX Yy dY σ μ ν)

/-- `carterG` is symmetric. -/
theorem carterG_isSymm (r y Xr Yy : ℝ) : (carterG r y Xr Yy).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `carterGInv` is a right inverse of `carterG` wherever `X, Y, Σ ≠ 0`. -/
theorem carterG_mul_inv {r y Xr Yy : ℝ} (hX : Xr ≠ 0) (hY : Yy ≠ 0) (hS : r ^ 2 + y ^ 2 ≠ 0) :
    carterG r y Xr Yy * carterGInv r y Xr Yy = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [carterG, carterGInv, Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp <;> ring

/-- Determinant of the canonical Carter metric: `det g = -Σ²`. -/
theorem carterG_det {r y Xr Yy : ℝ} (hX : Xr ≠ 0) (hY : Yy ≠ 0) (hS : r ^ 2 + y ^ 2 ≠ 0) :
    (carterG r y Xr Yy).det = -(r ^ 2 + y ^ 2) ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [carterG, Matrix.det_fin_three, Fin.succAbove]
  field_simp
  ring

/-! ## The chart and the metric -/

/-- The coordinate chart of the canonical Carter metric:
`{x | X (x 1) ≠ 0 ∧ Y (x 2) ≠ 0 ∧ (x 1)² + (x 2)² ≠ 0}`. -/
def carterDomain (X Y : ℝ → ℝ) : Set (Fin 4 → ℝ) :=
  {x | X (x 1) ≠ 0 ∧ Y (x 2) ≠ 0 ∧ x 1 ^ 2 + x 2 ^ 2 ≠ 0}

/-- The Carter chart is open when `X` and `Y` are continuous. -/
theorem isOpen_carterDomain {X Y : ℝ → ℝ} (hX : Continuous X) (hY : Continuous Y) :
    IsOpen (carterDomain X Y) := by
  have h1 : Continuous (fun x : Fin 4 → ℝ => x 1) := continuous_apply 1
  have h2 : Continuous (fun x : Fin 4 → ℝ => x 2) := continuous_apply 2
  have hc : IsOpen ({0}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
  exact (hc.preimage (hX.comp h1)).inter ((hc.preimage (hY.comp h2)).inter
    (hc.preimage ((h1.pow 2).add (h2.pow 2))))

/-- **The off-shell canonical Carter metric** with structure functions `X(r)`, `Y(y)`:
`g = -X/Σ (dτ + y²dψ)² + Y/Σ (dτ - r²dψ)² + Σ/X dr² + Σ/Y dy²`, `Σ = r² + y²`, in coordinates
`(τ, r, y, ψ)`, on the chart `carterDomain X Y`. -/
noncomputable def carterMetric (X Y : ℝ → ℝ) (hX : ContDiff ℝ 2 X) (hY : ContDiff ℝ 2 Y) :
    MetricField 4 where
  domain := carterDomain X Y
  isOpen_domain := isOpen_carterDomain hX.continuous hY.continuous
  val x := carterG (x 1) (x 2) (X (x 1)) (Y (x 2))
  symm x _ := carterG_isSymm _ _ _ _
  det_ne_zero x hx := by
    have h := congrArg Matrix.det (carterG_mul_inv hx.1 hx.2.1 hx.2.2)
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h

section Metric

variable {X Y : ℝ → ℝ} (hX : ContDiff ℝ 2 X) (hY : ContDiff ℝ 2 Y)

/-- The components of `carterMetric` are `carterG` evaluated at the point. -/
theorem carterMetric_val (x : Fin 4 → ℝ) :
    (carterMetric X Y hX hY).val x = carterG (x 1) (x 2) (X (x 1)) (Y (x 2)) := rfl

/-- The chart of `carterMetric` is `carterDomain X Y`. -/
theorem carterMetric_domain : (carterMetric X Y hX hY).domain = carterDomain X Y := rfl

/-- `g_{ττ} = (Y - X) / Σ`. -/
theorem carterMetric_val_00 (x : Fin 4 → ℝ) :
    (carterMetric X Y hX hY).val x 0 0 = (Y (x 2) - X (x 1)) / (x 1 ^ 2 + x 2 ^ 2) := rfl

/-- `g_{τψ} = -(X y² + Y r²) / Σ`. -/
theorem carterMetric_val_03 (x : Fin 4 → ℝ) :
    (carterMetric X Y hX hY).val x 0 3 =
      -(X (x 1) * x 2 ^ 2 + Y (x 2) * x 1 ^ 2) / (x 1 ^ 2 + x 2 ^ 2) := rfl

/-- `g_{ψψ} = (Y r⁴ - X y⁴) / Σ`. -/
theorem carterMetric_val_33 (x : Fin 4 → ℝ) :
    (carterMetric X Y hX hY).val x 3 3 =
      (Y (x 2) * x 1 ^ 4 - X (x 1) * x 2 ^ 4) / (x 1 ^ 2 + x 2 ^ 2) := rfl

/-- `g_{rr} = Σ / X`. -/
theorem carterMetric_val_11 (x : Fin 4 → ℝ) :
    (carterMetric X Y hX hY).val x 1 1 = (x 1 ^ 2 + x 2 ^ 2) / X (x 1) := rfl

/-- `g_{yy} = Σ / Y`. -/
theorem carterMetric_val_22 (x : Fin 4 → ℝ) :
    (carterMetric X Y hX hY).val x 2 2 = (x 1 ^ 2 + x 2 ^ 2) / Y (x 2) := rfl

/-- `det g = -Σ²` on the chart. -/
theorem carterMetric_det {x : Fin 4 → ℝ} (hx : x ∈ (carterMetric X Y hX hY).domain) :
    ((carterMetric X Y hX hY).val x).det = -(x 1 ^ 2 + x 2 ^ 2) ^ 2 :=
  carterG_det hx.1 hx.2.1 hx.2.2

/-- **Closed-form inverse metric** on the chart. -/
theorem carterMetric_inv {x : Fin 4 → ℝ} (hx : x ∈ (carterMetric X Y hX hY).domain) :
    (carterMetric X Y hX hY).inv x = carterGInv (x 1) (x 2) (X (x 1)) (Y (x 2)) :=
  Matrix.inv_eq_right_inv (carterG_mul_inv hx.1 hx.2.1 hx.2.2)

/-- The canonical Carter metric is `C²` on its chart. -/
theorem carterMetric_isSmooth : (carterMetric X Y hX hY).IsSmooth 2 := by
  have hXn : ∀ x ∈ carterDomain X Y, X (x 1) ≠ 0 := fun x hx => hx.1
  have hYn : ∀ x ∈ carterDomain X Y, Y (x 2) ≠ 0 := fun x hx => hx.2.1
  have hSn : ∀ x ∈ carterDomain X Y, x 1 ^ 2 + x 2 ^ 2 ≠ 0 := fun x hx => hx.2.2
  intro μ ν
  simp only [carterMetric_val, carterMetric_domain]
  fin_cases μ <;> fin_cases ν <;> simp [carterG] <;> fun_prop (disch := assumption)

end Metric

/-! ## Partial derivatives -/

/-- Partial derivatives of a differentiable function `x ↦ F (x 1) (x 2)` of `(r, y)` only:
`∂_τ = ∂_ψ = 0`, and `∂_r`, `∂_y` are the one-variable derivatives. -/
theorem partialDeriv_fun_ry {F : ℝ → ℝ → ℝ} {x : Fin 4 → ℝ} {dr dy : ℝ}
    (hf : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => F (y 1) (y 2)) x)
    (hr : HasDerivAt (fun r => F r (x 2)) dr (x 1))
    (hy : HasDerivAt (fun t => F (x 1) t) dy (x 2)) (lam : Fin 4) :
    partialDeriv lam (fun y : Fin 4 → ℝ => F (y 1) (y 2)) x = ![0, dr, dy, 0] lam := by
  fin_cases lam
  · exact partialDeriv_r_th_zero hf
  · exact partialDeriv_r_th_one hf hr
  · exact partialDeriv_r_th_two hf hy
  · exact partialDeriv_r_th_three hf

/-- `r`-derivatives of the components of `carterG` along `s ↦ carterG s y (X s) Yy`. -/
theorem carterG_hasDerivAt_r {X : ℝ → ℝ} {r y Yy : ℝ} (hXd : DifferentiableAt ℝ X r)
    (hXr : X r ≠ 0) (hS : r ^ 2 + y ^ 2 ≠ 0) (μ ν : Fin 4) :
    HasDerivAt (fun s => carterG s y (X s) Yy μ ν) (carterGr r y (X r) (deriv X r) Yy μ ν) r := by
  have hXh : HasDerivAt X (deriv X r) r := hXd.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have h4 : HasDerivAt (fun s : ℝ => s ^ 4) (4 * r ^ 3) r := by simpa using hasDerivAt_pow 4 r
  have hP : HasDerivAt (fun s : ℝ => s ^ 2 + y ^ 2) (2 * r) r := h2.add_const _
  have h03 : HasDerivAt (fun s => -(X s * y ^ 2 + Yy * s ^ 2) / (s ^ 2 + y ^ 2))
      (carterGr r y (X r) (deriv X r) Yy 0 3) r :=
    (((hXh.mul_const (y ^ 2)).add (h2.const_mul Yy)).neg.div hP hS).congr_deriv
      (by simp [carterGr]; ring)
  fin_cases μ <;> fin_cases ν
  · exact (((hasDerivAt_const r Yy).sub hXh).div hP hS).congr_deriv (by simp [carterGr])
  · exact hasDerivAt_const r (0 : ℝ)
  · exact hasDerivAt_const r (0 : ℝ)
  · exact h03
  · exact hasDerivAt_const r (0 : ℝ)
  · exact hP.div hXh hXr
  · exact hasDerivAt_const r (0 : ℝ)
  · exact hasDerivAt_const r (0 : ℝ)
  · exact hasDerivAt_const r (0 : ℝ)
  · exact hasDerivAt_const r (0 : ℝ)
  · exact hP.div_const Yy
  · exact hasDerivAt_const r (0 : ℝ)
  · exact h03
  · exact hasDerivAt_const r (0 : ℝ)
  · exact hasDerivAt_const r (0 : ℝ)
  · exact ((h4.const_mul Yy).sub (hXh.mul_const (y ^ 4))).div hP hS

/-- `y`-derivatives of the components of `carterG` along `t ↦ carterG r t Xr (Y t)`. -/
theorem carterG_hasDerivAt_y {Y : ℝ → ℝ} {r y Xr : ℝ} (hYd : DifferentiableAt ℝ Y y)
    (hYy : Y y ≠ 0) (hS : r ^ 2 + y ^ 2 ≠ 0) (μ ν : Fin 4) :
    HasDerivAt (fun t => carterG r t Xr (Y t) μ ν) (carterGy r y Xr (Y y) (deriv Y y) μ ν) y := by
  have hYh : HasDerivAt Y (deriv Y y) y := hYd.hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  have h4 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * y ^ 3) y := by simpa using hasDerivAt_pow 4 y
  have hQ : HasDerivAt (fun t : ℝ => r ^ 2 + t ^ 2) (2 * y) y := h2.const_add _
  have h03 : HasDerivAt (fun t => -(Xr * t ^ 2 + Y t * r ^ 2) / (r ^ 2 + t ^ 2))
      (carterGy r y Xr (Y y) (deriv Y y) 0 3) y :=
    (((h2.const_mul Xr).add (hYh.mul_const (r ^ 2))).neg.div hQ hS).congr_deriv
      (by simp [carterGy]; ring)
  fin_cases μ <;> fin_cases ν
  · exact ((hYh.sub_const Xr).div hQ hS)
  · exact hasDerivAt_const y (0 : ℝ)
  · exact hasDerivAt_const y (0 : ℝ)
  · exact h03
  · exact hasDerivAt_const y (0 : ℝ)
  · exact hQ.div_const Xr
  · exact hasDerivAt_const y (0 : ℝ)
  · exact hasDerivAt_const y (0 : ℝ)
  · exact hasDerivAt_const y (0 : ℝ)
  · exact hasDerivAt_const y (0 : ℝ)
  · exact hQ.div hYh hYy
  · exact hasDerivAt_const y (0 : ℝ)
  · exact h03
  · exact hasDerivAt_const y (0 : ℝ)
  · exact hasDerivAt_const y (0 : ℝ)
  · exact ((hYh.mul_const (r ^ 4)).sub (h4.const_mul Xr)).div hQ hS

section Calculus

variable {X Y : ℝ → ℝ} (hX : ContDiff ℝ 2 X) (hY : ContDiff ℝ 2 Y)

/-- **Partial derivatives of the metric components**: `∂_λ g_{μν} = carterDG … λ μ ν`, i.e.
`∂_τ g = ∂_ψ g = 0`, `∂_r g = carterGr`, `∂_y g = carterGy`, evaluated at
`(r, y, X r, X' r, Y y, Y' y)`. -/
theorem carterMetric_partialDeriv {x : Fin 4 → ℝ} (hx : x ∈ (carterMetric X Y hX hY).domain)
    (lam μ ν : Fin 4) :
    partialDeriv lam (fun y => (carterMetric X Y hX hY).val y μ ν) x =
      carterDG (x 1) (x 2) (X (x 1)) (deriv X (x 1)) (Y (x 2)) (deriv Y (x 2)) lam μ ν := by
  have hd := (carterMetric X Y hX hY).differentiableAt_val hx (by norm_num)
    (carterMetric_isSmooth hX hY) μ ν
  simp only [carterMetric_val] at hd ⊢
  exact partialDeriv_fun_ry (F := fun r t => carterG r t (X r) (Y t) μ ν) hd
    (carterG_hasDerivAt_r (hX.differentiable (by norm_num) _) hx.1 hx.2.2 μ ν)
    (carterG_hasDerivAt_y (hY.differentiable (by norm_num) _) hx.2.1 hx.2.2 μ ν) lam

/-- **First-kind Christoffel symbols** of the canonical Carter metric in closed form. -/
theorem carterMetric_christoffelLower {x : Fin 4 → ℝ}
    (hx : x ∈ (carterMetric X Y hX hY).domain) (σ μ ν : Fin 4) :
    (carterMetric X Y hX hY).christoffelLower σ μ ν x =
      carterGamma (x 1) (x 2) (X (x 1)) (deriv X (x 1)) (Y (x 2)) (deriv Y (x 2)) σ μ ν := by
  unfold MetricField.christoffelLower carterGamma
  simp only [carterMetric_partialDeriv hX hY hx]

/-- The stationary coordinate field `∂_τ` is a Killing vector of the canonical Carter metric. -/
theorem carterMetric_isKillingAt_tau {x : Fin 4 → ℝ}
    (hx : x ∈ (carterMetric X Y hX hY).domain) :
    (carterMetric X Y hX hY).IsKillingAt
      (fun _ => Pi.single (M := fun _ : Fin 4 => ℝ) 0 1) x :=
  (carterMetric X Y hX hY).coordBasis_isKillingAt hx 0
    (fun μ ν => by rw [carterMetric_partialDeriv hX hY hx]; rfl)

/-- The axial coordinate field `∂_ψ` is a Killing vector of the canonical Carter metric. -/
theorem carterMetric_isKillingAt_psi {x : Fin 4 → ℝ}
    (hx : x ∈ (carterMetric X Y hX hY).domain) :
    (carterMetric X Y hX hY).IsKillingAt
      (fun _ => Pi.single (M := fun _ : Fin 4 => ℝ) 3 1) x :=
  (carterMetric X Y hX hY).coordBasis_isKillingAt hx 3
    (fun μ ν => by rw [carterMetric_partialDeriv hX hY hx]; rfl)

end Calculus

/-! ## Specialisations: Kerr, Kerr–Newman, Kerr–NUT–(A)dS -/

/-- Kerr structure function `X(r) = r² - 2 M r + a²` (the Boyer–Lindquist `Δ`). -/
def carterKerrX (M a : ℝ) (r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2

/-- Kerr structure function `Y(y) = a² - y²` (with `y = a cos θ`). -/
def carterKerrY (a : ℝ) (y : ℝ) : ℝ := a ^ 2 - y ^ 2

/-- Kerr–Newman structure function `X(r) = r² - 2 M r + a² + Q²`. -/
def carterKerrNewmanX (M a Q : ℝ) (r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2 + Q ^ 2

/-- Four-dimensional Kerr–NUT–(A)dS structure function, parametrised by the cosmological constant
`Λ` (any sign): `X(r) = (r² + a²)(1 - Λ r²/3) - 2 M r`. This is FKK (3.17),
`X = (r² + a²)(1 + r²/ℓ²) - 2 M r`, with `Λ = -3/ℓ²`; `Λ = 0`, `N = 0` is Kerr. -/
noncomputable def carterKerrNUTAdSX (M a Λ : ℝ) (r : ℝ) : ℝ :=
  (r ^ 2 + a ^ 2) * (1 - Λ * r ^ 2 / 3) - 2 * M * r

/-- Four-dimensional Kerr–NUT–(A)dS structure function with NUT parameter `N` and cosmological
constant `Λ`: `Y(y) = (a² - y²)(1 + Λ y²/3) + 2 N y` (FKK (3.17) with `Λ = -3/ℓ²`). -/
noncomputable def carterKerrNUTAdSY (a Λ N : ℝ) (y : ℝ) : ℝ :=
  (a ^ 2 - y ^ 2) * (1 + Λ * y ^ 2 / 3) + 2 * N * y

/-- The Kerr `X` is `C²`. -/
theorem contDiff_carterKerrX (M a : ℝ) : ContDiff ℝ 2 (carterKerrX M a) := by
  unfold carterKerrX; fun_prop

/-- The Kerr `Y` is `C²`. -/
theorem contDiff_carterKerrY (a : ℝ) : ContDiff ℝ 2 (carterKerrY a) := by
  unfold carterKerrY; fun_prop

/-- The Kerr–Newman `X` is `C²`. -/
theorem contDiff_carterKerrNewmanX (M a Q : ℝ) : ContDiff ℝ 2 (carterKerrNewmanX M a Q) := by
  unfold carterKerrNewmanX; fun_prop

/-- The Kerr–NUT–(A)dS `X` is `C²`. -/
theorem contDiff_carterKerrNUTAdSX (M a Λ : ℝ) : ContDiff ℝ 2 (carterKerrNUTAdSX M a Λ) := by
  unfold carterKerrNUTAdSX; fun_prop

/-- The Kerr–NUT–(A)dS `Y` is `C²`. -/
theorem contDiff_carterKerrNUTAdSY (a Λ N : ℝ) : ContDiff ℝ 2 (carterKerrNUTAdSY a Λ N) := by
  unfold carterKerrNUTAdSY; fun_prop

/-- At `Λ = 0` the Kerr–NUT–(A)dS `X` is the Kerr `X`. -/
theorem carterKerrNUTAdSX_zero (M a : ℝ) : carterKerrNUTAdSX M a 0 = carterKerrX M a := by
  funext r; unfold carterKerrNUTAdSX carterKerrX; ring

/-- At `Λ = 0`, `N = 0` the Kerr–NUT–(A)dS `Y` is the Kerr `Y`. -/
theorem carterKerrNUTAdSY_zero (a : ℝ) : carterKerrNUTAdSY a 0 0 = carterKerrY a := by
  funext y; unfold carterKerrNUTAdSY carterKerrY; ring
/-- The Kerr metric in canonical Carter coordinates `(τ, r, y, ψ)`
(`τ = t - a φ`, `y = a cos θ`, `ψ = φ / a` relative to Boyer–Lindquist, `a ≠ 0`).

Its pullback under `kerrToCarter a` is the verified `kerrMetric M a` on `kerrDomain M a`
(`carterKerrPullback_val`, `Solutions/CarterMetricKerrPullback.lean`); the hidden symmetries are
transported to `kerrMetric` in `Solutions/CarterMetricKerrTower.lean`. -/
noncomputable def carterKerrMetric (M a : ℝ) : MetricField 4 :=
  carterMetric (carterKerrX M a) (carterKerrY a) (contDiff_carterKerrX M a)
    (contDiff_carterKerrY a)

/-- The Kerr–Newman metric in canonical Carter coordinates. -/
noncomputable def carterKerrNewmanMetric (M a Q : ℝ) : MetricField 4 :=
  carterMetric (carterKerrNewmanX M a Q) (carterKerrY a) (contDiff_carterKerrNewmanX M a Q)
    (contDiff_carterKerrY a)

/-- The four-dimensional Kerr–NUT–(A)dS metric in canonical Carter coordinates. -/
noncomputable def carterKerrNUTAdSMetric (M a Λ N : ℝ) : MetricField 4 :=
  carterMetric (carterKerrNUTAdSX M a Λ) (carterKerrNUTAdSY a Λ N) (contDiff_carterKerrNUTAdSX M a Λ)
    (contDiff_carterKerrNUTAdSY a Λ N)

end PseudoRiemannian
