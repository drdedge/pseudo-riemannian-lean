import PseudoRiemannian.Solutions.CarterMetric
import PseudoRiemannian.Symmetry.KillingYano

/-!
# The hidden-symmetry tower of the off-shell canonical Carter metric

For the canonical Carter metric `carterMetric X Y hX hY` (arbitrary `C²` structure functions
`X(r)`, `Y(y)`, no field equations) we formalise the complete tower of hidden symmetries
(Frolov–Krtouš–Kubizňák, Living Rev. Relativ. 20 (2017) 6):

1. the potential `b = ½[(y² - r²) dτ - r² y² dψ]` and the principal tensor `h = db`
   (`carterPrincipal_eq_exteriorDeriv`);
2. `h` is a closed conformal Killing–Yano 2-form with `ξ = ∂_τ`, i.e. `ξ_b = g_{bτ}`
   (`carterMetric_isClosedCKYAt_principal`);
3. the 2-form `f`, given by explicit components (in FKK it is the Hodge dual `*h`; that duality
   is not formalised here, there being no Hodge star in the library), is a Killing–Yano 2-form
   (`carterMetric_isKillingYanoAt`);
4. Carter's tensor `K` is a Killing tensor (`carterMetric_isKillingTensorAt`), equal to the
   Killing–Yano square of `f` (`carterKilling_eq_kySquare`) and to
   `kySquare h - ½ (h_{ab} h^{ab}) g` (`carterKilling_eq_kySquare_principal`);
5. Carter's constant `K_{ab} γ'^a γ'^b`, the energy `g(∂_τ, γ')` and the angular momentum
   `g(∂_ψ, γ')` are conserved along every `C²` geodesic (`carterMetric_carterConstant_const`,
   `carterMetric_energy_const`, `carterMetric_angularMomentum_const`);
6. an annihilating quartic for the principal tensor: `H = g⁻¹ h` satisfies
   `H⁴ - (r² - y²) H² - r² y² = 0` (consistent with eigenvalues `±r`, `±i y`) and `h_{ab} h^{ab} = 2 (y² - r²)`
   (`carterMetric_principal_quartic`, `carterMetric_principal_sq`);
7. the Kerr specialisations of the main statements.

## Method

All covariant derivatives are computed inverse-free with
`MetricField.covDerivTensor02_eq_lower`: each tensor `T` is supplied with an explicit mixed
version `L = g⁻¹ T` (checked by `g L = T`), so only the first-kind Christoffel symbols
`carterGamma` of `CarterMetric.lean` enter. The resulting identities are rational-function
identities in the six real variables `r, y, X r, X' r, Y y, Y' y` (`carter_ccky_alg`,
`carter_ky_alg`, `carter_killing_alg`), proved by exhaustive index evaluation.
-/

namespace PseudoRiemannian

open scoped ContDiff

/-! ## Algebraic tables -/

/-- The potential 1-form `b = ½[(y² - r²) dτ - r² y² dψ]` of the principal tensor. -/
noncomputable def carterB (r y : ℝ) : Fin 4 → ℝ :=
  ![(y ^ 2 - r ^ 2) / 2, 0, 0, -(r ^ 2 * y ^ 2) / 2]

/-- Principal tensor `h_{ab}` of the canonical Carter metric (independent of `X, Y`):
`h = r dτ∧dr - y dτ∧dy - r y² dr∧dψ - r² y dy∧dψ`. -/
def carterH (r y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, r, -y, 0;
     -r, 0, 0, -(r * y ^ 2);
     y, 0, 0, -(r ^ 2 * y);
     0, r * y ^ 2, r ^ 2 * y, 0]

/-- `∂_r h_{ab}`. -/
def carterHr (r y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     -1, 0, 0, -y ^ 2;
     0, 0, 0, -(2 * r * y);
     0, y ^ 2, 2 * r * y, 0]

/-- `∂_y h_{ab}`. -/
def carterHy (r y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, -1, 0;
     0, 0, 0, -(2 * r * y);
     1, 0, 0, -r ^ 2;
     0, 2 * r * y, r ^ 2, 0]

/-- Mixed principal tensor `h^a_b = g^{ac} h_{cb}`. -/
noncomputable def carterHMix (r y Xr Yy : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -r ^ 3 / Xr, -y ^ 3 / Yy, 0;
     -(Xr * r) / (r ^ 2 + y ^ 2), 0, 0, -(Xr * r * y ^ 2) / (r ^ 2 + y ^ 2);
     Yy * y / (r ^ 2 + y ^ 2), 0, 0, -(Yy * r ^ 2 * y) / (r ^ 2 + y ^ 2);
     0, -r / Xr, y / Yy, 0]

/-- The square `H² = (g⁻¹ h)²` of the mixed principal tensor (polynomial). -/
def carterH2 (r y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![r ^ 2 - y ^ 2, 0, 0, r ^ 2 * y ^ 2;
     0, r ^ 2, 0, 0;
     0, 0, -y ^ 2, 0;
     1, 0, 0, 0]

/-- The Killing–Yano 2-form `f = *h`:
`f = -y dτ∧dr - r dτ∧dy + y³ dr∧dψ - r³ dy∧dψ`. -/
def carterF (r y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -y, -r, 0;
     y, 0, 0, y ^ 3;
     r, 0, 0, -r ^ 3;
     0, -y ^ 3, r ^ 3, 0]

/-- `∂_r f_{ab}`. -/
def carterFr (r _y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, -1, 0;
     0, 0, 0, 0;
     1, 0, 0, -(3 * r ^ 2);
     0, 0, 3 * r ^ 2, 0]

/-- `∂_y f_{ab}`. -/
def carterFy (_r y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0;
     1, 0, 0, 3 * y ^ 2;
     0, 0, 0, 0;
     0, -(3 * y ^ 2), 0, 0]

/-- Mixed Killing–Yano form `f^a_b = g^{ac} f_{cb}`. -/
noncomputable def carterFMix (r y Xr Yy : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, r ^ 2 * y / Xr, -(r * y ^ 2) / Yy, 0;
     Xr * y / (r ^ 2 + y ^ 2), 0, 0, Xr * y ^ 3 / (r ^ 2 + y ^ 2);
     Yy * r / (r ^ 2 + y ^ 2), 0, 0, -(Yy * r ^ 3) / (r ^ 2 + y ^ 2);
     0, y / Xr, r / Yy, 0]

/-- Carter's Killing tensor
`K = X y²/Σ (dτ + y²dψ)² + Y r²/Σ (dτ - r²dψ)² - y²Σ/X dr² + r²Σ/Y dy²`. -/
noncomputable def carterK (r y Xr Yy : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(Xr * y ^ 2 + Yy * r ^ 2) / (r ^ 2 + y ^ 2), 0, 0,
       (Xr * y ^ 4 - Yy * r ^ 4) / (r ^ 2 + y ^ 2);
     0, -(y ^ 2 * (r ^ 2 + y ^ 2)) / Xr, 0, 0;
     0, 0, r ^ 2 * (r ^ 2 + y ^ 2) / Yy, 0;
     (Xr * y ^ 4 - Yy * r ^ 4) / (r ^ 2 + y ^ 2), 0, 0,
       (Xr * y ^ 6 + Yy * r ^ 6) / (r ^ 2 + y ^ 2)]

/-- `∂_r K_{ab}` (quotient-rule form, `dX = X' r`). -/
noncomputable def carterKr (r y Xr dX Yy : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![((dX * y ^ 2 + Yy * (2 * r)) * (r ^ 2 + y ^ 2) - (Xr * y ^ 2 + Yy * r ^ 2) * (2 * r)) /
       (r ^ 2 + y ^ 2) ^ 2, 0, 0,
     ((dX * y ^ 4 - Yy * (4 * r ^ 3)) * (r ^ 2 + y ^ 2) - (Xr * y ^ 4 - Yy * r ^ 4) * (2 * r)) /
       (r ^ 2 + y ^ 2) ^ 2;
     0, (-(y ^ 2 * (2 * r)) * Xr - -(y ^ 2 * (r ^ 2 + y ^ 2)) * dX) / Xr ^ 2, 0, 0;
     0, 0, (2 * r * (r ^ 2 + y ^ 2) + r ^ 2 * (2 * r)) / Yy, 0;
     ((dX * y ^ 4 - Yy * (4 * r ^ 3)) * (r ^ 2 + y ^ 2) - (Xr * y ^ 4 - Yy * r ^ 4) * (2 * r)) /
       (r ^ 2 + y ^ 2) ^ 2, 0, 0,
     ((dX * y ^ 6 + Yy * (6 * r ^ 5)) * (r ^ 2 + y ^ 2) - (Xr * y ^ 6 + Yy * r ^ 6) * (2 * r)) /
       (r ^ 2 + y ^ 2) ^ 2]

/-- `∂_y K_{ab}` (quotient-rule form, `dY = Y' y`). -/
noncomputable def carterKy (r y Xr Yy dY : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![((Xr * (2 * y) + dY * r ^ 2) * (r ^ 2 + y ^ 2) - (Xr * y ^ 2 + Yy * r ^ 2) * (2 * y)) /
       (r ^ 2 + y ^ 2) ^ 2, 0, 0,
     ((Xr * (4 * y ^ 3) - dY * r ^ 4) * (r ^ 2 + y ^ 2) - (Xr * y ^ 4 - Yy * r ^ 4) * (2 * y)) /
       (r ^ 2 + y ^ 2) ^ 2;
     0, -(2 * y * (r ^ 2 + y ^ 2) + y ^ 2 * (2 * y)) / Xr, 0, 0;
     0, 0, (r ^ 2 * (2 * y) * Yy - r ^ 2 * (r ^ 2 + y ^ 2) * dY) / Yy ^ 2, 0;
     ((Xr * (4 * y ^ 3) - dY * r ^ 4) * (r ^ 2 + y ^ 2) - (Xr * y ^ 4 - Yy * r ^ 4) * (2 * y)) /
       (r ^ 2 + y ^ 2) ^ 2, 0, 0,
     ((Xr * (6 * y ^ 5) + dY * r ^ 6) * (r ^ 2 + y ^ 2) - (Xr * y ^ 6 + Yy * r ^ 6) * (2 * y)) /
       (r ^ 2 + y ^ 2) ^ 2]

/-- Mixed Carter tensor `K^a_b = g^{ac} K_{cb}` (polynomial; equal to `(r² - y²) 1 - H²`). -/
def carterKMix (r y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, -(r ^ 2 * y ^ 2);
     0, -y ^ 2, 0, 0;
     0, 0, r ^ 2, 0;
     -1, 0, 0, r ^ 2 - y ^ 2]

/-- Inverse-free covariant derivative expression
`∂_c T_{ab} - Γ_{e,ca} L^e_b - Γ_{e,cb} R^e_a` for a tensor with partial-derivative tables
`Tr = ∂_r T`, `Ty = ∂_y T` and mixed versions `L`, `R`. -/
noncomputable def carterNabla (r y Xr dX Yy dY : ℝ) (Tr Ty L R : Matrix (Fin 4) (Fin 4) ℝ)
    (c a b : Fin 4) : ℝ :=
  ![0, Tr a b, Ty a b, 0] c -
    ∑ e : Fin 4, carterGamma r y Xr dX Yy dY e c a * L e b -
    ∑ e : Fin 4, carterGamma r y Xr dX Yy dY e c b * R e a

/-! ## Algebraic identities -/

/-- `h` is antisymmetric. -/
theorem carterH_antisymm (r y : ℝ) (a b : Fin 4) : carterH r y a b = -carterH r y b a := by
  fin_cases a <;> fin_cases b <;> simp [carterH]

/-- `f` is antisymmetric. -/
theorem carterF_antisymm (r y : ℝ) (a b : Fin 4) : carterF r y a b = -carterF r y b a := by
  fin_cases a <;> fin_cases b <;> simp [carterF]

/-- `K` is symmetric. -/
theorem carterK_symm (r y Xr Yy : ℝ) (a b : Fin 4) : carterK r y Xr Yy a b = carterK r y Xr Yy b a := by
  fin_cases a <;> fin_cases b <;> rfl

/-- Lowering the mixed principal tensor: `g_{de} h^e_b = h_{db}`. -/
theorem carterG_mul_HMix {r y Xr Yy : ℝ} (hX : Xr ≠ 0) (hY : Yy ≠ 0) (hS : r ^ 2 + y ^ 2 ≠ 0)
    (d b : Fin 4) :
    ∑ e : Fin 4, carterG r y Xr Yy d e * carterHMix r y Xr Yy e b = carterH r y d b := by
  fin_cases d <;> fin_cases b <;>
    simp [carterG, carterHMix, carterH, Fin.sum_univ_four] <;> field_simp <;> ring

/-- Lowering the mixed Killing–Yano form: `g_{de} f^e_b = f_{db}`. -/
theorem carterG_mul_FMix {r y Xr Yy : ℝ} (hX : Xr ≠ 0) (hY : Yy ≠ 0) (hS : r ^ 2 + y ^ 2 ≠ 0)
    (d b : Fin 4) :
    ∑ e : Fin 4, carterG r y Xr Yy d e * carterFMix r y Xr Yy e b = carterF r y d b := by
  fin_cases d <;> fin_cases b <;>
    simp [carterG, carterFMix, carterF, Fin.sum_univ_four] <;> field_simp <;> ring

/-- Lowering the mixed Carter tensor: `g_{de} K^e_b = K_{db}`. -/
theorem carterG_mul_KMix {r y Xr Yy : ℝ} (hX : Xr ≠ 0) (hY : Yy ≠ 0) (hS : r ^ 2 + y ^ 2 ≠ 0)
    (d b : Fin 4) :
    ∑ e : Fin 4, carterG r y Xr Yy d e * carterKMix r y e b = carterK r y Xr Yy d b := by
  fin_cases d <;> fin_cases b <;>
    simp [carterG, carterKMix, carterK, Fin.sum_univ_four] <;> field_simp <;> ring

/-- Closed CKY identity in algebraic form: `∇_c h_{ab} = g_{ca} g_{bτ} - g_{cb} g_{aτ}`. -/
theorem carter_ccky_alg {r y Xr dX Yy dY : ℝ} (hX : Xr ≠ 0) (hY : Yy ≠ 0)
    (hS : r ^ 2 + y ^ 2 ≠ 0) (c a b : Fin 4) :
    carterNabla r y Xr dX Yy dY (carterHr r y) (carterHy r y) (carterHMix r y Xr Yy)
      (-carterHMix r y Xr Yy) c a b =
    carterG r y Xr Yy c a * carterG r y Xr Yy b 0 -
      carterG r y Xr Yy c b * carterG r y Xr Yy a 0 := by
  fin_cases c <;> fin_cases a <;> fin_cases b <;>
    simp [carterNabla, Fin.sum_univ_four, carterGamma, carterDG, carterGr, carterGy, carterHMix,
      carterHr, carterHy, carterG] <;> field_simp <;> ring

/-- The Killing–Yano expression `∇_a f_{bc} + ∇_b f_{ac}` in algebraic form. -/
private noncomputable def carterKYExpr (r y Xr dX Yy dY : ℝ) (a b c : Fin 4) : ℝ :=
  carterNabla r y Xr dX Yy dY (carterFr r y) (carterFy r y) (carterFMix r y Xr Yy)
      (-carterFMix r y Xr Yy) a b c +
    carterNabla r y Xr dX Yy dY (carterFr r y) (carterFy r y) (carterFMix r y Xr Yy)
      (-carterFMix r y Xr Yy) b a c

/-- The Killing expression `∇_a K_{bc} + ∇_b K_{ca} + ∇_c K_{ab}` in algebraic form. -/
private noncomputable def carterKillingExpr (r y Xr dX Yy dY : ℝ) (a b c : Fin 4) : ℝ :=
  carterNabla r y Xr dX Yy dY (carterKr r y Xr dX Yy) (carterKy r y Xr Yy dY) (carterKMix r y)
      (carterKMix r y) a b c +
    carterNabla r y Xr dX Yy dY (carterKr r y Xr dX Yy) (carterKy r y Xr Yy dY)
      (carterKMix r y) (carterKMix r y) b c a +
    carterNabla r y Xr dX Yy dY (carterKr r y Xr dX Yy) (carterKy r y Xr Yy dY)
      (carterKMix r y) (carterKMix r y) c a b

section Slices

variable {r y Xr dX Yy dY : ℝ} (hX : Xr ≠ 0) (hY : Yy ≠ 0) (hS : r ^ 2 + y ^ 2 ≠ 0)
include hX hY hS

private theorem carterKYExpr_zero_0 (b c : Fin 4) :
    carterKYExpr r y Xr dX Yy dY 0 b c = 0 := by
  fin_cases b <;> fin_cases c <;>
    simp [carterKYExpr, carterNabla, Fin.sum_univ_four, carterGamma, carterDG, carterGr,
      carterGy, carterFMix, carterFr, carterFy] <;> field_simp <;> ring

private theorem carterKYExpr_zero_1 (b c : Fin 4) :
    carterKYExpr r y Xr dX Yy dY 1 b c = 0 := by
  fin_cases b <;> fin_cases c <;>
    simp [carterKYExpr, carterNabla, Fin.sum_univ_four, carterGamma, carterDG, carterGr,
      carterGy, carterFMix, carterFr, carterFy] <;> field_simp <;> ring

private theorem carterKYExpr_zero_2 (b c : Fin 4) :
    carterKYExpr r y Xr dX Yy dY 2 b c = 0 := by
  fin_cases b <;> fin_cases c <;>
    simp [carterKYExpr, carterNabla, Fin.sum_univ_four, carterGamma, carterDG, carterGr,
      carterGy, carterFMix, carterFr, carterFy] <;> field_simp <;> ring

private theorem carterKYExpr_zero_3 (b c : Fin 4) :
    carterKYExpr r y Xr dX Yy dY 3 b c = 0 := by
  fin_cases b <;> fin_cases c <;>
    simp [carterKYExpr, carterNabla, Fin.sum_univ_four, carterGamma, carterDG, carterGr,
      carterGy, carterFMix, carterFr, carterFy] <;> field_simp <;> ring

omit hX hY in
private theorem carterKillingExpr_zero_0 (b c : Fin 4) :
    carterKillingExpr r y Xr dX Yy dY 0 b c = 0 := by
  fin_cases b <;> fin_cases c <;>
    simp [carterKillingExpr, carterNabla, Fin.sum_univ_four, carterGamma, carterDG, carterGr,
      carterGy, carterKMix, carterKr, carterKy] <;> field_simp <;> ring

private theorem carterKillingExpr_zero_1 (b c : Fin 4) :
    carterKillingExpr r y Xr dX Yy dY 1 b c = 0 := by
  fin_cases b <;> fin_cases c <;>
    simp [carterKillingExpr, carterNabla, Fin.sum_univ_four, carterGamma, carterDG, carterGr,
      carterGy, carterKMix, carterKr, carterKy] <;> field_simp <;> ring

private theorem carterKillingExpr_zero_2 (b c : Fin 4) :
    carterKillingExpr r y Xr dX Yy dY 2 b c = 0 := by
  fin_cases b <;> fin_cases c <;>
    simp [carterKillingExpr, carterNabla, Fin.sum_univ_four, carterGamma, carterDG, carterGr,
      carterGy, carterKMix, carterKr, carterKy] <;> field_simp <;> ring

omit hX hY in
private theorem carterKillingExpr_zero_3 (b c : Fin 4) :
    carterKillingExpr r y Xr dX Yy dY 3 b c = 0 := by
  fin_cases b <;> fin_cases c <;>
    simp [carterKillingExpr, carterNabla, Fin.sum_univ_four, carterGamma, carterDG, carterGr,
      carterGy, carterKMix, carterKr, carterKy] <;> field_simp <;> ring

end Slices

/-- Killing–Yano identity in algebraic form: `∇_a f_{bc} + ∇_b f_{ac} = 0`. -/
theorem carter_ky_alg {r y Xr dX Yy dY : ℝ} (hX : Xr ≠ 0) (hY : Yy ≠ 0)
    (hS : r ^ 2 + y ^ 2 ≠ 0) (a b c : Fin 4) :
    carterNabla r y Xr dX Yy dY (carterFr r y) (carterFy r y) (carterFMix r y Xr Yy)
        (-carterFMix r y Xr Yy) a b c +
      carterNabla r y Xr dX Yy dY (carterFr r y) (carterFy r y) (carterFMix r y Xr Yy)
        (-carterFMix r y Xr Yy) b a c = 0 := by
  change carterKYExpr r y Xr dX Yy dY a b c = 0
  fin_cases a
  exacts [carterKYExpr_zero_0 hX hY hS b c, carterKYExpr_zero_1 hX hY hS b c,
    carterKYExpr_zero_2 hX hY hS b c, carterKYExpr_zero_3 hX hY hS b c]

/-- Killing-tensor identity in algebraic form: `∇_a K_{bc} + ∇_b K_{ca} + ∇_c K_{ab} = 0`. -/
theorem carter_killing_alg {r y Xr dX Yy dY : ℝ} (hX : Xr ≠ 0) (hY : Yy ≠ 0)
    (hS : r ^ 2 + y ^ 2 ≠ 0) (a b c : Fin 4) :
    carterNabla r y Xr dX Yy dY (carterKr r y Xr dX Yy) (carterKy r y Xr Yy dY) (carterKMix r y)
        (carterKMix r y) a b c +
      carterNabla r y Xr dX Yy dY (carterKr r y Xr dX Yy) (carterKy r y Xr Yy dY)
        (carterKMix r y) (carterKMix r y) b c a +
      carterNabla r y Xr dX Yy dY (carterKr r y Xr dX Yy) (carterKy r y Xr Yy dY)
        (carterKMix r y) (carterKMix r y) c a b = 0 := by
  change carterKillingExpr r y Xr dX Yy dY a b c = 0
  fin_cases a
  exacts [carterKillingExpr_zero_0 hS b c, carterKillingExpr_zero_1 hX hY hS b c,
    carterKillingExpr_zero_2 hX hY hS b c, carterKillingExpr_zero_3 hS b c]

/-- Carter's tensor is the Killing–Yano square of `f`: `K_{ab} = f_{ac} g^{cd} f_{bd}`. -/
theorem carter_kySquare_alg {r y Xr Yy : ℝ} (hX : Xr ≠ 0) (hY : Yy ≠ 0)
    (hS : r ^ 2 + y ^ 2 ≠ 0) (a b : Fin 4) :
    carterK r y Xr Yy a b =
      ∑ c : Fin 4, ∑ d : Fin 4, carterF r y a c * carterGInv r y Xr Yy c d * carterF r y b d := by
  fin_cases a <;> fin_cases b <;>
    simp [carterK, carterF, carterGInv, Fin.sum_univ_four] <;> field_simp <;> ring

/-- Carter's tensor from the principal tensor:
`K_{ab} = h_{ac} g^{cd} h_{bd} - (y² - r²) g_{ab}`. -/
theorem carter_kySquare_principal_alg {r y Xr Yy : ℝ} (hX : Xr ≠ 0) (hY : Yy ≠ 0)
    (hS : r ^ 2 + y ^ 2 ≠ 0) (a b : Fin 4) :
    carterK r y Xr Yy a b =
      ∑ c : Fin 4, ∑ d : Fin 4, carterH r y a c * carterGInv r y Xr Yy c d * carterH r y b d -
        (y ^ 2 - r ^ 2) * carterG r y Xr Yy a b := by
  fin_cases a <;> fin_cases b <;>
    simp [carterK, carterH, carterGInv, carterG, Fin.sum_univ_four] <;> field_simp <;> ring

/-- Algebraic form of `h_{ab} h^{ab} = 2 (y² - r²)`. -/
theorem carter_principal_sq_alg {r y Xr Yy : ℝ} (hX : Xr ≠ 0) (hY : Yy ≠ 0)
    (hS : r ^ 2 + y ^ 2 ≠ 0) :
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      carterH r y a b * carterGInv r y Xr Yy a c * carterGInv r y Xr Yy b d * carterH r y c d =
    2 * (y ^ 2 - r ^ 2) := by
  simp [carterH, carterGInv, Fin.sum_univ_four]
  field_simp
  ring

/-- The square of the mixed principal tensor is the polynomial matrix `carterH2`. -/
theorem carterHMix_mul_self {r y Xr Yy : ℝ} (hX : Xr ≠ 0) (hY : Yy ≠ 0)
    (hS : r ^ 2 + y ^ 2 ≠ 0) :
    carterHMix r y Xr Yy * carterHMix r y Xr Yy = carterH2 r y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [carterHMix, carterH2, Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;> ring

/-- `H² ` satisfies `(H²)² - (r² - y²) H² - r² y² = 0`. -/
theorem carterH2_quadratic (r y : ℝ) :
    carterH2 r y * carterH2 r y - (r ^ 2 - y ^ 2) • carterH2 r y -
      (r ^ 2 * y ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [carterH2] <;> ring

/-! ## Tensor fields on the chart -/

/-- The potential 1-form field `b_a(x)`. -/
noncomputable def carterPotential (x : Fin 4 → ℝ) (b : Fin 4) : ℝ := carterB (x 1) (x 2) b

/-- The principal tensor field `h_{ab}(x)`. -/
def carterPrincipal (x : Fin 4 → ℝ) (a b : Fin 4) : ℝ := carterH (x 1) (x 2) a b

/-- The Killing–Yano 2-form field `f_{ab}(x) = (*h)_{ab}(x)`. -/
def carterKY (x : Fin 4 → ℝ) (a b : Fin 4) : ℝ := carterF (x 1) (x 2) a b

/-- Carter's Killing tensor field `K_{ab}(x)` for structure functions `X, Y`. -/
noncomputable def carterKilling (X Y : ℝ → ℝ) (x : Fin 4 → ℝ) (a b : Fin 4) : ℝ :=
  carterK (x 1) (x 2) (X (x 1)) (Y (x 2)) a b

/-! ## Partial derivatives of the tensor fields -/

/-- `partialDeriv_fun_ry` with the one-variable derivatives given through `deriv`. -/
theorem partialDeriv_fun_ry_of_deriv {F : ℝ → ℝ → ℝ} {x : Fin 4 → ℝ} {dr dy : ℝ}
    (hf : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => F (z 1) (z 2)) x)
    (hr : DifferentiableAt ℝ (fun r => F r (x 2)) (x 1))
    (hy : DifferentiableAt ℝ (fun t => F (x 1) t) (x 2))
    (er : deriv (fun r => F r (x 2)) (x 1) = dr) (ey : deriv (fun t => F (x 1) t) (x 2) = dy)
    (lam : Fin 4) :
    partialDeriv lam (fun z : Fin 4 → ℝ => F (z 1) (z 2)) x = ![0, dr, dy, 0] lam :=
  partialDeriv_fun_ry hf (er ▸ hr.hasDerivAt) (ey ▸ hy.hasDerivAt) lam

/-- `∂_r b_a`. -/
private def carterBr (r y : ℝ) : Fin 4 → ℝ := ![-r, 0, 0, -(r * y ^ 2)]

/-- `∂_y b_a`. -/
private def carterBy (r y : ℝ) : Fin 4 → ℝ := ![y, 0, 0, -(r ^ 2 * y)]

private theorem carterPotential_partialDeriv (x : Fin 4 → ℝ) (lam b : Fin 4) :
    partialDeriv lam (fun z => carterPotential z b) x =
      ![0, carterBr (x 1) (x 2) b, carterBy (x 1) (x 2) b, 0] lam := by
  unfold carterPotential
  refine partialDeriv_fun_ry_of_deriv (F := fun r t => carterB r t b) ?_ ?_ ?_ ?_ ?_ lam
  · fin_cases b <;> simp [carterB] <;> fun_prop
  · fin_cases b <;> simp [carterB]
    fun_prop
  · fin_cases b <;> simp [carterB]
    fun_prop
  · fin_cases b <;> simp [carterB, carterBr] <;> ring
  · fin_cases b <;> simp [carterB, carterBy]
    ring

/-- Partial derivatives of the principal tensor: `∂_λ h_{ab} = (0, ∂_r h, ∂_y h, 0)_λ`. -/
theorem carterPrincipal_partialDeriv (x : Fin 4 → ℝ) (lam a b : Fin 4) :
    partialDeriv lam (fun z => carterPrincipal z a b) x =
      ![0, carterHr (x 1) (x 2) a b, carterHy (x 1) (x 2) a b, 0] lam := by
  unfold carterPrincipal
  refine partialDeriv_fun_ry_of_deriv (F := fun r t => carterH r t a b) ?_ ?_ ?_ ?_ ?_ lam
  · fin_cases a <;> fin_cases b <;> simp [carterH] <;> fun_prop
  · fin_cases a <;> fin_cases b <;> simp [carterH]
    fun_prop
  · fin_cases a <;> fin_cases b <;> simp [carterH] <;> fun_prop
  · fin_cases a <;> fin_cases b <;> simp [carterH, carterHr]
  · fin_cases a <;> fin_cases b <;> simp [carterH, carterHy] <;> ring

/-- Partial derivatives of the Killing–Yano form: `∂_λ f_{ab} = (0, ∂_r f, ∂_y f, 0)_λ`. -/
theorem carterKY_partialDeriv (x : Fin 4 → ℝ) (lam a b : Fin 4) :
    partialDeriv lam (fun z => carterKY z a b) x =
      ![0, carterFr (x 1) (x 2) a b, carterFy (x 1) (x 2) a b, 0] lam := by
  unfold carterKY
  refine partialDeriv_fun_ry_of_deriv (F := fun r t => carterF r t a b) ?_ ?_ ?_ ?_ ?_ lam
  · fin_cases a <;> fin_cases b <;> simp [carterF] <;> fun_prop
  · fin_cases a <;> fin_cases b <;> simp [carterF]
    fun_prop
  · fin_cases a <;> fin_cases b <;> simp [carterF]
    fun_prop
  · fin_cases a <;> fin_cases b <;> simp [carterF, carterFr]
  · fin_cases a <;> fin_cases b <;> simp [carterF, carterFy]

/-- **The principal tensor is exact**: `h = db`, i.e. `h_{ab} = ∂_a b_b - ∂_b b_a`. -/
theorem carterPrincipal_eq_exteriorDeriv (x : Fin 4 → ℝ) (a b : Fin 4) :
    carterPrincipal x a b =
      partialDeriv a (fun z => carterPotential z b) x -
        partialDeriv b (fun z => carterPotential z a) x := by
  rw [carterPotential_partialDeriv, carterPotential_partialDeriv]
  unfold carterPrincipal
  fin_cases a <;> fin_cases b <;> simp [carterH, carterBr, carterBy]

/-- `r`-derivatives of the components of `carterK` along `s ↦ carterK s y (X s) Yy`. -/
theorem carterK_hasDerivAt_r {X : ℝ → ℝ} {r y Yy : ℝ} (hXd : DifferentiableAt ℝ X r)
    (hXr : X r ≠ 0) (hS : r ^ 2 + y ^ 2 ≠ 0) (a b : Fin 4) :
    HasDerivAt (fun s => carterK s y (X s) Yy a b) (carterKr r y (X r) (deriv X r) Yy a b) r := by
  have hXh : HasDerivAt X (deriv X r) r := hXd.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have h4 : HasDerivAt (fun s : ℝ => s ^ 4) (4 * r ^ 3) r := by simpa using hasDerivAt_pow 4 r
  have h6 : HasDerivAt (fun s : ℝ => s ^ 6) (6 * r ^ 5) r := by simpa using hasDerivAt_pow 6 r
  have hP : HasDerivAt (fun s : ℝ => s ^ 2 + y ^ 2) (2 * r) r := h2.add_const _
  have h03 : HasDerivAt (fun s => (X s * y ^ 4 - Yy * s ^ 4) / (s ^ 2 + y ^ 2))
      (carterKr r y (X r) (deriv X r) Yy 0 3) r :=
    ((hXh.mul_const (y ^ 4)).sub (h4.const_mul Yy)).div hP hS
  fin_cases a <;> fin_cases b
  · exact ((hXh.mul_const (y ^ 2)).add (h2.const_mul Yy)).div hP hS
  · exact hasDerivAt_const r (0 : ℝ)
  · exact hasDerivAt_const r (0 : ℝ)
  · exact h03
  · exact hasDerivAt_const r (0 : ℝ)
  · exact ((hP.const_mul (y ^ 2)).neg).div hXh hXr
  · exact hasDerivAt_const r (0 : ℝ)
  · exact hasDerivAt_const r (0 : ℝ)
  · exact hasDerivAt_const r (0 : ℝ)
  · exact hasDerivAt_const r (0 : ℝ)
  · exact (h2.mul hP).div_const Yy
  · exact hasDerivAt_const r (0 : ℝ)
  · exact h03
  · exact hasDerivAt_const r (0 : ℝ)
  · exact hasDerivAt_const r (0 : ℝ)
  · exact ((hXh.mul_const (y ^ 6)).add (h6.const_mul Yy)).div hP hS

/-- `y`-derivatives of the components of `carterK` along `t ↦ carterK r t Xr (Y t)`. -/
theorem carterK_hasDerivAt_y {Y : ℝ → ℝ} {r y Xr : ℝ} (hYd : DifferentiableAt ℝ Y y)
    (hYy : Y y ≠ 0) (hS : r ^ 2 + y ^ 2 ≠ 0) (a b : Fin 4) :
    HasDerivAt (fun t => carterK r t Xr (Y t) a b) (carterKy r y Xr (Y y) (deriv Y y) a b) y := by
  have hYh : HasDerivAt Y (deriv Y y) y := hYd.hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  have h4 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * y ^ 3) y := by simpa using hasDerivAt_pow 4 y
  have h6 : HasDerivAt (fun t : ℝ => t ^ 6) (6 * y ^ 5) y := by simpa using hasDerivAt_pow 6 y
  have hQ : HasDerivAt (fun t : ℝ => r ^ 2 + t ^ 2) (2 * y) y := h2.const_add _
  have h03 : HasDerivAt (fun t => (Xr * t ^ 4 - Y t * r ^ 4) / (r ^ 2 + t ^ 2))
      (carterKy r y Xr (Y y) (deriv Y y) 0 3) y :=
    ((h4.const_mul Xr).sub (hYh.mul_const (r ^ 4))).div hQ hS
  fin_cases a <;> fin_cases b
  · exact ((h2.const_mul Xr).add (hYh.mul_const (r ^ 2))).div hQ hS
  · exact hasDerivAt_const y (0 : ℝ)
  · exact hasDerivAt_const y (0 : ℝ)
  · exact h03
  · exact hasDerivAt_const y (0 : ℝ)
  · exact ((h2.mul hQ).neg).div_const Xr
  · exact hasDerivAt_const y (0 : ℝ)
  · exact hasDerivAt_const y (0 : ℝ)
  · exact hasDerivAt_const y (0 : ℝ)
  · exact hasDerivAt_const y (0 : ℝ)
  · exact (hQ.const_mul (r ^ 2)).div hYh hYy
  · exact hasDerivAt_const y (0 : ℝ)
  · exact h03
  · exact hasDerivAt_const y (0 : ℝ)
  · exact hasDerivAt_const y (0 : ℝ)
  · exact ((h6.const_mul Xr).add (hYh.mul_const (r ^ 6))).div hQ hS

section Main

variable {X Y : ℝ → ℝ} (hX : ContDiff ℝ 2 X) (hY : ContDiff ℝ 2 Y)

/-- Carter's tensor field is differentiable at every point of the chart. -/
theorem differentiableAt_carterKilling {x : Fin 4 → ℝ}
    (hx : x ∈ (carterMetric X Y hX hY).domain) (a b : Fin 4) :
    DifferentiableAt ℝ (fun z => carterKilling X Y z a b) x := by
  have hXd : Differentiable ℝ X := hX.differentiable (by norm_num)
  have hYd : Differentiable ℝ Y := hY.differentiable (by norm_num)
  have h1 : X (x 1) ≠ 0 := hx.1
  have h2 : Y (x 2) ≠ 0 := hx.2.1
  have h3 : x 1 ^ 2 + x 2 ^ 2 ≠ 0 := hx.2.2
  unfold carterKilling
  fin_cases a <;> fin_cases b <;> simp [carterK] <;> fun_prop (disch := assumption)

/-- Partial derivatives of Carter's tensor: `∂_λ K_{ab} = (0, ∂_r K, ∂_y K, 0)_λ`. -/
theorem carterKilling_partialDeriv {x : Fin 4 → ℝ}
    (hx : x ∈ (carterMetric X Y hX hY).domain) (lam a b : Fin 4) :
    partialDeriv lam (fun z => carterKilling X Y z a b) x =
      ![0, carterKr (x 1) (x 2) (X (x 1)) (deriv X (x 1)) (Y (x 2)) a b,
        carterKy (x 1) (x 2) (X (x 1)) (Y (x 2)) (deriv Y (x 2)) a b, 0] lam := by
  have hd := differentiableAt_carterKilling hX hY hx a b
  unfold carterKilling at hd ⊢
  exact partialDeriv_fun_ry (F := fun r t => carterK r t (X r) (Y t) a b) hd
    (carterK_hasDerivAt_r (hX.differentiable (by norm_num) _) hx.1 hx.2.2 a b)
    (carterK_hasDerivAt_y (hY.differentiable (by norm_num) _) hx.2.1 hx.2.2 a b) lam

/-- Inverse-free covariant derivative on the canonical Carter metric: given the `r, y` partial
derivative tables `Tr, Ty` of `T` and mixed versions `L, R` with `g L = T`, `g R = Tᵀ`,
`∇_c T_{ab} = carterNabla … Tr Ty L R c a b`. -/
theorem carterMetric_covDerivTensor02 {x : Fin 4 → ℝ}
    (hx : x ∈ (carterMetric X Y hX hY).domain) {T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ}
    {Tr Ty L R : Matrix (Fin 4) (Fin 4) ℝ}
    (hT : ∀ lam a b : Fin 4, partialDeriv lam (fun z => T z a b) x = ![0, Tr a b, Ty a b, 0] lam)
    (hL : ∀ d b : Fin 4, ∑ e : Fin 4, (carterMetric X Y hX hY).val x d e * L e b = T x d b)
    (hR : ∀ d a : Fin 4, ∑ e : Fin 4, (carterMetric X Y hX hY).val x d e * R e a = T x a d)
    (c a b : Fin 4) :
    (carterMetric X Y hX hY).covDerivTensor02 T c a b x =
      carterNabla (x 1) (x 2) (X (x 1)) (deriv X (x 1)) (Y (x 2)) (deriv Y (x 2)) Tr Ty L R
        c a b := by
  rw [(carterMetric X Y hX hY).covDerivTensor02_eq_lower hx hL hR c a b, hT c a b]
  simp only [carterMetric_christoffelLower hX hY hx]
  unfold carterNabla
  rfl

/-- **The principal tensor is a closed conformal Killing–Yano 2-form** with associated 1-form
`ξ_b = g_{bτ}` (i.e. `ξ = ∂_τ`): `∇_c h_{ab} = g_{ca} ξ_b - g_{cb} ξ_a` on the whole chart. -/
theorem carterMetric_isClosedCKYAt_principal {x : Fin 4 → ℝ}
    (hx : x ∈ (carterMetric X Y hX hY).domain) :
    (carterMetric X Y hX hY).IsClosedCKYAt carterPrincipal
      (fun z b => (carterMetric X Y hX hY).val z b 0) x := by
  have hL : ∀ d b : Fin 4, ∑ e : Fin 4, (carterMetric X Y hX hY).val x d e *
      carterHMix (x 1) (x 2) (X (x 1)) (Y (x 2)) e b = carterPrincipal x d b := by
    intro d b
    simp only [carterMetric_val, carterPrincipal]
    exact carterG_mul_HMix hx.1 hx.2.1 hx.2.2 d b
  have hR : ∀ d a : Fin 4, ∑ e : Fin 4, (carterMetric X Y hX hY).val x d e *
      (-carterHMix (x 1) (x 2) (X (x 1)) (Y (x 2))) e a = carterPrincipal x a d := by
    intro d a
    simp only [carterMetric_val, carterPrincipal, Matrix.neg_apply, mul_neg,
      Finset.sum_neg_distrib]
    rw [carterG_mul_HMix hx.1 hx.2.1 hx.2.2, carterH_antisymm _ _ d a, neg_neg]
  intro c a b
  rw [carterMetric_covDerivTensor02 hX hY hx (carterPrincipal_partialDeriv x) hL hR c a b]
  simp only [carterMetric_val]
  exact carter_ccky_alg hx.1 hx.2.1 hx.2.2 c a b

/-- **`f = *h` is a Killing–Yano 2-form**: `∇_a f_{bc} + ∇_b f_{ac} = 0` on the whole chart. -/
theorem carterMetric_isKillingYanoAt {x : Fin 4 → ℝ}
    (hx : x ∈ (carterMetric X Y hX hY).domain) :
    (carterMetric X Y hX hY).IsKillingYanoAt carterKY x := by
  have hL : ∀ d b : Fin 4, ∑ e : Fin 4, (carterMetric X Y hX hY).val x d e *
      carterFMix (x 1) (x 2) (X (x 1)) (Y (x 2)) e b = carterKY x d b := by
    intro d b
    simp only [carterMetric_val, carterKY]
    exact carterG_mul_FMix hx.1 hx.2.1 hx.2.2 d b
  have hR : ∀ d a : Fin 4, ∑ e : Fin 4, (carterMetric X Y hX hY).val x d e *
      (-carterFMix (x 1) (x 2) (X (x 1)) (Y (x 2))) e a = carterKY x a d := by
    intro d a
    simp only [carterMetric_val, carterKY, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]
    rw [carterG_mul_FMix hx.1 hx.2.1 hx.2.2, carterF_antisymm _ _ d a, neg_neg]
  intro a b c
  simp only [carterMetric_covDerivTensor02 hX hY hx (carterKY_partialDeriv x) hL hR]
  exact carter_ky_alg hx.1 hx.2.1 hx.2.2 a b c

/-- **Carter's tensor is a Killing tensor**: `∇_a K_{bc} + ∇_b K_{ca} + ∇_c K_{ab} = 0` on the
whole chart. -/
theorem carterMetric_isKillingTensorAt {x : Fin 4 → ℝ}
    (hx : x ∈ (carterMetric X Y hX hY).domain) :
    (carterMetric X Y hX hY).IsKillingTensorAt (carterKilling X Y) x := by
  have hL : ∀ d b : Fin 4, ∑ e : Fin 4, (carterMetric X Y hX hY).val x d e *
      carterKMix (x 1) (x 2) e b = carterKilling X Y x d b := by
    intro d b
    simp only [carterMetric_val, carterKilling]
    exact carterG_mul_KMix hx.1 hx.2.1 hx.2.2 d b
  have hR : ∀ d a : Fin 4, ∑ e : Fin 4, (carterMetric X Y hX hY).val x d e *
      carterKMix (x 1) (x 2) e a = carterKilling X Y x a d := by
    intro d a
    rw [hL d a]
    exact carterK_symm _ _ _ _ d a
  intro a b c
  simp only [carterMetric_covDerivTensor02 hX hY hx (carterKilling_partialDeriv hX hY hx) hL hR]
  exact carter_killing_alg hx.1 hx.2.1 hx.2.2 a b c

/-- **Carter's tensor is the Killing–Yano square of `f`**: `K_{ab} = f_{ac} g^{cd} f_{bd}`. -/
theorem carterKilling_eq_kySquare {x : Fin 4 → ℝ}
    (hx : x ∈ (carterMetric X Y hX hY).domain) (a b : Fin 4) :
    carterKilling X Y x a b = (carterMetric X Y hX hY).kySquare carterKY x a b := by
  unfold MetricField.kySquare
  rw [carterMetric_inv hX hY hx]
  exact carter_kySquare_alg hx.1 hx.2.1 hx.2.2 a b

/-- **Contraction of the principal tensor**: `h_{ab} h^{ab} = 2 (y² - r²)`. -/
theorem carterMetric_principal_sq {x : Fin 4 → ℝ}
    (hx : x ∈ (carterMetric X Y hX hY).domain) :
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      carterPrincipal x a b * (carterMetric X Y hX hY).inv x a c *
        (carterMetric X Y hX hY).inv x b d * carterPrincipal x c d =
    2 * (x 2 ^ 2 - x 1 ^ 2) := by
  rw [carterMetric_inv hX hY hx]
  exact carter_principal_sq_alg hx.1 hx.2.1 hx.2.2

/-- **Carter's tensor from the principal tensor**:
`K_{ab} = h_{ac} g^{cd} h_{bd} - ½ (h_{cd} h^{cd}) g_{ab} = h_{ac} g^{cd} h_{bd} - (y² - r²) g_{ab}`. -/
theorem carterKilling_eq_kySquare_principal {x : Fin 4 → ℝ}
    (hx : x ∈ (carterMetric X Y hX hY).domain) (a b : Fin 4) :
    carterKilling X Y x a b =
      (carterMetric X Y hX hY).kySquare carterPrincipal x a b -
        (x 2 ^ 2 - x 1 ^ 2) * (carterMetric X Y hX hY).val x a b := by
  unfold MetricField.kySquare
  rw [carterMetric_inv hX hY hx, carterMetric_val]
  exact carter_kySquare_principal_alg hx.1 hx.2.1 hx.2.2 a b

/-- The mixed principal tensor: `g⁻¹ h = carterHMix`. -/
theorem carterMetric_inv_mul_principal {x : Fin 4 → ℝ}
    (hx : x ∈ (carterMetric X Y hX hY).domain) :
    (carterMetric X Y hX hY).inv x * carterH (x 1) (x 2) =
      carterHMix (x 1) (x 2) (X (x 1)) (Y (x 2)) := by
  have hm : (carterMetric X Y hX hY).val x * carterHMix (x 1) (x 2) (X (x 1)) (Y (x 2)) =
      carterH (x 1) (x 2) := by
    ext d b
    rw [Matrix.mul_apply, carterMetric_val]
    exact carterG_mul_HMix hx.1 hx.2.1 hx.2.2 d b
  rw [← hm, ← Matrix.mul_assoc, (carterMetric X Y hX hY).inv_mul hx, Matrix.one_mul]

/-- **Annihilating quartic of the principal tensor**: `H = g⁻¹ h` satisfies
`H⁴ - (r² - y²) H² - r² y² 1 = 0`, so every eigenvalue lies in `{±r, ±i y}`. (This alone does
not prove the eigenvalues are distinct or functionally independent.) -/
theorem carterMetric_principal_quartic {x : Fin 4 → ℝ}
    (hx : x ∈ (carterMetric X Y hX hY).domain) :
    ((carterMetric X Y hX hY).inv x * carterH (x 1) (x 2)) ^ 4 -
        (x 1 ^ 2 - x 2 ^ 2) • ((carterMetric X Y hX hY).inv x * carterH (x 1) (x 2)) ^ 2 -
        (x 1 ^ 2 * x 2 ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) = 0 := by
  rw [carterMetric_inv_mul_principal hX hY hx]
  have h2 : carterHMix (x 1) (x 2) (X (x 1)) (Y (x 2)) ^ 2 = carterH2 (x 1) (x 2) := by
    rw [sq, carterHMix_mul_self hx.1 hx.2.1 hx.2.2]
  have h4 : carterHMix (x 1) (x 2) (X (x 1)) (Y (x 2)) ^ 4 =
      carterH2 (x 1) (x 2) * carterH2 (x 1) (x 2) := by
    calc carterHMix (x 1) (x 2) (X (x 1)) (Y (x 2)) ^ 4
        = (carterHMix (x 1) (x 2) (X (x 1)) (Y (x 2)) ^ 2) ^ 2 := by rw [← pow_mul]
      _ = carterH2 (x 1) (x 2) * carterH2 (x 1) (x 2) := by rw [h2, sq]
  rw [h4, h2]
  exact carterH2_quadratic _ _

/-- `det h = (Pf h)² = r² y² (r² + y²)²` (the Pfaffian is `-r y Σ`). -/
theorem carterH_det (r y : ℝ) : (carterH r y).det = r ^ 2 * y ^ 2 * (r ^ 2 + y ^ 2) ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [carterH, Matrix.det_fin_three, Fin.succAbove]
  ring

/-- **Determinant of the mixed principal tensor**: `det (g⁻¹ h) = -r² y²`, the product of the
roots `±r, ±i y` of the annihilating quartic. In particular `g⁻¹ h` is invertible exactly where
`r y ≠ 0`. -/
theorem carterMetric_principal_det {x : Fin 4 → ℝ} (hx : x ∈ (carterMetric X Y hX hY).domain) :
    ((carterMetric X Y hX hY).inv x * carterH (x 1) (x 2)).det = -(x 1 ^ 2 * x 2 ^ 2) := by
  have hS : x 1 ^ 2 + x 2 ^ 2 ≠ 0 := hx.2.2
  have hg := carterMetric_det hX hY hx
  have hinv : ((carterMetric X Y hX hY).inv x).det = (-(x 1 ^ 2 + x 2 ^ 2) ^ 2)⁻¹ := by
    unfold MetricField.inv
    rw [Matrix.det_nonsing_inv, hg, Ring.inverse_eq_inv']
  rw [Matrix.det_mul, hinv, carterH_det]
  field_simp

/-- The canonical Carter metric is `C¹` on its chart. -/
theorem carterMetric_isSmooth_one : (carterMetric X Y hX hY).IsSmooth 1 :=
  MetricField.IsSmooth.of_le _ (carterMetric_isSmooth hX hY) (by norm_num)

/-- **Conservation of Carter's constant**: along any `C²` geodesic of the canonical Carter metric
on a convex parameter set, `K_{ab} γ'^a γ'^b` is constant. -/
theorem carterMetric_carterConstant_const {γ : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hγ : ∀ s ∈ I, ∀ μ : Fin 4, ContDiffAt ℝ 2 (fun t => γ t μ) s)
    (hgeo : (carterMetric X Y hX hY).IsGeodesic γ I) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I)
    (hs₂ : s₂ ∈ I) :
    MetricField.killingTensorInner (carterKilling X Y) γ s₁ =
      MetricField.killingTensorInner (carterKilling X Y) γ s₂ :=
  (carterMetric X Y hX hY).killingTensorInner_const hI
    (fun s hs a b => differentiableAt_carterKilling hX hY (hgeo s hs).1 a b) hγ
    (fun s hs => carterMetric_isKillingTensorAt hX hY (hgeo s hs).1) hgeo hs₁ hs₂

/-- **Conservation of energy** `E = -g(∂_τ, γ')` along `C²` geodesics (stated for
`g(∂_τ, γ')`). -/
theorem carterMetric_energy_const {γ : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hγ : ∀ s ∈ I, ∀ μ : Fin 4, ContDiffAt ℝ 2 (fun t => γ t μ) s)
    (hgeo : (carterMetric X Y hX hY).IsGeodesic γ I) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I)
    (hs₂ : s₂ ∈ I) :
    (carterMetric X Y hX hY).killingInner (fun _ => Pi.single (M := fun _ : Fin 4 => ℝ) 0 1)
        γ s₁ =
      (carterMetric X Y hX hY).killingInner (fun _ => Pi.single (M := fun _ : Fin 4 => ℝ) 0 1)
        γ s₂ := by
  have hK : ∀ s ∈ I, ∀ μ : Fin 4, DifferentiableAt ℝ
      (fun _ : Fin 4 → ℝ => Pi.single (M := fun _ : Fin 4 => ℝ) (0 : Fin 4) (1 : ℝ) μ) (γ s) :=
    fun _ _ μ => differentiableAt_const (Pi.single (M := fun _ : Fin 4 => ℝ) (0 : Fin 4) (1 : ℝ) μ)
  have hKill : ∀ s ∈ I, (carterMetric X Y hX hY).IsKillingAt
      (fun _ => Pi.single (M := fun _ : Fin 4 => ℝ) 0 1) (γ s) :=
    fun s hs => carterMetric_isKillingAt_tau hX hY (hgeo s hs).1
  exact (carterMetric X Y hX hY).killingInner_const hI (carterMetric_isSmooth_one hX hY) hK
    hγ hKill hgeo hs₁ hs₂

/-- **Conservation of angular momentum** `L = g(∂_ψ, γ')` along `C²` geodesics. -/
theorem carterMetric_angularMomentum_const {γ : ℝ → Fin 4 → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hγ : ∀ s ∈ I, ∀ μ : Fin 4, ContDiffAt ℝ 2 (fun t => γ t μ) s)
    (hgeo : (carterMetric X Y hX hY).IsGeodesic γ I) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I)
    (hs₂ : s₂ ∈ I) :
    (carterMetric X Y hX hY).killingInner (fun _ => Pi.single (M := fun _ : Fin 4 => ℝ) 3 1)
        γ s₁ =
      (carterMetric X Y hX hY).killingInner (fun _ => Pi.single (M := fun _ : Fin 4 => ℝ) 3 1)
        γ s₂ := by
  have hK : ∀ s ∈ I, ∀ μ : Fin 4, DifferentiableAt ℝ
      (fun _ : Fin 4 → ℝ => Pi.single (M := fun _ : Fin 4 => ℝ) (3 : Fin 4) (1 : ℝ) μ) (γ s) :=
    fun _ _ μ => differentiableAt_const (Pi.single (M := fun _ : Fin 4 => ℝ) (3 : Fin 4) (1 : ℝ) μ)
  have hKill : ∀ s ∈ I, (carterMetric X Y hX hY).IsKillingAt
      (fun _ => Pi.single (M := fun _ : Fin 4 => ℝ) 3 1) (γ s) :=
    fun s hs => carterMetric_isKillingAt_psi hX hY (hgeo s hs).1
  exact (carterMetric X Y hX hY).killingInner_const hI (carterMetric_isSmooth_one hX hY) hK
    hγ hKill hgeo hs₁ hs₂

end Main

/-! ## Kerr -/

section Kerr

variable {M a : ℝ}

/-- Kerr: the principal tensor is a closed conformal Killing–Yano form with `ξ = ∂_τ`. -/
theorem carterKerrMetric_isClosedCKYAt_principal {x : Fin 4 → ℝ}
    (hx : x ∈ (carterKerrMetric M a).domain) :
    (carterKerrMetric M a).IsClosedCKYAt carterPrincipal
      (fun z b => (carterKerrMetric M a).val z b 0) x :=
  carterMetric_isClosedCKYAt_principal _ _ hx

/-- Kerr: `f = *h` is a Killing–Yano form. -/
theorem carterKerrMetric_isKillingYanoAt {x : Fin 4 → ℝ}
    (hx : x ∈ (carterKerrMetric M a).domain) :
    (carterKerrMetric M a).IsKillingYanoAt carterKY x :=
  carterMetric_isKillingYanoAt _ _ hx

/-- Kerr: Carter's tensor is a Killing tensor. -/
theorem carterKerrMetric_isKillingTensorAt {x : Fin 4 → ℝ}
    (hx : x ∈ (carterKerrMetric M a).domain) :
    (carterKerrMetric M a).IsKillingTensorAt (carterKilling (carterKerrX M a) (carterKerrY a)) x :=
  carterMetric_isKillingTensorAt _ _ hx

/-- Kerr: **Carter's constant** is conserved along every `C²` geodesic. -/
theorem carterKerrMetric_carterConstant_const {γ : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hγ : ∀ s ∈ I, ∀ μ : Fin 4, ContDiffAt ℝ 2 (fun t => γ t μ) s)
    (hgeo : (carterKerrMetric M a).IsGeodesic γ I) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I)
    (hs₂ : s₂ ∈ I) :
    MetricField.killingTensorInner (carterKilling (carterKerrX M a) (carterKerrY a)) γ s₁ =
      MetricField.killingTensorInner (carterKilling (carterKerrX M a) (carterKerrY a)) γ s₂ :=
  carterMetric_carterConstant_const _ _ hI hγ hgeo hs₁ hs₂

end Kerr

end PseudoRiemannian
