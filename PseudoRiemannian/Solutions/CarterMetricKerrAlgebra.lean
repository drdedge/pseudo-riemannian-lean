import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Algebra of Carter's Killing tensor on Kerr (Boyer–Lindquist)

Pure real-algebra tables used by `PseudoRiemannian.Solutions.CarterMetricKerr`. All quantities are
functions of `r`, `c = cos θ` (and `s = sin θ` for `θ`-derivatives), with `sin² θ` written as
`1 - c²`. Partial derivatives are recorded as polynomial numerators over the common denominator
`Σ² Δ²`, where `Σ = r² + a² c²` and `Δ = r² - 2 M r + a²`.
-/

namespace PseudoRiemannian

namespace CarterKerr

/-- Boyer–Lindquist metric components as functions of `r` and `c = cos θ`
(with `sin² θ` written as `1 - c²`). -/
noncomputable def gT (M a r c : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => -(1 - 2 * M * r / (r ^ 2 + a ^ 2 * c ^ 2))
  | 0, 3 => -2 * M * a * r * (1 - c ^ 2) / (r ^ 2 + a ^ 2 * c ^ 2)
  | 3, 0 => -2 * M * a * r * (1 - c ^ 2) / (r ^ 2 + a ^ 2 * c ^ 2)
  | 1, 1 => (r ^ 2 + a ^ 2 * c ^ 2) / (r ^ 2 - 2 * M * r + a ^ 2)
  | 2, 2 => r ^ 2 + a ^ 2 * c ^ 2
  | 3, 3 => ((r ^ 2 + a ^ 2) ^ 2 - (r ^ 2 - 2 * M * r + a ^ 2) * a ^ 2 * (1 - c ^ 2)) *
      (1 - c ^ 2) / (r ^ 2 + a ^ 2 * c ^ 2)
  | _, _ => 0

/-- The part `Δ w ⊗ w - (Σ² / Δ) dr ⊗ dr` of the Carter tensor, `w = dt - a sin²θ dφ`. -/
noncomputable def xT (M a r c : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => r ^ 2 - 2 * M * r + a ^ 2
  | 0, 3 => -(r ^ 2 - 2 * M * r + a ^ 2) * a * (1 - c ^ 2)
  | 3, 0 => -(r ^ 2 - 2 * M * r + a ^ 2) * a * (1 - c ^ 2)
  | 1, 1 => -(r ^ 2 + a ^ 2 * c ^ 2) ^ 2 / (r ^ 2 - 2 * M * r + a ^ 2)
  | 3, 3 => (r ^ 2 - 2 * M * r + a ^ 2) * a ^ 2 * (1 - c ^ 2) ^ 2
  | _, _ => 0

/-- Carter tensor components `K = r² g + Δ w ⊗ w - (Σ² / Δ) dr ⊗ dr` in terms of `(r, cos θ)`. -/
noncomputable def kT (M a r c : ℝ) (i j : Fin 4) : ℝ :=
  r ^ 2 * gT M a r c i j + xT M a r c i j

/-- The mixed Carter tensor `K^a_b = r² δ^a_b - V^a w_b - Σ δ^a_r δ^r_b`,
`V = (r² + a²) ∂_t + a ∂_φ`. It is polynomial. -/
def lT (a r c : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => -a ^ 2
  | 0, 3 => a * (1 - c ^ 2) * (r ^ 2 + a ^ 2)
  | 1, 1 => -a ^ 2 * c ^ 2
  | 2, 2 => r ^ 2
  | 3, 0 => -a
  | 3, 3 => r ^ 2 + a ^ 2 * (1 - c ^ 2)
  | _, _ => 0

/-- Numerator of `∂_r gT` over the common denominator `Σ² Δ²`. -/
def gRn (M a r c : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => -2*M*(-a*c + r)*(a*c + r)*(-2*M*r + a ^ 2 + r ^ 2) ^ 2
  | 0, 3 => -2*M*a*(c - 1)*(c + 1)*(-a*c + r)*(a*c + r)*(-2*M*r + a ^ 2 + r ^ 2) ^ 2
  | 1, 1 => -2*(a ^ 2*c ^ 2 + r ^ 2) ^ 2*(-M*a ^ 2*c ^ 2 + M*r ^ 2 + a ^ 2*c ^ 2*r - a ^ 2*r)
  | 2, 2 => 2*r*(a ^ 2*c ^ 2 + r ^ 2) ^ 2*(-2*M*r + a ^ 2 + r ^ 2) ^ 2
  | 3, 0 => -2*M*a*(c - 1)*(c + 1)*(-a*c + r)*(a*c + r)*(-2*M*r + a ^ 2 + r ^ 2) ^ 2
  | 3, 3 => -2*(c - 1)*(c + 1)*(-2*M*r + a ^ 2 + r ^ 2) ^ 2*(-M*a ^ 4*c ^ 4 + M*a ^ 4*c ^ 2 +
      M*a ^ 2*c ^ 2*r ^ 2 - M*a ^ 2*r ^ 2 + a ^ 4*c ^ 4*r + 2*a ^ 2*c ^ 2*r ^ 3 + r ^ 5)
  | _, _ => 0

/-- Numerator of `∂_c gT` (`c = cos θ`) over the common denominator `Σ² Δ²`. -/
def gCn (M a r c : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => -4*M*a ^ 2*c*r*(-2*M*r + a ^ 2 + r ^ 2) ^ 2
  | 0, 3 => 4*M*a*c*r*(a ^ 2 + r ^ 2)*(-2*M*r + a ^ 2 + r ^ 2) ^ 2
  | 1, 1 => 2*a ^ 2*c*(a ^ 2*c ^ 2 + r ^ 2) ^ 2*(-2*M*r + a ^ 2 + r ^ 2)
  | 2, 2 => 2*a ^ 2*c*(a ^ 2*c ^ 2 + r ^ 2) ^ 2*(-2*M*r + a ^ 2 + r ^ 2) ^ 2
  | 3, 0 => 4*M*a*c*r*(a ^ 2 + r ^ 2)*(-2*M*r + a ^ 2 + r ^ 2) ^ 2
  | 3, 3 => -2*c*(-2*M*r + a ^ 2 + r ^ 2) ^ 2*(-2*M*a ^ 4*c ^ 4*r + 2*M*a ^ 4*r -
      4*M*a ^ 2*c ^ 2*r ^ 3 + 4*M*a ^ 2*r ^ 3 + a ^ 6*c ^ 4 + a ^ 4*c ^ 4*r ^ 2 +
      2*a ^ 4*c ^ 2*r ^ 2 + 2*a ^ 2*c ^ 2*r ^ 4 + a ^ 2*r ^ 4 + r ^ 6)
  | _, _ => 0

/-- Numerator of `∂_r kT` over the common denominator `Σ² Δ²`. -/
def kRn (M a r c : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => 2*M*a ^ 2*c ^ 2*(-a*c + r)*(a*c + r)*(-2*M*r + a ^ 2 + r ^ 2) ^ 2
  | 0, 3 => 2*a*(c - 1)*(c + 1)*(-2*M*r + a ^ 2 + r ^ 2) ^ 2*(-M*a ^ 4*c ^ 4 +
      M*a ^ 2*c ^ 2*r ^ 2 + a ^ 4*c ^ 4*r + 2*a ^ 2*c ^ 2*r ^ 3 + r ^ 5)
  | 1, 1 => 2*a ^ 2*c ^ 2*(a ^ 2*c ^ 2 + r ^ 2) ^ 2*(-M*a ^ 2*c ^ 2 + M*r ^ 2 +
      a ^ 2*c ^ 2*r - a ^ 2*r)
  | 2, 2 => 2*r*(a ^ 2*c ^ 2 + r ^ 2) ^ 2*(a ^ 2*c ^ 2 + 2*r ^ 2)*(-2*M*r + a ^ 2 + r ^ 2) ^ 2
  | 3, 0 => 2*a*(c - 1)*(c + 1)*(-2*M*r + a ^ 2 + r ^ 2) ^ 2*(-M*a ^ 4*c ^ 4 +
      M*a ^ 2*c ^ 2*r ^ 2 + a ^ 4*c ^ 4*r + 2*a ^ 2*c ^ 2*r ^ 3 + r ^ 5)
  | 3, 3 => -2*(c - 1)*(c + 1)*(-2*M*r + a ^ 2 + r ^ 2) ^ 2*(M*a ^ 6*c ^ 6 - M*a ^ 6*c ^ 4 -
      M*a ^ 4*c ^ 4*r ^ 2 + M*a ^ 4*c ^ 2*r ^ 2 - a ^ 6*c ^ 6*r + 2*a ^ 6*c ^ 4*r +
      4*a ^ 4*c ^ 2*r ^ 3 + 3*a ^ 2*c ^ 2*r ^ 5 + 2*a ^ 2*r ^ 5 + 2*r ^ 7)
  | _, _ => 0

/-- Numerator of `∂_c kT` (`c = cos θ`) over the common denominator `Σ² Δ²`. -/
def kCn (M a r c : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => -4*M*a ^ 2*c*r ^ 3*(-2*M*r + a ^ 2 + r ^ 2) ^ 2
  | 0, 3 => 2*a*c*(-2*M*r + a ^ 2 + r ^ 2) ^ 2*(-2*M*a ^ 4*c ^ 4*r - 4*M*a ^ 2*c ^ 2*r ^ 3 +
      2*M*a ^ 2*r ^ 3 + a ^ 6*c ^ 4 + a ^ 4*c ^ 4*r ^ 2 + 2*a ^ 4*c ^ 2*r ^ 2 +
      2*a ^ 2*c ^ 2*r ^ 4 + a ^ 2*r ^ 4 + r ^ 6)
  | 1, 1 => -2*a ^ 2*c*(a ^ 2*c ^ 2 + r ^ 2) ^ 2*(2*a ^ 2*c ^ 2 + r ^ 2)*(-2*M*r + a ^ 2 + r ^ 2)
  | 2, 2 => 2*a ^ 2*c*r ^ 2*(a ^ 2*c ^ 2 + r ^ 2) ^ 2*(-2*M*r + a ^ 2 + r ^ 2) ^ 2
  | 3, 0 => 2*a*c*(-2*M*r + a ^ 2 + r ^ 2) ^ 2*(-2*M*a ^ 4*c ^ 4*r - 4*M*a ^ 2*c ^ 2*r ^ 3 +
      2*M*a ^ 2*r ^ 3 + a ^ 6*c ^ 4 + a ^ 4*c ^ 4*r ^ 2 + 2*a ^ 4*c ^ 2*r ^ 2 +
      2*a ^ 2*c ^ 2*r ^ 4 + a ^ 2*r ^ 4 + r ^ 6)
  | 3, 3 => -2*c*(-2*M*r + a ^ 2 + r ^ 2) ^ 2*(4*M*a ^ 6*c ^ 6*r - 4*M*a ^ 6*c ^ 4*r +
      6*M*a ^ 4*c ^ 4*r ^ 3 - 8*M*a ^ 4*c ^ 2*r ^ 3 + 2*M*a ^ 4*r ^ 3 - 2*a ^ 8*c ^ 6 +
      2*a ^ 8*c ^ 4 - 2*a ^ 6*c ^ 6*r ^ 2 - a ^ 6*c ^ 4*r ^ 2 + 4*a ^ 6*c ^ 2*r ^ 2 -
      3*a ^ 4*c ^ 4*r ^ 4 + 4*a ^ 4*c ^ 2*r ^ 4 + 2*a ^ 4*r ^ 4 + 3*a ^ 2*r ^ 6 + r ^ 8)
  | _, _ => 0

/-- A coordinate partial derivative of a function of `(r, cos θ)` in the chart `(t, r, θ, φ)`:
`∂_t = ∂_φ = 0`, `∂_r = dr`, `∂_θ = -sin θ · dc`. -/
def rcD (dr dc s : ℝ) : Fin 4 → ℝ
  | 1 => dr
  | 2 => -s * dc
  | _ => 0

/-- `rcD` is linear: a common factor of both derivative slots factors out. -/
theorem rcD_mul (u v s t : ℝ) (μ : Fin 4) : rcD (u * t) (v * t) s μ = rcD u v s μ * t := by
  fin_cases μ <;> simp only [rcD, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> ring

/-- The common denominator `Σ² Δ²` of all derivative tables. -/
def den (M a r c : ℝ) : ℝ := (r ^ 2 + a ^ 2 * c ^ 2) ^ 2 * (r ^ 2 - 2 * M * r + a ^ 2) ^ 2

/-- Inverse-free covariant derivative `∇_i K_{jk}` from arrays `dK μ a b = ∂_μ K_{ab}`,
`dG μ a b = ∂_μ g_{ab}` and the mixed tensor `L`, using
`Γ_{e,ij} = ½ (∂_i g_{je} + ∂_j g_{ie} - ∂_e g_{ij})`. -/
noncomputable def covGen (dK dG : Fin 4 → Fin 4 → Fin 4 → ℝ) (L : Fin 4 → Fin 4 → ℝ) (i j k : Fin 4) : ℝ :=
  dK i j k -
    ∑ e : Fin 4, (1 / 2 : ℝ) * (dG i j e + dG j i e - dG e i j) * L e k -
    ∑ e : Fin 4, (1 / 2 : ℝ) * (dG i k e + dG k i e - dG e i k) * L e j

/-- `covGen` is linear: a common scalar factor of the derivative arrays factors out. -/
theorem covGen_mul (dK dG : Fin 4 → Fin 4 → Fin 4 → ℝ) (L : Fin 4 → Fin 4 → ℝ) (t : ℝ)
    (i j k : Fin 4) :
    covGen (fun μ a b => dK μ a b * t) (fun μ a b => dG μ a b * t) L i j k =
      covGen dK dG L i j k * t := by
  unfold covGen
  simp only [Fin.sum_univ_four]
  ring

/-- Polynomial derivative arrays (numerators over `Σ² Δ²`) of the metric. -/
def dGn (M a r c s : ℝ) (μ i j : Fin 4) : ℝ := rcD (gRn M a r c i j) (gCn M a r c i j) s μ

/-- Polynomial derivative arrays (numerators over `Σ² Δ²`) of the Carter tensor. -/
def dKn (M a r c s : ℝ) (μ i j : Fin 4) : ℝ := rcD (kRn M a r c i j) (kCn M a r c i j) s μ

/-- The cyclic Killing sum of the polynomial arrays, first index `t`. -/
private theorem cyc_poly_0 (M a r c s : ℝ) (j k : Fin 4) :
    covGen (dKn M a r c s) (dGn M a r c s) (lT a r c) 0 j k +
      covGen (dKn M a r c s) (dGn M a r c s) (lT a r c) j k 0 +
      covGen (dKn M a r c s) (dGn M a r c s) (lT a r c) k 0 j = 0 := by
  fin_cases j <;> fin_cases k <;>
    simp only [covGen, dKn, dGn, Fin.sum_univ_four, gRn, gCn, kRn, kCn, lT, rcD,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> ring

/-- The cyclic Killing sum of the polynomial arrays. -/
noncomputable def cycSum (M a r c s : ℝ) (i j k : Fin 4) : ℝ :=
  covGen (dKn M a r c s) (dGn M a r c s) (lT a r c) i j k +
    covGen (dKn M a r c s) (dGn M a r c s) (lT a r c) j k i +
    covGen (dKn M a r c s) (dGn M a r c s) (lT a r c) k i j

private theorem cyc_poly_10 (M a r c s : ℝ) (k : Fin 4) : cycSum M a r c s 1 0 k = 0 := by
  fin_cases k <;>
    simp only [cycSum, covGen, dKn, dGn, Fin.sum_univ_four, gRn, gCn, kRn, kCn, lT, rcD,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> ring

private theorem cyc_poly_11 (M a r c s : ℝ) (k : Fin 4) : cycSum M a r c s 1 1 k = 0 := by
  fin_cases k <;>
    simp only [cycSum, covGen, dKn, dGn, Fin.sum_univ_four, gRn, gCn, kRn, kCn, lT, rcD,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> ring

private theorem cyc_poly_12 (M a r c s : ℝ) (k : Fin 4) : cycSum M a r c s 1 2 k = 0 := by
  fin_cases k <;>
    simp only [cycSum, covGen, dKn, dGn, Fin.sum_univ_four, gRn, gCn, kRn, kCn, lT, rcD,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> ring

private theorem cyc_poly_13 (M a r c s : ℝ) (k : Fin 4) : cycSum M a r c s 1 3 k = 0 := by
  fin_cases k <;>
    simp only [cycSum, covGen, dKn, dGn, Fin.sum_univ_four, gRn, gCn, kRn, kCn, lT, rcD,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> ring

/-- The cyclic Killing sum of the polynomial arrays, first index `r`. -/
private theorem cyc_poly_1 (M a r c s : ℝ) (j k : Fin 4) :
    covGen (dKn M a r c s) (dGn M a r c s) (lT a r c) 1 j k +
      covGen (dKn M a r c s) (dGn M a r c s) (lT a r c) j k 1 +
      covGen (dKn M a r c s) (dGn M a r c s) (lT a r c) k 1 j = 0 := by
  fin_cases j
  · exact cyc_poly_10 M a r c s k
  · exact cyc_poly_11 M a r c s k
  · exact cyc_poly_12 M a r c s k
  · exact cyc_poly_13 M a r c s k

/-- The cyclic Killing sum of the polynomial arrays, first index `θ`. -/
private theorem cyc_poly_2 (M a r c s : ℝ) (j k : Fin 4) :
    covGen (dKn M a r c s) (dGn M a r c s) (lT a r c) 2 j k +
      covGen (dKn M a r c s) (dGn M a r c s) (lT a r c) j k 2 +
      covGen (dKn M a r c s) (dGn M a r c s) (lT a r c) k 2 j = 0 := by
  fin_cases j <;> fin_cases k <;>
    simp only [covGen, dKn, dGn, Fin.sum_univ_four, gRn, gCn, kRn, kCn, lT, rcD,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> ring

/-- The cyclic Killing sum of the polynomial arrays, first index `φ`. -/
private theorem cyc_poly_3 (M a r c s : ℝ) (j k : Fin 4) :
    covGen (dKn M a r c s) (dGn M a r c s) (lT a r c) 3 j k +
      covGen (dKn M a r c s) (dGn M a r c s) (lT a r c) j k 3 +
      covGen (dKn M a r c s) (dGn M a r c s) (lT a r c) k 3 j = 0 := by
  fin_cases j <;> fin_cases k <;>
    simp only [covGen, dKn, dGn, Fin.sum_univ_four, gRn, gCn, kRn, kCn, lT, rcD,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> ring

/-- **Polynomial Killing identity.** The cyclic sum of the covariant derivative of Carter's tensor,
with all partial derivatives multiplied by `Σ² Δ²`, vanishes identically in `(M, a, r, c, s)`. -/
theorem cyc_poly (M a r c s : ℝ) (i j k : Fin 4) :
    covGen (dKn M a r c s) (dGn M a r c s) (lT a r c) i j k +
      covGen (dKn M a r c s) (dGn M a r c s) (lT a r c) j k i +
      covGen (dKn M a r c s) (dGn M a r c s) (lT a r c) k i j = 0 := by
  fin_cases i
  · exact cyc_poly_0 M a r c s j k
  · exact cyc_poly_1 M a r c s j k
  · exact cyc_poly_2 M a r c s j k
  · exact cyc_poly_3 M a r c s j k

/-- Index raising check `g · L = K` for the Carter tensor. -/
theorem sum_gT_mul_lT (M a r c : ℝ) (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0) (d b : Fin 4) :
    ∑ e : Fin 4, gT M a r c d e * lT a r c e b = kT M a r c d b := by
  fin_cases d <;> fin_cases b <;>
    simp only [Fin.sum_univ_four, gT, lT, kT, xT,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    field_simp <;> ring

/-- Symmetry of the Carter tensor table. -/
theorem kT_symm (M a r c : ℝ) (i j : Fin 4) : kT M a r c i j = kT M a r c j i := by
  fin_cases i <;> fin_cases j <;> rfl

end CarterKerr

end PseudoRiemannian
