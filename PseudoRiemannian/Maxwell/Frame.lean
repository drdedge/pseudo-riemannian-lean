import PseudoRiemannian.Maxwell.Basic
import PseudoRiemannian.Frame.Coframe
import PseudoRiemannian.Integral.ChernGaussBonnet.LeviCivita4

/-!
# Maxwell fields in an orthonormal frame; electric–magnetic duality

Let `e` be an orthonormal coframe of a four-dimensional `MetricField` with signature
`η = diag(s, 1, 1, 1)`. If the coordinate components of a Maxwell field are
`F_{μν} = ∑ a b, e^a_μ F̂_{ab} e^b_ν` (matrix form `F = eᵀ F̂ e`), then the electromagnetic stress
tensor is the pull-back of the flat stress tensor of the frame components:
`T_{μν} = (eᵀ T̂[F̂] e)_{μν}` (`emStress_eq_frame`). This reduces stress-tensor identities on any
metric with a known tetrad (Reissner–Nordström, Kerr–Newman, …) to algebra in the frame.

In the Lorentzian frame (`s = -1`, `ε_{0123} = +1`) we define the Hodge dual
`(⋆F̂)_{ab} = ½ ε_{abcd} F̂^{cd}` and prove **electric–magnetic duality invariance** of the
stress tensor:

* `frameHodge_frameHodge`: `⋆⋆F̂ = -F̂` for antisymmetric `F̂`;
* `frameStress_frameHodge`: `T̂[⋆F̂] = T̂[F̂]`;
* `frameStress_duality_rotation`: `T̂[cos α F̂ + sin α ⋆F̂] = T̂[F̂]`;
* `emStress_duality_rotation`: the coordinate version on any metric with an orthonormal coframe.
-/

namespace PseudoRiemannian

open scoped Matrix

/-- The frame Maxwell invariant `F̂_{ab} F̂^{ab} = tr(F̂ᵀ η F̂ η)`. -/
noncomputable def frameFieldSq (η Fh : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (Fhᵀ * η * Fh * η).trace

/-- The flat (frame) electromagnetic stress tensor
`T̂ = (1/4π) (F̂ η F̂ᵀ - (1/4) (F̂_{cd} F̂^{cd}) η)`. -/
noncomputable def frameStress (η Fh : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / (4 * Real.pi)) • (Fh * η * Fhᵀ - ((1 / 4 : ℝ) * frameFieldSq η Fh) • η)

namespace OrthonormalCoframe

variable {g : MetricField 4} {s : ℝ} (e : OrthonormalCoframe 3 g s)

private theorem frameT_mul_coframeT {x : Fin 4 → ℝ} (hx : x ∈ g.domain)
    (Z : Matrix (Fin 4) (Fin 4) ℝ) : (e.frame x)ᵀ * ((e.coframe x)ᵀ * Z) = Z := by
  rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, e.coframe_mul_frame hx, Matrix.transpose_one,
    Matrix.one_mul]

private theorem coframe_mul_frame' {x : Fin 4 → ℝ} (hx : x ∈ g.domain)
    (Z : Matrix (Fin 4) (Fin 4) ℝ) : e.coframe x * (e.frame x * Z) = Z := by
  rw [← Matrix.mul_assoc, e.coframe_mul_frame hx, Matrix.one_mul]

/-- **Frame form of the electromagnetic stress tensor**: if `F = eᵀ F̂ e` at `x`, then
`T_{μν}[F] = (eᵀ T̂[F̂] e)_{μν}` with `T̂` the flat stress tensor of the frame components. -/
theorem emStress_eq_frame {x : Fin 4 → ℝ} (hx : x ∈ g.domain)
    {F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {Fh : Matrix (Fin 4) (Fin 4) ℝ}
    (hF : Matrix.of (fun μ ν => F x μ ν) = (e.coframe x)ᵀ * Fh * e.coframe x) (μ ν : Fin 4) :
    g.emStress F μ ν x =
      ((e.coframe x)ᵀ * frameStress (etaMatrix 3 s) Fh * e.coframe x) μ ν := by
  set Fm := Matrix.of (fun μ ν => F x μ ν) with hFm
  set c := e.coframe x
  set E := e.frame x
  set η := etaMatrix 3 s
  have hinv : g.inv x = E * η * Eᵀ := e.inv_metric_matrix_eq hx
  have hval : g.val x = cᵀ * η * c := e.metric_matrix_eq hx
  -- the quadratic part
  have hq : ∑ α : Fin 4, ∑ β : Fin 4, F x μ α * g.inv x α β * F x ν β =
      (Fm * g.inv x * Fmᵀ) μ ν := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hFm, Matrix.of_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hqm : Fm * g.inv x * Fmᵀ = cᵀ * (Fh * η * Fhᵀ) * c := by
    rw [hF, hinv]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [coframe_mul_frame' e hx, frameT_mul_coframeT e hx]
  -- the invariant
  have hS : g.fieldSq F x = frameFieldSq η Fh := by
    have h1 : g.fieldSq F x = (Fmᵀ * g.inv x * Fm * (g.inv x)ᵀ).trace := by
      unfold MetricField.fieldSq
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, hFm,
        Matrix.of_apply, Fin.sum_univ_four]
      ring
    rw [h1, hF, (g.inv_symm hx).eq, hinv]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [coframe_mul_frame' e hx, coframe_mul_frame' e hx, frameT_mul_coframeT e hx,
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.transpose_mul, e.coframe_mul_frame hx, Matrix.transpose_one, Matrix.mul_one]
    unfold frameFieldSq
    simp only [Matrix.mul_assoc]
  unfold MetricField.emStress
  rw [hq, hqm, hS, hval]
  unfold frameStress
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, Matrix.mul_assoc]
  ring

end OrthonormalCoframe

/-! ### Lorentzian frame: Levi-Civita symbol and Hodge dual -/

/-- A polynomial form of the four-dimensional Levi-Civita symbol: the normalised Vandermonde
product `∏_{i<j} (x_j - x_i) / 12` of the index values. It is proved equal to the library's
permutation-sign definition `leviCivita4` (`leviCivita4_eq_poly`) and is used to evaluate `ε` on
concrete indices quickly (a polynomial in numerals instead of a decision on permutations). -/
noncomputable def leviCivita4Poly (a b c d : Fin 4) : ℝ :=
  ((b : ℝ) - a) * ((c : ℝ) - a) * ((d : ℝ) - a) * ((c : ℝ) - b) * ((d : ℝ) - b) *
    ((d : ℝ) - c) / 12

/-- On a permutation, the Vandermonde form is the sign of the permutation. -/
theorem leviCivita4Poly_perm (π : Equiv.Perm (Fin 4)) :
    leviCivita4Poly (π 0) (π 1) (π 2) (π 3) = (Equiv.Perm.sign π : ℝ) := by
  induction π using Equiv.Perm.swap_induction_on' with
  | one => simp [leviCivita4Poly]; norm_num
  | mul_swap f x y hxy ih =>
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy, Units.val_mul, Int.cast_mul, ← ih]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    fin_cases x <;> fin_cases y <;> simp at hxy <;>
      simp [Equiv.swap_apply_of_ne_of_ne, leviCivita4Poly] <;> ring

/-- The library Levi-Civita symbol (sign of the permutation, `0` on repeated indices) equals its
Vandermonde form. -/
theorem leviCivita4_eq_poly (a b c d : Fin 4) :
    leviCivita4 a b c d = leviCivita4Poly a b c d := by
  by_cases h : Function.Bijective ![a, b, c, d]
  · set π := Equiv.ofBijective _ h
    have ha : a = π 0 := rfl
    have hb : b = π 1 := rfl
    have hc : c = π 2 := rfl
    have hd : d = π 3 := rfl
    rw [ha, hb, hc, hd, leviCivita4_perm, leviCivita4Poly_perm]
  · have hni : ¬ Function.Injective ![a, b, c, d] := fun hi =>
      h (Finite.injective_iff_bijective.mp hi)
    unfold leviCivita4
    rw [dite_eq_right_iff.mpr fun hb => absurd hb h]
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨i, j, hij, hne⟩ := hni
    unfold leviCivita4Poly
    fin_cases i <;> fin_cases j <;> simp at hij hne <;> simp [hij]

private theorem fin4_cast_vals : (((0 : Fin 4) : ℕ) : ℝ) = 0 ∧ (((1 : Fin 4) : ℕ) : ℝ) = 1 ∧
    (((2 : Fin 4) : ℕ) : ℝ) = 2 ∧ (((3 : Fin 4) : ℕ) : ℝ) = 3 := by
  norm_num

/-- The Lorentzian frame metric `η = diag(-1, 1, 1, 1)`. -/
abbrev etaL : Matrix (Fin 4) (Fin 4) ℝ := etaMatrix 3 (-1)

private theorem sigDiag_vals : sigDiag 3 (-1) 0 = -1 ∧ sigDiag 3 (-1) 1 = 1 ∧
    sigDiag 3 (-1) 2 = 1 ∧ sigDiag 3 (-1) 3 = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The Hodge dual of a frame 2-form in the Lorentzian frame:
`(⋆F̂)_{ab} = ½ ∑ c d, ε_{abcd} η_c η_d F̂_{cd}` (indices of `F̂` raised with `η`). -/
noncomputable def frameHodge (Fh : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => (1 / 2 : ℝ) * ∑ c : Fin 4, ∑ d : Fin 4,
    leviCivita4 a b c d * sigDiag 3 (-1) c * sigDiag 3 (-1) d * Fh c d

/-- The antisymmetric `4 × 4` matrix with upper-triangular entries `f01, …, f23`. -/
def antisymm6 (f01 f02 f03 f12 f13 f23 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => match a, b with
  | 0, 1 => f01 | 0, 2 => f02 | 0, 3 => f03 | 1, 2 => f12 | 1, 3 => f13 | 2, 3 => f23
  | 1, 0 => -f01 | 2, 0 => -f02 | 3, 0 => -f03 | 2, 1 => -f12 | 3, 1 => -f13 | 3, 2 => -f23
  | _, _ => 0

/-- Every antisymmetric `4 × 4` matrix is an `antisymm6`. -/
theorem eq_antisymm6 {Fh : Matrix (Fin 4) (Fin 4) ℝ} (h : Fhᵀ = -Fh) :
    Fh = antisymm6 (Fh 0 1) (Fh 0 2) (Fh 0 3) (Fh 1 2) (Fh 1 3) (Fh 2 3) := by
  have hc : ∀ a b : Fin 4, Fh b a = -Fh a b := fun a b => by
    have := congrFun (congrFun h a) b
    simpa [Matrix.transpose_apply] using this
  have hd : ∀ a : Fin 4, Fh a a = 0 := fun a => by linarith [hc a a]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [antisymm6, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
    first | exact hd _ | exact hc _ _

/-- Explicit Hodge dual of an antisymmetric frame field:
`⋆(f01, f02, f03, f12, f13, f23) = (f23, -f13, f12, -f03, f02, -f01)`. -/
theorem frameHodge_antisymm6 (f01 f02 f03 f12 f13 f23 : ℝ) :
    frameHodge (antisymm6 f01 f02 f03 f12 f13 f23) =
      antisymm6 f23 (-f13) f12 (-f03) f02 (-f01) := by
  obtain ⟨h0, h1, h2, h3⟩ := sigDiag_vals
  obtain ⟨v0, v1, v2, v3⟩ := fin4_cast_vals
  ext a b
  simp only [frameHodge, leviCivita4_eq_poly, leviCivita4Poly, Matrix.of_apply, Fin.sum_univ_four,
    h0, h1, h2, h3, v0, v1, v2, v3]
  fin_cases a <;> fin_cases b <;>
    simp only [antisymm6, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;> ring

/-- `⋆⋆ = -1` on antisymmetric frame fields (Lorentzian signature). -/
theorem frameHodge_frameHodge {Fh : Matrix (Fin 4) (Fin 4) ℝ} (h : Fhᵀ = -Fh) :
    frameHodge (frameHodge Fh) = -Fh := by
  rw [eq_antisymm6 h, frameHodge_antisymm6, frameHodge_antisymm6]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [antisymm6, Matrix.of_apply, Matrix.neg_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, neg_neg, neg_zero]

/-- The frame invariant in the Lorentzian frame, as an explicit sum. -/
theorem frameFieldSq_etaL (Fh : Matrix (Fin 4) (Fin 4) ℝ) :
    frameFieldSq etaL Fh =
      ∑ c : Fin 4, ∑ d : Fin 4, sigDiag 3 (-1) d * sigDiag 3 (-1) c * Fh d c ^ 2 := by
  unfold frameFieldSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, etaMatrix, Matrix.diagonal_apply,
    Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-- The frame stress tensor in the Lorentzian frame, entrywise. -/
theorem frameStress_etaL_apply (Fh : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 4) :
    frameStress etaL Fh a b = (1 / (4 * Real.pi)) *
      (∑ c : Fin 4, Fh a c * sigDiag 3 (-1) c * Fh b c -
        (1 / 4 : ℝ) * frameFieldSq etaL Fh * (if a = b then sigDiag 3 (-1) a else 0)) := by
  unfold frameStress
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, etaMatrix,
    Matrix.diagonal_apply, Matrix.transpose_apply, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The frame stress tensor of `c F̂ + s ⋆F̂` is `(c² + s²)` times that of `F̂`
(the mixed terms cancel). -/
theorem frameStress_combination (f01 f02 f03 f12 f13 f23 c s : ℝ) :
    frameStress etaL (c • antisymm6 f01 f02 f03 f12 f13 f23 +
        s • antisymm6 f23 (-f13) f12 (-f03) f02 (-f01)) =
      (c ^ 2 + s ^ 2) • frameStress etaL (antisymm6 f01 f02 f03 f12 f13 f23) := by
  obtain ⟨h0, h1, h2, h3⟩ := sigDiag_vals
  ext a b
  rw [Matrix.smul_apply, frameStress_etaL_apply, frameStress_etaL_apply, frameFieldSq_etaL,
    frameFieldSq_etaL]
  simp only [Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h0, h1, h2, h3]
  fin_cases a <;> fin_cases b <;>
    simp only [antisymm6, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, h0, h1, h2, h3] <;> ring
/-- The frame stress tensor of a field with only `F̂_{01} = X` and `F̂_{23} = Y` (a non-null field
in its canonical frame, e.g. Reissner–Nordström or Kerr–Newman in the Carter tetrad) is
`(X² + Y²)/(8π) · diag(1, -1, 1, 1)`. -/
theorem frameStress_electrovac (X Y : ℝ) (a b : Fin 4) :
    frameStress etaL (antisymm6 X 0 0 0 0 Y) a b =
      (X ^ 2 + Y ^ 2) / (8 * Real.pi) * (if a = b then (if a = 1 then -1 else 1) else 0) := by
  obtain ⟨h0, h1, h2, h3⟩ := sigDiag_vals
  rw [frameStress_etaL_apply, frameFieldSq_etaL]
  simp only [Fin.sum_univ_four, h0, h1, h2, h3]
  fin_cases a <;> fin_cases b <;>
    simp only [antisymm6, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, h0, h1, h2, h3] <;> ring
/-- **Duality rotation invariance** of the frame stress tensor:
`T̂[cos α F̂ + sin α ⋆F̂] = T̂[F̂]` for every antisymmetric `F̂`. -/
theorem frameStress_duality_rotation {Fh : Matrix (Fin 4) (Fin 4) ℝ} (h : Fhᵀ = -Fh) (α : ℝ) :
    frameStress etaL (Real.cos α • Fh + Real.sin α • frameHodge Fh) = frameStress etaL Fh := by
  rw [eq_antisymm6 h, frameHodge_antisymm6, frameStress_combination, Real.cos_sq_add_sin_sq,
    one_smul]

/-- **Electric–magnetic duality** of the frame stress tensor: `T̂[⋆F̂] = T̂[F̂]`. -/
theorem frameStress_frameHodge {Fh : Matrix (Fin 4) (Fin 4) ℝ} (h : Fhᵀ = -Fh) :
    frameStress etaL (frameHodge Fh) = frameStress etaL Fh := by
  have := frameStress_duality_rotation h (Real.pi / 2)
  simpa [Real.cos_pi_div_two, Real.sin_pi_div_two] using this

/-- **Duality rotation invariance on a curved Lorentzian metric**: if a field `F` has frame
components `F̂` (antisymmetric) and `F'` has frame components `cos α F̂ + sin α ⋆F̂` with respect to
an orthonormal coframe, their electromagnetic stress tensors agree at `x`. -/
theorem OrthonormalCoframe.emStress_duality_rotation {g : MetricField 4}
    (e : OrthonormalCoframe 3 g (-1)) {x : Fin 4 → ℝ} (hx : x ∈ g.domain)
    {F F' : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {Fh : Matrix (Fin 4) (Fin 4) ℝ}
    (hanti : Fhᵀ = -Fh) (α : ℝ)
    (hF : Matrix.of (fun μ ν => F x μ ν) = (e.coframe x)ᵀ * Fh * e.coframe x)
    (hF' : Matrix.of (fun μ ν => F' x μ ν) =
      (e.coframe x)ᵀ * (Real.cos α • Fh + Real.sin α • frameHodge Fh) * e.coframe x)
    (μ ν : Fin 4) :
    g.emStress F' μ ν x = g.emStress F μ ν x := by
  rw [e.emStress_eq_frame hx hF' μ ν, e.emStress_eq_frame hx hF μ ν,
    frameStress_duality_rotation hanti α]

end PseudoRiemannian
