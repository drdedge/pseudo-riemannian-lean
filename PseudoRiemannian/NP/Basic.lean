import PseudoRiemannian.Frame.Coframe
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Newman–Penrose null tetrads, Weyl scalars and the complex invariants `I`, `J`

Pointwise (algebraic) layer of the Newman–Penrose formalism. Everything here is linear algebra
at one point: a real symmetric bilinear form `G` on `ℝ⁴` (a coordinate metric `g.val x` or the
frame metric `η = diag(-1, 1, 1, 1)`) and a real `(0, 4)` tensor `W` (in practice the Weyl tensor).

## Conventions (recorded once, used throughout)

* Signature `(-, +, +, +)`.
* A null tetrad `(l, n, m, m̄)` has `l, n` real, `m` complex, `m̄ = conj m`, and the only nonzero
  (complex-bilinear) products are `g(l, n) = -1` and `g(m, m̄) = 1`.
* Weyl scalars (complex-multilinear extension of `W`):
  `Ψ₀ = W(l, m, l, m)`, `Ψ₁ = W(l, n, l, m)`, `Ψ₂ = W(l, m, m̄, n)`,
  `Ψ₃ = W(l, n, m̄, n)`, `Ψ₄ = W(n, m̄, n, m̄)`.
  With these conventions Schwarzschild has `Ψ₂ = -M / r³`.
* `I = Ψ₀Ψ₄ - 4Ψ₁Ψ₃ + 3Ψ₂²` and
  `J = det [[Ψ₄, Ψ₃, Ψ₂], [Ψ₃, Ψ₂, Ψ₁], [Ψ₂, Ψ₁, Ψ₀]]`.

## Petrov types

`IsTypeD G W`, `IsTypeN G W`, `IsTypeIII G W` and `IsAlgSpecial G W` assert the existence of a null
tetrad in which the Weyl scalars take the corresponding canonical form; `IsTypeO W` is `W = 0`.
For a tensor with the algebraic symmetries of a Weyl tensor these are the standard canonical forms
(Stephani et al., *Exact Solutions*, 2nd ed., §4.2–4.3). In each adapted tetrad we prove the
speciality relation `I³ = 27 J²`.

## Scope and limitations

* `NullTetrad G` does not require `G` to be symmetric; for symmetric `G` (every metric use in this
  library) the legs form a basis. Results here are stated for arbitrary `G`.
* The generic predicates carry no hypothesis that `W` has the algebraic symmetries of a Weyl
  tensor; the metric-level predicates (`MetricField.IsPetrovD` etc. in `NP/Metric.lean`) apply them
  to the actual Weyl tensor `weylT`.
* `invI` and `invJ` are defined per tetrad; the identities `I³ = 27 J²` are stated in the adapted
  tetrad. Tetrad independence of `I` up to complex conjugation (orientation) is proved in
  `NP/Invariance.lean` (`NullTetrad.invI_eq_or_eq_conj`) and, for the Weyl tensor of a metric, in
  `NP/WeylBridge.lean` (`MetricField.invI_eq_or_eq_conj`); that of `J` in `NP/InvariantJ.lean` (`MetricField.invJ_eq_or_eq_conj`).
* D ⇒ ¬O and N ⇒ ¬O are proved here; D/N exclusivity is `IsTypeD.not_typeN` (`NP/Invariance.lean`).
  `IsAlgSpecial` includes type O.
-/

namespace PseudoRiemannian

namespace NP

open Complex ComplexConjugate

/-- A real `(0, 4)` tensor at a point, given by its components. -/
abbrev Tensor4 := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ

/-- Complex-bilinear extension of the real bilinear form with matrix `G`. -/
noncomputable def bilin (G : Matrix (Fin 4) (Fin 4) ℝ) (u v : Fin 4 → ℂ) : ℂ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, (G μ ν : ℂ) * u μ * v ν

/-- Complex-multilinear evaluation of a real `(0, 4)` tensor on four complex vectors. -/
noncomputable def eval4 (W : Tensor4) (u v w z : Fin 4 → ℂ) : ℂ :=
  ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
    (W a b c d : ℂ) * u a * v b * w c * z d

/-- A real vector viewed as a complex vector. -/
def toC (v : Fin 4 → ℝ) : Fin 4 → ℂ := fun μ => (v μ : ℂ)

/-- Componentwise complex conjugate of a complex vector. -/
def cconj (v : Fin 4 → ℂ) : Fin 4 → ℂ := fun μ => conj (v μ)

/-- A Newman–Penrose null tetrad for the bilinear form `G` (signature `(-, +, +, +)`):
`l, n` real null, `m` complex null, `g(l, n) = -1`, `g(m, m̄) = 1`, and `l, n ⟂ m`. -/
structure NullTetrad (G : Matrix (Fin 4) (Fin 4) ℝ) where
  /-- First real null leg. -/
  l : Fin 4 → ℝ
  /-- Second real null leg. -/
  n : Fin 4 → ℝ
  /-- Complex null leg (`m̄ = conj m`). -/
  m : Fin 4 → ℂ
  l_null : bilin G (toC l) (toC l) = 0
  n_null : bilin G (toC n) (toC n) = 0
  l_n : bilin G (toC l) (toC n) = -1
  m_null : bilin G m m = 0
  m_mbar : bilin G m (cconj m) = 1
  l_m : bilin G (toC l) m = 0
  n_m : bilin G (toC n) m = 0

namespace NullTetrad

variable {G : Matrix (Fin 4) (Fin 4) ℝ} (T : NullTetrad G) (W : Tensor4)

/-- `m̄ = conj m`. -/
def mbar : Fin 4 → ℂ := cconj T.m

/-- `Ψ₀ = W(l, m, l, m)`. -/
noncomputable def psi0 : ℂ := eval4 W (toC T.l) T.m (toC T.l) T.m

/-- `Ψ₁ = W(l, n, l, m)`. -/
noncomputable def psi1 : ℂ := eval4 W (toC T.l) (toC T.n) (toC T.l) T.m

/-- `Ψ₂ = W(l, m, m̄, n)`. -/
noncomputable def psi2 : ℂ := eval4 W (toC T.l) T.m T.mbar (toC T.n)

/-- `Ψ₃ = W(l, n, m̄, n)`. -/
noncomputable def psi3 : ℂ := eval4 W (toC T.l) (toC T.n) T.mbar (toC T.n)

/-- `Ψ₄ = W(n, m̄, n, m̄)`. -/
noncomputable def psi4 : ℂ := eval4 W (toC T.n) T.mbar (toC T.n) T.mbar

/-- The quadratic complex invariant `I = Ψ₀Ψ₄ - 4Ψ₁Ψ₃ + 3Ψ₂²`. -/
noncomputable def invI : ℂ :=
  T.psi0 W * T.psi4 W - 4 * T.psi1 W * T.psi3 W + 3 * T.psi2 W ^ 2

/-- The cubic complex invariant `J = det [[Ψ₄, Ψ₃, Ψ₂], [Ψ₃, Ψ₂, Ψ₁], [Ψ₂, Ψ₁, Ψ₀]]`,
written out. -/
noncomputable def invJ : ℂ :=
  T.psi0 W * T.psi2 W * T.psi4 W + 2 * T.psi1 W * T.psi2 W * T.psi3 W - T.psi2 W ^ 3 -
    T.psi0 W * T.psi3 W ^ 2 - T.psi1 W ^ 2 * T.psi4 W

/-- `J` is the stated Hankel determinant of the Weyl scalars. -/
theorem invJ_eq_det :
    T.invJ W = Matrix.det !![T.psi4 W, T.psi3 W, T.psi2 W;
      T.psi3 W, T.psi2 W, T.psi1 W; T.psi2 W, T.psi1 W, T.psi0 W] := by
  simp [Matrix.det_fin_three, invJ]
  ring

/-- `Ψ₂` is the value of `W` on `(l, m, m̄, n)`. -/
theorem psi2_def : T.psi2 W = eval4 W (toC T.l) T.m (cconj T.m) (toC T.n) := rfl

end NullTetrad

/-! ## Petrov types (canonical forms in an adapted tetrad) -/

/-- Algebraically special: some null tetrad has `Ψ₀ = Ψ₁ = 0` (`l` is a repeated principal null
direction). -/
def IsAlgSpecial (G : Matrix (Fin 4) (Fin 4) ℝ) (W : Tensor4) : Prop :=
  ∃ T : NullTetrad G, T.psi0 W = 0 ∧ T.psi1 W = 0

/-- Petrov type D: some null tetrad has only `Ψ₂ ≠ 0`. -/
def IsTypeD (G : Matrix (Fin 4) (Fin 4) ℝ) (W : Tensor4) : Prop :=
  ∃ T : NullTetrad G, T.psi0 W = 0 ∧ T.psi1 W = 0 ∧ T.psi3 W = 0 ∧ T.psi4 W = 0 ∧
    T.psi2 W ≠ 0

/-- Petrov type III: some null tetrad has `Ψ₀ = Ψ₁ = Ψ₂ = Ψ₄ = 0` and `Ψ₃ ≠ 0`. -/
def IsTypeIII (G : Matrix (Fin 4) (Fin 4) ℝ) (W : Tensor4) : Prop :=
  ∃ T : NullTetrad G, T.psi0 W = 0 ∧ T.psi1 W = 0 ∧ T.psi2 W = 0 ∧ T.psi4 W = 0 ∧
    T.psi3 W ≠ 0

/-- Petrov type N: some null tetrad has only `Ψ₄ ≠ 0`. -/
def IsTypeN (G : Matrix (Fin 4) (Fin 4) ℝ) (W : Tensor4) : Prop :=
  ∃ T : NullTetrad G, T.psi0 W = 0 ∧ T.psi1 W = 0 ∧ T.psi2 W = 0 ∧ T.psi3 W = 0 ∧
    T.psi4 W ≠ 0

/-- Petrov type O: the Weyl tensor vanishes. -/
def IsTypeO (W : Tensor4) : Prop := W = 0

/-! ## Speciality relation `I³ = 27 J²` in adapted tetrads -/

namespace NullTetrad

variable {G : Matrix (Fin 4) (Fin 4) ℝ} (T : NullTetrad G) (W : Tensor4)

/-- In a type-D adapted tetrad, `I = 3Ψ₂²`. -/
theorem invI_of_typeD (h0 : T.psi0 W = 0) (h1 : T.psi1 W = 0) (h3 : T.psi3 W = 0)
    (h4 : T.psi4 W = 0) : T.invI W = 3 * T.psi2 W ^ 2 := by
  simp [invI, h0, h1, h3, h4]

/-- In a type-D adapted tetrad, `J = -Ψ₂³`. -/
theorem invJ_of_typeD (h0 : T.psi0 W = 0) (h1 : T.psi1 W = 0) (h3 : T.psi3 W = 0)
    (h4 : T.psi4 W = 0) : T.invJ W = -T.psi2 W ^ 3 := by
  simp [invJ, h0, h1, h3, h4]

/-- In a type-D adapted tetrad, `I³ = 27 J²`. -/
theorem invI_cube_of_typeD (h0 : T.psi0 W = 0) (h1 : T.psi1 W = 0) (h3 : T.psi3 W = 0)
    (h4 : T.psi4 W = 0) : T.invI W ^ 3 = 27 * T.invJ W ^ 2 := by
  rw [T.invI_of_typeD W h0 h1 h3 h4, T.invJ_of_typeD W h0 h1 h3 h4]
  ring

/-- In an algebraically special adapted tetrad (`Ψ₀ = Ψ₁ = 0`), `I³ = 27 J²`. This covers
types II, D, III, N and O at once. -/
theorem invI_cube_of_algSpecial (h0 : T.psi0 W = 0) (h1 : T.psi1 W = 0) :
    T.invI W ^ 3 = 27 * T.invJ W ^ 2 := by
  simp only [invI, invJ, h0, h1]
  ring

/-- In a type-N adapted tetrad, `I = J = 0`. -/
theorem invI_invJ_of_typeN (h0 : T.psi0 W = 0) (h1 : T.psi1 W = 0) (h2 : T.psi2 W = 0)
    (h3 : T.psi3 W = 0) : T.invI W = 0 ∧ T.invJ W = 0 := by
  constructor <;> simp [invI, invJ, h0, h1, h2, h3]

/-- In a type-III adapted tetrad, `I = J = 0`. -/
theorem invI_invJ_of_typeIII (h0 : T.psi0 W = 0) (h1 : T.psi1 W = 0) (h2 : T.psi2 W = 0)
    (h4 : T.psi4 W = 0) : T.invI W = 0 ∧ T.invJ W = 0 := by
  constructor <;> simp [invI, invJ, h0, h1, h2, h4]

end NullTetrad

/-- The zero tensor evaluates to zero on any four vectors. -/
theorem eval4_zero (u v w z : Fin 4 → ℂ) : eval4 0 u v w z = 0 := by
  simp [eval4]

/-- Type D ⇒ algebraically special. -/
theorem IsTypeD.algSpecial {G : Matrix (Fin 4) (Fin 4) ℝ} {W : Tensor4} (h : IsTypeD G W) :
    IsAlgSpecial G W := by
  obtain ⟨T, h0, h1, -⟩ := h
  exact ⟨T, h0, h1⟩

/-- Type N ⇒ algebraically special. -/
theorem IsTypeN.algSpecial {G : Matrix (Fin 4) (Fin 4) ℝ} {W : Tensor4} (h : IsTypeN G W) :
    IsAlgSpecial G W := by
  obtain ⟨T, h0, h1, -⟩ := h
  exact ⟨T, h0, h1⟩

/-- Type III ⇒ algebraically special. -/
theorem IsTypeIII.algSpecial {G : Matrix (Fin 4) (Fin 4) ℝ} {W : Tensor4}
    (h : IsTypeIII G W) : IsAlgSpecial G W := by
  obtain ⟨T, h0, h1, -⟩ := h
  exact ⟨T, h0, h1⟩

/-- Type D: in the adapted tetrad `I³ = 27 J²` with `I ≠ 0`. -/
theorem IsTypeD.exists_speciality {G : Matrix (Fin 4) (Fin 4) ℝ} {W : Tensor4}
    (h : IsTypeD G W) :
    ∃ T : NullTetrad G, T.invI W ^ 3 = 27 * T.invJ W ^ 2 ∧ T.invI W ≠ 0 := by
  obtain ⟨T, h0, h1, h3, h4, h2⟩ := h
  refine ⟨T, T.invI_cube_of_typeD W h0 h1 h3 h4, ?_⟩
  rw [T.invI_of_typeD W h0 h1 h3 h4]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 h2)

/-- Type N: in the adapted tetrad `I = J = 0` (so `I³ = 27 J²` trivially). -/
theorem IsTypeN.exists_speciality {G : Matrix (Fin 4) (Fin 4) ℝ} {W : Tensor4}
    (h : IsTypeN G W) :
    ∃ T : NullTetrad G, T.invI W ^ 3 = 27 * T.invJ W ^ 2 ∧ T.invI W = 0 ∧ T.invJ W = 0 := by
  obtain ⟨T, h0, h1, h2, h3, -⟩ := h
  obtain ⟨hI, hJ⟩ := T.invI_invJ_of_typeN W h0 h1 h2 h3
  exact ⟨T, by rw [hI, hJ]; ring, hI, hJ⟩

/-- Type O: every Weyl scalar vanishes in every null tetrad. -/
theorem IsTypeO.psi_eq_zero {G : Matrix (Fin 4) (Fin 4) ℝ} {W : Tensor4} (h : IsTypeO W)
    (T : NullTetrad G) :
    T.psi0 W = 0 ∧ T.psi1 W = 0 ∧ T.psi2 W = 0 ∧ T.psi3 W = 0 ∧ T.psi4 W = 0 := by
  subst h
  simp [NullTetrad.psi0, NullTetrad.psi1, NullTetrad.psi2, NullTetrad.psi3,
    NullTetrad.psi4, eval4_zero]

/-- Type D is not type O. -/
theorem IsTypeD.not_typeO {G : Matrix (Fin 4) (Fin 4) ℝ} {W : Tensor4} (h : IsTypeD G W) :
    ¬ IsTypeO W := by
  intro hO
  obtain ⟨T, -, -, -, -, h2⟩ := h
  exact h2 (hO.psi_eq_zero T).2.2.1

/-- Type N is not type O. -/
theorem IsTypeN.not_typeO {G : Matrix (Fin 4) (Fin 4) ℝ} {W : Tensor4} (h : IsTypeN G W) :
    ¬ IsTypeO W := by
  intro hO
  obtain ⟨T, -, -, -, -, h4⟩ := h
  exact h4 (hO.psi_eq_zero T).2.2.2.2

/-! ## Transport of tetrads and Weyl scalars along a change of basis -/

/-- Push a complex vector forward along a real change-of-basis matrix `E` (`E μ a` = coordinate
component `μ` of basis vector `a`). -/
noncomputable def push (E : Fin 4 → Fin 4 → ℝ) (u : Fin 4 → ℂ) : Fin 4 → ℂ :=
  fun μ => ∑ a : Fin 4, (E μ a : ℂ) * u a

/-- Pull a real `(0, 4)` tensor back along `E`: `(E^* W)_{abcd} = W(E_a, E_b, E_c, E_d)`. -/
noncomputable def pull (E : Fin 4 → Fin 4 → ℝ) (W : Tensor4) : Tensor4 :=
  fun a b c d => ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
    E α a * E β b * E μ c * E ν d * W α β μ ν

/-- Pull back a bilinear form along `E`: `(EᵀGE)_{ab}`. -/
noncomputable def pullForm (E : Fin 4 → Fin 4 → ℝ) (G : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a b => ∑ μ : Fin 4, ∑ ν : Fin 4, G μ ν * E μ a * E ν b

theorem push_toC (E : Fin 4 → Fin 4 → ℝ) (v : Fin 4 → ℝ) :
    push E (toC v) = toC (fun μ => ∑ a : Fin 4, E μ a * v a) := by
  funext μ
  simp [push, toC]

theorem push_cconj (E : Fin 4 → Fin 4 → ℝ) (u : Fin 4 → ℂ) :
    push E (cconj u) = cconj (push E u) := by
  funext μ
  simp [push, cconj, map_sum]

/-- Bilinear form of pushed vectors = pulled-back form of the vectors. -/
theorem bilin_push (E : Fin 4 → Fin 4 → ℝ) (G : Matrix (Fin 4) (Fin 4) ℝ) (u v : Fin 4 → ℂ) :
    bilin G (push E u) (push E v) = bilin (pullForm E G) u v := by
  simp only [bilin, push, pullForm, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
    Finset.sum_mul]
  simp only [Fin.sum_univ_four]
  ring

/- Slot-wise pull-backs (one index at a time); internal to the proof of `eval4_push`. -/
private noncomputable def pullA (E : Fin 4 → Fin 4 → ℝ) (W : Tensor4) : Tensor4 :=
  fun a b c d => ∑ α : Fin 4, E α a * W α b c d

private noncomputable def pullB (E : Fin 4 → Fin 4 → ℝ) (W : Tensor4) : Tensor4 :=
  fun a b c d => ∑ β : Fin 4, E β b * W a β c d

private noncomputable def pullC (E : Fin 4 → Fin 4 → ℝ) (W : Tensor4) : Tensor4 :=
  fun a b c d => ∑ μ : Fin 4, E μ c * W a b μ d

private noncomputable def pullD (E : Fin 4 → Fin 4 → ℝ) (W : Tensor4) : Tensor4 :=
  fun a b c d => ∑ ν : Fin 4, E ν d * W a b c ν

private theorem sum_mul_push (E : Fin 4 → Fin 4 → ℝ) (u : Fin 4 → ℂ) (X : Fin 4 → ℂ) :
    ∑ a : Fin 4, (∑ p : Fin 4, (E a p : ℂ) * u p) * X a =
      ∑ p : Fin 4, u p * ∑ a : Fin 4, (E a p : ℂ) * X a := by
  simp only [Fin.sum_univ_four]
  ring

/-- `eval4` written as an iterated (nested) sum. -/
theorem eval4_nested (W : Tensor4) (u v w z : Fin 4 → ℂ) :
    eval4 W u v w z = ∑ a : Fin 4, u a * ∑ b : Fin 4, v b * ∑ c : Fin 4, w c *
      ∑ d : Fin 4, z d * (W a b c d : ℂ) := by
  unfold eval4
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

private theorem eval4_push_d (E : Fin 4 → Fin 4 → ℝ) (W : Tensor4) (u v w z : Fin 4 → ℂ) :
    eval4 W u v w (push E z) = eval4 (pullD E W) u v w z := by
  simp only [eval4_nested, push, pullD]
  refine Finset.sum_congr rfl fun a _ => congrArg (u a * ·) ?_
  refine Finset.sum_congr rfl fun b _ => congrArg (v b * ·) ?_
  refine Finset.sum_congr rfl fun c _ => congrArg (w c * ·) ?_
  push_cast
  simp only [Fin.sum_univ_four]
  ring

private theorem eval4_push_c (E : Fin 4 → Fin 4 → ℝ) (W : Tensor4) (u v w z : Fin 4 → ℂ) :
    eval4 W u v (push E w) z = eval4 (pullC E W) u v w z := by
  simp only [eval4_nested, push, pullC]
  refine Finset.sum_congr rfl fun a _ => congrArg (u a * ·) ?_
  refine Finset.sum_congr rfl fun b _ => congrArg (v b * ·) ?_
  refine (sum_mul_push E w _).trans ?_
  refine Finset.sum_congr rfl fun p _ => congrArg (w p * ·) ?_
  push_cast
  simp only [Fin.sum_univ_four]
  ring

private theorem eval4_push_b (E : Fin 4 → Fin 4 → ℝ) (W : Tensor4) (u v w z : Fin 4 → ℂ) :
    eval4 W u (push E v) w z = eval4 (pullB E W) u v w z := by
  simp only [eval4_nested, push, pullB]
  refine Finset.sum_congr rfl fun a _ => congrArg (u a * ·) ?_
  refine (sum_mul_push E v _).trans ?_
  refine Finset.sum_congr rfl fun p _ => congrArg (v p * ·) ?_
  push_cast
  simp only [Fin.sum_univ_four]
  ring

private theorem eval4_push_a (E : Fin 4 → Fin 4 → ℝ) (W : Tensor4) (u v w z : Fin 4 → ℂ) :
    eval4 W (push E u) v w z = eval4 (pullA E W) u v w z := by
  simp only [eval4_nested, push, pullA]
  refine (sum_mul_push E u _).trans ?_
  refine Finset.sum_congr rfl fun p _ => congrArg (u p * ·) ?_
  push_cast
  simp only [Fin.sum_univ_four]
  ring

private theorem pull_eq_slots (E : Fin 4 → Fin 4 → ℝ) (W : Tensor4) :
    pull E W = pullD E (pullC E (pullB E (pullA E W))) := by
  funext a b c d
  simp only [pull, pullA, pullB, pullC, pullD, Fin.sum_univ_four]
  ring

/-- Multilinear evaluation on pushed vectors = evaluation of the pulled-back tensor. -/
theorem eval4_push (E : Fin 4 → Fin 4 → ℝ) (W : Tensor4) (u v w z : Fin 4 → ℂ) :
    eval4 W (push E u) (push E v) (push E w) (push E z) = eval4 (pull E W) u v w z := by
  rw [eval4_push_a, eval4_push_b, eval4_push_c, eval4_push_d, pull_eq_slots]

/-- Transport a null tetrad along a change of basis `E` with `EᵀGE = H`. -/
noncomputable def NullTetrad.map {G H : Matrix (Fin 4) (Fin 4) ℝ} (T : NullTetrad H)
    (E : Fin 4 → Fin 4 → ℝ) (hE : pullForm E G = H) : NullTetrad G where
  l := fun μ => ∑ a : Fin 4, E μ a * T.l a
  n := fun μ => ∑ a : Fin 4, E μ a * T.n a
  m := push E T.m
  l_null := by rw [← push_toC, bilin_push, hE]; exact T.l_null
  n_null := by rw [← push_toC, bilin_push, hE]; exact T.n_null
  l_n := by rw [← push_toC, ← push_toC, bilin_push, hE]; exact T.l_n
  m_null := by rw [bilin_push, hE]; exact T.m_null
  m_mbar := by rw [← push_cconj, bilin_push, hE]; exact T.m_mbar
  l_m := by rw [← push_toC, bilin_push, hE]; exact T.l_m
  n_m := by rw [← push_toC, bilin_push, hE]; exact T.n_m

namespace NullTetrad

variable {G H : Matrix (Fin 4) (Fin 4) ℝ} (T : NullTetrad H) (E : Fin 4 → Fin 4 → ℝ)
  (hE : pullForm E G = H) (W : Tensor4)

theorem map_psi0 : (T.map E hE).psi0 W = T.psi0 (pull E W) := by
  simp only [psi0, map]; rw [← push_toC, eval4_push]

theorem map_psi1 : (T.map E hE).psi1 W = T.psi1 (pull E W) := by
  simp only [psi1, map]; rw [← push_toC, ← push_toC, eval4_push]

theorem map_psi2 : (T.map E hE).psi2 W = T.psi2 (pull E W) := by
  simp only [psi2, mbar, map]; rw [← push_toC, ← push_toC, ← push_cconj, eval4_push]

theorem map_psi3 : (T.map E hE).psi3 W = T.psi3 (pull E W) := by
  simp only [psi3, mbar, map]; rw [← push_toC, ← push_toC, ← push_cconj, eval4_push]

theorem map_psi4 : (T.map E hE).psi4 W = T.psi4 (pull E W) := by
  simp only [psi4, mbar, map]; rw [← push_toC, ← push_cconj, eval4_push]

theorem map_invI : (T.map E hE).invI W = T.invI (pull E W) := by
  simp only [invI, map_psi0, map_psi1, map_psi2, map_psi3, map_psi4]

theorem map_invJ : (T.map E hE).invJ W = T.invJ (pull E W) := by
  simp only [invJ, map_psi0, map_psi1, map_psi2, map_psi3, map_psi4]

end NullTetrad

/-! ## The standard null tetrad of an orthonormal frame -/

/-- The Minkowski frame metric `η = diag(-1, 1, 1, 1)`. -/
noncomputable abbrev eta : Matrix (Fin 4) (Fin 4) ℝ := etaMatrix 3 (-1)

/-- `1/√2`. -/
noncomputable def isqrt2 : ℝ := (Real.sqrt 2)⁻¹

theorem isqrt2_sq : isqrt2 ^ 2 = 1 / 2 := by
  rw [isqrt2, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

theorem isqrt2_sq_C : (isqrt2 : ℂ) ^ 2 = 1 / 2 := by
  have h := congrArg (fun t : ℝ => (t : ℂ)) isqrt2_sq
  push_cast at h
  exact h

private theorem eta_apply (μ ν : Fin 4) :
    (eta μ ν : ℂ) = if μ = ν then (if μ = 0 then -1 else 1) else 0 := by
  fin_cases μ <;> fin_cases ν <;> simp [etaMatrix, sigDiag] <;> rfl

private theorem bilin_eta (u v : Fin 4 → ℂ) :
    bilin eta u v = -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp only [bilin, eta_apply, Fin.sum_univ_four]
  simp

/-- The standard null tetrad of an orthonormal frame `(e₀, e₁, e₂, e₃)`:
`l = (e₀ + e₁)/√2`, `n = (e₀ - e₁)/√2`, `m = (e₂ + i e₃)/√2`. -/
noncomputable def stdTetrad : NullTetrad eta where
  l := ![isqrt2, isqrt2, 0, 0]
  n := ![isqrt2, -isqrt2, 0, 0]
  m := ![0, 0, (isqrt2 : ℂ), (isqrt2 : ℂ) * I]
  l_null := by rw [bilin_eta]; simp [toC]
  n_null := by rw [bilin_eta]; simp [toC]
  l_n := by
    rw [bilin_eta]; simp [toC]
    linear_combination (-2) * isqrt2_sq_C
  m_null := by
    rw [bilin_eta]; simp
    ring_nf; rw [I_sq]; ring
  m_mbar := by
    rw [bilin_eta]; simp [cconj]
    ring_nf; rw [I_sq]; linear_combination 2 * isqrt2_sq_C
  l_m := by rw [bilin_eta]; simp [toC]
  n_m := by rw [bilin_eta]; simp [toC]

/-! ## Weyl scalars of the standard tetrad in frame components -/

/-- `psi0` of the standard tetrad in terms of frame components. -/
theorem std_psi0 (W : Tensor4) :
    stdTetrad.psi0 W = (isqrt2 : ℂ) ^ 4 *
      ((W 0 2 0 2 : ℂ) * (1) * (1) * (1) * (1) +
        (W 0 2 0 3 : ℂ) * (1) * (1) * (1) * (I) +
        (W 0 2 1 2 : ℂ) * (1) * (1) * (1) * (1) +
        (W 0 2 1 3 : ℂ) * (1) * (1) * (1) * (I) +
        (W 0 3 0 2 : ℂ) * (1) * (I) * (1) * (1) +
        (W 0 3 0 3 : ℂ) * (1) * (I) * (1) * (I) +
        (W 0 3 1 2 : ℂ) * (1) * (I) * (1) * (1) +
        (W 0 3 1 3 : ℂ) * (1) * (I) * (1) * (I) +
        (W 1 2 0 2 : ℂ) * (1) * (1) * (1) * (1) +
        (W 1 2 0 3 : ℂ) * (1) * (1) * (1) * (I) +
        (W 1 2 1 2 : ℂ) * (1) * (1) * (1) * (1) +
        (W 1 2 1 3 : ℂ) * (1) * (1) * (1) * (I) +
        (W 1 3 0 2 : ℂ) * (1) * (I) * (1) * (1) +
        (W 1 3 0 3 : ℂ) * (1) * (I) * (1) * (I) +
        (W 1 3 1 2 : ℂ) * (1) * (I) * (1) * (1) +
        (W 1 3 1 3 : ℂ) * (1) * (I) * (1) * (I)) := by
  simp only [NullTetrad.psi0, eval4_nested, stdTetrad, toC, Fin.sum_univ_four]
  simp
  ring

/-- `psi1` of the standard tetrad in terms of frame components. -/
theorem std_psi1 (W : Tensor4) :
    stdTetrad.psi1 W = (isqrt2 : ℂ) ^ 4 *
      ((W 0 0 0 2 : ℂ) * (1) * (1) * (1) * (1) +
        (W 0 0 0 3 : ℂ) * (1) * (1) * (1) * (I) +
        (W 0 0 1 2 : ℂ) * (1) * (1) * (1) * (1) +
        (W 0 0 1 3 : ℂ) * (1) * (1) * (1) * (I) +
        (W 0 1 0 2 : ℂ) * (1) * (-1) * (1) * (1) +
        (W 0 1 0 3 : ℂ) * (1) * (-1) * (1) * (I) +
        (W 0 1 1 2 : ℂ) * (1) * (-1) * (1) * (1) +
        (W 0 1 1 3 : ℂ) * (1) * (-1) * (1) * (I) +
        (W 1 0 0 2 : ℂ) * (1) * (1) * (1) * (1) +
        (W 1 0 0 3 : ℂ) * (1) * (1) * (1) * (I) +
        (W 1 0 1 2 : ℂ) * (1) * (1) * (1) * (1) +
        (W 1 0 1 3 : ℂ) * (1) * (1) * (1) * (I) +
        (W 1 1 0 2 : ℂ) * (1) * (-1) * (1) * (1) +
        (W 1 1 0 3 : ℂ) * (1) * (-1) * (1) * (I) +
        (W 1 1 1 2 : ℂ) * (1) * (-1) * (1) * (1) +
        (W 1 1 1 3 : ℂ) * (1) * (-1) * (1) * (I)) := by
  simp only [NullTetrad.psi1, eval4_nested, stdTetrad, toC, Fin.sum_univ_four]
  simp
  ring

/-- `psi2` of the standard tetrad in terms of frame components. -/
theorem std_psi2 (W : Tensor4) :
    stdTetrad.psi2 W = (isqrt2 : ℂ) ^ 4 *
      ((W 0 2 2 0 : ℂ) * (1) * (1) * (1) * (1) +
        (W 0 2 2 1 : ℂ) * (1) * (1) * (1) * (-1) +
        (W 0 2 3 0 : ℂ) * (1) * (1) * (-I) * (1) +
        (W 0 2 3 1 : ℂ) * (1) * (1) * (-I) * (-1) +
        (W 0 3 2 0 : ℂ) * (1) * (I) * (1) * (1) +
        (W 0 3 2 1 : ℂ) * (1) * (I) * (1) * (-1) +
        (W 0 3 3 0 : ℂ) * (1) * (I) * (-I) * (1) +
        (W 0 3 3 1 : ℂ) * (1) * (I) * (-I) * (-1) +
        (W 1 2 2 0 : ℂ) * (1) * (1) * (1) * (1) +
        (W 1 2 2 1 : ℂ) * (1) * (1) * (1) * (-1) +
        (W 1 2 3 0 : ℂ) * (1) * (1) * (-I) * (1) +
        (W 1 2 3 1 : ℂ) * (1) * (1) * (-I) * (-1) +
        (W 1 3 2 0 : ℂ) * (1) * (I) * (1) * (1) +
        (W 1 3 2 1 : ℂ) * (1) * (I) * (1) * (-1) +
        (W 1 3 3 0 : ℂ) * (1) * (I) * (-I) * (1) +
        (W 1 3 3 1 : ℂ) * (1) * (I) * (-I) * (-1)) := by
  simp only [NullTetrad.psi2, NullTetrad.mbar, eval4_nested, stdTetrad, toC, cconj,
    Fin.sum_univ_four]
  simp
  ring

/-- `psi3` of the standard tetrad in terms of frame components. -/
theorem std_psi3 (W : Tensor4) :
    stdTetrad.psi3 W = (isqrt2 : ℂ) ^ 4 *
      ((W 0 0 2 0 : ℂ) * (1) * (1) * (1) * (1) +
        (W 0 0 2 1 : ℂ) * (1) * (1) * (1) * (-1) +
        (W 0 0 3 0 : ℂ) * (1) * (1) * (-I) * (1) +
        (W 0 0 3 1 : ℂ) * (1) * (1) * (-I) * (-1) +
        (W 0 1 2 0 : ℂ) * (1) * (-1) * (1) * (1) +
        (W 0 1 2 1 : ℂ) * (1) * (-1) * (1) * (-1) +
        (W 0 1 3 0 : ℂ) * (1) * (-1) * (-I) * (1) +
        (W 0 1 3 1 : ℂ) * (1) * (-1) * (-I) * (-1) +
        (W 1 0 2 0 : ℂ) * (1) * (1) * (1) * (1) +
        (W 1 0 2 1 : ℂ) * (1) * (1) * (1) * (-1) +
        (W 1 0 3 0 : ℂ) * (1) * (1) * (-I) * (1) +
        (W 1 0 3 1 : ℂ) * (1) * (1) * (-I) * (-1) +
        (W 1 1 2 0 : ℂ) * (1) * (-1) * (1) * (1) +
        (W 1 1 2 1 : ℂ) * (1) * (-1) * (1) * (-1) +
        (W 1 1 3 0 : ℂ) * (1) * (-1) * (-I) * (1) +
        (W 1 1 3 1 : ℂ) * (1) * (-1) * (-I) * (-1)) := by
  simp only [NullTetrad.psi3, NullTetrad.mbar, eval4_nested, stdTetrad, toC, cconj,
    Fin.sum_univ_four]
  simp
  ring

/-- `psi4` of the standard tetrad in terms of frame components. -/
theorem std_psi4 (W : Tensor4) :
    stdTetrad.psi4 W = (isqrt2 : ℂ) ^ 4 *
      ((W 0 2 0 2 : ℂ) * (1) * (1) * (1) * (1) +
        (W 0 2 0 3 : ℂ) * (1) * (1) * (1) * (-I) +
        (W 0 2 1 2 : ℂ) * (1) * (1) * (-1) * (1) +
        (W 0 2 1 3 : ℂ) * (1) * (1) * (-1) * (-I) +
        (W 0 3 0 2 : ℂ) * (1) * (-I) * (1) * (1) +
        (W 0 3 0 3 : ℂ) * (1) * (-I) * (1) * (-I) +
        (W 0 3 1 2 : ℂ) * (1) * (-I) * (-1) * (1) +
        (W 0 3 1 3 : ℂ) * (1) * (-I) * (-1) * (-I) +
        (W 1 2 0 2 : ℂ) * (-1) * (1) * (1) * (1) +
        (W 1 2 0 3 : ℂ) * (-1) * (1) * (1) * (-I) +
        (W 1 2 1 2 : ℂ) * (-1) * (1) * (-1) * (1) +
        (W 1 2 1 3 : ℂ) * (-1) * (1) * (-1) * (-I) +
        (W 1 3 0 2 : ℂ) * (-1) * (-I) * (1) * (1) +
        (W 1 3 0 3 : ℂ) * (-1) * (-I) * (1) * (-I) +
        (W 1 3 1 2 : ℂ) * (-1) * (-I) * (-1) * (1) +
        (W 1 3 1 3 : ℂ) * (-1) * (-I) * (-1) * (-I)) := by
  simp only [NullTetrad.psi4, NullTetrad.mbar, eval4_nested, stdTetrad, toC, cconj,
    Fin.sum_univ_four]
  simp
  ring

end NP

end PseudoRiemannian
