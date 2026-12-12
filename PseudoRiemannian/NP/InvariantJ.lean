import PseudoRiemannian.NP.WeylBridge
import PseudoRiemannian.Analysis.InextendibilityCurvatureOperator

/-!
# Tetrad independence of the Newman–Penrose invariant `J`, and consequences

`NP/Invariance.lean` proves the tetrad independence of `I` (up to orientation). This module does
the same for the cubic invariant `J`, via the *frame pair operator*
`O_F = (η ⊗ η) · pairMat F` of a frame tensor `F` (`framePairOp`, entries `η_a η_b F_{abcd}`).

## Main results

* `stdTetrad_invJ_eq_cubic`: for Weyl-like `F`, `96 J = tr O³ − i tr (O² O_{⋆F})` in the standard
  tetrad (`frameCubic`, `frameCubicDual`). Proved on the ten-parameter normal form
  (`IsWeylLike.eq_weylOfParams`), one row of the trace at a time.
* `framePairOp_dual`: `O_{⋆F} = ½ O_ε O_F` for `F` antisymmetric in its first pair.
* `framePairOp_pull`: for `Eᵀ G E = η`, `O_{E^*W} = (M⁻¹ ⊗ M⁻¹) (G⁻¹ ⊗ G⁻¹) pairMat W (M ⊗ M)`
  (`M = Matrix.of E`), so `tr O³` (`frameCubic_pull_eq`) is frame independent and
  `det E · tr (O² O_{⋆F})` is (`frameCubicDual_pull_mul_det`).
* `NullTetrad.invJ_eq_of_frame_det_eq`, `NullTetrad.invJ_eq_conj_of_frame_det_eq_neg`,
  `NullTetrad.invJ_eq_or_eq_conj`: the oriented tetrad independence of `J`.
* `IsTypeD.invI_cube_eq`: for `W` of type D (Weyl-like in every `G`-orthonormal frame), the
  speciality relation `I³ = 27 J²` holds in *every* null tetrad.
* `IsTypeN.not_typeIII`: types N and III are exclusive (the invariant "`O² = 0`").

As for `I`, "orientation" means the sign of `det` of the orthonormal frame `NullTetrad.frame`
built from each tetrad; the conjugate branch is realised by `NullTetrad.swap_invJ`.
* Metric level: `MetricField.invJ_eq_or_eq_conj`, `MetricField.IsPetrovD.invI_cube_eq`,
  `MetricField.IsPetrovN.not_typeIII`, `kerr_invI_cube_any_tetrad`.
-/

namespace PseudoRiemannian

namespace NP

open Complex ComplexConjugate
open scoped Matrix Kronecker

def pairMat (W : Tensor4) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ :=
  Matrix.of fun i j => W i.1 i.2 j.1 j.2

/-- The pair operator `(K ⊗ K) · pairMat W` (raise the first pair with the kernel `K`). -/
noncomputable def pairOp (K : Matrix (Fin 4) (Fin 4) ℝ) (W : Tensor4) :
    Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ :=
  (K ⊗ₖ K) * pairMat W

/-- The pair operator of a frame tensor, `η_a η_b F_{abcd}`, i.e. the operator `F^{ab}{}_{cd}` (first pair raised)
in an orthonormal frame of `η = diag(-1, 1, 1, 1)`. -/
noncomputable def framePairOp (F : Tensor4) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ :=
  pairOp eta F

/-- Entries of the frame pair operator. -/
theorem framePairOp_apply (F : Tensor4) (i j : Fin 4 × Fin 4) :
    framePairOp F i j = sigDiag 3 (-1) i.1 * sigDiag 3 (-1) i.2 * F i.1 i.2 j.1 j.2 := by
  have h : (eta : Matrix (Fin 4) (Fin 4) ℝ) = Matrix.diagonal fun i : Fin 4 => sigDiag 3 (-1) i := rfl
  unfold framePairOp pairOp
  rw [h, Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_mul]
  rfl

/-- The cubic frame contraction `F^{ab}{}_{cd} F^{cd}{}_{ef} F^{ef}{}_{ab} = tr (O³)`. -/
noncomputable def frameCubic (F : Tensor4) : ℝ := ((framePairOp F) ^ 3).trace

/-- The cubic frame contraction with one factor dualised, `F F ⋆F = tr (O · O · O_{⋆F})`
(left dual, lower `ε₀₁₂₃ = +1`). -/
noncomputable def frameCubicDual (F : Tensor4) : ℝ :=
  (framePairOp F * framePairOp F * framePairOp (lorentzLeftDual F)).trace

/-- The `(a, b)` row of the expansion of `frameCubic`. -/
private noncomputable def cubRow (F : Tensor4) (a b : Fin 4) : ℝ :=
  ∑ c : Fin 4, ∑ d : Fin 4, ∑ e : Fin 4, ∑ f : Fin 4,
      ((sigDiag 3 (-1) a * sigDiag 3 (-1) b * F a b c d) *
      ((sigDiag 3 (-1) c * sigDiag 3 (-1) d * F c d e f) *
      (sigDiag 3 (-1) e * sigDiag 3 (-1) f * F e f a b)))

/-- The `(a, b)` row of the expansion of `frameCubicDual`. -/
private noncomputable def cubDualRow (F : Tensor4) (a b : Fin 4) : ℝ :=
  ∑ c : Fin 4, ∑ d : Fin 4, ∑ e : Fin 4, ∑ f : Fin 4,
      ((sigDiag 3 (-1) a * sigDiag 3 (-1) b * F a b c d) *
      ((sigDiag 3 (-1) c * sigDiag 3 (-1) d * F c d e f) *
      (sigDiag 3 (-1) e * sigDiag 3 (-1) f * lorentzLeftDual F e f a b)))

private theorem trace_three (A B C : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) :
    (A * B * C).trace = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ e : Fin 4,
      ∑ f : Fin 4, A (a, b) (c, d) * (B (c, d) (e, f) * C (e, f) (a, b)) := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]

/-- `frameCubic` as a sum of rows. -/
private theorem frameCubic_eq_rows (F : Tensor4) :
    frameCubic F = ∑ a : Fin 4, ∑ b : Fin 4, cubRow F a b := by
  unfold frameCubic
  rw [pow_succ, pow_succ, pow_one, trace_three]
  simp only [framePairOp_apply, cubRow]

/-- `frameCubicDual` as a sum of rows. -/
private theorem frameCubicDual_eq_rows (F : Tensor4) :
    frameCubicDual F = ∑ a : Fin 4, ∑ b : Fin 4, cubDualRow F a b := by
  unfold frameCubicDual
  rw [trace_three]
  simp only [framePairOp_apply, cubDualRow]


private theorem cubRow_weyl_00 (x : Fin 10 → ℝ) :
    cubRow (weylOfParams x) 0 0 = 0 := by
  simp [cubRow, Fin.sum_univ_four, weylOfParams]

private theorem cubRow_weyl_01 (x : Fin 10 → ℝ) :
    cubRow (weylOfParams x) 0 1 = -4*x 0^3 - 8*x 0*x 2^2 - 4*x 0*x 3^2 + 4*x 0*x 5^2 + 8*x 0*x 6^2 + 12*x 0*x 7^2 - 4*x 1*x 2^2 + 4*x 1*x 3^2 - 4*x 1*x 5^2 + 4*x 1*x 6^2 - 8*x 2*x 3*x 4 + 8*x 2*x 5*x 8 - 16*x 2*x 6*x 7 + 8*x 2*x 6*x 9 + 8*x 3*x 5*x 7 + 8*x 3*x 5*x 9 - 8*x 3*x 6*x 8 - 8*x 4*x 5*x 6 := by
  simp [cubRow, Fin.sum_univ_four, weylOfParams]
  ring

private theorem cubRow_weyl_02 (x : Fin 10 → ℝ) :
    cubRow (weylOfParams x) 0 2 = -4*x 0*x 2^2 + 4*x 0*x 4^2 + 4*x 0*x 6^2 - 4*x 0*x 8^2 - 4*x 1^3 - 8*x 1*x 2^2 - 4*x 1*x 4^2 + 8*x 1*x 6^2 + 4*x 1*x 8^2 + 12*x 1*x 9^2 - 8*x 2*x 3*x 4 + 8*x 2*x 5*x 8 - 8*x 2*x 6*x 7 + 16*x 2*x 6*x 9 - 8*x 3*x 6*x 8 - 8*x 4*x 5*x 6 - 8*x 4*x 7*x 8 - 8*x 4*x 8*x 9 := by
  simp [cubRow, Fin.sum_univ_four, weylOfParams]
  ring

private theorem cubRow_weyl_03 (x : Fin 10 → ℝ) :
    cubRow (weylOfParams x) 0 3 = 4*x 0^3 + 12*x 0^2*x 1 + 12*x 0*x 1^2 + 4*x 0*x 3^2 + 8*x 0*x 4^2 - 4*x 0*x 5^2 - 12*x 0*x 7^2 + 24*x 0*x 7*x 9 - 8*x 0*x 8^2 - 12*x 0*x 9^2 + 4*x 1^3 + 8*x 1*x 3^2 + 4*x 1*x 4^2 - 8*x 1*x 5^2 - 12*x 1*x 7^2 + 24*x 1*x 7*x 9 - 4*x 1*x 8^2 - 12*x 1*x 9^2 - 8*x 2*x 3*x 4 + 8*x 2*x 5*x 8 - 8*x 3*x 5*x 7 + 16*x 3*x 5*x 9 - 8*x 3*x 6*x 8 - 8*x 4*x 5*x 6 - 16*x 4*x 7*x 8 + 8*x 4*x 8*x 9 := by
  simp [cubRow, Fin.sum_univ_four, weylOfParams]
  ring

private theorem cubRow_weyl_10 (x : Fin 10 → ℝ) :
    cubRow (weylOfParams x) 1 0 = -4*x 0^3 - 8*x 0*x 2^2 - 4*x 0*x 3^2 + 4*x 0*x 5^2 + 8*x 0*x 6^2 + 12*x 0*x 7^2 - 4*x 1*x 2^2 + 4*x 1*x 3^2 - 4*x 1*x 5^2 + 4*x 1*x 6^2 - 8*x 2*x 3*x 4 + 8*x 2*x 5*x 8 - 16*x 2*x 6*x 7 + 8*x 2*x 6*x 9 + 8*x 3*x 5*x 7 + 8*x 3*x 5*x 9 - 8*x 3*x 6*x 8 - 8*x 4*x 5*x 6 := by
  simp [cubRow, Fin.sum_univ_four, weylOfParams]
  ring

private theorem cubRow_weyl_11 (x : Fin 10 → ℝ) :
    cubRow (weylOfParams x) 1 1 = 0 := by
  simp [cubRow, Fin.sum_univ_four, weylOfParams]

private theorem cubRow_weyl_12 (x : Fin 10 → ℝ) :
    cubRow (weylOfParams x) 1 2 = 4*x 0^3 + 12*x 0^2*x 1 + 12*x 0*x 1^2 + 4*x 0*x 3^2 + 8*x 0*x 4^2 - 4*x 0*x 5^2 - 12*x 0*x 7^2 + 24*x 0*x 7*x 9 - 8*x 0*x 8^2 - 12*x 0*x 9^2 + 4*x 1^3 + 8*x 1*x 3^2 + 4*x 1*x 4^2 - 8*x 1*x 5^2 - 12*x 1*x 7^2 + 24*x 1*x 7*x 9 - 4*x 1*x 8^2 - 12*x 1*x 9^2 - 8*x 2*x 3*x 4 + 8*x 2*x 5*x 8 - 8*x 3*x 5*x 7 + 16*x 3*x 5*x 9 - 8*x 3*x 6*x 8 - 8*x 4*x 5*x 6 - 16*x 4*x 7*x 8 + 8*x 4*x 8*x 9 := by
  simp [cubRow, Fin.sum_univ_four, weylOfParams]
  ring

private theorem cubRow_weyl_13 (x : Fin 10 → ℝ) :
    cubRow (weylOfParams x) 1 3 = -4*x 0*x 2^2 + 4*x 0*x 4^2 + 4*x 0*x 6^2 - 4*x 0*x 8^2 - 4*x 1^3 - 8*x 1*x 2^2 - 4*x 1*x 4^2 + 8*x 1*x 6^2 + 4*x 1*x 8^2 + 12*x 1*x 9^2 - 8*x 2*x 3*x 4 + 8*x 2*x 5*x 8 - 8*x 2*x 6*x 7 + 16*x 2*x 6*x 9 - 8*x 3*x 6*x 8 - 8*x 4*x 5*x 6 - 8*x 4*x 7*x 8 - 8*x 4*x 8*x 9 := by
  simp [cubRow, Fin.sum_univ_four, weylOfParams]
  ring

private theorem cubRow_weyl_20 (x : Fin 10 → ℝ) :
    cubRow (weylOfParams x) 2 0 = -4*x 0*x 2^2 + 4*x 0*x 4^2 + 4*x 0*x 6^2 - 4*x 0*x 8^2 - 4*x 1^3 - 8*x 1*x 2^2 - 4*x 1*x 4^2 + 8*x 1*x 6^2 + 4*x 1*x 8^2 + 12*x 1*x 9^2 - 8*x 2*x 3*x 4 + 8*x 2*x 5*x 8 - 8*x 2*x 6*x 7 + 16*x 2*x 6*x 9 - 8*x 3*x 6*x 8 - 8*x 4*x 5*x 6 - 8*x 4*x 7*x 8 - 8*x 4*x 8*x 9 := by
  simp [cubRow, Fin.sum_univ_four, weylOfParams]
  ring

private theorem cubRow_weyl_21 (x : Fin 10 → ℝ) :
    cubRow (weylOfParams x) 2 1 = 4*x 0^3 + 12*x 0^2*x 1 + 12*x 0*x 1^2 + 4*x 0*x 3^2 + 8*x 0*x 4^2 - 4*x 0*x 5^2 - 12*x 0*x 7^2 + 24*x 0*x 7*x 9 - 8*x 0*x 8^2 - 12*x 0*x 9^2 + 4*x 1^3 + 8*x 1*x 3^2 + 4*x 1*x 4^2 - 8*x 1*x 5^2 - 12*x 1*x 7^2 + 24*x 1*x 7*x 9 - 4*x 1*x 8^2 - 12*x 1*x 9^2 - 8*x 2*x 3*x 4 + 8*x 2*x 5*x 8 - 8*x 3*x 5*x 7 + 16*x 3*x 5*x 9 - 8*x 3*x 6*x 8 - 8*x 4*x 5*x 6 - 16*x 4*x 7*x 8 + 8*x 4*x 8*x 9 := by
  simp [cubRow, Fin.sum_univ_four, weylOfParams]
  ring

private theorem cubRow_weyl_22 (x : Fin 10 → ℝ) :
    cubRow (weylOfParams x) 2 2 = 0 := by
  simp [cubRow, Fin.sum_univ_four, weylOfParams]

private theorem cubRow_weyl_23 (x : Fin 10 → ℝ) :
    cubRow (weylOfParams x) 2 3 = -4*x 0^3 - 8*x 0*x 2^2 - 4*x 0*x 3^2 + 4*x 0*x 5^2 + 8*x 0*x 6^2 + 12*x 0*x 7^2 - 4*x 1*x 2^2 + 4*x 1*x 3^2 - 4*x 1*x 5^2 + 4*x 1*x 6^2 - 8*x 2*x 3*x 4 + 8*x 2*x 5*x 8 - 16*x 2*x 6*x 7 + 8*x 2*x 6*x 9 + 8*x 3*x 5*x 7 + 8*x 3*x 5*x 9 - 8*x 3*x 6*x 8 - 8*x 4*x 5*x 6 := by
  simp [cubRow, Fin.sum_univ_four, weylOfParams]
  ring

private theorem cubRow_weyl_30 (x : Fin 10 → ℝ) :
    cubRow (weylOfParams x) 3 0 = 4*x 0^3 + 12*x 0^2*x 1 + 12*x 0*x 1^2 + 4*x 0*x 3^2 + 8*x 0*x 4^2 - 4*x 0*x 5^2 - 12*x 0*x 7^2 + 24*x 0*x 7*x 9 - 8*x 0*x 8^2 - 12*x 0*x 9^2 + 4*x 1^3 + 8*x 1*x 3^2 + 4*x 1*x 4^2 - 8*x 1*x 5^2 - 12*x 1*x 7^2 + 24*x 1*x 7*x 9 - 4*x 1*x 8^2 - 12*x 1*x 9^2 - 8*x 2*x 3*x 4 + 8*x 2*x 5*x 8 - 8*x 3*x 5*x 7 + 16*x 3*x 5*x 9 - 8*x 3*x 6*x 8 - 8*x 4*x 5*x 6 - 16*x 4*x 7*x 8 + 8*x 4*x 8*x 9 := by
  simp [cubRow, Fin.sum_univ_four, weylOfParams]
  ring

private theorem cubRow_weyl_31 (x : Fin 10 → ℝ) :
    cubRow (weylOfParams x) 3 1 = -4*x 0*x 2^2 + 4*x 0*x 4^2 + 4*x 0*x 6^2 - 4*x 0*x 8^2 - 4*x 1^3 - 8*x 1*x 2^2 - 4*x 1*x 4^2 + 8*x 1*x 6^2 + 4*x 1*x 8^2 + 12*x 1*x 9^2 - 8*x 2*x 3*x 4 + 8*x 2*x 5*x 8 - 8*x 2*x 6*x 7 + 16*x 2*x 6*x 9 - 8*x 3*x 6*x 8 - 8*x 4*x 5*x 6 - 8*x 4*x 7*x 8 - 8*x 4*x 8*x 9 := by
  simp [cubRow, Fin.sum_univ_four, weylOfParams]
  ring

private theorem cubRow_weyl_32 (x : Fin 10 → ℝ) :
    cubRow (weylOfParams x) 3 2 = -4*x 0^3 - 8*x 0*x 2^2 - 4*x 0*x 3^2 + 4*x 0*x 5^2 + 8*x 0*x 6^2 + 12*x 0*x 7^2 - 4*x 1*x 2^2 + 4*x 1*x 3^2 - 4*x 1*x 5^2 + 4*x 1*x 6^2 - 8*x 2*x 3*x 4 + 8*x 2*x 5*x 8 - 16*x 2*x 6*x 7 + 8*x 2*x 6*x 9 + 8*x 3*x 5*x 7 + 8*x 3*x 5*x 9 - 8*x 3*x 6*x 8 - 8*x 4*x 5*x 6 := by
  simp [cubRow, Fin.sum_univ_four, weylOfParams]
  ring

private theorem cubRow_weyl_33 (x : Fin 10 → ℝ) :
    cubRow (weylOfParams x) 3 3 = 0 := by
  simp [cubRow, Fin.sum_univ_four, weylOfParams]

private theorem cubDualRow_weyl_00 (x : Fin 10 → ℝ) :
    cubDualRow (weylOfParams x) 0 0 = 0 := by
  simp [cubDualRow, Fin.sum_univ_four, weylOfParams, lorentzLeftDual]

private theorem cubDualRow_weyl_01 (x : Fin 10 → ℝ) :
    cubDualRow (weylOfParams x) 0 1 = -12*x 0^2*x 7 + 16*x 0*x 2*x 6 - 8*x 0*x 3*x 5 + 8*x 1*x 2*x 6 + 8*x 1*x 3*x 5 - 8*x 2^2*x 7 + 4*x 2^2*x 9 - 8*x 2*x 3*x 8 - 8*x 2*x 4*x 5 - 4*x 3^2*x 7 - 4*x 3^2*x 9 + 8*x 3*x 4*x 6 + 4*x 5^2*x 7 + 4*x 5^2*x 9 - 8*x 5*x 6*x 8 + 8*x 6^2*x 7 - 4*x 6^2*x 9 + 4*x 7^3 := by
  simp [cubDualRow, Fin.sum_univ_four, weylOfParams, lorentzLeftDual]
  ring

private theorem cubDualRow_weyl_02 (x : Fin 10 → ℝ) :
    cubDualRow (weylOfParams x) 0 2 = 8*x 0*x 2*x 6 + 8*x 0*x 4*x 8 + 12*x 1^2*x 9 + 16*x 1*x 2*x 6 - 8*x 1*x 4*x 8 - 4*x 2^2*x 7 + 8*x 2^2*x 9 - 8*x 2*x 3*x 8 - 8*x 2*x 4*x 5 + 8*x 3*x 4*x 6 + 4*x 4^2*x 7 + 4*x 4^2*x 9 - 8*x 5*x 6*x 8 + 4*x 6^2*x 7 - 8*x 6^2*x 9 - 4*x 7*x 8^2 - 4*x 8^2*x 9 - 4*x 9^3 := by
  simp [cubDualRow, Fin.sum_univ_four, weylOfParams, lorentzLeftDual]
  ring

private theorem cubDualRow_weyl_03 (x : Fin 10 → ℝ) :
    cubDualRow (weylOfParams x) 0 3 = 12*x 0^2*x 7 - 12*x 0^2*x 9 + 24*x 0*x 1*x 7 - 24*x 0*x 1*x 9 + 8*x 0*x 3*x 5 + 16*x 0*x 4*x 8 + 12*x 1^2*x 7 - 12*x 1^2*x 9 + 16*x 1*x 3*x 5 + 8*x 1*x 4*x 8 - 8*x 2*x 3*x 8 - 8*x 2*x 4*x 5 + 4*x 3^2*x 7 - 8*x 3^2*x 9 + 8*x 3*x 4*x 6 + 8*x 4^2*x 7 - 4*x 4^2*x 9 - 4*x 5^2*x 7 + 8*x 5^2*x 9 - 8*x 5*x 6*x 8 - 4*x 7^3 + 12*x 7^2*x 9 - 8*x 7*x 8^2 - 12*x 7*x 9^2 + 4*x 8^2*x 9 + 4*x 9^3 := by
  simp [cubDualRow, Fin.sum_univ_four, weylOfParams, lorentzLeftDual]
  ring

private theorem cubDualRow_weyl_10 (x : Fin 10 → ℝ) :
    cubDualRow (weylOfParams x) 1 0 = -12*x 0^2*x 7 + 16*x 0*x 2*x 6 - 8*x 0*x 3*x 5 + 8*x 1*x 2*x 6 + 8*x 1*x 3*x 5 - 8*x 2^2*x 7 + 4*x 2^2*x 9 - 8*x 2*x 3*x 8 - 8*x 2*x 4*x 5 - 4*x 3^2*x 7 - 4*x 3^2*x 9 + 8*x 3*x 4*x 6 + 4*x 5^2*x 7 + 4*x 5^2*x 9 - 8*x 5*x 6*x 8 + 8*x 6^2*x 7 - 4*x 6^2*x 9 + 4*x 7^3 := by
  simp [cubDualRow, Fin.sum_univ_four, weylOfParams, lorentzLeftDual]
  ring

private theorem cubDualRow_weyl_11 (x : Fin 10 → ℝ) :
    cubDualRow (weylOfParams x) 1 1 = 0 := by
  simp [cubDualRow, Fin.sum_univ_four, weylOfParams, lorentzLeftDual]

private theorem cubDualRow_weyl_12 (x : Fin 10 → ℝ) :
    cubDualRow (weylOfParams x) 1 2 = 12*x 0^2*x 7 - 12*x 0^2*x 9 + 24*x 0*x 1*x 7 - 24*x 0*x 1*x 9 + 8*x 0*x 3*x 5 + 16*x 0*x 4*x 8 + 12*x 1^2*x 7 - 12*x 1^2*x 9 + 16*x 1*x 3*x 5 + 8*x 1*x 4*x 8 - 8*x 2*x 3*x 8 - 8*x 2*x 4*x 5 + 4*x 3^2*x 7 - 8*x 3^2*x 9 + 8*x 3*x 4*x 6 + 8*x 4^2*x 7 - 4*x 4^2*x 9 - 4*x 5^2*x 7 + 8*x 5^2*x 9 - 8*x 5*x 6*x 8 - 4*x 7^3 + 12*x 7^2*x 9 - 8*x 7*x 8^2 - 12*x 7*x 9^2 + 4*x 8^2*x 9 + 4*x 9^3 := by
  simp [cubDualRow, Fin.sum_univ_four, weylOfParams, lorentzLeftDual]
  ring

private theorem cubDualRow_weyl_13 (x : Fin 10 → ℝ) :
    cubDualRow (weylOfParams x) 1 3 = 8*x 0*x 2*x 6 + 8*x 0*x 4*x 8 + 12*x 1^2*x 9 + 16*x 1*x 2*x 6 - 8*x 1*x 4*x 8 - 4*x 2^2*x 7 + 8*x 2^2*x 9 - 8*x 2*x 3*x 8 - 8*x 2*x 4*x 5 + 8*x 3*x 4*x 6 + 4*x 4^2*x 7 + 4*x 4^2*x 9 - 8*x 5*x 6*x 8 + 4*x 6^2*x 7 - 8*x 6^2*x 9 - 4*x 7*x 8^2 - 4*x 8^2*x 9 - 4*x 9^3 := by
  simp [cubDualRow, Fin.sum_univ_four, weylOfParams, lorentzLeftDual]
  ring

private theorem cubDualRow_weyl_20 (x : Fin 10 → ℝ) :
    cubDualRow (weylOfParams x) 2 0 = 8*x 0*x 2*x 6 + 8*x 0*x 4*x 8 + 12*x 1^2*x 9 + 16*x 1*x 2*x 6 - 8*x 1*x 4*x 8 - 4*x 2^2*x 7 + 8*x 2^2*x 9 - 8*x 2*x 3*x 8 - 8*x 2*x 4*x 5 + 8*x 3*x 4*x 6 + 4*x 4^2*x 7 + 4*x 4^2*x 9 - 8*x 5*x 6*x 8 + 4*x 6^2*x 7 - 8*x 6^2*x 9 - 4*x 7*x 8^2 - 4*x 8^2*x 9 - 4*x 9^3 := by
  simp [cubDualRow, Fin.sum_univ_four, weylOfParams, lorentzLeftDual]
  ring

private theorem cubDualRow_weyl_21 (x : Fin 10 → ℝ) :
    cubDualRow (weylOfParams x) 2 1 = 12*x 0^2*x 7 - 12*x 0^2*x 9 + 24*x 0*x 1*x 7 - 24*x 0*x 1*x 9 + 8*x 0*x 3*x 5 + 16*x 0*x 4*x 8 + 12*x 1^2*x 7 - 12*x 1^2*x 9 + 16*x 1*x 3*x 5 + 8*x 1*x 4*x 8 - 8*x 2*x 3*x 8 - 8*x 2*x 4*x 5 + 4*x 3^2*x 7 - 8*x 3^2*x 9 + 8*x 3*x 4*x 6 + 8*x 4^2*x 7 - 4*x 4^2*x 9 - 4*x 5^2*x 7 + 8*x 5^2*x 9 - 8*x 5*x 6*x 8 - 4*x 7^3 + 12*x 7^2*x 9 - 8*x 7*x 8^2 - 12*x 7*x 9^2 + 4*x 8^2*x 9 + 4*x 9^3 := by
  simp [cubDualRow, Fin.sum_univ_four, weylOfParams, lorentzLeftDual]
  ring

private theorem cubDualRow_weyl_22 (x : Fin 10 → ℝ) :
    cubDualRow (weylOfParams x) 2 2 = 0 := by
  simp [cubDualRow, Fin.sum_univ_four, weylOfParams, lorentzLeftDual]

private theorem cubDualRow_weyl_23 (x : Fin 10 → ℝ) :
    cubDualRow (weylOfParams x) 2 3 = -12*x 0^2*x 7 + 16*x 0*x 2*x 6 - 8*x 0*x 3*x 5 + 8*x 1*x 2*x 6 + 8*x 1*x 3*x 5 - 8*x 2^2*x 7 + 4*x 2^2*x 9 - 8*x 2*x 3*x 8 - 8*x 2*x 4*x 5 - 4*x 3^2*x 7 - 4*x 3^2*x 9 + 8*x 3*x 4*x 6 + 4*x 5^2*x 7 + 4*x 5^2*x 9 - 8*x 5*x 6*x 8 + 8*x 6^2*x 7 - 4*x 6^2*x 9 + 4*x 7^3 := by
  simp [cubDualRow, Fin.sum_univ_four, weylOfParams, lorentzLeftDual]
  ring

private theorem cubDualRow_weyl_30 (x : Fin 10 → ℝ) :
    cubDualRow (weylOfParams x) 3 0 = 12*x 0^2*x 7 - 12*x 0^2*x 9 + 24*x 0*x 1*x 7 - 24*x 0*x 1*x 9 + 8*x 0*x 3*x 5 + 16*x 0*x 4*x 8 + 12*x 1^2*x 7 - 12*x 1^2*x 9 + 16*x 1*x 3*x 5 + 8*x 1*x 4*x 8 - 8*x 2*x 3*x 8 - 8*x 2*x 4*x 5 + 4*x 3^2*x 7 - 8*x 3^2*x 9 + 8*x 3*x 4*x 6 + 8*x 4^2*x 7 - 4*x 4^2*x 9 - 4*x 5^2*x 7 + 8*x 5^2*x 9 - 8*x 5*x 6*x 8 - 4*x 7^3 + 12*x 7^2*x 9 - 8*x 7*x 8^2 - 12*x 7*x 9^2 + 4*x 8^2*x 9 + 4*x 9^3 := by
  simp [cubDualRow, Fin.sum_univ_four, weylOfParams, lorentzLeftDual]
  ring

private theorem cubDualRow_weyl_31 (x : Fin 10 → ℝ) :
    cubDualRow (weylOfParams x) 3 1 = 8*x 0*x 2*x 6 + 8*x 0*x 4*x 8 + 12*x 1^2*x 9 + 16*x 1*x 2*x 6 - 8*x 1*x 4*x 8 - 4*x 2^2*x 7 + 8*x 2^2*x 9 - 8*x 2*x 3*x 8 - 8*x 2*x 4*x 5 + 8*x 3*x 4*x 6 + 4*x 4^2*x 7 + 4*x 4^2*x 9 - 8*x 5*x 6*x 8 + 4*x 6^2*x 7 - 8*x 6^2*x 9 - 4*x 7*x 8^2 - 4*x 8^2*x 9 - 4*x 9^3 := by
  simp [cubDualRow, Fin.sum_univ_four, weylOfParams, lorentzLeftDual]
  ring

private theorem cubDualRow_weyl_32 (x : Fin 10 → ℝ) :
    cubDualRow (weylOfParams x) 3 2 = -12*x 0^2*x 7 + 16*x 0*x 2*x 6 - 8*x 0*x 3*x 5 + 8*x 1*x 2*x 6 + 8*x 1*x 3*x 5 - 8*x 2^2*x 7 + 4*x 2^2*x 9 - 8*x 2*x 3*x 8 - 8*x 2*x 4*x 5 - 4*x 3^2*x 7 - 4*x 3^2*x 9 + 8*x 3*x 4*x 6 + 4*x 5^2*x 7 + 4*x 5^2*x 9 - 8*x 5*x 6*x 8 + 8*x 6^2*x 7 - 4*x 6^2*x 9 + 4*x 7^3 := by
  simp [cubDualRow, Fin.sum_univ_four, weylOfParams, lorentzLeftDual]
  ring

private theorem cubDualRow_weyl_33 (x : Fin 10 → ℝ) :
    cubDualRow (weylOfParams x) 3 3 = 0 := by
  simp [cubDualRow, Fin.sum_univ_four, weylOfParams, lorentzLeftDual]

private theorem frameCubic_weylOfParams (x : Fin 10 → ℝ) :
    frameCubic (weylOfParams x) = 48*x 0^2*x 1 + 48*x 0*x 1^2 - 48*x 0*x 2^2 + 48*x 0*x 4^2 + 48*x 0*x 6^2 + 96*x 0*x 7*x 9 - 48*x 0*x 8^2 - 48*x 0*x 9^2 - 48*x 1*x 2^2 + 48*x 1*x 3^2 - 48*x 1*x 5^2 + 48*x 1*x 6^2 - 48*x 1*x 7^2 + 96*x 1*x 7*x 9 - 96*x 2*x 3*x 4 + 96*x 2*x 5*x 8 - 96*x 2*x 6*x 7 + 96*x 2*x 6*x 9 + 96*x 3*x 5*x 9 - 96*x 3*x 6*x 8 - 96*x 4*x 5*x 6 - 96*x 4*x 7*x 8 := by
  rw [frameCubic_eq_rows]
  simp only [Fin.sum_univ_four, cubRow_weyl_00, cubRow_weyl_01, cubRow_weyl_02, cubRow_weyl_03, cubRow_weyl_10, cubRow_weyl_11, cubRow_weyl_12, cubRow_weyl_13, cubRow_weyl_20, cubRow_weyl_21, cubRow_weyl_22, cubRow_weyl_23, cubRow_weyl_30, cubRow_weyl_31, cubRow_weyl_32, cubRow_weyl_33]
  ring

private theorem frameCubicDual_weylOfParams (x : Fin 10 → ℝ) :
    frameCubicDual (weylOfParams x) = -48*x 0^2*x 9 + 96*x 0*x 1*x 7 - 96*x 0*x 1*x 9 + 96*x 0*x 2*x 6 + 96*x 0*x 4*x 8 + 48*x 1^2*x 7 + 96*x 1*x 2*x 6 + 96*x 1*x 3*x 5 - 48*x 2^2*x 7 + 48*x 2^2*x 9 - 96*x 2*x 3*x 8 - 96*x 2*x 4*x 5 - 48*x 3^2*x 9 + 96*x 3*x 4*x 6 + 48*x 4^2*x 7 + 48*x 5^2*x 9 - 96*x 5*x 6*x 8 + 48*x 6^2*x 7 - 48*x 6^2*x 9 + 48*x 7^2*x 9 - 48*x 7*x 8^2 - 48*x 7*x 9^2 := by
  rw [frameCubicDual_eq_rows]
  simp only [Fin.sum_univ_four, cubDualRow_weyl_00, cubDualRow_weyl_01, cubDualRow_weyl_02, cubDualRow_weyl_03, cubDualRow_weyl_10, cubDualRow_weyl_11, cubDualRow_weyl_12, cubDualRow_weyl_13, cubDualRow_weyl_20, cubDualRow_weyl_21, cubDualRow_weyl_22, cubDualRow_weyl_23, cubDualRow_weyl_30, cubDualRow_weyl_31, cubDualRow_weyl_32, cubDualRow_weyl_33]
  ring

/-! ## The cubic identity on the normal form -/

private theorem isqrt2_pow_four_C' : (isqrt2 : ℂ) ^ 4 = 1 / 4 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, isqrt2_sq_C]
  norm_num

private theorem psi0_wp (x : Fin 10 → ℝ) :
    stdTetrad.psi0 (weylOfParams x) = (1 / 4 : ℂ) * ((2*(x 0 : ℂ) + 4*(x 1 : ℂ) + 4*(x 8 : ℂ)) +
        (4*(x 4 : ℂ) - 2*(x 7 : ℂ) + 4*(x 9 : ℂ)) * I) := by
  rw [std_psi0, isqrt2_pow_four_C']
  apply Complex.ext <;> simp [weylOfParams] <;> ring

private theorem psi1_wp (x : Fin 10 → ℝ) :
    stdTetrad.psi1 (weylOfParams x) = (1 / 4 : ℂ) * ((-2*(x 2 : ℂ) - 2*(x 5 : ℂ)) + (-2*(x 3 : ℂ) -
        2*(x 6 : ℂ)) * I) := by
  rw [std_psi1, isqrt2_pow_four_C']
  apply Complex.ext <;> simp [weylOfParams] <;> ring

private theorem psi2_wp (x : Fin 10 → ℝ) :
    stdTetrad.psi2 (weylOfParams x) = (1 / 4 : ℂ) * ((2*(x 0 : ℂ)) + (-2*(x 7 : ℂ)) * I) := by
  rw [std_psi2, isqrt2_pow_four_C']
  apply Complex.ext <;> simp [weylOfParams] <;> ring

private theorem psi3_wp (x : Fin 10 → ℝ) :
    stdTetrad.psi3 (weylOfParams x) = (1 / 4 : ℂ) * ((2*(x 2 : ℂ) - 2*(x 5 : ℂ)) + (-2*(x 3 : ℂ) +
        2*(x 6 : ℂ)) * I) := by
  rw [std_psi3, isqrt2_pow_four_C']
  apply Complex.ext <;> simp [weylOfParams] <;> ring

private theorem psi4_wp (x : Fin 10 → ℝ) :
    stdTetrad.psi4 (weylOfParams x) = (1 / 4 : ℂ) * ((2*(x 0 : ℂ) + 4*(x 1 : ℂ) - 4*(x 8 : ℂ)) +
        (-4*(x 4 : ℂ) - 2*(x 7 : ℂ) + 4*(x 9 : ℂ)) * I) := by
  rw [std_psi4, isqrt2_pow_four_C']
  apply Complex.ext <;> simp [weylOfParams] <;> ring

private theorem invJ_cubic_wp (x : Fin 10 → ℝ) :
    96 * stdTetrad.invJ (weylOfParams x) =
      (frameCubic (weylOfParams x) : ℂ) - (frameCubicDual (weylOfParams x) : ℂ) * I := by
  unfold NullTetrad.invJ
  rw [psi0_wp, psi1_wp, psi2_wp, psi3_wp, psi4_wp, frameCubic_weylOfParams,
    frameCubicDual_weylOfParams]
  push_cast
  simp only [pow_succ, pow_zero, one_mul]
  apply Complex.ext <;> simp <;> ring

/-- **Cubic frame identity for `J`.** For a Weyl-like frame tensor, `96 J = C₃ − i D₃` in the
standard null tetrad, where `C₃ = tr (O³)` and `D₃ = tr (O² ⋆O)` with `O` the frame pair operator. -/
theorem stdTetrad_invJ_eq_cubic {F : Tensor4} (hF : IsWeylLike F) :
    96 * stdTetrad.invJ F = (frameCubic F : ℂ) - (frameCubicDual F : ℂ) * I := by
  rw [hF.eq_weylOfParams]
  exact invJ_cubic_wp _


/-! ## Frame change of the pair operator -/

section FrameChange

variable {E E' : Fin 4 → Fin 4 → ℝ} {G : Matrix (Fin 4) (Fin 4) ℝ}

/-- `pairMat (pull E W) = (Mᵀ ⊗ Mᵀ) · pairMat W · (M ⊗ M)` with `M = Matrix.of E`. -/
theorem pairMat_pull (E : Fin 4 → Fin 4 → ℝ) (W : Tensor4) :
    pairMat (pull E W) = ((Matrix.of E)ᵀ ⊗ₖ (Matrix.of E)ᵀ) * pairMat W *
      (Matrix.of E ⊗ₖ Matrix.of E) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [pairMat, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.transpose_apply, pull, Fin.sum_univ_four]
  ring

/-- If `Eᵀ G E = η` then `η = M⁻¹ G⁻¹ (M⁻¹)ᵀ`. -/
theorem eta_eq_inv_conj (hE : pullForm E G = eta) :
    (eta : Matrix (Fin 4) (Fin 4) ℝ) = (Matrix.of E)⁻¹ * G⁻¹ * ((Matrix.of E)⁻¹)ᵀ := by
  have hU : IsUnit (Matrix.of E).det := isUnit_iff_ne_zero.mpr (det_ne_zero_of_pullForm hE)
  rw [← conjK_eta_eq_inv hE, conjK_eq_mul]
  have h1 : (Matrix.of E)⁻¹ * Matrix.of E = 1 := Matrix.nonsing_inv_mul _ hU
  have e : (Matrix.of E)⁻¹ * (Matrix.of E * eta * (Matrix.of E)ᵀ) * ((Matrix.of E)⁻¹)ᵀ =
      ((Matrix.of E)⁻¹ * Matrix.of E) * eta * ((Matrix.of E)ᵀ * ((Matrix.of E)⁻¹)ᵀ) := by
    simp only [Matrix.mul_assoc]
  rw [e, ← Matrix.transpose_mul, h1, Matrix.transpose_one]
  simp

private theorem kron_mul_kron_inv (hE : pullForm E G = eta) :
    (Matrix.of E ⊗ₖ Matrix.of E) * ((Matrix.of E)⁻¹ ⊗ₖ (Matrix.of E)⁻¹) = 1 := by
  have hU : IsUnit (Matrix.of E).det := isUnit_iff_ne_zero.mpr (det_ne_zero_of_pullForm hE)
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv _ hU, Matrix.one_kronecker_one]

/-- **Frame change of the pair operator.** If `Eᵀ G E = η` then
`framePairOp (pull E W) = (M⁻¹ ⊗ M⁻¹) · (G⁻¹ ⊗ G⁻¹) pairMat W · (M ⊗ M)`. -/
theorem framePairOp_pull (hE : pullForm E G = eta) (W : Tensor4) :
    framePairOp (pull E W) = ((Matrix.of E)⁻¹ ⊗ₖ (Matrix.of E)⁻¹) * pairOp G⁻¹ W *
      (Matrix.of E ⊗ₖ Matrix.of E) := by
  have hU : IsUnit (Matrix.of E).det := isUnit_iff_ne_zero.mpr (det_ne_zero_of_pullForm hE)
  unfold framePairOp pairOp
  rw [pairMat_pull, eta_eq_inv_conj hE]
  exact kronecker_pairOp_conj (Matrix.of E)⁻¹ (Matrix.of E) G⁻¹ (pairMat W)
    (Matrix.mul_nonsing_inv _ hU)

/-- `frameCubic` of a pulled-back tensor depends only on `G`. -/
theorem frameCubic_pull (hE : pullForm E G = eta) (W : Tensor4) :
    frameCubic (pull E W) = ((pairOp G⁻¹ W) ^ 3).trace := by
  unfold frameCubic
  rw [framePairOp_pull hE]
  exact trace_pow_mul_mul_of_mul_eq_one _ _ _ (kron_mul_kron_inv hE) 3

/-- **Frame independence of `tr (O³)`.** -/
theorem frameCubic_pull_eq {E E' : Fin 4 → Fin 4 → ℝ} {G : Matrix (Fin 4) (Fin 4) ℝ}
    (hE : pullForm E G = eta) (hE' : pullForm E' G = eta) (W : Tensor4) :
    frameCubic (pull E' W) = frameCubic (pull E W) := by
  rw [frameCubic_pull hE, frameCubic_pull hE']

/-- The Levi-Civita symbol pulled back along `E` is `det E · ε`. -/
theorem pull_leviCivita4 (E : Fin 4 → Fin 4 → ℝ) (a b c d : Fin 4) :
    pull E leviCivita4 a b c d = (Matrix.of E).det * leviCivita4 a b c d := by
  have h := leviCivita4_det (fun i j => E j i) a b c d
  have hdet : (Matrix.of fun i j => E j i).det = (Matrix.of E).det := by
    rw [← Matrix.det_transpose]
    rfl
  rw [hdet] at h
  rw [← h]
  unfold pull
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  ring

theorem framePairOp_levi (hE : pullForm E G = eta) :
    (Matrix.of E).det • framePairOp leviCivita4 =
      ((Matrix.of E)⁻¹ ⊗ₖ (Matrix.of E)⁻¹) * pairOp G⁻¹ leviCivita4 *
        (Matrix.of E ⊗ₖ Matrix.of E) := by
  rw [← framePairOp_pull hE]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, framePairOp_apply, pull_leviCivita4]
  ring

/-- The left dual in terms of the Levi-Civita symbol (needs antisymmetry in the first pair). -/
theorem lorentzLeftDual_eq_sum {F : Tensor4} (hF : ∀ a b c d, F a b c d = -F b a c d)
    (a b c d : Fin 4) :
    lorentzLeftDual F a b c d = (1 / 2 : ℝ) * ∑ e : Fin 4, ∑ f : Fin 4,
      leviCivita4 a b e f * (sigDiag 3 (-1) e * sigDiag 3 (-1) f * F e f c d) := by
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_four, lorentzLeftDual, leviCivita4] <;>
    linarith [hF 0 1 c d, hF 0 2 c d, hF 0 3 c d, hF 1 2 c d, hF 1 3 c d, hF 2 3 c d]

/-- **The dual pair operator.** For `F` antisymmetric in its first pair,
`O_{⋆F} = ½ O_ε O_F`. -/
theorem framePairOp_dual {F : Tensor4} (hF : ∀ a b c d, F a b c d = -F b a c d) :
    framePairOp (lorentzLeftDual F) =
      (1 / 2 : ℝ) • (framePairOp leviCivita4 * framePairOp F) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_prod_type, framePairOp_apply,
    lorentzLeftDual_eq_sum hF, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  ring

private theorem conj_four {A B O L : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ}
    (hBA : B * A = 1) :
    (A * O * B) * (A * O * B) * ((A * L * B) * (A * O * B)) = A * (O * O * L * O) * B := by
  have h : ∀ X : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ, B * (A * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hBA, Matrix.one_mul]
  simp only [Matrix.mul_assoc, h]

private theorem conj_two {A B O : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ}
    (hBA : B * A = 1) : (A * O * B) * (A * O * B) = A * (O * O) * B := by
  have h : ∀ X : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ, B * (A * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hBA, Matrix.one_mul]
  simp only [Matrix.mul_assoc, h]

/-- **Frame change of `tr (O² ⋆O)`:** `det E · D₃(pull E W) = ½ tr (O' O' L O')`, where
`O' = pairOp G⁻¹ W` and `L = pairOp G⁻¹ ε`; the right side does not depend on `E`. -/
theorem frameCubicDual_pull (hE : pullForm E G = eta) {W : Tensor4}
    (hW : IsWeylLike (pull E W)) :
    (Matrix.of E).det * frameCubicDual (pull E W) =
      (1 / 2 : ℝ) * (pairOp G⁻¹ W * pairOp G⁻¹ W * pairOp G⁻¹ leviCivita4 *
        pairOp G⁻¹ W).trace := by
  have hBA := kron_mul_kron_inv hE
  have hO := framePairOp_pull hE W
  have hL := framePairOp_levi hE
  unfold frameCubicDual
  rw [framePairOp_dual hW.anti1, hO]
  have key : (Matrix.of E).det * (((Matrix.of E)⁻¹ ⊗ₖ (Matrix.of E)⁻¹) * pairOp G⁻¹ W *
      (Matrix.of E ⊗ₖ Matrix.of E) * (((Matrix.of E)⁻¹ ⊗ₖ (Matrix.of E)⁻¹) * pairOp G⁻¹ W *
      (Matrix.of E ⊗ₖ Matrix.of E)) * ((1 / 2 : ℝ) • (framePairOp leviCivita4 *
      (((Matrix.of E)⁻¹ ⊗ₖ (Matrix.of E)⁻¹) * pairOp G⁻¹ W * (Matrix.of E ⊗ₖ Matrix.of E))))).trace
      = (1 / 2 : ℝ) * ((((Matrix.of E)⁻¹ ⊗ₖ (Matrix.of E)⁻¹) * pairOp G⁻¹ W *
      (Matrix.of E ⊗ₖ Matrix.of E)) * (((Matrix.of E)⁻¹ ⊗ₖ (Matrix.of E)⁻¹) * pairOp G⁻¹ W *
      (Matrix.of E ⊗ₖ Matrix.of E)) * (((Matrix.of E).det • framePairOp leviCivita4) *
      (((Matrix.of E)⁻¹ ⊗ₖ (Matrix.of E)⁻¹) * pairOp G⁻¹ W * (Matrix.of E ⊗ₖ Matrix.of E)))).trace := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    ring
  rw [key, hL, conj_four hBA]
  have := trace_pow_mul_mul_of_mul_eq_one ((Matrix.of E)⁻¹ ⊗ₖ (Matrix.of E)⁻¹)
    (pairOp G⁻¹ W * pairOp G⁻¹ W * pairOp G⁻¹ leviCivita4 * pairOp G⁻¹ W)
    (Matrix.of E ⊗ₖ Matrix.of E) hBA 1
  rw [pow_one, pow_one] at this
  rw [this]

theorem det_sq_eq_of_pullForm (hE : pullForm E G = eta) (hE' : pullForm E' G = eta) :
    (Matrix.of E').det ^ 2 = (Matrix.of E).det ^ 2 := by
  have hd := det_sq_mul_det_of_pullForm hE
  have hd' := det_sq_mul_det_of_pullForm hE'
  have hG : G.det ≠ 0 := by
    intro h
    rw [h] at hd
    norm_num at hd
  exact mul_right_cancel₀ hG (hd'.trans hd.symm)

/-- **Oriented frame independence of `F·F·⋆F`.** -/
theorem frameCubicDual_pull_mul_det (hE : pullForm E G = eta) (hE' : pullForm E' G = eta)
    {W : Tensor4} (hW : IsWeylLike (pull E W)) (hW' : IsWeylLike (pull E' W)) :
    frameCubicDual (pull E' W) * (Matrix.of E).det =
      frameCubicDual (pull E W) * (Matrix.of E').det := by
  have h1 := frameCubicDual_pull hE hW
  have h2 := frameCubicDual_pull hE' hW'
  have hsq := det_sq_eq_of_pullForm hE hE'
  have n1 := det_ne_zero_of_pullForm hE
  have n2 := det_ne_zero_of_pullForm hE'
  refine mul_right_cancel₀ (mul_ne_zero n1 n2) ?_
  linear_combination (Matrix.of E).det ^ 2 * h2 - (Matrix.of E').det ^ 2 * h1 +
    ((1 / 2 : ℝ) * (pairOp G⁻¹ W * pairOp G⁻¹ W * pairOp G⁻¹ leviCivita4 *
        pairOp G⁻¹ W).trace) * hsq.symm

/-- Frames with the same orientation give the same `D₃`. -/
theorem frameCubicDual_pull_eq_of_det_eq (hE : pullForm E G = eta) (hE' : pullForm E' G = eta)
    {W : Tensor4} (hW : IsWeylLike (pull E W)) (hW' : IsWeylLike (pull E' W))
    (hdet : (Matrix.of E').det = (Matrix.of E).det) :
    frameCubicDual (pull E' W) = frameCubicDual (pull E W) := by
  have h := frameCubicDual_pull_mul_det hE hE' hW hW'
  rw [hdet] at h
  exact mul_right_cancel₀ (det_ne_zero_of_pullForm hE) h

/-- Frames with opposite orientation give opposite `D₃`. -/
theorem frameCubicDual_pull_eq_neg_of_det_eq_neg (hE : pullForm E G = eta)
    (hE' : pullForm E' G = eta) {W : Tensor4} (hW : IsWeylLike (pull E W))
    (hW' : IsWeylLike (pull E' W)) (hdet : (Matrix.of E').det = -(Matrix.of E).det) :
    frameCubicDual (pull E' W) = -frameCubicDual (pull E W) := by
  have h := frameCubicDual_pull_mul_det hE hE' hW hW'
  rw [hdet] at h
  apply mul_right_cancel₀ (det_ne_zero_of_pullForm hE)
  linear_combination h

/-- `framePairOp (pull E W) ^ 2` is the conjugate of `(pairOp G⁻¹ W) ^ 2`. -/
theorem framePairOp_pull_sq (hE : pullForm E G = eta) (W : Tensor4) :
    framePairOp (pull E W) ^ 2 = ((Matrix.of E)⁻¹ ⊗ₖ (Matrix.of E)⁻¹) * (pairOp G⁻¹ W) ^ 2 *
      (Matrix.of E ⊗ₖ Matrix.of E) := by
  rw [framePairOp_pull hE, pow_two, pow_two, conj_two (kron_mul_kron_inv hE)]

/-- **Frame independence of "`O² = 0`".** -/
theorem framePairOp_pull_sq_eq_zero_iff (hE : pullForm E G = eta) (W : Tensor4) :
    framePairOp (pull E W) ^ 2 = 0 ↔ (pairOp G⁻¹ W) ^ 2 = 0 := by
  have hBA := kron_mul_kron_inv hE
  have h : ∀ X : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ,
      (Matrix.of E ⊗ₖ Matrix.of E) * (((Matrix.of E)⁻¹ ⊗ₖ (Matrix.of E)⁻¹) * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hBA, Matrix.one_mul]
  rw [framePairOp_pull_sq hE]
  constructor
  · intro h0
    have h1 : (pairOp G⁻¹ W) ^ 2 = (Matrix.of E ⊗ₖ Matrix.of E) *
        (((Matrix.of E)⁻¹ ⊗ₖ (Matrix.of E)⁻¹) * (pairOp G⁻¹ W) ^ 2 *
          (Matrix.of E ⊗ₖ Matrix.of E)) * ((Matrix.of E)⁻¹ ⊗ₖ (Matrix.of E)⁻¹) := by
      simp only [Matrix.mul_assoc, h, hBA, Matrix.mul_one]
    rw [h1, h0]
    simp
  · intro h0
    rw [h0]
    simp

end FrameChange


/-! ## Tetrad independence of `J` (up to orientation) -/

/-- **Cubic frame form of `J` for any tetrad:** `96 J = C₃ − i D₃` for the tensor pulled back to the
tetrad's own orthonormal frame. -/
theorem NullTetrad.ninetySix_invJ {G : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.IsSymm)
    (T : NullTetrad G) {W : Tensor4} (hW : IsWeylLike (pull T.frame W)) :
    96 * T.invJ W = (frameCubic (pull T.frame W) : ℂ) -
      (frameCubicDual (pull T.frame W) : ℂ) * I := by
  rw [T.invJ_eq_std_pull hG, stdTetrad_invJ_eq_cubic hW]

/-- **Same orientation, same `J`.** -/
theorem NullTetrad.invJ_eq_of_frame_det_eq {G : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.IsSymm)
    (T T' : NullTetrad G) {W : Tensor4} (hW : IsWeylLike (pull T.frame W))
    (hW' : IsWeylLike (pull T'.frame W))
    (hdet : (Matrix.of T'.frame).det = (Matrix.of T.frame).det) :
    T'.invJ W = T.invJ W := by
  have e := T.ninetySix_invJ hG hW
  have e' := T'.ninetySix_invJ hG hW'
  have hC := frameCubic_pull_eq (T.pullForm_frame hG) (T'.pullForm_frame hG) W
  have hD := frameCubicDual_pull_eq_of_det_eq (T.pullForm_frame hG) (T'.pullForm_frame hG)
    hW hW' hdet
  refine mul_left_cancel₀ (show (96 : ℂ) ≠ 0 by norm_num) ?_
  rw [e, e', hC, hD]

/-- **Opposite orientation, conjugate `J`.** -/
theorem NullTetrad.invJ_eq_conj_of_frame_det_eq_neg {G : Matrix (Fin 4) (Fin 4) ℝ}
    (hG : G.IsSymm) (T T' : NullTetrad G) {W : Tensor4} (hW : IsWeylLike (pull T.frame W))
    (hW' : IsWeylLike (pull T'.frame W))
    (hdet : (Matrix.of T'.frame).det = -(Matrix.of T.frame).det) :
    T'.invJ W = conj (T.invJ W) := by
  have e := T.ninetySix_invJ hG hW
  have e' := T'.ninetySix_invJ hG hW'
  have hC := frameCubic_pull_eq (T.pullForm_frame hG) (T'.pullForm_frame hG) W
  have hD := frameCubicDual_pull_eq_neg_of_det_eq_neg (T.pullForm_frame hG)
    (T'.pullForm_frame hG) hW hW' hdet
  refine mul_left_cancel₀ (show (96 : ℂ) ≠ 0 by norm_num) ?_
  have hc : (96 : ℂ) * conj (T.invJ W) = conj (96 * T.invJ W) := by
    rw [map_mul, map_ofNat]
  rw [hc, e, e', hC, hD]
  apply Complex.ext <;> simp

/-- The frames of two tetrads of the same symmetric form have determinants equal up to sign. -/
theorem NullTetrad.frame_det_eq_or_eq_neg {G : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.IsSymm)
    (T T' : NullTetrad G) :
    (Matrix.of T'.frame).det = (Matrix.of T.frame).det ∨
      (Matrix.of T'.frame).det = -(Matrix.of T.frame).det :=
  sq_eq_sq_iff_eq_or_eq_neg.mp
    (det_sq_eq_of_pullForm (T.pullForm_frame hG) (T'.pullForm_frame hG))

/-- **Tetrad independence of `J` (up to orientation).** For a symmetric form `G`, any two null
tetrads `T, T'` of `G`, and `W` Weyl-like in both tetrads' orthonormal frames, `J(T') = J(T)` or
`J(T') = conj J(T)`; see `NullTetrad.invJ_eq_of_frame_det_eq` and
`NullTetrad.invJ_eq_conj_of_frame_det_eq_neg` for which branch holds. -/
theorem NullTetrad.invJ_eq_or_eq_conj {G : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.IsSymm)
    (T T' : NullTetrad G) {W : Tensor4} (hW : IsWeylLike (pull T.frame W))
    (hW' : IsWeylLike (pull T'.frame W)) :
    T'.invJ W = T.invJ W ∨ T'.invJ W = conj (T.invJ W) := by
  rcases T.frame_det_eq_or_eq_neg hG T' with h | h
  · exact Or.inl (T.invJ_eq_of_frame_det_eq hG T' hW hW' h)
  · exact Or.inr (T.invJ_eq_conj_of_frame_det_eq_neg hG T' hW hW' h)

/-- Version of `NullTetrad.invJ_eq_or_eq_conj` under `IsWeylLikeFor G W`. -/
theorem NullTetrad.invJ_eq_or_eq_conj_of_weylLikeFor {G : Matrix (Fin 4) (Fin 4) ℝ}
    (hG : G.IsSymm) (T T' : NullTetrad G) {W : Tensor4} (hW : IsWeylLikeFor G W) :
    T'.invJ W = T.invJ W ∨ T'.invJ W = conj (T.invJ W) :=
  T.invJ_eq_or_eq_conj hG T' (hW _ (T.pullForm_frame hG)) (hW _ (T'.pullForm_frame hG))

/-- `I` and `J` change together: either both agree or both are conjugated. -/
theorem NullTetrad.invI_invJ_eq_or_eq_conj {G : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.IsSymm)
    (T T' : NullTetrad G) {W : Tensor4} (hW : IsWeylLikeFor G W) :
    (T'.invI W = T.invI W ∧ T'.invJ W = T.invJ W) ∨
      (T'.invI W = conj (T.invI W) ∧ T'.invJ W = conj (T.invJ W)) := by
  have hT := hW _ (T.pullForm_frame hG)
  have hT' := hW _ (T'.pullForm_frame hG)
  rcases T.frame_det_eq_or_eq_neg hG T' with h | h
  · exact Or.inl ⟨T.invI_eq_of_frame_det_eq hG T' hT hT' h,
      T.invJ_eq_of_frame_det_eq hG T' hT hT' h⟩
  · exact Or.inr ⟨T.invI_eq_conj_of_frame_det_eq_neg hG T' hT hT' h,
      T.invJ_eq_conj_of_frame_det_eq_neg hG T' hT hT' h⟩

/-- **Frame-free speciality for type D.** If `W` is of type D (and Weyl-like in every `G`-orthonormal
frame), then `I³ = 27 J²` in *every* null tetrad. -/
theorem IsTypeD.invI_cube_eq {G : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.IsSymm) {W : Tensor4}
    (hW : IsWeylLikeFor G W) (hD : IsTypeD G W) (T : NullTetrad G) :
    T.invI W ^ 3 = 27 * T.invJ W ^ 2 := by
  obtain ⟨TD, d0, d1, d3, d4, -⟩ := hD
  have h := TD.invI_cube_of_typeD W d0 d1 d3 d4
  rcases TD.invI_invJ_eq_or_eq_conj hG T hW with ⟨hI, hJ⟩ | ⟨hI, hJ⟩
  · rw [hI, hJ]
    exact h
  · rw [hI, hJ, ← map_pow, ← map_pow, h, map_mul, map_ofNat]

/-! ## Type N versus type III -/

section PsiStd

variable {G : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.IsSymm) (T : NullTetrad G) (W : Tensor4)
include hG

theorem NullTetrad.psi0_eq_std_pull : T.psi0 W = stdTetrad.psi0 (pull T.frame W) := by
  obtain ⟨hl, hn, hm⟩ := T.map_frame_legs hG
  rw [← NullTetrad.map_psi0 stdTetrad T.frame (T.pullForm_frame hG) W]
  simp only [NullTetrad.psi0, hl, hm]

theorem NullTetrad.psi1_eq_std_pull : T.psi1 W = stdTetrad.psi1 (pull T.frame W) := by
  obtain ⟨hl, hn, hm⟩ := T.map_frame_legs hG
  rw [← NullTetrad.map_psi1 stdTetrad T.frame (T.pullForm_frame hG) W]
  simp only [NullTetrad.psi1, hl, hn, hm]

theorem NullTetrad.psi2_eq_std_pull : T.psi2 W = stdTetrad.psi2 (pull T.frame W) := by
  obtain ⟨hl, hn, hm⟩ := T.map_frame_legs hG
  rw [← NullTetrad.map_psi2 stdTetrad T.frame (T.pullForm_frame hG) W]
  simp only [NullTetrad.psi2, NullTetrad.mbar, hl, hn, hm]

theorem NullTetrad.psi3_eq_std_pull : T.psi3 W = stdTetrad.psi3 (pull T.frame W) := by
  obtain ⟨hl, hn, hm⟩ := T.map_frame_legs hG
  rw [← NullTetrad.map_psi3 stdTetrad T.frame (T.pullForm_frame hG) W]
  simp only [NullTetrad.psi3, NullTetrad.mbar, hl, hn, hm]

theorem NullTetrad.psi4_eq_std_pull : T.psi4 W = stdTetrad.psi4 (pull T.frame W) := by
  obtain ⟨hl, hn, hm⟩ := T.map_frame_legs hG
  rw [← NullTetrad.map_psi4 stdTetrad T.frame (T.pullForm_frame hG) W]
  simp only [NullTetrad.psi4, NullTetrad.mbar, hn, hm]

end PsiStd

private theorem sq_apply (F : Tensor4) (i j : Fin 4 × Fin 4) :
    (framePairOp F ^ 2) i j = ∑ e : Fin 4, ∑ f : Fin 4,
      (sigDiag 3 (-1) i.1 * sigDiag 3 (-1) i.2 * F i.1 i.2 e f) *
        (sigDiag 3 (-1) e * sigDiag 3 (-1) f * F e f j.1 j.2) := by
  rw [pow_two, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, framePairOp_apply]

private noncomputable abbrev wN (p q : ℝ) : Tensor4 :=
  weylOfParams ![0, p, 0, 0, q, 0, 0, 0, -p, -q]

private theorem sq_N_00 (p q : ℝ) (c d : Fin 4) :
    (framePairOp (wN p q) ^ 2) (0, 0) (c, d) = 0 := by
  rw [sq_apply]
  fin_cases c <;> fin_cases d <;> simp [Fin.sum_univ_four, wN, weylOfParams]

private theorem sq_N_01 (p q : ℝ) (c d : Fin 4) :
    (framePairOp (wN p q) ^ 2) (0, 1) (c, d) = 0 := by
  rw [sq_apply]
  fin_cases c <;> fin_cases d <;> simp [Fin.sum_univ_four, wN, weylOfParams]

private theorem sq_N_02 (p q : ℝ) (c d : Fin 4) :
    (framePairOp (wN p q) ^ 2) (0, 2) (c, d) = 0 := by
  rw [sq_apply]
  fin_cases c <;> fin_cases d <;> simp [Fin.sum_univ_four, wN, weylOfParams]
  all_goals ring

private theorem sq_N_03 (p q : ℝ) (c d : Fin 4) :
    (framePairOp (wN p q) ^ 2) (0, 3) (c, d) = 0 := by
  rw [sq_apply]
  fin_cases c <;> fin_cases d <;> simp [Fin.sum_univ_four, wN, weylOfParams]
  all_goals ring

private theorem sq_N_10 (p q : ℝ) (c d : Fin 4) :
    (framePairOp (wN p q) ^ 2) (1, 0) (c, d) = 0 := by
  rw [sq_apply]
  fin_cases c <;> fin_cases d <;> simp [Fin.sum_univ_four, wN, weylOfParams]

private theorem sq_N_11 (p q : ℝ) (c d : Fin 4) :
    (framePairOp (wN p q) ^ 2) (1, 1) (c, d) = 0 := by
  rw [sq_apply]
  fin_cases c <;> fin_cases d <;> simp [Fin.sum_univ_four, wN, weylOfParams]

private theorem sq_N_12 (p q : ℝ) (c d : Fin 4) :
    (framePairOp (wN p q) ^ 2) (1, 2) (c, d) = 0 := by
  rw [sq_apply]
  fin_cases c <;> fin_cases d <;> simp [Fin.sum_univ_four, wN, weylOfParams]
  all_goals ring

private theorem sq_N_13 (p q : ℝ) (c d : Fin 4) :
    (framePairOp (wN p q) ^ 2) (1, 3) (c, d) = 0 := by
  rw [sq_apply]
  fin_cases c <;> fin_cases d <;> simp [Fin.sum_univ_four, wN, weylOfParams]
  all_goals ring

private theorem sq_N_20 (p q : ℝ) (c d : Fin 4) :
    (framePairOp (wN p q) ^ 2) (2, 0) (c, d) = 0 := by
  rw [sq_apply]
  fin_cases c <;> fin_cases d <;> simp [Fin.sum_univ_four, wN, weylOfParams]
  all_goals ring

private theorem sq_N_21 (p q : ℝ) (c d : Fin 4) :
    (framePairOp (wN p q) ^ 2) (2, 1) (c, d) = 0 := by
  rw [sq_apply]
  fin_cases c <;> fin_cases d <;> simp [Fin.sum_univ_four, wN, weylOfParams]
  all_goals ring

private theorem sq_N_22 (p q : ℝ) (c d : Fin 4) :
    (framePairOp (wN p q) ^ 2) (2, 2) (c, d) = 0 := by
  rw [sq_apply]
  fin_cases c <;> fin_cases d <;> simp [Fin.sum_univ_four, wN, weylOfParams]

private theorem sq_N_23 (p q : ℝ) (c d : Fin 4) :
    (framePairOp (wN p q) ^ 2) (2, 3) (c, d) = 0 := by
  rw [sq_apply]
  fin_cases c <;> fin_cases d <;> simp [Fin.sum_univ_four, wN, weylOfParams]

private theorem sq_N_30 (p q : ℝ) (c d : Fin 4) :
    (framePairOp (wN p q) ^ 2) (3, 0) (c, d) = 0 := by
  rw [sq_apply]
  fin_cases c <;> fin_cases d <;> simp [Fin.sum_univ_four, wN, weylOfParams]
  all_goals ring

private theorem sq_N_31 (p q : ℝ) (c d : Fin 4) :
    (framePairOp (wN p q) ^ 2) (3, 1) (c, d) = 0 := by
  rw [sq_apply]
  fin_cases c <;> fin_cases d <;> simp [Fin.sum_univ_four, wN, weylOfParams]
  all_goals ring

private theorem sq_N_32 (p q : ℝ) (c d : Fin 4) :
    (framePairOp (wN p q) ^ 2) (3, 2) (c, d) = 0 := by
  rw [sq_apply]
  fin_cases c <;> fin_cases d <;> simp [Fin.sum_univ_four, wN, weylOfParams]

private theorem sq_N_33 (p q : ℝ) (c d : Fin 4) :
    (framePairOp (wN p q) ^ 2) (3, 3) (c, d) = 0 := by
  rw [sq_apply]
  fin_cases c <;> fin_cases d <;> simp [Fin.sum_univ_four, wN, weylOfParams]

private theorem sq_N (p q : ℝ) : framePairOp (wN p q) ^ 2 = 0 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.zero_apply]
  fin_cases a <;> fin_cases b
  exacts [sq_N_00 p q c d, sq_N_01 p q c d, sq_N_02 p q c d, sq_N_03 p q c d, sq_N_10 p q c d, sq_N_11 p q c d, sq_N_12 p q c d, sq_N_13 p q c d, sq_N_20 p q c d, sq_N_21 p q c d, sq_N_22 p q c d, sq_N_23 p q c d, sq_N_30 p q c d, sq_N_31 p q c d, sq_N_32 p q c d, sq_N_33 p q c d]

private theorem sq_entry_a (x : Fin 10 → ℝ) :
    (framePairOp (weylOfParams x) ^ 2) (0, 2) (0, 2) =
      2 * (x 1 ^ 2 + x 2 ^ 2 + x 4 ^ 2 - x 6 ^ 2 - x 8 ^ 2 - x 9 ^ 2) := by
  rw [sq_apply]
  simp [Fin.sum_univ_four, weylOfParams]
  ring

private theorem sq_entry_b (x : Fin 10 → ℝ) :
    (framePairOp (weylOfParams x) ^ 2) (0, 2) (0, 3) =
      -2 * (x 0 * x 4 - x 2 * x 3 - x 5 * x 6 - x 7 * x 8) := by
  rw [sq_apply]
  simp [Fin.sum_univ_four, weylOfParams]
  ring

private theorem sq_N_wp (x : Fin 10 → ℝ) (h0 : stdTetrad.psi0 (weylOfParams x) = 0)
    (h1 : stdTetrad.psi1 (weylOfParams x) = 0) (h2 : stdTetrad.psi2 (weylOfParams x) = 0)
    (h3 : stdTetrad.psi3 (weylOfParams x) = 0) : framePairOp (weylOfParams x) ^ 2 = 0 := by
  rw [psi0_wp] at h0
  rw [psi1_wp] at h1
  rw [psi2_wp] at h2
  rw [psi3_wp] at h3
  have e0 := Complex.ext_iff.mp h0
  have e1 := Complex.ext_iff.mp h1
  have e2 := Complex.ext_iff.mp h2
  have e3 := Complex.ext_iff.mp h3
  simp at e0 e1 e2 e3
  have hx : x = ![0, x 1, 0, 0, x 4, 0, 0, 0, -x 1, -x 4] := by
    funext i
    fin_cases i <;> simp <;> linarith [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  rw [hx]
  exact sq_N _ _

private theorem sq_ne_zero_III_wp (x : Fin 10 → ℝ) (h0 : stdTetrad.psi0 (weylOfParams x) = 0)
    (h1 : stdTetrad.psi1 (weylOfParams x) = 0) (h2 : stdTetrad.psi2 (weylOfParams x) = 0)
    (h4 : stdTetrad.psi4 (weylOfParams x) = 0) (h3 : stdTetrad.psi3 (weylOfParams x) ≠ 0) :
    framePairOp (weylOfParams x) ^ 2 ≠ 0 := by
  intro hsq
  apply h3
  have ea := sq_entry_a x
  have eb := sq_entry_b x
  rw [hsq] at ea eb
  simp only [Matrix.zero_apply] at ea eb
  rw [psi0_wp] at h0
  rw [psi1_wp] at h1
  rw [psi2_wp] at h2
  rw [psi4_wp] at h4
  have e0 := Complex.ext_iff.mp h0
  have e1 := Complex.ext_iff.mp h1
  have e2 := Complex.ext_iff.mp h2
  have e4 := Complex.ext_iff.mp h4
  simp at e0 e1 e2 e4
  have x0 : x 0 = 0 := by linarith [e2.1]
  have x7 : x 7 = 0 := by linarith [e2.2]
  have x1 : x 1 = 0 := by linarith [e0.1, e4.1]
  have x8 : x 8 = 0 := by linarith [e0.1, e4.1]
  have x4 : x 4 = 0 := by linarith [e0.2, e4.2]
  have x9 : x 9 = 0 := by linarith [e0.2, e4.2]
  have x2 : x 2 = -x 5 := by linarith [e1.1]
  have x3 : x 3 = -x 6 := by linarith [e1.2]
  rw [x1, x2, x4, x8, x9] at ea
  rw [x0, x4, x7, x2, x3] at eb
  have ea' : x 5 ^ 2 = x 6 ^ 2 := by linarith
  have eb' : x 5 * x 6 = 0 := by linarith
  have key : (x 5 ^ 2) * (x 5 ^ 2) = 0 := by
    calc (x 5 ^ 2) * (x 5 ^ 2) = x 5 ^ 2 * x 6 ^ 2 := by rw [← ea']
      _ = (x 5 * x 6) ^ 2 := by ring
      _ = 0 := by rw [eb']; norm_num
  have h5 : x 5 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (mul_self_eq_zero.mp key)
  have h56 : x 5 = 0 ∧ x 6 = 0 := ⟨h5, by rw [h5] at ea'; nlinarith [sq_nonneg (x 6)]⟩
  rw [psi3_wp]
  apply Complex.ext
  · simp
    rw [x2, h56.1]
    ring
  · simp
    rw [x3, h56.2]
    ring

/-- `O² = 0` in a type-N standard frame. -/
theorem framePairOp_sq_eq_zero_of_typeN {F : Tensor4} (hF : IsWeylLike F)
    (h0 : stdTetrad.psi0 F = 0) (h1 : stdTetrad.psi1 F = 0) (h2 : stdTetrad.psi2 F = 0)
    (h3 : stdTetrad.psi3 F = 0) : framePairOp F ^ 2 = 0 := by
  rw [hF.eq_weylOfParams] at h0 h1 h2 h3 ⊢
  exact sq_N_wp _ h0 h1 h2 h3

/-- `O² ≠ 0` in a type-III standard frame. -/
theorem framePairOp_sq_ne_zero_of_typeIII {F : Tensor4} (hF : IsWeylLike F)
    (h0 : stdTetrad.psi0 F = 0) (h1 : stdTetrad.psi1 F = 0) (h2 : stdTetrad.psi2 F = 0)
    (h4 : stdTetrad.psi4 F = 0) (h3 : stdTetrad.psi3 F ≠ 0) : framePairOp F ^ 2 ≠ 0 := by
  rw [hF.eq_weylOfParams] at h0 h1 h2 h4 h3 ⊢
  exact sq_ne_zero_III_wp _ h0 h1 h2 h4 h3

/-- **Types N and III are exclusive.** In a type-N tetrad `O² = 0` for the pair operator, in a
type-III tetrad `O² ≠ 0`, and "`O² = 0`" is frame independent. -/
theorem IsTypeN.not_typeIII {G : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.IsSymm) {W : Tensor4}
    (hW : IsWeylLikeFor G W) (hN : IsTypeN G W) : ¬ IsTypeIII G W := by
  rintro ⟨T3, a0, a1, a2, a4, a3⟩
  obtain ⟨TN, n0, n1, n2, n3, -⟩ := hN
  have hEN := TN.pullForm_frame hG
  have hE3 := T3.pullForm_frame hG
  have hFN := hW _ hEN
  have hF3 := hW _ hE3
  rw [TN.psi0_eq_std_pull hG] at n0
  rw [TN.psi1_eq_std_pull hG] at n1
  rw [TN.psi2_eq_std_pull hG] at n2
  rw [TN.psi3_eq_std_pull hG] at n3
  rw [T3.psi0_eq_std_pull hG] at a0
  rw [T3.psi1_eq_std_pull hG] at a1
  rw [T3.psi2_eq_std_pull hG] at a2
  rw [T3.psi4_eq_std_pull hG] at a4
  rw [T3.psi3_eq_std_pull hG] at a3
  have s1 := framePairOp_sq_eq_zero_of_typeN hFN n0 n1 n2 n3
  have s2 := (framePairOp_pull_sq_eq_zero_iff hEN W).mp s1
  have s3 := (framePairOp_pull_sq_eq_zero_iff hE3 W).mpr s2
  exact framePairOp_sq_ne_zero_of_typeIII hF3 a0 a1 a2 a4 a3 s3

end NP

open NP Complex ComplexConjugate

namespace MetricField

variable (g : MetricField 4)

/-- **Tetrad independence of `J` for a metric.** Any two null tetrads of `g` at `x` give the same
`J` of the Weyl tensor, up to complex conjugation (orientation). -/
theorem invJ_eq_or_eq_conj {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (T T' : NullTetrad (g.val x)) :
    T'.invJ (g.weylT x) = T.invJ (g.weylT x) ∨ T'.invJ (g.weylT x) = conj (T.invJ (g.weylT x)) :=
  T.invJ_eq_or_eq_conj_of_weylLikeFor (g.symm x hx) T' (g.weylT_isWeylLikeFor hx hg)

/-- **Type D speciality in every tetrad (metric level).** At a Petrov type D point of a `C²`
metric, `I³ = 27 J²` holds in every null tetrad, not only the adapted one. -/
theorem IsPetrovD.invI_cube_eq {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (hD : g.IsPetrovD x) (T : NullTetrad (g.val x)) :
    T.invI (g.weylT x) ^ 3 = 27 * T.invJ (g.weylT x) ^ 2 :=
  IsTypeD.invI_cube_eq (g.symm x hx) (g.weylT_isWeylLikeFor hx hg) hD T

/-- **Petrov types N and III are exclusive** at every point of a `C²` metric. -/
theorem IsPetrovN.not_typeIII {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (hN : g.IsPetrovN x) : ¬ IsTypeIII (g.val x) (g.weylT x) :=
  IsTypeN.not_typeIII (g.symm x hx) (g.weylT_isWeylLikeFor hx hg) hN

end MetricField

/-- **Kerr, speciality in any tetrad:** `I³ = 27 J²` in every null tetrad of Kerr at a point of
`kerrDomain` (for `M ≠ 0`). -/
theorem kerr_invI_cube_any_tetrad {M : ℝ} (hM : M ≠ 0) (a : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) (T : NullTetrad ((kerrMetric M a).val x)) :
    T.invI ((kerrMetric M a).weylT x) ^ 3 = 27 * T.invJ ((kerrMetric M a).weylT x) ^ 2 :=
  MetricField.IsPetrovD.invI_cube_eq _ hx
    ((kerrCoframe M a).metric_isSmooth (kerrCoframe_isSmooth M a)) (kerr_isPetrovD hM a hx) T

end PseudoRiemannian
