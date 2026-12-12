import PseudoRiemannian.Analysis.InextendibilityCurvatureOperator
import PseudoRiemannian.Solutions.KerrGeodesics

/-!
# Kerr: no `C²` endpoint extension along any approach to the ring inside the BL chart

`PseudoRiemannian.Solutions.KerrGeodesics` excludes a `C²` endpoint extension along curves with
`Σ → 0` on which the Pontryagin contraction `P` stays bounded. `P` is defined through the
oriented Carter frame and is not available as a chart-transition invariant, so that hypothesis
cannot be removed there.

Here we use two parity-even invariants instead, both chart-transition invariant without any
orientation (`Analysis.InextendibilityCurvatureOperator`):

* `tr O² = R^{ab}{}_{cd} R^{cd}{}_{ab}`, which for Kerr equals the Kretschmann scalar
  `K = 48 (I² - J²)`;
* `tr O³ = R^{ab}{}_{cd} R^{cd}{}_{ef} R^{ef}{}_{ab} = 96 I (I² - 3 J²)`.

Here `I = kerrCurvI`, `J = kerrCurvJ`, with `I² + J² = M² / Σ³`. Writing `I + i J = ρ e^{iφ}`, the
two invariants are `48 ρ² cos 2φ` and `96 ρ³ cos 3φ`, and `cos 2φ`, `cos 3φ` never vanish
together. The polynomial form of this is `ring_invariants_lower_bound`.

## Main results

* `kerr_riemannTracePow_two`, `kerr_riemannTracePow_three`: exact values in the BL chart.
* `kerr_riemannTracePow_two_eq_kretschmann`: consistency with the library's Kretschmann scalar.
* `kerr_invariants_on_cancellation_locus'`: on `r = a cos θ`, `K = 0` while
  `(tr O³)² = 4608 M⁶ / Σ⁹`.
* `kerr_traceInvariants_tendsto_atTop`: `|tr O²| + |tr O³| → ∞` along every approach to `Σ = 0`
  inside `kerrDomain`.
* `kerr_ring_no_C2_extension`: **no `C²` endpoint extension** along any curve in `kerrDomain`
  with `Σ → 0` (no geodesic hypothesis, no hypothesis on `P`).
* `kerr_ring_no_C2_cluster_extension`: the same with "converges in the extension" weakened to
  "accumulates at an interior point of the extension".

## Scope

* Chart: Boyer–Lindquist, `kerrDomain M a = {Σ > 0, Δ > 0, sin θ ≠ 0}`, `M ≠ 0`, any `a`.
* Notion: `C2EndpointExtension` (`Analysis/Inextendibility.lean`): one curve, an isometric `C³`
  chart transition into a `C²` chart metric in which the transported curve converges. This is not
  global inextendibility of a maximal extension, and the step from a manifold-level extension to
  this chart-level notion is prose.
* `Σ → 0` inside `kerrDomain` means `r → 0` and `a cos θ → 0`. For `a ≠ 0` this is the ring,
  approached from either sheet `r > 0` or `r < 0`. For `a = 0` and `M > 0`, `kerrDomain` excludes
  `0 < r < 2M`, so only `r → 0⁻` is covered, not the Schwarzschild singularity at `r → 0⁺`.
-/

namespace PseudoRiemannian

open scoped Matrix Topology
open Filter

private theorem carterSign' (i : Fin 4) :
    sigDiag 3 (-1) i = if i = 0 then -1 else 1 := by
  fin_cases i <;> rfl

/-- Entries `η_p η_q R_{pqcd}` of the Kerr frame curvature operator. -/
private noncomputable def kO (M a : ℝ) (x : Fin 4 → ℝ) (p q c d : Fin 4) : ℝ :=
  sigDiag 3 (-1) p * sigDiag 3 (-1) q * kerrFrameR M a x p q c d

/-! ### Diagonal entries of `Ô²` and `Ô³`, row by row -/

private def kerrSqRowEq (M a : ℝ) (x : Fin 4 → ℝ) (p q : Fin 4) : Prop :=
  ∑ c : Fin 4, ∑ d : Fin 4, kO M a x p q c d * kO M a x c d p q =
    (if p = q then (0 : ℝ)
    else if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2)
      then 8 else 2) *
      (kerrCurvI M a (x 1) (x 2) ^ 2 - kerrCurvJ M a (x 1) (x 2) ^ 2)

private theorem kerr_sq_row_00 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrSqRowEq M a x 0 0 := by
  unfold kerrSqRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']

private theorem kerr_sq_row_01 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrSqRowEq M a x 0 1 := by
  unfold kerrSqRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']
  ring

private theorem kerr_sq_row_02 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrSqRowEq M a x 0 2 := by
  unfold kerrSqRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']
  ring

private theorem kerr_sq_row_03 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrSqRowEq M a x 0 3 := by
  unfold kerrSqRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']
  ring

private theorem kerr_sq_row_10 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrSqRowEq M a x 1 0 := by
  unfold kerrSqRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']
  ring

private theorem kerr_sq_row_11 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrSqRowEq M a x 1 1 := by
  unfold kerrSqRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']

private theorem kerr_sq_row_12 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrSqRowEq M a x 1 2 := by
  unfold kerrSqRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']
  ring

private theorem kerr_sq_row_13 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrSqRowEq M a x 1 3 := by
  unfold kerrSqRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']
  ring

private theorem kerr_sq_row_20 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrSqRowEq M a x 2 0 := by
  unfold kerrSqRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']
  ring

private theorem kerr_sq_row_21 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrSqRowEq M a x 2 1 := by
  unfold kerrSqRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']
  ring

private theorem kerr_sq_row_22 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrSqRowEq M a x 2 2 := by
  unfold kerrSqRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']

private theorem kerr_sq_row_23 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrSqRowEq M a x 2 3 := by
  unfold kerrSqRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']
  ring

private theorem kerr_sq_row_30 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrSqRowEq M a x 3 0 := by
  unfold kerrSqRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']
  ring

private theorem kerr_sq_row_31 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrSqRowEq M a x 3 1 := by
  unfold kerrSqRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']
  ring

private theorem kerr_sq_row_32 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrSqRowEq M a x 3 2 := by
  unfold kerrSqRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']
  ring

private theorem kerr_sq_row_33 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrSqRowEq M a x 3 3 := by
  unfold kerrSqRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']

private theorem kerr_sq_row (M a : ℝ) (x : Fin 4 → ℝ) (p q : Fin 4) :
    kerrSqRowEq M a x p q := by
  fin_cases p
  · fin_cases q
    · exact kerr_sq_row_00 M a x
    · exact kerr_sq_row_01 M a x
    · exact kerr_sq_row_02 M a x
    · exact kerr_sq_row_03 M a x
  · fin_cases q
    · exact kerr_sq_row_10 M a x
    · exact kerr_sq_row_11 M a x
    · exact kerr_sq_row_12 M a x
    · exact kerr_sq_row_13 M a x
  · fin_cases q
    · exact kerr_sq_row_20 M a x
    · exact kerr_sq_row_21 M a x
    · exact kerr_sq_row_22 M a x
    · exact kerr_sq_row_23 M a x
  · fin_cases q
    · exact kerr_sq_row_30 M a x
    · exact kerr_sq_row_31 M a x
    · exact kerr_sq_row_32 M a x
    · exact kerr_sq_row_33 M a x

private def kerrCubeRowEq (M a : ℝ) (x : Fin 4 → ℝ) (p q : Fin 4) : Prop :=
  ∑ e : Fin 4, ∑ f : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      kO M a x p q c d * kO M a x c d e f * kO M a x e f p q =
    (if p = q then (0 : ℝ)
    else if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2)
      then 32 else -4) *
      (kerrCurvI M a (x 1) (x 2) *
        (kerrCurvI M a (x 1) (x 2) ^ 2 - 3 * kerrCurvJ M a (x 1) (x 2) ^ 2))

private theorem kerr_cube_row_00 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrCubeRowEq M a x 0 0 := by
  unfold kerrCubeRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']

private theorem kerr_cube_row_01 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrCubeRowEq M a x 0 1 := by
  unfold kerrCubeRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']
  ring

private theorem kerr_cube_row_02 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrCubeRowEq M a x 0 2 := by
  unfold kerrCubeRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']
  ring

private theorem kerr_cube_row_03 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrCubeRowEq M a x 0 3 := by
  unfold kerrCubeRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']
  ring

private theorem kerr_cube_row_10 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrCubeRowEq M a x 1 0 := by
  unfold kerrCubeRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']
  ring

private theorem kerr_cube_row_11 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrCubeRowEq M a x 1 1 := by
  unfold kerrCubeRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']

private theorem kerr_cube_row_12 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrCubeRowEq M a x 1 2 := by
  unfold kerrCubeRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']
  ring

private theorem kerr_cube_row_13 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrCubeRowEq M a x 1 3 := by
  unfold kerrCubeRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']
  ring

private theorem kerr_cube_row_20 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrCubeRowEq M a x 2 0 := by
  unfold kerrCubeRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']
  ring

private theorem kerr_cube_row_21 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrCubeRowEq M a x 2 1 := by
  unfold kerrCubeRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']
  ring

private theorem kerr_cube_row_22 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrCubeRowEq M a x 2 2 := by
  unfold kerrCubeRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']

private theorem kerr_cube_row_23 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrCubeRowEq M a x 2 3 := by
  unfold kerrCubeRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']
  ring

private theorem kerr_cube_row_30 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrCubeRowEq M a x 3 0 := by
  unfold kerrCubeRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']
  ring

private theorem kerr_cube_row_31 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrCubeRowEq M a x 3 1 := by
  unfold kerrCubeRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']
  ring

private theorem kerr_cube_row_32 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrCubeRowEq M a x 3 2 := by
  unfold kerrCubeRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']
  ring

private theorem kerr_cube_row_33 (M a : ℝ) (x : Fin 4 → ℝ) :
    kerrCubeRowEq M a x 3 3 := by
  unfold kerrCubeRowEq
  simp only [Fin.sum_univ_four]
  simp [kO, kerrFrameR, kerrFrameRUpper, carterSign']

private theorem kerr_cube_row (M a : ℝ) (x : Fin 4 → ℝ) (p q : Fin 4) :
    kerrCubeRowEq M a x p q := by
  fin_cases p
  · fin_cases q
    · exact kerr_cube_row_00 M a x
    · exact kerr_cube_row_01 M a x
    · exact kerr_cube_row_02 M a x
    · exact kerr_cube_row_03 M a x
  · fin_cases q
    · exact kerr_cube_row_10 M a x
    · exact kerr_cube_row_11 M a x
    · exact kerr_cube_row_12 M a x
    · exact kerr_cube_row_13 M a x
  · fin_cases q
    · exact kerr_cube_row_20 M a x
    · exact kerr_cube_row_21 M a x
    · exact kerr_cube_row_22 M a x
    · exact kerr_cube_row_23 M a x
  · fin_cases q
    · exact kerr_cube_row_30 M a x
    · exact kerr_cube_row_31 M a x
    · exact kerr_cube_row_32 M a x
    · exact kerr_cube_row_33 M a x

/-! ### Frame traces -/

/-- `tr Ô² = 48 (I² - J²)` for the Carter-frame table. -/
theorem kerr_frame_trace_sq (M a : ℝ) (x : Fin 4 → ℝ) :
    (OrthonormalCoframe.frameCurvatureOperator (-1) (kerrFrameR M a x) ^ 2).trace =
      48 * (kerrCurvI M a (x 1) (x 2) ^ 2 - kerrCurvJ M a (x 1) (x 2) ^ 2) := by
  have h : (OrthonormalCoframe.frameCurvatureOperator (-1) (kerrFrameR M a x) ^ 2).trace =
      ∑ p : Fin 4, ∑ q : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        kO M a x p q c d * kO M a x c d p q := by
    simp only [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
      OrthonormalCoframe.frameCurvatureOperator, Matrix.of_apply, kO]
  rw [h]
  have hr : ∀ p q : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, kO M a x p q c d * kO M a x c d p q =
      (if p = q then (0 : ℝ)
      else if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2)
        then 8 else 2) *
        (kerrCurvI M a (x 1) (x 2) ^ 2 - kerrCurvJ M a (x 1) (x 2) ^ 2) :=
    fun p q => kerr_sq_row M a x p q
  simp_rw [hr]
  simp only [Fin.sum_univ_four]
  norm_num
  ring

/-- `tr Ô³ = 96 I (I² - 3 J²)` for the Carter-frame table. -/
theorem kerr_frame_trace_cube (M a : ℝ) (x : Fin 4 → ℝ) :
    (OrthonormalCoframe.frameCurvatureOperator (-1) (kerrFrameR M a x) ^ 3).trace =
      96 * (kerrCurvI M a (x 1) (x 2) *
        (kerrCurvI M a (x 1) (x 2) ^ 2 - 3 * kerrCurvJ M a (x 1) (x 2) ^ 2)) := by
  have h : (OrthonormalCoframe.frameCurvatureOperator (-1) (kerrFrameR M a x) ^ 3).trace =
      ∑ p : Fin 4, ∑ q : Fin 4, ∑ e : Fin 4, ∑ f : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        kO M a x p q c d * kO M a x c d e f * kO M a x e f p q := by
    simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fintype.sum_prod_type, OrthonormalCoframe.frameCurvatureOperator, Matrix.of_apply, kO,
      Finset.sum_mul]
  rw [h]
  have hr : ∀ p q : Fin 4, ∑ e : Fin 4, ∑ f : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      kO M a x p q c d * kO M a x c d e f * kO M a x e f p q =
      (if p = q then (0 : ℝ)
      else if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2)
        then 32 else -4) *
        (kerrCurvI M a (x 1) (x 2) *
          (kerrCurvI M a (x 1) (x 2) ^ 2 - 3 * kerrCurvJ M a (x 1) (x 2) ^ 2)) :=
    fun p q => kerr_cube_row M a x p q
  simp_rw [hr]
  simp only [Fin.sum_univ_four]
  norm_num
  ring

/-! ### Values in the Boyer–Lindquist chart -/

/-- `tr O² = 48 (I² - J²)` for the coordinate curvature operator of `kerrMetric`. -/
theorem kerr_riemannTracePow_two (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).riemannTracePow 2 x =
      48 * (kerrCurvI M a (x 1) (x 2) ^ 2 - kerrCurvJ M a (x 1) (x 2) ^ 2) := by
  rw [(kerrCoframe M a).riemannTracePow_eq_frame hx (kerrCoframe_isSmooth M a) _
    (kerr_curvFormLower_eq M a hx)]
  exact kerr_frame_trace_sq M a x

/-- `tr O³ = R^{ab}{}_{cd} R^{cd}{}_{ef} R^{ef}{}_{ab} = 96 I (I² - 3 J²)` for `kerrMetric`. -/
theorem kerr_riemannTracePow_three (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).riemannTracePow 3 x =
      96 * (kerrCurvI M a (x 1) (x 2) *
        (kerrCurvI M a (x 1) (x 2) ^ 2 - 3 * kerrCurvJ M a (x 1) (x 2) ^ 2)) := by
  rw [(kerrCoframe M a).riemannTracePow_eq_frame hx (kerrCoframe_isSmooth M a) _
    (kerr_curvFormLower_eq M a hx)]
  exact kerr_frame_trace_cube M a x

/-- Consistency: for Kerr, `tr O²` is the library's Kretschmann scalar. -/
theorem kerr_riemannTracePow_two_eq_kretschmann (M a : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).riemannTracePow 2 x = (kerrMetric M a).kretschmann x := by
  rw [kerr_riemannTracePow_two M a hx, kerr_kretschmann_eq_curv M a hx]

/-- On the cancellation locus `r = a cos θ` the Kretschmann scalar vanishes, while the cubic
invariant does not: `(tr O³)² = 4608 M⁶ / Σ⁹`. -/
theorem kerr_invariants_on_cancellation_locus' (M a : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) (hr : x 1 = a * Real.cos (x 2)) :
    (kerrMetric M a).riemannTracePow 2 x = 0 ∧
    (kerrMetric M a).riemannTracePow 3 x ^ 2 = 4608 * M ^ 6 / kerrSigma a (x 1) (x 2) ^ 9 := by
  have h : kerrCurvI M a (x 1) (x 2) = -kerrCurvJ M a (x 1) (x 2) := by
    unfold kerrCurvI kerrCurvJ
    rw [hr]
    ring
  have hmod := kerr_curv_modulus_sq M a (x 1) (x 2) hx.1
  rw [kerr_riemannTracePow_two M a hx, kerr_riemannTracePow_three M a hx]
  refine ⟨by rw [h]; ring, ?_⟩
  have hI2 : kerrCurvI M a (x 1) (x 2) ^ 2 = M ^ 2 / kerrSigma a (x 1) (x 2) ^ 3 / 2 := by
    rw [← hmod, h]; ring
  have hS : kerrSigma a (x 1) (x 2) ^ 9 = (kerrSigma a (x 1) (x 2) ^ 3) ^ 3 := by ring
  calc (96 * (kerrCurvI M a (x 1) (x 2) *
          (kerrCurvI M a (x 1) (x 2) ^ 2 - 3 * kerrCurvJ M a (x 1) (x 2) ^ 2))) ^ 2
      = 36864 * (kerrCurvI M a (x 1) (x 2) ^ 2) ^ 3 := by rw [← neg_eq_iff_eq_neg.2 h]; ring
    _ = 4608 * M ^ 6 / kerrSigma a (x 1) (x 2) ^ 9 := by
      rw [hI2, hS]; field_simp; ring

/-! ### The two invariants detect the ring along every approach -/

/-- Polynomial core: with `m = I² + J² ≥ 1`, `m ≤ |48 (I² - J²)| + |96 I (I² - 3 J²)|`.
Equivalently, `cos 2φ` and `cos 3φ` have no common zero. -/
theorem ring_invariants_lower_bound (I J : ℝ) (h1 : 1 ≤ I ^ 2 + J ^ 2) :
    I ^ 2 + J ^ 2 ≤ |48 * (I ^ 2 - J ^ 2)| + |96 * (I * (I ^ 2 - 3 * J ^ 2))| := by
  have hpoly : (I ^ 2 + J ^ 2) ^ 3 ≤
      8 * (I ^ 2 - J ^ 2) ^ 2 * (I ^ 2 + J ^ 2) + 8 * (I * (I ^ 2 - 3 * J ^ 2)) ^ 2 := by
    have key : 8 * (I ^ 2 - J ^ 2) ^ 2 * (I ^ 2 + J ^ 2) + 8 * (I * (I ^ 2 - 3 * J ^ 2)) ^ 2 -
        (I ^ 2 + J ^ 2) ^ 3 =
        I ^ 2 * (15 * (I ^ 2 - 59 / 30 * J ^ 2) ^ 2 + 179 / 60 * (J ^ 2) ^ 2) +
          7 * (J ^ 2) ^ 3 := by ring
    have hnn : 0 ≤ I ^ 2 * (15 * (I ^ 2 - 59 / 30 * J ^ 2) ^ 2 + 179 / 60 * (J ^ 2) ^ 2) +
        7 * (J ^ 2) ^ 3 := by positivity
    linarith
  by_contra hlt
  rw [not_le] at hlt
  have hK : |48 * (I ^ 2 - J ^ 2)| < I ^ 2 + J ^ 2 := by
    linarith [abs_nonneg (96 * (I * (I ^ 2 - 3 * J ^ 2)))]
  have hC : |96 * (I * (I ^ 2 - 3 * J ^ 2))| < I ^ 2 + J ^ 2 := by
    linarith [abs_nonneg (48 * (I ^ 2 - J ^ 2))]
  have hm : 0 < I ^ 2 + J ^ 2 := by linarith
  have hK2 : (48 * (I ^ 2 - J ^ 2)) ^ 2 < (I ^ 2 + J ^ 2) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hK (abs_nonneg _) two_ne_zero
  have hC2 : (96 * (I * (I ^ 2 - 3 * J ^ 2))) ^ 2 < (I ^ 2 + J ^ 2) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hC (abs_nonneg _) two_ne_zero
  have e1 : (48 * (I ^ 2 - J ^ 2)) ^ 2 * (I ^ 2 + J ^ 2) < (I ^ 2 + J ^ 2) ^ 2 * (I ^ 2 + J ^ 2) :=
    mul_lt_mul_of_pos_right hK2 hm
  have hm23 : (I ^ 2 + J ^ 2) ^ 2 ≤ (I ^ 2 + J ^ 2) ^ 3 := by
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg (I ^ 2 + J ^ 2))
    nlinarith
  have hm3 : 0 < (I ^ 2 + J ^ 2) ^ 3 := by positivity
  nlinarith

/-- Along every approach to `Σ = 0` inside `kerrDomain` (any filter, no geodesic hypothesis),
`|tr O²| + |tr O³| → ∞`, for `M ≠ 0`. -/
theorem kerr_traceInvariants_tendsto_atTop {M : ℝ} (hM : M ≠ 0) (a : ℝ) {ι : Type*}
    {l : Filter ι} (γ : ι → Fin 4 → ℝ) (hγ : ∀ᶠ i in l, γ i ∈ kerrDomain M a)
    (hSig : Tendsto (fun i => kerrSigma a (γ i 1) (γ i 2)) l (𝓝 0)) :
    Tendsto (fun i => |(kerrMetric M a).riemannTracePow 2 (γ i)| +
      |(kerrMetric M a).riemannTracePow 3 (γ i)|) l atTop := by
  refine tendsto_atTop.2 fun b => ?_
  set B := max b 1 with hB
  have h : Tendsto (fun i => B * kerrSigma a (γ i 1) (γ i 2) ^ 3) l (𝓝 0) := by
    simpa using (hSig.pow 3).const_mul B
  have hpos : 0 < M ^ 2 := by positivity
  filter_upwards [hγ, h.eventually (Iio_mem_nhds hpos)] with i hi hbound
  have hS : 0 < kerrSigma a (γ i 1) (γ i 2) := hi.1
  have hmod := kerr_curv_modulus_sq M a (γ i 1) (γ i 2) hS
  have hBm : B ≤ kerrCurvI M a (γ i 1) (γ i 2) ^ 2 + kerrCurvJ M a (γ i 1) (γ i 2) ^ 2 := by
    rw [hmod]
    exact (le_div_iff₀ (pow_pos hS 3)).2 (le_of_lt hbound)
  rw [kerr_riemannTracePow_two M a hi, kerr_riemannTracePow_three M a hi]
  have h1 : (1 : ℝ) ≤ B := le_max_right b 1
  have hb : b ≤ B := le_max_left b 1
  linarith [ring_invariants_lower_bound (kerrCurvI M a (γ i 1) (γ i 2))
    (kerrCurvJ M a (γ i 1) (γ i 2)) (h1.trans hBm)]

/-- **No `C²` endpoint extension along any approach to the Kerr ring inside the BL chart.**
For `M ≠ 0`, any `a` (see the module scope note for `a = 0`), and any curve (or net) eventually in
`kerrDomain M a` along which `Σ → 0`, there is no
`C2EndpointExtension`. The obstruction uses only the parity-even chart-transition invariants
`tr O²` and `tr O³`; there is no geodesic hypothesis and no hypothesis on the Pontryagin
contraction. -/
theorem kerr_ring_no_C2_extension {M : ℝ} (hM : M ≠ 0) (a : ℝ) {ι : Type*} {l : Filter ι}
    [l.NeBot] (γ : ι → Fin 4 → ℝ) (hγ : ∀ᶠ i in l, γ i ∈ kerrDomain M a)
    (hSig : Tendsto (fun i => kerrSigma a (γ i 1) (γ i 2)) l (𝓝 0)) :
    IsEmpty (C2EndpointExtension (kerrMetric M a) γ l) :=
  ScalarInvariant.isEmpty_extension_of_tendsto_abs_add_abs (riemannTracePowInvariant 4 2)
    (riemannTracePowInvariant 4 3) (kerr_traceInvariants_tendsto_atTop hM a γ hγ hSig)

/-- **Cluster-point strengthening.** Under the same hypotheses the transported curve cannot even
accumulate at an interior point of any `C²` extension (`C2ClusterExtension`); convergence of the
curve in the extension is not needed. -/
theorem kerr_ring_no_C2_cluster_extension {M : ℝ} (hM : M ≠ 0) (a : ℝ) {ι : Type*}
    {l : Filter ι} (γ : ι → Fin 4 → ℝ) (hγ : ∀ᶠ i in l, γ i ∈ kerrDomain M a)
    (hSig : Tendsto (fun i => kerrSigma a (γ i 1) (γ i 2)) l (𝓝 0)) :
    IsEmpty (C2ClusterExtension (kerrMetric M a) γ l) :=
  ScalarInvariant.isEmpty_clusterExtension_of_tendsto_abs_add_abs (riemannTracePowInvariant 4 2)
    (riemannTracePowInvariant 4 3) (kerr_traceInvariants_tendsto_atTop hM a γ hγ hSig)

/-- **Approaching the ring in BL coordinates.** For `a ≠ 0`, a curve whose BL coordinates satisfy
`r → 0` and `cos θ → 0`, and which avoids the ring itself (`Σ > 0`), eventually lies in
`kerrDomain M a` (near the ring `Δ ≈ a² > 0` and `sin² θ ≈ 1`), and `Σ → 0` along it. -/
theorem kerr_eventually_mem_domain_of_ring_approach {M a : ℝ} (ha : a ≠ 0) {ι : Type*}
    {l : Filter ι} (γ : ι → Fin 4 → ℝ) (hr : Tendsto (fun i => γ i 1) l (𝓝 0))
    (hc : Tendsto (fun i => Real.cos (γ i 2)) l (𝓝 0))
    (hS : ∀ᶠ i in l, 0 < kerrSigma a (γ i 1) (γ i 2)) :
    (∀ᶠ i in l, γ i ∈ kerrDomain M a) ∧
      Tendsto (fun i => kerrSigma a (γ i 1) (γ i 2)) l (𝓝 0) := by
  have hSig : Tendsto (fun i => kerrSigma a (γ i 1) (γ i 2)) l (𝓝 0) := by
    have h := (hr.pow 2).add ((hc.pow 2).const_mul (a ^ 2))
    simpa [kerrSigma] using h
  have hΔ : Tendsto (fun i => kerrDelta M a (γ i 1)) l (𝓝 (a ^ 2)) := by
    have h := ((hr.pow 2).sub (hr.const_mul (2 * M))).add_const (a ^ 2)
    simpa [kerrDelta] using h
  have hsin : Tendsto (fun i => 1 - Real.cos (γ i 2) ^ 2) l (𝓝 1) := by
    simpa using (hc.pow 2).const_sub 1
  have ha2 : 0 < a ^ 2 := by positivity
  refine ⟨?_, hSig⟩
  filter_upwards [hS, hΔ.eventually (lt_mem_nhds ha2), hsin.eventually (lt_mem_nhds one_half_lt_one)]
    with i hSi hΔi hsi
  refine ⟨hSi, hΔi, fun h0 => ?_⟩
  have h1 := Real.sin_sq_add_cos_sq (γ i 2)
  rw [h0] at h1
  linarith

/-- `kerr_ring_no_C2_cluster_extension` with hypotheses on the BL coordinates `(r, θ)` only:
for `M ≠ 0`, `a ≠ 0`, any curve with `r → 0`, `cos θ → 0` and `Σ > 0` has no `C²` cluster-point
(hence no endpoint) extension. -/
theorem kerr_ring_no_C2_cluster_extension_of_ring_approach {M a : ℝ} (hM : M ≠ 0) (ha : a ≠ 0)
    {ι : Type*} {l : Filter ι} (γ : ι → Fin 4 → ℝ) (hr : Tendsto (fun i => γ i 1) l (𝓝 0))
    (hc : Tendsto (fun i => Real.cos (γ i 2)) l (𝓝 0))
    (hS : ∀ᶠ i in l, 0 < kerrSigma a (γ i 1) (γ i 2)) :
    IsEmpty (C2ClusterExtension (kerrMetric M a) γ l) := by
  obtain ⟨hγ, hSig⟩ := kerr_eventually_mem_domain_of_ring_approach (M := M) ha γ hr hc hS
  exact kerr_ring_no_C2_cluster_extension hM a γ hγ hSig

end PseudoRiemannian
