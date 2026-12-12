import PseudoRiemannian.Waves.InvariantBlindness

/-!
# The library Kretschmann scalar is a proper curvature invariant

`Waves/InvariantBlindness.lean` proves the invariant-blindness theorem for the abstract class
`IsProperCurvatureInvariant` and exhibits `kretschmannContraction g⁻¹`, the trace form
`tr(T̃ᵀ (G⊗G) T̃ (G⊗G)ᵀ)` of `T_abcd T^abcd`, as a member. This file identifies that functional
with the library's own `MetricField.kretschmann` (`R^{αβμν} R_{αβμν}` with `riemannUpper`), so the
blindness statements hold for the library's invariant.

## Main results

* `pairMatrix_raise`: raising all four indices with `G` is the congruence `(G⊗G) T̃ (G⊗G)ᵀ`.
* `kretschmannContraction_eq_sum`: `kretschmannContraction G T = ∑ (G G G G T)^{αβμν} T_αβμν`.
* `MetricField.kretschmann_eq_kretschmannContraction`: `g.kretschmann x` is
  `kretschmannContraction (g.val x)⁻¹` applied to the Riemann tensor at `x`, for every metric field
  of every dimension (no hypotheses).
* `MetricField.isProperCurvatureInvariant_kretschmann`: hence it is a proper curvature invariant at
  every point where `g.val x` is invertible.
* `ppWave_kretschmann_eq_zero`: the library Kretschmann scalar of every `C²` pp-wave vanishes. The
  statement is the existing `ppWave_kretschmann_zero` (`Solutions/PPWave.lean`, by direct
  computation); the new content is the route through invariant blindness and the bridge.
* `planeWave_kretschmann_blind_tidal_not`: for the plus-polarised vacuum plane wave with
  `A(u) ≠ 0`, the library Kretschmann scalar is `0`, the metric is Ricci-flat, and the tidal
  component `E_xx = −A(u)` is nonzero.
-/

namespace PseudoRiemannian

open scoped Matrix Kronecker

variable {n : ℕ}

/-- **Raising indices is a congruence:** `pairMatrix` of `G^{αa} G^{βb} G^{μc} G^{νd} T_abcd` is
`(G⊗G) T̃ (G⊗G)ᵀ`. -/
theorem pairMatrix_raise (G : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → Fin n → Fin n → Fin n → ℝ) :
    pairMatrix (fun α β μ ν => ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        G α a * G β b * G μ c * G ν d * T a b c d) =
      (G ⊗ₖ G) * pairMatrix T * (G ⊗ₖ G)ᵀ := by
  ext P S
  simp only [pairMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
    Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

/-- `kretschmannContraction G T` as an index sum: `∑ (G G G G T)^{αβμν} T_αβμν`. -/
theorem kretschmannContraction_eq_sum (G : Matrix (Fin n) (Fin n) ℝ)
    (T : Fin n → Fin n → Fin n → Fin n → ℝ) :
    kretschmannContraction G T =
      ∑ α : Fin n, ∑ β : Fin n, ∑ μ : Fin n, ∑ ν : Fin n,
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          G α a * G β b * G μ c * G ν d * T a b c d) * T α β μ ν := by
  have h := pairMatrix_raise G T
  have e : kretschmannContraction G T =
      Matrix.trace ((G ⊗ₖ G) * pairMatrix T * (G ⊗ₖ G)ᵀ * (pairMatrix T)ᵀ) := by
    calc kretschmannContraction G T
        = Matrix.trace ((pairMatrix T)ᵀ * ((G ⊗ₖ G) * pairMatrix T * (G ⊗ₖ G)ᵀ)) := by
          simp only [kretschmannContraction, Matrix.mul_assoc]
      _ = Matrix.trace ((G ⊗ₖ G) * pairMatrix T * (G ⊗ₖ G)ᵀ * (pairMatrix T)ᵀ) :=
          Matrix.trace_mul_comm _ _
  rw [e, ← h]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, pairMatrix,
    Fintype.sum_prod_type]

namespace MetricField

/-- **Bridge:** the library Kretschmann scalar `R^{αβμν} R_{αβμν}` is `kretschmannContraction` with
`G = g⁻¹` applied to `R_abcd`, at every point and in every dimension. -/
theorem kretschmann_eq_kretschmannContraction (g : MetricField n) (x : Fin n → ℝ) :
    g.kretschmann x =
      kretschmannContraction (g.val x)⁻¹ (fun a b c d => g.riemannLower a b c d x) := by
  rw [kretschmannContraction_eq_sum]
  rfl

/-- **The library Kretschmann scalar is a proper curvature invariant** at every point where the
metric is invertible: as a function of `R_abcd` (indices raised with `g(x)⁻¹`) it is invariant
under the stabiliser of `g(x)`. -/
theorem isProperCurvatureInvariant_kretschmann (g : MetricField n) {x : Fin n → ℝ}
    (hx : IsUnit (g.val x).det) :
    IsProperCurvatureInvariant (g.val x) (kretschmannContraction (g.val x)⁻¹) ∧
      g.kretschmann x =
        kretschmannContraction (g.val x)⁻¹ (fun a b c d => g.riemannLower a b c d x) :=
  ⟨isProperCurvatureInvariant_kretschmannContraction hx, g.kretschmann_eq_kretschmannContraction x⟩

end MetricField

section PPWave

variable {H : ℝ → ℝ → ℝ → ℝ}

/-- **The library Kretschmann scalar of every `C²` pp-wave vanishes**, derived from invariant
blindness and the bridge. Same statement as `ppWave_kretschmann_zero` (`Solutions/PPWave.lean`),
which computes it directly. -/
theorem ppWave_kretschmann_eq_zero (hH : ContDiff ℝ 2 (ppWaveProfile H)) (p : Fin 4 → ℝ) :
    (ppWave H).kretschmann p = 0 := by
  rw [MetricField.kretschmann_eq_kretschmannContraction]
  exact ppWave_kretschmannContraction_eq_zero hH p

/-- **J-03 with the library's own invariant.** For the plus-polarised vacuum plane wave with
`A(u) ≠ 0` at `p`: the library Kretschmann scalar `R^{αβμν} R_{αβμν}` vanishes, the metric is
Ricci-flat, and the tidal component `E_xx = −A(u)` of the unit observer is nonzero. -/
theorem planeWave_kretschmann_blind_tidal_not {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A)
    {p : Fin 4 → ℝ} (hAp : A (p 0) ≠ 0) :
    (planeWave A).kretschmann p = 0 ∧ (∀ μ ν, (planeWave A).ricci μ ν p = 0) ∧
      ppWaveTidal (planeWaveProfile A) p 2 2 ≠ 0 := by
  refine ⟨?_, fun μ ν => planeWave_ricci_zero hA μ ν p, ?_⟩
  · rw [planeWave]
    exact ppWave_kretschmann_eq_zero (planeWaveProfile_contDiff hA) p
  · rw [planeWave_tidal_22 hA p]
    exact neg_ne_zero.mpr hAp

end PPWave

end PseudoRiemannian
