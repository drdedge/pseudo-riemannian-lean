import PseudoRiemannian.Basic.Atlas
import PseudoRiemannian.Solutions.KerrTetrad
import PseudoRiemannian.Solutions.Schwarzschild

/-!
# Kerr in Boyer–Lindquist coordinates and its zero-spin specialization

The Kerr metric is constructed from the Carter coframe. Here we identify its full
matrix with the coordinate formula, including every vanishing component. At zero
spin the Carter chart and the Schwarzschild chart have different domains. Their
intersection is exactly the Schwarzschild exterior, where the two constructions
agree at the level of the metric, connection and curvature.
-/

namespace PseudoRiemannian

/-- Boyer–Lindquist metric in coordinate order `(t, r, θ, φ)`. The two off-diagonal
entries each contribute once to the coefficient of `dt dφ` in the line element. -/
noncomputable def kerrBoyerLindquistMatrix (M a : ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let s := Real.sin (x 2) ^ 2
  let S := kerrSigma a r (x 2)
  let D := kerrDelta M a r
  let tφ := -2 * M * a * r * s / S
  let φφ := ((r ^ 2 + a ^ 2) ^ 2 - D * a ^ 2 * s) * s / S
  !![-(1 - 2 * M * r / S), 0,     0, tφ;
     0,                    S / D, 0, 0;
     0,                    0,     S, 0;
     tφ,                   0,     0, φφ]

private theorem matrix_four_eq (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A = !![A 0 0, A 0 1, A 0 2, A 0 3;
           A 1 0, A 1 1, A 1 2, A 1 3;
           A 2 0, A 2 1, A 2 2, A 2 3;
           A 3 0, A 3 1, A 3 2, A 3 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The metric obtained from Carter's coframe has the full Boyer–Lindquist matrix. -/
theorem kerrMetric_eq_boyerLindquist (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).val x = kerrBoyerLindquistMatrix M a x := by
  have h30 := ((kerrMetric M a).symm_apply hx 3 0).trans (kerrMetric_val_03 M a hx)
  rw [matrix_four_eq ((kerrMetric M a).val x), kerrMetric_val_00 M a hx,
    kerrMetric_val_03 M a hx, kerrMetric_val_11 M a hx, kerrMetric_val_22 M a hx,
    h30, kerrMetric_val_33 M a hx]
  simp only [kerrMetric, Matrix.of_apply, Fin.sum_univ_four, kerrCoframeMatrix,
    mul_zero, zero_mul, add_zero, kerrBoyerLindquistMatrix]

/-- The Boyer–Lindquist metric determinant, computed via the Carter coframe. -/
theorem kerrMetric_det (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    ((kerrMetric M a).val x).det = -(kerrSigma a (x 1) (x 2) ^ 2 * Real.sin (x 2) ^ 2) := by
  have hη : (etaMatrix 3 (-1)).det = -1 := by
    simp [etaMatrix, Matrix.det_diagonal, Fin.prod_univ_succ, sigDiag]
  have he : ((kerrCoframe M a).coframe x).det = kerrSigma a (x 1) (x 2) * Real.sin (x 2) :=
    kerrCoframeMatrix_det M a hx
  rw [(kerrCoframe M a).metric_matrix_eq hx, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, he, hη]
  ring

/-- The zero-spin Carter chart meets the positive-radius Schwarzschild chart
exactly on the exterior. In particular the claim does not include the interior. -/
theorem kerrDomain_zero_inter_schwarzschildDomain (M : ℝ) :
    kerrDomain M 0 ∩ schwarzschildDomain M = schwarzschildExterior M := by
  ext x
  have hd : kerrDelta M 0 (x 1) = x 1 * (x 1 - 2 * M) := by unfold kerrDelta; ring
  constructor
  · rintro ⟨hk, hs⟩
    have h := hk.2.1
    rw [hd] at h
    exact ⟨sub_pos.mp (pos_of_mul_pos_right h hs.1.le), hs.1, hs.2.2⟩
  · intro hx
    refine ⟨⟨?_, ?_, hx.2.2⟩, mem_schwarzschildDomain_of_exterior hx⟩
    · simpa [kerrSigma] using pow_pos hx.2.1 2
    · rw [hd]
      exact mul_pos hx.2.1 (sub_pos.mpr hx.1)

/-- The common exterior is open, so metric agreement there implies agreement of
all local derivatives used in the curvature computation. -/
theorem isOpen_schwarzschildExterior (M : ℝ) : IsOpen (schwarzschildExterior M) := by
  rw [← kerrDomain_zero_inter_schwarzschildDomain]
  exact (isOpen_kerrDomain M 0).inter (isOpen_schwarzschildDomain M)

variable {M : ℝ} {x : Fin 4 → ℝ}

/-- At zero spin the Carter construction gives the Schwarzschild metric
throughout the common exterior. -/
theorem kerrMetric_zero_eq_schwarzschild (hx : x ∈ schwarzschildExterior M) :
    (kerrMetric M 0).val x = (schwarzschild M).val x := by
  have hk : x ∈ kerrDomain M 0 ∩ schwarzschildDomain M := by
    rwa [kerrDomain_zero_inter_schwarzschildDomain]
  have hr : x 1 ≠ 0 := hx.2.1.ne'
  have hf : 1 - 2 * M / x 1 ≠ 0 := hk.2.2.1
  have hd : kerrDelta M 0 (x 1) = x 1 ^ 2 * (1 - 2 * M / x 1) := by
    unfold kerrDelta
    field_simp
    ring
  rw [kerrMetric_eq_boyerLindquist M 0 hk.1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kerrBoyerLindquistMatrix, schwarzschild, kerrSigma, hd] <;>
    field_simp

/-- The Levi-Civita connection specializes componentwise at zero spin. -/
theorem kerr_christoffel_zero_spin (hx : x ∈ schwarzschildExterior M) (l μ ν : Fin 4) :
    (kerrMetric M 0).christoffel l μ ν x = (schwarzschild M).christoffel l μ ν x :=
  MetricField.christoffel_eq_of_eqOn (isOpen_schwarzschildExterior M) hx
    (fun _ hy => kerrMetric_zero_eq_schwarzschild hy) l μ ν

/-- The entire mixed Riemann tensor specializes componentwise at zero spin. -/
theorem kerr_riemann_zero_spin (hx : x ∈ schwarzschildExterior M) (l μ ν σ : Fin 4) :
    (kerrMetric M 0).riemann l μ ν σ x = (schwarzschild M).riemann l μ ν σ x :=
  MetricField.riemann_eq_of_eqOn (isOpen_schwarzschildExterior M) hx
    (fun _ hy => kerrMetric_zero_eq_schwarzschild hy) l μ ν σ

/-- Zero-spin Kerr recovers the Schwarzschild Kretschmann scalar on the exterior. -/
theorem kerr_kretschmann_zero_spin (hx : x ∈ schwarzschildExterior M) :
    (kerrMetric M 0).kretschmann x = 48 * M ^ 2 / x 1 ^ 6 := by
  rw [MetricField.kretschmann_eq_of_eqOn (g₂ := schwarzschild M)
    (isOpen_schwarzschildExterior M) hx (fun _ hy => kerrMetric_zero_eq_schwarzschild hy)]
  exact schwarzschild_kretschmann (mem_schwarzschildDomain_of_exterior hx)

end PseudoRiemannian
