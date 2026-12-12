import PseudoRiemannian.DoubleCopy.KerrSchildSingleCopy
import PseudoRiemannian.NP.Kerr

/-!
# Weyl double copy for Kerr: the gravity side from the library's curvature (Programme I, I-02)

The Weyl double copy (Luna–Monteiro–Nicholson–O'Connell, arXiv:1810.08183) writes the Weyl spinor of
a type-D vacuum solution as `Ψ = Φ²/S`, with `Φ` a Maxwell field and `S` a scalar on flat space. For
Kerr, with `ζ̄ = r − i a cos θ`:

  `Ψ₂ = −M/ζ̄³`,  `Φ₁ = −Q/(2 ζ̄²)`,  `S = 1/ζ̄`,  `Ψ₂ = −(4M/Q²) Φ₁²/S`.

## Main results

* `kerr_weylDoubleCopy`: the Weyl scalar `Ψ₂` of `kerrMetric` in the Carter null tetrad (computed
  from the library's Riemann tensor, `NP/Kerr.lean`) equals `−(4M/Q²) Φ₁²/S` with the closed forms
  `kerrSingleCopyPhi1 Q a r θ = −Q/(2ζ̄²)` and `kerrZerothCopyS a r θ = 1/ζ̄`, for every `Q ≠ 0`, at
  every point of `kerrDomain`.
* `kerrZerothCopyS_re`: `Re S = r/Σ = ksZerothCopy`, the zeroth copy whose flat wave equation is
  `ksZerothCopy_wave`.

## Scope

Only the gravity side `Ψ₂` is computed from a metric in Lean. `Φ₁` is a stated closed form: that it
is the middle NP scalar of the single-copy field `F = dA` (`KerrSchildSingleCopy.lean`) in the flat
Kinnersley tetrad is **SymPy exact** (`research/verification/HIJ_I_weyl_double_copy.py`), not Lean.
Of `□_η S = 0` only the real part is Lean (`ksZerothCopy_wave` with `kerrZerothCopyS_re`); the
imaginary part `a cos θ/Σ` is SymPy. The constant `−4M/Q²` depends on the normalisation of `Φ₁` and
`S`: the content is that `Ψ₂ S/Φ₁²` is constant. The identity compares functions of the shared
coordinates `(r, θ)`; the two tetrads live on different metrics.
-/

namespace PseudoRiemannian

open Complex

/-- `ζ̄ = r − i a cos θ`. -/
noncomputable def kerrZetaBar (a r θ : ℝ) : ℂ := (r : ℂ) - a * Real.cos θ * I

/-- The closed form `Φ₁ = −Q/(2 ζ̄²)`. That it is the middle NP scalar of the √Kerr single copy
`ksFieldStrength` in the flat Kinnersley tetrad is SymPy (`HIJ_I_weyl_double_copy.py`), not Lean. -/
noncomputable def kerrSingleCopyPhi1 (Q a r θ : ℝ) : ℂ := -(Q : ℂ) / (2 * kerrZetaBar a r θ ^ 2)

/-- The zeroth copy of the Weyl double copy, `S = 1/ζ̄` (closed form). -/
noncomputable def kerrZerothCopyS (a r θ : ℝ) : ℂ := 1 / kerrZetaBar a r θ

/-- `Re S = r/Σ`: the real part of the Weyl-double-copy scalar is the Kerr–Schild zeroth copy. -/
theorem kerrZerothCopyS_re (a : ℝ) (y : Fin 4 → ℝ) :
    (kerrZerothCopyS a (y 1) (y 2)).re = ksZerothCopy a y := by
  unfold kerrZerothCopyS kerrZetaBar ksZerothCopy kerrSigma
  rw [Complex.div_re]
  simp [Complex.normSq_apply, Complex.cos_ofReal_re]
  ring

/-- `Im S = a cos θ/Σ`. -/
theorem kerrZerothCopyS_im (a r θ : ℝ) :
    (kerrZerothCopyS a r θ).im = a * Real.cos θ / kerrSigma a r θ := by
  unfold kerrZerothCopyS kerrZetaBar kerrSigma
  rw [Complex.div_im]
  simp [Complex.normSq_apply, Complex.cos_ofReal_re]
  ring

/-- **Weyl double copy for Kerr, gravity side from the library's curvature.** At every point of
`kerrDomain M a` and for every `Q ≠ 0`, the Weyl scalar `Ψ₂` of `kerrMetric M a` in the Carter null
tetrad satisfies `Ψ₂ = −(4M/Q²) Φ₁²/S` with `Φ₁ = −Q/(2ζ̄²)`, `S = 1/ζ̄`. -/
theorem kerr_weylDoubleCopy {M a Q : ℝ} (hQ : Q ≠ 0) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    (kerrNullTetrad M a hx).psi2 ((kerrMetric M a).weylT x) =
      -(4 * M / Q ^ 2 : ℂ) * kerrSingleCopyPhi1 Q a (x 1) (x 2) ^ 2 /
        kerrZerothCopyS a (x 1) (x 2) := by
  have hz : kerrZetaBar a (x 1) (x 2) ≠ 0 := kerr_zeta_ne_zero a (x 1) (x 2) hx.1
  have hQ' : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ
  rw [kerr_psi2_closed M a hx]
  unfold kerrSingleCopyPhi1 kerrZerothCopyS
  change -(M : ℂ) / kerrZetaBar a (x 1) (x 2) ^ 3 = _
  field_simp
  ring

end PseudoRiemannian
