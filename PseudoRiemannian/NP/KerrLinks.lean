import PseudoRiemannian.NP.Kerr
import PseudoRiemannian.Solutions.KerrGradientInvariants
import PseudoRiemannian.Solutions.KerrMixedInvariant

/-!
# One complex curvature for Kerr: NP `Ψ₂`, the ζ-calculus `F`, and the mixed invariant

Three modules package the Kerr curvature as a complex number, each with its own convention:

* **NP (Programme G, `NP/Kerr.lean`).** Carter tetrad, `Ψ₂ = -(I_K + iJ_K) = -M/(r - ia cos θ)³`,
  and `K - iP = 48 Ψ₂²` (`kerr_psi2`, `kerr_psi2_closed`, `kerr_kretschmann_sub_I_pontryagin`).
* **ζ-calculus (Programme C, `Solutions/KerrGradientInvariants.lean`).** `ζ = r + ia cos θ`
  (`kerrZeta`), `M ζ⁻³ = I_K - iJ_K` (`kerr_curv_complex`) and `F = 48 M² ζ⁻⁶ = K + iP`
  (`kerrF`, `kerr_kretschmann_eq_re`, `kerr_pontryagin_eq_im`).
* **Mixed invariant (Programme A, `Solutions/KerrMixedInvariant.lean`).** `G + βP` (`G` the
  Gauss–Bonnet density, equal to `K` for Kerr by Ricci-flatness) with the real sextic `Q_β`
  (`kerrMixedInvariant`, `mixedSextic`).

Notation: `I_K = kerrCurvI` and `J_K = kerrCurvJ` are the real Kerr curvature functions, distinct
from the NP invariants `I_NP = invI` and `J_NP = invJ`; `i` is the imaginary unit (written `I` in
Lean names such as `kerr_kretschmann_sub_I_pontryagin`). All three use the same `I_K`, `J_K`, the same Kretschmann scalar and the same
Carter-frame `P = kerrPontryagin` (lower `ε₀₁₂₃ = +1`). The theorems below are the conversion table,
proved from the existing definitions, so no convention is restated:

  `Ψ₂ = -conj (M ζ⁻³)`,  `F = 48 Ψ̄₂²`,  `K - iP = conj F`,
  `G + βP = Re[(1 + iβ) · 48 Ψ₂²] = Re[(1 - iβ) F]`,  `Q_β(r, y) = Re[(1 + iβ)(r + iy)⁶]`.

In words: C's `F` is the complex conjugate of the NP quantity `48 Ψ₂² = 16 I_NP`; both are fixed by
the one orientation choice. Replacing the NP tetrad by its conjugate (`m ↔ m̄`, `NullTetrad.swap`)
conjugates `I_NP` (`NullTetrad.swap_invI`).
-/

namespace PseudoRiemannian

open NP Complex ComplexConjugate

/-- `conj ζ = r - i a cos θ`. -/
theorem kerrZeta_conj (a r θ : ℝ) :
    conj (kerrZeta a r θ) = (r : ℂ) - a * Real.cos θ * I := by
  apply Complex.ext <;> simp [kerrZeta]

/-- **A's sextic is a real part:** `Q_β(r, y) = Re[(1 + iβ)(r + iy)⁶]`. -/
theorem mixedSextic_eq_re (β r y : ℝ) :
    mixedSextic β r y = (((1 : ℂ) + β * I) * ((r : ℂ) + y * I) ^ 6).re := by
  simp [mixedSextic, pow_succ, Complex.mul_re, Complex.mul_im]
  ring

section Links

variable (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
include hx

/-- **NP ↔ ζ-calculus:** the Carter-tetrad `Ψ₂` is minus the conjugate of C's `M ζ⁻³`. -/
theorem kerr_psi2_eq_neg_conj_zeta :
    (kerrNullTetrad M a hx).psi2 ((kerrMetric M a).weylT x) =
      -conj ((M : ℂ) * (kerrZeta a (x 1) (x 2))⁻¹ ^ 3) := by
  rw [kerr_psi2 M a hx, kerr_curv_complex M a _ _ hx.1]
  apply Complex.ext <;> simp

/-- C's holomorphic invariant `F = 48 M² ζ⁻⁶` is `48 Ψ̄₂²`. -/
theorem kerrF_eq_conj_psi2_sq :
    kerrF M a (x 1) (x 2) =
      48 * conj ((kerrNullTetrad M a hx).psi2 ((kerrMetric M a).weylT x)) ^ 2 := by
  rw [kerr_psi2_eq_neg_conj_zeta M a hx, kerrF_eq_sq, map_neg, Complex.conj_conj, neg_sq]

/-- The two complex packagings of `(K, P)` are conjugate: `K - iP = conj F` (and `F = K + iP`). -/
theorem kerr_kretschmann_sub_I_pontryagin_eq_conj_kerrF :
    ((kerrMetric M a).kretschmann x : ℂ) - kerrPontryagin M a x * I =
      conj (kerrF M a (x 1) (x 2)) := by
  have h48 : conj (48 : ℂ) = 48 := by simpa using Complex.conj_ofReal (48 : ℝ)
  rw [kerr_kretschmann_sub_I_pontryagin M a hx, kerrF_eq_conj_psi2_sq M a hx, map_mul, map_pow,
    Complex.conj_conj, h48]

/-- **NP ↔ mixed invariant:** Programme A's `G + βP` is `Re[(1 + iβ) · 48 Ψ₂²]`. -/
theorem kerrMixedInvariant_eq_re_psi2 (β : ℝ) :
    kerrMixedInvariant β M a x =
      (((1 : ℂ) + β * I) *
        (48 * (kerrNullTetrad M a hx).psi2 ((kerrMetric M a).weylT x) ^ 2)).re := by
  rw [← kerr_kretschmann_sub_I_pontryagin M a hx, kerrMixedInvariant_def,
    kerr_gaussBonnetDensity_eq_kretschmann M a hx]
  simp

/-- **ζ-calculus ↔ mixed invariant:** `G + βP = Re[(1 - iβ) F]`. -/
theorem kerrMixedInvariant_eq_re_kerrF (β : ℝ) :
    kerrMixedInvariant β M a x = (((1 : ℂ) - β * I) * kerrF M a (x 1) (x 2)).re := by
  rw [kerrMixedInvariant_def, kerr_gaussBonnetDensity_eq_kretschmann M a hx,
    kerr_kretschmann_eq_re M a hx, kerr_pontryagin_eq_im M a hx]
  simp

/-- **NP ↔ the 16 I_NP form of the mixed invariant:** `G + βP = Re[(1 + iβ) · 16 I_NP]`. -/
theorem kerrMixedInvariant_eq_re_invI (β : ℝ) :
    kerrMixedInvariant β M a x =
      (((1 : ℂ) + β * I) * (16 * (kerrNullTetrad M a hx).invI ((kerrMetric M a).weylT x))).re := by
  rw [kerr_invI_eq M a hx, kerr_kretschmann_sub_I_pontryagin M a hx]
  exact kerrMixedInvariant_eq_re_psi2 M a hx β

end Links

end PseudoRiemannian
