import PseudoRiemannian.NP.Metric
import PseudoRiemannian.Solutions.KerrSpecification

/-!
# Kerr is Petrov type D; Schwarzschild as the zero-spin case

In the null tetrad built from the Carter orthonormal frame,
`l = (E₀ + E₁)/√2`, `n = (E₀ - E₁)/√2`, `m = (E₂ + i E₃)/√2`, the Weyl scalars of Kerr are

  `Ψ₀ = Ψ₁ = Ψ₃ = Ψ₄ = 0`,  `Ψ₂ = -(I + iJ) = -M / (r - i a cos θ)³`,

with `I = kerrCurvI`, `J = kerrCurvJ` (`Solutions/Kerr.lean`). Hence Kerr is of Petrov type D at
every point of `kerrDomain M a` when `M ≠ 0`, and the Kretschmann and Chern–Pontryagin scalars
(`kerr_kretschmann_eq_curv`, `kerr_pontryagin`; orientation of the Carter frame, `ε₀₁₂₃ = +1`)
combine into the NP invariant:

  `K - i P = 48 Ψ₂² = 16 I_NP`,  `J_NP = -Ψ₂³`,  `I_NP³ = 27 J_NP²`.

Conventions: `NP/Basic.lean` (signature `(-,+,+,+)`, `l·n = -1`, `m·m̄ = 1`).

Notes. `P` here is the Kerr-specific `kerrPontryagin` (the Carter-frame expression of
`*R_{abcd} R^{abcd}`), not a general `MetricField` invariant. The orientation convention is lower
`ε₀₁₂₃ = +1` in the Carter frame, equivalently upper `ε⁰¹²³ = -1`; with it the Carter tetrad has
`ε(l, n, m, m̄) = +i`. Reversing the orientation flips the sign of `P` and conjugates `K - iP`.
-/

namespace PseudoRiemannian

open NP Complex

/-! ## Weyl scalars of the Carter table in the standard tetrad -/

private theorem kerr_std_psi_aux (M a : ℝ) (x : Fin 4 → ℝ) :
    stdTetrad.psi0 (kerrFrameR M a x) = 0 ∧ stdTetrad.psi1 (kerrFrameR M a x) = 0 ∧
    stdTetrad.psi3 (kerrFrameR M a x) = 0 ∧ stdTetrad.psi4 (kerrFrameR M a x) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [NP.std_psi0]; simp [kerrFrameR, kerrFrameRUpper]; ring_nf; simp
  · rw [NP.std_psi1]; simp [kerrFrameR, kerrFrameRUpper]
  · rw [NP.std_psi3]; simp [kerrFrameR, kerrFrameRUpper]
  · rw [NP.std_psi4]; simp [kerrFrameR, kerrFrameRUpper]; ring_nf; simp

private theorem kerr_std_psi2 (M a : ℝ) (x : Fin 4 → ℝ) :
    stdTetrad.psi2 (kerrFrameR M a x) =
      -((kerrCurvI M a (x 1) (x 2) : ℂ) + kerrCurvJ M a (x 1) (x 2) * I) := by
  have h4 : (isqrt2 : ℂ) ^ 4 = 1 / 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, isqrt2_sq_C]; norm_num
  rw [NP.std_psi2, h4]
  simp [kerrFrameR, kerrFrameRUpper]
  ring_nf
  simp only [I_sq]
  ring

/-! ## The Carter null tetrad of Kerr -/

/-- The null tetrad of Kerr built from the Carter orthonormal frame. -/
noncomputable def kerrNullTetrad (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    NullTetrad ((kerrMetric M a).val x) :=
  (kerrCoframe M a).frameTetrad hx

/-- The Weyl tensor of Kerr equals its covariant Riemann tensor (vacuum). -/
theorem kerr_weylT_eq (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).weylT x = (kerrMetric M a).riemannT x :=
  (kerrMetric M a).weylT_eq_riemannT_of_ricci_zero (kerr_ricci_zero M a hx)

/-- Frame components of the Kerr Weyl tensor: the Carter table. -/
theorem kerr_pull_weylT (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    pull ((kerrCoframe M a).frame x) ((kerrMetric M a).weylT x) = kerrFrameR M a x := by
  rw [kerr_weylT_eq M a hx, OrthonormalCoframe.pull_frame_riemannT, kerr_frameRiemannLower_eq M a hx]

section Scalars

variable (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)

theorem kerr_psi0 : (kerrNullTetrad M a hx).psi0 ((kerrMetric M a).weylT x) = 0 := by
  have h := (kerrCoframe M a).frameTetrad_psi0 (x := x) hx ((kerrMetric M a).weylT x)
  rw [kerr_pull_weylT M a hx] at h
  exact h.trans (kerr_std_psi_aux M a x).1

theorem kerr_psi1 : (kerrNullTetrad M a hx).psi1 ((kerrMetric M a).weylT x) = 0 := by
  have h := (kerrCoframe M a).frameTetrad_psi1 (x := x) hx ((kerrMetric M a).weylT x)
  rw [kerr_pull_weylT M a hx] at h
  exact h.trans (kerr_std_psi_aux M a x).2.1

theorem kerr_psi3 : (kerrNullTetrad M a hx).psi3 ((kerrMetric M a).weylT x) = 0 := by
  have h := (kerrCoframe M a).frameTetrad_psi3 (x := x) hx ((kerrMetric M a).weylT x)
  rw [kerr_pull_weylT M a hx] at h
  exact h.trans (kerr_std_psi_aux M a x).2.2.1

theorem kerr_psi4 : (kerrNullTetrad M a hx).psi4 ((kerrMetric M a).weylT x) = 0 := by
  have h := (kerrCoframe M a).frameTetrad_psi4 (x := x) hx ((kerrMetric M a).weylT x)
  rw [kerr_pull_weylT M a hx] at h
  exact h.trans (kerr_std_psi_aux M a x).2.2.2

/-- `Ψ₂ = -(I + iJ)` in the Carter null tetrad. -/
theorem kerr_psi2 : (kerrNullTetrad M a hx).psi2 ((kerrMetric M a).weylT x) =
    -((kerrCurvI M a (x 1) (x 2) : ℂ) + kerrCurvJ M a (x 1) (x 2) * I) := by
  have h := (kerrCoframe M a).frameTetrad_psi2 (x := x) hx ((kerrMetric M a).weylT x)
  rw [kerr_pull_weylT M a hx] at h
  exact h.trans (kerr_std_psi2 M a x)

/-- `I + iJ = M / (r - i a cos θ)³`, written without division:
`(I + iJ)(r - i a cos θ)³ = M`. -/
theorem kerrCurv_mul_cube (r θ : ℝ) (hS : 0 < kerrSigma a r θ) :
    ((kerrCurvI M a r θ : ℂ) + kerrCurvJ M a r θ * I) * ((r : ℂ) - a * Real.cos θ * I) ^ 3 =
      M := by
  unfold kerrCurvI kerrCurvJ
  unfold kerrSigma at hS ⊢
  generalize Real.cos θ = c at hS ⊢
  have hS' : ((r : ℂ) ^ 2 + (a : ℂ) ^ 2 * (c : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hS.ne'
  push_cast
  field_simp
  have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have h4 : I ^ 4 = 1 := I_pow_four
  ring_nf
  simp only [I_sq, h3, h4]
  ring

/-- `r - i a cos θ ≠ 0` on the chart. -/
theorem kerr_zeta_ne_zero (r θ : ℝ) (hS : 0 < kerrSigma a r θ) :
    ((r : ℂ) - a * Real.cos θ * I) ≠ 0 := by
  unfold kerrSigma at hS
  generalize Real.cos θ = c at hS ⊢
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp at hre him
  subst hre
  rcases him with h1 | h1 <;> subst h1 <;> simp at hS

/-- **Closed form.** `Ψ₂ = -M / (r - i a cos θ)³` in the Carter null tetrad. -/
theorem kerr_psi2_closed :
    (kerrNullTetrad M a hx).psi2 ((kerrMetric M a).weylT x) =
      -(M : ℂ) / ((x 1 : ℂ) - a * Real.cos (x 2) * I) ^ 3 := by
  have hz := pow_ne_zero 3 (kerr_zeta_ne_zero a (x 1) (x 2) hx.1)
  rw [kerr_psi2, eq_div_iff hz, neg_mul, kerrCurv_mul_cube M a (x 1) (x 2) hx.1]

/-- `|Ψ₂|² = M² / Σ³`. -/
theorem kerr_psi2_normSq :
    Complex.normSq ((kerrNullTetrad M a hx).psi2 ((kerrMetric M a).weylT x)) =
      M ^ 2 / kerrSigma a (x 1) (x 2) ^ 3 := by
  rw [kerr_psi2, Complex.normSq_neg, Complex.normSq_add_mul_I,
    kerr_curv_modulus_sq M a _ _ hx.1]

/-- `Ψ₂ ≠ 0` for nonzero mass. -/
theorem kerr_psi2_ne_zero {M : ℝ} (hM : M ≠ 0) (a : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) :
    (kerrNullTetrad M a hx).psi2 ((kerrMetric M a).weylT x) ≠ 0 := by
  intro h
  have h2 := kerr_psi2_normSq M a hx
  rw [h, map_zero] at h2
  exact div_ne_zero (pow_ne_zero 2 hM) (pow_ne_zero 3 hx.1.ne') h2.symm

end Scalars

/-! ## Type D and the invariants -/

/-- **Kerr is Petrov type D** at every point of the chart, for `M ≠ 0`. -/
theorem kerr_isPetrovD {M : ℝ} (hM : M ≠ 0) (a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).IsPetrovD x :=
  ⟨kerrNullTetrad M a hx, kerr_psi0 M a hx, kerr_psi1 M a hx, kerr_psi3 M a hx,
    kerr_psi4 M a hx, kerr_psi2_ne_zero hM a hx⟩

section Invariants

variable (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)

/-- **Kretschmann and Chern–Pontryagin from `Ψ₂`:** `K - iP = 48 Ψ₂²`
(Carter-frame orientation, `P = -96 I J`). -/
theorem kerr_kretschmann_sub_I_pontryagin :
    ((kerrMetric M a).kretschmann x : ℂ) - kerrPontryagin M a x * I =
      48 * (kerrNullTetrad M a hx).psi2 ((kerrMetric M a).weylT x) ^ 2 := by
  rw [kerr_psi2 M a hx, kerr_kretschmann_eq_curv M a hx, kerr_pontryagin M a hx]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- `I_NP = 3Ψ₂²` in the Carter tetrad. -/
theorem kerr_invI :
    (kerrNullTetrad M a hx).invI ((kerrMetric M a).weylT x) =
      3 * (kerrNullTetrad M a hx).psi2 ((kerrMetric M a).weylT x) ^ 2 :=
  NullTetrad.invI_of_typeD _ _ (kerr_psi0 M a hx) (kerr_psi1 M a hx) (kerr_psi3 M a hx)
    (kerr_psi4 M a hx)

/-- `16 I_NP = K - iP`. -/
theorem kerr_invI_eq :
    16 * (kerrNullTetrad M a hx).invI ((kerrMetric M a).weylT x) =
      ((kerrMetric M a).kretschmann x : ℂ) - kerrPontryagin M a x * I := by
  rw [kerr_invI M a hx, kerr_kretschmann_sub_I_pontryagin M a hx]
  ring

/-- `J_NP = -Ψ₂³` in the Carter tetrad. -/
theorem kerr_invJ :
    (kerrNullTetrad M a hx).invJ ((kerrMetric M a).weylT x) =
      -(kerrNullTetrad M a hx).psi2 ((kerrMetric M a).weylT x) ^ 3 :=
  NullTetrad.invJ_of_typeD _ _ (kerr_psi0 M a hx) (kerr_psi1 M a hx) (kerr_psi3 M a hx)
    (kerr_psi4 M a hx)

/-- Speciality relation for Kerr: `I³ = 27 J²`. -/
theorem kerr_invI_cube :
    (kerrNullTetrad M a hx).invI ((kerrMetric M a).weylT x) ^ 3 =
      27 * (kerrNullTetrad M a hx).invJ ((kerrMetric M a).weylT x) ^ 2 :=
  NullTetrad.invI_cube_of_typeD _ _ (kerr_psi0 M a hx) (kerr_psi1 M a hx) (kerr_psi3 M a hx)
    (kerr_psi4 M a hx)

/-- Closed form of the complex invariant: `I_NP = 3 M² / (r - i a cos θ)⁶`. -/
theorem kerr_invI_closed :
    (kerrNullTetrad M a hx).invI ((kerrMetric M a).weylT x) =
      3 * (M : ℂ) ^ 2 / ((x 1 : ℂ) - a * Real.cos (x 2) * I) ^ 6 := by
  rw [kerr_invI M a hx, kerr_psi2_closed M a hx]
  have hz := kerr_zeta_ne_zero a (x 1) (x 2) hx.1
  field_simp

end Invariants

/-! ## Schwarzschild (zero spin) -/

section Schwarzschild

variable {M : ℝ} {x : Fin 4 → ℝ}

/-- On the exterior, the Weyl tensor of Schwarzschild equals that of zero-spin Kerr. -/
theorem schwarzschild_weylT_eq_kerr (hx : x ∈ schwarzschildExterior M) :
    (schwarzschild M).weylT x = (kerrMetric M 0).weylT x := by
  have hk : x ∈ kerrDomain M 0 := by
    rw [← kerrDomain_zero_inter_schwarzschildDomain] at hx; exact hx.1
  have hs : x ∈ schwarzschildDomain M := mem_schwarzschildDomain_of_exterior hx
  rw [kerr_weylT_eq M 0 hk,
    (schwarzschild M).weylT_eq_riemannT_of_ricci_zero (schwarzschild_ricci_zero hs)]
  funext α β μ ν
  simp only [MetricField.riemannT, MetricField.riemannLower, kerrMetric_zero_eq_schwarzschild hx,
    kerr_riemann_zero_spin hx]

/-- **Schwarzschild is Petrov type D** on the exterior, for `M ≠ 0`. -/
theorem schwarzschild_isPetrovD (hM : M ≠ 0) (hx : x ∈ schwarzschildExterior M) :
    (schwarzschild M).IsPetrovD x := by
  have hk : x ∈ kerrDomain M 0 := by
    rw [← kerrDomain_zero_inter_schwarzschildDomain] at hx; exact hx.1
  have h := kerr_isPetrovD hM 0 hk
  unfold MetricField.IsPetrovD at h ⊢
  rwa [schwarzschild_weylT_eq_kerr hx, ← kerrMetric_zero_eq_schwarzschild hx]

/-- Zero-spin Kerr has `Ψ₂ = -M / r³` in the Carter tetrad. By `schwarzschild_weylT_eq_kerr` this
is the Schwarzschild value on the exterior; the statement itself is about `kerrMetric M 0`. -/
theorem kerr_psi2_zero_spin (hx : x ∈ kerrDomain M 0) :
    (kerrNullTetrad M 0 hx).psi2 ((kerrMetric M 0).weylT x) = -(M : ℂ) / (x 1 : ℂ) ^ 3 := by
  rw [kerr_psi2_closed M 0 hx]
  simp

end Schwarzschild

end PseudoRiemannian
