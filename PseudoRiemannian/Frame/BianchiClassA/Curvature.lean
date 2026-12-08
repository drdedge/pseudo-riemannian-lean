import PseudoRiemannian.Frame.BianchiClassA.Connection

/-!
# Bianchi Class A Curvature Formulas

This file derives the dual-frame orthogonality helpers, curvature 2-form components,
3D spatial Ricci scalar (`bianchiClassA_spatialRicciScalar`), 4D Ricci `00` component
(`bianchiClassA_ricci_00`), 4D scalar curvature (`bianchiClassA_scalarCurvature`),
4D Einstein `00` component (`bianchiClassA_einstein_00`), and the volume-curvature identity
(`bianchiClassA_volume_ricci_identity`) for general Bianchi Class A spacetimes.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-! ## Dual Frame Orthogonality Helpers -/

private theorem bianchiClassA_frame_zero (S : BianchiClassASpatial) {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain)
    (a : Fin 4) :
    (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x 0 a = if a = 0 then 1 else 0 := by
  have h := (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).sum_coframe_mul_frame hx 0 a
  rw [Fin.sum_univ_succ] at h
  change bianchiClassACoframeMatrix S a₁ a₂ a₃ x 0 0 *
      (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x 0 a +
      ∑ i : Fin 3, bianchiClassACoframeMatrix S a₁ a₂ a₃ x 0 i.succ *
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x i.succ a =
      if 0 = a then 1 else 0 at h
  simp only [bianchiClassACoframeMatrix_zero_zero, bianchiClassACoframeMatrix_zero_succ,
    one_mul, zero_mul, Finset.sum_const_zero, add_zero] at h
  simpa [eq_comm] using h

private theorem bianchiClassA_sum_spatial_coframe_frame (S : BianchiClassASpatial)
    {a₁ a₂ a₃ : ℝ → ℝ} (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain)
    (i j : Fin 3) :
    ∑ m : Fin 3,
      bianchiScaleFn a₁ a₂ a₃ i (x 0) * S.σ (Fin.tail x) i m *
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x m.succ j.succ =
      if i = j then 1 else 0 := by
  have h := (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).sum_coframe_mul_frame hx i.succ j.succ
  rw [Fin.sum_univ_succ] at h
  change bianchiClassACoframeMatrix S a₁ a₂ a₃ x i.succ 0 *
      (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x 0 j.succ +
      ∑ m : Fin 3, bianchiClassACoframeMatrix S a₁ a₂ a₃ x i.succ m.succ *
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x m.succ j.succ =
      if i.succ = j.succ then 1 else 0 at h
  simpa [bianchiClassACoframeMatrix_succ_zero, bianchiClassACoframeMatrix_succ_succ] using h

private theorem bianchiClassA_sum_sigma_frame (S : BianchiClassASpatial)
    {a₁ a₂ a₃ : ℝ → ℝ} (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain)
    (i j : Fin 3) :
    ∑ m : Fin 3,
      S.σ (Fin.tail x) i m *
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x m.succ j.succ =
      if i = j then (bianchiScaleFn a₁ a₂ a₃ i (x 0))⁻¹ else 0 := by
  have hsc : bianchiScaleFn a₁ a₂ a₃ i (x 0) ≠ 0 := by
    fin_cases i
    · exact hx.1
    · exact hx.2.1
    · exact hx.2.2.1
  have h := bianchiClassA_sum_spatial_coframe_frame S ha₁ ha₂ ha₃ hx i j
  have hmul : bianchiScaleFn a₁ a₂ a₃ i (x 0) *
      ∑ m : Fin 3, S.σ (Fin.tail x) i m *
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x m.succ j.succ =
      if i = j then 1 else 0 := by
    rw [Finset.mul_sum]
    convert h using 2 with m
    ring
  have hinv := congrArg (fun r => (bianchiScaleFn a₁ a₂ a₃ i (x 0))⁻¹ * r) hmul
  simp only [← mul_assoc, inv_mul_cancel₀ hsc, one_mul] at hinv
  rw [hinv]
  split_ifs <;> ring

/-! ## Curvature 2-Form Components and 4D Curvature Theorems -/

/-- The 3D spatial Ricci scalar `³R` of the constant-time slices of a Bianchi Class A spacetime:
`³R = (1/2) (2 n₁ n₂ a₁² a₂² + 2 n₂ n₃ a₂² a₃² + 2 n₃ n₁ a₃² a₁² - n₁² a₁⁴ - n₂² a₂⁴ - n₃² a₃⁴) / (a₁² a₂² a₃²)`. -/
noncomputable def bianchiClassA_spatialRicciScalar (n₁ n₂ n₃ : ℝ) (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (2 * n₁ * n₂ * a₁ t ^ 2 * a₂ t ^ 2 +
     2 * n₂ * n₃ * a₂ t ^ 2 * a₃ t ^ 2 +
     2 * n₃ * n₁ * a₃ t ^ 2 * a₁ t ^ 2 -
     n₁ ^ 2 * a₁ t ^ 4 -
     n₂ ^ 2 * a₂ t ^ 4 -
     n₃ ^ 2 * a₃ t ^ 4) /
    (a₁ t ^ 2 * a₂ t ^ 2 * a₃ t ^ 2)

/-- The extrinsic expansion-rate cross term `Q = 2 (a₁' a₂' / (a₁ a₂) + a₂' a₃' / (a₂ a₃) + a₃' a₁' / (a₃ a₁))`. -/
noncomputable def bianchiClassA_Q (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * (deriv a₁ t * deriv a₂ t / (a₁ t * a₂ t) +
       deriv a₂ t * deriv a₃ t / (a₂ t * a₃ t) +
       deriv a₃ t * deriv a₁ t / (a₃ t * a₁ t))

/-- The 4D Ricci scalar curvature of a Bianchi Class A spacetime as a function of cosmic time `t`:
`R = 2 (a₁''/a₁ + a₂''/a₂ + a₃''/a₃) + Q + ³R`. -/
noncomputable def bianchiClassA_ricciScalar (n₁ n₂ n₃ : ℝ) (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * (deriv (deriv a₁) t / a₁ t + deriv (deriv a₂) t / a₂ t + deriv (deriv a₃) t / a₃ t) +
    bianchiClassA_Q a₁ a₂ a₃ t +
    bianchiClassA_spatialRicciScalar n₁ n₂ n₃ a₁ a₂ a₃ t

/-- The 4D Einstein `00` component (Hamiltonian constraint) of a Bianchi Class A spacetime as a
function of cosmic time `t`: `G_{00} = Q / 2 + ³R / 2`. -/
noncomputable def bianchiClassA_einstein00 (n₁ n₂ n₃ : ℝ) (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  bianchiClassA_Q a₁ a₂ a₃ t / 2 + bianchiClassA_spatialRicciScalar n₁ n₂ n₃ a₁ a₂ a₃ t / 2

private theorem bianchiClassA_curvForm_succ_zero_succ_zero (S : BianchiClassASpatial)
    {a₁ a₂ a₃ : ℝ → ℝ} (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain)
    (i m : Fin 3) :
    (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm i.succ 0 m.succ 0 x =
      -deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) * S.σ (Fin.tail x) i m := by
  let g := bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃
  let e := bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃
  change partialDeriv m.succ (e.connForm i.succ 0 0) x -
      partialDeriv 0 (e.connForm i.succ 0 m.succ) x +
      ∑ c : Fin 4, (e.connForm i.succ c m.succ x * e.connForm c 0 0 x -
        e.connForm i.succ c 0 x * e.connForm c 0 m.succ x) = _
  have h1 : partialDeriv m.succ (e.connForm i.succ 0 0) x = 0 := by
    rw [partialDeriv_congr_on m.succ g.isOpen_domain hx (fun y hy =>
      bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hy i.succ 0 0)]
    have hzero : bianchiClassASpinConn S a₁ a₂ a₃ i.succ 0 0 = fun _ => 0 := rfl
    rw [hzero, partialDeriv_const]
  have h2 : partialDeriv 0 (e.connForm i.succ 0 m.succ) x =
      deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) * S.σ (Fin.tail x) i m := by
    rw [partialDeriv_congr_on 0 g.isOpen_domain hx (fun y hy =>
      bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hy i.succ 0 m.succ)]
    have heq : bianchiClassASpinConn S a₁ a₂ a₃ i.succ 0 m.succ =
        fun y : Fin 4 → ℝ => deriv (bianchiScaleFn a₁ a₂ a₃ i) (y 0) * S.σ (Fin.tail y) i m := by
      ext y
      exact bianchiClassASpinConn_succ_zero_succ S a₁ a₂ a₃ i m y
    rw [heq]
    have hda : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => deriv (bianchiScaleFn a₁ a₂ a₃ i) (y 0)) x := by
      change DifferentiableAt ℝ (deriv (bianchiScaleFn a₁ a₂ a₃ i) ∘ fun y : Fin 4 → ℝ => y 0) x
      exact (bianchiScaleFn_deriv_differentiableAt ha₁ ha₂ ha₃ i (x 0)).comp x
        (differentiableAt_apply 0 x)
    have hdσ : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => S.σ (Fin.tail y) i m) x :=
      (spatial_differentiableAt S hx.2.2.2 i m).comp x tailCLM.differentiableAt
    rw [partialDeriv_mul 0 hda hdσ,
        partialDeriv_comp_zero 0 (bianchiScaleFn_deriv_differentiableAt ha₁ ha₂ ha₃ i (x 0)),
        partialDeriv_comp_tail_zero (spatial_differentiableAt S hx.2.2.2 i m)]
    simp
  have h3 : ∑ c : Fin 4, (e.connForm i.succ c m.succ x * e.connForm c 0 0 x -
      e.connForm i.succ c 0 x * e.connForm c 0 m.succ x) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hx c 0 0,
        bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hx i.succ c 0]
    simp
  rw [h1, h2, h3]
  ring

private theorem bianchiClassA_omegaCoeff_differentiableAt_1d (S : BianchiClassASpatial)
    {a₁ a₂ a₃ : ℝ → ℝ} (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {t : ℝ} (h1 : a₁ t ≠ 0) (h2 : a₂ t ≠ 0) (h3 : a₃ t ≠ 0) (k : Fin 3) :
    DifferentiableAt ℝ (fun s : ℝ =>
      bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ s k) t := by
  have ha1c : ContDiffAt ℝ 1 a₁ t := (ha₁.of_le (by norm_num)).contDiffAt
  have ha2c : ContDiffAt ℝ 1 a₂ t := (ha₂.of_le (by norm_num)).contDiffAt
  have ha3c : ContDiffAt ℝ 1 a₃ t := (ha₃.of_le (by norm_num)).contDiffAt
  fin_cases k
  · have hnum : ContDiffAt ℝ 1 (fun s => S.n₂ * a₂ s ^ 2 + S.n₃ * a₃ s ^ 2 - S.n₁ * a₁ s ^ 2) t :=
      ((contDiffAt_const.mul (ha2c.pow 2)).add (contDiffAt_const.mul (ha3c.pow 2))).sub
        (contDiffAt_const.mul (ha1c.pow 2))
    have hden : ContDiffAt ℝ 1 (fun s => 2 * a₂ s * a₃ s) t :=
      (contDiffAt_const.mul ha2c).mul ha3c
    exact (hnum.div hden (mul_ne_zero (mul_ne_zero two_ne_zero h2) h3)).differentiableAt one_ne_zero
  · have hnum : ContDiffAt ℝ 1 (fun s => S.n₃ * a₃ s ^ 2 + S.n₁ * a₁ s ^ 2 - S.n₂ * a₂ s ^ 2) t :=
      ((contDiffAt_const.mul (ha3c.pow 2)).add (contDiffAt_const.mul (ha1c.pow 2))).sub
        (contDiffAt_const.mul (ha2c.pow 2))
    have hden : ContDiffAt ℝ 1 (fun s => 2 * a₃ s * a₁ s) t :=
      (contDiffAt_const.mul ha3c).mul ha1c
    exact (hnum.div hden (mul_ne_zero (mul_ne_zero two_ne_zero h3) h1)).differentiableAt one_ne_zero
  · have hnum : ContDiffAt ℝ 1 (fun s => S.n₁ * a₁ s ^ 2 + S.n₂ * a₂ s ^ 2 - S.n₃ * a₃ s ^ 2) t :=
      ((contDiffAt_const.mul (ha1c.pow 2)).add (contDiffAt_const.mul (ha2c.pow 2))).sub
        (contDiffAt_const.mul (ha3c.pow 2))
    have hden : ContDiffAt ℝ 1 (fun s => 2 * a₁ s * a₂ s) t :=
      (contDiffAt_const.mul ha1c).mul ha2c
    exact (hnum.div hden (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2)).differentiableAt one_ne_zero

private theorem bianchiClassA_curvForm_spatial_cyclic (S : BianchiClassASpatial)
    {a₁ a₂ a₃ : ℝ → ℝ} (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain)
    (m n : Fin 3) :
    let e := bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃
    let t := x 0
    let y := Fin.tail x
    let ω₀ := bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ t 0
    let ω₁ := bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ t 1
    let ω₂ := bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ t 2
    (e.curvForm 1 2 m.succ n.succ x =
      (ω₂ * S.n₃ + deriv a₁ t * deriv a₂ t - ω₀ * ω₁) *
        (S.σ y 0 m * S.σ y 1 n - S.σ y 0 n * S.σ y 1 m)) ∧
    (e.curvForm 2 3 m.succ n.succ x =
      (ω₀ * S.n₁ + deriv a₂ t * deriv a₃ t - ω₁ * ω₂) *
        (S.σ y 1 m * S.σ y 2 n - S.σ y 1 n * S.σ y 2 m)) ∧
    (e.curvForm 3 1 m.succ n.succ x =
      (ω₁ * S.n₂ + deriv a₃ t * deriv a₁ t - ω₂ * ω₀) *
        (S.σ y 2 m * S.σ y 0 n - S.σ y 2 n * S.σ y 0 m)) := by
  let g := bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃
  let e := bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃
  have hdom : x ∈ bianchiClassADomain S a₁ a₂ a₃ := hx
  have hderiv_ωσ : ∀ (k p q : Fin 3),
      partialDeriv p.succ (fun z : Fin 4 → ℝ =>
        bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (z 0) k * S.σ (Fin.tail z) k q) x =
      bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (x 0) k *
        partialDeriv p (fun z => S.σ z k q) (Fin.tail x) := by
    intro k p q
    have h1d := bianchiClassA_omegaCoeff_differentiableAt_1d S ha₁ ha₂ ha₃ hdom.1 hdom.2.1 hdom.2.2.1 k
    have h1 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ =>
        bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (z 0) k) x := by
      change DifferentiableAt ℝ ((fun s : ℝ =>
        bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ s k) ∘ fun z : Fin 4 → ℝ => z 0) x
      exact h1d.comp x (differentiableAt_apply 0 x)
    have h2 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => S.σ (Fin.tail z) k q) x :=
      (spatial_differentiableAt S hdom.2.2.2 k q).comp x tailCLM.differentiableAt
    rw [partialDeriv_mul p.succ h1 h2,
        partialDeriv_comp_zero p.succ h1d,
        partialDeriv_comp_tail_succ p (spatial_differentiableAt S hdom.2.2.2 k q)]
    simp [Fin.succ_ne_zero]
  refine ⟨?_, ?_, ?_⟩
  · -- Ω^1_{2, m.succ, n.succ}
    unfold OrthonormalCoframe.curvForm
    rw [partialDeriv_congr_on m.succ g.isOpen_domain hx (fun y hy =>
          bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hy 1 2 n.succ),
        partialDeriv_congr_on n.succ g.isOpen_domain hx (fun y hy =>
          bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hy 1 2 m.succ)]
    simp_rw [bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hx]
    change partialDeriv m.succ (fun z =>
        bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (z 0) 2 * S.σ (Fin.tail z) 2 n) x -
      partialDeriv n.succ (fun z =>
        bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (z 0) 2 * S.σ (Fin.tail z) 2 m) x +
      ∑ c : Fin 4, (bianchiClassASpinConn S a₁ a₂ a₃ 1 c m.succ x *
          bianchiClassASpinConn S a₁ a₂ a₃ c 2 n.succ x -
        bianchiClassASpinConn S a₁ a₂ a₃ 1 c n.succ x *
          bianchiClassASpinConn S a₁ a₂ a₃ c 2 m.succ x) = _
    rw [hderiv_ωσ 2 m n, hderiv_ωσ 2 n m, ← mul_sub, S.mc2 (Fin.tail x) hdom.2.2.2 m n]
    simp only [Fin.sum_univ_four, bianchiClassASpinConn, Fin.cases_succ]
    ring
  · -- Ω^2_{3, m.succ, n.succ}
    unfold OrthonormalCoframe.curvForm
    rw [partialDeriv_congr_on m.succ g.isOpen_domain hx (fun y hy =>
          bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hy 2 3 n.succ),
        partialDeriv_congr_on n.succ g.isOpen_domain hx (fun y hy =>
          bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hy 2 3 m.succ)]
    simp_rw [bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hx]
    change partialDeriv m.succ (fun z =>
        bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (z 0) 0 * S.σ (Fin.tail z) 0 n) x -
      partialDeriv n.succ (fun z =>
        bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (z 0) 0 * S.σ (Fin.tail z) 0 m) x +
      ∑ c : Fin 4, (bianchiClassASpinConn S a₁ a₂ a₃ 2 c m.succ x *
          bianchiClassASpinConn S a₁ a₂ a₃ c 3 n.succ x -
        bianchiClassASpinConn S a₁ a₂ a₃ 2 c n.succ x *
          bianchiClassASpinConn S a₁ a₂ a₃ c 3 m.succ x) = _
    rw [hderiv_ωσ 0 m n, hderiv_ωσ 0 n m, ← mul_sub, S.mc0 (Fin.tail x) hdom.2.2.2 m n]
    simp only [Fin.sum_univ_four, bianchiClassASpinConn, Fin.cases_succ]
    ring
  · -- Ω^3_{1, m.succ, n.succ}
    unfold OrthonormalCoframe.curvForm
    rw [partialDeriv_congr_on m.succ g.isOpen_domain hx (fun y hy =>
          bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hy 3 1 n.succ),
        partialDeriv_congr_on n.succ g.isOpen_domain hx (fun y hy =>
          bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hy 3 1 m.succ)]
    simp_rw [bianchiClassA_connForm_eq S ha₁ ha₂ ha₃ hx]
    change partialDeriv m.succ (fun z =>
        bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (z 0) 1 * S.σ (Fin.tail z) 1 n) x -
      partialDeriv n.succ (fun z =>
        bianchiClassAOmegaCoeff S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (z 0) 1 * S.σ (Fin.tail z) 1 m) x +
      ∑ c : Fin 4, (bianchiClassASpinConn S a₁ a₂ a₃ 3 c m.succ x *
          bianchiClassASpinConn S a₁ a₂ a₃ c 1 n.succ x -
        bianchiClassASpinConn S a₁ a₂ a₃ 3 c n.succ x *
          bianchiClassASpinConn S a₁ a₂ a₃ c 1 m.succ x) = _
    rw [hderiv_ωσ 1 m n, hderiv_ωσ 1 n m, ← mul_sub, S.mc1 (Fin.tail x) hdom.2.2.2 m n]
    simp only [Fin.sum_univ_four, bianchiClassASpinConn, Fin.cases_succ]
    ring

private theorem sum_wedge_contraction (A B C D : Fin 3 → ℝ) (k : ℝ) :
    ∑ m : Fin 3, ∑ n : Fin 3, k * (A m * B n - A n * B m) * C m * D n =
      k * ((∑ m : Fin 3, A m * C m) * (∑ n : Fin 3, B n * D n) -
           (∑ m : Fin 3, B m * C m) * (∑ n : Fin 3, A n * D n)) := by
  simp only [Fin.sum_univ_three]
  ring

private theorem bianchiClassA_frame_curv_spatial_pair (S : BianchiClassASpatial)
    {a₁ a₂ a₃ : ℝ → ℝ} (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain)
    (i j : Fin 3) (hij : i ≠ j) (C : ℝ)
    (hcurv : ∀ m n : Fin 3,
      (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm i.succ j.succ m.succ n.succ x =
        C * (S.σ (Fin.tail x) i m * S.σ (Fin.tail x) j n -
             S.σ (Fin.tail x) i n * S.σ (Fin.tail x) j m)) :
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm i.succ j.succ μ ν x *
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x μ i.succ *
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x ν j.succ =
      C / (bianchiScaleFn a₁ a₂ a₃ i (x 0) * bianchiScaleFn a₁ a₂ a₃ j (x 0)) := by
  let e := bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃
  have hf0i : e.frame x 0 i.succ = 0 := by
    rw [bianchiClassA_frame_zero S ha₁ ha₂ ha₃ hx i.succ]
    exact ite_eq_right_iff.mpr fun h => absurd h (Fin.succ_ne_zero i)
  have hf0j : e.frame x 0 j.succ = 0 := by
    rw [bianchiClassA_frame_zero S ha₁ ha₂ ha₃ hx j.succ]
    exact ite_eq_right_iff.mpr fun h => absurd h (Fin.succ_ne_zero j)
  rw [Fin.sum_univ_succ]
  have hzero0 : ∑ ν : Fin 4, e.curvForm i.succ j.succ 0 ν x * e.frame x 0 i.succ * e.frame x ν j.succ = 0 :=
    Finset.sum_eq_zero fun ν _ => by rw [hf0i, mul_zero, zero_mul]
  rw [hzero0, zero_add]
  have hinner : ∀ m : Fin 3,
      ∑ ν : Fin 4, e.curvForm i.succ j.succ m.succ ν x * e.frame x m.succ i.succ * e.frame x ν j.succ =
      ∑ n : Fin 3, C * (S.σ (Fin.tail x) i m * S.σ (Fin.tail x) j n -
             S.σ (Fin.tail x) i n * S.σ (Fin.tail x) j m) *
          e.frame x m.succ i.succ * e.frame x n.succ j.succ := by
    intro m
    rw [Fin.sum_univ_succ, hf0j, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hcurv m n]
  calc
    ∑ m : Fin 3, ∑ ν : Fin 4,
        e.curvForm i.succ j.succ m.succ ν x * e.frame x m.succ i.succ * e.frame x ν j.succ
      = ∑ m : Fin 3, ∑ n : Fin 3,
          C * (S.σ (Fin.tail x) i m * S.σ (Fin.tail x) j n -
               S.σ (Fin.tail x) i n * S.σ (Fin.tail x) j m) *
            e.frame x m.succ i.succ * e.frame x n.succ j.succ :=
        Finset.sum_congr rfl fun m _ => hinner m
    _ = C * ((∑ m : Fin 3, S.σ (Fin.tail x) i m * e.frame x m.succ i.succ) *
             (∑ n : Fin 3, S.σ (Fin.tail x) j n * e.frame x n.succ j.succ) -
             (∑ m : Fin 3, S.σ (Fin.tail x) j m * e.frame x m.succ i.succ) *
             (∑ n : Fin 3, S.σ (Fin.tail x) i n * e.frame x n.succ j.succ)) :=
        sum_wedge_contraction (fun m => S.σ (Fin.tail x) i m) (fun m => S.σ (Fin.tail x) j m)
          (fun m => e.frame x m.succ i.succ) (fun n => e.frame x n.succ j.succ) C
    _ = C * ((bianchiScaleFn a₁ a₂ a₃ i (x 0))⁻¹ * (bianchiScaleFn a₁ a₂ a₃ j (x 0))⁻¹ - 0 * 0) := by
        rw [bianchiClassA_sum_sigma_frame S ha₁ ha₂ ha₃ hx i i,
            bianchiClassA_sum_sigma_frame S ha₁ ha₂ ha₃ hx j j,
            bianchiClassA_sum_sigma_frame S ha₁ ha₂ ha₃ hx j i,
            bianchiClassA_sum_sigma_frame S ha₁ ha₂ ha₃ hx i j]
        simp [hij, hij.symm]
    _ = C / (bianchiScaleFn a₁ a₂ a₃ i (x 0) * bianchiScaleFn a₁ a₂ a₃ j (x 0)) := by
        ring

private theorem bianchiClassA_sum_spatial_curvForm (S : BianchiClassASpatial)
    {a₁ a₂ a₃ : ℝ → ℝ} (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain) :
    let e := bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4,
        e.curvForm i.succ j.succ μ ν x * e.frame x μ i.succ * e.frame x ν j.succ =
      bianchiClassA_Q a₁ a₂ a₃ (x 0) +
        bianchiClassA_spatialRicciScalar S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (x 0) := by
  let e := bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃
  have he2 : e.IsSmooth 2 := bianchiClassACoframe_isSmooth S ha₁ ha₂ ha₃
  have ha1 : a₁ (x 0) ≠ 0 := hx.1
  have ha2 : a₂ (x 0) ≠ 0 := hx.2.1
  have ha3 : a₃ (x 0) ≠ 0 := hx.2.2.1
  let F : Fin 3 → Fin 3 → ℝ := fun i j =>
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      e.curvForm i.succ j.succ μ ν x * e.frame x μ i.succ * e.frame x ν j.succ
  have hdiag : ∀ i : Fin 3, F i i = 0 := by
    intro i
    refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
    have hanti := e.curvFormLower_antisymm_frame hx he2 i.succ i.succ μ ν
    simp only [OrthonormalCoframe.curvFormLower, sigDiag_succ, one_mul] at hanti
    have h0 : e.curvForm i.succ i.succ μ ν x = 0 := by linarith
    simp [h0]
  have hsymm : ∀ i j : Fin 3, F j i = F i j := by
    intro i j
    dsimp only [F]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    have h1 := e.curvFormLower_antisymm_frame hx he2 j.succ i.succ ν μ
    simp only [OrthonormalCoframe.curvFormLower, sigDiag_succ, one_mul] at h1
    have h2 := e.curvForm_antisymm_coord i.succ j.succ ν μ x
    have h3 : e.curvForm j.succ i.succ ν μ x = e.curvForm i.succ j.succ μ ν x := by linarith
    rw [h3]; ring
  have h12 : F 0 1 = _ := bianchiClassA_frame_curv_spatial_pair S ha₁ ha₂ ha₃ hx 0 1 (by decide) _
    (fun m n => (bianchiClassA_curvForm_spatial_cyclic S ha₁ ha₂ ha₃ hx m n).1)
  have h23 : F 1 2 = _ := bianchiClassA_frame_curv_spatial_pair S ha₁ ha₂ ha₃ hx 1 2 (by decide) _
    (fun m n => (bianchiClassA_curvForm_spatial_cyclic S ha₁ ha₂ ha₃ hx m n).2.1)
  have h31 : F 2 0 = _ := bianchiClassA_frame_curv_spatial_pair S ha₁ ha₂ ha₃ hx 2 0 (by decide) _
    (fun m n => (bianchiClassA_curvForm_spatial_cyclic S ha₁ ha₂ ha₃ hx m n).2.2)
  change ∑ i : Fin 3, ∑ j : Fin 3, F i j = _
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  rw [hdiag 0, hdiag 1, hdiag 2, hsymm 0 1, hsymm 1 2, hsymm 2 0, h12, h23, h31]
  simp only [bianchiScaleFn, bianchiClassAOmegaCoeff, bianchiClassA_Q,
    bianchiClassA_spatialRicciScalar]
  field_simp [ha1, ha2, ha3]
  ring

/-- The 4D Ricci `00` component of a Bianchi Class A spacetime:
`R_{00} = -(a₁''/a₁ + a₂''/a₂ + a₃''/a₃)`. -/
theorem bianchiClassA_ricci_00 (S : BianchiClassASpatial) {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain) :
    (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).ricci 0 0 x =
      -(deriv (deriv a₁) (x 0) / a₁ (x 0) +
        deriv (deriv a₂) (x 0) / a₂ (x 0) +
        deriv (deriv a₃) (x 0) / a₃ (x 0)) := by
  let e := bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃
  have he2 : e.IsSmooth 2 := bianchiClassACoframe_isSmooth S ha₁ ha₂ ha₃
  rw [e.ricci_eq_sum_curvForm hx he2 0 0]
  have hb0 : ∀ a : Fin 4,
      ∑ b : Fin 4, ∑ ρ : Fin 4, e.frame x ρ a * e.curvForm a b ρ 0 x * e.coframe x b 0 =
      ∑ ρ : Fin 4, e.frame x ρ a * e.curvForm a 0 ρ 0 x := by
    intro a
    rw [Fin.sum_univ_succ]
    change (∑ ρ : Fin 4, e.frame x ρ a * e.curvForm a 0 ρ 0 x *
        bianchiClassACoframeMatrix S a₁ a₂ a₃ x 0 0) +
      ∑ i : Fin 3, ∑ ρ : Fin 4, e.frame x ρ a * e.curvForm a i.succ ρ 0 x *
        bianchiClassACoframeMatrix S a₁ a₂ a₃ x i.succ 0 = _
    simp
  simp_rw [hb0]
  rw [Fin.sum_univ_succ]
  have ha0 : ∑ ρ : Fin 4, e.frame x ρ 0 * e.curvForm 0 0 ρ 0 x = 0 := by
    refine Finset.sum_eq_zero fun ρ _ => ?_
    have hanti := e.curvFormLower_antisymm_frame hx he2 0 0 ρ 0
    simp only [OrthonormalCoframe.curvFormLower, sigDiag_zero] at hanti
    have h0 : e.curvForm 0 0 ρ 0 x = 0 := by linarith
    simp [h0]
  rw [ha0, zero_add]
  have hi_eval : ∀ i : Fin 3,
      ∑ ρ : Fin 4, e.frame x ρ i.succ * e.curvForm i.succ 0 ρ 0 x =
      -(deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) / bianchiScaleFn a₁ a₂ a₃ i (x 0)) := by
    intro i
    rw [Fin.sum_univ_succ]
    have hf0 : e.frame x 0 i.succ = 0 := by
      rw [bianchiClassA_frame_zero S ha₁ ha₂ ha₃ hx i.succ]
      exact ite_eq_right_iff.mpr fun h => absurd h (Fin.succ_ne_zero i)
    rw [hf0, zero_mul, zero_add]
    calc
      ∑ m : Fin 3, e.frame x m.succ i.succ * e.curvForm i.succ 0 m.succ 0 x
        = ∑ m : Fin 3, e.frame x m.succ i.succ *
            (-deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) * S.σ (Fin.tail x) i m) :=
          Finset.sum_congr rfl fun m _ => by
            rw [bianchiClassA_curvForm_succ_zero_succ_zero S ha₁ ha₂ ha₃ hx i m]
      _ = -deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) *
            ∑ m : Fin 3, S.σ (Fin.tail x) i m * e.frame x m.succ i.succ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
      _ = -deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) * (bianchiScaleFn a₁ a₂ a₃ i (x 0))⁻¹ := by
          dsimp only [e]
          rw [bianchiClassA_sum_sigma_frame S ha₁ ha₂ ha₃ hx i i]
          simp
      _ = -(deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) / bianchiScaleFn a₁ a₂ a₃ i (x 0)) := by
          ring
  simp_rw [hi_eval]
  rw [Fin.sum_univ_three]
  simp only [bianchiScaleFn]
  ring

private theorem bianchiClassA_frame_succ_zero (S : BianchiClassASpatial) {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain) (m : Fin 3) :
    (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x m.succ 0 = 0 := by
  have hsum := (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).sum_frame_mul_coframe hx m.succ 0
  rw [Fin.sum_univ_succ] at hsum
  change (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x m.succ 0 *
      bianchiClassACoframeMatrix S a₁ a₂ a₃ x 0 0 +
    ∑ i : Fin 3, (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x m.succ i.succ *
      bianchiClassACoframeMatrix S a₁ a₂ a₃ x i.succ 0 =
    if m.succ = 0 then 1 else 0 at hsum
  simpa [Fin.succ_ne_zero] using hsum

private theorem bianchiClassA_scalar_i0 (S : BianchiClassASpatial) {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain) (i : Fin 3) :
    sigDiag 3 (-1) 0 *
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm i.succ 0 μ ν x *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x μ i.succ *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x ν 0 =
      deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) / bianchiScaleFn a₁ a₂ a₃ i (x 0) := by
  have hf00 : (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x 0 0 = 1 := by
    rw [bianchiClassA_frame_zero S ha₁ ha₂ ha₃ hx 0]
    exact ite_eq_left_iff.mpr fun h => absurd rfl h
  have hf0s : (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x 0 i.succ = 0 := by
    rw [bianchiClassA_frame_zero S ha₁ ha₂ ha₃ hx i.succ]
    exact ite_eq_right_iff.mpr fun h => absurd h (Fin.succ_ne_zero i)
  have hν : ∀ μ : Fin 4,
      ∑ ν : Fin 4,
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm i.succ 0 μ ν x *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x μ i.succ *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x ν 0 =
      (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm i.succ 0 μ 0 x *
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x μ i.succ := by
    intro μ
    rw [Fin.sum_univ_succ, hf00, mul_one]
    have hz : ∑ m : Fin 3,
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm i.succ 0 μ m.succ x *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x μ i.succ *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x m.succ 0 = 0 :=
      Finset.sum_eq_zero fun m _ => by
        rw [bianchiClassA_frame_succ_zero S ha₁ ha₂ ha₃ hx m, mul_zero]
    rw [hz, add_zero]
  simp only [sigDiag_zero]
  calc
    (-1 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm i.succ 0 μ ν x *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x μ i.succ *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x ν 0
      = (-1 : ℝ) * ∑ μ : Fin 4,
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm i.succ 0 μ 0 x *
            (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x μ i.succ :=
        congrArg ((-1 : ℝ) * ·) (Finset.sum_congr rfl fun μ _ => hν μ)
    _ = (-1 : ℝ) * ∑ m : Fin 3,
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm i.succ 0 m.succ 0 x *
            (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x m.succ i.succ :=
        congrArg ((-1 : ℝ) * ·) (by rw [Fin.sum_univ_succ, hf0s, mul_zero, zero_add])
    _ = (-1 : ℝ) * ∑ m : Fin 3,
          (-deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) * S.σ (Fin.tail x) i m) *
            (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x m.succ i.succ :=
        congrArg ((-1 : ℝ) * ·) (Finset.sum_congr rfl fun m _ => by
          rw [bianchiClassA_curvForm_succ_zero_succ_zero S ha₁ ha₂ ha₃ hx i m])
    _ = deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) *
          ∑ m : Fin 3, S.σ (Fin.tail x) i m *
            (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x m.succ i.succ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
    _ = deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) * (bianchiScaleFn a₁ a₂ a₃ i (x 0))⁻¹ := by
        rw [bianchiClassA_sum_sigma_frame S ha₁ ha₂ ha₃ hx i i]
        simp
    _ = deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) / bianchiScaleFn a₁ a₂ a₃ i (x 0) := by
        ring

private theorem bianchiClassA_scalar_0j (S : BianchiClassASpatial) {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain) (j : Fin 3) :
    sigDiag 3 (-1) j.succ *
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm 0 j.succ μ ν x *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x μ 0 *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x ν j.succ =
    sigDiag 3 (-1) 0 *
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm j.succ 0 μ ν x *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x μ j.succ *
          (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).frame x ν 0 := by
  have he2 : (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).IsSmooth 2 :=
    bianchiClassACoframe_isSmooth S ha₁ ha₂ ha₃
  simp only [sigDiag_succ, sigDiag_zero, one_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have h1 := (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvFormLower_antisymm_frame
    hx he2 0 j.succ ν μ
  simp only [OrthonormalCoframe.curvFormLower, sigDiag_zero, sigDiag_succ] at h1
  have h2 := (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm_antisymm_coord j.succ 0 ν μ x
  have h3 : (bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm 0 j.succ ν μ x =
      -(bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃).curvForm j.succ 0 μ ν x := by linarith
  rw [h3]; ring

/-- The 4D scalar curvature of a Bianchi Class A spacetime:
`R = 2 (a₁''/a₁ + a₂''/a₂ + a₃''/a₃) + Q + ³R`. -/
theorem bianchiClassA_scalarCurvature (S : BianchiClassASpatial) {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain) :
    (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).scalarCurvature x =
      bianchiClassA_ricciScalar S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (x 0) := by
  let e := bianchiClassACoframe S a₁ a₂ a₃ ha₁ ha₂ ha₃
  have he2 : e.IsSmooth 2 := bianchiClassACoframe_isSmooth S ha₁ ha₂ ha₃
  rw [e.scalarCurvature_eq_sum_curvForm hx he2]
  let G : Fin 4 → Fin 4 → ℝ := fun a b =>
    sigDiag 3 (-1) b *
      ∑ μ : Fin 4, ∑ ν : Fin 4, e.curvForm a b μ ν x * e.frame x μ a * e.frame x ν b
  have hsplit : ∑ a : Fin 4, ∑ b : Fin 4, G a b =
      G 0 0 + (∑ j : Fin 3, G 0 j.succ) + (∑ i : Fin 3, G i.succ 0) +
        ∑ i : Fin 3, ∑ j : Fin 3, G i.succ j.succ := by
    rw [Fin.sum_univ_succ]
    conv_lhs =>
      arg 1
      rw [Fin.sum_univ_succ]
    conv_lhs =>
      arg 2
      arg 2
      ext i
      rw [Fin.sum_univ_succ]
    rw [Finset.sum_add_distrib]
    ring
  change ∑ a : Fin 4, ∑ b : Fin 4, G a b = _
  rw [hsplit]
  have h00 : G 0 0 = 0 := by
    dsimp only [G]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_)
    have hanti := e.curvFormLower_antisymm_frame hx he2 0 0 μ ν
    simp only [OrthonormalCoframe.curvFormLower, sigDiag_zero] at hanti
    have h0 : e.curvForm 0 0 μ ν x = 0 := by linarith
    simp [h0]
  have h0j : ∑ j : Fin 3, G 0 j.succ =
      ∑ j : Fin 3, deriv (deriv (bianchiScaleFn a₁ a₂ a₃ j)) (x 0) / bianchiScaleFn a₁ a₂ a₃ j (x 0) :=
    Finset.sum_congr rfl fun j _ => by
      dsimp only [G]
      rw [bianchiClassA_scalar_0j S ha₁ ha₂ ha₃ hx j,
          bianchiClassA_scalar_i0 S ha₁ ha₂ ha₃ hx j]
  have hi0 : ∑ i : Fin 3, G i.succ 0 =
      ∑ i : Fin 3, deriv (deriv (bianchiScaleFn a₁ a₂ a₃ i)) (x 0) / bianchiScaleFn a₁ a₂ a₃ i (x 0) :=
    Finset.sum_congr rfl fun i _ => bianchiClassA_scalar_i0 S ha₁ ha₂ ha₃ hx i
  have hsp : ∑ i : Fin 3, ∑ j : Fin 3, G i.succ j.succ =
      bianchiClassA_Q a₁ a₂ a₃ (x 0) +
        bianchiClassA_spatialRicciScalar S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (x 0) := by
    dsimp only [G]
    simp only [sigDiag_succ, one_mul]
    exact bianchiClassA_sum_spatial_curvForm S ha₁ ha₂ ha₃ hx
  rw [h00, h0j, hi0, hsp, Fin.sum_univ_three]
  simp only [bianchiScaleFn, bianchiClassA_ricciScalar]
  ring

/-- The 4D Einstein `00` component (Hamiltonian constraint) of a Bianchi Class A spacetime:
`G_{00} = Q / 2 + ³R / 2`. -/
theorem bianchiClassA_einstein_00 (S : BianchiClassASpatial) {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).domain) :
    (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).einstein 0 0 x =
      bianchiClassA_einstein00 S.n₁ S.n₂ S.n₃ a₁ a₂ a₃ (x 0) := by
  unfold MetricField.einstein
  rw [bianchiClassA_ricci_00 S ha₁ ha₂ ha₃ hx,
      bianchiClassA_scalarCurvature S ha₁ ha₂ ha₃ hx]
  have hg00 : (bianchiClassAMetric S a₁ a₂ a₃ ha₁ ha₂ ha₃).val x 0 0 = -1 := by
    change ∑ a : Fin 4, sigDiag 3 (-1) a *
        bianchiClassACoframeMatrix S a₁ a₂ a₃ x a 0 *
        bianchiClassACoframeMatrix S a₁ a₂ a₃ x a 0 = -1
    rw [Fin.sum_univ_succ]
    simp
  rw [hg00]
  unfold bianchiClassA_ricciScalar bianchiClassA_einstein00
  ring

/-- Volume-curvature identity for Bianchi Class A spacetimes:
with `V(t) = a₁(t) a₂(t) a₃(t)`,
`V * R = 2 * V'' - V * Q + V * ³R`. -/
theorem bianchiClassA_volume_ricci_identity (n₁ n₂ n₃ : ℝ) {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {t : ℝ} (h1 : a₁ t ≠ 0) (h2 : a₂ t ≠ 0) (h3 : a₃ t ≠ 0) :
    let V : ℝ → ℝ := fun s => a₁ s * a₂ s * a₃ s
    V t * bianchiClassA_ricciScalar n₁ n₂ n₃ a₁ a₂ a₃ t =
      2 * deriv (deriv V) t - V t * bianchiClassA_Q a₁ a₂ a₃ t +
        V t * bianchiClassA_spatialRicciScalar n₁ n₂ n₃ a₁ a₂ a₃ t := by
  intro V
  have hd1 : ∀ s, DifferentiableAt ℝ a₁ s := fun s => ha₁.differentiable (by norm_num) s
  have hd2 : ∀ s, DifferentiableAt ℝ a₂ s := fun s => ha₂.differentiable (by norm_num) s
  have hd3 : ∀ s, DifferentiableAt ℝ a₃ s := fun s => ha₃.differentiable (by norm_num) s
  have hdd1 : DifferentiableAt ℝ (deriv a₁) t := contDiff_two_deriv_differentiableAt ha₁ t
  have hdd2 : DifferentiableAt ℝ (deriv a₂) t := contDiff_two_deriv_differentiableAt ha₂ t
  have hdd3 : DifferentiableAt ℝ (deriv a₃) t := contDiff_two_deriv_differentiableAt ha₃ t
  have hV' : deriv V = fun s =>
      deriv a₁ s * a₂ s * a₃ s + a₁ s * deriv a₂ s * a₃ s + a₁ s * a₂ s * deriv a₃ s := by
    ext s
    have h12 : DifferentiableAt ℝ (fun u => a₁ u * a₂ u) s := (hd1 s).fun_mul (hd2 s)
    change deriv (fun u => (a₁ u * a₂ u) * a₃ u) s = _
    rw [deriv_fun_mul h12 (hd3 s), deriv_fun_mul (hd1 s) (hd2 s)]
    ring
  have hV'' : deriv (deriv V) t =
      deriv (deriv a₁) t * a₂ t * a₃ t +
      a₁ t * deriv (deriv a₂) t * a₃ t +
      a₁ t * a₂ t * deriv (deriv a₃) t +
      2 * (deriv a₁ t * deriv a₂ t * a₃ t +
           deriv a₁ t * a₂ t * deriv a₃ t +
           a₁ t * deriv a₂ t * deriv a₃ t) := by
    rw [hV']
    have ht1 : DifferentiableAt ℝ (fun s => deriv a₁ s * a₂ s * a₃ s) t :=
      (hdd1.fun_mul (hd2 t)).fun_mul (hd3 t)
    have ht2 : DifferentiableAt ℝ (fun s => a₁ s * deriv a₂ s * a₃ s) t :=
      ((hd1 t).fun_mul hdd2).fun_mul (hd3 t)
    have ht3 : DifferentiableAt ℝ (fun s => a₁ s * a₂ s * deriv a₃ s) t :=
      ((hd1 t).fun_mul (hd2 t)).fun_mul hdd3
    rw [deriv_fun_add (ht1.fun_add ht2) ht3, deriv_fun_add ht1 ht2,
        deriv_fun_mul (hdd1.fun_mul (hd2 t)) (hd3 t), deriv_fun_mul hdd1 (hd2 t),
        deriv_fun_mul ((hd1 t).fun_mul hdd2) (hd3 t), deriv_fun_mul (hd1 t) hdd2,
        deriv_fun_mul ((hd1 t).fun_mul (hd2 t)) hdd3, deriv_fun_mul (hd1 t) (hd2 t)]
    ring
  rw [hV'']
  dsimp only [V, bianchiClassA_ricciScalar, bianchiClassA_Q]
  field_simp [h1, h2, h3]
  ring

end PseudoRiemannian
