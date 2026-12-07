import PseudoRiemannian.Matter.CosmologyMatter
import PseudoRiemannian.Solutions.TimeFunctions

/-!
# Kantowski–Sachs Spacetime with Matter

This file develops the Einstein field equations and structural identities for 4-dimensional
Kantowski–Sachs cosmological spacetimes coupled to comoving perfect fluids and dust (with
cosmological constant `Λ`), together with the Bianchi I volume-curvature counterpart:

1. **Explicit Einstein tensor components for Kantowski–Sachs with general lapse `N(t)`**:
   * `ksLapseRicciScalar` and `ksLapse_scalarCurvature_eq_timeFn`
   * `ksLapse_einstein_11`, `ksLapse_einstein_22`, `ksLapse_einstein_33`,
     `ksLapse_einstein_offdiag`
2. **Perfect-fluid and dust Einstein field equations with `Λ`**:
   * `ks_fluid_iff`, `ks_dust_iff` (unit lapse)
   * `ksLapse_fluid_iff`, `ksLapse_dust_iff` (general lapse `N(t)`)
3. **Volume-curvature identities `V R = 2 V̈ - V Q + V · ³R`**:
   * Kantowski–Sachs: `ksVolume`, `ksShearQuad`, `ksSpatialRicciScalar`,
     `ks_volume_ricci_identity`, `ks_volume_scalarCurvature_identity`
   * Bianchi I: `bianchiIVolume`, `bianchiIShearQuad`,
     `bianchiI_volume_ricci_identity`, `bianchiI_volume_scalarCurvature_identity`
4. **First integral of the vacuum-direction equation**:
   * `ksFirstIntegral`, `deriv_ksFirstIntegral`, `deriv_ksFirstIntegral_eq_zero`,
     `ksFirstIntegral_const_on_interval`
5. **Volume acceleration identity `V̈ - 3 (a b b')' = a`**:
   * `ks_volume_secondDeriv_sub_three_deriv`,
     `ks_volume_secondDeriv_sub_three_deriv_of_fluid`
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-! ### 1. Explicit Einstein tensor components for Kantowski–Sachs with lapse `N(t)` -/

section KSLapseEinstein

/-- The Kantowski–Sachs Ricci scalar curvature with lapse `N(t)` as a function of coordinate
time `t`. -/
noncomputable def ksLapseRicciScalar (a b N : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * (deriv (deriv a) t / (a t * N t ^ 2) -
       deriv a t * deriv N t / (a t * N t ^ 3) +
       2 * (deriv (deriv b) t / (b t * N t ^ 2) -
            deriv b t * deriv N t / (b t * N t ^ 3)) +
       2 * deriv a t * deriv b t / (a t * b t * N t ^ 2) +
       deriv b t ^ 2 / (b t ^ 2 * N t ^ 2) +
       1 / b t ^ 2)

/-- Bridge theorem: the Ricci scalar curvature of `ksLapseMetric a b N ha hb hN` at `x` with
`x 0 = t` equals `ksLapseRicciScalar a b N t`. -/
theorem ksLapse_scalarCurvature_eq_timeFn {a b N : ℝ → ℝ} {t : ℝ}
    {ha : ContDiff ℝ 2 a} {hb : ContDiff ℝ 2 b} {hN : ContDiff ℝ 2 N}
    {x : Fin 4 → ℝ} (hx : x ∈ (ksLapseMetric a b N ha hb hN).domain) (ht : x 0 = t) :
    (ksLapseMetric a b N ha hb hN).toMetricField.scalarCurvature x =
      ksLapseRicciScalar a b N t := by
  rw [ksLapse_scalarCurvature hx, ht]
  rfl

variable {a b N : ℝ → ℝ} {ha : ContDiff ℝ 2 a} {hb : ContDiff ℝ 2 b} {hN : ContDiff ℝ 2 N}

private lemma ks_metricField_eq {n : ℕ} {g₁ g₂ : MetricField n}
    (hdom : g₁.domain = g₂.domain) (hval : g₁.val = g₂.val) : g₁ = g₂ := by
  cases g₁; cases g₂; cases hdom; cases hval; rfl

private lemma ks_diffAt_cd2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    DifferentiableAt ℝ f t :=
  (hf.differentiable (by norm_num)).differentiableAt

private lemma ks_diffAt_deriv_cd2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    DifferentiableAt ℝ (deriv f) t := by
  have h1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  exact (h1.differentiable one_ne_zero).differentiableAt

private lemma ks_partialDeriv_zero_fn_sq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : Fin 4 → ℝ) :
    partialDeriv 0 (fun y : Fin 4 → ℝ => f (y 0) ^ 2) x = 2 * f (x 0) * deriv f (x 0) := by
  have hφ : HasDerivAt (fun t : ℝ => f t ^ 2) (2 * f (x 0) * deriv f (x 0)) (x 0) := by
    have h := ((ks_diffAt_cd2 hf (x 0)).hasDerivAt).pow 2
    convert h using 1
    ring
  simpa using (partialDeriv_comp_coord (n := 4) (φ := fun t => f t ^ 2) 0 0
    hφ.differentiableAt).trans (by simp [hφ.deriv])

private lemma ks_diagonal_hInv_apply {m : ℕ} (d : Fin m → ℝ) (hd : ∀ i, d i ≠ 0) (i j : Fin m) :
    (Matrix.diagonal d)⁻¹ i j = if i = j then (d i)⁻¹ else 0 := by
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun k => (d k)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    ext p q
    by_cases h : p = q
    · subst h; simp [Matrix.mul_diagonal, hd]
    · simp [Matrix.mul_diagonal, h]
  rw [hinv, Matrix.diagonal_apply]

private lemma ksLapseMetric_N_apply (x : Fin 4 → ℝ) :
    (ksLapseMetric a b N ha hb hN).N x = N (x 0) := rfl

private lemma ksLapseMetric_h_apply (x : Fin 4 → ℝ) (i j : Fin 3) :
    (ksLapseMetric a b N ha hb hN).h x i j =
      if i = j then (ksLapseDiag a b N ha hb hN).diag i.succ x else 0 := by
  rw [← LapseMetric.toMetricField_val_ij, ksLapseMetric_toMetricField]
  change Matrix.diagonal (fun l : Fin 4 => (ksLapseDiag a b N ha hb hN).diag l x) i.succ j.succ = _
  simp [Matrix.diagonal_apply, Fin.succ_inj]

private lemma ksLapseMetric_h_eq (M₁ M₂ : ℝ → ℝ) (hM₁ : ContDiff ℝ 2 M₁) (hM₂ : ContDiff ℝ 2 M₂)
    (x : Fin 4 → ℝ) (i j : Fin 3) :
    (ksLapseMetric a b M₁ ha hb hM₁).h x i j = (ksLapseMetric a b M₂ ha hb hM₂).h x i j := by
  rw [ksLapseMetric_h_apply, ksLapseMetric_h_apply]
  split_ifs with hij
  · fin_cases i <;> rfl
  · rfl

private lemma ksLapseMetric_h_offDiag (x : Fin 4 → ℝ) {i j : Fin 3} (hij : i ≠ j) :
    (ksLapseMetric a b N ha hb hN).h x i j = 0 := by
  rw [ksLapseMetric_h_apply]
  simp [hij]

private noncomputable def ksLapseRate (a b N : ℝ → ℝ) (i : Fin 3) (t : ℝ) : ℝ :=
  if i = 0 then deriv a t / (N t * a t) else deriv b t / (N t * b t)

private lemma ksLapseMetric_extCurv {x : Fin 4 → ℝ}
    (hx : x ∈ (ksLapseMetric a b N ha hb hN).domain) (i j : Fin 3) :
    (ksLapseMetric a b N ha hb hN).extCurv i j x =
      ksLapseRate a b N i (x 0) * (ksLapseMetric a b N ha hb hN).h x i j := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hb0 : b (x 0) ≠ 0 := hx.2.2.1
  unfold LapseMetric.extCurv
  by_cases hij : i = j
  · subst hij
    fin_cases i
    · have hfn : (fun y : Fin 4 → ℝ => (ksLapseMetric a b N ha hb hN).h y 0 0) =
          fun y => a (y 0) ^ 2 := by ext y; rfl
      change (1 / (2 * (ksLapseMetric a b N ha hb hN).N x)) *
          partialDeriv 0 (fun y => (ksLapseMetric a b N ha hb hN).h y 0 0) x =
        ksLapseRate a b N 0 (x 0) * (ksLapseMetric a b N ha hb hN).h x 0 0
      rw [hfn, ks_partialDeriv_zero_fn_sq ha x, ksLapseMetric_h_apply]
      simp only [ksLapseRate, ksLapseMetric_N_apply, ↓reduceIte, ksLapseDiag,
        show (0 : Fin 3).succ = 1 from rfl]
      field_simp [hN0, ha0]
    · have hfn : (fun y : Fin 4 → ℝ => (ksLapseMetric a b N ha hb hN).h y 1 1) =
          fun y => b (y 0) ^ 2 := by ext y; rfl
      change (1 / (2 * (ksLapseMetric a b N ha hb hN).N x)) *
          partialDeriv 0 (fun y => (ksLapseMetric a b N ha hb hN).h y 1 1) x =
        ksLapseRate a b N 1 (x 0) * (ksLapseMetric a b N ha hb hN).h x 1 1
      rw [hfn, ks_partialDeriv_zero_fn_sq hb x, ksLapseMetric_h_apply]
      simp only [ksLapseRate, ksLapseMetric_N_apply, ↓reduceIte, ksLapseDiag,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3).succ = 2 from rfl]
      field_simp [hN0, hb0]
    · have hfn : (fun y : Fin 4 → ℝ => (ksLapseMetric a b N ha hb hN).h y 2 2) =
          fun y => b (y 0) ^ 2 * Real.sin (y 2) ^ 2 := by ext y; rfl
      have hbf : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => b (y 0) ^ 2) x :=
        ((ks_diffAt_cd2 hb (x 0)).comp x (differentiableAt_apply 0 x)).pow 2
      have hsin2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x :=
        (Real.differentiableAt_sin.comp x (differentiableAt_apply 2 x)).pow 2
      have hsin2_p0 : partialDeriv 0 (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x = 0 := by
        simpa using partialDeriv_comp_coord (n := 4) (φ := fun θ : ℝ => Real.sin θ ^ 2) 0 2
          (Real.differentiableAt_sin.pow 2)
      change (1 / (2 * (ksLapseMetric a b N ha hb hN).N x)) *
          partialDeriv 0 (fun y => (ksLapseMetric a b N ha hb hN).h y 2 2) x =
        ksLapseRate a b N 2 (x 0) * (ksLapseMetric a b N ha hb hN).h x 2 2
      rw [hfn, partialDeriv_mul 0 hbf hsin2, ks_partialDeriv_zero_fn_sq hb x, hsin2_p0,
          ksLapseMetric_h_apply]
      simp only [ksLapseRate, ksLapseMetric_N_apply, ↓reduceIte, ksLapseDiag,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3).succ = 3 from rfl]
      field_simp [hN0, hb0]
      ring
  · have hzero : (fun y : Fin 4 → ℝ => (ksLapseMetric a b N ha hb hN).h y i j) = fun _ => 0 := by
      ext y; exact ksLapseMetric_h_offDiag y hij
    rw [hzero, partialDeriv_const, ksLapseMetric_h_offDiag x hij]
    ring

private lemma ksLapseMetric_extCurvMixed {x : Fin 4 → ℝ}
    (hx : x ∈ (ksLapseMetric a b N ha hb hN).domain) (i j : Fin 3) :
    (ksLapseMetric a b N ha hb hN).extCurvMixed i j x =
      if i = j then ksLapseRate a b N i (x 0) else 0 := by
  have hd_ne : ∀ k : Fin 3, (ksLapseDiag a b N ha hb hN).diag k.succ x ≠ 0 :=
    fun k => (ksLapseDiag a b N ha hb hN).diag_ne_zero x hx k.succ
  have hhInv : ∀ p q : Fin 3, (ksLapseMetric a b N ha hb hN).hInv x p q =
      if p = q then ((ksLapseDiag a b N ha hb hN).diag p.succ x)⁻¹ else 0 :=
    fun p q => ks_diagonal_hInv_apply
      (fun k : Fin 3 => (ksLapseDiag a b N ha hb hN).diag k.succ x) hd_ne p q
  unfold LapseMetric.extCurvMixed
  calc
    ∑ l : Fin 3, (ksLapseMetric a b N ha hb hN).hInv x i l *
        (ksLapseMetric a b N ha hb hN).extCurv l j x
      = ∑ l : Fin 3, (if i = l then ((ksLapseDiag a b N ha hb hN).diag i.succ x)⁻¹ else 0) *
          (ksLapseRate a b N l (x 0) *
            (if l = j then (ksLapseDiag a b N ha hb hN).diag l.succ x else 0)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hhInv i l, ksLapseMetric_extCurv hx l j, ksLapseMetric_h_apply]
    _ = ((ksLapseDiag a b N ha hb hN).diag i.succ x)⁻¹ *
          (ksLapseRate a b N i (x 0) *
            (if i = j then (ksLapseDiag a b N ha hb hN).diag i.succ x else 0)) := by
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = if i = j then ksLapseRate a b N i (x 0) else 0 := by
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          have hdi : (ksLapseDiag a b N ha hb hN).diag i.succ x ≠ 0 := hd_ne i
          field_simp [hdi]
        · simp [hij]

private lemma ksLapse_riemann_0i0j {x : Fin 4 → ℝ}
    (hx : x ∈ (ksLapseMetric a b N ha hb hN).domain) (i j : Fin 3) :
    (ksLapseMetric a b N ha hb hN).toMetricField.riemann 0 i.succ 0 j.succ x =
      (if i = 0 then
        iteratedDeriv 2 a (x 0) / (a (x 0) * N (x 0) ^ 2) -
          deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3)
       else
        iteratedDeriv 2 b (x 0) / (b (x 0) * N (x 0) ^ 2) -
          deriv b (x 0) * deriv N (x 0) / (b (x 0) * N (x 0) ^ 3)) *
        (ksLapseMetric a b N ha hb hN).h x i j := by
  let lm := ksLapseMetric a b N ha hb hN
  have hg1 : lm.toMetricField.IsSmooth 1 :=
    fun μ ν => (ksLapseMetric_isSmooth (ha := ha) (hb := hb) (hN := hN) μ ν).of_le (by norm_num)
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hb0 : b (x 0) ≠ 0 := hx.2.2.1
  have hpdN_spatial : ∀ y ∈ lm.domain, ∀ p : Fin 3, partialDeriv p.succ lm.N y = 0 := by
    intro y _ p
    change partialDeriv p.succ (fun z : Fin 4 → ℝ => N (z 0)) y = 0
    have hne : (0 : Fin 4) ≠ p.succ := (Fin.succ_ne_zero p).symm
    simpa [hne] using partialDeriv_comp_coord (n := 4) p.succ 0 (ks_diffAt_cd2 hN (y 0))
  have hpdN0 : partialDeriv 0 lm.N x = deriv N (x 0) := by
    change partialDeriv 0 (fun z : Fin 4 → ℝ => N (z 0)) x = deriv N (x 0)
    simpa using partialDeriv_comp_coord (n := 4) 0 0 (ks_diffAt_cd2 hN (x 0))
  have hchr00i : ∀ y ∈ lm.domain, ∀ p : Fin 3, lm.toMetricField.christoffel 0 0 p.succ y = 0 := by
    intro y hy p
    rw [lm.christoffel_00i hy hg1 p, hpdN_spatial y hy p, zero_div]
  have hchr0i0 : ∀ y ∈ lm.domain, ∀ p : Fin 3, lm.toMetricField.christoffel 0 p.succ 0 y = 0 := by
    intro y hy p
    rw [lm.christoffel_0i0 hy hg1 p, hpdN_spatial y hy p, zero_div]
  have hpd2 : partialDeriv j.succ (lm.toMetricField.christoffel 0 0 i.succ) x = 0 := by
    rw [partialDeriv_congr_on j.succ lm.isOpen_domain hx (fun y hy => hchr00i y hy i)]
    exact partialDeriv_const j.succ 0 x
  have hchr0ji : ∀ y ∈ lm.domain, ∀ p q : Fin 3,
      lm.toMetricField.christoffel 0 q.succ p.succ y =
        (ksLapseRate a b N p (y 0) / N (y 0)) * lm.h y p q := by
    intro y hy p q
    rw [lm.christoffel_0ij hy q p, lm.extCurv_symm hy q p, ksLapseMetric_extCurv hy p q,
        ksLapseMetric_N_apply]
    have hNy : N (y 0) ≠ 0 := ne_of_gt hy.1
    field_simp [hNy]
    rfl
  have hrate_deriv : ∀ (f : ℝ → ℝ), ContDiff ℝ 2 f → f (x 0) ≠ 0 →
      HasDerivAt (fun t => deriv f t / (N t * f t) / N t)
        (((deriv (deriv f) (x 0) * (N (x 0) ^ 2 * f (x 0)) -
          deriv f (x 0) * (2 * N (x 0) * deriv N (x 0) * f (x 0) + N (x 0) ^ 2 * deriv f (x 0))) /
          (N (x 0) ^ 2 * f (x 0)) ^ 2)) (x 0) := by
    intro f hf hf0
    have heq : (fun t => deriv f t / (N t * f t) / N t) =
        fun t => deriv f t / (N t ^ 2 * f t) := by ext t; ring
    rw [heq]
    have hden : HasDerivAt (fun t => N t ^ 2 * f t)
        (2 * N (x 0) * deriv N (x 0) * f (x 0) + N (x 0) ^ 2 * deriv f (x 0)) (x 0) := by
      convert ((ks_diffAt_cd2 hN (x 0)).hasDerivAt.pow 2).mul
        (ks_diffAt_cd2 hf (x 0)).hasDerivAt using 1
      simp only [Pi.pow_apply]
      ring
    exact (ks_diffAt_deriv_cd2 hf (x 0)).hasDerivAt.div hden
      (mul_ne_zero (pow_ne_zero 2 hN0) hf0)
  have hpd_h : partialDeriv 0 (fun y => lm.h y i j) x =
      2 * N (x 0) * ksLapseRate a b N i (x 0) * lm.h x i j := by
    have hK := ksLapseMetric_extCurv hx i j
    unfold LapseMetric.extCurv at hK
    rw [ksLapseMetric_N_apply] at hK
    have hK' := congrArg (fun z => 2 * N (x 0) * z) hK
    have hl : 2 * N (x 0) * (1 / (2 * N (x 0)) * partialDeriv 0 (fun y => lm.h y i j) x) =
        partialDeriv 0 (fun y => lm.h y i j) x := by field_simp [hN0]
    rw [hl] at hK'
    rw [hK']
    ring
  have hdiff_h : DifferentiableAt ℝ (fun y => lm.h y i j) x :=
    differentiableAt_of_contDiffOn lm.isOpen_domain hx le_rfl (lm.contDiffOn_h hg1 i j)
  have hpd1 : partialDeriv 0 (lm.toMetricField.christoffel 0 j.succ i.succ) x =
      (if i = 0 then
        ((deriv a (x 0) ^ 2 + a (x 0) * deriv (deriv a) (x 0)) / (a (x 0) ^ 2 * N (x 0) ^ 2) -
          2 * deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3))
       else
        ((deriv b (x 0) ^ 2 + b (x 0) * deriv (deriv b) (x 0)) / (b (x 0) ^ 2 * N (x 0) ^ 2) -
          2 * deriv b (x 0) * deriv N (x 0) / (b (x 0) * N (x 0) ^ 3))) * lm.h x i j := by
    rw [partialDeriv_congr_on 0 lm.isOpen_domain hx (fun y hy => hchr0ji y hy i j)]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, ksLapseRate] at hpd_h ⊢
      have hrat := hrate_deriv a ha ha0
      have hdiff_rat : DifferentiableAt ℝ (fun y : Fin 4 → ℝ =>
          deriv a (y 0) / (N (y 0) * a (y 0)) / N (y 0)) x :=
        DifferentiableAt.comp (g := fun t => deriv a t / (N t * a t) / N t)
          (f := fun y : Fin 4 → ℝ => y 0) x hrat.differentiableAt (differentiableAt_apply 0 x)
      rw [partialDeriv_mul 0 hdiff_rat hdiff_h,
          partialDeriv_comp_coord (n := 4) (φ := fun t => deriv a t / (N t * a t) / N t) 0 0
            hrat.differentiableAt,
          hrat.deriv, hpd_h]
      simp only [↓reduceIte]
      field_simp [hN0, ha0]
      ring
    · simp only [hi0, ↓reduceIte, ksLapseRate] at hpd_h ⊢
      have hrat := hrate_deriv b hb hb0
      have hdiff_rat : DifferentiableAt ℝ (fun y : Fin 4 → ℝ =>
          deriv b (y 0) / (N (y 0) * b (y 0)) / N (y 0)) x :=
        DifferentiableAt.comp (g := fun t => deriv b t / (N t * b t) / N t)
          (f := fun y : Fin 4 → ℝ => y 0) x hrat.differentiableAt (differentiableAt_apply 0 x)
      rw [partialDeriv_mul 0 hdiff_rat hdiff_h,
          partialDeriv_comp_coord (n := 4) (φ := fun t => deriv b t / (N t * b t) / N t) 0 0
            hrat.differentiableAt,
          hrat.deriv, hpd_h]
      simp only [↓reduceIte]
      field_simp [hN0, hb0]
      ring
  unfold MetricField.riemann
  rw [Fin.sum_univ_succ (n := 3), Fin.sum_univ_succ (n := 3), hpd1, hpd2,
      lm.christoffel_000 hx hg1, hpdN0, hchr0ji x hx i j, hchr0i0 x hx j, ksLapseMetric_N_apply]
  have hsum1 : ∑ p : Fin 3, lm.toMetricField.christoffel 0 0 p.succ x *
      lm.toMetricField.christoffel p.succ j.succ i.succ x = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [hchr00i x hx p, zero_mul]
  have hsum2 : ∑ p : Fin 3, lm.toMetricField.christoffel 0 j.succ p.succ x *
      lm.toMetricField.christoffel p.succ 0 i.succ x =
      ksLapseRate a b N i (x 0) ^ 2 * lm.h x i j := by
    calc
      ∑ p : Fin 3, lm.toMetricField.christoffel 0 j.succ p.succ x *
          lm.toMetricField.christoffel p.succ 0 i.succ x
        = ∑ p : Fin 3, ((ksLapseRate a b N p (x 0) / N (x 0)) * lm.h x p j) *
            (N (x 0) * (if p = i then ksLapseRate a b N p (x 0) else 0)) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hchr0ji x hx p j, lm.christoffel_i0j hx p i, ksLapseMetric_extCurvMixed hx p i,
              ksLapseMetric_N_apply]
      _ = (ksLapseRate a b N i (x 0) / N (x 0)) * lm.h x i j *
            (N (x 0) * ksLapseRate a b N i (x 0)) := by
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      _ = ksLapseRate a b N i (x 0) ^ 2 * lm.h x i j := by
          field_simp [hN0]
  rw [hsum1, hsum2, show deriv (deriv a) (x 0) = iteratedDeriv 2 a (x 0) by
        rw [iteratedDeriv_succ, iteratedDeriv_one],
      show deriv (deriv b) (x 0) = iteratedDeriv 2 b (x 0) by
        rw [iteratedDeriv_succ, iteratedDeriv_one]]
  by_cases hi0 : i = 0
  · simp only [hi0, ↓reduceIte, ksLapseRate]
    field_simp [hN0, ha0]
    ring
  · simp only [hi0, ↓reduceIte, ksLapseRate]
    field_simp [hN0, hb0]
    ring

private lemma ksLapse_ricci_ij {x : Fin 4 → ℝ}
    (hx : x ∈ (ksLapseMetric a b N ha hb hN).domain) (i j : Fin 3) :
    (ksLapseMetric a b N ha hb hN).toMetricField.ricci i.succ j.succ x =
      if i = j then
        (if i = 0 then
          iteratedDeriv 2 a (x 0) / (a (x 0) * N (x 0) ^ 2) -
            deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3) +
            2 * deriv a (x 0) * deriv b (x 0) / (a (x 0) * b (x 0) * N (x 0) ^ 2)
         else
          iteratedDeriv 2 b (x 0) / (b (x 0) * N (x 0) ^ 2) -
            deriv b (x 0) * deriv N (x 0) / (b (x 0) * N (x 0) ^ 3) +
            deriv a (x 0) * deriv b (x 0) / (a (x 0) * b (x 0) * N (x 0) ^ 2) +
            deriv b (x 0) ^ 2 / (b (x 0) ^ 2 * N (x 0) ^ 2) +
            1 / b (x 0) ^ 2) * (ksLapseMetric a b N ha hb hN).h x i j
      else 0 := by
  let lm := ksLapseMetric a b N ha hb hN
  let lm1 := ksLapseMetric a b (fun _ => 1) ha hb contDiff_const
  have hx1 : x ∈ lm1.domain := ⟨zero_lt_one, hx.2.1, hx.2.2.1, hx.2.2.2⟩
  have hx_ks : x ∈ ksDomain a b := ⟨hx.2.1, hx.2.2.1, hx.2.2.2⟩
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hb0 : b (x 0) ≠ 0 := hx.2.2.1
  have hslice_eq : lm.sliceMetric (x 0) = lm1.sliceMetric (x 0) := by
    refine ks_metricField_eq ?_ ?_
    · ext z
      simp only [LapseMetric.sliceMetric, lm, lm1, ksLapseMetric, ksLapseDiag, ksLapseDomain,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, h2⟩ => ⟨zero_lt_one, h2⟩, fun ⟨_, h2⟩ => ⟨hx.1, h2⟩⟩
    · funext z p q
      exact ksLapseMetric_h_eq N (fun _ => 1) hN contDiff_const (Fin.cons (x 0) z) p q
  have hspatial_ricci : ∀ (M : ℝ → ℝ) (hM : ContDiff ℝ 2 M)
      (hMx : x ∈ (ksLapseMetric a b M ha hb hM).domain),
      (ksLapseMetric a b M ha hb hM).toMetricField.ricci i.succ j.succ x =
        (ksLapseMetric a b M ha hb hM).toMetricField.riemann 0 i.succ 0 j.succ x +
        ((ksLapseMetric a b M ha hb hM).sliceMetric (x 0)).ricci i j (Fin.tail x) +
        ((ksLapseMetric a b M ha hb hM).meanCurv x - ksLapseRate a b M j (x 0)) *
          ksLapseRate a b M i (x 0) * (ksLapseMetric a b M ha hb hM).h x i j := by
    intro M hM hMx
    unfold MetricField.ricci
    rw [Fin.sum_univ_succ]
    have hsum :
        ∑ p : Fin 3, (ksLapseMetric a b M ha hb hM).toMetricField.riemann
            p.succ i.succ p.succ j.succ x =
          (∑ p : Fin 3, ((ksLapseMetric a b M ha hb hM).sliceMetric (x 0)).riemann
            p i p j (Fin.tail x)) +
          ((ksLapseMetric a b M ha hb hM).meanCurv x - ksLapseRate a b M j (x 0)) *
            ksLapseRate a b M i (x 0) * (ksLapseMetric a b M ha hb hM).h x i j := by
      have hterm : ∀ p : Fin 3,
          (ksLapseMetric a b M ha hb hM).toMetricField.riemann p.succ i.succ p.succ j.succ x =
            ((ksLapseMetric a b M ha hb hM).sliceMetric (x 0)).riemann p i p j (Fin.tail x) +
            (-1) * ((if p = j then ksLapseRate a b M p (x 0) else 0) *
                (ksLapseRate a b M i (x 0) * (ksLapseMetric a b M ha hb hM).h x i p) -
              ksLapseRate a b M p (x 0) *
                (ksLapseRate a b M i (x 0) * (ksLapseMetric a b M ha hb hM).h x i j)) := by
        intro p
        rw [(ksLapseMetric a b M ha hb hM).gauss_equation_riemann hMx
              (ksLapseMetric_isSmooth (ha := ha) (hb := hb) (hN := hM)) p i p j,
            ksLapseMetric_extCurvMixed hMx p j, ksLapseMetric_extCurv hMx i p,
            ksLapseMetric_extCurvMixed hMx p p, ksLapseMetric_extCurv hMx i j]
        simp only [↓reduceIte]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      have hK_sum : ∑ p : Fin 3, ksLapseRate a b M p (x 0) =
          (ksLapseMetric a b M ha hb hM).meanCurv x := by
        unfold LapseMetric.meanCurv
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [ksLapseMetric_extCurvMixed hMx p p]
        simp
      calc
        ∑ p : Fin 3, (-1 : ℝ) * ((if p = j then ksLapseRate a b M p (x 0) else 0) *
            (ksLapseRate a b M i (x 0) * (ksLapseMetric a b M ha hb hM).h x i p) -
          ksLapseRate a b M p (x 0) *
            (ksLapseRate a b M i (x 0) * (ksLapseMetric a b M ha hb hM).h x i j))
          = (∑ p : Fin 3, ksLapseRate a b M p (x 0)) *
              (ksLapseRate a b M i (x 0) * (ksLapseMetric a b M ha hb hM).h x i j) -
            (∑ p : Fin 3, if p = j then
              ksLapseRate a b M p (x 0) *
                (ksLapseRate a b M i (x 0) * (ksLapseMetric a b M ha hb hM).h x i p)
              else 0) := by
            simp_rw [mul_sub, neg_one_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
              ite_mul, zero_mul, Finset.sum_mul]
            ring
        _ = (ksLapseMetric a b M ha hb hM).meanCurv x *
              (ksLapseRate a b M i (x 0) * (ksLapseMetric a b M ha hb hM).h x i j) -
            ksLapseRate a b M j (x 0) *
              (ksLapseRate a b M i (x 0) * (ksLapseMetric a b M ha hb hM).h x i j) := by
            rw [hK_sum]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        _ = _ := by ring
    rw [hsum]
    ring
  have hR_lm := hspatial_ricci N hN hx
  have hR_lm1 := hspatial_ricci (fun _ => 1) contDiff_const hx1
  have hh_eq : lm1.h x i j = lm.h x i j :=
    ksLapseMetric_h_eq (fun _ => 1) N contDiff_const hN x i j
  have hR_diff : lm.toMetricField.ricci i.succ j.succ x -
      lm1.toMetricField.ricci i.succ j.succ x =
      (lm.toMetricField.riemann 0 i.succ 0 j.succ x -
        lm1.toMetricField.riemann 0 i.succ 0 j.succ x) +
      ((lm.meanCurv x - ksLapseRate a b N j (x 0)) * ksLapseRate a b N i (x 0) -
       (lm1.meanCurv x - ksLapseRate a b (fun _ => 1) j (x 0)) *
         ksLapseRate a b (fun _ => 1) i (x 0)) * lm.h x i j := by
    rw [hR_lm, hR_lm1, hslice_eq, hh_eq]
    ring
  rw [ksLapse_riemann_0i0j hx i j, ksLapse_riemann_0i0j hx1 i j, hh_eq] at hR_diff
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hlm1_ricci : lm1.toMetricField.ricci i.succ i.succ x =
        (if i = 0 then
          iteratedDeriv 2 a (x 0) / a (x 0) +
            2 * deriv a (x 0) * deriv b (x 0) / (a (x 0) * b (x 0))
         else
          iteratedDeriv 2 b (x 0) / b (x 0) +
            deriv a (x 0) * deriv b (x 0) / (a (x 0) * b (x 0)) +
            deriv b (x 0) ^ 2 / b (x 0) ^ 2 +
            1 / b (x 0) ^ 2) * lm.h x i i := by
      clear hR_diff hR_lm hR_lm1 hspatial_ricci hslice_eq hh_eq
      rw [show lm1.toMetricField = kantowskiSachs a b ha hb from ksLapseMetric_unit_toMetricField]
      have hiter_a : deriv (deriv a) (x 0) = iteratedDeriv 2 a (x 0) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hiter_b : deriv (deriv b) (x 0) = iteratedDeriv 2 b (x 0) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      fin_cases i
      · change (kantowskiSachs a b ha hb).ricci 1 1 x =
          (if (0 : Fin 3) = 0 then
            iteratedDeriv 2 a (x 0) / a (x 0) +
              2 * deriv a (x 0) * deriv b (x 0) / (a (x 0) * b (x 0))
           else _) * lm.h x 0 0
        rw [ks_ricci_1_1 hx_ks, hiter_a, ksLapseMetric_h_apply]
        simp only [↓reduceIte, ksLapseDiag, show (0 : Fin 3).succ = 1 from rfl]
        field_simp [ha0, hb0]
      · change (kantowskiSachs a b ha hb).ricci 2 2 x =
          (if (1 : Fin 3) = 0 then _
           else
            iteratedDeriv 2 b (x 0) / b (x 0) +
              deriv a (x 0) * deriv b (x 0) / (a (x 0) * b (x 0)) +
              deriv b (x 0) ^ 2 / b (x 0) ^ 2 +
              1 / b (x 0) ^ 2) * lm.h x 1 1
        rw [ks_ricci_2_2 hx_ks, hiter_b, ksLapseMetric_h_apply]
        simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, ksLapseDiag,
          show (1 : Fin 3).succ = 2 from rfl]
        field_simp [ha0, hb0]
        ring
      · change (kantowskiSachs a b ha hb).ricci 3 3 x =
          (if (2 : Fin 3) = 0 then _
           else
            iteratedDeriv 2 b (x 0) / b (x 0) +
              deriv a (x 0) * deriv b (x 0) / (a (x 0) * b (x 0)) +
              deriv b (x 0) ^ 2 / b (x 0) ^ 2 +
              1 / b (x 0) ^ 2) * lm.h x 2 2
        rw [ks_ricci_3_3 hx_ks, hiter_b, ksLapseMetric_h_apply]
        simp only [↓reduceIte, show (2 : Fin 3) ≠ 0 by decide, ksLapseDiag,
          show (2 : Fin 3).succ = 3 from rfl]
        field_simp [ha0, hb0]
        ring
    rw [hlm1_ricci, ksLapseMetric_meanCurv hx, ksLapseMetric_meanCurv hx1] at hR_diff
    simp only [deriv_const', one_pow, mul_one, div_one, mul_zero, zero_div, sub_zero]
      at hR_diff
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, ksLapseRate, one_mul] at hR_diff ⊢
      have hcoeff :
          (iteratedDeriv 2 a (x 0) / (a (x 0) * N (x 0) ^ 2) -
            deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3)) -
          iteratedDeriv 2 a (x 0) / a (x 0) +
          (((deriv a (x 0) / a (x 0) + 2 * deriv b (x 0) / b (x 0)) / N (x 0) -
              deriv a (x 0) / (N (x 0) * a (x 0))) * (deriv a (x 0) / (N (x 0) * a (x 0))) -
           (deriv a (x 0) / a (x 0) + 2 * deriv b (x 0) / b (x 0) -
              deriv a (x 0) / a (x 0)) * (deriv a (x 0) / a (x 0))) +
          (iteratedDeriv 2 a (x 0) / a (x 0) +
            2 * deriv a (x 0) * deriv b (x 0) / (a (x 0) * b (x 0))) =
          iteratedDeriv 2 a (x 0) / (a (x 0) * N (x 0) ^ 2) -
            deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3) +
            2 * deriv a (x 0) * deriv b (x 0) / (a (x 0) * b (x 0) * N (x 0) ^ 2) := by
        field_simp [hN0, ha0, hb0]
        ring
      have halg := congrArg (fun z => z * lm.h x 0 0) hcoeff
      linarith
    · simp only [hi0, ↓reduceIte, ksLapseRate, one_mul] at hR_diff ⊢
      have hcoeff :
          (iteratedDeriv 2 b (x 0) / (b (x 0) * N (x 0) ^ 2) -
            deriv b (x 0) * deriv N (x 0) / (b (x 0) * N (x 0) ^ 3)) -
          iteratedDeriv 2 b (x 0) / b (x 0) +
          (((deriv a (x 0) / a (x 0) + 2 * deriv b (x 0) / b (x 0)) / N (x 0) -
              deriv b (x 0) / (N (x 0) * b (x 0))) * (deriv b (x 0) / (N (x 0) * b (x 0))) -
           (deriv a (x 0) / a (x 0) + 2 * deriv b (x 0) / b (x 0) -
              deriv b (x 0) / b (x 0)) * (deriv b (x 0) / b (x 0))) +
          (iteratedDeriv 2 b (x 0) / b (x 0) +
            deriv a (x 0) * deriv b (x 0) / (a (x 0) * b (x 0)) +
            deriv b (x 0) ^ 2 / b (x 0) ^ 2 +
            1 / b (x 0) ^ 2) =
          iteratedDeriv 2 b (x 0) / (b (x 0) * N (x 0) ^ 2) -
            deriv b (x 0) * deriv N (x 0) / (b (x 0) * N (x 0) ^ 3) +
            deriv a (x 0) * deriv b (x 0) / (a (x 0) * b (x 0) * N (x 0) ^ 2) +
            deriv b (x 0) ^ 2 / (b (x 0) ^ 2 * N (x 0) ^ 2) +
            1 / b (x 0) ^ 2 := by
        field_simp [hN0, ha0, hb0]
        ring
      have halg := congrArg (fun z => z * lm.h x i i) hcoeff
      linarith
  · simp only [hij, ↓reduceIte]
    have hlm1_zero : lm1.toMetricField.ricci i.succ j.succ x = 0 := by
      rw [show lm1.toMetricField = kantowskiSachs a b ha hb from ksLapseMetric_unit_toMetricField]
      exact ks_ricci_offDiag hx_ks (fun h => hij (Fin.succ_injective _ h))
    have hh0 : lm.h x i j = 0 := ksLapseMetric_h_offDiag x hij
    rw [hlm1_zero, hh0] at hR_diff
    linarith

/-- The `11` Einstein tensor component of 4D Kantowski–Sachs spacetime with lapse `N(t)`. -/
theorem ksLapse_einstein_11 {x : Fin 4 → ℝ}
    (hx : x ∈ (ksLapseMetric a b N ha hb hN).domain) :
    (ksLapseMetric a b N ha hb hN).toMetricField.einstein 1 1 x =
      -(2 * iteratedDeriv 2 b (x 0) / (N (x 0) ^ 2 * b (x 0)) -
        2 * deriv b (x 0) * deriv N (x 0) / (N (x 0) ^ 3 * b (x 0)) +
        deriv b (x 0) ^ 2 / (N (x 0) ^ 2 * b (x 0) ^ 2) +
        1 / b (x 0) ^ 2) * a (x 0) ^ 2 := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hb0 : b (x 0) ≠ 0 := hx.2.2.1
  unfold MetricField.einstein
  change (ksLapseMetric a b N ha hb hN).toMetricField.ricci (0 : Fin 3).succ (0 : Fin 3).succ x -
      1 / 2 * (ksLapseMetric a b N ha hb hN).toMetricField.scalarCurvature x *
        (ksLapseMetric a b N ha hb hN).toMetricField.val x (0 : Fin 3).succ (0 : Fin 3).succ = _
  rw [ksLapse_ricci_ij hx 0 0, ksLapse_scalarCurvature hx, LapseMetric.toMetricField_val_ij,
      ksLapseMetric_h_apply,
      show deriv (deriv a) (x 0) = iteratedDeriv 2 a (x 0) by
        rw [iteratedDeriv_succ, iteratedDeriv_one],
      show deriv (deriv b) (x 0) = iteratedDeriv 2 b (x 0) by
        rw [iteratedDeriv_succ, iteratedDeriv_one]]
  simp only [↓reduceIte, ksLapseDiag, show (0 : Fin 3).succ = 1 from rfl]
  field_simp [hN0, ha0, hb0]
  ring

/-- The `22` Einstein tensor component of 4D Kantowski–Sachs spacetime with lapse `N(t)`. -/
theorem ksLapse_einstein_22 {x : Fin 4 → ℝ}
    (hx : x ∈ (ksLapseMetric a b N ha hb hN).domain) :
    (ksLapseMetric a b N ha hb hN).toMetricField.einstein 2 2 x =
      -(iteratedDeriv 2 a (x 0) / (N (x 0) ^ 2 * a (x 0)) +
        iteratedDeriv 2 b (x 0) / (N (x 0) ^ 2 * b (x 0)) -
        (deriv a (x 0) / a (x 0) + deriv b (x 0) / b (x 0)) * deriv N (x 0) / N (x 0) ^ 3 +
        deriv a (x 0) * deriv b (x 0) / (N (x 0) ^ 2 * a (x 0) * b (x 0))) * b (x 0) ^ 2 := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hb0 : b (x 0) ≠ 0 := hx.2.2.1
  unfold MetricField.einstein
  change (ksLapseMetric a b N ha hb hN).toMetricField.ricci (1 : Fin 3).succ (1 : Fin 3).succ x -
      1 / 2 * (ksLapseMetric a b N ha hb hN).toMetricField.scalarCurvature x *
        (ksLapseMetric a b N ha hb hN).toMetricField.val x (1 : Fin 3).succ (1 : Fin 3).succ = _
  rw [ksLapse_ricci_ij hx 1 1, ksLapse_scalarCurvature hx, LapseMetric.toMetricField_val_ij,
      ksLapseMetric_h_apply,
      show deriv (deriv a) (x 0) = iteratedDeriv 2 a (x 0) by
        rw [iteratedDeriv_succ, iteratedDeriv_one],
      show deriv (deriv b) (x 0) = iteratedDeriv 2 b (x 0) by
        rw [iteratedDeriv_succ, iteratedDeriv_one]]
  simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, ksLapseDiag,
    show (1 : Fin 3).succ = 2 from rfl]
  field_simp [hN0, ha0, hb0]
  ring

/-- The `33` Einstein tensor component of 4D Kantowski–Sachs spacetime with lapse `N(t)`:
`G_{33} = G_{22} sin² θ`. -/
theorem ksLapse_einstein_33 {x : Fin 4 → ℝ}
    (hx : x ∈ (ksLapseMetric a b N ha hb hN).domain) :
    (ksLapseMetric a b N ha hb hN).toMetricField.einstein 3 3 x =
      (ksLapseMetric a b N ha hb hN).toMetricField.einstein 2 2 x * Real.sin (x 2) ^ 2 := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hb0 : b (x 0) ≠ 0 := hx.2.2.1
  rw [ksLapse_einstein_22 hx]
  unfold MetricField.einstein
  change (ksLapseMetric a b N ha hb hN).toMetricField.ricci (2 : Fin 3).succ (2 : Fin 3).succ x -
      1 / 2 * (ksLapseMetric a b N ha hb hN).toMetricField.scalarCurvature x *
        (ksLapseMetric a b N ha hb hN).toMetricField.val x (2 : Fin 3).succ (2 : Fin 3).succ = _
  rw [ksLapse_ricci_ij hx 2 2, ksLapse_scalarCurvature hx, LapseMetric.toMetricField_val_ij,
      ksLapseMetric_h_apply,
      show deriv (deriv a) (x 0) = iteratedDeriv 2 a (x 0) by
        rw [iteratedDeriv_succ, iteratedDeriv_one],
      show deriv (deriv b) (x 0) = iteratedDeriv 2 b (x 0) by
        rw [iteratedDeriv_succ, iteratedDeriv_one]]
  simp only [↓reduceIte, show (2 : Fin 3) ≠ 0 by decide, ksLapseDiag,
    show (2 : Fin 3).succ = 3 from rfl]
  field_simp [hN0, ha0, hb0]
  ring

/-- Off-diagonal Einstein tensor components of 4D Kantowski–Sachs spacetime with lapse `N(t)`
vanish: `G_{μν} = 0` for `μ ≠ ν`. -/
theorem ksLapse_einstein_offdiag {x : Fin 4 → ℝ}
    (hx : x ∈ (ksLapseMetric a b N ha hb hN).domain) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (ksLapseMetric a b N ha hb hN).toMetricField.einstein μ ν x = 0 := by
  let lm := ksLapseMetric a b N ha hb hN
  have hg2 : lm.toMetricField.IsSmooth 2 := ksLapseMetric_isSmooth (ha := ha) (hb := hb) (hN := hN)
  have h0i : ∀ i : Fin 3, lm.toMetricField.einstein 0 i.succ x = 0 := by
    intro i
    rw [lm.momentum_constraint hx hg2 i]
    have hpdK : partialDeriv i.succ lm.meanCurv x = 0 := by
      rw [partialDeriv_congr_on i.succ lm.isOpen_domain hx
        (fun y hy => ksLapseMetric_meanCurv hy)]
      have hdiff : DifferentiableAt ℝ
          (fun t => (deriv a t / a t + 2 * deriv b t / b t) / N t) (x 0) :=
        (((ks_diffAt_deriv_cd2 ha (x 0)).div (ks_diffAt_cd2 ha (x 0)) hx.2.1).add
          (((ks_diffAt_deriv_cd2 hb (x 0)).const_mul 2).div (ks_diffAt_cd2 hb (x 0)) hx.2.2.1)).div
          (ks_diffAt_cd2 hN (x 0)) (ne_of_gt hx.1)
      have hne : (0 : Fin 4) ≠ i.succ := (Fin.succ_ne_zero i).symm
      simpa [hne] using partialDeriv_comp_coord (n := 4)
        (φ := fun t => (deriv a t / a t + 2 * deriv b t / b t) / N t) i.succ 0 hdiff
    have hdivK : (lm.sliceMetric (x 0)).divTensor02
        (fun y p q => lm.extCurv p q (Fin.cons (x 0) y)) i (Fin.tail x) = 0 := by
      have hx_slice : Fin.tail x ∈ (lm.sliceMetric (x 0)).domain := lm.mem_sliceMetric_domain hx
      have hslice_sm : (lm.sliceMetric (x 0)).IsSmooth 1 :=
        lm.sliceMetric_isSmooth (fun p q => (hg2 p q).of_le (by norm_num)) (x 0)
      -- Split `K_{pq} = λ₁ h_{pq} + (λ₀ - λ₁) a(t)² δ_{p0} δ_{q0}` on the slice
      let c₁ : ℝ := deriv b (x 0) / (N (x 0) * b (x 0))
      let c₀ : ℝ := (deriv a (x 0) / (N (x 0) * a (x 0)) - c₁) * a (x 0) ^ 2
      have hchr0 : ∀ q r : Fin 3, (lm.sliceMetric (x 0)).christoffel 0 q r (Fin.tail x) = 0 := by
        intro q r
        unfold MetricField.christoffel
        have hinv0 : ∀ l : Fin 3, (lm.sliceMetric (x 0)).inv (Fin.tail x) 0 l =
            if l = 0 then (a (x 0) ^ 2)⁻¹ else 0 := by
          intro l
          change lm.hInv (Fin.cons (x 0) (Fin.tail x)) 0 l = _
          rw [Fin.cons_self_tail]
          have hd_ne : ∀ k : Fin 3, (ksLapseDiag a b N ha hb hN).diag k.succ x ≠ 0 :=
            fun k => (ksLapseDiag a b N ha hb hN).diag_ne_zero x hx k.succ
          change (Matrix.diagonal
            (fun k : Fin 3 => (ksLapseDiag a b N ha hb hN).diag k.succ x))⁻¹ 0 l = _
          rw [ks_diagonal_hInv_apply
            (fun k : Fin 3 => (ksLapseDiag a b N ha hb hN).diag k.succ x) hd_ne 0 l]
          by_cases hl : l = 0
          · subst hl; simp [ksLapseDiag, show (0 : Fin 3).succ = 1 from rfl]
          · simp [hl, Ne.symm hl]
        simp only [hinv0, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hval0 : ∀ s : Fin 3,
            (fun y : Fin 3 → ℝ => (lm.sliceMetric (x 0)).val y s 0) =
              fun _ => if s = 0 then a (x 0) ^ 2 else 0 := by
          intro s; ext y
          change lm.h (Fin.cons (x 0) y) s 0 = _
          rw [ksLapseMetric_h_apply]
          by_cases hs : s = 0
          · subst hs; simp [ksLapseDiag, show (0 : Fin 3).succ = 1 from rfl]
          · simp [hs]
        have hpd_qr : partialDeriv 0 (fun y : Fin 3 → ℝ => (lm.sliceMetric (x 0)).val y q r)
            (Fin.tail x) = 0 := by
          by_cases hqr : q = r
          · subst hqr
            fin_cases q
            · change partialDeriv 0 (fun y : Fin 3 → ℝ => (lm.sliceMetric (x 0)).val y 0 0)
                (Fin.tail x) = 0
              have hc : (fun y : Fin 3 → ℝ => (lm.sliceMetric (x 0)).val y 0 0) =
                  fun _ => a (x 0) ^ 2 := by
                ext y; change lm.h (Fin.cons (x 0) y) 0 0 = _; rfl
              rw [hc]; exact partialDeriv_const 0 _ _
            · change partialDeriv 0 (fun y : Fin 3 → ℝ => (lm.sliceMetric (x 0)).val y 1 1)
                (Fin.tail x) = 0
              have hc : (fun y : Fin 3 → ℝ => (lm.sliceMetric (x 0)).val y 1 1) =
                  fun _ => b (x 0) ^ 2 := by
                ext y; change lm.h (Fin.cons (x 0) y) 1 1 = _; rfl
              rw [hc]; exact partialDeriv_const 0 _ _
            · change partialDeriv 0 (fun y : Fin 3 → ℝ => (lm.sliceMetric (x 0)).val y 2 2)
                (Fin.tail x) = 0
              have hc : (fun y : Fin 3 → ℝ => (lm.sliceMetric (x 0)).val y 2 2) =
                  fun y => b (x 0) ^ 2 * Real.sin (y 1) ^ 2 := by
                ext y; change lm.h (Fin.cons (x 0) y) 2 2 = _; rfl
              rw [hc]
              have hd : DifferentiableAt ℝ (fun θ => b (x 0) ^ 2 * Real.sin θ ^ 2)
                  ((Fin.tail x) 1) :=
                (Real.differentiableAt_sin.pow 2).const_mul _
              simpa using partialDeriv_comp_coord (n := 3)
                (φ := fun θ => b (x 0) ^ 2 * Real.sin θ ^ 2) 0 1 hd
          · have hc : (fun y : Fin 3 → ℝ => (lm.sliceMetric (x 0)).val y q r) = fun _ => 0 := by
              ext y; change lm.h (Fin.cons (x 0) y) q r = _; exact ksLapseMetric_h_offDiag _ hqr
            rw [hc]; exact partialDeriv_const 0 0 _
        unfold MetricField.christoffelLower
        rw [hval0 r, hval0 q, partialDeriv_const, partialDeriv_const, hpd_qr]
        ring
      have hcov : ∀ q p : Fin 3, (lm.sliceMetric (x 0)).covDerivTensor02
          (fun y u v => lm.extCurv u v (Fin.cons (x 0) y)) q p i (Fin.tail x) = 0 := by
        intro q p
        have hcongr : ∀ y ∈ (lm.sliceMetric (x 0)).domain, ∀ u v : Fin 3,
            lm.extCurv u v (Fin.cons (x 0) y) =
              c₁ * (lm.sliceMetric (x 0)).val y u v +
              (if u = 0 ∧ v = 0 then c₀ else 0) := by
          intro y hy u v
          have hy' : Fin.cons (x 0) y ∈ lm.domain := hy
          rw [ksLapseMetric_extCurv hy' u v]
          change ksLapseRate a b N u (x 0) * (lm.sliceMetric (x 0)).val y u v = _
          by_cases hu : u = 0
          · subst hu
            by_cases hv : v = 0
            · subst hv
              have hv00 : (lm.sliceMetric (x 0)).val y 0 0 = a (x 0) ^ 2 := by
                change lm.h (Fin.cons (x 0) y) 0 0 = _; rfl
              simp only [ksLapseRate, ↓reduceIte, and_self, hv00, c₀]
              ring
            · have hv0 : (lm.sliceMetric (x 0)).val y 0 v = 0 := by
                change lm.h (Fin.cons (x 0) y) 0 v = _
                exact ksLapseMetric_h_offDiag _ (Ne.symm hv)
              simp [hv, hv0]
          · simp [ksLapseRate, hu, c₁]
        have hsmul := (lm.sliceMetric (x 0)).covDerivTensor02_smul_metric hx_slice hslice_sm
          (differentiableAt_const c₁) q p i
        rw [partialDeriv_const, zero_mul] at hsmul
        unfold MetricField.covDerivTensor02 at hsmul ⊢
        rw [partialDeriv_congr_on q (lm.sliceMetric (x 0)).isOpen_domain hx_slice
          (fun y hy => hcongr y hy p i)]
        have hdiff1 : DifferentiableAt ℝ (fun y => c₁ * (lm.sliceMetric (x 0)).val y p i)
            (Fin.tail x) :=
          ((lm.sliceMetric (x 0)).differentiableAt_val hx_slice le_rfl hslice_sm p i).const_mul c₁
        rw [partialDeriv_add q hdiff1 (differentiableAt_const _), partialDeriv_const, add_zero]
        simp_rw [hcongr (Fin.tail x) hx_slice, mul_add, Finset.sum_add_distrib]
        have hrest1 : ∑ σ : Fin 3, (lm.sliceMetric (x 0)).christoffel σ q p (Fin.tail x) *
            (if σ = 0 ∧ i = 0 then c₀ else 0) = 0 := by
          refine Finset.sum_eq_zero fun σ _ => ?_
          by_cases hσ : σ = 0
          · subst hσ; rw [hchr0 q p, zero_mul]
          · simp [hσ]
        have hrest2 : ∑ σ : Fin 3, (lm.sliceMetric (x 0)).christoffel σ q i (Fin.tail x) *
            (if p = 0 ∧ σ = 0 then c₀ else 0) = 0 := by
          refine Finset.sum_eq_zero fun σ _ => ?_
          by_cases hσ : σ = 0
          · subst hσ; rw [hchr0 q i, zero_mul]
          · simp [hσ]
        rw [hrest1, hrest2]
        linarith
      unfold MetricField.divTensor02
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
      rw [hcov q p, mul_zero]
    rw [hdivK, hpdK, sub_self, mul_zero]
  cases μ using Fin.cases with
  | zero =>
    cases ν using Fin.cases with
    | zero => exact absurd rfl hμν
    | succ j => exact h0i j
  | succ i =>
    cases ν using Fin.cases with
    | zero =>
      rw [lm.toMetricField.einstein_symm hx hg2 i.succ 0]
      exact h0i i
    | succ j =>
      have hij : i ≠ j := fun h => hμν (congrArg Fin.succ h)
      unfold MetricField.einstein
      rw [ksLapse_ricci_ij hx i j]
      simp only [hij, ↓reduceIte, LapseMetric.toMetricField_val_ij]
      rw [ksLapseMetric_h_offDiag x hij]
      ring

end KSLapseEinstein

/-! ### 2. Perfect-fluid and dust Einstein equations with `Λ` -/

section KSMatterEquations

variable {a b N : ℝ → ℝ} {ha : ContDiff ℝ 2 a} {hb : ContDiff ℝ 2 b} {hN : ContDiff ℝ 2 N}

/-- Einstein field equations for 4D Kantowski–Sachs spacetime with general lapse `N(t)`,
cosmological constant `Λ`, coupling `κ²`, and a comoving perfect fluid `(ρ(t), p(t))`. -/
theorem ksLapse_fluid_iff {x : Fin 4 → ℝ}
    (hx : x ∈ (ksLapseMetric a b N ha hb hN).domain)
    (ρ p : ℝ → ℝ) (Λ κ : ℝ) :
    (∀ μ ν : Fin 4,
      (ksLapseMetric a b N ha hb hN).toMetricField.einstein μ ν x +
        Λ * (ksLapseMetric a b N ha hb hN).toMetricField.val x μ ν =
      κ ^ 2 * (ksLapseMetric a b N ha hb hN).toMetricField.perfectFluidStress
        (fun y => ρ (y 0)) (fun y => p (y 0))
        (ksLapseMetric a b N ha hb hN).comovingUnit μ ν x) ↔
    (2 * deriv a (x 0) * deriv b (x 0) / (N (x 0) ^ 2 * a (x 0) * b (x 0)) +
        deriv b (x 0) ^ 2 / (N (x 0) ^ 2 * b (x 0) ^ 2) +
        1 / b (x 0) ^ 2 = κ ^ 2 * ρ (x 0) + Λ) ∧
    (-(2 * iteratedDeriv 2 b (x 0) / (N (x 0) ^ 2 * b (x 0)) -
        2 * deriv b (x 0) * deriv N (x 0) / (N (x 0) ^ 3 * b (x 0)) +
        deriv b (x 0) ^ 2 / (N (x 0) ^ 2 * b (x 0) ^ 2) +
        1 / b (x 0) ^ 2) = κ ^ 2 * p (x 0) - Λ) ∧
    (-(iteratedDeriv 2 a (x 0) / (N (x 0) ^ 2 * a (x 0)) +
        iteratedDeriv 2 b (x 0) / (N (x 0) ^ 2 * b (x 0)) -
        (deriv a (x 0) / a (x 0) + deriv b (x 0) / b (x 0)) * deriv N (x 0) / N (x 0) ^ 3 +
        deriv a (x 0) * deriv b (x 0) / (N (x 0) ^ 2 * a (x 0) * b (x 0))) =
        κ ^ 2 * p (x 0) - Λ) := by
  let lm := ksLapseMetric a b N ha hb hN
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have hN2 : N (x 0) ^ 2 ≠ 0 := pow_ne_zero 2 hN0
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have ha2 : a (x 0) ^ 2 ≠ 0 := pow_ne_zero 2 ha0
  have hb0 : b (x 0) ≠ 0 := hx.2.2.1
  have hb2 : b (x 0) ^ 2 ≠ 0 := pow_ne_zero 2 hb0
  have hval11 : lm.toMetricField.val x 1 1 = a (x 0) ^ 2 := by
    rw [ksLapseMetric_toMetricField]; rfl
  have hval22 : lm.toMetricField.val x 2 2 = b (x 0) ^ 2 := by
    rw [ksLapseMetric_toMetricField]; rfl
  have hval33 : lm.toMetricField.val x 3 3 = b (x 0) ^ 2 * Real.sin (x 2) ^ 2 := by
    rw [ksLapseMetric_toMetricField]; rfl
  have hT11 : lm.toMetricField.perfectFluidStress (fun y => ρ (y 0)) (fun y => p (y 0))
      lm.comovingUnit 1 1 x = p (x 0) * a (x 0) ^ 2 := by
    change lm.toMetricField.perfectFluidStress (fun y => ρ (y 0)) (fun y => p (y 0))
        lm.comovingUnit (0 : Fin 3).succ (0 : Fin 3).succ x = _
    rw [lm.perfectFluidStress_comovingUnit_ij]; rfl
  have hT22 : lm.toMetricField.perfectFluidStress (fun y => ρ (y 0)) (fun y => p (y 0))
      lm.comovingUnit 2 2 x = p (x 0) * b (x 0) ^ 2 := by
    change lm.toMetricField.perfectFluidStress (fun y => ρ (y 0)) (fun y => p (y 0))
        lm.comovingUnit (1 : Fin 3).succ (1 : Fin 3).succ x = _
    rw [lm.perfectFluidStress_comovingUnit_ij]; rfl
  have hT33 : lm.toMetricField.perfectFluidStress (fun y => ρ (y 0)) (fun y => p (y 0))
      lm.comovingUnit 3 3 x = p (x 0) * (b (x 0) ^ 2 * Real.sin (x 2) ^ 2) := by
    change lm.toMetricField.perfectFluidStress (fun y => ρ (y 0)) (fun y => p (y 0))
        lm.comovingUnit (2 : Fin 3).succ (2 : Fin 3).succ x = _
    rw [lm.perfectFluidStress_comovingUnit_ij]; rfl
  constructor
  · intro hEFE
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hEFE 0 0
      rw [ksLapse_einstein_00 hx, LapseMetric.toMetricField_val_00,
          lm.perfectFluidStress_comovingUnit_00 hx] at h0
      change 2 * deriv a (x 0) * deriv b (x 0) / (a (x 0) * b (x 0)) +
          deriv b (x 0) ^ 2 / b (x 0) ^ 2 + N (x 0) ^ 2 / b (x 0) ^ 2 +
          Λ * (-1 * N (x 0) ^ 2) = κ ^ 2 * (ρ (x 0) * N (x 0) ^ 2) at h0
      have hmul :
          (2 * deriv a (x 0) * deriv b (x 0) / (N (x 0) ^ 2 * a (x 0) * b (x 0)) +
            deriv b (x 0) ^ 2 / (N (x 0) ^ 2 * b (x 0) ^ 2) + 1 / b (x 0) ^ 2) * N (x 0) ^ 2 =
          (κ ^ 2 * ρ (x 0) + Λ) * N (x 0) ^ 2 := by
        have hstep :
            (2 * deriv a (x 0) * deriv b (x 0) / (N (x 0) ^ 2 * a (x 0) * b (x 0)) +
              deriv b (x 0) ^ 2 / (N (x 0) ^ 2 * b (x 0) ^ 2) + 1 / b (x 0) ^ 2) * N (x 0) ^ 2 =
            2 * deriv a (x 0) * deriv b (x 0) / (a (x 0) * b (x 0)) +
              deriv b (x 0) ^ 2 / b (x 0) ^ 2 + N (x 0) ^ 2 / b (x 0) ^ 2 := by
          field_simp [hN0, ha0, hb0]
        linarith
      exact mul_right_cancel₀ hN2 hmul
    · have h1 := hEFE 1 1
      rw [ksLapse_einstein_11 hx, hval11, hT11] at h1
      exact mul_right_cancel₀ ha2 (by linarith)
    · have h2 := hEFE 2 2
      rw [ksLapse_einstein_22 hx, hval22, hT22] at h2
      exact mul_right_cancel₀ hb2 (by linarith)
  · rintro ⟨h0, h1, h2⟩ μ ν
    by_cases hμν : μ = ν
    · subst hμν
      match μ with
      | 0 =>
        rw [ksLapse_einstein_00 hx, LapseMetric.toMetricField_val_00,
            lm.perfectFluidStress_comovingUnit_00 hx]
        change 2 * deriv a (x 0) * deriv b (x 0) / (a (x 0) * b (x 0)) +
            deriv b (x 0) ^ 2 / b (x 0) ^ 2 + N (x 0) ^ 2 / b (x 0) ^ 2 +
            Λ * (-1 * N (x 0) ^ 2) = κ ^ 2 * (ρ (x 0) * N (x 0) ^ 2)
        have h0' := congrArg (fun z => z * N (x 0) ^ 2) h0
        have hstep :
            (2 * deriv a (x 0) * deriv b (x 0) / (N (x 0) ^ 2 * a (x 0) * b (x 0)) +
              deriv b (x 0) ^ 2 / (N (x 0) ^ 2 * b (x 0) ^ 2) + 1 / b (x 0) ^ 2) * N (x 0) ^ 2 =
            2 * deriv a (x 0) * deriv b (x 0) / (a (x 0) * b (x 0)) +
              deriv b (x 0) ^ 2 / b (x 0) ^ 2 + N (x 0) ^ 2 / b (x 0) ^ 2 := by
          field_simp [hN0, ha0, hb0]
        linarith
      | 1 =>
        rw [ksLapse_einstein_11 hx, hval11, hT11]
        have h1' := congrArg (fun z => z * a (x 0) ^ 2) h1
        linarith
      | 2 =>
        rw [ksLapse_einstein_22 hx, hval22, hT22]
        have h2' := congrArg (fun z => z * b (x 0) ^ 2) h2
        linarith
      | 3 =>
        rw [ksLapse_einstein_33 hx, ksLapse_einstein_22 hx, hval33, hT33]
        have h2' := congrArg (fun z => z * (b (x 0) ^ 2 * Real.sin (x 2) ^ 2)) h2
        linarith
    · rw [ksLapse_einstein_offdiag hx hμν]
      have hg0 : lm.toMetricField.val x μ ν = 0 := by
        rw [ksLapseMetric_toMetricField]
        exact (ksLapseDiag a b N ha hb hN).toMetricField_val_offDiag x hμν
      have hT0 : lm.toMetricField.perfectFluidStress (fun y => ρ (y 0)) (fun y => p (y 0))
          lm.comovingUnit μ ν x = 0 := by
        cases μ using Fin.cases with
        | zero =>
          cases ν using Fin.cases with
          | zero => exact absurd rfl hμν
          | succ j => exact lm.perfectFluidStress_comovingUnit_0i x _ _ j
        | succ i =>
          cases ν using Fin.cases with
          | zero => exact lm.perfectFluidStress_comovingUnit_i0 x _ _ i
          | succ j =>
            have hij : i ≠ j := fun h => hμν (congrArg Fin.succ h)
            rw [lm.perfectFluidStress_comovingUnit_ij x _ _ i j,
                ksLapseMetric_h_offDiag x hij, mul_zero]
      rw [hg0, hT0]
      ring

/-- Dust (`p = 0`) Einstein field equations for 4D Kantowski–Sachs spacetime with general
lapse `N(t)`, cosmological constant `Λ`, and coupling `κ²`. -/
theorem ksLapse_dust_iff {x : Fin 4 → ℝ}
    (hx : x ∈ (ksLapseMetric a b N ha hb hN).domain)
    (ρ : ℝ → ℝ) (Λ κ : ℝ) :
    (∀ μ ν : Fin 4,
      (ksLapseMetric a b N ha hb hN).toMetricField.einstein μ ν x +
        Λ * (ksLapseMetric a b N ha hb hN).toMetricField.val x μ ν =
      κ ^ 2 * (ksLapseMetric a b N ha hb hN).toMetricField.perfectFluidStress
        (fun y => ρ (y 0)) (fun _ => 0)
        (ksLapseMetric a b N ha hb hN).comovingUnit μ ν x) ↔
    (2 * deriv a (x 0) * deriv b (x 0) / (N (x 0) ^ 2 * a (x 0) * b (x 0)) +
        deriv b (x 0) ^ 2 / (N (x 0) ^ 2 * b (x 0) ^ 2) +
        1 / b (x 0) ^ 2 = κ ^ 2 * ρ (x 0) + Λ) ∧
    (-(2 * iteratedDeriv 2 b (x 0) / (N (x 0) ^ 2 * b (x 0)) -
        2 * deriv b (x 0) * deriv N (x 0) / (N (x 0) ^ 3 * b (x 0)) +
        deriv b (x 0) ^ 2 / (N (x 0) ^ 2 * b (x 0) ^ 2) +
        1 / b (x 0) ^ 2) + Λ = 0) ∧
    (-(iteratedDeriv 2 a (x 0) / (N (x 0) ^ 2 * a (x 0)) +
        iteratedDeriv 2 b (x 0) / (N (x 0) ^ 2 * b (x 0)) -
        (deriv a (x 0) / a (x 0) + deriv b (x 0) / b (x 0)) * deriv N (x 0) / N (x 0) ^ 3 +
        deriv a (x 0) * deriv b (x 0) / (N (x 0) ^ 2 * a (x 0) * b (x 0))) + Λ = 0) := by
  rw [ksLapse_fluid_iff hx ρ (fun _ => 0) Λ κ]
  simp only [mul_zero, zero_sub, eq_neg_iff_add_eq_zero]

private lemma ks_comovingUnit_unit_eq :
    (ksLapseMetric a b (fun _ => 1) ha hb contDiff_const).comovingUnit =
      fun _ => Fin.cases (1 : ℝ) (fun _ => 0) := by
  funext x i
  unfold LapseMetric.comovingUnit
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.cases_zero]
    change 1 / (1 : ℝ) = 1
    norm_num
  | succ j => simp only [Fin.cases_succ]

/-- Einstein field equations for unit-lapse 4D Kantowski–Sachs spacetime with cosmological
constant `Λ`, coupling `κ²`, and a comoving perfect fluid `(ρ(t), p(t))`. -/
theorem ks_fluid_iff {x : Fin 4 → ℝ} (hx : x ∈ (kantowskiSachs a b ha hb).domain)
    (ρ p : ℝ → ℝ) (Λ κ : ℝ) :
    (∀ μ ν : Fin 4,
      (kantowskiSachs a b ha hb).einstein μ ν x + Λ * (kantowskiSachs a b ha hb).val x μ ν =
        κ ^ 2 * (kantowskiSachs a b ha hb).perfectFluidStress
          (fun y => ρ (y 0)) (fun y => p (y 0)) (fun _ => Fin.cases 1 (fun _ => 0)) μ ν x) ↔
    (2 * deriv a (x 0) * deriv b (x 0) / (a (x 0) * b (x 0)) +
        (1 + deriv b (x 0) ^ 2) / b (x 0) ^ 2 = κ ^ 2 * ρ (x 0) + Λ) ∧
    (-(2 * iteratedDeriv 2 b (x 0) / b (x 0) +
        (1 + deriv b (x 0) ^ 2) / b (x 0) ^ 2) = κ ^ 2 * p (x 0) - Λ) ∧
    (-(iteratedDeriv 2 a (x 0) / a (x 0) + iteratedDeriv 2 b (x 0) / b (x 0) +
        deriv a (x 0) * deriv b (x 0) / (a (x 0) * b (x 0))) = κ ^ 2 * p (x 0) - Λ) := by
  have hx' : x ∈ (ksLapseMetric a b (fun _ => 1) ha hb contDiff_const).domain :=
    ⟨zero_lt_one, hx.1, hx.2.1, hx.2.2⟩
  have h := ksLapse_fluid_iff (ha := ha) (hb := hb) (hN := contDiff_const) hx' ρ p Λ κ
  rw [ksLapseMetric_unit_toMetricField, ks_comovingUnit_unit_eq] at h
  have hb0 : b (x 0) ≠ 0 := hx.2.1
  have hsplit : (1 + deriv b (x 0) ^ 2) / b (x 0) ^ 2 =
      deriv b (x 0) ^ 2 / b (x 0) ^ 2 + 1 / b (x 0) ^ 2 := by
    field_simp [hb0]
    ring
  rw [h]
  simp only [one_pow, one_mul, deriv_const', mul_zero, zero_div, sub_zero, hsplit, add_assoc]

/-- Dust (`p = 0`) Einstein field equations for unit-lapse 4D Kantowski–Sachs spacetime with
cosmological constant `Λ` and coupling `κ²`. -/
theorem ks_dust_iff {x : Fin 4 → ℝ} (hx : x ∈ (kantowskiSachs a b ha hb).domain)
    (ρ : ℝ → ℝ) (Λ κ : ℝ) :
    (∀ μ ν : Fin 4,
      (kantowskiSachs a b ha hb).einstein μ ν x + Λ * (kantowskiSachs a b ha hb).val x μ ν =
        κ ^ 2 * (kantowskiSachs a b ha hb).perfectFluidStress
          (fun y => ρ (y 0)) (fun _ => 0) (fun _ => Fin.cases 1 (fun _ => 0)) μ ν x) ↔
    (2 * deriv a (x 0) * deriv b (x 0) / (a (x 0) * b (x 0)) +
        (1 + deriv b (x 0) ^ 2) / b (x 0) ^ 2 = κ ^ 2 * ρ (x 0) + Λ) ∧
    (-(2 * iteratedDeriv 2 b (x 0) / b (x 0) +
        (1 + deriv b (x 0) ^ 2) / b (x 0) ^ 2) + Λ = 0) ∧
    (-(iteratedDeriv 2 a (x 0) / a (x 0) + iteratedDeriv 2 b (x 0) / b (x 0) +
        deriv a (x 0) * deriv b (x 0) / (a (x 0) * b (x 0))) + Λ = 0) := by
  rw [ks_fluid_iff hx ρ (fun _ => 0) Λ κ]
  simp only [mul_zero, zero_sub, eq_neg_iff_add_eq_zero]

end KSMatterEquations

/-! ### 3. Volume-curvature identities `V R = 2 V̈ - V Q + V · ³R` -/

section VolumeCurvatureIdentities

/-- Spatial volume scale factor `V(t) = a(t) b(t)²` for Kantowski–Sachs spacetime. -/
def ksVolume (a b : ℝ → ℝ) (t : ℝ) : ℝ :=
  a t * b t ^ 2

/-- Quadratic expansion/shear form `Q(t) = 2 (2 a' b' / (a b) + (b')² / b²)` for
Kantowski–Sachs spacetime. -/
noncomputable def ksShearQuad (a b : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * (2 * deriv a t * deriv b t / (a t * b t) + deriv b t ^ 2 / b t ^ 2)

/-- Spatial Ricci scalar `³R(t) = 2 / b(t)²` of the constant-time slices of Kantowski–Sachs
spacetime. -/
noncomputable def ksSpatialRicciScalar (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 / b t ^ 2

private lemma ksVolume_hasDerivAt {a b : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (t : ℝ) :
    HasDerivAt (ksVolume a b)
      (deriv a t * b t ^ 2 + 2 * a t * b t * deriv b t) t := by
  have hda := (ks_diffAt_cd2 ha t).hasDerivAt
  have hdb := (ks_diffAt_cd2 hb t).hasDerivAt
  unfold ksVolume
  convert hda.mul (hdb.pow 2) using 1
  simp only [Pi.pow_apply]
  ring

private lemma ksVolume_iteratedDeriv_two {a b : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (t : ℝ) :
    iteratedDeriv 2 (ksVolume a b) t =
      iteratedDeriv 2 a t * b t ^ 2 + 4 * deriv a t * b t * deriv b t +
        2 * a t * deriv b t ^ 2 + 2 * a t * b t * iteratedDeriv 2 b t := by
  have hV' : deriv (ksVolume a b) = fun s => deriv a s * b s ^ 2 + 2 * a s * b s * deriv b s :=
    funext fun s => (ksVolume_hasDerivAt ha hb s).deriv
  have hda := (ks_diffAt_cd2 ha t).hasDerivAt
  have hda' := (ks_diffAt_deriv_cd2 ha t).hasDerivAt
  have hdb := (ks_diffAt_cd2 hb t).hasDerivAt
  have hdb' := (ks_diffAt_deriv_cd2 hb t).hasDerivAt
  have h1 : HasDerivAt (fun s => deriv a s * b s ^ 2)
      (deriv (deriv a) t * b t ^ 2 + 2 * deriv a t * b t * deriv b t) t := by
    convert hda'.mul (hdb.pow 2) using 1
    simp only [Pi.pow_apply]
    ring
  have h2 : HasDerivAt (fun s => 2 * a s * b s * deriv b s)
      (2 * deriv a t * b t * deriv b t + 2 * a t * deriv b t ^ 2 +
        2 * a t * b t * deriv (deriv b) t) t := by
    convert ((hda.const_mul 2).mul hdb).mul hdb' using 1
    simp only [Pi.mul_apply]
    ring
  have h12 : HasDerivAt (fun s => deriv a s * b s ^ 2 + 2 * a s * b s * deriv b s)
      ((deriv (deriv a) t * b t ^ 2 + 2 * deriv a t * b t * deriv b t) +
        (2 * deriv a t * b t * deriv b t + 2 * a t * deriv b t ^ 2 +
          2 * a t * b t * deriv (deriv b) t)) t := h1.add h2
  rw [iteratedDeriv_succ, iteratedDeriv_one, hV', h12.deriv,
      show deriv (deriv a) t = iteratedDeriv 2 a t by rw [iteratedDeriv_succ, iteratedDeriv_one],
      show deriv (deriv b) t = iteratedDeriv 2 b t by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  ring

/-- Volume-curvature identity `V R = 2 V̈ - V Q + V · ³R` for Kantowski–Sachs spacetime. -/
theorem ks_volume_ricci_identity {a b : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) {t : ℝ} (ha0 : a t ≠ 0) (hb0 : b t ≠ 0) :
    ksVolume a b t * ksRicciScalar a b t =
      2 * iteratedDeriv 2 (ksVolume a b) t -
        ksVolume a b t * ksShearQuad a b t +
        ksVolume a b t * ksSpatialRicciScalar b t := by
  rw [ksVolume_iteratedDeriv_two ha hb t]
  unfold ksVolume ksRicciScalar ksShearQuad ksSpatialRicciScalar
  rw [show deriv (deriv a) t = iteratedDeriv 2 a t by rw [iteratedDeriv_succ, iteratedDeriv_one],
      show deriv (deriv b) t = iteratedDeriv 2 b t by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  field_simp [ha0, hb0]
  ring

/-- Corollary: `V(t) R(x) = 2 V̈(t) - V(t) Q(t) + V(t) ³R(t)` at any point `x` in the
Kantowski–Sachs chart with `x 0 = t`. -/
theorem ks_volume_scalarCurvature_identity {a b : ℝ → ℝ} {t : ℝ}
    {ha : ContDiff ℝ 2 a} {hb : ContDiff ℝ 2 b}
    {x : Fin 4 → ℝ} (hx : x ∈ (kantowskiSachs a b ha hb).domain) (ht : x 0 = t) :
    ksVolume a b t * (kantowskiSachs a b ha hb).scalarCurvature x =
      2 * iteratedDeriv 2 (ksVolume a b) t -
        ksVolume a b t * ksShearQuad a b t +
        ksVolume a b t * ksSpatialRicciScalar b t := by
  rw [ks_scalarCurvature_eq_timeFn hx ht]
  have ha0 : a t ≠ 0 := ht ▸ hx.1
  have hb0 : b t ≠ 0 := ht ▸ hx.2.1
  exact ks_volume_ricci_identity ha hb ha0 hb0

/-- Spatial volume scale factor `V(t) = a₁(t) a₂(t) a₃(t)` for Bianchi I spacetime. -/
def bianchiIVolume (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  a₁ t * a₂ t * a₃ t

/-- Quadratic expansion/shear form
`Q(t) = 2 (a₁' a₂' / (a₁ a₂) + a₂' a₃' / (a₂ a₃) + a₃' a₁' / (a₃ a₁))` for Bianchi I spacetime. -/
noncomputable def bianchiIShearQuad (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * (deriv a₁ t * deriv a₂ t / (a₁ t * a₂ t) +
       deriv a₂ t * deriv a₃ t / (a₂ t * a₃ t) +
       deriv a₃ t * deriv a₁ t / (a₃ t * a₁ t))

private lemma bianchiIVolume_hasDerivAt {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃) (t : ℝ) :
    HasDerivAt (bianchiIVolume a₁ a₂ a₃)
      (deriv a₁ t * a₂ t * a₃ t + a₁ t * deriv a₂ t * a₃ t + a₁ t * a₂ t * deriv a₃ t) t := by
  have hd1 := (ks_diffAt_cd2 ha₁ t).hasDerivAt
  have hd2 := (ks_diffAt_cd2 ha₂ t).hasDerivAt
  have hd3 := (ks_diffAt_cd2 ha₃ t).hasDerivAt
  unfold bianchiIVolume
  convert (hd1.mul hd2).mul hd3 using 1
  simp only [Pi.mul_apply]
  ring

private lemma bianchiIVolume_iteratedDeriv_two {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃) (t : ℝ) :
    iteratedDeriv 2 (bianchiIVolume a₁ a₂ a₃) t =
      iteratedDeriv 2 a₁ t * a₂ t * a₃ t +
      a₁ t * iteratedDeriv 2 a₂ t * a₃ t +
      a₁ t * a₂ t * iteratedDeriv 2 a₃ t +
      2 * (deriv a₁ t * deriv a₂ t * a₃ t +
           deriv a₂ t * deriv a₃ t * a₁ t +
           deriv a₃ t * deriv a₁ t * a₂ t) := by
  have hV' : deriv (bianchiIVolume a₁ a₂ a₃) =
      fun s => deriv a₁ s * a₂ s * a₃ s + a₁ s * deriv a₂ s * a₃ s + a₁ s * a₂ s * deriv a₃ s :=
    funext fun s => (bianchiIVolume_hasDerivAt ha₁ ha₂ ha₃ s).deriv
  have hd1 := (ks_diffAt_cd2 ha₁ t).hasDerivAt
  have hd1' := (ks_diffAt_deriv_cd2 ha₁ t).hasDerivAt
  have hd2 := (ks_diffAt_cd2 ha₂ t).hasDerivAt
  have hd2' := (ks_diffAt_deriv_cd2 ha₂ t).hasDerivAt
  have hd3 := (ks_diffAt_cd2 ha₃ t).hasDerivAt
  have hd3' := (ks_diffAt_deriv_cd2 ha₃ t).hasDerivAt
  have ht1 := (hd1'.mul hd2).mul hd3
  have ht2 := (hd1.mul hd2').mul hd3
  have ht3 := (hd1.mul hd2).mul hd3'
  have hV'' : HasDerivAt
      (fun s => deriv a₁ s * a₂ s * a₃ s + a₁ s * deriv a₂ s * a₃ s + a₁ s * a₂ s * deriv a₃ s)
      (deriv (deriv a₁) t * a₂ t * a₃ t +
       a₁ t * deriv (deriv a₂) t * a₃ t +
       a₁ t * a₂ t * deriv (deriv a₃) t +
       2 * (deriv a₁ t * deriv a₂ t * a₃ t +
            deriv a₂ t * deriv a₃ t * a₁ t +
            deriv a₃ t * deriv a₁ t * a₂ t)) t := by
    convert (ht1.add ht2).add ht3 using 1
    simp only [Pi.mul_apply]
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hV', hV''.deriv,
      show deriv (deriv a₁) t = iteratedDeriv 2 a₁ t by rw [iteratedDeriv_succ, iteratedDeriv_one],
      show deriv (deriv a₂) t = iteratedDeriv 2 a₂ t by rw [iteratedDeriv_succ, iteratedDeriv_one],
      show deriv (deriv a₃) t = iteratedDeriv 2 a₃ t by rw [iteratedDeriv_succ, iteratedDeriv_one]]

/-- Volume-curvature identity `V R = 2 V̈ - V Q` (with `³R = 0`) for Bianchi I spacetime. -/
theorem bianchiI_volume_ricci_identity {a₁ a₂ a₃ : ℝ → ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    {t : ℝ} (h1 : a₁ t ≠ 0) (h2 : a₂ t ≠ 0) (h3 : a₃ t ≠ 0) :
    bianchiIVolume a₁ a₂ a₃ t * bianchiIRicciScalar a₁ a₂ a₃ t =
      2 * iteratedDeriv 2 (bianchiIVolume a₁ a₂ a₃) t -
        bianchiIVolume a₁ a₂ a₃ t * bianchiIShearQuad a₁ a₂ a₃ t := by
  rw [bianchiIVolume_iteratedDeriv_two ha₁ ha₂ ha₃ t]
  unfold bianchiIVolume bianchiIRicciScalar bianchiIShearQuad
  rw [show deriv (deriv a₁) t = iteratedDeriv 2 a₁ t by rw [iteratedDeriv_succ, iteratedDeriv_one],
      show deriv (deriv a₂) t = iteratedDeriv 2 a₂ t by rw [iteratedDeriv_succ, iteratedDeriv_one],
      show deriv (deriv a₃) t = iteratedDeriv 2 a₃ t by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  field_simp [h1, h2, h3]
  ring

/-- Corollary: `V(t) R(x) = 2 V̈(t) - V(t) Q(t)` at any point `x` in the Bianchi I chart with
`x 0 = t`. -/
theorem bianchiI_volume_scalarCurvature_identity {a₁ a₂ a₃ : ℝ → ℝ} {t : ℝ}
    {ha₁ : ContDiff ℝ 2 a₁} {ha₂ : ContDiff ℝ 2 a₂} {ha₃ : ContDiff ℝ 2 a₃}
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).domain) (ht : x 0 = t) :
    bianchiIVolume a₁ a₂ a₃ t * (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).scalarCurvature x =
      2 * iteratedDeriv 2 (bianchiIVolume a₁ a₂ a₃) t -
        bianchiIVolume a₁ a₂ a₃ t * bianchiIShearQuad a₁ a₂ a₃ t := by
  rw [bianchiI_scalarCurvature_eq_timeFn hx ht]
  have h1 : a₁ t ≠ 0 := ht ▸ hx.1
  have h2 : a₂ t ≠ 0 := ht ▸ hx.2.1
  have h3 : a₃ t ≠ 0 := ht ▸ hx.2.2
  exact bianchiI_volume_ricci_identity ha₁ ha₂ ha₃ h1 h2 h3

end VolumeCurvatureIdentities

/-! ### 4. First integral of the vacuum-direction equation -/

section FirstIntegral

/-- The first integral `b(t) (b'(t)² + 1) - Λ b(t)³ / 3` of the Kantowski–Sachs `11`
(vacuum-direction) dust/vacuum equation. -/
noncomputable def ksFirstIntegral (b : ℝ → ℝ) (Λ t : ℝ) : ℝ :=
  b t * (deriv b t ^ 2 + 1) - Λ * b t ^ 3 / 3

private lemma hasDerivAt_ksFirstIntegral {b : ℝ → ℝ} (hb : ContDiff ℝ 2 b) (Λ t : ℝ) :
    HasDerivAt (ksFirstIntegral b Λ)
      (deriv b t * (2 * b t * iteratedDeriv 2 b t + deriv b t ^ 2 + 1 - Λ * b t ^ 2)) t := by
  have hdb := (ks_diffAt_cd2 hb t).hasDerivAt
  have hdb' := (ks_diffAt_deriv_cd2 hb t).hasDerivAt
  have h1 : HasDerivAt (fun s => b s * (deriv b s ^ 2 + 1))
      (deriv b t * (deriv b t ^ 2 + 1) + b t * (2 * deriv b t * deriv (deriv b) t)) t := by
    have hsq : HasDerivAt (fun s => deriv b s ^ 2 + 1) (2 * deriv b t * deriv (deriv b) t) t := by
      convert (hdb'.pow 2).add_const (1 : ℝ) using 1
      ring
    convert hdb.mul hsq using 1
  have h2 : HasDerivAt (fun s => Λ * b s ^ 3 / 3) (Λ * b t ^ 2 * deriv b t) t := by
    have hcube : HasDerivAt (fun s => b s ^ 3) (3 * b t ^ 2 * deriv b t) t := by
      convert hdb.pow 3 using 1
    convert (hcube.const_mul Λ).div_const (3 : ℝ) using 1
    ring
  unfold ksFirstIntegral
  convert h1.sub h2 using 1
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  ring

/-- Derivative of `ksFirstIntegral b Λ`:
`d/dt (b (b'² + 1) - Λ b³ / 3) = b' (2 b b'' + b'² + 1 - Λ b²)`. -/
theorem deriv_ksFirstIntegral {b : ℝ → ℝ} (hb : ContDiff ℝ 2 b) (Λ t : ℝ) :
    deriv (ksFirstIntegral b Λ) t =
      deriv b t * (2 * b t * iteratedDeriv 2 b t + deriv b t ^ 2 + 1 - Λ * b t ^ 2) :=
  (hasDerivAt_ksFirstIntegral hb Λ t).deriv

/-- If `b(t) ≠ 0` and the `11` dust/vacuum equation `-(2 b''/b + (1 + b'²)/b²) = -Λ` holds at `t`,
then the derivative of `ksFirstIntegral b Λ` vanishes at `t`. -/
theorem deriv_ksFirstIntegral_eq_zero {b : ℝ → ℝ} (hb : ContDiff ℝ 2 b) {Λ t : ℝ}
    (hb0 : b t ≠ 0)
    (heq : -(2 * iteratedDeriv 2 b t / b t + (1 + deriv b t ^ 2) / b t ^ 2) = -Λ) :
    deriv (ksFirstIntegral b Λ) t = 0 := by
  rw [deriv_ksFirstIntegral hb Λ t]
  have hzero : 2 * b t * iteratedDeriv 2 b t + deriv b t ^ 2 + 1 - Λ * b t ^ 2 = 0 := by
    have hmul := congrArg (fun z => z * b t ^ 2) heq
    have hstep :
        -(2 * iteratedDeriv 2 b t / b t + (1 + deriv b t ^ 2) / b t ^ 2) * b t ^ 2 =
          -(2 * b t * iteratedDeriv 2 b t + deriv b t ^ 2 + 1) := by
      field_simp [hb0]
      ring
    linarith
  rw [hzero, mul_zero]

/-- On any convex set (interval) `s ⊆ ℝ` where `b ≠ 0` and the `11` dust/vacuum equation holds,
`ksFirstIntegral b Λ` is constant. -/
theorem ksFirstIntegral_const_on_interval {b : ℝ → ℝ} (hb : ContDiff ℝ 2 b) {Λ : ℝ}
    {s : Set ℝ} (hs : Convex ℝ s)
    (hb_ne : ∀ t ∈ s, b t ≠ 0)
    (heq : ∀ t ∈ s, -(2 * iteratedDeriv 2 b t / b t + (1 + deriv b t ^ 2) / b t ^ 2) = -Λ) :
    ∀ t₁ ∈ s, ∀ t₂ ∈ s, ksFirstIntegral b Λ t₁ = ksFirstIntegral b Λ t₂ := by
  have hdiff_all : Differentiable ℝ (ksFirstIntegral b Λ) :=
    fun t => (hasDerivAt_ksFirstIntegral hb Λ t).differentiableAt
  have hlt_eq : ∀ {u v : ℝ}, u ∈ s → v ∈ s → u < v →
      ksFirstIntegral b Λ u = ksFirstIntegral b Λ v := by
    intro u v hu hv huv
    have hsub : Set.Icc u v ⊆ s := hs.ordConnected.out hu hv
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (ksFirstIntegral b Λ) huv
      hdiff_all.continuous.continuousOn hdiff_all.differentiableOn
    have hc_mem : c ∈ s := hsub (Set.Ioo_subset_Icc_self hc)
    have hzero : deriv (ksFirstIntegral b Λ) c = 0 :=
      deriv_ksFirstIntegral_eq_zero hb (hb_ne c hc_mem) (heq c hc_mem)
    rw [hzero] at hslope
    have hne : v - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt huv)
    have hsub0 : ksFirstIntegral b Λ v - ksFirstIntegral b Λ u = 0 := by
      rwa [eq_comm, div_eq_zero_iff, or_iff_left hne] at hslope
    linarith
  intro t₁ ht₁ t₂ ht₂
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact hlt_eq ht₁ ht₂ hlt
  · rfl
  · exact (hlt_eq ht₂ ht₁ hgt).symm

end FirstIntegral

/-! ### 5. The identity `V̈ - 3 (a b b')' = a` on isotropic-pressure solutions -/

section VolumeAccelerationIdentity

/-- Whenever the radial and angular Einstein equations have equal right-hand sides
(`G_{11}/g_{11} = G_{22}/g_{22}`), the Kantowski–Sachs volume `V = a b²` satisfies
`V̈ - 3 d/dt (a b b') = a`. -/
theorem ks_volume_secondDeriv_sub_three_deriv {a b : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) {t : ℝ}
    (ha0 : a t ≠ 0) (hb0 : b t ≠ 0)
    (hiso : -(2 * iteratedDeriv 2 b t / b t + (1 + deriv b t ^ 2) / b t ^ 2) =
      -(iteratedDeriv 2 a t / a t + iteratedDeriv 2 b t / b t +
        deriv a t * deriv b t / (a t * b t))) :
    iteratedDeriv 2 (ksVolume a b) t - 3 * deriv (fun s => a s * b s * deriv b s) t = a t := by
  have hda := (ks_diffAt_cd2 ha t).hasDerivAt
  have hdb := (ks_diffAt_cd2 hb t).hasDerivAt
  have hdb' := (ks_diffAt_deriv_cd2 hb t).hasDerivAt
  have habb' : HasDerivAt (fun s => a s * b s * deriv b s)
      (deriv a t * b t * deriv b t + a t * deriv b t ^ 2 +
        a t * b t * iteratedDeriv 2 b t) t := by
    convert (hda.mul hdb).mul hdb' using 1
    simp only [Pi.mul_apply]
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    ring
  rw [ksVolume_iteratedDeriv_two ha hb t, habb'.deriv]
  have hmul := congrArg (fun z => z * (a t * b t ^ 2)) hiso
  have hl : -(2 * iteratedDeriv 2 b t / b t + (1 + deriv b t ^ 2) / b t ^ 2) * (a t * b t ^ 2) =
      -(2 * a t * b t * iteratedDeriv 2 b t + a t + a t * deriv b t ^ 2) := by
    field_simp [ha0, hb0]
    ring
  have hr : -(iteratedDeriv 2 a t / a t + iteratedDeriv 2 b t / b t +
      deriv a t * deriv b t / (a t * b t)) * (a t * b t ^ 2) =
      -(iteratedDeriv 2 a t * b t ^ 2 + a t * b t * iteratedDeriv 2 b t +
        deriv a t * b t * deriv b t) := by
    field_simp [ha0, hb0]
  linarith

/-- Corollary: for any unit-lapse Kantowski–Sachs perfect-fluid solution (with arbitrary `ρ, p, Λ, κ`),
the volume satisfies `V̈ - 3 d/dt (a b b') = a` at `t = x 0`. -/
theorem ks_volume_secondDeriv_sub_three_deriv_of_fluid {a b : ℝ → ℝ}
    {ha : ContDiff ℝ 2 a} {hb : ContDiff ℝ 2 b}
    {x : Fin 4 → ℝ} (hx : x ∈ (kantowskiSachs a b ha hb).domain)
    {ρ p : ℝ → ℝ} {Λ κ : ℝ}
    (hEFE : ∀ μ ν : Fin 4,
      (kantowskiSachs a b ha hb).einstein μ ν x + Λ * (kantowskiSachs a b ha hb).val x μ ν =
        κ ^ 2 * (kantowskiSachs a b ha hb).perfectFluidStress
          (fun y => ρ (y 0)) (fun y => p (y 0)) (fun _ => Fin.cases 1 (fun _ => 0)) μ ν x) :
    iteratedDeriv 2 (ksVolume a b) (x 0) -
      3 * deriv (fun s => a s * b s * deriv b s) (x 0) = a (x 0) := by
  have ⟨_, h1, h2⟩ := (ks_fluid_iff hx ρ p Λ κ).mp hEFE
  exact ks_volume_secondDeriv_sub_three_deriv ha hb hx.1 hx.2.1 (h1.trans h2.symm)

end VolumeAccelerationIdentity

end PseudoRiemannian
