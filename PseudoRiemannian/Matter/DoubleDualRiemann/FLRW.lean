import PseudoRiemannian.Matter.DoubleDualRiemann.General
import PseudoRiemannian.Matter.CosmologyMatter
import PseudoRiemannian.Solutions.GaussBonnetSolutions

/-!
# FLRW with Lapse `N(t)`: Double-Dual Riemann and Gauss–Bonnet Evaluations

Closed-form evaluations on 4D FLRW spacetime with lapse `N(t)` and homogeneous scalar field `φ(t)`:

* `flrwLapse_einstein_gradPhi_sq`
* `flrwLapse_doubleDual_gradPhi_hessPhi`
* `flrwLapse_gaussBonnetDensity`
* `flrwLapse_vol_gaussBonnetDensity`
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-! ## 3. FLRW with Lapse `N(t)` and Homogeneous `φ(t)` Evaluations -/

section FLRWLapseEvaluations

variable {a N : ℝ → ℝ} {k : ℝ} {ha : ContDiff ℝ 2 a} {hN : ContDiff ℝ 2 N}

private lemma diffAt_of_cd2_dd {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    DifferentiableAt ℝ f t :=
  (hf.differentiable (by norm_num)).differentiableAt

private lemma diffAt_deriv_of_cd2_dd {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    DifferentiableAt ℝ (deriv f) t := by
  have h1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  exact (h1.differentiable one_ne_zero).differentiableAt

private lemma iteratedDeriv_two_dd (f : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv 2 f t = deriv (deriv f) t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma partialDeriv_hom_zero {φ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hφ : DifferentiableAt ℝ φ (x 0)) :
    partialDeriv (0 : Fin 4) (fun y : Fin 4 → ℝ => φ (y 0)) x = deriv φ (x 0) := by
  simpa using partialDeriv_comp_coord (n := 4) 0 0 hφ

private lemma partialDeriv_hom_succ (φ : ℝ → ℝ) (i : Fin 3) (x : Fin 4 → ℝ) :
    partialDeriv i.succ (fun y : Fin 4 → ℝ => φ (y 0)) x = 0 := by
  by_cases hd : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => φ (y 0)) x
  · let e : Fin 4 → ℝ := Pi.single i.succ (1 : ℝ)
    have hcurve : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
      have h1 : HasDerivAt (fun _ : ℝ => x) (0 : Fin 4 → ℝ) 0 := hasDerivAt_const 0 x
      have h2 : HasDerivAt (fun t : ℝ => t • e) ((1 : ℝ) • e) 0 := (hasDerivAt_id (0 : ℝ)).smul_const e
      have h3 := h1.fun_add h2
      simpa only [zero_add, one_smul] using h3
    have hfd : HasFDerivAt (fun y : Fin 4 → ℝ => φ (y 0))
        (fderiv ℝ (fun y : Fin 4 → ℝ => φ (y 0)) x) (x + (0 : ℝ) • e) := by
      simpa only [zero_smul, add_zero] using hd.hasFDerivAt
    have hcomp : HasDerivAt ((fun y : Fin 4 → ℝ => φ (y 0)) ∘ fun t : ℝ => x + t • e)
        ((fderiv ℝ (fun y : Fin 4 → ℝ => φ (y 0)) x) e) 0 :=
      hfd.comp_hasDerivAt 0 hcurve
    have hconst : ((fun y : Fin 4 → ℝ => φ (y 0)) ∘ fun t : ℝ => x + t • e) = fun _ => φ (x 0) := by
      ext t
      simp [e]
    rw [hconst] at hcomp
    exact hcomp.unique (hasDerivAt_const (0 : ℝ) (φ (x 0)))
  · rw [partialDeriv, fderiv_zero_of_not_differentiableAt hd]
    rfl

/-- Einstein tensor contracted with `(∇φ)(∇φ)` for a homogeneous scalar field `φ(t)` on
4D FLRW spacetime with lapse `N(t)`:
`G^{μν} ∂_μ φ ∂_ν φ = 3 (a'² + k N²) (φ')² / (N⁴ a²)`. -/
theorem flrwLapse_einstein_gradPhi_sq {φ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain)
    (hφ : DifferentiableAt ℝ φ (x 0)) :
    ∑ μ : Fin 4, ∑ ν : Fin 4,
        (flrwLapseMetric a N k ha hN).toMetricField.einsteinUpper μ ν x *
          partialDeriv μ (fun y => φ (y 0)) x *
          partialDeriv ν (fun y => φ (y 0)) x =
      3 * (deriv a (x 0) ^ 2 + k * N (x 0) ^ 2) * deriv φ (x 0) ^ 2 /
        (N (x 0) ^ 4 * a (x 0) ^ 2) := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  rw [Fin.sum_univ_succ]
  have hrest_μ :
      ∑ i : Fin 3, ∑ ν : Fin 4,
          (flrwLapseMetric a N k ha hN).toMetricField.einsteinUpper i.succ ν x *
            partialDeriv i.succ (fun y => φ (y 0)) x *
            partialDeriv ν (fun y => φ (y 0)) x = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun ν _ => by
      rw [partialDeriv_hom_succ φ i x, mul_zero, zero_mul]
  rw [hrest_μ, add_zero, Fin.sum_univ_succ]
  have hrest_ν :
      ∑ j : Fin 3,
          (flrwLapseMetric a N k ha hN).toMetricField.einsteinUpper 0 j.succ x *
            partialDeriv 0 (fun y => φ (y 0)) x *
            partialDeriv j.succ (fun y => φ (y 0)) x = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [partialDeriv_hom_succ φ j x, mul_zero]
  rw [hrest_ν, add_zero, partialDeriv_hom_zero hφ]
  have hG00 :
      (flrwLapseMetric a N k ha hN).toMetricField.einsteinUpper 0 0 x =
        (N (x 0) ^ 4)⁻¹ * (flrwLapseMetric a N k ha hN).toMetricField.einstein 0 0 x := by
    unfold MetricField.einsteinUpper
    rw [Fin.sum_univ_succ]
    have hrest_α :
        ∑ i : Fin 3, ∑ β : Fin 4,
            (flrwLapseMetric a N k ha hN).toMetricField.inv x 0 i.succ *
              (flrwLapseMetric a N k ha hN).toMetricField.inv x 0 β *
              (flrwLapseMetric a N k ha hN).toMetricField.einstein i.succ β x = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun β _ => by
        rw [(flrwLapseMetric a N k ha hN).toMetricField_inv_0i hx i, zero_mul, zero_mul]
    rw [hrest_α, add_zero, Fin.sum_univ_succ]
    have hrest_β :
        ∑ j : Fin 3,
            (flrwLapseMetric a N k ha hN).toMetricField.inv x 0 0 *
              (flrwLapseMetric a N k ha hN).toMetricField.inv x 0 j.succ *
              (flrwLapseMetric a N k ha hN).toMetricField.einstein 0 j.succ x = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [(flrwLapseMetric a N k ha hN).toMetricField_inv_0i hx j, mul_zero, zero_mul]
    rw [hrest_β, add_zero, (flrwLapseMetric a N k ha hN).toMetricField_inv_00 hx]
    change (-1 / N (x 0) ^ 2) * (-1 / N (x 0) ^ 2) * _ = _
    field_simp [hN0]
  rw [hG00, flrwLapse_einstein_00 hx]
  field_simp [hN0, ha0]

/-! ### Complete Riemann & Ricci components of `flrwLapseMetric` -/

private lemma flrwLapse_h_eq_unit (x : Fin 4 → ℝ) (i j : Fin 3) :
    (flrwLapseMetric a N k ha hN).h x i j =
      (flrwLapseMetric a (fun _ => 1) k ha contDiff_const).h x i j := by
  rw [← LapseMetric.toMetricField_val_ij, ← LapseMetric.toMetricField_val_ij,
      flrwLapseMetric_toMetricField, flrwLapseMetric_toMetricField]
  simp only [DiagonalMetric.toMetricField, flrwLapseDiag, Matrix.diagonal_apply]
  split_ifs with hij
  · fin_cases i <;> rfl
  · rfl

private lemma flrwLapse_riemann_0ijk {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) (i j l : Fin 3) :
    (flrwLapseMetric a N k ha hN).toMetricField.riemann 0 i.succ j.succ l.succ x = 0 := by
  let lm := flrwLapseMetric a N k ha hN
  have hg2 : lm.toMetricField.IsSmooth 2 := flrwLapseMetric_isSmooth (ha := ha) (hN := hN)
  have hx_slice : Fin.tail x ∈ (lm.sliceMetric (x 0)).domain := lm.mem_sliceMetric_domain hx
  have hslice_sm : (lm.sliceMetric (x 0)).IsSmooth 1 :=
    lm.sliceMetric_isSmooth (fun p q => (hg2 p q).of_le (by norm_num)) (x 0)
  have hcov_zero : ∀ q p r : Fin 3,
      (lm.sliceMetric (x 0)).covDerivTensor02
        (fun z u v => lm.extCurv u v (Fin.cons (x 0) z)) q p r (Fin.tail x) = 0 := by
    intro q p r
    let c : ℝ := deriv a (x 0) / (N (x 0) * a (x 0))
    have hcongr : ∀ z ∈ (lm.sliceMetric (x 0)).domain, ∀ u v : Fin 3,
        lm.extCurv u v (Fin.cons (x 0) z) = c * (lm.sliceMetric (x 0)).val z u v := by
      intro z hz u v
      have hz' : Fin.cons (x 0) z ∈ lm.domain := hz
      simpa [c, LapseMetric.sliceMetric] using flrwLapseMetric_extCurv hz' u v
    have hsmul := (lm.sliceMetric (x 0)).covDerivTensor02_smul_metric hx_slice hslice_sm
      (differentiableAt_const c) q p r
    rw [partialDeriv_const, zero_mul] at hsmul
    unfold MetricField.covDerivTensor02 at hsmul ⊢
    rw [partialDeriv_congr_on q (lm.sliceMetric (x 0)).isOpen_domain hx_slice
      (fun z hz => hcongr z hz p r)]
    simp_rw [hcongr (Fin.tail x) hx_slice]
    exact hsmul
  rw [lm.codazzi_equation_riemann hx hg2 i j l, hcov_zero l i j, hcov_zero j i l, sub_self,
      mul_zero]

private lemma flrwLapse_riemann_ijkl_diff {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) (i j p q : Fin 3) :
    (flrwLapseMetric a N k ha hN).toMetricField.riemann i.succ j.succ p.succ q.succ x =
      (flrw a k ha).riemann i.succ j.succ p.succ q.succ x +
        ((deriv a (x 0) / (N (x 0) * a (x 0))) ^ 2 - (deriv a (x 0) / a (x 0)) ^ 2) *
          ((if i = p then (flrwLapseMetric a N k ha hN).h x j q else 0) -
           (if i = q then (flrwLapseMetric a N k ha hN).h x j p else 0)) := by
  let lm := flrwLapseMetric a N k ha hN
  let lm1 := flrwLapseMetric a (fun _ => 1) k ha contDiff_const
  have hx1 : x ∈ lm1.domain := ⟨zero_lt_one, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩
  have hslice_eq : lm.sliceMetric (x 0) = lm1.sliceMetric (x 0) := by
    cases h1 : lm.sliceMetric (x 0)
    cases h2 : lm1.sliceMetric (x 0)
    have hdom : (lm.sliceMetric (x 0)).domain = (lm1.sliceMetric (x 0)).domain := by
      ext z
      simp only [LapseMetric.sliceMetric, lm, lm1, flrwLapseMetric, flrwLapseDiag, flrwLapseDomain,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, h⟩ => ⟨zero_lt_one, h⟩, fun ⟨_, h⟩ => ⟨hx.1, h⟩⟩
    have hval : (lm.sliceMetric (x 0)).val = (lm1.sliceMetric (x 0)).val := by
      funext z u v
      exact flrwLapse_h_eq_unit (Fin.cons (x 0) z) u v
    rw [h1, h2] at hdom hval
    cases hdom; cases hval; rfl
  have hg_lm := lm.gauss_equation_riemann hx (flrwLapseMetric_isSmooth (ha := ha) (hN := hN)) i j p q
  have hg_lm1 := lm1.gauss_equation_riemann hx1
    (flrwLapseMetric_isSmooth (ha := ha) (hN := contDiff_const)) i j p q
  rw [flrwLapseMetric_extCurvMixed hx i q, flrwLapseMetric_extCurv hx j p,
      flrwLapseMetric_extCurvMixed hx i p, flrwLapseMetric_extCurv hx j q] at hg_lm
  rw [flrwLapseMetric_extCurvMixed hx1 i q, flrwLapseMetric_extCurv hx1 j p,
      flrwLapseMetric_extCurvMixed hx1 i p, flrwLapseMetric_extCurv hx1 j q,
      show lm1.toMetricField = flrw a k ha from flrwLapseMetric_unit_toMetricField] at hg_lm1
  have hh_jp : (flrwLapseMetric a (fun _ => 1) k ha contDiff_const).h x j p =
      (flrwLapseMetric a N k ha hN).h x j p := (flrwLapse_h_eq_unit x j p).symm
  have hh_jq : (flrwLapseMetric a (fun _ => 1) k ha contDiff_const).h x j q =
      (flrwLapseMetric a N k ha hN).h x j q := (flrwLapse_h_eq_unit x j q).symm
  rw [← hslice_eq, hh_jp, hh_jq] at hg_lm1
  rw [hg_lm, hg_lm1]
  split_ifs <;> ring

private lemma flrwLapse_riemann_eq_zero_of_ne {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) {ρ σ μ ν : Fin 4}
    (h : ¬((ρ ≠ σ) ∧ ((ρ = μ ∧ σ = ν) ∨ (ρ = ν ∧ σ = μ)))) :
    (flrwLapseMetric a N k ha hN).toMetricField.riemann ρ σ μ ν x = 0 := by
  let lm := flrwLapseMetric a N k ha hN
  let d := flrwLapseDiag a N k ha hN
  have hd_eq : lm.toMetricField = d.toMetricField := flrwLapseMetric_toMetricField a N k ha hN
  have hsm : d.toMetricField.IsSmooth 2 := flrwLapse_isSmooth ha hN
  have hdom : x ∈ d.domain := hx
  have hx_flrw : x ∈ flrwDomain a k := ⟨hx.2.1, hx.2.2.2.1, hx.2.2.1, hx.2.2.2.2⟩
  by_cases hρσ : ρ = σ
  · subst hρσ; rw [hd_eq]; exact d.riemann_diag_first_eq_zero hdom hsm ρ μ ν
  by_cases hμν : μ = ν
  · subst hμν; rw [hd_eq]; exact d.riemann_diag_self_zero ρ σ μ x
  cases ρ using Fin.cases with
  | zero =>
    cases σ using Fin.cases with
    | zero => exact absurd rfl hρσ
    | succ i =>
      cases μ using Fin.cases with
      | zero =>
        cases ν using Fin.cases with
        | zero => exact absurd rfl hμν
        | succ j =>
          have hij : i ≠ j := by
            intro heq; subst heq; exact h ⟨hρσ, Or.inl ⟨rfl, rfl⟩⟩
          rw [flrwLapse_riemann_0i0j hx i j]
          have hh0 : lm.h x i j = 0 := by
            rw [← LapseMetric.toMetricField_val_ij, hd_eq]
            exact d.toMetricField_val_offDiag x (fun heq => hij (Fin.succ_injective _ heq))
          rw [hh0, mul_zero]
      | succ j =>
        cases ν using Fin.cases with
        | zero =>
          have hij : i ≠ j := by
            intro heq; subst heq; exact h ⟨hρσ, Or.inr ⟨rfl, rfl⟩⟩
          rw [lm.toMetricField.riemann_antisymm_last, flrwLapse_riemann_0i0j hx i j]
          have hh0 : lm.h x i j = 0 := by
            rw [← LapseMetric.toMetricField_val_ij, hd_eq]
            exact d.toMetricField_val_offDiag x (fun heq => hij (Fin.succ_injective _ heq))
          rw [hh0, mul_zero, neg_zero]
        | succ l => exact flrwLapse_riemann_0ijk hx i j l
  | succ i =>
    cases σ using Fin.cases with
    | zero =>
      rw [hd_eq, d.riemann_diag_swap_first hdom hsm 0 i.succ μ ν, ← hd_eq]
      have h' : ¬(((0 : Fin 4) ≠ i.succ) ∧
          (((0 : Fin 4) = μ ∧ i.succ = ν) ∨ ((0 : Fin 4) = ν ∧ i.succ = μ))) := by
        rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact h ⟨hρσ, Or.inr ⟨h2, h1⟩⟩
        · exact h ⟨hρσ, Or.inl ⟨h2, h1⟩⟩
      -- Recurse on `(0, i.succ, μ, ν)` directly via cases on `μ, ν`
      cases μ using Fin.cases with
      | zero =>
        cases ν using Fin.cases with
        | zero => exact absurd rfl hμν
        | succ j =>
          have hij : i ≠ j := by
            intro heq; subst heq; exact h' ⟨Fin.succ_ne_zero i |>.symm, Or.inl ⟨rfl, rfl⟩⟩
          rw [flrwLapse_riemann_0i0j hx i j]
          have hh0 : lm.h x i j = 0 := by
            rw [← LapseMetric.toMetricField_val_ij, hd_eq]
            exact d.toMetricField_val_offDiag x (fun heq => hij (Fin.succ_injective _ heq))
          rw [hh0, mul_zero, mul_zero]
      | succ j =>
        cases ν using Fin.cases with
        | zero =>
          have hij : i ≠ j := by
            intro heq; subst heq; exact h' ⟨Fin.succ_ne_zero i |>.symm, Or.inr ⟨rfl, rfl⟩⟩
          rw [lm.toMetricField.riemann_antisymm_last, flrwLapse_riemann_0i0j hx i j]
          have hh0 : lm.h x i j = 0 := by
            rw [← LapseMetric.toMetricField_val_ij, hd_eq]
            exact d.toMetricField_val_offDiag x (fun heq => hij (Fin.succ_injective _ heq))
          rw [hh0, mul_zero, neg_zero, mul_zero]
        | succ l => rw [flrwLapse_riemann_0ijk hx i j l, mul_zero]
    | succ j =>
      cases μ using Fin.cases with
      | zero =>
        cases ν using Fin.cases with
        | zero => exact absurd rfl hμν
        | succ l =>
          have hlow : d.toMetricField.riemannLower i.succ j.succ 0 l.succ x = 0 := by
            rw [d.toMetricField.riemannLower_pair_symm hdom hsm, d.riemannLower_diag, ← hd_eq,
                flrwLapse_riemann_0ijk hx l i j, mul_zero]
          have hdi : d.diag i.succ x ≠ 0 := d.diag_ne_zero x hdom i.succ
          rw [d.riemannLower_diag] at hlow
          rw [hd_eq]
          exact (mul_eq_zero.mp hlow).resolve_left hdi
      | succ p =>
        cases ν using Fin.cases with
        | zero =>
          rw [lm.toMetricField.riemann_antisymm_last]
          have hlow : d.toMetricField.riemannLower i.succ j.succ 0 p.succ x = 0 := by
            rw [d.toMetricField.riemannLower_pair_symm hdom hsm, d.riemannLower_diag, ← hd_eq,
                flrwLapse_riemann_0ijk hx p i j, mul_zero]
          have hdi : d.diag i.succ x ≠ 0 := d.diag_ne_zero x hdom i.succ
          rw [d.riemannLower_diag] at hlow
          rw [hd_eq, (mul_eq_zero.mp hlow).resolve_left hdi, neg_zero]
        | succ q =>
          rw [flrwLapse_riemann_ijkl_diff hx i j p q, flrw_riemann_eq_zero_of_ne hx_flrw h]
          have hij : i ≠ j := fun heq => hρσ (congrArg Fin.succ heq)
          have hterm1 : (if i = p then lm.h x j q else 0) = 0 := by
            split_ifs with hip
            · subst hip
              have hjq : j ≠ q := fun heq => h ⟨hρσ, Or.inl ⟨rfl, congrArg Fin.succ heq⟩⟩
              rw [← LapseMetric.toMetricField_val_ij, hd_eq]
              exact d.toMetricField_val_offDiag x (fun heq => hjq (Fin.succ_injective _ heq))
            · rfl
          have hterm2 : (if i = q then lm.h x j p else 0) = 0 := by
            split_ifs with hiq
            · subst hiq
              have hjp : j ≠ p := fun heq => h ⟨hρσ, Or.inr ⟨rfl, congrArg Fin.succ heq⟩⟩
              rw [← LapseMetric.toMetricField_val_ij, hd_eq]
              exact d.toMetricField_val_offDiag x (fun heq => hjp (Fin.succ_injective _ heq))
            · rfl
          rw [hterm1, hterm2]
          ring

private lemma flrwLapse_ricci_offdiag {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (flrwLapseMetric a N k ha hN).toMetricField.ricci μ ν x = 0 := by
  have hE := flrwLapse_einstein_offdiag (ha := ha) (hN := hN) hx hμν
  unfold MetricField.einstein at hE
  have hg0 : (flrwLapseMetric a N k ha hN).toMetricField.val x μ ν = 0 := by
    rw [flrwLapseMetric_toMetricField]
    exact (flrwLapseDiag a N k ha hN).toMetricField_val_offDiag x hμν
  rw [hg0, mul_zero, sub_zero] at hE
  exact hE

private lemma flrwLapse_ricci_00 {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) :
    (flrwLapseMetric a N k ha hN).toMetricField.ricci 0 0 x =
      -3 * (iteratedDeriv 2 a (x 0) / a (x 0) -
        deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0))) := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hE := flrwLapse_einstein_00 (ha := ha) (hN := hN) hx
  unfold MetricField.einstein at hE
  rw [flrwLapse_scalarCurvature hx, LapseMetric.toMetricField_val_00,
      ← iteratedDeriv_two_dd] at hE
  change _ - (1 / 2 : ℝ) * _ * (-1 * N (x 0) ^ 2) = _ at hE
  have halg :
      3 * (deriv a (x 0) ^ 2 / a (x 0) ^ 2 + k * N (x 0) ^ 2 / a (x 0) ^ 2) +
        (1 / 2 : ℝ) *
          (6 * (iteratedDeriv 2 a (x 0) / (a (x 0) * N (x 0) ^ 2) -
            deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3) +
            deriv a (x 0) ^ 2 / (a (x 0) ^ 2 * N (x 0) ^ 2) +
            k / a (x 0) ^ 2)) * (-1 * N (x 0) ^ 2) =
      -3 * (iteratedDeriv 2 a (x 0) / a (x 0) -
        deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0))) := by
    field_simp [hN0, ha0]
    ring
  linarith

private lemma flrwLapse_ricci_spatial {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) {i : Fin 4} (hi : i ≠ 0) :
    (flrwLapseMetric a N k ha hN).toMetricField.ricci i i x =
      (iteratedDeriv 2 a (x 0) / (a (x 0) * N (x 0) ^ 2) -
        deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3) +
        2 * deriv a (x 0) ^ 2 / (a (x 0) ^ 2 * N (x 0) ^ 2) +
        2 * k / a (x 0) ^ 2) * (flrwLapseMetric a N k ha hN).toMetricField.val x i i := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hE := flrwLapse_einstein_spatial (ha := ha) (hN := hN) hx hi
  unfold MetricField.einstein at hE
  rw [flrwLapse_scalarCurvature hx, ← iteratedDeriv_two_dd] at hE
  have halg :
      -(2 * iteratedDeriv 2 a (x 0) / (N (x 0) ^ 2 * a (x 0)) -
        2 * deriv a (x 0) * deriv N (x 0) / (N (x 0) ^ 3 * a (x 0)) +
        deriv a (x 0) ^ 2 / (N (x 0) ^ 2 * a (x 0) ^ 2) + k / a (x 0) ^ 2) *
          (flrwLapseMetric a N k ha hN).toMetricField.val x i i +
        (1 / 2 : ℝ) *
          (6 * (iteratedDeriv 2 a (x 0) / (a (x 0) * N (x 0) ^ 2) -
            deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3) +
            deriv a (x 0) ^ 2 / (a (x 0) ^ 2 * N (x 0) ^ 2) + k / a (x 0) ^ 2)) *
          (flrwLapseMetric a N k ha hN).toMetricField.val x i i =
      (iteratedDeriv 2 a (x 0) / (a (x 0) * N (x 0) ^ 2) -
        deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3) +
        2 * deriv a (x 0) ^ 2 / (a (x 0) ^ 2 * N (x 0) ^ 2) +
        2 * k / a (x 0) ^ 2) * (flrwLapseMetric a N k ha hN).toMetricField.val x i i := by
    field_simp [hN0, ha0]
    ring
  linarith

/-- Double-dual Riemann tensor contracted with `∂_μ φ ∂_α φ ∇_ν ∇_β φ` for a homogeneous
scalar field `φ(t)` on 4D FLRW spacetime with lapse `N(t)`:
`P^{μναβ} ∂_μ φ ∂_α φ ∇_ν ∇_β φ = 3 (a'² + k N²) a' (φ')³ / (N⁶ a³)`. -/
theorem flrwLapse_doubleDual_gradPhi_hessPhi {φ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain)
    (hφ : DifferentiableAt ℝ φ (x 0)) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        (flrwLapseMetric a N k ha hN).toMetricField.doubleDualRiemann μ ν α β x *
          partialDeriv μ (fun y => φ (y 0)) x *
          partialDeriv α (fun y => φ (y 0)) x *
          (flrwLapseMetric a N k ha hN).toMetricField.hessian (fun y => φ (y 0)) ν β x =
      3 * (deriv a (x 0) ^ 2 + k * N (x 0) ^ 2) * deriv a (x 0) * deriv φ (x 0) ^ 3 /
        (N (x 0) ^ 6 * a (x 0) ^ 3) := by
  let lm := flrwLapseMetric a N k ha hN
  let d := flrwLapseDiag a N k ha hN
  have hd_eq : lm.toMetricField = d.toMetricField := flrwLapseMetric_toMetricField a N k ha hN
  have hsm : lm.toMetricField.IsSmooth 2 := flrwLapseMetric_isSmooth (ha := ha) (hN := hN)
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  -- Only `μ = 0` and `α = 0` survive because `∂_i φ = 0` for `i ≠ 0`
  rw [Fin.sum_univ_succ]
  have hrest_μ :
      ∑ i : Fin 3, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          lm.toMetricField.doubleDualRiemann i.succ ν α β x *
            partialDeriv i.succ (fun y => φ (y 0)) x *
            partialDeriv α (fun y => φ (y 0)) x *
            lm.toMetricField.hessian (fun y => φ (y 0)) ν β x = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun ν _ => Finset.sum_eq_zero fun α _ =>
      Finset.sum_eq_zero fun β _ => by rw [partialDeriv_hom_succ φ i x]; ring
  rw [hrest_μ, add_zero]
  -- Reduce `α` sum to `α = 0`
  have hα0 : ∀ ν : Fin 4,
      ∑ α : Fin 4, ∑ β : Fin 4,
          lm.toMetricField.doubleDualRiemann 0 ν α β x *
            partialDeriv 0 (fun y => φ (y 0)) x *
            partialDeriv α (fun y => φ (y 0)) x *
            lm.toMetricField.hessian (fun y => φ (y 0)) ν β x =
        ∑ β : Fin 4,
          lm.toMetricField.doubleDualRiemann 0 ν 0 β x *
            deriv φ (x 0) * deriv φ (x 0) *
            lm.toMetricField.hessian (fun y => φ (y 0)) ν β x := by
    intro ν
    rw [Fin.sum_univ_succ]
    have hrest :
        ∑ j : Fin 3, ∑ β : Fin 4,
            lm.toMetricField.doubleDualRiemann 0 ν j.succ β x *
              partialDeriv 0 (fun y => φ (y 0)) x *
              partialDeriv j.succ (fun y => φ (y 0)) x *
              lm.toMetricField.hessian (fun y => φ (y 0)) ν β x = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun β _ => by
        rw [partialDeriv_hom_succ φ j x]; ring
    rw [hrest, add_zero, partialDeriv_hom_zero hφ]
  change ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      lm.toMetricField.doubleDualRiemann 0 ν α β x *
        partialDeriv 0 (fun y => φ (y 0)) x *
        partialDeriv α (fun y => φ (y 0)) x *
        lm.toMetricField.hessian (fun y => φ (y 0)) ν β x = _
  simp_rw [hα0]
  -- By antisymmetry of `P^{0 ν 0 β}`, `ν = 0` and `β = 0` vanish
  have hP00 : ∀ β : Fin 4, lm.toMetricField.doubleDualRiemann 0 0 0 β x = 0 := by
    intro β
    have h := lm.toMetricField.doubleDualRiemann_antisymm_first hx hsm 0 0 0 β
    linarith
  have hP0_last : ∀ ν : Fin 4, lm.toMetricField.doubleDualRiemann 0 ν 0 0 x = 0 := by
    intro ν
    have h := lm.toMetricField.doubleDualRiemann_antisymm_last 0 ν 0 0 x
    linarith
  rw [Fin.sum_univ_succ]
  have hν0 : ∑ β : Fin 4, lm.toMetricField.doubleDualRiemann 0 0 0 β x *
      deriv φ (x 0) * deriv φ (x 0) * lm.toMetricField.hessian (fun y => φ (y 0)) 0 β x = 0 :=
    Finset.sum_eq_zero fun β _ => by rw [hP00 β]; ring
  rw [hν0, zero_add]
  have hN_apply : lm.N x = N (x 0) := rfl
  -- Compute spatial Hessian `∇_{i+1} ∇_{j+1} φ = -(a' / (N² a)) h_{ij} φ'`
  have hhess : ∀ i j : Fin 3,
      lm.toMetricField.hessian (fun y => φ (y 0)) i.succ j.succ x =
        -(deriv a (x 0) / (N (x 0) ^ 2 * a (x 0))) * lm.h x i j * deriv φ (x 0) := by
    intro i j
    unfold MetricField.hessian
    have hpd0 : partialDeriv i.succ (partialDeriv j.succ (fun y : Fin 4 → ℝ => φ (y 0))) x = 0 := by
      have hfun : partialDeriv j.succ (fun y : Fin 4 → ℝ => φ (y 0)) = fun _ => 0 := by
        ext y; exact partialDeriv_hom_succ φ j y
      rw [hfun]
      exact partialDeriv_const i.succ 0 x
    rw [hpd0, Fin.sum_univ_succ]
    have hrest : ∑ p : Fin 3, lm.toMetricField.christoffel p.succ i.succ j.succ x *
        partialDeriv p.succ (fun y => φ (y 0)) x = 0 :=
      Finset.sum_eq_zero fun p _ => by rw [partialDeriv_hom_succ φ p x, mul_zero]
    rw [hrest, add_zero, partialDeriv_hom_zero hφ, lm.christoffel_0ij hx i j,
        flrwLapseMetric_extCurv hx i j, hN_apply]
    field_simp [hN0, ha0]
    ring
  -- Compute `P^{0, i+1, 0, i+1} = -(1 / N²) (d_{i+1})⁻¹ ((a'² + k N²) / (N² a²))`
  have hP_diag : ∀ i : Fin 3,
      lm.toMetricField.doubleDualRiemann 0 i.succ 0 i.succ x =
        -((N (x 0) ^ 2)⁻¹ * (d.diag i.succ x)⁻¹ *
          ((deriv a (x 0) ^ 2 + k * N (x 0) ^ 2) / (N (x 0) ^ 2 * a (x 0) ^ 2))) := by
    intro i
    have hdi : d.diag i.succ x ≠ 0 := d.diag_ne_zero x hx i.succ
    have hricU00 : lm.toMetricField.ricciUpper 0 0 x =
        (N (x 0) ^ 4)⁻¹ * lm.toMetricField.ricci 0 0 x := by
      unfold MetricField.ricciUpper
      rw [hd_eq]
      simp_rw [d.toMetricField_inv_apply hx]
      simp only [mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      have hd0 : d.diag 0 x = -(N (x 0) ^ 2) := rfl
      rw [hd0]
      field_simp [hN0]
    have hricUii : lm.toMetricField.ricciUpper i.succ i.succ x =
        ((d.diag i.succ x)⁻¹) ^ 2 * lm.toMetricField.ricci i.succ i.succ x := by
      unfold MetricField.ricciUpper
      rw [hd_eq]
      simp_rw [d.toMetricField_inv_apply hx]
      simp only [mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      ring
    have hRU : lm.toMetricField.riemannUpper 0 i.succ 0 i.succ x =
        -(N (x 0) ^ 2)⁻¹ * (d.diag i.succ x)⁻¹ *
          (iteratedDeriv 2 a (x 0) / (a (x 0) * N (x 0) ^ 2) -
            deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3)) := by
      rw [hd_eq, d.riemannUpper_diag hx, ← hd_eq, flrwLapse_riemann_0i0j hx i i,
          ← LapseMetric.toMetricField_val_ij, hd_eq, d.toMetricField_val_diag]
      change (d.diag i.succ x)⁻¹ * (-(N (x 0) ^ 2))⁻¹ * (d.diag i.succ x)⁻¹ * _ = _
      field_simp [hN0, hdi]
    unfold MetricField.doubleDualRiemann
    rw [hRU, hricU00, hricUii, flrwLapse_ricci_00 hx,
        flrwLapse_ricci_spatial hx (Fin.succ_ne_zero i),
        flrwLapse_scalarCurvature hx, ← iteratedDeriv_two_dd,
        lm.toMetricField_inv_00 hx, lm.toMetricField_inv_0i hx i,
        lm.toMetricField_inv_i0 hx i, hd_eq, d.toMetricField_val_diag,
        d.toMetricField_inv_apply hx]
    simp only [↓reduceIte]
    change _ + (0 * _ - (-1 / N (x 0) ^ 2) * _ - (d.diag i.succ x)⁻¹ * _ + 0 * _) +
      (1 / 2 : ℝ) * _ * ((-1 / N (x 0) ^ 2) * (d.diag i.succ x)⁻¹ - 0 * 0) = _
    field_simp [hN0, ha0, hdi]
    ring
  -- Reduce the spatial `(i, j)` double sum to `i = j`
  have hinner : ∀ i : Fin 3,
      ∑ β : Fin 4,
          lm.toMetricField.doubleDualRiemann 0 i.succ 0 β x *
            deriv φ (x 0) * deriv φ (x 0) *
            lm.toMetricField.hessian (fun y => φ (y 0)) i.succ β x =
        (deriv a (x 0) ^ 2 + k * N (x 0) ^ 2) * deriv a (x 0) * deriv φ (x 0) ^ 3 /
          (N (x 0) ^ 6 * a (x 0) ^ 3) := by
    intro i
    have hdi : d.diag i.succ x ≠ 0 := d.diag_ne_zero x hx i.succ
    rw [Fin.sum_univ_succ, hP0_last i.succ]
    simp only [zero_mul, zero_add]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase i,
        lm.toMetricField.doubleDualRiemann 0 i.succ 0 j.succ x *
          deriv φ (x 0) * deriv φ (x 0) *
          lm.toMetricField.hessian (fun y => φ (y 0)) i.succ j.succ x = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [hhess i j]
      have hh0 : lm.h x i j = 0 := by
        rw [← LapseMetric.toMetricField_val_ij, hd_eq]
        exact d.toMetricField_val_offDiag x (fun heq => hij (Fin.succ_injective _ heq))
      rw [hh0]
      ring
    rw [hrest, add_zero, hP_diag i, hhess i i, ← LapseMetric.toMetricField_val_ij,
        hd_eq, d.toMetricField_val_diag]
    field_simp [hN0, ha0, hdi]
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Kretschmann scalar of 4D FLRW spacetime with lapse `N(t)`. -/
private lemma flrwLapse_kretschmann {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) :
    (flrwLapseMetric a N k ha hN).toMetricField.kretschmann x =
      12 * ((iteratedDeriv 2 a (x 0) / (a (x 0) * N (x 0) ^ 2) -
              deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3)) ^ 2 +
            ((deriv a (x 0) / N (x 0)) ^ 2 + k) ^ 2 / a (x 0) ^ 4) := by
  let lm := flrwLapseMetric a N k ha hN
  let d := flrwLapseDiag a N k ha hN
  have hd_eq : lm.toMetricField = d.toMetricField := flrwLapseMetric_toMetricField a N k ha hN
  have hsm : d.toMetricField.IsSmooth 2 := flrwLapse_isSmooth ha hN
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hx_flrw : x ∈ flrwDomain a k := ⟨hx.2.1, hx.2.2.2.1, hx.2.2.1, hx.2.2.2.2⟩
  have hinner : ∀ ρ σ : Fin 4,
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        d.diag ρ x * (d.diag σ x)⁻¹ * (d.diag μ x)⁻¹ * (d.diag ν x)⁻¹ *
          lm.toMetricField.riemann ρ σ μ ν x ^ 2) =
      if ρ = σ then 0
      else 2 * ((d.diag σ x)⁻¹ * lm.toMetricField.riemann ρ σ ρ σ x) ^ 2 := by
    intro ρ σ
    by_cases hρσ : ρ = σ
    · subst hρσ
      simp only [↓reduceIte]
      refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
      rw [hd_eq, d.riemann_diag_first_eq_zero hx hsm ρ μ ν]
      ring
    · simp only [hρσ, ↓reduceIte]
      have hdρ : d.diag ρ x ≠ 0 := d.diag_ne_zero x hx ρ
      have hdσ : d.diag σ x ≠ 0 := d.diag_ne_zero x hx σ
      have hμ : ∀ μ : Fin 4,
          (∑ ν : Fin 4,
            d.diag ρ x * (d.diag σ x)⁻¹ * (d.diag μ x)⁻¹ * (d.diag ν x)⁻¹ *
              lm.toMetricField.riemann ρ σ μ ν x ^ 2) =
          if μ = ρ then ((d.diag σ x)⁻¹ * lm.toMetricField.riemann ρ σ ρ σ x) ^ 2
          else if μ = σ then ((d.diag σ x)⁻¹ * lm.toMetricField.riemann ρ σ ρ σ x) ^ 2
          else 0 := by
        intro μ
        by_cases hμρ : μ = ρ
        · subst μ
          simp only [↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ)]
          have hrest : ∑ ν ∈ (Finset.univ : Finset (Fin 4)).erase σ,
              d.diag ρ x * (d.diag σ x)⁻¹ * (d.diag ρ x)⁻¹ * (d.diag ν x)⁻¹ *
                lm.toMetricField.riemann ρ σ ρ ν x ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun ν hν => ?_
            have hνσ : ν ≠ σ := (Finset.mem_erase.mp hν).1
            have h0 : lm.toMetricField.riemann ρ σ ρ ν x = 0 := by
              apply flrwLapse_riemann_eq_zero_of_ne hx
              rintro ⟨_, ⟨_, h'⟩ | ⟨_, h'⟩⟩
              · exact hνσ h'.symm
              · exact hρσ h'.symm
            rw [h0]; ring
          rw [hrest, add_zero]
          field_simp [hdρ, hdσ]
        · simp only [hμρ, ↓reduceIte]
          by_cases hμσ : μ = σ
          · subst μ
            simp only [↓reduceIte]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ρ)]
            have hrest : ∑ ν ∈ (Finset.univ : Finset (Fin 4)).erase ρ,
                d.diag ρ x * (d.diag σ x)⁻¹ * (d.diag σ x)⁻¹ * (d.diag ν x)⁻¹ *
                  lm.toMetricField.riemann ρ σ σ ν x ^ 2 = 0 := by
              refine Finset.sum_eq_zero fun ν hν => ?_
              have hνρ : ν ≠ ρ := (Finset.mem_erase.mp hν).1
              have h0 : lm.toMetricField.riemann ρ σ σ ν x = 0 := by
                apply flrwLapse_riemann_eq_zero_of_ne hx
                rintro ⟨_, ⟨h', _⟩ | ⟨h', _⟩⟩
                · exact hρσ h'
                · exact hνρ h'.symm
              rw [h0]; ring
            rw [hrest, add_zero, lm.toMetricField.riemann_antisymm_last ρ σ σ ρ x]
            field_simp [hdρ, hdσ]
          · simp only [hμσ, ↓reduceIte]
            refine Finset.sum_eq_zero fun ν _ => ?_
            have h0 : lm.toMetricField.riemann ρ σ μ ν x = 0 := by
              apply flrwLapse_riemann_eq_zero_of_ne hx
              rintro ⟨_, ⟨h', _⟩ | ⟨_, h'⟩⟩
              · exact hμρ h'.symm
              · exact hμσ h'.symm
            rw [h0]; ring
      simp_rw [hμ]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ρ),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hρσ, Finset.mem_univ σ⟩)]
      have hrest : ∑ μ ∈ ((Finset.univ : Finset (Fin 4)).erase ρ).erase σ,
          (if μ = ρ then ((d.diag σ x)⁻¹ * lm.toMetricField.riemann ρ σ ρ σ x) ^ 2
           else if μ = σ then ((d.diag σ x)⁻¹ * lm.toMetricField.riemann ρ σ ρ σ x) ^ 2
           else 0) = 0 := by
        refine Finset.sum_eq_zero fun μ hμ => ?_
        have h1 : μ ≠ σ := (Finset.mem_erase.mp hμ).1
        have h2 : μ ≠ ρ := (Finset.mem_erase.mp (Finset.mem_erase.mp hμ).2).1
        simp [h1, h2]
      rw [hrest, add_zero]
      simp only [Ne.symm hρσ, ↓reduceIte]
      ring
  have hterm : ∀ ρ σ : Fin 4, ρ ≠ σ →
      ((d.diag σ x)⁻¹ * lm.toMetricField.riemann ρ σ ρ σ x) ^ 2 =
        if ρ = 0 ∨ σ = 0 then
          (iteratedDeriv 2 a (x 0) / (a (x 0) * N (x 0) ^ 2) -
            deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3)) ^ 2
        else (((deriv a (x 0) / N (x 0)) ^ 2 + k) / a (x 0) ^ 2) ^ 2 := by
    intro ρ σ hρσ
    have hdρ : d.diag ρ x ≠ 0 := d.diag_ne_zero x hx ρ
    have hdσ : d.diag σ x ≠ 0 := d.diag_ne_zero x hx σ
    by_cases hρ0 : ρ = 0
    · subst hρ0
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (Ne.symm hρσ)
      simp only [true_or, ↓reduceIte]
      rw [flrwLapse_riemann_0i0j hx j j, ← LapseMetric.toMetricField_val_ij,
          hd_eq, d.toMetricField_val_diag]
      field_simp [hdσ]
    · by_cases hσ0 : σ = 0
      · subst hσ0
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hρ0
        simp only [or_true, ↓reduceIte]
        rw [hd_eq, d.toMetricField.riemann_antisymm_last i.succ 0 i.succ 0 x,
            d.riemann_diag_swap_first hx hsm 0 i.succ 0 i.succ, ← hd_eq,
            flrwLapse_riemann_0i0j hx i i, ← LapseMetric.toMetricField_val_ij,
            hd_eq, d.toMetricField_val_diag]
        field_simp [hdρ, hdσ]
      · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hρ0
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hσ0
        have hij : i ≠ j := fun heq => hρσ (congrArg Fin.succ heq)
        simp only [hρ0, hσ0, or_self, ↓reduceIte]
        rw [flrwLapse_riemann_ijkl_diff hx i j i j,
            flrw_riemann_ijij hx_flrw hρ0 hσ0 hρσ]
        have hdiag_eq : (flrwDiag a k ha).diag j.succ x = d.diag j.succ x := by
          fin_cases j <;> rfl
        have hh_jj : (flrwLapseMetric a N k ha hN).h x j j = d.diag j.succ x := by
          rw [← LapseMetric.toMetricField_val_ij, hd_eq, d.toMetricField_val_diag]
        simp only [↓reduceIte, hij, sub_zero, hdiag_eq, hh_jj]
        field_simp [hN0, ha0, hdσ]
        ring
  rw [hd_eq, d.kretschmann_diag hx]
  simp only [← hd_eq, hinner]
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, ↓reduceIte,
    show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
    show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
    show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
    hterm 0 1 (by decide), hterm 0 2 (by decide), hterm 0 3 (by decide),
    hterm 1 0 (by decide), hterm 1 2 (by decide), hterm 1 3 (by decide),
    hterm 2 0 (by decide), hterm 2 1 (by decide), hterm 2 3 (by decide),
    hterm 3 0 (by decide), hterm 3 1 (by decide), hterm 3 2 (by decide),
    or_self, or_true, true_or]
  field_simp [hN0, ha0]
  ring

/-- Closed-form 4D Gauss–Bonnet scalar density of FLRW spacetime with lapse `N(t)`:
`𝒢 = 24 (a'' / N - a' N' / N²) ((a' / N)² + k) / (N a³)`. -/
theorem flrwLapse_gaussBonnetDensity {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) :
    (flrwLapseMetric a N k ha hN).toMetricField.gaussBonnetDensity x =
      24 * (iteratedDeriv 2 a (x 0) / N (x 0) -
              deriv a (x 0) * deriv N (x 0) / N (x 0) ^ 2) *
        ((deriv a (x 0) / N (x 0)) ^ 2 + k) / (N (x 0) * a (x 0) ^ 3) := by
  let lm := flrwLapseMetric a N k ha hN
  let d := flrwLapseDiag a N k ha hN
  have hd_eq : lm.toMetricField = d.toMetricField := flrwLapseMetric_toMetricField a N k ha hN
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hd1 : d.diag 1 x ≠ 0 := d.diag_ne_zero x hx 1
  have hd2 : d.diag 2 x ≠ 0 := d.diag_ne_zero x hx 2
  have hd3 : d.diag 3 x ≠ 0 := d.diag_ne_zero x hx 3
  rw [hd_eq, d.gaussBonnetDensity_diag hx (fun μ ν hμν => by
    rw [← hd_eq]; exact flrwLapse_ricci_offdiag hx hμν)]
  rw [← hd_eq, Fin.sum_univ_four, flrwLapse_kretschmann hx, flrwLapse_scalarCurvature hx,
      flrwLapse_ricci_00 hx,
      flrwLapse_ricci_spatial hx (by decide : (1 : Fin 4) ≠ 0),
      flrwLapse_ricci_spatial hx (by decide : (2 : Fin 4) ≠ 0),
      flrwLapse_ricci_spatial hx (by decide : (3 : Fin 4) ≠ 0),
      ← iteratedDeriv_two_dd]
  simp only [flrwLapseMetric_toMetricField, DiagonalMetric.toMetricField_val_diag]
  have hd0 : d.diag 0 x = -(N (x 0) ^ 2) := rfl
  rw [hd0]
  field_simp [hN0, ha0, hd1, hd2, hd3]
  ring

/-- Total time-derivative identity for the 4D FLRW Gauss–Bonnet volume density with lapse `N(t)`:
`N a³ 𝒢 = d/dt [8 (a' / N) ((a' / N)² + 3 k)]`. -/
theorem flrwLapse_vol_gaussBonnetDensity {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) :
    N (x 0) * a (x 0) ^ 3 * (flrwLapseMetric a N k ha hN).toMetricField.gaussBonnetDensity x =
      deriv (fun t => 8 * (deriv a t / N t) * ((deriv a t / N t) ^ 2 + 3 * k)) (x 0) := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hu : HasDerivAt (fun t => deriv a t / N t)
      ((deriv (deriv a) (x 0) * N (x 0) - deriv a (x 0) * deriv N (x 0)) / N (x 0) ^ 2) (x 0) :=
    (diffAt_deriv_of_cd2_dd ha (x 0)).hasDerivAt.div (diffAt_of_cd2_dd hN (x 0)).hasDerivAt hN0
  have hfun : HasDerivAt (fun t => 8 * (deriv a t / N t) * ((deriv a t / N t) ^ 2 + 3 * k))
      ((8 * ((deriv (deriv a) (x 0) * N (x 0) - deriv a (x 0) * deriv N (x 0)) / N (x 0) ^ 2)) *
          ((deriv a (x 0) / N (x 0)) ^ 2 + 3 * k) +
        (8 * (deriv a (x 0) / N (x 0))) *
          (2 * (deriv a (x 0) / N (x 0)) ^ 1 *
            ((deriv (deriv a) (x 0) * N (x 0) - deriv a (x 0) * deriv N (x 0)) / N (x 0) ^ 2)))
      (x 0) := by
    have h1 := hu.const_mul 8
    have h2 := (hu.pow 2).add_const (3 * k)
    convert h1.mul h2 using 1
  rw [flrwLapse_gaussBonnetDensity hx, hfun.deriv, iteratedDeriv_two_dd]
  field_simp [hN0, ha0]
  ring

end FLRWLapseEvaluations

end PseudoRiemannian
