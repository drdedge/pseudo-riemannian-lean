import PseudoRiemannian.Integral.ParamCalculus

/-!
# Palatini identity and first variation of the Einstein–Hilbert action

This file establishes the bulk + Palatini boundary first-variation formula for the
Einstein–Hilbert action on a smooth one-parameter family `fam : MetricFamily n`:

* `MetricFamily.deltaInv_eq`: `δg^{μν} = -∑_{α,β} g^{μα} g^{νβ} δg_{αβ}`.
* `MetricFamily.deltaVolDensity_eq`: `δ(√|det g|) = (1 / 2) √|det g| ∑_{α,β} g^{αβ} δg_{αβ}`.
* `MetricFamily.palatini_identity`:
  `δR_{σν} = ∑_ρ ∇_ρ (δΓ)^ρ_{σν} - ∑_ρ ∇_ν (δΓ)^ρ_{σρ}`.
* `MetricFamily.sum_inv_mul_deltaRicci_eq_div_palatiniVec`:
  `∑_{σ,ν} g^{σν} δR_{σν} = ∇_μ w^μ`.
* `MetricFamily.firstVariation_ehDensity`:
  `δ(√|det g| R) = -√|det g| ∑_{μ,ν} G^{μν} δg_{μν} + ∑_μ ∂_μ (√|det g| w^μ)`.
* `MetricFamily.firstVariation_ehBox`: box-integrated form via `integral_volDensity_divVector_box`.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

namespace MetricFamily

variable {n : ℕ} (fam : MetricFamily n)

/-- Inverse metric variation formula: `δg^{μν} = -∑_{α,β} g^{μα} g^{νβ} δg_{αβ}`. -/
theorem deltaInv_eq {x : Fin n → ℝ} (hx : x ∈ fam.domain) (hfam : fam.IsSmooth 1) (μ ν : Fin n) :
    fam.deltaInv μ ν x =
      -∑ α : Fin n, ∑ β : Fin n,
        (fam.atParam 0).inv x μ α * (fam.atParam 0).inv x ν β * fam.deltaVal α β x :=
  deriv_inv_eq (fun i j => fam.differentiableAt_param_val hx hfam i j)
    (fun i j => fam.differentiableAt_param_inv hx hfam i j)
    (fun lam => fam.det_ne_zero lam x hx) (fam.symm 0 x hx) μ ν

/-- Volume density variation formula:
`δ(√|det g|) = (1 / 2) * √|det g| * ∑_{α,β} g^{αβ} δg_{αβ}`. -/
theorem deltaVolDensity_eq {x : Fin n → ℝ} (hx : x ∈ fam.domain) (hfam : fam.IsSmooth 1) :
    fam.deltaVolDensity x =
      (1 / 2 : ℝ) * (fam.atParam 0).volDensity x *
        ∑ α : Fin n, ∑ β : Fin n, (fam.atParam 0).inv x α β * fam.deltaVal α β x :=
  deriv_sqrt_abs_det_eq (fun i j => fam.differentiableAt_param_val hx hfam i j)
    (fam.det_ne_zero 0 x hx) (fun i j => fam.deltaVal_symm hx i j)

/-- **Palatini identity** for the variation of the Ricci tensor:
`δR_{σν} = ∑_ρ ∇_ρ (δΓ)^ρ_{σν} - ∑_ρ ∇_ν (δΓ)^ρ_{σρ}`. -/
theorem palatini_identity {x : Fin n → ℝ} (hx : x ∈ fam.domain) (hfam : fam.IsSmooth 3)
    (σ ν : Fin n) :
    fam.deltaRicci σ ν x =
      (∑ ρ : Fin n, (fam.atParam 0).covDerivTensor12
        (fun y a b c => fam.deltaChristoffel a b c y) ρ ρ σ ν x) -
      (∑ ρ : Fin n, (fam.atParam 0).covDerivTensor12
        (fun y a b c => fam.deltaChristoffel a b c y) ν ρ σ ρ x) := by
  have hfam2 : fam.IsSmooth 2 := fun a b => (hfam a b).of_le (by norm_num)
  have h21 : (2 + 1 : WithTop ℕ∞) = 3 := by norm_num
  have hcomm : ∀ μ ρ α β : Fin n,
      deriv (fun lam => partialDeriv μ ((fam.atParam lam).christoffel ρ α β) x) 0 =
        partialDeriv μ (fam.deltaChristoffel ρ α β) x := fun μ ρ α β =>
    deriv_partialDeriv_eq_partialDeriv_deriv
      (f := fun lam y => (fam.atParam lam).christoffel ρ α β y)
      fam.isOpen_domain hx (fam.contDiffOn_joint_christoffel (k := 2) (h21.symm ▸ hfam) ρ α β) μ
  have hlhs :
      fam.deltaRicci σ ν x =
      (∑ ρ : Fin n, partialDeriv ρ (fam.deltaChristoffel ρ ν σ) x) -
      (∑ ρ : Fin n, partialDeriv ν (fam.deltaChristoffel ρ ρ σ) x) +
      (∑ ρ : Fin n, ∑ τ : Fin n, fam.deltaChristoffel ρ ρ τ x * (fam.atParam 0).christoffel τ ν σ x) +
      (∑ ρ : Fin n, ∑ τ : Fin n, (fam.atParam 0).christoffel ρ ρ τ x * fam.deltaChristoffel τ ν σ x) -
      (∑ ρ : Fin n, ∑ τ : Fin n, fam.deltaChristoffel ρ ν τ x * (fam.atParam 0).christoffel τ ρ σ x) -
      (∑ ρ : Fin n, ∑ τ : Fin n, (fam.atParam 0).christoffel ρ ν τ x * fam.deltaChristoffel τ ρ σ x) := by
    have hdiff_ρ : ∀ ρ ∈ (Finset.univ : Finset (Fin n)),
        DifferentiableAt ℝ (fun lam => (fam.atParam lam).riemann ρ σ ρ ν x) 0 := fun ρ _ => by
      unfold MetricField.riemann
      exact (((fam.differentiableAt_param_partialDeriv_christoffel hx hfam ρ ρ ν σ).sub
        (fam.differentiableAt_param_partialDeriv_christoffel hx hfam ν ρ ρ σ)).add
        (DifferentiableAt.fun_sum fun τ _ =>
          (fam.differentiableAt_param_christoffel hx hfam2 ρ ρ τ).fun_mul
            (fam.differentiableAt_param_christoffel hx hfam2 τ ν σ))).sub
        (DifferentiableAt.fun_sum fun τ _ =>
          (fam.differentiableAt_param_christoffel hx hfam2 ρ ν τ).fun_mul
            (fam.differentiableAt_param_christoffel hx hfam2 τ ρ σ))
    have hterm : ∀ ρ : Fin n,
        deriv (fun lam => (fam.atParam lam).riemann ρ σ ρ ν x) 0 =
        partialDeriv ρ (fam.deltaChristoffel ρ ν σ) x -
        partialDeriv ν (fam.deltaChristoffel ρ ρ σ) x +
        (∑ τ : Fin n, (fam.deltaChristoffel ρ ρ τ x * (fam.atParam 0).christoffel τ ν σ x +
          (fam.atParam 0).christoffel ρ ρ τ x * fam.deltaChristoffel τ ν σ x)) -
        (∑ τ : Fin n, (fam.deltaChristoffel ρ ν τ x * (fam.atParam 0).christoffel τ ρ σ x +
          (fam.atParam 0).christoffel ρ ν τ x * fam.deltaChristoffel τ ρ σ x)) := by
      intro ρ
      unfold MetricField.riemann
      have hd1 := fam.differentiableAt_param_partialDeriv_christoffel hx hfam ρ ρ ν σ
      have hd2 := fam.differentiableAt_param_partialDeriv_christoffel hx hfam ν ρ ρ σ
      have hd3 : DifferentiableAt ℝ (fun lam =>
          ∑ τ : Fin n, (fam.atParam lam).christoffel ρ ρ τ x * (fam.atParam lam).christoffel τ ν σ x) 0 :=
        DifferentiableAt.fun_sum fun τ _ =>
          (fam.differentiableAt_param_christoffel hx hfam2 ρ ρ τ).fun_mul
            (fam.differentiableAt_param_christoffel hx hfam2 τ ν σ)
      have hd4 : DifferentiableAt ℝ (fun lam =>
          ∑ τ : Fin n, (fam.atParam lam).christoffel ρ ν τ x * (fam.atParam lam).christoffel τ ρ σ x) 0 :=
        DifferentiableAt.fun_sum fun τ _ =>
          (fam.differentiableAt_param_christoffel hx hfam2 ρ ν τ).fun_mul
            (fam.differentiableAt_param_christoffel hx hfam2 τ ρ σ)
      rw [deriv_fun_sub ((hd1.fun_sub hd2).fun_add hd3) hd4,
        deriv_fun_add (hd1.fun_sub hd2) hd3, deriv_fun_sub hd1 hd2,
        hcomm ρ ρ ν σ, hcomm ν ρ ρ σ,
        deriv_fun_sum fun τ _ =>
          (fam.differentiableAt_param_christoffel hx hfam2 ρ ρ τ).fun_mul
            (fam.differentiableAt_param_christoffel hx hfam2 τ ν σ),
        deriv_fun_sum fun τ _ =>
          (fam.differentiableAt_param_christoffel hx hfam2 ρ ν τ).fun_mul
            (fam.differentiableAt_param_christoffel hx hfam2 τ ρ σ)]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun τ _ =>
          deriv_fun_mul (fam.differentiableAt_param_christoffel hx hfam2 ρ ρ τ)
            (fam.differentiableAt_param_christoffel hx hfam2 τ ν σ)
      · refine Finset.sum_congr rfl fun τ _ =>
          deriv_fun_mul (fam.differentiableAt_param_christoffel hx hfam2 ρ ν τ)
            (fam.differentiableAt_param_christoffel hx hfam2 τ ρ σ)
    unfold deltaRicci paramDeriv MetricField.ricci
    rw [deriv_fun_sum hdiff_ρ]
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [hlhs]
  unfold MetricField.covDerivTensor12
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ ρ : Fin n, partialDeriv ρ (fam.deltaChristoffel ρ ν σ) x) =
      ∑ ρ : Fin n, partialDeriv ρ (fam.deltaChristoffel ρ σ ν) x :=
    Finset.sum_congr rfl fun ρ _ =>
      partialDeriv_congr_on ρ fam.isOpen_domain hx (fun y hy => fam.deltaChristoffel_symm hy ρ ν σ)
  have h2 : (∑ ρ : Fin n, partialDeriv ν (fam.deltaChristoffel ρ ρ σ) x) =
      ∑ ρ : Fin n, partialDeriv ν (fam.deltaChristoffel ρ σ ρ) x :=
    Finset.sum_congr rfl fun ρ _ =>
      partialDeriv_congr_on ν fam.isOpen_domain hx (fun y hy => fam.deltaChristoffel_symm hy ρ ρ σ)
  have h3 : (∑ ρ : Fin n, ∑ τ : Fin n, fam.deltaChristoffel ρ ρ τ x * (fam.atParam 0).christoffel τ ν σ x) =
      ∑ ρ : Fin n, ∑ τ : Fin n, (fam.atParam 0).christoffel τ ν σ x * fam.deltaChristoffel ρ τ ρ x :=
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ => by
      rw [fam.deltaChristoffel_symm hx ρ ρ τ]; ring
  have h4 : (∑ ρ : Fin n, ∑ τ : Fin n, (fam.atParam 0).christoffel ρ ρ τ x * fam.deltaChristoffel τ ν σ x) =
      ∑ ρ : Fin n, ∑ τ : Fin n, (fam.atParam 0).christoffel ρ ρ τ x * fam.deltaChristoffel τ σ ν x :=
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ => by
      rw [fam.deltaChristoffel_symm hx τ ν σ]
  have h5 : (∑ ρ : Fin n, ∑ τ : Fin n, fam.deltaChristoffel ρ ν τ x * (fam.atParam 0).christoffel τ ρ σ x) =
      ∑ ρ : Fin n, ∑ τ : Fin n, (fam.atParam 0).christoffel τ ρ σ x * fam.deltaChristoffel ρ τ ν x :=
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ => by
      rw [fam.deltaChristoffel_symm hx ρ ν τ]; ring
  have h6 : (∑ ρ : Fin n, ∑ τ : Fin n, (fam.atParam 0).christoffel ρ ν τ x * fam.deltaChristoffel τ ρ σ x) =
      ∑ ρ : Fin n, ∑ τ : Fin n, (fam.atParam 0).christoffel ρ ν τ x * fam.deltaChristoffel τ σ ρ x :=
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ => by
      rw [fam.deltaChristoffel_symm hx τ ρ σ]
  have h7 : (∑ ρ : Fin n, ∑ τ : Fin n, (fam.atParam 0).christoffel τ ρ ν x * fam.deltaChristoffel ρ σ τ x) =
      ∑ ρ : Fin n, ∑ τ : Fin n, (fam.atParam 0).christoffel τ ν ρ x * fam.deltaChristoffel ρ σ τ x :=
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ => by
      rw [(fam.atParam 0).christoffel_symm hx τ ρ ν]
  rw [h1, h2, h3, h4, h5, h6, h7]; ring

/-- Contracted Palatini identity: `∑_{σ,ν} g^{σν} δR_{σν} = ∇_μ w^μ`. -/
theorem sum_inv_mul_deltaRicci_eq_div_palatiniVec {x : Fin n → ℝ} (hx : x ∈ fam.domain)
    (hfam : fam.IsSmooth 3) :
    (∑ σ : Fin n, ∑ ν : Fin n, (fam.atParam 0).inv x σ ν * fam.deltaRicci σ ν x) =
      (fam.atParam 0).divVector (fun y μ => fam.palatiniVec μ y) x := by
  have hg1 : (fam.atParam 0).IsSmooth 1 :=
    fun a b => (fam.atParam_isSmooth hfam 0 a b).of_le (by norm_num)
  have hδΓ_diff : ∀ ρ μ ν : Fin n, DifferentiableAt ℝ (fam.deltaChristoffel ρ μ ν) x :=
    fun ρ μ ν => differentiableAt_of_contDiffOn fam.isOpen_domain hx le_rfl
      (fam.contDiffOn_deltaChristoffel hfam ρ μ ν)
  have hdiv1 :
      (∑ μ : Fin n, partialDeriv μ (fun y =>
        ∑ α : Fin n, ∑ β : Fin n, (fam.atParam 0).inv y α β * fam.deltaChristoffel μ α β y) x) =
      (∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        (fam.atParam 0).inv x α β * partialDeriv μ (fam.deltaChristoffel μ α β) x) -
      2 * (∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ τ : Fin n,
        (fam.atParam 0).inv x α β * ((fam.atParam 0).christoffel τ μ α x * fam.deltaChristoffel μ τ β x)) := by
    have hpd : ∀ μ : Fin n,
        partialDeriv μ (fun y => ∑ α : Fin n, ∑ β : Fin n, (fam.atParam 0).inv y α β * fam.deltaChristoffel μ α β y) x =
        (∑ α : Fin n, ∑ β : Fin n, partialDeriv μ (fun y => (fam.atParam 0).inv y α β) x * fam.deltaChristoffel μ α β x) +
        (∑ α : Fin n, ∑ β : Fin n, (fam.atParam 0).inv x α β * partialDeriv μ (fam.deltaChristoffel μ α β) x) := by
      intro μ
      rw [partialDeriv_sum Finset.univ μ fun α _ => DifferentiableAt.fun_sum fun β _ =>
        ((fam.atParam 0).differentiableAt_inv hx le_rfl hg1 α β).fun_mul (hδΓ_diff μ α β),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [partialDeriv_sum Finset.univ μ fun β _ =>
        ((fam.atParam 0).differentiableAt_inv hx le_rfl hg1 α β).fun_mul (hδΓ_diff μ α β),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ =>
        partialDeriv_mul μ ((fam.atParam 0).differentiableAt_inv hx le_rfl hg1 α β) (hδΓ_diff μ α β)
    simp_rw [hpd, Finset.sum_add_distrib]
    have hinv_term :
        (∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          partialDeriv μ (fun y => (fam.atParam 0).inv y α β) x * fam.deltaChristoffel μ α β x) =
        -2 * (∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ τ : Fin n,
          (fam.atParam 0).inv x α β * ((fam.atParam 0).christoffel τ μ α x * fam.deltaChristoffel μ τ β x)) := by
      have hexp : ∀ μ α β : Fin n,
          partialDeriv μ (fun y => (fam.atParam 0).inv y α β) x * fam.deltaChristoffel μ α β x =
          -(∑ τ : Fin n, (fam.atParam 0).christoffel α μ τ x * (fam.atParam 0).inv x τ β * fam.deltaChristoffel μ α β x) -
          (∑ τ : Fin n, (fam.atParam 0).christoffel β μ τ x * (fam.atParam 0).inv x α τ * fam.deltaChristoffel μ α β x) := by
        intro μ α β
        rw [(fam.atParam 0).partialDeriv_inv_eq_christoffel hx hg1 μ α β]
        simp only [sub_mul, neg_mul, Finset.sum_mul]
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      have ht1 :
          (∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ τ : Fin n,
            (fam.atParam 0).christoffel α μ τ x * (fam.atParam 0).inv x τ β * fam.deltaChristoffel μ α β x) =
          ∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ τ : Fin n,
            (fam.atParam 0).inv x α β * ((fam.atParam 0).christoffel τ μ α x * fam.deltaChristoffel μ τ β x) := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        calc
          ∑ α : Fin n, ∑ β : Fin n, ∑ τ : Fin n,
              (fam.atParam 0).christoffel α μ τ x * (fam.atParam 0).inv x τ β * fam.deltaChristoffel μ α β x
            = ∑ α : Fin n, ∑ τ : Fin n, ∑ β : Fin n,
              (fam.atParam 0).christoffel α μ τ x * (fam.atParam 0).inv x τ β * fam.deltaChristoffel μ α β x :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ τ : Fin n, ∑ α : Fin n, ∑ β : Fin n,
              (fam.atParam 0).christoffel α μ τ x * (fam.atParam 0).inv x τ β * fam.deltaChristoffel μ α β x := Finset.sum_comm
          _ = ∑ τ : Fin n, ∑ β : Fin n, ∑ α : Fin n,
              (fam.atParam 0).christoffel α μ τ x * (fam.atParam 0).inv x τ β * fam.deltaChristoffel μ α β x :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ α : Fin n, ∑ β : Fin n, ∑ τ : Fin n,
              (fam.atParam 0).inv x α β * ((fam.atParam 0).christoffel τ μ α x * fam.deltaChristoffel μ τ β x) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => by ring
      have ht2 :
          (∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ τ : Fin n,
            (fam.atParam 0).christoffel β μ τ x * (fam.atParam 0).inv x α τ * fam.deltaChristoffel μ α β x) =
          ∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ τ : Fin n,
            (fam.atParam 0).inv x α β * ((fam.atParam 0).christoffel τ μ α x * fam.deltaChristoffel μ τ β x) := by
        rw [← ht1]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
          Finset.sum_congr rfl fun τ _ => by
            rw [(fam.atParam 0).inv_symm_apply hx β τ, fam.deltaChristoffel_symm hx μ β α]
      rw [ht1, ht2]; ring
    rw [hinv_term]; ring
  have hdiv2 :
      (∑ μ : Fin n, partialDeriv μ (fun y =>
        ∑ α : Fin n, ∑ β : Fin n, (fam.atParam 0).inv y μ β * fam.deltaChristoffel α α β y) x) =
      (∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        (fam.atParam 0).inv x μ β * partialDeriv μ (fam.deltaChristoffel α α β) x) -
      (∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ τ : Fin n,
        (fam.atParam 0).christoffel μ μ τ x * (fam.atParam 0).inv x τ β * fam.deltaChristoffel α α β x) -
      (∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ τ : Fin n,
        (fam.atParam 0).christoffel β μ τ x * (fam.atParam 0).inv x μ τ * fam.deltaChristoffel α α β x) := by
    have hpd : ∀ μ : Fin n,
        partialDeriv μ (fun y => ∑ α : Fin n, ∑ β : Fin n, (fam.atParam 0).inv y μ β * fam.deltaChristoffel α α β y) x =
        (∑ α : Fin n, ∑ β : Fin n, partialDeriv μ (fun y => (fam.atParam 0).inv y μ β) x * fam.deltaChristoffel α α β x) +
        (∑ α : Fin n, ∑ β : Fin n, (fam.atParam 0).inv x μ β * partialDeriv μ (fam.deltaChristoffel α α β) x) := by
      intro μ
      rw [partialDeriv_sum Finset.univ μ fun α _ => DifferentiableAt.fun_sum fun β _ =>
        ((fam.atParam 0).differentiableAt_inv hx le_rfl hg1 μ β).fun_mul (hδΓ_diff α α β),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [partialDeriv_sum Finset.univ μ fun β _ =>
        ((fam.atParam 0).differentiableAt_inv hx le_rfl hg1 μ β).fun_mul (hδΓ_diff α α β),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ =>
        partialDeriv_mul μ ((fam.atParam 0).differentiableAt_inv hx le_rfl hg1 μ β) (hδΓ_diff α α β)
    simp_rw [hpd, Finset.sum_add_distrib]
    have hexp : ∀ μ α β : Fin n,
        partialDeriv μ (fun y => (fam.atParam 0).inv y μ β) x * fam.deltaChristoffel α α β x =
        -(∑ τ : Fin n, (fam.atParam 0).christoffel μ μ τ x * (fam.atParam 0).inv x τ β * fam.deltaChristoffel α α β x) -
        (∑ τ : Fin n, (fam.atParam 0).christoffel β μ τ x * (fam.atParam 0).inv x μ τ * fam.deltaChristoffel α α β x) := by
      intro μ α β
      rw [(fam.atParam 0).partialDeriv_inv_eq_christoffel hx hg1 μ μ β]
      simp only [sub_mul, neg_mul, Finset.sum_mul]
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring
  have hrhs :
      (fam.atParam 0).divVector (fun y μ => fam.palatiniVec μ y) x =
      (∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        (fam.atParam 0).inv x α β * partialDeriv μ (fam.deltaChristoffel μ α β) x) -
      (∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        (fam.atParam 0).inv x μ β * partialDeriv μ (fam.deltaChristoffel α α β) x) +
      (∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ τ : Fin n,
        (fam.atParam 0).inv x α β * ((fam.atParam 0).christoffel μ μ τ x * fam.deltaChristoffel τ α β x)) -
      2 * (∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ τ : Fin n,
        (fam.atParam 0).inv x α β * ((fam.atParam 0).christoffel τ μ α x * fam.deltaChristoffel μ τ β x)) +
      (∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ τ : Fin n,
        (fam.atParam 0).christoffel β μ τ x * (fam.atParam 0).inv x μ τ * fam.deltaChristoffel α α β x) := by
    unfold MetricField.divVector MetricField.covDerivVector
    rw [Finset.sum_add_distrib]
    have hpd_split :
        (∑ μ : Fin n, partialDeriv μ (fam.palatiniVec μ) x) =
        (∑ μ : Fin n, partialDeriv μ (fun y =>
          ∑ α : Fin n, ∑ β : Fin n, (fam.atParam 0).inv y α β * fam.deltaChristoffel μ α β y) x) -
        (∑ μ : Fin n, partialDeriv μ (fun y =>
          ∑ α : Fin n, ∑ β : Fin n, (fam.atParam 0).inv y μ β * fam.deltaChristoffel α α β y) x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      unfold palatiniVec
      exact partialDeriv_sub μ
        (DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
          ((fam.atParam 0).differentiableAt_inv hx le_rfl hg1 α β).fun_mul (hδΓ_diff μ α β))
        (DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
          ((fam.atParam 0).differentiableAt_inv hx le_rfl hg1 μ β).fun_mul (hδΓ_diff α α β))
    have hconn :
        (∑ μ : Fin n, ∑ τ : Fin n, (fam.atParam 0).christoffel μ μ τ x * fam.palatiniVec τ x) =
        (∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ τ : Fin n,
          (fam.atParam 0).inv x α β * ((fam.atParam 0).christoffel μ μ τ x * fam.deltaChristoffel τ α β x)) -
        (∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ τ : Fin n,
          (fam.atParam 0).christoffel μ μ τ x * (fam.atParam 0).inv x τ β * fam.deltaChristoffel α α β x) := by
      unfold palatiniVec
      simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
      refine congrArg₂ (· - ·) ?_ ?_
      · refine Finset.sum_congr rfl fun μ _ => ?_
        calc
          ∑ τ : Fin n, ∑ α : Fin n, ∑ β : Fin n,
              (fam.atParam 0).christoffel μ μ τ x * ((fam.atParam 0).inv x α β * fam.deltaChristoffel τ α β x)
            = ∑ α : Fin n, ∑ τ : Fin n, ∑ β : Fin n,
              (fam.atParam 0).christoffel μ μ τ x * ((fam.atParam 0).inv x α β * fam.deltaChristoffel τ α β x) := Finset.sum_comm
          _ = ∑ α : Fin n, ∑ β : Fin n, ∑ τ : Fin n,
              (fam.atParam 0).inv x α β * ((fam.atParam 0).christoffel μ μ τ x * fam.deltaChristoffel τ α β x) :=
              Finset.sum_congr rfl fun _ _ => by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · refine Finset.sum_congr rfl fun μ _ => ?_
        calc
          ∑ τ : Fin n, ∑ α : Fin n, ∑ β : Fin n,
              (fam.atParam 0).christoffel μ μ τ x * ((fam.atParam 0).inv x τ β * fam.deltaChristoffel α α β x)
            = ∑ α : Fin n, ∑ τ : Fin n, ∑ β : Fin n,
              (fam.atParam 0).christoffel μ μ τ x * ((fam.atParam 0).inv x τ β * fam.deltaChristoffel α α β x) := Finset.sum_comm
          _ = ∑ α : Fin n, ∑ β : Fin n, ∑ τ : Fin n,
              (fam.atParam 0).christoffel μ μ τ x * (fam.atParam 0).inv x τ β * fam.deltaChristoffel α α β x :=
              Finset.sum_congr rfl fun _ _ => by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hpd_split, hdiv1, hdiv2, hconn]; ring
  rw [hrhs]
  simp_rw [fam.palatini_identity hx hfam]
  unfold MetricField.covDerivTensor12
  simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hL1 :
      (∑ σ : Fin n, ∑ ν : Fin n, ∑ ρ : Fin n, (fam.atParam 0).inv x σ ν * partialDeriv ρ (fam.deltaChristoffel ρ σ ν) x) =
      ∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, (fam.atParam 0).inv x α β * partialDeriv μ (fam.deltaChristoffel μ α β) x := by
    rw [Finset.sum_comm]
    calc
      ∑ ν : Fin n, ∑ σ : Fin n, ∑ ρ : Fin n, (fam.atParam 0).inv x σ ν * partialDeriv ρ (fam.deltaChristoffel ρ σ ν) x
        = ∑ ν : Fin n, ∑ ρ : Fin n, ∑ σ : Fin n, (fam.atParam 0).inv x σ ν * partialDeriv ρ (fam.deltaChristoffel ρ σ ν) x :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ ρ : Fin n, ∑ ν : Fin n, ∑ σ : Fin n, (fam.atParam 0).inv x σ ν * partialDeriv ρ (fam.deltaChristoffel ρ σ ν) x :=
          Finset.sum_comm
      _ = ∑ ρ : Fin n, ∑ σ : Fin n, ∑ ν : Fin n, (fam.atParam 0).inv x σ ν * partialDeriv ρ (fam.deltaChristoffel ρ σ ν) x :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hL2 :
      (∑ σ : Fin n, ∑ ν : Fin n, ∑ ρ : Fin n, (fam.atParam 0).inv x σ ν * partialDeriv ν (fam.deltaChristoffel ρ σ ρ) x) =
      ∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, (fam.atParam 0).inv x μ β * partialDeriv μ (fam.deltaChristoffel α α β) x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [(fam.atParam 0).inv_symm_apply hx β μ,
      partialDeriv_congr_on μ fam.isOpen_domain hx (fun y hy => fam.deltaChristoffel_symm hy α β α)]
  have hL3 :
      (∑ σ : Fin n, ∑ ν : Fin n, ∑ ρ : Fin n, ∑ τ : Fin n,
        (fam.atParam 0).inv x σ ν * ((fam.atParam 0).christoffel ρ ρ τ x * fam.deltaChristoffel τ σ ν x)) =
      ∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ τ : Fin n,
        (fam.atParam 0).inv x α β * ((fam.atParam 0).christoffel μ μ τ x * fam.deltaChristoffel τ α β x) := by
    calc
      ∑ σ : Fin n, ∑ ν : Fin n, ∑ ρ : Fin n, ∑ τ : Fin n,
          (fam.atParam 0).inv x σ ν * ((fam.atParam 0).christoffel ρ ρ τ x * fam.deltaChristoffel τ σ ν x)
        = ∑ σ : Fin n, ∑ ρ : Fin n, ∑ ν : Fin n, ∑ τ : Fin n,
          (fam.atParam 0).inv x σ ν * ((fam.atParam 0).christoffel ρ ρ τ x * fam.deltaChristoffel τ σ ν x) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ ρ : Fin n, ∑ σ : Fin n, ∑ ν : Fin n, ∑ τ : Fin n,
          (fam.atParam 0).inv x σ ν * ((fam.atParam 0).christoffel ρ ρ τ x * fam.deltaChristoffel τ σ ν x) := Finset.sum_comm
  have hL4 :
      (∑ σ : Fin n, ∑ ν : Fin n, ∑ ρ : Fin n, ∑ τ : Fin n,
        (fam.atParam 0).inv x σ ν * ((fam.atParam 0).christoffel τ ρ σ x * fam.deltaChristoffel ρ τ ν x)) =
      ∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ τ : Fin n,
        (fam.atParam 0).inv x α β * ((fam.atParam 0).christoffel τ μ α x * fam.deltaChristoffel μ τ β x) := by
    calc
      ∑ σ : Fin n, ∑ ν : Fin n, ∑ ρ : Fin n, ∑ τ : Fin n,
          (fam.atParam 0).inv x σ ν * ((fam.atParam 0).christoffel τ ρ σ x * fam.deltaChristoffel ρ τ ν x)
        = ∑ σ : Fin n, ∑ ρ : Fin n, ∑ ν : Fin n, ∑ τ : Fin n,
          (fam.atParam 0).inv x σ ν * ((fam.atParam 0).christoffel τ ρ σ x * fam.deltaChristoffel ρ τ ν x) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ ρ : Fin n, ∑ σ : Fin n, ∑ ν : Fin n, ∑ τ : Fin n,
          (fam.atParam 0).inv x σ ν * ((fam.atParam 0).christoffel τ ρ σ x * fam.deltaChristoffel ρ τ ν x) := Finset.sum_comm
  have hL5 :
      (∑ σ : Fin n, ∑ ν : Fin n, ∑ ρ : Fin n, ∑ τ : Fin n,
        (fam.atParam 0).inv x σ ν * ((fam.atParam 0).christoffel τ ρ ν x * fam.deltaChristoffel ρ σ τ x)) =
      ∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ τ : Fin n,
        (fam.atParam 0).inv x α β * ((fam.atParam 0).christoffel τ μ α x * fam.deltaChristoffel μ τ β x) := by
    rw [← hL4, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun σ _ =>
      Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ => by
        rw [(fam.atParam 0).inv_symm_apply hx σ ν, fam.deltaChristoffel_symm hx ρ σ τ]
  have hL6 :
      (∑ σ : Fin n, ∑ ν : Fin n, ∑ ρ : Fin n, ∑ τ : Fin n,
        (fam.atParam 0).inv x σ ν * ((fam.atParam 0).christoffel ρ ν τ x * fam.deltaChristoffel τ σ ρ x)) =
      ∑ σ : Fin n, ∑ ν : Fin n, ∑ ρ : Fin n, ∑ τ : Fin n,
        (fam.atParam 0).inv x σ ν * ((fam.atParam 0).christoffel τ ν ρ x * fam.deltaChristoffel ρ σ τ x) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hL7 :
      (∑ σ : Fin n, ∑ ν : Fin n, ∑ ρ : Fin n, ∑ τ : Fin n,
        (fam.atParam 0).inv x σ ν * ((fam.atParam 0).christoffel τ ν σ x * fam.deltaChristoffel ρ τ ρ x)) =
      ∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ τ : Fin n,
        (fam.atParam 0).christoffel β μ τ x * (fam.atParam 0).inv x μ τ * fam.deltaChristoffel α α β x := by
    calc
      ∑ σ : Fin n, ∑ ν : Fin n, ∑ ρ : Fin n, ∑ τ : Fin n,
          (fam.atParam 0).inv x σ ν * ((fam.atParam 0).christoffel τ ν σ x * fam.deltaChristoffel ρ τ ρ x)
        = ∑ ν : Fin n, ∑ σ : Fin n, ∑ ρ : Fin n, ∑ τ : Fin n,
          (fam.atParam 0).inv x σ ν * ((fam.atParam 0).christoffel τ ν σ x * fam.deltaChristoffel ρ τ ρ x) := Finset.sum_comm
      _ = ∑ ν : Fin n, ∑ ρ : Fin n, ∑ σ : Fin n, ∑ τ : Fin n,
          (fam.atParam 0).inv x σ ν * ((fam.atParam 0).christoffel τ ν σ x * fam.deltaChristoffel ρ τ ρ x) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ ν : Fin n, ∑ ρ : Fin n, ∑ τ : Fin n, ∑ σ : Fin n,
          (fam.atParam 0).inv x σ ν * ((fam.atParam 0).christoffel τ ν σ x * fam.deltaChristoffel ρ τ ρ x) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ τ : Fin n,
          (fam.atParam 0).christoffel β μ τ x * (fam.atParam 0).inv x μ τ * fam.deltaChristoffel α α β x :=
          Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ =>
            Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun τ _ => by
              rw [(fam.atParam 0).inv_symm_apply hx τ μ, fam.deltaChristoffel_symm hx α β α]; ring
  rw [hL1, hL2, hL3, hL4, hL5, hL6, hL7]
  simp only [← Finset.mul_sum]
  ring

/-- **First variation of the Einstein–Hilbert density**:
`δ(√|det g| R) = -√|det g| ∑_{μ,ν} G^{μν} δg_{μν} + ∑_μ ∂_μ (√|det g| w^μ)`. -/
theorem firstVariation_ehDensity {x : Fin n → ℝ} (hx : x ∈ fam.domain) (hfam : fam.IsSmooth 3) :
    deriv (fun lam => (fam.atParam lam).volDensity x * (fam.atParam lam).scalarCurvature x) 0 =
      -(fam.atParam 0).volDensity x *
        (∑ μ : Fin n, ∑ ν : Fin n, (fam.atParam 0).einsteinUpper μ ν x * fam.deltaVal μ ν x) +
      ∑ μ : Fin n, partialDeriv μ (fun y => (fam.atParam 0).volDensity y * fam.palatiniVec μ y) x := by
  have hfam1 : fam.IsSmooth 1 := fun a b => (hfam a b).of_le (by norm_num)
  have hg1 : (fam.atParam 0).IsSmooth 1 := fam.atParam_isSmooth hfam1 0
  have hR_diff : DifferentiableAt ℝ (fun lam => (fam.atParam lam).scalarCurvature x) 0 :=
    DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.fun_sum fun ν _ =>
      (fam.differentiableAt_param_inv hx hfam1 σ ν).fun_mul
        (fam.differentiableAt_param_ricci hx hfam σ ν)
  have hδR :
      deriv (fun lam => (fam.atParam lam).scalarCurvature x) 0 =
      (∑ σ : Fin n, ∑ ν : Fin n, fam.deltaInv σ ν x * (fam.atParam 0).ricci σ ν x) +
      (∑ σ : Fin n, ∑ ν : Fin n, (fam.atParam 0).inv x σ ν * fam.deltaRicci σ ν x) := by
    unfold MetricField.scalarCurvature
    rw [deriv_fun_sum fun σ _ => DifferentiableAt.fun_sum fun ν _ =>
      (fam.differentiableAt_param_inv hx hfam1 σ ν).fun_mul
        (fam.differentiableAt_param_ricci hx hfam σ ν),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [deriv_fun_sum fun ν _ =>
      (fam.differentiableAt_param_inv hx hfam1 σ ν).fun_mul
        (fam.differentiableAt_param_ricci hx hfam σ ν),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ =>
      deriv_fun_mul (fam.differentiableAt_param_inv hx hfam1 σ ν)
        (fam.differentiableAt_param_ricci hx hfam σ ν)
  have hinv_sum :
      (∑ σ : Fin n, ∑ ν : Fin n, fam.deltaInv σ ν x * (fam.atParam 0).ricci σ ν x) =
      -(∑ μ : Fin n, ∑ ν : Fin n,
        (∑ α : Fin n, ∑ β : Fin n,
          (fam.atParam 0).inv x μ α * (fam.atParam 0).inv x ν β * (fam.atParam 0).ricci α β x) *
          fam.deltaVal μ ν x) := by
    simp_rw [fam.deltaInv_eq hx hfam1, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    congr 1
    calc
      ∑ σ : Fin n, ∑ ν : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          (fam.atParam 0).inv x σ α * (fam.atParam 0).inv x ν β * fam.deltaVal α β x *
            (fam.atParam 0).ricci σ ν x
        = ∑ σ : Fin n, ∑ α : Fin n, ∑ ν : Fin n, ∑ β : Fin n,
          (fam.atParam 0).inv x σ α * (fam.atParam 0).inv x ν β * fam.deltaVal α β x *
            (fam.atParam 0).ricci σ ν x := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ α : Fin n, ∑ σ : Fin n, ∑ ν : Fin n, ∑ β : Fin n,
          (fam.atParam 0).inv x σ α * (fam.atParam 0).inv x ν β * fam.deltaVal α β x *
            (fam.atParam 0).ricci σ ν x := Finset.sum_comm
      _ = ∑ α : Fin n, ∑ σ : Fin n, ∑ β : Fin n, ∑ ν : Fin n,
          (fam.atParam 0).inv x σ α * (fam.atParam 0).inv x ν β * fam.deltaVal α β x *
            (fam.atParam 0).ricci σ ν x :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ α : Fin n, ∑ β : Fin n, ∑ σ : Fin n, ∑ ν : Fin n,
          (fam.atParam 0).inv x σ α * (fam.atParam 0).inv x ν β * fam.deltaVal α β x *
            (fam.atParam 0).ricci σ ν x := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ μ : Fin n, ∑ ν : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          (fam.atParam 0).inv x μ α * (fam.atParam 0).inv x ν β * (fam.atParam 0).ricci α β x *
            fam.deltaVal μ ν x := by
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
            Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          rw [(fam.atParam 0).inv_symm_apply hx α μ, (fam.atParam 0).inv_symm_apply hx β ν]; ring
  have heinstein : ∀ μ ν : Fin n,
      (fam.atParam 0).einsteinUpper μ ν x =
        (∑ α : Fin n, ∑ β : Fin n,
          (fam.atParam 0).inv x μ α * (fam.atParam 0).inv x ν β * (fam.atParam 0).ricci α β x) -
        (1 / 2 : ℝ) * (fam.atParam 0).scalarCurvature x * (fam.atParam 0).inv x μ ν := by
    intro μ ν
    unfold MetricField.einsteinUpper MetricField.einstein
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    calc
      ∑ α : Fin n, ∑ β : Fin n, (fam.atParam 0).inv x μ α * (fam.atParam 0).inv x ν β *
          ((1 / 2 : ℝ) * (fam.atParam 0).scalarCurvature x * (fam.atParam 0).val x α β)
        = (1 / 2 : ℝ) * (fam.atParam 0).scalarCurvature x *
            ∑ α : Fin n, (fam.atParam 0).inv x μ α *
              ∑ β : Fin n, (fam.atParam 0).val x α β * (fam.atParam 0).inv x β ν := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => by
            rw [(fam.atParam 0).inv_symm_apply hx ν β]; ring
      _ = (1 / 2 : ℝ) * (fam.atParam 0).scalarCurvature x *
            ∑ α : Fin n, (fam.atParam 0).inv x μ α * (if α = ν then (1 : ℝ) else 0) := by
          congr 1
          exact Finset.sum_congr rfl fun α _ => by rw [(fam.atParam 0).sum_mul_inv hx α ν]
      _ = (1 / 2 : ℝ) * (fam.atParam 0).scalarCurvature x * (fam.atParam 0).inv x μ ν := by simp
  have hbulk :
      fam.deltaVolDensity x * (fam.atParam 0).scalarCurvature x +
      (fam.atParam 0).volDensity x *
        (∑ σ : Fin n, ∑ ν : Fin n, fam.deltaInv σ ν x * (fam.atParam 0).ricci σ ν x) =
      -(fam.atParam 0).volDensity x *
        (∑ μ : Fin n, ∑ ν : Fin n, (fam.atParam 0).einsteinUpper μ ν x * fam.deltaVal μ ν x) := by
    rw [fam.deltaVolDensity_eq hx hfam1, hinv_sum]
    simp_rw [heinstein, sub_mul, Finset.sum_sub_distrib]
    have hfactor :
        (∑ μ : Fin n, ∑ ν : Fin n,
          (1 / 2 : ℝ) * (fam.atParam 0).scalarCurvature x * (fam.atParam 0).inv x μ ν * fam.deltaVal μ ν x) =
        (1 / 2 : ℝ) * (fam.atParam 0).scalarCurvature x *
          ∑ μ : Fin n, ∑ ν : Fin n, (fam.atParam 0).inv x μ ν * fam.deltaVal μ ν x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => by ring
    rw [hfactor]; ring
  have hdiv_term :
      (fam.atParam 0).volDensity x *
        (∑ σ : Fin n, ∑ ν : Fin n, (fam.atParam 0).inv x σ ν * fam.deltaRicci σ ν x) =
      ∑ μ : Fin n, partialDeriv μ (fun y => (fam.atParam 0).volDensity y * fam.palatiniVec μ y) x := by
    rw [fam.sum_inv_mul_deltaRicci_eq_div_palatiniVec hx hfam]
    exact (fam.atParam 0).volDensity_mul_divVector hx hg1 fun μ =>
      differentiableAt_of_contDiffOn fam.isOpen_domain hx le_rfl (fam.contDiffOn_palatiniVec hfam μ)
  rw [deriv_fun_mul (fam.differentiableAt_param_volDensity hx hfam1) hR_diff, hδR, mul_add]
  have hvol_eq : deriv (fun lam => (fam.atParam lam).volDensity x) 0 = fam.deltaVolDensity x := rfl
  rw [hvol_eq, ← add_assoc, hbulk, hdiv_term]

/-- **Box-integrated first variation of the Einstein–Hilbert action**:
for a jointly `C^3` metric family on a coordinate box `Set.Icc a b ⊆ fam.domain`, the integral
of `δ(√|det g| R)` splits into the bulk Einstein-tensor variation plus the signed sum of
Palatini boundary face integrals. -/
theorem firstVariation_ehBox {n : ℕ} (fam : MetricFamily (n + 1))
    {a b : Fin (n + 1) → ℝ} (hle : a ≤ b) (hbox : Set.Icc a b ⊆ fam.domain)
    (hfam : fam.IsSmooth 3) :
    (∫ x in Set.Icc a b,
      deriv (fun lam => (fam.atParam lam).volDensity x * (fam.atParam lam).scalarCurvature x) 0) =
    (∫ x in Set.Icc a b,
      -(fam.atParam 0).volDensity x *
        (∑ μ : Fin (n + 1), ∑ ν : Fin (n + 1),
          (fam.atParam 0).einsteinUpper μ ν x * fam.deltaVal μ ν x)) +
    ∑ i : Fin (n + 1),
      ((∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          (fam.atParam 0).volDensity (i.insertNth (b i) y) *
            fam.palatiniVec i (i.insertNth (b i) y)) -
       (∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          (fam.atParam 0).volDensity (i.insertNth (a i) y) *
            fam.palatiniVec i (i.insertNth (a i) y))) := by
  have hg3 : (fam.atParam 0).IsSmooth 3 := fam.atParam_isSmooth hfam 0
  have hg2 : (fam.atParam 0).IsSmooth 2 := fun α β => (hg3 α β).of_le (by norm_num)
  have hg1 : (fam.atParam 0).IsSmooth 1 := fun α β => (hg3 α β).of_le (by norm_num)
  have h21 : (2 + 1 : WithTop ℕ∞) = 3 := by norm_num
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  have hW1 : ∀ μ : Fin (n + 1), ContDiffOn ℝ 1 (fam.palatiniVec μ) (fam.atParam 0).domain :=
    fun μ => fam.contDiffOn_palatiniVec hfam μ
  have hvol_cont : ContinuousOn (fam.atParam 0).volDensity (Set.Icc a b) :=
    ((fam.atParam 0).contDiffOn_volDensity hg1).continuousOn.mono hbox
  have hbulk_cont : ContinuousOn (fun x => -(fam.atParam 0).volDensity x *
      ∑ μ : Fin (n + 1), ∑ ν : Fin (n + 1), (fam.atParam 0).einsteinUpper μ ν x * fam.deltaVal μ ν x)
      (Set.Icc a b) := by
    have hδg_c0 : ∀ μ ν : Fin (n + 1), ContDiffOn ℝ 0 (fam.deltaVal μ ν) fam.domain := fun μ ν =>
      (contDiffOn_paramDeriv (f := fun lam y => fam.val lam y μ ν)
        fam.isOpen_domain (k := 2) (h21.symm ▸ hfam μ ν)).of_le (by norm_num)
    have hR_c0 : ∀ α β : Fin (n + 1), ContDiffOn ℝ 0 ((fam.atParam 0).ricci α β) (fam.atParam 0).domain :=
      fun α β => ContDiffOn.sum fun ρ _ =>
        (fam.atParam 0).contDiffOn_riemann (k := 0) (by simpa using hg2) ρ α ρ β
    have hS_c0 : ContDiffOn ℝ 0 (fam.atParam 0).scalarCurvature (fam.atParam 0).domain :=
      ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
        (((fam.atParam 0).contDiffOn_inv hg1 α β).of_le (by norm_num)).mul (hR_c0 α β)
    have hG_c0 : ∀ α β : Fin (n + 1), ContDiffOn ℝ 0 ((fam.atParam 0).einstein α β) (fam.atParam 0).domain :=
      fun α β => (hR_c0 α β).sub ((contDiffOn_const.mul hS_c0).mul ((hg1 α β).of_le (by norm_num)))
    have hGU_c0 : ∀ μ ν : Fin (n + 1), ContDiffOn ℝ 0 ((fam.atParam 0).einsteinUpper μ ν) (fam.atParam 0).domain :=
      fun μ ν => ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
        ((((fam.atParam 0).contDiffOn_inv hg1 μ α).of_le (by norm_num)).mul
          (((fam.atParam 0).contDiffOn_inv hg1 ν β).of_le (by norm_num))).mul
          (hG_c0 α β)
    exact hvol_cont.neg.mul ((ContDiffOn.sum fun μ _ =>
      ContDiffOn.sum fun ν _ => (hGU_c0 μ ν).mul (hδg_c0 μ ν)).continuousOn.mono hbox)
  have hdiv_cont : ContinuousOn
      (fun x => (fam.atParam 0).volDensity x *
        ∑ μ : Fin (n + 1), (fam.atParam 0).covDerivVector (fun y i => fam.palatiniVec i y) μ μ x)
      (Set.Icc a b) := by
    have hdiv_c0 : ContDiffOn ℝ 0
        (fun x => ∑ μ : Fin (n + 1),
          (fam.atParam 0).covDerivVector (fun y i => fam.palatiniVec i y) μ μ x)
        (fam.atParam 0).domain := by
      refine ContDiffOn.sum fun μ _ => ?_
      unfold MetricField.covDerivVector
      refine (contDiffOn_partialDeriv μ (fam.atParam 0).isOpen_domain (hW1 μ)).add
        (ContDiffOn.sum fun σ _ => ?_)
      have hchr : ContDiffOn ℝ 0 ((fam.atParam 0).christoffel μ μ σ) (fam.atParam 0).domain :=
        ((fam.atParam 0).contDiffOn_christoffel (k := 1) (h11.symm ▸ hg2) μ μ σ).of_le (by norm_num)
      exact hchr.mul ((hW1 σ).of_le (by norm_num))
    exact hvol_cont.mul (hdiv_c0.continuousOn.mono hbox)
  have hcongr :
      (∫ x in Set.Icc a b,
        deriv (fun lam => (fam.atParam lam).volDensity x * (fam.atParam lam).scalarCurvature x) 0) =
      (∫ x in Set.Icc a b,
        (-(fam.atParam 0).volDensity x *
          ∑ μ : Fin (n + 1), ∑ ν : Fin (n + 1),
            (fam.atParam 0).einsteinUpper μ ν x * fam.deltaVal μ ν x) +
        (fam.atParam 0).volDensity x *
          ∑ μ : Fin (n + 1), (fam.atParam 0).covDerivVector (fun y i => fam.palatiniVec i y) μ μ x) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    rw [fam.firstVariation_ehDensity (hbox hx) hfam]
    have hvol := (fam.atParam 0).volDensity_mul_divVector (hbox hx) hg1 (fun μ =>
      differentiableAt_of_contDiffOn (fam.atParam 0).isOpen_domain (hbox hx) le_rfl (hW1 μ))
    rw [hvol]
  rw [hcongr, MeasureTheory.integral_add hbulk_cont.integrableOn_Icc hdiv_cont.integrableOn_Icc,
    (fam.atParam 0).integral_volDensity_divVector_box hle hbox hg1 hW1]

end MetricFamily

end PseudoRiemannian
