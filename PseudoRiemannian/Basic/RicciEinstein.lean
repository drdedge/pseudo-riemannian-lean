import PseudoRiemannian.Basic.Bianchi

/-!
# Symmetry, regularity, and contracted Bianchi identity for Ricci and Einstein tensors

This file establishes the core properties of the Ricci tensor `ricci`, scalar curvature
`scalarCurvature`, and Einstein tensor `einstein` for any `MetricField n`:

* `ricci_eq_sum_inv_riemannLower`: `R_{σν} = ∑ α, ∑ ρ, g^{ρα} R_{ασρν}`.
* `ricci_symm`: `R_{σν} = R_{νσ}` (`C^2` metric).
* `einstein_symm`: `G_{μν} = G_{νμ}` (`C^2` metric).
* `contDiffOn_ricci`, `contDiffOn_scalarCurvature`, `contDiffOn_einstein`:
  `C^{k+2}` metric implies `C^k` curvature tensors.
* `contracted_bianchi`: `∇^μ G_{μν} = 0` (`C^3` metric), proved by double contraction of
  `second_bianchi`.
-/

namespace PseudoRiemannian

open scoped ContDiff

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-- Representation of the Ricci tensor via the inverse metric and the lowered Riemann tensor:
`R_{σν} = ∑ α, ∑ ρ, g^{ρα} R_{ασρν}`. -/
theorem ricci_eq_sum_inv_riemannLower {x : Fin n → ℝ} (hx : x ∈ g.domain) (σ ν : Fin n) :
    g.ricci σ ν x = ∑ α : Fin n, ∑ ρ : Fin n, g.inv x ρ α * g.riemannLower α σ ρ ν x := by
  unfold ricci
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  exact (g.sum_inv_mul_riemannLower hx ρ σ ρ ν).symm

/-- Symmetry of the Ricci tensor (`R_{σν} = R_{νσ}`) for a `C^2` metric on `g.domain`. -/
theorem ricci_symm {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2) (σ ν : Fin n) :
    g.ricci σ ν x = g.ricci ν σ x := by
  rw [g.ricci_eq_sum_inv_riemannLower hx σ ν, g.ricci_eq_sum_inv_riemannLower hx ν σ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun α _ => ?_
  rw [g.inv_symm_apply hx ρ α, g.riemannLower_pair_symm hx hg α σ ρ ν]

/-- Symmetry of the Einstein tensor (`G_{μν} = G_{νμ}`) for a `C^2` metric on `g.domain`. -/
theorem einstein_symm {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2) (μ ν : Fin n) :
    g.einstein μ ν x = g.einstein ν μ x := by
  unfold einstein
  rw [g.ricci_symm hx hg μ ν, g.symm_apply hx μ ν]

/-- If `g` is `C^{k+2}` on `g.domain`, then `R_{σν}` is `C^k` on `g.domain`. -/
theorem contDiffOn_ricci {k : WithTop ℕ∞} (hg : g.IsSmooth (k + 2)) (σ ν : Fin n) :
    ContDiffOn ℝ k (g.ricci σ ν) g.domain := by
  unfold ricci
  exact ContDiffOn.sum fun ρ _ => g.contDiffOn_riemann hg ρ σ ρ ν

/-- If `g` is `C^{k+2}` on `g.domain`, then the scalar curvature `R` is `C^k` on `g.domain`. -/
theorem contDiffOn_scalarCurvature {k : WithTop ℕ∞} (hg : g.IsSmooth (k + 2)) :
    ContDiffOn ℝ k g.scalarCurvature g.domain := by
  have hgk : g.IsSmooth k := fun a b => (hg a b).of_le le_self_add
  unfold scalarCurvature
  exact ContDiffOn.sum fun σ _ => ContDiffOn.sum fun ν _ =>
    (g.contDiffOn_inv hgk σ ν).mul (g.contDiffOn_ricci hg σ ν)

/-- If `g` is `C^{k+2}` on `g.domain`, then the Einstein tensor `G_{μν}` is `C^k` on `g.domain`. -/
theorem contDiffOn_einstein {k : WithTop ℕ∞} (hg : g.IsSmooth (k + 2)) (μ ν : Fin n) :
    ContDiffOn ℝ k (g.einstein μ ν) g.domain := by
  have hgk : g.IsSmooth k := fun a b => (hg a b).of_le le_self_add
  unfold einstein
  exact (g.contDiffOn_ricci hg μ ν).sub
    ((contDiffOn_const.mul (g.contDiffOn_scalarCurvature hg)).mul (hgk μ ν))

/-- Contracting the upper and second-to-last indices of `∇_λ R^ρ_{σμν}` yields `∇_λ R_{σν}`. -/
private theorem sum_covDerivTensor13_riemann_eq_covDerivTensor02_ricci
    {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 3) (lam σ ν : Fin n) :
    ∑ ρ : Fin n, g.covDerivTensor13 (fun y a b c d => g.riemann a b c d y) lam ρ σ ρ ν x =
      g.covDerivTensor02 (fun y a b => g.ricci a b y) lam σ ν x := by
  have h12 : (1 + 2 : WithTop ℕ∞) = 3 := by norm_num
  have hdiffR : ∀ a b c d : Fin n, DifferentiableAt ℝ (g.riemann a b c d) x :=
    fun a b c d => differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl
      (g.contDiffOn_riemann (k := 1) (h12.symm ▸ hg) a b c d)
  unfold covDerivTensor13 covDerivTensor02 ricci
  rw [partialDeriv_sum Finset.univ lam (fun ρ _ => hdiffR ρ σ ρ ν)]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hcancel :
      ∑ ρ : Fin n, ∑ τ : Fin n, g.christoffel ρ lam τ x * g.riemann τ σ ρ ν x =
      ∑ ρ : Fin n, ∑ τ : Fin n, g.christoffel τ lam ρ x * g.riemann ρ σ τ ν x := by
    rw [Finset.sum_comm]
  have hσ :
      ∑ ρ : Fin n, ∑ τ : Fin n, g.christoffel τ lam σ x * g.riemann ρ τ ρ ν x =
      ∑ τ : Fin n, g.christoffel τ lam σ x * ∑ ρ : Fin n, g.riemann ρ τ ρ ν x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => (Finset.mul_sum ..).symm
  have hν :
      ∑ ρ : Fin n, ∑ τ : Fin n, g.christoffel τ lam ν x * g.riemann ρ σ ρ τ x =
      ∑ τ : Fin n, g.christoffel τ lam ν x * ∑ ρ : Fin n, g.riemann ρ σ ρ τ x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => (Finset.mul_sum ..).symm
  rw [hcancel, hσ, hν]
  ring

/-- `∇_λ R^ρ_{σμν}` is antisymmetric in `μ, ν`. -/
private theorem covDerivTensor13_riemann_antisymm_last
    (lam ρ σ μ ν : Fin n) (x : Fin n → ℝ) :
    g.covDerivTensor13 (fun y a b c d => g.riemann a b c d y) lam ρ σ μ ν x =
      - g.covDerivTensor13 (fun y a b c d => g.riemann a b c d y) lam ρ σ ν μ x := by
  unfold covDerivTensor13
  have hpd : partialDeriv lam (fun y => g.riemann ρ σ μ ν y) x =
      - partialDeriv lam (fun y => g.riemann ρ σ ν μ y) x := by
    have hfun : (fun y => g.riemann ρ σ μ ν y) = (fun y => - g.riemann ρ σ ν μ y) := by
      ext y; exact g.riemann_antisymm_last ρ σ μ ν y
    rw [hfun, partialDeriv_neg]
  rw [hpd]
  have h1 : ∑ τ : Fin n, g.christoffel ρ lam τ x * g.riemann τ σ μ ν x =
      - ∑ τ : Fin n, g.christoffel ρ lam τ x * g.riemann τ σ ν μ x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => by rw [g.riemann_antisymm_last τ σ μ ν x]; ring
  have h2 : ∑ τ : Fin n, g.christoffel τ lam σ x * g.riemann ρ τ μ ν x =
      - ∑ τ : Fin n, g.christoffel τ lam σ x * g.riemann ρ τ ν μ x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => by rw [g.riemann_antisymm_last ρ τ μ ν x]; ring
  have h3 : ∑ τ : Fin n, g.christoffel τ lam μ x * g.riemann ρ σ τ ν x =
      - ∑ τ : Fin n, g.christoffel τ lam μ x * g.riemann ρ σ ν τ x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => by rw [g.riemann_antisymm_last ρ σ τ ν x]; ring
  have h4 : ∑ τ : Fin n, g.christoffel τ lam ν x * g.riemann ρ σ μ τ x =
      - ∑ τ : Fin n, g.christoffel τ lam ν x * g.riemann ρ σ τ μ x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => by rw [g.riemann_antisymm_last ρ σ μ τ x]; ring
  rw [h1, h2, h3, h4]
  ring

/-- Contracting `g^{λσ} ∇_ν R_{σλ}` yields the partial derivative `∂_ν R` of the scalar
curvature (`C^3` metric). -/
private theorem sum_inv_mul_covDerivTensor02_ricci
    {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 3) (ν : Fin n) :
    ∑ lam : Fin n, ∑ σ : Fin n,
        g.inv x lam σ * g.covDerivTensor02 (fun y a b => g.ricci a b y) ν σ lam x =
      partialDeriv ν g.scalarCurvature x := by
  have hg1 : g.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have h12 : (1 + 2 : WithTop ℕ∞) = 3 := by norm_num
  have hdiffRic : ∀ a b : Fin n, DifferentiableAt ℝ (g.ricci a b) x :=
    fun a b => differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl
      (g.contDiffOn_ricci (k := 1) (h12.symm ▸ hg) a b)
  have hpdR :
      partialDeriv ν g.scalarCurvature x =
        ∑ σ : Fin n, ∑ lam : Fin n,
          (partialDeriv ν (fun y => g.inv y σ lam) x * g.ricci σ lam x +
           g.inv x σ lam * partialDeriv ν (g.ricci σ lam) x) := by
    unfold scalarCurvature
    rw [partialDeriv_sum Finset.univ ν (fun σ _ => DifferentiableAt.fun_sum fun lam _ =>
      (g.differentiableAt_inv hx le_rfl hg1 σ lam).fun_mul (hdiffRic σ lam))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [partialDeriv_sum Finset.univ ν (fun lam _ =>
      (g.differentiableAt_inv hx le_rfl hg1 σ lam).fun_mul (hdiffRic σ lam))]
    refine Finset.sum_congr rfl fun lam _ =>
      partialDeriv_mul ν (g.differentiableAt_inv hx le_rfl hg1 σ lam) (hdiffRic σ lam)
  rw [hpdR]
  simp_rw [Finset.sum_add_distrib]
  have hdinv :
      ∑ σ : Fin n, ∑ lam : Fin n,
          partialDeriv ν (fun y => g.inv y σ lam) x * g.ricci σ lam x =
        - (∑ σ : Fin n, ∑ lam : Fin n, g.inv x σ lam *
            ∑ τ : Fin n, g.christoffel τ ν σ x * g.ricci τ lam x) -
        (∑ σ : Fin n, ∑ lam : Fin n, g.inv x σ lam *
            ∑ τ : Fin n, g.christoffel τ ν lam x * g.ricci σ τ x) := by
    have hsplit : ∀ σ lam : Fin n,
        partialDeriv ν (fun y => g.inv y σ lam) x * g.ricci σ lam x =
          - (∑ τ : Fin n, g.christoffel σ ν τ x * g.inv x τ lam * g.ricci σ lam x) -
            (∑ τ : Fin n, g.christoffel lam ν τ x * g.inv x σ τ * g.ricci σ lam x) := by
      intro σ lam
      rw [g.partialDeriv_inv_eq_christoffel hx hg1 ν σ lam]
      simp_rw [sub_mul, neg_mul, Finset.sum_mul]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    congr 1
    · congr 1
      have h1 :
          ∑ σ : Fin n, ∑ lam : Fin n, ∑ τ : Fin n,
              g.christoffel σ ν τ x * g.inv x τ lam * g.ricci σ lam x =
          ∑ τ : Fin n, ∑ lam : Fin n, ∑ σ : Fin n,
              g.inv x τ lam * (g.christoffel σ ν τ x * g.ricci σ lam x) := by
        calc
          ∑ σ : Fin n, ∑ lam : Fin n, ∑ τ : Fin n,
              g.christoffel σ ν τ x * g.inv x τ lam * g.ricci σ lam x
            = ∑ σ : Fin n, ∑ τ : Fin n, ∑ lam : Fin n,
                g.christoffel σ ν τ x * g.inv x τ lam * g.ricci σ lam x := by
              refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
          _ = ∑ τ : Fin n, ∑ σ : Fin n, ∑ lam : Fin n,
                g.christoffel σ ν τ x * g.inv x τ lam * g.ricci σ lam x := Finset.sum_comm
          _ = ∑ τ : Fin n, ∑ lam : Fin n, ∑ σ : Fin n,
                g.inv x τ lam * (g.christoffel σ ν τ x * g.ricci σ lam x) := by
              refine Finset.sum_congr rfl fun τ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun σ _ => by ring
      rw [h1]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun lam _ =>
        (Finset.mul_sum ..).symm
    · have h2 :
          ∑ σ : Fin n, ∑ lam : Fin n, ∑ τ : Fin n,
              g.christoffel lam ν τ x * g.inv x σ τ * g.ricci σ lam x =
          ∑ σ : Fin n, ∑ τ : Fin n, ∑ lam : Fin n,
              g.inv x σ τ * (g.christoffel lam ν τ x * g.ricci σ lam x) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun lam _ => by ring
      rw [h2]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun lam _ =>
        (Finset.mul_sum ..).symm
  rw [hdinv]
  have hlhs :
      ∑ lam : Fin n, ∑ σ : Fin n,
          g.inv x lam σ * g.covDerivTensor02 (fun y a b => g.ricci a b y) ν σ lam x =
      ∑ σ : Fin n, ∑ lam : Fin n,
          g.inv x σ lam * g.covDerivTensor02 (fun y a b => g.ricci a b y) ν σ lam x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun lam _ => by
      rw [g.inv_symm_apply hx lam σ]
  rw [hlhs]
  unfold covDerivTensor02
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

/-- Contracting `g^{λσ} R^ρ_{σνλ}` recovers `∑ α, g^{ρα} R_{αν}` for a `C^2` metric. -/
private theorem sum_inv_mul_riemann_eq_sum_inv_ricci
    {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2) (ρ ν : Fin n) :
    ∑ lam : Fin n, ∑ σ : Fin n, g.inv x lam σ * g.riemann ρ σ ν lam x =
      ∑ α : Fin n, g.inv x ρ α * g.ricci α ν x := by
  have h1 : ∀ lam σ : Fin n,
      g.inv x lam σ * g.riemann ρ σ ν lam x =
        ∑ α : Fin n, g.inv x ρ α * (g.inv x lam σ * g.riemannLower σ α lam ν x) := by
    intro lam σ
    rw [← g.sum_inv_mul_riemannLower hx ρ σ ν lam, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [g.riemannLower_antisymm_first hx hg α σ ν lam,
        g.riemannLower_antisymm_last σ α ν lam x]
    ring
  simp_rw [h1]
  calc
    ∑ lam : Fin n, ∑ σ : Fin n, ∑ α : Fin n,
        g.inv x ρ α * (g.inv x lam σ * g.riemannLower σ α lam ν x)
      = ∑ lam : Fin n, ∑ α : Fin n, ∑ σ : Fin n,
          g.inv x ρ α * (g.inv x lam σ * g.riemannLower σ α lam ν x) := by
        refine Finset.sum_congr rfl fun lam _ => Finset.sum_comm
    _ = ∑ α : Fin n, ∑ lam : Fin n, ∑ σ : Fin n,
          g.inv x ρ α * (g.inv x lam σ * g.riemannLower σ α lam ν x) := Finset.sum_comm
    _ = ∑ α : Fin n, g.inv x ρ α *
          ∑ lam : Fin n, ∑ σ : Fin n, g.inv x lam σ * g.riemannLower σ α lam ν x := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun lam _ => (Finset.mul_sum ..).symm
    _ = ∑ α : Fin n, g.inv x ρ α * g.ricci α ν x := by
        refine Finset.sum_congr rfl fun α _ => ?_
        congr 1
        unfold ricci
        refine Finset.sum_congr rfl fun lam _ => g.sum_inv_mul_riemannLower hx lam α lam ν

/-- Contracting `g^{λσ} ∇_ρ R^ρ_{σνλ}` over `λ, σ` equals `∑ α, g^{ρα} ∇_ρ R_{αν}` (`C^3` metric). -/
private theorem sum_inv_mul_covDerivTensor13_riemann
    {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 3) (ρ ν : Fin n) :
    ∑ lam : Fin n, ∑ σ : Fin n,
        g.inv x lam σ *
          g.covDerivTensor13 (fun y a b c d => g.riemann a b c d y) ρ ρ σ ν lam x =
      ∑ α : Fin n, g.inv x ρ α * g.covDerivTensor02 (fun y a b => g.ricci a b y) ρ α ν x := by
  have hg2 : g.IsSmooth 2 := fun a b => (hg a b).of_le (by norm_num)
  have hg1 : g.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have h12 : (1 + 2 : WithTop ℕ∞) = 3 := by norm_num
  have hdiffR : ∀ a b c d : Fin n, DifferentiableAt ℝ (g.riemann a b c d) x :=
    fun a b c d => differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl
      (g.contDiffOn_riemann (k := 1) (h12.symm ▸ hg) a b c d)
  have hdiffRic : ∀ a b : Fin n, DifferentiableAt ℝ (g.ricci a b) x :=
    fun a b => differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl
      (g.contDiffOn_ricci (k := 1) (h12.symm ▸ hg) a b)
  let S : (Fin n → ℝ) → Fin n → Fin n → ℝ :=
    fun y a b => ∑ α : Fin n, g.inv y a α * g.ricci α b y
  have hSeq : ∀ y ∈ g.domain, ∀ a b : Fin n,
      ∑ lam : Fin n, ∑ σ : Fin n, g.inv y lam σ * g.riemann a σ b lam y = S y a b :=
    fun y hy a b => g.sum_inv_mul_riemann_eq_sum_inv_ricci hy hg2 a b
  -- Way 1: differentiate `∑ lam, ∑ σ, g^{λσ} R^ρ_{σνλ}`
  have hway1 :
      partialDeriv ρ (fun y => S y ρ ν) x =
        (∑ lam : Fin n, ∑ σ : Fin n, g.inv x lam σ * partialDeriv ρ (g.riemann ρ σ ν lam) x) -
        (∑ lam : Fin n, ∑ σ : Fin n, g.inv x lam σ *
          ∑ τ : Fin n, g.christoffel τ ρ lam x * g.riemann ρ σ ν τ x) -
        (∑ lam : Fin n, ∑ σ : Fin n, g.inv x lam σ *
          ∑ τ : Fin n, g.christoffel τ ρ σ x * g.riemann ρ τ ν lam x) := by
    rw [partialDeriv_congr_on ρ g.isOpen_domain hx (fun y hy => (hSeq y hy ρ ν).symm)]
    rw [partialDeriv_sum Finset.univ ρ (fun lam _ => DifferentiableAt.fun_sum fun σ _ =>
      (g.differentiableAt_inv hx le_rfl hg1 lam σ).fun_mul (hdiffR ρ σ ν lam))]
    have hstep :
        ∑ lam : Fin n, partialDeriv ρ (fun y => ∑ σ : Fin n, g.inv y lam σ * g.riemann ρ σ ν lam y) x =
          ∑ lam : Fin n, ∑ σ : Fin n,
            (partialDeriv ρ (fun y => g.inv y lam σ) x * g.riemann ρ σ ν lam x +
             g.inv x lam σ * partialDeriv ρ (g.riemann ρ σ ν lam) x) := by
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [partialDeriv_sum Finset.univ ρ (fun σ _ =>
        (g.differentiableAt_inv hx le_rfl hg1 lam σ).fun_mul (hdiffR ρ σ ν lam))]
      refine Finset.sum_congr rfl fun σ _ =>
        partialDeriv_mul ρ (g.differentiableAt_inv hx le_rfl hg1 lam σ) (hdiffR ρ σ ν lam)
    rw [hstep]
    simp_rw [Finset.sum_add_distrib]
    have hdinv :
        ∑ lam : Fin n, ∑ σ : Fin n,
            partialDeriv ρ (fun y => g.inv y lam σ) x * g.riemann ρ σ ν lam x =
          - (∑ lam : Fin n, ∑ σ : Fin n, g.inv x lam σ *
              ∑ τ : Fin n, g.christoffel τ ρ lam x * g.riemann ρ σ ν τ x) -
          (∑ lam : Fin n, ∑ σ : Fin n, g.inv x lam σ *
              ∑ τ : Fin n, g.christoffel τ ρ σ x * g.riemann ρ τ ν lam x) := by
      have hsplit : ∀ lam σ : Fin n,
          partialDeriv ρ (fun y => g.inv y lam σ) x * g.riemann ρ σ ν lam x =
            - (∑ τ : Fin n, g.christoffel lam ρ τ x * g.inv x τ σ * g.riemann ρ σ ν lam x) -
              (∑ τ : Fin n, g.christoffel σ ρ τ x * g.inv x lam τ * g.riemann ρ σ ν lam x) := by
        intro lam σ
        rw [g.partialDeriv_inv_eq_christoffel hx hg1 ρ lam σ]
        simp_rw [sub_mul, neg_mul, Finset.sum_mul]
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      congr 1
      · congr 1
        calc
          ∑ lam : Fin n, ∑ σ : Fin n, ∑ τ : Fin n,
              g.christoffel lam ρ τ x * g.inv x τ σ * g.riemann ρ σ ν lam x
            = ∑ lam : Fin n, ∑ τ : Fin n, ∑ σ : Fin n,
                g.christoffel lam ρ τ x * g.inv x τ σ * g.riemann ρ σ ν lam x := by
              refine Finset.sum_congr rfl fun lam _ => Finset.sum_comm
          _ = ∑ τ : Fin n, ∑ lam : Fin n, ∑ σ : Fin n,
                g.christoffel lam ρ τ x * g.inv x τ σ * g.riemann ρ σ ν lam x := Finset.sum_comm
          _ = ∑ τ : Fin n, ∑ σ : Fin n, ∑ lam : Fin n,
                g.inv x τ σ * (g.christoffel lam ρ τ x * g.riemann ρ σ ν lam x) := by
              refine Finset.sum_congr rfl fun τ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun lam _ => by ring
          _ = ∑ lam : Fin n, ∑ σ : Fin n, g.inv x lam σ *
                ∑ τ : Fin n, g.christoffel τ ρ lam x * g.riemann ρ σ ν τ x := by
              refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun σ _ =>
                (Finset.mul_sum ..).symm
      · calc
          ∑ lam : Fin n, ∑ σ : Fin n, ∑ τ : Fin n,
              g.christoffel σ ρ τ x * g.inv x lam τ * g.riemann ρ σ ν lam x
            = ∑ lam : Fin n, ∑ τ : Fin n, ∑ σ : Fin n,
                g.inv x lam τ * (g.christoffel σ ρ τ x * g.riemann ρ σ ν lam x) := by
              refine Finset.sum_congr rfl fun lam _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => by ring
          _ = ∑ lam : Fin n, ∑ σ : Fin n, g.inv x lam σ *
                ∑ τ : Fin n, g.christoffel τ ρ σ x * g.riemann ρ τ ν lam x := by
              refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun σ _ =>
                (Finset.mul_sum ..).symm
    rw [hdinv]
    ring
  -- Way 2: differentiate `∑ α, g^{ρα} R_{αν}`
  have hway2 :
      partialDeriv ρ (fun y => S y ρ ν) x =
        (∑ α : Fin n, g.inv x ρ α * partialDeriv ρ (g.ricci α ν) x) -
        (∑ τ : Fin n, g.christoffel ρ ρ τ x * S x τ ν) -
        (∑ α : Fin n, g.inv x ρ α * ∑ τ : Fin n, g.christoffel τ ρ α x * g.ricci τ ν x) := by
    change partialDeriv ρ (fun y => ∑ α : Fin n, g.inv y ρ α * g.ricci α ν y) x = _
    rw [partialDeriv_sum Finset.univ ρ (fun α _ =>
      (g.differentiableAt_inv hx le_rfl hg1 ρ α).fun_mul (hdiffRic α ν))]
    have hstep :
        ∑ α : Fin n, partialDeriv ρ (fun y => g.inv y ρ α * g.ricci α ν y) x =
          ∑ α : Fin n, (partialDeriv ρ (fun y => g.inv y ρ α) x * g.ricci α ν x +
            g.inv x ρ α * partialDeriv ρ (g.ricci α ν) x) :=
      Finset.sum_congr rfl fun α _ =>
        partialDeriv_mul ρ (g.differentiableAt_inv hx le_rfl hg1 ρ α) (hdiffRic α ν)
    rw [hstep, Finset.sum_add_distrib]
    have hdinv :
        ∑ α : Fin n, partialDeriv ρ (fun y => g.inv y ρ α) x * g.ricci α ν x =
          - (∑ τ : Fin n, g.christoffel ρ ρ τ x * S x τ ν) -
          (∑ α : Fin n, g.inv x ρ α * ∑ τ : Fin n, g.christoffel τ ρ α x * g.ricci τ ν x) := by
      have hsplit : ∀ α : Fin n,
          partialDeriv ρ (fun y => g.inv y ρ α) x * g.ricci α ν x =
            - (∑ τ : Fin n, g.christoffel ρ ρ τ x * g.inv x τ α * g.ricci α ν x) -
              (∑ τ : Fin n, g.christoffel α ρ τ x * g.inv x ρ τ * g.ricci α ν x) := by
        intro α
        rw [g.partialDeriv_inv_eq_christoffel hx hg1 ρ ρ α]
        simp_rw [sub_mul, neg_mul, Finset.sum_mul]
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      congr 1
      · congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        change ∑ α : Fin n, g.christoffel ρ ρ τ x * g.inv x τ α * g.ricci α ν x =
          g.christoffel ρ ρ τ x * ∑ α : Fin n, g.inv x τ α * g.ricci α ν x
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => by ring
    rw [hdinv]
    ring
  -- Connect the remaining two Christoffel sums to `S`
  have hterm_ρ :
      ∑ lam : Fin n, ∑ σ : Fin n,
          g.inv x lam σ * ∑ τ : Fin n, g.christoffel ρ ρ τ x * g.riemann τ σ ν lam x =
        ∑ τ : Fin n, g.christoffel ρ ρ τ x * S x τ ν := by
    calc
      ∑ lam : Fin n, ∑ σ : Fin n,
          g.inv x lam σ * ∑ τ : Fin n, g.christoffel ρ ρ τ x * g.riemann τ σ ν lam x
        = ∑ lam : Fin n, ∑ σ : Fin n, ∑ τ : Fin n,
            g.christoffel ρ ρ τ x * (g.inv x lam σ * g.riemann τ σ ν lam x) := by
          refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => by ring
      _ = ∑ lam : Fin n, ∑ τ : Fin n, ∑ σ : Fin n,
            g.christoffel ρ ρ τ x * (g.inv x lam σ * g.riemann τ σ ν lam x) := by
          refine Finset.sum_congr rfl fun lam _ => Finset.sum_comm
      _ = ∑ τ : Fin n, ∑ lam : Fin n, ∑ σ : Fin n,
            g.christoffel ρ ρ τ x * (g.inv x lam σ * g.riemann τ σ ν lam x) := Finset.sum_comm
      _ = ∑ τ : Fin n, g.christoffel ρ ρ τ x * S x τ ν := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [← hSeq x hx τ ν, Finset.mul_sum]
          refine Finset.sum_congr rfl fun lam _ => (Finset.mul_sum ..).symm
  have hterm_ν :
      ∑ lam : Fin n, ∑ σ : Fin n,
          g.inv x lam σ * ∑ τ : Fin n, g.christoffel τ ρ ν x * g.riemann ρ σ τ lam x =
        ∑ α : Fin n, g.inv x ρ α * ∑ τ : Fin n, g.christoffel τ ρ ν x * g.ricci α τ x := by
    calc
      ∑ lam : Fin n, ∑ σ : Fin n,
          g.inv x lam σ * ∑ τ : Fin n, g.christoffel τ ρ ν x * g.riemann ρ σ τ lam x
        = ∑ lam : Fin n, ∑ σ : Fin n, ∑ τ : Fin n,
            g.christoffel τ ρ ν x * (g.inv x lam σ * g.riemann ρ σ τ lam x) := by
          refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => by ring
      _ = ∑ lam : Fin n, ∑ τ : Fin n, ∑ σ : Fin n,
            g.christoffel τ ρ ν x * (g.inv x lam σ * g.riemann ρ σ τ lam x) := by
          refine Finset.sum_congr rfl fun lam _ => Finset.sum_comm
      _ = ∑ τ : Fin n, ∑ lam : Fin n, ∑ σ : Fin n,
            g.christoffel τ ρ ν x * (g.inv x lam σ * g.riemann ρ σ τ lam x) := Finset.sum_comm
      _ = ∑ τ : Fin n, g.christoffel τ ρ ν x * S x ρ τ := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [← hSeq x hx ρ τ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun lam _ => (Finset.mul_sum ..).symm
      _ = ∑ α : Fin n, g.inv x ρ α * ∑ τ : Fin n, g.christoffel τ ρ ν x * g.ricci α τ x := by
          change ∑ τ : Fin n, g.christoffel τ ρ ν x * ∑ α : Fin n, g.inv x ρ α * g.ricci α τ x = _
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun τ _ => by ring
  unfold covDerivTensor13 covDerivTensor02
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

/-- Contracted second Bianchi identity: the Einstein tensor is divergence-free,
`∇^μ G_{μν} = 0`, for any `C^3` metric on `g.domain`. -/
theorem contracted_bianchi {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 3) (ν : Fin n) :
    g.divTensor02 (fun y a b => g.einstein a b y) ν x = 0 := by
  have hg1 : g.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have h12 : (1 + 2 : WithTop ℕ∞) = 3 := by norm_num
  have hdiffRic : ∀ a b : Fin n, DifferentiableAt ℝ (g.ricci a b) x :=
    fun a b => differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl
      (g.contDiffOn_ricci (k := 1) (h12.symm ▸ hg) a b)
  have hdiffScal : DifferentiableAt ℝ g.scalarCurvature x :=
    differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl
      (g.contDiffOn_scalarCurvature (k := 1) (h12.symm ▸ hg))
  -- Step 1: Once-contracted second Bianchi identity
  have honce : ∀ lam σ : Fin n,
      g.covDerivTensor02 (fun y a b => g.ricci a b y) lam σ ν x -
      g.covDerivTensor02 (fun y a b => g.ricci a b y) ν σ lam x +
      ∑ ρ : Fin n, g.covDerivTensor13 (fun y a b c d => g.riemann a b c d y) ρ ρ σ ν lam x = 0 := by
    intro lam σ
    have hsum :
        ∑ ρ : Fin n, (
          g.covDerivTensor13 (fun y a b c d => g.riemann a b c d y) lam ρ σ ρ ν x +
          g.covDerivTensor13 (fun y a b c d => g.riemann a b c d y) ρ ρ σ ν lam x +
          g.covDerivTensor13 (fun y a b c d => g.riemann a b c d y) ν ρ σ lam ρ x) = 0 :=
      Finset.sum_eq_zero fun ρ _ => g.second_bianchi hx hg lam ρ σ ρ ν
    simp_rw [Finset.sum_add_distrib] at hsum
    have h1 := g.sum_covDerivTensor13_riemann_eq_covDerivTensor02_ricci hx hg lam σ ν
    have h3 :
        ∑ ρ : Fin n, g.covDerivTensor13 (fun y a b c d => g.riemann a b c d y) ν ρ σ lam ρ x =
          - g.covDerivTensor02 (fun y a b => g.ricci a b y) ν σ lam x := by
      rw [← g.sum_covDerivTensor13_riemann_eq_covDerivTensor02_ricci hx hg ν σ lam,
          ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ρ _ =>
        g.covDerivTensor13_riemann_antisymm_last ν ρ σ lam ρ x
    linarith
  -- Step 2: Double contraction with `g^{λσ}` gives `2 ∇^μ R_{μν} = ∂_ν R`
  have hdivRic :
      2 * g.divTensor02 (fun y a b => g.ricci a b y) ν x = partialDeriv ν g.scalarCurvature x := by
    have h0 :
        ∑ lam : Fin n, ∑ σ : Fin n, g.inv x lam σ * (
          g.covDerivTensor02 (fun y a b => g.ricci a b y) lam σ ν x -
          g.covDerivTensor02 (fun y a b => g.ricci a b y) ν σ lam x +
          ∑ ρ : Fin n, g.covDerivTensor13 (fun y a b c d => g.riemann a b c d y) ρ ρ σ ν lam x) = 0 :=
      Finset.sum_eq_zero fun lam _ => Finset.sum_eq_zero fun σ _ => by rw [honce lam σ, mul_zero]
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h0
    have ht1 :
        ∑ lam : Fin n, ∑ σ : Fin n,
            g.inv x lam σ * g.covDerivTensor02 (fun y a b => g.ricci a b y) lam σ ν x =
          g.divTensor02 (fun y a b => g.ricci a b y) ν x := by
      unfold divTensor02
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun lam _ => by
        rw [g.inv_symm_apply hx lam σ]
    have ht2 := g.sum_inv_mul_covDerivTensor02_ricci hx hg ν
    have ht3 :
        ∑ lam : Fin n, ∑ σ : Fin n, g.inv x lam σ *
            ∑ ρ : Fin n, g.covDerivTensor13 (fun y a b c d => g.riemann a b c d y) ρ ρ σ ν lam x =
          g.divTensor02 (fun y a b => g.ricci a b y) ν x := by
      calc
        ∑ lam : Fin n, ∑ σ : Fin n, g.inv x lam σ *
            ∑ ρ : Fin n, g.covDerivTensor13 (fun y a b c d => g.riemann a b c d y) ρ ρ σ ν lam x
          = ∑ lam : Fin n, ∑ σ : Fin n, ∑ ρ : Fin n, g.inv x lam σ *
              g.covDerivTensor13 (fun y a b c d => g.riemann a b c d y) ρ ρ σ ν lam x := by
            refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun σ _ =>
              Finset.mul_sum ..
        _ = ∑ lam : Fin n, ∑ ρ : Fin n, ∑ σ : Fin n, g.inv x lam σ *
              g.covDerivTensor13 (fun y a b c d => g.riemann a b c d y) ρ ρ σ ν lam x := by
            refine Finset.sum_congr rfl fun lam _ => Finset.sum_comm
        _ = ∑ ρ : Fin n, ∑ lam : Fin n, ∑ σ : Fin n, g.inv x lam σ *
              g.covDerivTensor13 (fun y a b c d => g.riemann a b c d y) ρ ρ σ ν lam x :=
            Finset.sum_comm
        _ = ∑ ρ : Fin n, ∑ α : Fin n,
              g.inv x ρ α * g.covDerivTensor02 (fun y a b => g.ricci a b y) ρ α ν x := by
            refine Finset.sum_congr rfl fun ρ _ =>
              g.sum_inv_mul_covDerivTensor13_riemann hx hg ρ ν
        _ = g.divTensor02 (fun y a b => g.ricci a b y) ν x := by
            unfold divTensor02
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ρ _ => by
              rw [g.inv_symm_apply hx ρ α]
    linarith
  -- Step 3: Subtract `∇^μ ((1 / 2) R g_{μν}) = (1 / 2) ∂_ν R`
  have hcovE : ∀ α μ : Fin n,
      g.covDerivTensor02 (fun y a b => g.einstein a b y) α μ ν x =
        g.covDerivTensor02 (fun y a b => g.ricci a b y) α μ ν x -
        (1 / 2 : ℝ) * partialDeriv α g.scalarCurvature x * g.val x μ ν := by
    intro α μ
    have hsmul := g.covDerivTensor02_smul_metric hx hg1
      (hdiffScal.const_mul (1 / 2 : ℝ)) α μ ν
    have hpd : partialDeriv α (fun y => (1 / 2 : ℝ) * g.scalarCurvature y) x =
        (1 / 2 : ℝ) * partialDeriv α g.scalarCurvature x :=
      partialDeriv_const_mul α (1 / 2 : ℝ) hdiffScal
    have hdiffG : DifferentiableAt ℝ (fun y => (1 / 2 : ℝ) * g.scalarCurvature y * g.val y μ ν) x :=
      (hdiffScal.const_mul (1 / 2 : ℝ)).fun_mul (g.differentiableAt_val hx le_rfl hg1 μ ν)
    unfold covDerivTensor02 at hsmul ⊢
    unfold einstein
    rw [partialDeriv_sub α (hdiffRic μ ν) hdiffG]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hpd] at hsmul
    linarith
  have hdivScal :
      ∑ μ : Fin n, ∑ α : Fin n,
          g.inv x μ α * ((1 / 2 : ℝ) * partialDeriv α g.scalarCurvature x * g.val x μ ν) =
        (1 / 2 : ℝ) * partialDeriv ν g.scalarCurvature x := by
    rw [Finset.sum_comm]
    calc
      ∑ α : Fin n, ∑ μ : Fin n,
          g.inv x μ α * ((1 / 2 : ℝ) * partialDeriv α g.scalarCurvature x * g.val x μ ν)
        = ∑ α : Fin n, (∑ μ : Fin n, g.inv x α μ * g.val x μ ν) *
            ((1 / 2 : ℝ) * partialDeriv α g.scalarCurvature x) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ _ => by rw [g.inv_symm_apply hx μ α]; ring
      _ = ∑ α : Fin n, (if α = ν then (1 : ℝ) else 0) *
            ((1 / 2 : ℝ) * partialDeriv α g.scalarCurvature x) := by
          refine Finset.sum_congr rfl fun α _ => by rw [g.sum_inv_mul hx α ν]
      _ = (1 / 2 : ℝ) * partialDeriv ν g.scalarCurvature x := by simp
  unfold divTensor02
  simp_rw [hcovE, mul_sub, Finset.sum_sub_distrib]
  change g.divTensor02 (fun y a b => g.ricci a b y) ν x -
      ∑ μ : Fin n, ∑ α : Fin n,
        g.inv x μ α * ((1 / 2 : ℝ) * partialDeriv α g.scalarCurvature x * g.val x μ ν) = 0
  rw [hdivScal]
  linarith

end MetricField

end PseudoRiemannian
