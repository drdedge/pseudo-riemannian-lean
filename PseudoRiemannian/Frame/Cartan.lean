import PseudoRiemannian.Frame.Coframe

/-!
# Spin connection 1-form and Cartan structure equations

This file defines the Levi-Civita spin connection 1-form `OrthonormalCoframe.connForm` (`ω^a_{bμ}`)
and the Cartan curvature 2-form `OrthonormalCoframe.curvForm` (`Ω^a_{bμν}` and lowered `Ω_{abμν}`)
associated to an orthonormal coframe `e` of a pseudo-Riemannian metric `g`.

We prove:
* The tetrad postulate (`tetrad_postulate`): `∂_μ e^a_ν + ∑ b, ω^a_{bμ} e^b_ν = ∑ ρ, e^a_ρ Γ^ρ_{μν}`.
* Metric compatibility of the spin connection (`connForm_metric_compat`):
  `η_a ω^a_{bμ} + η_b ω^b_{aμ} = 0`.
* Cartan's First Structure Equation (`cartan_first_structure`):
  `∂_μ e^a_ν - ∂_ν e^a_μ + ∑ b, (ω^a_{bμ} e^b_ν - ω^a_{bν} e^b_μ) = 0`.
* Uniqueness of the spin connection (`connForm_unique`): metric compatibility and Cartan's first
  structure equation uniquely determine `ω^a_{bμ}`.
* Antisymmetry of the curvature 2-form in coordinate indices (`curvForm_antisymm_coord`) and
  of the lowered curvature 2-form in frame indices (`curvFormLower_antisymm_frame`).
-/

namespace PseudoRiemannian

open scoped ContDiff

namespace OrthonormalCoframe

variable {n : ℕ} {g : MetricField (n + 1)} {s : ℝ} (e : OrthonormalCoframe n g s)

/-- The Levi-Civita spin connection 1-form components `ω^a_{bμ}(x)`:
`ω^a_{bμ} = ∑ ρ, e^a_ρ (∂_μ E^ρ_b + ∑ σ, Γ^ρ_{μσ} E^σ_b)`. -/
noncomputable def connForm (a b μ : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : ℝ :=
  ∑ ρ : Fin (n + 1), e.coframe x a ρ *
    (partialDeriv μ (fun y => e.frame y ρ b) x +
      ∑ σ : Fin (n + 1), g.christoffel ρ μ σ x * e.frame x σ b)

/-- If `e` is `C^{k+1}` on `g.domain`, then `ω^a_{bμ}` is `C^k` on `g.domain`. -/
theorem contDiffOn_connForm {k : WithTop ℕ∞} (he : e.IsSmooth (k + 1))
    (a b μ : Fin (n + 1)) :
    ContDiffOn ℝ k (e.connForm a b μ) g.domain := by
  have he_k : e.IsSmooth k := he.of_le le_self_add
  have hg1 : g.IsSmooth (k + 1) := e.metric_isSmooth he
  unfold connForm
  refine ContDiffOn.sum fun ρ _ => (he_k a ρ).mul ?_
  refine (contDiffOn_partialDeriv μ g.isOpen_domain (e.contDiffOn_frame he ρ b)).add ?_
  exact ContDiffOn.sum fun σ _ =>
    (g.contDiffOn_christoffel hg1 ρ μ σ).mul (e.contDiffOn_frame he_k σ b)

/-- If `e` is `C^2` on `g.domain`, then `ω^a_{bμ}` is differentiable at every `x ∈ g.domain`. -/
theorem differentiableAt_connForm {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain)
    (he : e.IsSmooth 2) (a b μ : Fin (n + 1)) :
    DifferentiableAt ℝ (e.connForm a b μ) x := by
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  have h1 : ContDiffOn ℝ 1 (e.connForm a b μ) g.domain :=
    e.contDiffOn_connForm (k := 1) (h11.symm ▸ he) a b μ
  exact differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl h1

/-- Contracting the dual frame with the spin connection recovers the covariant derivative of
the frame vector: `∑ a, E^ρ_a ω^a_{bμ} = ∂_μ E^ρ_b + ∑ σ, Γ^ρ_{μσ} E^σ_b`. -/
theorem sum_frame_mul_connForm {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain)
    (ρ b μ : Fin (n + 1)) :
    ∑ a : Fin (n + 1), e.frame x ρ a * e.connForm a b μ x =
      partialDeriv μ (fun y => e.frame y ρ b) x +
        ∑ σ : Fin (n + 1), g.christoffel ρ μ σ x * e.frame x σ b := by
  unfold connForm
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    ∑ τ : Fin (n + 1), ∑ a : Fin (n + 1),
        e.frame x ρ a * (e.coframe x a τ *
          (partialDeriv μ (fun y => e.frame y τ b) x +
            ∑ σ : Fin (n + 1), g.christoffel τ μ σ x * e.frame x σ b))
      = ∑ τ : Fin (n + 1), (∑ a : Fin (n + 1), e.frame x ρ a * e.coframe x a τ) *
          (partialDeriv μ (fun y => e.frame y τ b) x +
            ∑ σ : Fin (n + 1), g.christoffel τ μ σ x * e.frame x σ b) := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ τ : Fin (n + 1), (if ρ = τ then (1 : ℝ) else 0) *
          (partialDeriv μ (fun y => e.frame y τ b) x +
            ∑ σ : Fin (n + 1), g.christoffel τ μ σ x * e.frame x σ b) := by
        refine Finset.sum_congr rfl fun τ _ => by rw [e.sum_frame_mul_coframe hx ρ τ]
    _ = partialDeriv μ (fun y => e.frame y ρ b) x +
          ∑ σ : Fin (n + 1), g.christoffel ρ μ σ x * e.frame x σ b := by simp

/-- The tetrad postulate (`∇_μ e^a_ν = 0`):
`∂_μ e^a_ν + ∑ b, ω^a_{bμ} e^b_ν = ∑ ρ, e^a_ρ Γ^ρ_{μν}`. -/
theorem tetrad_postulate {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 1)
    (a μ ν : Fin (n + 1)) :
    partialDeriv μ (fun y => e.coframe y a ν) x +
      ∑ b : Fin (n + 1), e.connForm a b μ x * e.coframe x b ν =
      ∑ ρ : Fin (n + 1), e.coframe x a ρ * g.christoffel ρ μ ν x := by
  have h1 : ∑ b : Fin (n + 1), e.connForm a b μ x * e.coframe x b ν =
      (∑ b : Fin (n + 1), ∑ ρ : Fin (n + 1),
        e.coframe x a ρ * partialDeriv μ (fun y => e.frame y ρ b) x * e.coframe x b ν) +
      (∑ b : Fin (n + 1), ∑ ρ : Fin (n + 1), ∑ σ : Fin (n + 1),
        e.coframe x a ρ * g.christoffel ρ μ σ x * e.frame x σ b * e.coframe x b ν) := by
    unfold connForm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => by ring
  have hderiv :
      ∑ b : Fin (n + 1), ∑ ρ : Fin (n + 1),
        e.coframe x a ρ * partialDeriv μ (fun y => e.frame y ρ b) x * e.coframe x b ν =
      - partialDeriv μ (fun y => e.coframe y a ν) x := by
    have hprod : ∀ ρ : Fin (n + 1),
        ∑ b : Fin (n + 1), (partialDeriv μ (fun y => e.frame y ρ b) x * e.coframe x b ν +
          e.frame x ρ b * partialDeriv μ (fun y => e.coframe y b ν) x) = 0 := by
      intro ρ
      have h0 : partialDeriv μ (fun y => ∑ b : Fin (n + 1), e.frame y ρ b * e.coframe y b ν) x = 0 := by
        rw [partialDeriv_congr_on μ g.isOpen_domain hx
          (fun y hy => e.sum_frame_mul_coframe hy ρ ν)]
        exact partialDeriv_const μ _ x
      rw [partialDeriv_sum Finset.univ μ (fun b _ =>
        (e.differentiableAt_frame hx le_rfl he ρ b).fun_mul
          (e.differentiableAt_coframe hx le_rfl he b ν))] at h0
      simpa [partialDeriv_mul μ (e.differentiableAt_frame hx le_rfl he ρ _)
        (e.differentiableAt_coframe hx le_rfl he _ ν)] using h0
    have hneg : ∀ ρ : Fin (n + 1),
        ∑ b : Fin (n + 1), partialDeriv μ (fun y => e.frame y ρ b) x * e.coframe x b ν =
        - ∑ b : Fin (n + 1), e.frame x ρ b * partialDeriv μ (fun y => e.coframe y b ν) x := by
      intro ρ
      have hp := hprod ρ
      rw [Finset.sum_add_distrib] at hp
      linarith
    rw [Finset.sum_comm]
    calc
      ∑ ρ : Fin (n + 1), ∑ b : Fin (n + 1),
          e.coframe x a ρ * partialDeriv μ (fun y => e.frame y ρ b) x * e.coframe x b ν
        = ∑ ρ : Fin (n + 1), e.coframe x a ρ *
            ∑ b : Fin (n + 1), partialDeriv μ (fun y => e.frame y ρ b) x * e.coframe x b ν := by
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ ρ : Fin (n + 1), e.coframe x a ρ *
            (- ∑ b : Fin (n + 1), e.frame x ρ b * partialDeriv μ (fun y => e.coframe y b ν) x) := by
          refine Finset.sum_congr rfl fun ρ _ => by rw [hneg ρ]
      _ = - ∑ b : Fin (n + 1), (∑ ρ : Fin (n + 1), e.coframe x a ρ * e.frame x ρ b) *
            partialDeriv μ (fun y => e.coframe y b ν) x := by
          simp_rw [mul_neg, Finset.sum_neg_distrib]
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ρ _ => by ring
      _ = - ∑ b : Fin (n + 1), (if a = b then (1 : ℝ) else 0) *
            partialDeriv μ (fun y => e.coframe y b ν) x := by
          congr 1
          refine Finset.sum_congr rfl fun b _ => by rw [e.sum_coframe_mul_frame hx a b]
      _ = - partialDeriv μ (fun y => e.coframe y a ν) x := by simp
  have hchr :
      ∑ b : Fin (n + 1), ∑ ρ : Fin (n + 1), ∑ σ : Fin (n + 1),
        e.coframe x a ρ * g.christoffel ρ μ σ x * e.frame x σ b * e.coframe x b ν =
      ∑ ρ : Fin (n + 1), e.coframe x a ρ * g.christoffel ρ μ ν x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_comm]
    calc
      ∑ σ : Fin (n + 1), ∑ b : Fin (n + 1),
          e.coframe x a ρ * g.christoffel ρ μ σ x * e.frame x σ b * e.coframe x b ν
        = ∑ σ : Fin (n + 1), (e.coframe x a ρ * g.christoffel ρ μ σ x) *
            ∑ b : Fin (n + 1), e.frame x σ b * e.coframe x b ν := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ σ : Fin (n + 1), (e.coframe x a ρ * g.christoffel ρ μ σ x) *
            (if σ = ν then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun σ _ => by rw [e.sum_frame_mul_coframe hx σ ν]
      _ = e.coframe x a ρ * g.christoffel ρ μ ν x := by simp
  rw [h1, hderiv, hchr]
  ring

/-- Cartan's First Structure Equation (zero torsion):
`∂_μ e^a_ν - ∂_ν e^a_μ + ∑ b, (ω^a_{bμ} e^b_ν - ω^a_{bν} e^b_μ) = 0`. -/
theorem cartan_first_structure {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 1)
    (a μ ν : Fin (n + 1)) :
    partialDeriv μ (fun y => e.coframe y a ν) x -
      partialDeriv ν (fun y => e.coframe y a μ) x +
      ∑ b : Fin (n + 1), (e.connForm a b μ x * e.coframe x b ν -
        e.connForm a b ν x * e.coframe x b μ) = 0 := by
  have h1 := e.tetrad_postulate hx he a μ ν
  have h2 := e.tetrad_postulate hx he a ν μ
  have hsym : ∑ ρ : Fin (n + 1), e.coframe x a ρ * g.christoffel ρ μ ν x =
      ∑ ρ : Fin (n + 1), e.coframe x a ρ * g.christoffel ρ ν μ x :=
    Finset.sum_congr rfl fun ρ _ => by rw [g.christoffel_symm hx ρ μ ν]
  rw [Finset.sum_sub_distrib]
  linarith

/-- Metric compatibility of the spin connection 1-form (`ω_{abμ} + ω_{baμ} = 0`):
`sigDiag n s a * ω^a_{bμ} + sigDiag n s b * ω^b_{aμ} = 0`. -/
theorem connForm_metric_compat {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 1)
    (a b μ : Fin (n + 1)) :
    sigDiag n s a * e.connForm a b μ x + sigDiag n s b * e.connForm b a μ x = 0 := by
  have hg1 : g.IsSmooth 1 := e.metric_isSmooth he
  have hlower : ∀ p q : Fin (n + 1),
      sigDiag n s p * e.connForm p q μ x =
        ∑ ρ : Fin (n + 1), ∑ σ : Fin (n + 1),
          g.val x ρ σ * e.frame x σ p *
            (partialDeriv μ (fun y => e.frame y ρ q) x +
              ∑ τ : Fin (n + 1), g.christoffel ρ μ τ x * e.frame x τ q) := by
    intro p q
    unfold connForm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← mul_assoc, ← e.sum_val_mul_frame hx ρ p, Finset.sum_mul]
  have h0 : partialDeriv μ (fun y =>
      ∑ ρ : Fin (n + 1), ∑ σ : Fin (n + 1), g.val y ρ σ * e.frame y ρ a * e.frame y σ b) x = 0 := by
    rw [partialDeriv_congr_on μ g.isOpen_domain hx
      (fun y hy => e.sum_val_mul_frame_mul_frame hy a b)]
    exact partialDeriv_const μ _ x
  have hdiff_inner : ∀ ρ σ : Fin (n + 1),
      DifferentiableAt ℝ (fun y => g.val y ρ σ * e.frame y ρ a * e.frame y σ b) x := fun ρ σ =>
    ((g.differentiableAt_val hx le_rfl hg1 ρ σ).fun_mul
      (e.differentiableAt_frame hx le_rfl he ρ a)).fun_mul
      (e.differentiableAt_frame hx le_rfl he σ b)
  rw [partialDeriv_sum Finset.univ μ (fun ρ _ =>
    DifferentiableAt.fun_sum (fun σ _ => hdiff_inner ρ σ))] at h0
  have hexpand :
      ∑ ρ : Fin (n + 1), partialDeriv μ (fun y =>
        ∑ σ : Fin (n + 1), g.val y ρ σ * e.frame y ρ a * e.frame y σ b) x =
      (∑ ρ : Fin (n + 1), ∑ σ : Fin (n + 1),
        partialDeriv μ (fun y => g.val y ρ σ) x * e.frame x ρ a * e.frame x σ b) +
      (∑ ρ : Fin (n + 1), ∑ σ : Fin (n + 1),
        g.val x ρ σ * partialDeriv μ (fun y => e.frame y ρ a) x * e.frame x σ b) +
      (∑ ρ : Fin (n + 1), ∑ σ : Fin (n + 1),
        g.val x ρ σ * e.frame x ρ a * partialDeriv μ (fun y => e.frame y σ b) x) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun σ _ => hdiff_inner ρ σ)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hdg := g.differentiableAt_val hx le_rfl hg1 ρ σ
    have hda := e.differentiableAt_frame hx le_rfl he ρ a
    have hdb := e.differentiableAt_frame hx le_rfl he σ b
    rw [partialDeriv_mul μ (hdg.fun_mul hda) hdb, partialDeriv_mul μ hdg hda]
    ring
  rw [hexpand] at h0
  have hdg_split :
      ∑ ρ : Fin (n + 1), ∑ σ : Fin (n + 1),
        partialDeriv μ (fun y => g.val y ρ σ) x * e.frame x ρ a * e.frame x σ b =
      (∑ ρ : Fin (n + 1), ∑ σ : Fin (n + 1),
        g.val x ρ σ * e.frame x σ b * ∑ τ : Fin (n + 1), g.christoffel ρ μ τ x * e.frame x τ a) +
      (∑ ρ : Fin (n + 1), ∑ σ : Fin (n + 1),
        g.val x ρ σ * e.frame x σ a * ∑ τ : Fin (n + 1), g.christoffel ρ μ τ x * e.frame x τ b) := by
    have hstep : ∀ ρ σ : Fin (n + 1),
        partialDeriv μ (fun y => g.val y ρ σ) x * e.frame x ρ a * e.frame x σ b =
        (∑ τ : Fin (n + 1), g.christoffel τ μ ρ x * g.val x τ σ * e.frame x ρ a * e.frame x σ b) +
        (∑ τ : Fin (n + 1), g.christoffel τ μ σ x * g.val x ρ τ * e.frame x ρ a * e.frame x σ b) := by
      intro ρ σ
      rw [g.partialDeriv_val_eq_christoffel hx μ ρ σ, add_mul, add_mul,
          Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    simp_rw [hstep, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      trans (∑ σ : Fin (n + 1), ∑ τ : Fin (n + 1), ∑ ρ : Fin (n + 1),
          g.christoffel τ μ ρ x * g.val x τ σ * e.frame x ρ a * e.frame x σ b)
      · refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ => by ring
    · trans (∑ ρ : Fin (n + 1), ∑ τ : Fin (n + 1), ∑ σ : Fin (n + 1),
          g.christoffel τ μ σ x * g.val x ρ τ * e.frame x ρ a * e.frame x σ b)
      · refine Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.mul_sum, g.symm_apply hx τ ρ]
        refine Finset.sum_congr rfl fun σ _ => by ring
  have hcomb_a :
      sigDiag n s b * e.connForm b a μ x =
      (∑ ρ : Fin (n + 1), ∑ σ : Fin (n + 1),
        g.val x ρ σ * partialDeriv μ (fun y => e.frame y ρ a) x * e.frame x σ b) +
      (∑ ρ : Fin (n + 1), ∑ σ : Fin (n + 1),
        g.val x ρ σ * e.frame x σ b * ∑ τ : Fin (n + 1), g.christoffel ρ μ τ x * e.frame x τ a) := by
    rw [hlower b a]
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
  have hcomb_b :
      sigDiag n s a * e.connForm a b μ x =
      (∑ ρ : Fin (n + 1), ∑ σ : Fin (n + 1),
        g.val x ρ σ * e.frame x ρ a * partialDeriv μ (fun y => e.frame y σ b) x) +
      (∑ ρ : Fin (n + 1), ∑ σ : Fin (n + 1),
        g.val x ρ σ * e.frame x σ a * ∑ τ : Fin (n + 1), g.christoffel ρ μ τ x * e.frame x τ b) := by
    rw [hlower a b]
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => ?_
    rw [g.symm_apply hx ρ σ]
  linarith

/-- Uniqueness of the Levi-Civita spin connection 1-form: any `omega` satisfying metric
compatibility and Cartan's first structure equation at `x ∈ g.domain` equals `e.connForm` at `x`. -/
theorem connForm_unique {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 1)
    (omega : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (hcompat : ∀ a b μ : Fin (n + 1),
      sigDiag n s a * omega a b μ + sigDiag n s b * omega b a μ = 0)
    (hcartan : ∀ a μ ν : Fin (n + 1),
      partialDeriv μ (fun y => e.coframe y a ν) x -
        partialDeriv ν (fun y => e.coframe y a μ) x +
        ∑ b : Fin (n + 1), (omega a b μ * e.coframe x b ν - omega a b ν * e.coframe x b μ) = 0) :
    ∀ a b μ : Fin (n + 1), omega a b μ = e.connForm a b μ x := by
  let δ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℝ :=
    fun a b μ => omega a b μ - e.connForm a b μ x
  have hδ_compat : ∀ a b μ, sigDiag n s a * δ a b μ + sigDiag n s b * δ b a μ = 0 := by
    intro a b μ
    have h1 := hcompat a b μ
    have h2 := e.connForm_metric_compat hx he a b μ
    dsimp only [δ]
    linarith
  have hδ_torsion : ∀ a μ ν,
      ∑ b : Fin (n + 1), (δ a b μ * e.coframe x b ν - δ a b ν * e.coframe x b μ) = 0 := by
    intro a μ ν
    have h1 := hcartan a μ ν
    have h2 := e.cartan_first_structure hx he a μ ν
    have hsub : ∑ b : Fin (n + 1), (δ a b μ * e.coframe x b ν - δ a b ν * e.coframe x b μ) =
        (∑ b : Fin (n + 1), (omega a b μ * e.coframe x b ν - omega a b ν * e.coframe x b μ)) -
        (∑ b : Fin (n + 1), (e.connForm a b μ x * e.coframe x b ν -
          e.connForm a b ν x * e.coframe x b μ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [δ]; ring
    linarith
  let D : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℝ :=
    fun a b c => ∑ μ : Fin (n + 1), sigDiag n s a * δ a b μ * e.frame x μ c
  have hD_anti : ∀ a b c, D a b c = -D b a c := by
    intro a b c
    have hsum : D a b c + D b a c = 0 := by
      dsimp only [D]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun μ _ => ?_
      have hc := hδ_compat a b μ
      calc
        sigDiag n s a * δ a b μ * e.frame x μ c + sigDiag n s b * δ b a μ * e.frame x μ c
          = (sigDiag n s a * δ a b μ + sigDiag n s b * δ b a μ) * e.frame x μ c := by ring
        _ = 0 := by rw [hc, zero_mul]
    linarith
  have hD_symm : ∀ a b c, D a b c = D a c b := by
    intro a b c
    have h0 : ∑ μ : Fin (n + 1), ∑ ν : Fin (n + 1),
        sigDiag n s a *
          (∑ k : Fin (n + 1), (δ a k μ * e.coframe x k ν - δ a k ν * e.coframe x k μ)) *
          e.frame x μ c * e.frame x ν b = 0 := by
      refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
      rw [hδ_torsion a μ ν]
      ring
    have heval :
        ∑ μ : Fin (n + 1), ∑ ν : Fin (n + 1),
          sigDiag n s a *
            (∑ k : Fin (n + 1), (δ a k μ * e.coframe x k ν - δ a k ν * e.coframe x k μ)) *
            e.frame x μ c * e.frame x ν b =
        D a b c - D a c b := by
      have hsplit : ∀ μ ν : Fin (n + 1),
          sigDiag n s a *
            (∑ k : Fin (n + 1), (δ a k μ * e.coframe x k ν - δ a k ν * e.coframe x k μ)) *
            e.frame x μ c * e.frame x ν b =
          (∑ k : Fin (n + 1), sigDiag n s a * δ a k μ * e.frame x μ c *
            (e.coframe x k ν * e.frame x ν b)) -
          (∑ k : Fin (n + 1), sigDiag n s a * δ a k ν * e.frame x ν b *
            (e.coframe x k μ * e.frame x μ c)) := by
        intro μ ν
        rw [Finset.sum_sub_distrib, mul_sub, sub_mul, sub_mul,
            Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
            Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hsplit, Finset.sum_sub_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_comm]
        calc
          ∑ k : Fin (n + 1), ∑ ν : Fin (n + 1),
              sigDiag n s a * δ a k μ * e.frame x μ c * (e.coframe x k ν * e.frame x ν b)
            = ∑ k : Fin (n + 1), (sigDiag n s a * δ a k μ * e.frame x μ c) *
                ∑ ν : Fin (n + 1), e.coframe x k ν * e.frame x ν b := by
              refine Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]
          _ = ∑ k : Fin (n + 1), (sigDiag n s a * δ a k μ * e.frame x μ c) *
                (if k = b then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun k _ => by rw [e.sum_coframe_mul_frame hx k b]
          _ = sigDiag n s a * δ a b μ * e.frame x μ c := by simp
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.sum_comm]
        calc
          ∑ k : Fin (n + 1), ∑ μ : Fin (n + 1),
              sigDiag n s a * δ a k ν * e.frame x ν b * (e.coframe x k μ * e.frame x μ c)
            = ∑ k : Fin (n + 1), (sigDiag n s a * δ a k ν * e.frame x ν b) *
                ∑ μ : Fin (n + 1), e.coframe x k μ * e.frame x μ c := by
              refine Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]
          _ = ∑ k : Fin (n + 1), (sigDiag n s a * δ a k ν * e.frame x ν b) *
                (if k = c then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun k _ => by rw [e.sum_coframe_mul_frame hx k c]
          _ = sigDiag n s a * δ a c ν * e.frame x ν b := by simp
    linarith
  have hD_zero : ∀ a b c, D a b c = 0 := by
    intro a b c
    have h1 := hD_symm a b c
    have h2 := hD_anti a c b
    have h3 := hD_symm c a b
    have h4 := hD_anti c b a
    have h5 := hD_symm b c a
    have h6 := hD_anti b a c
    linarith
  intro a b μ
  have hinv : sigDiag n s a * δ a b μ = 0 := by
    calc
      sigDiag n s a * δ a b μ
        = ∑ ν : Fin (n + 1), (sigDiag n s a * δ a b ν) * (if ν = μ then (1 : ℝ) else 0) := by
          simp
      _ = ∑ ν : Fin (n + 1), (sigDiag n s a * δ a b ν) *
            ∑ c : Fin (n + 1), e.frame x ν c * e.coframe x c μ := by
          refine Finset.sum_congr rfl fun ν _ => by rw [e.sum_frame_mul_coframe hx ν μ]
      _ = ∑ c : Fin (n + 1), D a b c * e.coframe x c μ := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          dsimp only [D]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ν _ => by ring
      _ = 0 := by simp [hD_zero]
  have hδ0 : δ a b μ = 0 := by
    have hm := congrArg (fun t => sigDiag n s a * t) hinv
    simp only [mul_zero] at hm
    rw [← mul_assoc, sigDiag_mul_self e.hs a, one_mul] at hm
    exact hm
  dsimp only [δ] at hδ0
  linarith

/-- Cartan's curvature 2-form `Ω^a_{bμν}(x)` (Second Structure Equation):
`Ω^a_{bμν} = ∂_μ ω^a_{bν} - ∂_ν ω^a_{bμ} + ∑ c, (ω^a_{cμ} ω^c_{bν} - ω^a_{cν} ω^c_{bμ})`. -/
noncomputable def curvForm (a b μ ν : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : ℝ :=
  partialDeriv μ (e.connForm a b ν) x -
    partialDeriv ν (e.connForm a b μ) x +
    ∑ c : Fin (n + 1), (e.connForm a c μ x * e.connForm c b ν x -
      e.connForm a c ν x * e.connForm c b μ x)

/-- Lowered Cartan curvature 2-form `Ω_{abμν}(x) = η_a Ω^a_{bμν}(x)`. -/
noncomputable def curvFormLower (a b μ ν : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : ℝ :=
  sigDiag n s a * e.curvForm a b μ ν x

/-- Antisymmetry of `Ω^a_{bμν}` in the coordinate indices `μ, ν`. -/
theorem curvForm_antisymm_coord (a b μ ν : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    e.curvForm a b μ ν x = -e.curvForm a b ν μ x := by
  unfold curvForm
  have hsum : ∑ c : Fin (n + 1), (e.connForm a c μ x * e.connForm c b ν x -
        e.connForm a c ν x * e.connForm c b μ x) =
      - ∑ c : Fin (n + 1), (e.connForm a c ν x * e.connForm c b μ x -
        e.connForm a c μ x * e.connForm c b ν x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [hsum]
  ring

/-- Antisymmetry of `Ω_{abμν}` in the coordinate indices `μ, ν`. -/
theorem curvFormLower_antisymm_coord (a b μ ν : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    e.curvFormLower a b μ ν x = -e.curvFormLower a b ν μ x := by
  unfold curvFormLower
  rw [e.curvForm_antisymm_coord a b μ ν x]
  ring

/-- Antisymmetry of the lowered curvature 2-form `Ω_{abμν}` in the frame indices `a, b`
(`Ω_{abμν} = -Ω_{baμν}`), requiring a `C^2` coframe. -/
theorem curvFormLower_antisymm_frame {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain)
    (he : e.IsSmooth 2) (a b μ ν : Fin (n + 1)) :
    e.curvFormLower a b μ ν x = -e.curvFormLower b a μ ν x := by
  have he1 : e.IsSmooth 1 := he.of_le (by norm_num)
  have hderiv : ∀ p q : Fin (n + 1),
      sigDiag n s a * partialDeriv p (e.connForm a b q) x +
        sigDiag n s b * partialDeriv p (e.connForm b a q) x = 0 := by
    intro p q
    have h0 : partialDeriv p (fun y =>
        sigDiag n s a * e.connForm a b q y + sigDiag n s b * e.connForm b a q y) x = 0 := by
      rw [partialDeriv_congr_on p g.isOpen_domain hx
        (fun y hy => e.connForm_metric_compat hy he1 a b q)]
      exact partialDeriv_const p _ x
    have hda := e.differentiableAt_connForm hx he a b q
    have hdb := e.differentiableAt_connForm hx he b a q
    rw [partialDeriv_add p (hda.const_mul _) (hdb.const_mul _),
        partialDeriv_const_mul p _ hda, partialDeriv_const_mul p _ hdb] at h0
    exact h0
  have hquad :
      sigDiag n s a * ∑ c : Fin (n + 1),
          (e.connForm a c μ x * e.connForm c b ν x - e.connForm a c ν x * e.connForm c b μ x) +
      sigDiag n s b * ∑ c : Fin (n + 1),
          (e.connForm b c μ x * e.connForm c a ν x - e.connForm b c ν x * e.connForm c a μ x) = 0 := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hac_μ := e.connForm_metric_compat hx he1 a c μ
    have hac_ν := e.connForm_metric_compat hx he1 a c ν
    have hbc_μ := e.connForm_metric_compat hx he1 b c μ
    have hbc_ν := e.connForm_metric_compat hx he1 b c ν
    have hterm1 : sigDiag n s a * (e.connForm a c μ x * e.connForm c b ν x) =
        sigDiag n s b * (e.connForm b c ν x * e.connForm c a μ x) := by
      have h1 : sigDiag n s a * e.connForm a c μ x = - (sigDiag n s c * e.connForm c a μ x) := by
        linarith
      have h2 : sigDiag n s c * e.connForm c b ν x = - (sigDiag n s b * e.connForm b c ν x) := by
        linarith
      calc
        sigDiag n s a * (e.connForm a c μ x * e.connForm c b ν x)
          = (sigDiag n s a * e.connForm a c μ x) * e.connForm c b ν x := by ring
        _ = (-(sigDiag n s c * e.connForm c a μ x)) * e.connForm c b ν x := by rw [h1]
        _ = -(e.connForm c a μ x * (sigDiag n s c * e.connForm c b ν x)) := by ring
        _ = -(e.connForm c a μ x * (-(sigDiag n s b * e.connForm b c ν x))) := by rw [h2]
        _ = sigDiag n s b * (e.connForm b c ν x * e.connForm c a μ x) := by ring
    have hterm2 : sigDiag n s a * (e.connForm a c ν x * e.connForm c b μ x) =
        sigDiag n s b * (e.connForm b c μ x * e.connForm c a ν x) := by
      have h1 : sigDiag n s a * e.connForm a c ν x = - (sigDiag n s c * e.connForm c a ν x) := by
        linarith
      have h2 : sigDiag n s c * e.connForm c b μ x = - (sigDiag n s b * e.connForm b c μ x) := by
        linarith
      calc
        sigDiag n s a * (e.connForm a c ν x * e.connForm c b μ x)
          = (sigDiag n s a * e.connForm a c ν x) * e.connForm c b μ x := by ring
        _ = (-(sigDiag n s c * e.connForm c a ν x)) * e.connForm c b μ x := by rw [h1]
        _ = -(e.connForm c a ν x * (sigDiag n s c * e.connForm c b μ x)) := by ring
        _ = -(e.connForm c a ν x * (-(sigDiag n s b * e.connForm b c μ x))) := by rw [h2]
        _ = sigDiag n s b * (e.connForm b c μ x * e.connForm c a ν x) := by ring
    linarith
  have hd1 := hderiv μ ν
  have hd2 := hderiv ν μ
  have hsum : e.curvFormLower a b μ ν x + e.curvFormLower b a μ ν x = 0 := by
    unfold curvFormLower curvForm
    linarith
  linarith

end OrthonormalCoframe

end PseudoRiemannian
