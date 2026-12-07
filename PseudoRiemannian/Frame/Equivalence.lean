import PseudoRiemannian.Frame.Cartan

/-!
# Equivalence of Cartan's curvature 2-form and the coordinate Riemann tensor

This file proves the central Phase 3 equivalence theorem connecting the Cartan moving-frame
formalism to the coordinate Riemann curvature tensor:

* `curvForm_eq_riemann`:
  `Ω^a_{bμν} = ∑ ρ, ∑ σ, e^a_ρ R^ρ_{σμν} E^σ_b`
* `riemann_eq_curvForm`:
  `R^ρ_{σμν} = ∑ a, ∑ b, E^ρ_a Ω^a_{bμν} e^b_σ`
* `curvFormLower_eq_riemannLower`:
  `Ω_{abμν} = ∑ α, ∑ β, E^α_a E^β_b R_{αβμν}`
* `curvForm_frame_eq_riemann` and `curvFormLower_frame_eq_riemannLower`:
  full 4-index frame-basis equivalences.

The proof goes through the Ricci identity (`covDerivVector_comm`) for `C^2` vector fields:
`[∇_μ, ∇_ν] V^ρ = ∑ σ, R^ρ_{σμν} V^σ`, applied to the dual frame vectors `E_b`.
-/

namespace PseudoRiemannian

open scoped ContDiff

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-- Ricci identity for a `C^2` vector field `V` on `g.domain`:
`∇_μ (∇_ν V)^ρ - ∇_ν (∇_μ V)^ρ = ∑ σ, R^ρ_{σμν} V^σ`. -/
theorem covDerivVector_comm {V : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    (hV : ∀ σ : Fin n, ContDiffOn ℝ 2 (fun y => V y σ) g.domain)
    (ρ μ ν : Fin n) :
    g.covDerivVector (fun y τ => g.covDerivVector V ν τ y) μ ρ x -
      g.covDerivVector (fun y τ => g.covDerivVector V μ τ y) ν ρ x =
      ∑ σ : Fin n, g.riemann ρ σ μ ν x * V x σ := by
  have hexpand : ∀ p q : Fin n,
      g.covDerivVector (fun y τ => g.covDerivVector V q τ y) p ρ x =
        partialDeriv p (partialDeriv q (fun y => V y ρ)) x +
        (∑ σ : Fin n, partialDeriv p (g.christoffel ρ q σ) x * V x σ) +
        (∑ σ : Fin n, g.christoffel ρ q σ x * partialDeriv p (fun y => V y σ) x) +
        (∑ lam : Fin n, g.christoffel ρ p lam x * partialDeriv q (fun y => V y lam) x) +
        (∑ σ : Fin n, (∑ lam : Fin n, g.christoffel ρ p lam x * g.christoffel lam q σ x) * V x σ) := by
    intro p q
    have hdV : ∀ σ : Fin n, DifferentiableAt ℝ (fun y => V y σ) x :=
      fun σ => differentiableAt_of_contDiffOn g.isOpen_domain hx (by norm_num) (hV σ)
    have hdpV : DifferentiableAt ℝ (partialDeriv q (fun y => V y ρ)) x :=
      differentiableAt_partialDeriv q g.isOpen_domain hx le_rfl (hV ρ)
    have hdG : ∀ σ : Fin n, DifferentiableAt ℝ (g.christoffel ρ q σ) x :=
      fun σ => g.differentiableAt_christoffel hx hg ρ q σ
    have hsum_diff : DifferentiableAt ℝ (fun y => ∑ σ : Fin n, g.christoffel ρ q σ y * V y σ) x :=
      DifferentiableAt.fun_sum fun σ _ => (hdG σ).fun_mul (hdV σ)
    unfold covDerivVector
    rw [partialDeriv_add p hdpV hsum_diff,
        partialDeriv_sum Finset.univ p (fun σ _ => (hdG σ).fun_mul (hdV σ))]
    have hleib : ∑ σ : Fin n, partialDeriv p (fun y => g.christoffel ρ q σ y * V y σ) x =
        (∑ σ : Fin n, partialDeriv p (g.christoffel ρ q σ) x * V x σ) +
        (∑ σ : Fin n, g.christoffel ρ q σ x * partialDeriv p (fun y => V y σ) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => partialDeriv_mul p (hdG σ) (hdV σ)
    have hquad : ∑ lam : Fin n, g.christoffel ρ p lam x *
          (partialDeriv q (fun y => V y lam) x + ∑ σ : Fin n, g.christoffel lam q σ x * V x σ) =
        (∑ lam : Fin n, g.christoffel ρ p lam x * partialDeriv q (fun y => V y lam) x) +
        (∑ σ : Fin n, (∑ lam : Fin n, g.christoffel ρ p lam x * g.christoffel lam q σ x) * V x σ) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun lam _ => by ring
    rw [hleib, hquad]
    ring
  rw [hexpand μ ν, hexpand ν μ]
  have hcomm := partialDeriv_comm μ ν g.isOpen_domain hx (hV ρ)
  have hriem : ∑ σ : Fin n, g.riemann ρ σ μ ν x * V x σ =
      (∑ σ : Fin n, partialDeriv μ (g.christoffel ρ ν σ) x * V x σ) -
      (∑ σ : Fin n, partialDeriv ν (g.christoffel ρ μ σ) x * V x σ) +
      (∑ σ : Fin n, (∑ lam : Fin n, g.christoffel ρ μ lam x * g.christoffel lam ν σ x) * V x σ) -
      (∑ σ : Fin n, (∑ lam : Fin n, g.christoffel ρ ν lam x * g.christoffel lam μ σ x) * V x σ) := by
    unfold riemann
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hriem]
  linarith

end MetricField

namespace OrthonormalCoframe

variable {n : ℕ} {g : MetricField (n + 1)} {s : ℝ} (e : OrthonormalCoframe n g s)

/-- Helper: contracting `e^a_ρ` with `∇_μ (∇_ν E_b)^ρ` yields
`∂_μ ω^a_{bν} + ∑ c, ω^a_{cμ} ω^c_{bν}`. -/
private theorem sum_coframe_mul_covDerivVector_frame {x : Fin (n + 1) → ℝ}
    (hx : x ∈ g.domain) (he : e.IsSmooth 2) (a b μ ν : Fin (n + 1)) :
    ∑ ρ : Fin (n + 1), e.coframe x a ρ *
        g.covDerivVector (fun y τ => g.covDerivVector (fun z ι => e.frame z ι b) ν τ y) μ ρ x =
      partialDeriv μ (e.connForm a b ν) x +
        ∑ c : Fin (n + 1), e.connForm a c μ x * e.connForm c b ν x := by
  have he1 : e.IsSmooth 1 := he.of_le (by norm_num)
  have hinner : ∀ ρ : Fin (n + 1),
      g.covDerivVector (fun y τ => g.covDerivVector (fun z ι => e.frame z ι b) ν τ y) μ ρ x =
        (∑ c : Fin (n + 1), e.frame x ρ c * partialDeriv μ (e.connForm c b ν) x) +
        (∑ c : Fin (n + 1),
          (partialDeriv μ (fun y => e.frame y ρ c) x +
            ∑ lam : Fin (n + 1), g.christoffel ρ μ lam x * e.frame x lam c) *
          e.connForm c b ν x) := by
    intro ρ
    have hcongr : partialDeriv μ
          (fun y => g.covDerivVector (fun z ι => e.frame z ι b) ν ρ y) x =
        partialDeriv μ (fun y => ∑ c : Fin (n + 1), e.frame y ρ c * e.connForm c b ν y) x :=
      partialDeriv_congr_on μ g.isOpen_domain hx (fun y hy => by
        unfold MetricField.covDerivVector
        exact (e.sum_frame_mul_connForm hy ρ b ν).symm)
    have hdiff : ∀ c : Fin (n + 1),
        DifferentiableAt ℝ (fun y => e.frame y ρ c * e.connForm c b ν y) x := fun c =>
      (e.differentiableAt_frame hx le_rfl he1 ρ c).fun_mul
        (e.differentiableAt_connForm hx he c b ν)
    have hderiv :
        partialDeriv μ (fun y => ∑ c : Fin (n + 1), e.frame y ρ c * e.connForm c b ν y) x =
        (∑ c : Fin (n + 1), partialDeriv μ (fun y => e.frame y ρ c) x * e.connForm c b ν x) +
        (∑ c : Fin (n + 1), e.frame x ρ c * partialDeriv μ (e.connForm c b ν) x) := by
      rw [partialDeriv_sum Finset.univ μ (fun c _ => hdiff c), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ =>
        partialDeriv_mul μ (e.differentiableAt_frame hx le_rfl he1 ρ c)
          (e.differentiableAt_connForm hx he c b ν)
    have hchr :
        ∑ lam : Fin (n + 1), g.christoffel ρ μ lam x *
            g.covDerivVector (fun z ι => e.frame z ι b) ν lam x =
        ∑ c : Fin (n + 1),
            (∑ lam : Fin (n + 1), g.christoffel ρ μ lam x * e.frame x lam c) *
            e.connForm c b ν x := by
      have hsub : ∀ lam : Fin (n + 1),
          g.covDerivVector (fun z ι => e.frame z ι b) ν lam x =
            ∑ c : Fin (n + 1), e.frame x lam c * e.connForm c b ν x := fun lam => by
        unfold MetricField.covDerivVector
        exact (e.sum_frame_mul_connForm hx lam b ν).symm
      simp_rw [hsub, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun lam _ => by ring
    change partialDeriv μ (fun y => g.covDerivVector (fun z ι => e.frame z ι b) ν ρ y) x +
        ∑ lam : Fin (n + 1), g.christoffel ρ μ lam x *
          g.covDerivVector (fun z ι => e.frame z ι b) ν lam x = _
    rw [hcongr, hderiv, hchr]
    simp_rw [add_mul, Finset.sum_add_distrib]
    ring
  simp_rw [hinner, mul_add, Finset.sum_add_distrib]
  congr 1
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      ∑ c : Fin (n + 1), ∑ ρ : Fin (n + 1),
          e.coframe x a ρ * (e.frame x ρ c * partialDeriv μ (e.connForm c b ν) x)
        = ∑ c : Fin (n + 1), (∑ ρ : Fin (n + 1), e.coframe x a ρ * e.frame x ρ c) *
            partialDeriv μ (e.connForm c b ν) x := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ρ _ => by ring
      _ = ∑ c : Fin (n + 1), (if a = c then (1 : ℝ) else 0) *
            partialDeriv μ (e.connForm c b ν) x := by
          refine Finset.sum_congr rfl fun c _ => by rw [e.sum_coframe_mul_frame hx a c]
      _ = partialDeriv μ (e.connForm a b ν) x := by simp
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold connForm
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ _ => by ring

/-- **Main Phase 3 Equivalence Theorem**: Cartan's curvature 2-form equals the coordinate
Riemann tensor transformed into the orthonormal frame:
`Ω^a_{bμν} = ∑ ρ, ∑ σ, e^a_ρ R^ρ_{σμν} E^σ_b`. -/
theorem curvForm_eq_riemann {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 2)
    (a b μ ν : Fin (n + 1)) :
    e.curvForm a b μ ν x =
      ∑ ρ : Fin (n + 1), ∑ σ : Fin (n + 1),
        e.coframe x a ρ * g.riemann ρ σ μ ν x * e.frame x σ b := by
  have hg2 : g.IsSmooth 2 := e.metric_isSmooth he
  have h1 := e.sum_coframe_mul_covDerivVector_frame hx he a b μ ν
  have h2 := e.sum_coframe_mul_covDerivVector_frame hx he a b ν μ
  have hcurv : e.curvForm a b μ ν x =
      ∑ ρ : Fin (n + 1), e.coframe x a ρ *
        (g.covDerivVector (fun y τ => g.covDerivVector (fun z ι => e.frame z ι b) ν τ y) μ ρ x -
          g.covDerivVector (fun y τ => g.covDerivVector (fun z ι => e.frame z ι b) μ τ y) ν ρ x) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [h1, h2]
    unfold curvForm
    rw [Finset.sum_sub_distrib]
    ring
  rw [hcurv]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [g.covDerivVector_comm hx hg2 (fun σ => e.contDiffOn_frame he σ b) ρ μ ν, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => by ring

/-- Inverse equivalence: the coordinate `(1, 3)` Riemann tensor expressed in terms of
Cartan's curvature 2-form:
`R^ρ_{σμν} = ∑ a, ∑ b, E^ρ_a Ω^a_{bμν} e^b_σ`. -/
theorem riemann_eq_curvForm {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 2)
    (ρ σ μ ν : Fin (n + 1)) :
    g.riemann ρ σ μ ν x =
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        e.frame x ρ a * e.curvForm a b μ ν x * e.coframe x b σ := by
  symm
  calc
    ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        e.frame x ρ a * e.curvForm a b μ ν x * e.coframe x b σ
      = ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          e.frame x ρ a *
            (∑ α : Fin (n + 1), ∑ β : Fin (n + 1),
              e.coframe x a α * g.riemann α β μ ν x * e.frame x β b) *
            e.coframe x b σ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [e.curvForm_eq_riemann hx he a b μ ν]
    _ = ∑ α : Fin (n + 1), ∑ β : Fin (n + 1),
          (∑ a : Fin (n + 1), e.frame x ρ a * e.coframe x a α) *
          (∑ b : Fin (n + 1), e.frame x β b * e.coframe x b σ) *
          g.riemann α β μ ν x := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        trans (∑ b : Fin (n + 1), ∑ α : Fin (n + 1), ∑ a : Fin (n + 1), ∑ β : Fin (n + 1),
            e.frame x ρ a * (e.coframe x a α * g.riemann α β μ ν x * e.frame x β b) *
              e.coframe x b σ)
        · refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => ?_
          trans (∑ b : Fin (n + 1), ∑ β : Fin (n + 1), ∑ a : Fin (n + 1),
              e.frame x ρ a * (e.coframe x a α * g.riemann α β μ ν x * e.frame x β b) *
                e.coframe x b σ)
          · refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β _ =>
              Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ α : Fin (n + 1), ∑ β : Fin (n + 1),
          (if ρ = α then (1 : ℝ) else 0) * (if β = σ then (1 : ℝ) else 0) *
          g.riemann α β μ ν x := by
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
          rw [e.sum_frame_mul_coframe hx ρ α, e.sum_frame_mul_coframe hx β σ]
    _ = g.riemann ρ σ μ ν x := by simp

/-- Lowered equivalence: `Ω_{abμν} = ∑ α, ∑ β, E^α_a E^β_b R_{αβμν}`. -/
theorem curvFormLower_eq_riemannLower {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain)
    (he : e.IsSmooth 2) (a b μ ν : Fin (n + 1)) :
    e.curvFormLower a b μ ν x =
      ∑ α : Fin (n + 1), ∑ β : Fin (n + 1),
        e.frame x α a * e.frame x β b * g.riemannLower α β μ ν x := by
  unfold curvFormLower
  rw [e.curvForm_eq_riemann hx he a b μ ν]
  calc
    sigDiag n s a *
        ∑ ρ : Fin (n + 1), ∑ β : Fin (n + 1),
          e.coframe x a ρ * g.riemann ρ β μ ν x * e.frame x β b
      = ∑ ρ : Fin (n + 1), ∑ β : Fin (n + 1),
          (sigDiag n s a * e.coframe x a ρ) * g.riemann ρ β μ ν x * e.frame x β b := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun β _ => by ring
    _ = ∑ ρ : Fin (n + 1), ∑ β : Fin (n + 1),
          (∑ α : Fin (n + 1), g.val x ρ α * e.frame x α a) *
            g.riemann ρ β μ ν x * e.frame x β b := by
        refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun β _ => by
          rw [e.sum_val_mul_frame hx ρ a]
    _ = ∑ α : Fin (n + 1), ∑ β : Fin (n + 1),
          e.frame x α a * e.frame x β b * g.riemannLower α β μ ν x := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        trans (∑ β : Fin (n + 1), ∑ α : Fin (n + 1), ∑ ρ : Fin (n + 1),
            g.val x ρ α * e.frame x α a * g.riemann ρ β μ ν x * e.frame x β b)
        · refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          unfold MetricField.riemannLower
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [g.symm_apply hx ρ α]
          ring

/-- Full 4-index frame-basis equivalence for the `(1, 3)` curvature tensor:
`∑ μ, ∑ ν, Ω^a_{bμν} E^μ_c E^ν_d = ∑ ρ, ∑ σ, ∑ μ, ∑ ν, e^a_ρ E^σ_b E^μ_c E^ν_d R^ρ_{σμν}`. -/
theorem curvForm_frame_eq_riemann {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain)
    (he : e.IsSmooth 2) (a b c d : Fin (n + 1)) :
    ∑ μ : Fin (n + 1), ∑ ν : Fin (n + 1),
        e.curvForm a b μ ν x * e.frame x μ c * e.frame x ν d =
      ∑ ρ : Fin (n + 1), ∑ σ : Fin (n + 1), ∑ μ : Fin (n + 1), ∑ ν : Fin (n + 1),
        e.coframe x a ρ * e.frame x σ b * e.frame x μ c * e.frame x ν d *
          g.riemann ρ σ μ ν x := by
  have hstep : ∀ μ ν : Fin (n + 1),
      e.curvForm a b μ ν x * e.frame x μ c * e.frame x ν d =
        ∑ ρ : Fin (n + 1), ∑ σ : Fin (n + 1),
          e.coframe x a ρ * e.frame x σ b * e.frame x μ c * e.frame x ν d *
            g.riemann ρ σ μ ν x := by
    intro μ ν
    rw [e.curvForm_eq_riemann hx he a b μ ν]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
  simp_rw [hstep]
  rw [Finset.sum_comm]
  trans (∑ ν : Fin (n + 1), ∑ ρ : Fin (n + 1), ∑ μ : Fin (n + 1), ∑ σ : Fin (n + 1),
      e.coframe x a ρ * e.frame x σ b * e.frame x μ c * e.frame x ν d * g.riemann ρ σ μ ν x)
  · refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    trans (∑ ν : Fin (n + 1), ∑ σ : Fin (n + 1), ∑ μ : Fin (n + 1),
        e.coframe x a ρ * e.frame x σ b * e.frame x μ c * e.frame x ν d * g.riemann ρ σ μ ν x)
    · refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm

/-- Full 4-index frame-basis equivalence for the `(0, 4)` lowered curvature tensor:
`∑ μ, ∑ ν, Ω_{abμν} E^μ_c E^ν_d = ∑ α, ∑ β, ∑ μ, ∑ ν, E^α_a E^β_b E^μ_c E^ν_d R_{αβμν}`. -/
theorem curvFormLower_frame_eq_riemannLower {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain)
    (he : e.IsSmooth 2) (a b c d : Fin (n + 1)) :
    ∑ μ : Fin (n + 1), ∑ ν : Fin (n + 1),
        e.curvFormLower a b μ ν x * e.frame x μ c * e.frame x ν d =
      ∑ α : Fin (n + 1), ∑ β : Fin (n + 1), ∑ μ : Fin (n + 1), ∑ ν : Fin (n + 1),
        e.frame x α a * e.frame x β b * e.frame x μ c * e.frame x ν d *
          g.riemannLower α β μ ν x := by
  have hstep : ∀ μ ν : Fin (n + 1),
      e.curvFormLower a b μ ν x * e.frame x μ c * e.frame x ν d =
        ∑ α : Fin (n + 1), ∑ β : Fin (n + 1),
          e.frame x α a * e.frame x β b * e.frame x μ c * e.frame x ν d *
            g.riemannLower α β μ ν x := by
    intro μ ν
    rw [e.curvFormLower_eq_riemannLower hx he a b μ ν]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  simp_rw [hstep]
  rw [Finset.sum_comm]
  trans (∑ ν : Fin (n + 1), ∑ α : Fin (n + 1), ∑ μ : Fin (n + 1), ∑ β : Fin (n + 1),
      e.frame x α a * e.frame x β b * e.frame x μ c * e.frame x ν d * g.riemannLower α β μ ν x)
  · refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    trans (∑ ν : Fin (n + 1), ∑ β : Fin (n + 1), ∑ μ : Fin (n + 1),
        e.frame x α a * e.frame x β b * e.frame x μ c * e.frame x ν d * g.riemannLower α β μ ν x)
    · refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => Finset.sum_comm

end OrthonormalCoframe

end PseudoRiemannian
