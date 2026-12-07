import PseudoRiemannian.Integral.ChernGaussBonnet.PfaffianAlgebra

/-!
# Chern transgression 3-form, raised connection helpers, and Pfaffian expansion

Part of the 4D Chern–Gauss–Bonnet formalization (`PseudoRiemannian.Integral.ChernGaussBonnet`).
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

namespace OrthonormalCoframe

/-! ### 4. Chern transgression 3-form and Theorem 2 (`sum_partialDeriv_chernTransgression`) -/

/-- Raised spin connection 1-form `ω^{ab}_μ = η_b ω^a_{bμ}`. -/
noncomputable def connUp {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) (a b μ : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  sigDiag 3 s b * e.connForm a b μ x

theorem connUp_antisymm {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 1)
    (a b μ : Fin 4) :
    e.connUp a b μ x = -e.connUp b a μ x := by
  unfold connUp
  have hc := e.connForm_metric_compat hx he a b μ
  have hmul : sigDiag 3 s a * sigDiag 3 s b *
      (sigDiag 3 s a * e.connForm a b μ x + sigDiag 3 s b * e.connForm b a μ x) = 0 := by
    rw [hc, mul_zero]
  have ha := sigDiag_mul_self e.hs a
  have hb := sigDiag_mul_self e.hs b
  have hsum : sigDiag 3 s b * e.connForm a b μ x + sigDiag 3 s a * e.connForm b a μ x = 0 := by
    linear_combination hmul - (sigDiag 3 s b * e.connForm a b μ x) * ha -
      (sigDiag 3 s a * e.connForm b a μ x) * hb
  linarith

private theorem connUp_self {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 1)
    (a μ : Fin 4) :
    e.connUp a a μ x = 0 := by
  have h := e.connUp_antisymm hx he a a μ
  linarith

theorem contDiffOn_connUp {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {k : WithTop ℕ∞} (he : e.IsSmooth (k + 1))
    (a b μ : Fin 4) :
    ContDiffOn ℝ k (e.connUp a b μ) g.domain :=
  contDiffOn_const.mul (e.contDiffOn_connForm he a b μ)

theorem differentiableAt_connUp {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 2)
    (a b μ : Fin 4) :
    DifferentiableAt ℝ (e.connUp a b μ) x :=
  (e.differentiableAt_connForm hx he a b μ).const_mul _

theorem partialDeriv_connUp_antisymm {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 1)
    (ρ a b μ : Fin 4) :
    partialDeriv ρ (e.connUp a b μ) x = -partialDeriv ρ (e.connUp b a μ) x := by
  rw [partialDeriv_congr_on ρ g.isOpen_domain hx (fun _ hy => e.connUp_antisymm hy he a b μ),
      partialDeriv_neg]

theorem curvUp_eq {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 2)
    (a b μ ν : Fin 4) :
    sigDiag 3 s b * e.curvForm a b μ ν x =
      partialDeriv μ (e.connUp a b ν) x - partialDeriv ν (e.connUp a b μ) x +
      ∑ f : Fin 4, sigDiag 3 s f *
        (e.connUp a f μ x * e.connUp f b ν x - e.connUp a f ν x * e.connUp f b μ x) := by
  unfold curvForm connUp
  rw [partialDeriv_const_mul μ _ (e.differentiableAt_connForm hx he a b ν),
      partialDeriv_const_mul ν _ (e.differentiableAt_connForm hx he a b μ),
      mul_add, mul_sub, Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun f _ => ?_)
  have hf := sigDiag_mul_self e.hs f
  linear_combination
    (sigDiag 3 s b * (e.connForm a f μ x * e.connForm f b ν x -
      e.connForm a f ν x * e.connForm f b μ x)) * hf.symm

/-- The 4D Chern transgression 3-form represented as a contravariant 4-vector density `J^μ(x)`:
`J^μ = (1 / 2) ∑ ε_{abcd} ε_{μνρσ} ω^{ab}_ν Ω^{cd}_{ρσ}
       - (1 / 3) ∑ ε_{abcd} ε_{μνρσ} η_f ω^{ab}_ν ω^{cf}_ρ ω^{fd}_σ`. -/
noncomputable def chernTransgression {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) (x : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
          (sigDiag 3 s b * e.connForm a b ν x) *
          (sigDiag 3 s d * e.curvForm c d ρ σ x) -
  (1 / 3 : ℝ) *
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
        leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
          (sigDiag 3 s b * e.connForm a b ν x) *
          (sigDiag 3 s f * e.connForm c f ρ x) *
          (sigDiag 3 s d * e.connForm f d σ x)

noncomputable def chernJ1 {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) (x : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
    ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
        e.connUp a b ν x * partialDeriv ρ (e.connUp c d σ) x

noncomputable def chernJ2 {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) (x : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
    ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
      leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
        e.connUp a b ν x * e.connUp c f ρ x * e.connUp f d σ x

/-- Helper: antisymmetrizing a `(ρ, σ)`-dependent term against `leviCivita4 μ ν ρ σ` doubles it. -/
private theorem sum_leviCivita4_sub_swap23 (μ ν : Fin 4) (F : Fin 4 → Fin 4 → ℝ) :
    ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * (F ρ σ - F σ ρ) =
      2 * ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * F ρ σ := by
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hswap : ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * F σ ρ =
      - ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * F ρ σ := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [leviCivita4_swap23 μ ν σ ρ]; ring
  rw [hswap]; ring

/-- Helper: antisymmetrizing a `(μ, ν)`-dependent term against `leviCivita4 μ ν ρ σ` doubles it. -/
private theorem sum_leviCivita4_sub_swap01 (ρ σ : Fin 4) (F : Fin 4 → Fin 4 → ℝ) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, leviCivita4 μ ν ρ σ * (F μ ν - F ν μ) =
      2 * ∑ μ : Fin 4, ∑ ν : Fin 4, leviCivita4 μ ν ρ σ * F μ ν := by
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hswap : ∑ μ : Fin 4, ∑ ν : Fin 4, leviCivita4 μ ν ρ σ * F ν μ =
      - ∑ μ : Fin 4, ∑ ν : Fin 4, leviCivita4 μ ν ρ σ * F μ ν := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [leviCivita4_swap01 ν μ ρ σ]; ring
  rw [hswap]; ring

theorem chernTransgression_eq_J1_add_J2 {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 2)
    (μ : Fin 4) :
    e.chernTransgression x μ = e.chernJ1 x μ + (2 / 3 : ℝ) * e.chernJ2 x μ := by
  unfold chernTransgression chernJ1 chernJ2
  have hinner : ∀ a b c d ν : Fin 4,
      ∑ ρ : Fin 4, ∑ σ : Fin 4,
        leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
          (sigDiag 3 s b * e.connForm a b ν x) *
          (sigDiag 3 s d * e.curvForm c d ρ σ x) =
      2 * (∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
              e.connUp a b ν x * partialDeriv ρ (e.connUp c d σ) x) +
      2 * (∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
              e.connUp a b ν x * e.connUp c f ρ x * e.connUp f d σ x) := by
    intro a b c d ν
    let K : ℝ := leviCivita4 a b c d * e.connUp a b ν x
    let B : Fin 4 → Fin 4 → ℝ := fun ρ σ =>
      partialDeriv ρ (e.connUp c d σ) x +
        ∑ f : Fin 4, sigDiag 3 s f * e.connUp c f ρ x * e.connUp f d σ x
    have hre : ∀ ρ σ : Fin 4,
        leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
          (sigDiag 3 s b * e.connForm a b ν x) *
          (sigDiag 3 s d * e.curvForm c d ρ σ x) =
        K * (leviCivita4 μ ν ρ σ * (B ρ σ - B σ ρ)) := by
      intro ρ σ
      rw [e.curvUp_eq hx he c d ρ σ]
      dsimp only [K, B, connUp]
      have hsub : ∑ f : Fin 4, sigDiag 3 s f *
          (sigDiag 3 s f * e.connForm c f ρ x * (sigDiag 3 s d * e.connForm f d σ x) -
           sigDiag 3 s f * e.connForm c f σ x * (sigDiag 3 s d * e.connForm f d ρ x)) =
          (∑ f : Fin 4, sigDiag 3 s f * (sigDiag 3 s f * e.connForm c f ρ x) *
            (sigDiag 3 s d * e.connForm f d σ x)) -
          (∑ f : Fin 4, sigDiag 3 s f * (sigDiag 3 s f * e.connForm c f σ x) *
            (sigDiag 3 s d * e.connForm f d ρ x)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun f _ => by ring
      rw [hsub]; ring
    simp_rw [hre]
    have hpullK : (∑ ρ : Fin 4, ∑ σ : Fin 4, K * (leviCivita4 μ ν ρ σ * (B ρ σ - B σ ρ))) =
        K * ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * (B ρ σ - B σ ρ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => (Finset.mul_sum ..).symm
    rw [hpullK, sum_leviCivita4_sub_swap23 μ ν B]
    have hB : ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * B ρ σ =
        (∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * partialDeriv ρ (e.connUp c d σ) x) +
        (∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 μ ν ρ σ * (sigDiag 3 s f * e.connUp c f ρ x * e.connUp f d σ x)) := by
      dsimp only [B]
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hB]
    have h1 : K * ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * partialDeriv ρ (e.connUp c d σ) x =
        ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            e.connUp a b ν x * partialDeriv ρ (e.connUp c d σ) x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by dsimp only [K]; ring
    have h2 : K * ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 μ ν ρ σ * (sigDiag 3 s f * e.connUp c f ρ x * e.connUp f d σ x) =
        ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
            e.connUp a b ν x * e.connUp c f ρ x * e.connUp f d σ x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by dsimp only [K]; ring
    rw [mul_left_comm K 2, mul_add, h1, h2, mul_add]
  have hfirst :
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            (sigDiag 3 s b * e.connForm a b ν x) *
            (sigDiag 3 s d * e.curvForm c d ρ σ x) =
      2 * (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
                e.connUp a b ν x * partialDeriv ρ (e.connUp c d σ) x) +
      2 * (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
              leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
                e.connUp a b ν x * e.connUp c f ρ x * e.connUp f d σ x) := by
    simp_rw [hinner, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum ..).symm
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum ..).symm
  rw [hfirst]
  have hsecond :
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
            (sigDiag 3 s b * e.connForm a b ν x) *
            (sigDiag 3 s f * e.connForm c f ρ x) *
            (sigDiag 3 s d * e.connForm f d σ x) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
            e.connUp a b ν x * e.connUp c f ρ x * e.connUp f d σ x := rfl
  rw [hsecond]
  ring

/-- Smoothness of the Chern transgression 4-vector density: when `e` is `C^3`,
`e.chernTransgression · μ` is `C^1` on `g.domain`. -/
theorem contDiffOn_chernTransgression {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) (he : e.IsSmooth 3) (μ : Fin 4) :
    ContDiffOn ℝ 1 (fun y => e.chernTransgression y μ) g.domain := by
  have he2 : e.IsSmooth 2 := he.of_le (by norm_num)
  have h21 : (2 + 1 : WithTop ℕ∞) = 3 := by norm_num
  have hconn2 : ∀ a b ν : Fin 4, ContDiffOn ℝ 2 (e.connUp a b ν) g.domain :=
    fun a b ν => e.contDiffOn_connUp (k := 2) (h21.symm ▸ he) a b ν
  have hconn1 : ∀ a b ν : Fin 4, ContDiffOn ℝ 1 (e.connUp a b ν) g.domain :=
    fun a b ν => (hconn2 a b ν).of_le (by norm_num)
  have hJ1 : ContDiffOn ℝ 1 (fun y => e.chernJ1 y μ) g.domain := by
    unfold chernJ1
    refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ContDiffOn.sum fun c _ =>
      ContDiffOn.sum fun d _ => ContDiffOn.sum fun ν _ => ContDiffOn.sum fun ρ _ =>
        ContDiffOn.sum fun σ _ => ?_
    exact (contDiffOn_const.mul (hconn1 a b ν)).mul
      (contDiffOn_partialDeriv ρ g.isOpen_domain (hconn2 c d σ))
  have hJ2 : ContDiffOn ℝ 1 (fun y => e.chernJ2 y μ) g.domain := by
    unfold chernJ2
    refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ContDiffOn.sum fun c _ =>
      ContDiffOn.sum fun d _ => ContDiffOn.sum fun ν _ => ContDiffOn.sum fun ρ _ =>
        ContDiffOn.sum fun σ _ => ContDiffOn.sum fun f _ => ?_
    exact ((contDiffOn_const.mul (hconn1 a b ν)).mul (hconn1 c f ρ)).mul (hconn1 f d σ)
  exact (hJ1.add (contDiffOn_const.mul hJ2)).congr fun y hy =>
    e.chernTransgression_eq_J1_add_J2 hy he2 μ

/-- Pure 4D algebraic vanishing of the quartic `ω⁴` term in the Pfaffian expansion:
for any `W_{abμ} = -W_{baμ}`, `∑ ε_{abcd} ε_{μνρσ} η_f η_g W_{afμ} W_{fbν} W_{cgρ} W_{gdσ} = 0`. -/
private theorem quartic_connUp_vanishes (η : Fin 4 → ℝ) (W : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hanti : ∀ a b μ, W a b μ = -W b a μ) :
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        ∑ f : Fin 4, ∑ g : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * η g *
            W a f μ * W f b ν * W c g ρ * W g d σ = 0 := by
  have hself : ∀ a μ, W a a μ = 0 := fun a μ => by have := hanti a a μ; linarith
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
  by_cases hbij : Function.Bijective ![a, b, c, d]
  · -- Pull `f, g` outside `μ, ν, ρ, σ`
    have hswap : ∀ f g : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 μ ν ρ σ * (W a f μ * W f b ν * W c g ρ * W g d σ) = 0 := by
      intro f g
      by_cases hfa : f = a
      · subst hfa; simp [hself]
      by_cases hfb : f = b
      · subst hfb; simp [hself]
      by_cases hgc : g = c
      · subst hgc; simp [hself]
      by_cases hgd : g = d
      · subst hgd; simp [hself]
      -- Since `![a,b,c,d]` is surjective, `f ∈ {c, d}` and `g ∈ {a, b}`
      have hf_cd : f = c ∨ f = d := by
        rcases hbij.2 f with ⟨i, hi⟩
        fin_cases i
        · exact absurd hi.symm hfa
        · exact absurd hi.symm hfb
        · exact Or.inl hi.symm
        · exact Or.inr hi.symm
      have hg_ab : g = a ∨ g = b := by
        rcases hbij.2 g with ⟨i, hi⟩
        fin_cases i
        · exact Or.inl hi.symm
        · exact Or.inr hi.symm
        · exact absurd hi.symm hgc
        · exact absurd hi.symm hgd
      rcases hf_cd with rfl | rfl <;> rcases hg_ab with rfl | rfl
      · -- `f = c, g = a` (here `a` is `g` and `c` is `f`): swap `μ ↔ ρ`
        have hneg :
            ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * (W g f μ * W f b ν * W f g ρ * W g d σ) =
            - ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * (W g f μ * W f b ν * W f g ρ * W g d σ) := by
          trans (∑ ν : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * (W g f μ * W f b ν * W f g ρ * W g d σ))
          · exact Finset.sum_comm
          trans (∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * (W g f μ * W f b ν * W f g ρ * W g d σ))
          · exact Finset.sum_congr rfl fun ν _ => Finset.sum_comm
          trans (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * (W g f μ * W f b ν * W f g ρ * W g d σ))
          · exact Finset.sum_comm
          trans (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
              -(leviCivita4 ρ ν μ σ * (W g f ρ * W f b ν * W f g μ * W g d σ)))
          · refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ν _ =>
              Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ => ?_
            rw [leviCivita4_swap02 ρ ν μ σ, hanti g f μ, hanti f g ρ]; ring
          · simp only [Finset.sum_neg_distrib]
        linarith
      · -- `f = c, g = b` (here `b` is `g` and `c` is `f`): swap `ν ↔ ρ`
        have hneg :
            ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * (W a f μ * W f g ν * W f g ρ * W g d σ) =
            - ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * (W a f μ * W f g ν * W f g ρ * W g d σ) := by
          trans (∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
              -(leviCivita4 μ ρ ν σ * (W a f μ * W f g ρ * W f g ν * W g d σ)))
          · refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ν _ =>
              Finset.sum_congr rfl fun σ _ => ?_
            rw [leviCivita4_swap12 μ ρ ν σ]; ring
          · simp only [Finset.sum_neg_distrib]
        linarith
      · -- `f = d, g = a` (here `a` is `g` and `d` is `f`): swap `μ ↔ σ`
        have hneg :
            ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * (W g f μ * W f b ν * W c g ρ * W g f σ) =
            - ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * (W g f μ * W f b ν * W c g ρ * W g f σ) := by
          have hsw03 : ∀ x y z w : Fin 4, leviCivita4 w y z x = -leviCivita4 x y z w := by
            intro x y z w
            rw [leviCivita4_swap02 z y w x, leviCivita4_swap23 z y x w, leviCivita4_swap02 x y z w]
            ring
          have hcomm03 : ∀ F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
              (∑ μ, ∑ ν, ∑ ρ, ∑ σ, F μ ν ρ σ) = (∑ σ, ∑ ν, ∑ ρ, ∑ μ, F μ ν ρ σ) := by
            intro F
            rw [Finset.sum_comm]
            trans (∑ ν, ∑ ρ, ∑ μ, ∑ σ, F μ ν ρ σ)
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            trans (∑ ν, ∑ ρ, ∑ σ, ∑ μ, F μ ν ρ σ)
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            trans (∑ ν, ∑ σ, ∑ ρ, ∑ μ, F μ ν ρ σ)
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            exact Finset.sum_comm
          refine Eq.trans (hcomm03 (fun μ ν ρ σ =>
              leviCivita4 μ ν ρ σ * (W g f μ * W f b ν * W c g ρ * W g f σ))) ?_
          trans (∑ σ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4,
              -(leviCivita4 σ ν ρ μ * (W g f σ * W f b ν * W c g ρ * W g f μ)))
          · refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ =>
              Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun μ _ => ?_
            rw [hsw03 σ ν ρ μ]; ring
          · simp only [Finset.sum_neg_distrib]
        linarith
      · -- `f = d, g = b` (here `b` is `g` and `d` is `f`): swap `ν ↔ σ`
        have hneg :
            ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * (W a f μ * W f g ν * W c g ρ * W g f σ) =
            - ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * (W a f μ * W f g ν * W c g ρ * W g f σ) := by
          have hsw13 : ∀ x y z w : Fin 4, leviCivita4 x w z y = -leviCivita4 x y z w := by
            intro x y z w
            rw [leviCivita4_swap12 x z w y, leviCivita4_swap23 x z y w, leviCivita4_swap12 x y z w]
            ring
          trans (∑ μ : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4,
              leviCivita4 μ ν ρ σ * (W a f μ * W f g ν * W c g ρ * W g f σ))
          · refine Finset.sum_congr rfl fun μ _ => ?_
            trans (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
                leviCivita4 μ ν ρ σ * (W a f μ * W f g ν * W c g ρ * W g f σ))
            · exact Finset.sum_comm
            trans (∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4,
                leviCivita4 μ ν ρ σ * (W a f μ * W f g ν * W c g ρ * W g f σ))
            · exact Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
            exact Finset.sum_comm
          trans (∑ μ : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4,
              -(leviCivita4 μ σ ρ ν * (W a f μ * W f g σ * W c g ρ * W g f ν)))
          · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ =>
              Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ν _ => ?_
            rw [hsw13 μ σ ρ ν, hanti f g ν, hanti g f σ]; ring
          · simp only [Finset.sum_neg_distrib]
        linarith
    -- Commute `f, g` outside `μ, ν, ρ, σ` and apply `hswap`
    have hcomm :
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4, ∑ g : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * η g *
            W a f μ * W f b ν * W c g ρ * W g d σ =
        ∑ f : Fin 4, ∑ g : Fin 4, (leviCivita4 a b c d * η f * η g) *
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 μ ν ρ σ * (W a f μ * W f b ν * W c g ρ * W g d σ) := by
      have h1 : ∀ f : Fin 4,
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ g : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * η g *
              W a f μ * W f b ν * W c g ρ * W g d σ) =
          ∑ g : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * η g *
              W a f μ * W f b ν * W c g ρ * W g d σ :=
        fun f => sum_comm_4_1 _
      rw [sum_comm_4_1 (fun μ ν ρ σ f => ∑ g : Fin 4,
        leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * η g *
          W a f μ * W f b ν * W c g ρ * W g d σ)]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [h1 f]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hcomm]
    exact Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun g _ => by rw [hswap f g, mul_zero]
  · have h0 : leviCivita4 a b c d = 0 := by unfold leviCivita4; rw [dite_eq_right hbij]
    simp [h0]

private theorem sum_comm_2_2 {α : Type*} [Fintype α] (F : α → α → α → α → ℝ) :
    (∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, F a b c d) =
    (∑ c : α, ∑ d : α, ∑ a : α, ∑ b : α, F a b c d) := by
  rw [Finset.sum_comm]
  trans (∑ b : α, ∑ c : α, ∑ a : α, ∑ d : α, F a b c d)
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  trans (∑ b : α, ∑ d : α, ∑ a : α, F a b c d)
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Expansion of `e.pfaffianDensity x` into `∂ω · ∂ω` and `2 ∂ω · ω · ω` terms (the `ω⁴` term
vanishes identically in 4D). -/
theorem pfaffianDensity_eq_domega_plus_cubic {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 2) :
    e.pfaffianDensity x =
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            partialDeriv μ (e.connUp a b ν) x * partialDeriv ρ (e.connUp c d σ) x) +
      2 * (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
            partialDeriv μ (e.connUp a b ν) x * e.connUp c f ρ x * e.connUp f d σ x) := by
  have he1 : e.IsSmooth 1 := he.of_le (by norm_num)
  let A : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b μ ν =>
    partialDeriv μ (e.connUp a b ν) x +
      ∑ f : Fin 4, sigDiag 3 s f * e.connUp a f μ x * e.connUp f b ν x
  have hcurvA : ∀ a b μ ν : Fin 4,
      sigDiag 3 s b * e.curvForm a b μ ν x = A a b μ ν - A a b ν μ := by
    intro a b μ ν
    rw [e.curvUp_eq hx he a b μ ν]
    dsimp only [A]
    have hsub : ∑ f : Fin 4, sigDiag 3 s f *
        (e.connUp a f μ x * e.connUp f b ν x - e.connUp a f ν x * e.connUp f b μ x) =
        (∑ f : Fin 4, sigDiag 3 s f * e.connUp a f μ x * e.connUp f b ν x) -
        (∑ f : Fin 4, sigDiag 3 s f * e.connUp a f ν x * e.connUp f b μ x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f _ => by ring
    rw [hsub]; ring
  have hpfA :
      e.pfaffianDensity x =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * A a b μ ν * A c d ρ σ := by
    unfold pfaffianDensity
    have hinner : ∀ a b c d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            (sigDiag 3 s b * e.curvForm a b μ ν x) *
            (sigDiag 3 s d * e.curvForm c d ρ σ x) =
        4 * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * A a b μ ν * A c d ρ σ := by
      intro a b c d
      simp_rw [hcurvA]
      have h1 : ∀ μ ν : Fin 4,
          ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * (A a b μ ν - A a b ν μ) * (A c d ρ σ - A c d σ ρ) =
          2 * ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * (A a b μ ν - A a b ν μ) * A c d ρ σ := by
        intro μ ν
        have hl : ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * (A a b μ ν - A a b ν μ) * (A c d ρ σ - A c d σ ρ) =
            (leviCivita4 a b c d * (A a b μ ν - A a b ν μ)) *
              ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * (A c d ρ σ - A c d σ ρ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
        rw [hl, sum_leviCivita4_sub_swap23 μ ν (A c d)]
        rw [show (leviCivita4 a b c d * (A a b μ ν - A a b ν μ)) *
              (2 * ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * A c d ρ σ) =
            2 * ((leviCivita4 a b c d * (A a b μ ν - A a b ν μ)) *
              ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * A c d ρ σ) by ring]
        refine congrArg (2 * ·) ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
      have h2 : ∀ ρ σ : Fin 4,
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * (A a b μ ν - A a b ν μ) * A c d ρ σ =
          2 * ∑ μ : Fin 4, ∑ ν : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * A a b μ ν * A c d ρ σ := by
        intro ρ σ
        have hl : ∑ μ : Fin 4, ∑ ν : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * (A a b μ ν - A a b ν μ) * A c d ρ σ =
            (leviCivita4 a b c d * A c d ρ σ) *
              ∑ μ : Fin 4, ∑ ν : Fin 4, leviCivita4 μ ν ρ σ * (A a b μ ν - A a b ν μ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => by ring
        rw [hl, sum_leviCivita4_sub_swap01 ρ σ (A a b)]
        rw [← mul_assoc, mul_comm (leviCivita4 a b c d * A c d ρ σ) 2, mul_assoc]
        refine congrArg (2 * ·) ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => by ring
      calc
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * (A a b μ ν - A a b ν μ) * (A c d ρ σ - A c d σ ρ)
          = ∑ μ : Fin 4, ∑ ν : Fin 4, 2 * ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 a b c d * leviCivita4 μ ν ρ σ * (A a b μ ν - A a b ν μ) * A c d ρ σ :=
            Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => h1 μ ν
        _ = 2 * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 a b c d * leviCivita4 μ ν ρ σ * (A a b μ ν - A a b ν μ) * A c d ρ σ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => (Finset.mul_sum ..).symm
        _ = 2 * ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              leviCivita4 a b c d * leviCivita4 μ ν ρ σ * (A a b μ ν - A a b ν μ) * A c d ρ σ := by
            rw [sum_comm_2_2]
        _ = 2 * ∑ ρ : Fin 4, ∑ σ : Fin 4, 2 * ∑ μ : Fin 4, ∑ ν : Fin 4,
              leviCivita4 a b c d * leviCivita4 μ ν ρ σ * A a b μ ν * A c d ρ σ := by
            refine congrArg (2 * ·) (Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => h2 ρ σ)
        _ = 4 * ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              leviCivita4 a b c d * leviCivita4 μ ν ρ σ * A a b μ ν * A c d ρ σ := by
            rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc]
            refine congrArg (2 * ·) ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => (Finset.mul_sum ..).symm
        _ = 4 * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 a b c d * leviCivita4 μ ν ρ σ * A a b μ ν * A c d ρ σ := by
            rw [sum_comm_2_2]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
    rw [hinner a b c d]; ring
  rw [hpfA]
  have hsplit : ∀ a b c d μ ν ρ σ : Fin 4,
      leviCivita4 a b c d * leviCivita4 μ ν ρ σ * A a b μ ν * A c d ρ σ =
      (leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
        partialDeriv μ (e.connUp a b ν) x * partialDeriv ρ (e.connUp c d σ) x) +
      (∑ f : Fin 4, leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
        partialDeriv μ (e.connUp a b ν) x * e.connUp c f ρ x * e.connUp f d σ x) +
      (∑ f : Fin 4, leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
        e.connUp a f μ x * e.connUp f b ν x * partialDeriv ρ (e.connUp c d σ) x) +
      (∑ f : Fin 4, ∑ g : Fin 4, leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
        sigDiag 3 s f * sigDiag 3 s g *
        e.connUp a f μ x * e.connUp f b ν x * e.connUp c g ρ x * e.connUp g d σ x) := by
    intro a b c d μ ν ρ σ
    dsimp only [A]
    let C : ℝ := leviCivita4 a b c d * leviCivita4 μ ν ρ σ
    let D1 : ℝ := partialDeriv μ (e.connUp a b ν) x
    let D2 : ℝ := partialDeriv ρ (e.connUp c d σ) x
    let Q1 : ℝ := ∑ f : Fin 4, sigDiag 3 s f * e.connUp a f μ x * e.connUp f b ν x
    let Q2 : ℝ := ∑ g : Fin 4, sigDiag 3 s g * e.connUp c g ρ x * e.connUp g d σ x
    have hmul : C * (D1 + Q1) * (D2 + Q2) = C * D1 * D2 + C * D1 * Q2 + C * Q1 * D2 + C * Q1 * Q2 := by ring
    change C * (D1 + Q1) * (D2 + Q2) = _
    rw [hmul]
    have ht2 : C * D1 * Q2 = ∑ f : Fin 4, C * sigDiag 3 s f * D1 * e.connUp c f ρ x * e.connUp f d σ x := by
      dsimp only [Q2]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by ring
    have ht3 : C * Q1 * D2 = ∑ f : Fin 4, C * sigDiag 3 s f * e.connUp a f μ x * e.connUp f b ν x * D2 := by
      dsimp only [Q1]; rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun f _ => by ring
    have ht4 : C * Q1 * Q2 = ∑ f : Fin 4, ∑ g : Fin 4,
        C * sigDiag 3 s f * sigDiag 3 s g *
          e.connUp a f μ x * e.connUp f b ν x * e.connUp c g ρ x * e.connUp g d σ x := by
      dsimp only [Q1, Q2]
      rw [show C * (∑ f : Fin 4, sigDiag 3 s f * e.connUp a f μ x * e.connUp f b ν x) =
            ∑ f : Fin 4, C * (sigDiag 3 s f * e.connUp a f μ x * e.connUp f b ν x) from Finset.mul_sum ..,
          Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => by ring
    rw [ht2, ht3, ht4]
  have hsplit8 :
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * A a b μ ν * A c d ρ σ) =
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            partialDeriv μ (e.connUp a b ν) x * partialDeriv ρ (e.connUp c d σ) x) +
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
            partialDeriv μ (e.connUp a b ν) x * e.connUp c f ρ x * e.connUp f d σ x) +
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
            e.connUp a f μ x * e.connUp f b ν x * partialDeriv ρ (e.connUp c d σ) x) +
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4, ∑ g : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            sigDiag 3 s f * sigDiag 3 s g *
            e.connUp a f μ x * e.connUp f b ν x * e.connUp c g ρ x * e.connUp g d σ x) := by
    have hcongr := Finset.sum_congr (s₁ := Finset.univ) rfl fun a _ =>
      Finset.sum_congr (s₁ := Finset.univ) rfl fun b _ =>
      Finset.sum_congr (s₁ := Finset.univ) rfl fun c _ =>
      Finset.sum_congr (s₁ := Finset.univ) rfl fun d _ =>
      Finset.sum_congr (s₁ := Finset.univ) rfl fun μ _ =>
      Finset.sum_congr (s₁ := Finset.univ) rfl fun ν _ =>
      Finset.sum_congr (s₁ := Finset.univ) rfl fun ρ _ =>
      Finset.sum_congr (s₁ := Finset.univ) rfl fun σ _ => hsplit a b c d μ ν ρ σ
    have hsum8_add : ∀ (F G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∑ a, ∑ b, ∑ c, ∑ d, ∑ μ, ∑ ν, ∑ ρ, ∑ σ, (F a b c d μ ν ρ σ + G a b c d μ ν ρ σ)) =
        (∑ a, ∑ b, ∑ c, ∑ d, ∑ μ, ∑ ν, ∑ ρ, ∑ σ, F a b c d μ ν ρ σ) +
        (∑ a, ∑ b, ∑ c, ∑ d, ∑ μ, ∑ ν, ∑ ρ, ∑ σ, G a b c d μ ν ρ σ) := by
      intro F G
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ν _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Finset.sum_add_distrib]
    rw [hcongr, hsum8_add, hsum8_add, hsum8_add]
  rw [hsplit8]
  have hcross :
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
            e.connUp a f μ x * e.connUp f b ν x * partialDeriv ρ (e.connUp c d σ) x) =
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
            partialDeriv μ (e.connUp a b ν) x * e.connUp c f ρ x * e.connUp f d σ x) := by
    rw [sum_comm_2_2 (fun a b c d => ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
      leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
        e.connUp a f μ x * e.connUp f b ν x * partialDeriv ρ (e.connUp c d σ) x)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [sum_comm_2_2 (fun μ ν ρ σ => ∑ f : Fin 4,
      leviCivita4 c d a b * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
        e.connUp c f μ x * e.connUp f d ν x * partialDeriv ρ (e.connUp a b σ) x)]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
      Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun f _ => ?_
    rw [leviCivita4_swap_pairs a b c d, leviCivita4_swap_pairs μ ν ρ σ]
    ring
  have hquart := quartic_connUp_vanishes (sigDiag 3 s) (fun a b μ => e.connUp a b μ x)
    (fun a b μ => e.connUp_antisymm hx he1 a b μ)
  rw [hcross, hquart]
  ring

end OrthonormalCoframe

end PseudoRiemannian
