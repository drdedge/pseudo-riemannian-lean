import PseudoRiemannian.Integral.ChernGaussBonnet.LeviCivita4

/-!
# 4D Pfaffian density and frame-component algebraic identity

Part of the 4D Chern–Gauss–Bonnet formalization (`PseudoRiemannian.Integral.ChernGaussBonnet`).
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-! ### 3. 4D Pfaffian density and Theorem 1 (`pfaffianDensity_eq_det_mul_gaussBonnet`) -/

namespace OrthonormalCoframe

/-- The 4D Pfaffian coordinate density of the Cartan curvature 2-form for an orthonormal coframe
`e : OrthonormalCoframe 3 g s`:
`Pf(Ω) = (1 / 4) * ∑ ε_{abcd} ε_{μνρσ} Ω^{ab}_{μν} Ω^{cd}_{ρσ}`,
where `Ω^{ab}_{μν} = η_b Ω^a_{bμν}`. -/
noncomputable def pfaffianDensity {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) (x : Fin 4 → ℝ) : ℝ :=
  (1 / 4 : ℝ) *
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
          (sigDiag 3 s b * e.curvForm a b μ ν x) *
          (sigDiag 3 s d * e.curvForm c d ρ σ x)

theorem sum_comm_4_1 {α β : Type*} [Fintype α] [Fintype β]
    (F : α → α → α → α → β → ℝ) :
    (∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, ∑ σ : β, F a b c d σ) =
    (∑ σ : β, ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, F a b c d σ) := by
  trans (∑ a : α, ∑ b : α, ∑ c : α, ∑ σ : β, ∑ d : α, F a b c d σ)
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  trans (∑ a : α, ∑ b : α, ∑ σ : β, ∑ c : α, ∑ d : α, F a b c d σ)
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  trans (∑ a : α, ∑ σ : β, ∑ b : α, ∑ c : α, ∑ d : α, F a b c d σ)
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  exact Finset.sum_comm

theorem sum_comm_4_4 {α : Type*} [Fintype α]
    (F : α → α → α → α → α → α → α → α → ℝ) :
    (∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, ∑ p : α, ∑ q : α, ∑ r : α, ∑ t : α,
      F a b c d p q r t) =
    (∑ p : α, ∑ q : α, ∑ r : α, ∑ t : α, ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α,
      F a b c d p q r t) := by
  trans (∑ a : α, ∑ b : α, ∑ c : α, ∑ p : α, ∑ q : α, ∑ r : α, ∑ t : α, ∑ d : α,
      F a b c d p q r t)
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => (sum_comm_4_1 _).symm
  trans (∑ a : α, ∑ b : α, ∑ p : α, ∑ q : α, ∑ r : α, ∑ t : α, ∑ c : α, ∑ d : α,
      F a b c d p q r t)
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (sum_comm_4_1 _).symm
  trans (∑ a : α, ∑ p : α, ∑ q : α, ∑ r : α, ∑ t : α, ∑ b : α, ∑ c : α, ∑ d : α,
      F a b c d p q r t)
  · exact Finset.sum_congr rfl fun _ _ => (sum_comm_4_1 _).symm
  exact (sum_comm_4_1 _).symm

/-- Summing a function of `(σ 0, σ 1)` over all `σ : Equiv.Perm (Fin 4)` equals
`2 * ∑ p, ∑ q, if p ≠ q then f p q else 0`. -/
private theorem sum_perm_fin4_pair (f : Fin 4 → Fin 4 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 4), f (σ 0) (σ 1) =
      2 * ∑ p : Fin 4, ∑ q : Fin 4, if p ≠ q then f p q else 0 := by
  have hsq : ∀ σ : Equiv.Perm (Fin 4),
      f (σ 0) (σ 1) = (Equiv.Perm.sign σ : ℝ) * ((Equiv.Perm.sign σ : ℝ) * f (σ 0) (σ 1)) := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  have h1 : ∑ σ : Equiv.Perm (Fin 4), f (σ 0) (σ 1) =
      ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4,
        leviCivita4 p q r t * (leviCivita4 p q r t * f p q) := by
    rw [sum_leviCivita4_mul (fun p q r t => leviCivita4 p q r t * f p q)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [leviCivita4_perm σ]
    exact hsq σ
  rw [h1]
  have hlc_sq : ∀ p q r t : Fin 4,
      leviCivita4 p q r t * (leviCivita4 p q r t * f p q) =
        (if p ≠ q ∧ p ≠ r ∧ p ≠ t ∧ q ≠ r ∧ q ≠ t ∧ r ≠ t then (1 : ℝ) else 0) * f p q := by
    intro p q r t
    by_cases hbij : Function.Bijective ![p, q, r, t]
    · have hdist : p ≠ q ∧ p ≠ r ∧ p ≠ t ∧ q ≠ r ∧ q ≠ t ∧ r ≠ t := by
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · exact absurd (hbij.1 (show ![p, q, r, t] 0 = ![p, q, r, t] 1 from h)) (by decide)
        · exact absurd (hbij.1 (show ![p, q, r, t] 0 = ![p, q, r, t] 2 from h)) (by decide)
        · exact absurd (hbij.1 (show ![p, q, r, t] 0 = ![p, q, r, t] 3 from h)) (by decide)
        · exact absurd (hbij.1 (show ![p, q, r, t] 1 = ![p, q, r, t] 2 from h)) (by decide)
        · exact absurd (hbij.1 (show ![p, q, r, t] 1 = ![p, q, r, t] 3 from h)) (by decide)
        · exact absurd (hbij.1 (show ![p, q, r, t] 2 = ![p, q, r, t] 3 from h)) (by decide)
      have hlc : leviCivita4 p q r t * leviCivita4 p q r t = 1 := by
        unfold leviCivita4; rw [dite_eq_left hbij]
        rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective ![p, q, r, t] hbij)) with h | h <;> simp [h]
      rw [ite_eq_left hdist, one_mul, ← mul_assoc, hlc, one_mul]
    · have hnot : ¬(p ≠ q ∧ p ≠ r ∧ p ≠ t ∧ q ≠ r ∧ q ≠ t ∧ r ≠ t) := by
        rintro ⟨hpq, hpr, hpt, hqr, hqt, hrt⟩
        apply hbij
        rw [← Finite.injective_iff_bijective]
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          first | rfl | exact absurd hij hpq | exact absurd hij hpr | exact absurd hij hpt |
                  exact absurd hij hqr | exact absurd hij hqt | exact absurd hij hrt |
                  exact absurd hij.symm hpq | exact absurd hij.symm hpr | exact absurd hij.symm hpt |
                  exact absurd hij.symm hqr | exact absurd hij.symm hqt | exact absurd hij.symm hrt
      have hlc : leviCivita4 p q r t = 0 := by unfold leviCivita4; rw [dite_eq_right hbij]
      rw [ite_eq_right hnot, zero_mul, hlc, zero_mul]
  simp_rw [hlc_sq, ← Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hcount : (∑ r : Fin 4, ∑ t : Fin 4,
      if p ≠ q ∧ p ≠ r ∧ p ≠ t ∧ q ≠ r ∧ q ≠ t ∧ r ≠ t then (1 : ℝ) else 0) =
      if p ≠ q then 2 else 0 := by
    fin_cases p <;> fin_cases q <;> simp only [Fin.sum_univ_four] <;> norm_num
  rw [hcount]
  split_ifs <;> ring

/-- Pure 4D algebraic curvature identity: for any `(0, 4)` tensor `R` on `Fin 4` with the
algebraic Riemann symmetries (antisymmetry in each pair and pair symmetry) and diagonal
metric `η`,
`(1 / 4) * ∑ ε_{abcd} ε_{pqrt} (η_a η_b R_{abpq}) (η_c η_d R_{cdrt}) = K - 4 Ric² + R²`. -/
theorem pfaffian_frame_algebra (η : Fin 4 → ℝ) (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h1 : ∀ a b c d, R a b c d = -R b a c d)
    (h2 : ∀ a b c d, R a b c d = -R a b d c)
    (h3 : ∀ a b c d, R a b c d = R c d a b) :
    (1 / 4 : ℝ) *
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4,
          leviCivita4 a b c d * leviCivita4 p q r t *
            (η a * η b * R a b p q) * (η c * η d * R c d r t) =
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        η a * η b * η c * η d * R a b c d * R a b c d) -
      4 * (∑ b : Fin 4, ∑ d : Fin 4, η b * η d *
        (∑ a : Fin 4, η a * R a b a d) * (∑ c : Fin 4, η c * R c b c d)) +
      (∑ a : Fin 4, ∑ b : Fin 4, η a * η b * R a b a b) ^ 2 := by
  let T : Equiv.Perm (Fin 4) → ℝ := fun σ =>
    (Equiv.Perm.sign σ : ℝ) *
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        η a * η b * η c * η d *
          R a b (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1)) *
          R c d (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3))
  have hstep1 :
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4,
          leviCivita4 a b c d * leviCivita4 p q r t *
            (η a * η b * R a b p q) * (η c * η d * R c d r t) =
      ∑ σ : Equiv.Perm (Fin 4), T σ := by
    have hinner : ∀ a b c d : Fin 4,
        ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4,
          leviCivita4 a b c d * leviCivita4 p q r t *
            (η a * η b * R a b p q) * (η c * η d * R c d r t) =
        ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
          (η a * η b * η c * η d *
            R a b (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1)) *
            R c d (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3))) := by
      intro a b c d
      have hre : ∀ p q r t : Fin 4,
          leviCivita4 a b c d * leviCivita4 p q r t *
            (η a * η b * R a b p q) * (η c * η d * R c d r t) =
          leviCivita4 a b c d * leviCivita4 p q r t *
            (η a * η b * η c * η d * R a b p q * R c d r t) := fun _ _ _ _ => by ring
      simp_rw [hre]
      exact sum_leviCivita4_mul_leviCivita4 a b c d
        (fun p q r t => η a * η b * η c * η d * R a b p q * R c d r t)
    simp_rw [hinner]
    rw [sum_comm_4_1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp_rw [T, Finset.mul_sum]
  rw [hstep1]
  -- Symmetry lemmas for `T`
  have hvec0 : ∀ a b c d : Fin 4, ![a, b, c, d] 0 = a := fun _ _ _ _ => rfl
  have hvec1 : ∀ a b c d : Fin 4, ![a, b, c, d] 1 = b := fun _ _ _ _ => rfl
  have hvec2 : ∀ a b c d : Fin 4, ![a, b, c, d] 2 = c := fun _ _ _ _ => rfl
  have hvec3 : ∀ a b c d : Fin 4, ![a, b, c, d] 3 = d := fun _ _ _ _ => rfl
  let sw01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let sw23 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hT_r01 : ∀ σ : Equiv.Perm (Fin 4), T (σ * sw01) = T σ := by
    intro σ
    simp only [T, sw01, map_mul, Units.val_mul, Int.cast_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
    have hsw : ∀ a b c d : Fin 4,
        R a b (![a, b, c, d] ((σ * Equiv.swap (0 : Fin 4) 1) 0))
              (![a, b, c, d] ((σ * Equiv.swap (0 : Fin 4) 1) 1)) *
        R c d (![a, b, c, d] ((σ * Equiv.swap (0 : Fin 4) 1) 2))
              (![a, b, c, d] ((σ * Equiv.swap (0 : Fin 4) 1) 3)) =
        -(R a b (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1)) *
          R c d (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3))) := by
      intro a b c d
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1),
        Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 1)]
      rw [h2 a b (![a, b, c, d] (σ 1)) (![a, b, c, d] (σ 0))]
      ring
    have hsum : ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          η a * η b * η c * η d *
            R a b (![a, b, c, d] ((σ * Equiv.swap (0 : Fin 4) 1) 0))
                  (![a, b, c, d] ((σ * Equiv.swap (0 : Fin 4) 1) 1)) *
            R c d (![a, b, c, d] ((σ * Equiv.swap (0 : Fin 4) 1) 2))
                  (![a, b, c, d] ((σ * Equiv.swap (0 : Fin 4) 1) 3)) =
        - ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          η a * η b * η c * η d *
            R a b (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1)) *
            R c d (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3)) := by
      simp_rw [mul_assoc, hsw, mul_neg, Finset.sum_neg_distrib]
    rw [hsum]; norm_num
  have hT_r23 : ∀ σ : Equiv.Perm (Fin 4), T (σ * sw23) = T σ := by
    intro σ
    simp only [T, sw23, map_mul, Units.val_mul, Int.cast_mul,
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
    have hsw : ∀ a b c d : Fin 4,
        R a b (![a, b, c, d] ((σ * Equiv.swap (2 : Fin 4) 3) 0))
              (![a, b, c, d] ((σ * Equiv.swap (2 : Fin 4) 3) 1)) *
        R c d (![a, b, c, d] ((σ * Equiv.swap (2 : Fin 4) 3) 2))
              (![a, b, c, d] ((σ * Equiv.swap (2 : Fin 4) 3) 3)) =
        -(R a b (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1)) *
          R c d (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3))) := by
      intro a b c d
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3),
        Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3)]
      rw [h2 c d (![a, b, c, d] (σ 3)) (![a, b, c, d] (σ 2))]
      ring
    have hsum : ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          η a * η b * η c * η d *
            R a b (![a, b, c, d] ((σ * Equiv.swap (2 : Fin 4) 3) 0))
                  (![a, b, c, d] ((σ * Equiv.swap (2 : Fin 4) 3) 1)) *
            R c d (![a, b, c, d] ((σ * Equiv.swap (2 : Fin 4) 3) 2))
                  (![a, b, c, d] ((σ * Equiv.swap (2 : Fin 4) 3) 3)) =
        - ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          η a * η b * η c * η d *
            R a b (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1)) *
            R c d (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3)) := by
      simp_rw [mul_assoc, hsw, mul_neg, Finset.sum_neg_distrib]
    rw [hsum]; norm_num
  have hT_l01 : ∀ σ : Equiv.Perm (Fin 4), T (sw01 * σ) = T σ := by
    intro σ
    simp only [T, sw01, map_mul, Units.val_mul, Int.cast_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
    have hvec : ∀ a b c d k : Fin 4,
        ![a, b, c, d] (Equiv.swap (0 : Fin 4) 1 k) = ![b, a, c, d] k := by
      intro a b c d k; fin_cases k <;> rfl
    have hsum : ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          η a * η b * η c * η d *
            R a b (![a, b, c, d] ((Equiv.swap (0 : Fin 4) 1 * σ) 0))
                  (![a, b, c, d] ((Equiv.swap (0 : Fin 4) 1 * σ) 1)) *
            R c d (![a, b, c, d] ((Equiv.swap (0 : Fin 4) 1 * σ) 2))
                  (![a, b, c, d] ((Equiv.swap (0 : Fin 4) 1 * σ) 3)) =
        - ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          η a * η b * η c * η d *
            R a b (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1)) *
            R c d (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3)) := by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, hvec]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [h1 b a (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1))]
      ring
    rw [hsum]; norm_num
  have hT_l23 : ∀ σ : Equiv.Perm (Fin 4), T (sw23 * σ) = T σ := by
    intro σ
    simp only [T, sw23, map_mul, Units.val_mul, Int.cast_mul,
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
    have hvec : ∀ a b c d k : Fin 4,
        ![a, b, c, d] (Equiv.swap (2 : Fin 4) 3 k) = ![a, b, d, c] k := by
      intro a b c d k; fin_cases k <;> rfl
    have hsum : ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          η a * η b * η c * η d *
            R a b (![a, b, c, d] ((Equiv.swap (2 : Fin 4) 3 * σ) 0))
                  (![a, b, c, d] ((Equiv.swap (2 : Fin 4) 3 * σ) 1)) *
            R c d (![a, b, c, d] ((Equiv.swap (2 : Fin 4) 3 * σ) 2))
                  (![a, b, c, d] ((Equiv.swap (2 : Fin 4) 3 * σ) 3)) =
        - ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          η a * η b * η c * η d *
            R a b (![a, b, c, d] (σ 0)) (![a, b, c, d] (σ 1)) *
            R c d (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3)) := by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, hvec]
      refine Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_comm) ?_
      simp_rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [h1 d c (![a, b, c, d] (σ 2)) (![a, b, c, d] (σ 3))]
      ring
    rw [hsum]; norm_num
  -- Evaluate the 3 canonical permutations
  let R2 : ℝ := (∑ a : Fin 4, ∑ b : Fin 4, η a * η b * R a b a b) ^ 2
  let K : ℝ := ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
    η a * η b * η c * η d * R a b c d * R a b c d
  let Ric2 : ℝ := ∑ b : Fin 4, ∑ d : Fin 4, η b * η d *
    (∑ a : Fin 4, η a * R a b a d) * (∑ c : Fin 4, η c * R c b c d)
  have hT_id : T 1 = R2 := by
    simp only [T, map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq,
      hvec0, hvec1, hvec2, hvec3, R2, sq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  let pK : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hT_K : T pK = K := by
    have hsign : (Equiv.Perm.sign pK : ℝ) = 1 := by
      simp [pK, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3)]
    have hp0 : pK 0 = 2 := by decide
    have hp1 : pK 1 = 3 := by decide
    have hp2 : pK 2 = 0 := by decide
    have hp3 : pK 3 = 1 := by decide
    simp only [T, hsign, one_mul, hp0, hp1, hp2, hp3, hvec0, hvec1, hvec2, hvec3, K]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by
        rw [h3 c d a b]
  let pRic : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  have hT_Ric : T pRic = -Ric2 := by
    have hsign : (Equiv.Perm.sign pRic : ℝ) = -1 := by
      rw [Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]; norm_num
    have hp0 : pRic 0 = 0 := by decide
    have hp1 : pRic 1 = 2 := by decide
    have hp2 : pRic 2 = 1 := by decide
    have hp3 : pRic 3 = 3 := by decide
    simp only [T, hsign, neg_one_mul, hp0, hp1, hp2, hp3, hvec0, hvec1, hvec2, hvec3, Ric2]
    rw [neg_inj]
    calc
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          η a * η b * η c * η d * R a b a c * R c d b d
        = ∑ b : Fin 4, ∑ c : Fin 4, ∑ a : Fin 4, ∑ d : Fin 4,
            η a * η b * η c * η d * R a b a c * R d c d b := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun d _ => ?_
          rw [h1 c d b d, h2 d c b d]; ring
      _ = ∑ b : Fin 4, ∑ c : Fin 4, η b * η c *
            (∑ a : Fin 4, η a * R a b a c) * (∑ d : Fin 4, η d * R d b d c) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
          rw [show η b * η c * (∑ a : Fin 4, η a * R a b a c) =
                ∑ a : Fin 4, η b * η c * (η a * R a b a c) from Finset.mul_sum ..,
              Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [h3 d c d b]; ring
  -- Classify all 24 permutations into the 3 orbits using the 4 swap symmetries
  have hT_val : ∀ σ : Equiv.Perm (Fin 4),
      T σ = if (σ 0 < 2 ∧ σ 1 < 2) then R2
            else if (2 ≤ σ 0 ∧ 2 ≤ σ 1) then K
            else -Ric2 := by
    intro σ
    have hnorm : ∀ τ : Equiv.Perm (Fin 4),
        (τ 0 < τ 1 → τ 2 < τ 3 →
          T τ = if (τ 0 < 2 ∧ τ 1 < 2) then R2
                else if (2 ≤ τ 0 ∧ 2 ≤ τ 1) then K
                else -Ric2) := by
      intro τ h01 h23
      have hne02 : τ 0 ≠ τ 2 := fun h => by have := τ.injective h; omega
      have hne03 : τ 0 ≠ τ 3 := fun h => by have := τ.injective h; omega
      have hne12 : τ 1 ≠ τ 2 := fun h => by have := τ.injective h; omega
      have hne13 : τ 1 ≠ τ 3 := fun h => by have := τ.injective h; omega
      have hcases :
          τ = 1 ∨ τ = pK ∨ τ = pRic ∨ τ = sw23 * pRic ∨
          τ = sw01 * pRic ∨ τ = sw01 * (sw23 * pRic) := by
        generalize h0 : τ 0 = v0 at h01 hne02 hne03
        generalize h1 : τ 1 = v1 at h01 hne12 hne13
        generalize h2 : τ 2 = v2 at h23 hne02 hne12
        generalize h3 : τ 3 = v3 at h23 hne03 hne13
        fin_cases v0 <;> fin_cases v1
        all_goals try exact absurd h01 (by decide)
        all_goals (fin_cases v2 <;> fin_cases v3)
        all_goals try first
          | exact absurd h23 (by decide)
          | exact absurd hne02 (by decide)
          | exact absurd hne03 (by decide)
          | exact absurd hne12 (by decide)
          | exact absurd hne13 (by decide)
        · left; ext k; fin_cases k <;> simp [h0, h1, h2, h3]
        · right; right; left; ext k; fin_cases k <;> simp [h0, h1, h2, h3, pRic] <;> decide
        · right; right; right; left; ext k; fin_cases k <;> simp [h0, h1, h2, h3, pRic, sw23] <;> decide
        · right; right; right; right; left; ext k; fin_cases k <;> simp [h0, h1, h2, h3, pRic, sw01] <;> decide
        · right; right; right; right; right; ext k; fin_cases k <;> simp [h0, h1, h2, h3, pRic, sw01, sw23] <;> decide
        · right; left; ext k; fin_cases k <;> simp [h0, h1, h2, h3, pK] <;> decide
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using hT_id
      · rw [hT_K]; split_ifs <;> first | rfl | exact absurd ‹_› (by decide)
      · rw [hT_Ric]; split_ifs <;> first | rfl | exact absurd ‹_› (by decide)
      · rw [hT_l23, hT_Ric]; split_ifs <;> first | rfl | exact absurd ‹_› (by decide)
      · rw [hT_l01, hT_Ric]; split_ifs <;> first | rfl | exact absurd ‹_› (by decide)
      · rw [hT_l01, hT_l23, hT_Ric]; split_ifs <;> first | rfl | exact absurd ‹_› (by decide)
    by_cases h01 : σ 0 < σ 1 <;> by_cases h23 : σ 2 < σ 3
    · exact hnorm σ h01 h23
    · have h23' : (σ * sw23) 2 < (σ * sw23) 3 := by
        have hne : σ 2 ≠ σ 3 := fun h => by have := σ.injective h; omega
        simp only [sw23, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right]
        omega
      have h01' : (σ * sw23) 0 < (σ * sw23) 1 := by
        simpa [sw23, Equiv.swap_apply_of_ne_of_ne] using h01
      rw [← hT_r23 σ, hnorm _ h01' h23']
      simp [sw23, Equiv.swap_apply_of_ne_of_ne]
    · have h01' : (σ * sw01) 0 < (σ * sw01) 1 := by
        have hne : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; omega
        simp only [sw01, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right]
        omega
      have h23' : (σ * sw01) 2 < (σ * sw01) 3 := by
        simpa [sw01, Equiv.swap_apply_of_ne_of_ne] using h23
      rw [← hT_r01 σ, hnorm _ h01' h23']
      simp only [sw01, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right, and_comm]
    · have h01' : (σ * sw01 * sw23) 0 < (σ * sw01 * sw23) 1 := by
        have hne : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; omega
        simp only [sw01, sw23, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3),
          Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3)]
        omega
      have h23' : (σ * sw01 * sw23) 2 < (σ * sw01 * sw23) 3 := by
        have hne : σ 2 ≠ σ 3 := fun h => by have := σ.injective h; omega
        simp only [sw01, sw23, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1),
          Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 1)]
        omega
      rw [← hT_r01 σ, ← hT_r23 (σ * sw01), hnorm _ h01' h23']
      simp only [sw01, sw23, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3),
        Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3),
        and_comm]
  simp_rw [hT_val]
  rw [sum_perm_fin4_pair (fun p q => if p < 2 ∧ q < 2 then R2 else if 2 ≤ p ∧ 2 ≤ q then K else -Ric2)]
  have hsum16 : ∀ (x y z : ℝ),
      (1 / 4 : ℝ) * (2 * ∑ p : Fin 4, ∑ q : Fin 4,
        if p ≠ q then (if p < 2 ∧ q < 2 then x else if 2 ≤ p ∧ 2 ≤ q then y else -z) else 0) =
      y - 4 * z + x := by
    intro x y z
    simp only [Fin.sum_univ_four]
    norm_num
    ring
  exact hsum16 R2 K Ric2

end OrthonormalCoframe

end PseudoRiemannian
