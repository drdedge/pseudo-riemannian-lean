import PseudoRiemannian.Integral.ChernGaussBonnet.PfaffianIdentity
import PseudoRiemannian.Integral.ChernGaussBonnet.TransgressionDef

/-!
# Theorem 2: Divergence of the Chern transgression equals the 4D Pfaffian density

Part of the 4D Chern–Gauss–Bonnet formalization (`PseudoRiemannian.Integral.ChernGaussBonnet`).
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

namespace OrthonormalCoframe

/-- Divergence of `chernJ1`: the second-derivative terms cancel by Schwarz symmetry (`partialDeriv_comm`)
and antisymmetry of `leviCivita4`. -/
private theorem sum_partialDeriv_J1 {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 3) :
    ∑ μ : Fin 4, partialDeriv μ (fun y => e.chernJ1 y μ) x =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            partialDeriv μ (e.connUp a b ν) x * partialDeriv ρ (e.connUp c d σ) x := by
  have h21 : (2 + 1 : WithTop ℕ∞) = 3 := by norm_num
  have hconn2 : ∀ a b ν : Fin 4, ContDiffOn ℝ 2 (e.connUp a b ν) g.domain :=
    fun a b ν => e.contDiffOn_connUp (k := 2) (h21.symm ▸ he) a b ν
  have hd1 : ∀ a b ν : Fin 4, DifferentiableAt ℝ (e.connUp a b ν) x :=
    fun a b ν => differentiableAt_of_contDiffOn g.isOpen_domain hx (by norm_num) (hconn2 a b ν)
  have hd2 : ∀ ρ c d σ : Fin 4, DifferentiableAt ℝ (partialDeriv ρ (e.connUp c d σ)) x :=
    fun ρ c d σ => differentiableAt_partialDeriv ρ g.isOpen_domain hx le_rfl (hconn2 c d σ)
  have hdiff_J1 : ∀ μ : Fin 4,
      partialDeriv μ (fun y => e.chernJ1 y μ) x =
        (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
              partialDeriv μ (e.connUp a b ν) x * partialDeriv ρ (e.connUp c d σ) x) +
        (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
              e.connUp a b ν x * partialDeriv μ (partialDeriv ρ (e.connUp c d σ)) x) := by
    intro μ
    unfold chernJ1
    have hterm : ∀ a b c d ν ρ σ : Fin 4,
        DifferentiableAt ℝ (fun y => leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
          e.connUp a b ν y * partialDeriv ρ (e.connUp c d σ) y) x :=
      fun a b c d ν ρ σ => ((hd1 a b ν).const_mul _).fun_mul (hd2 ρ c d σ)
    rw [partialDeriv_sum Finset.univ μ (fun a _ => DifferentiableAt.fun_sum fun b _ =>
          DifferentiableAt.fun_sum fun c _ => DifferentiableAt.fun_sum fun d _ =>
          DifferentiableAt.fun_sum fun ν _ => DifferentiableAt.fun_sum fun ρ _ =>
          DifferentiableAt.fun_sum fun σ _ => hterm a b c d ν ρ σ)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun b _ => DifferentiableAt.fun_sum fun c _ =>
          DifferentiableAt.fun_sum fun d _ => DifferentiableAt.fun_sum fun ν _ =>
          DifferentiableAt.fun_sum fun ρ _ => DifferentiableAt.fun_sum fun σ _ => hterm a b c d ν ρ σ)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun c _ => DifferentiableAt.fun_sum fun d _ =>
          DifferentiableAt.fun_sum fun ν _ => DifferentiableAt.fun_sum fun ρ _ =>
          DifferentiableAt.fun_sum fun σ _ => hterm a b c d ν ρ σ)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun d _ => DifferentiableAt.fun_sum fun ν _ =>
          DifferentiableAt.fun_sum fun ρ _ => DifferentiableAt.fun_sum fun σ _ => hterm a b c d ν ρ σ)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun ν _ => DifferentiableAt.fun_sum fun ρ _ =>
          DifferentiableAt.fun_sum fun σ _ => hterm a b c d ν ρ σ)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun ρ _ => DifferentiableAt.fun_sum fun σ _ => hterm a b c d ν ρ σ)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun σ _ => hterm a b c d ν ρ σ)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [partialDeriv_mul μ ((hd1 a b ν).const_mul _) (hd2 ρ c d σ),
        partialDeriv_const_mul μ _ (hd1 a b ν)]
  simp_rw [hdiff_J1, Finset.sum_add_distrib]
  rw [(sum_comm_4_1 (fun a b c d μ =>
        ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            partialDeriv μ (e.connUp a b ν) x * partialDeriv ρ (e.connUp c d σ) x)).symm]
  have hvanish :
      ∑ μ : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            e.connUp a b ν x * partialDeriv μ (partialDeriv ρ (e.connUp c d σ)) x = 0 := by
    rw [(sum_comm_4_1 (fun a b c d μ =>
          ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
              e.connUp a b ν x * partialDeriv μ (partialDeriv ρ (e.connUp c d σ)) x)).symm]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
    have hneg :
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            e.connUp a b ν x * partialDeriv μ (partialDeriv ρ (e.connUp c d σ)) x =
        - ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            e.connUp a b ν x * partialDeriv μ (partialDeriv ρ (e.connUp c d σ)) x := by
      trans (∑ ν : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            e.connUp a b ν x * partialDeriv μ (partialDeriv ρ (e.connUp c d σ)) x)
      · exact Finset.sum_comm
      trans (∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            e.connUp a b ν x * partialDeriv μ (partialDeriv ρ (e.connUp c d σ)) x)
      · exact Finset.sum_congr rfl fun ν _ => Finset.sum_comm
      trans (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ *
            e.connUp a b ν x * partialDeriv μ (partialDeriv ρ (e.connUp c d σ)) x)
      · exact Finset.sum_comm
      trans (∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
          -(leviCivita4 a b c d * leviCivita4 ρ ν μ σ *
            e.connUp a b ν x * partialDeriv ρ (partialDeriv μ (e.connUp c d σ)) x))
      · refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ => ?_
        rw [leviCivita4_swap02 ρ ν μ σ, partialDeriv_comm μ ρ g.isOpen_domain hx (hconn2 c d σ)]
        ring
      · simp only [Finset.sum_neg_distrib]
    linarith
  rw [hvanish, add_zero]

/-- Pure 4D algebraic identity for the 3 Leibniz terms of `∑_μ ∂_μ chernJ2`:
for antisymmetric `W_{abμ} = -W_{baμ}` and `dW_{μabν} = -dW_{μbaν}`,
Term II equals Term I and Term III equals Term II. -/
private theorem chernJ2_leibniz_algebra (η : Fin 4 → ℝ)
    (W : Fin 4 → Fin 4 → Fin 4 → ℝ) (dW : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hW : ∀ a b μ, W a b μ = -W b a μ)
    (hdW : ∀ μ a b ν, dW μ a b ν = -dW μ b a ν) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
        leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f *
          (dW μ a b ν * W c f ρ * W f d σ +
           W a b ν * dW μ c f ρ * W f d σ +
           W a b ν * W c f ρ * dW μ f d σ)) =
    3 * ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
        leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f *
          dW μ a b ν * W c f ρ * W f d σ := by
  have hW_self : ∀ a μ, W a a μ = 0 := fun a μ => by have := hW a a μ; linarith
  have hdW_self : ∀ μ a ν, dW μ a a ν = 0 := fun μ a ν => by have := hdW μ a a ν; linarith
  simp_rw [mul_add, Finset.sum_add_distrib]
  -- Term III = Term II by swapping `c ↔ d` and `ρ ↔ σ`
  have h32 :
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * (W a b ν * W c f ρ * dW μ f d σ)) =
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * (W a b ν * dW μ c f ρ * W f d σ)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ =>
      Finset.sum_congr rfl fun f _ => ?_
    rw [leviCivita4_swap23 a b d c, leviCivita4_swap23 μ ν σ ρ, hW d f σ, hdW μ f c ρ]
    ring
  -- Term II = Term I
  have h21 :
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * (W a b ν * dW μ c f ρ * W f d σ)) =
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * (dW μ a b ν * W c f ρ * W f d σ)) := by
    have hrestrict : ∀ (G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∀ a b c d, G a b c d c = 0) → (∀ a b c d, G a b c d d = 0) →
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * G a b c d f =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 a b c d * (G a b c d a + G a b c d b) := by
      intro G hGc hGd
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      by_cases hbij : Function.Bijective ![a, b, c, d]
      · rw [← Finset.mul_sum]
        refine congrArg (leviCivita4 a b c d * ·) ?_
        have hperm := Fintype.sum_equiv (Equiv.ofBijective ![a, b, c, d] hbij)
          (fun i => G a b c d (![a, b, c, d] i)) (fun f => G a b c d f) (fun _ => rfl)
        rw [← hperm, Fin.sum_univ_four]
        change G a b c d a + G a b c d b + G a b c d c + G a b c d d = G a b c d a + G a b c d b
        rw [hGc a b c d, hGd a b c d]; ring
      · have h0 : leviCivita4 a b c d = 0 := by unfold leviCivita4; rw [dite_eq_right hbij]
        simp [h0]
    let G2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c d f =>
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        leviCivita4 μ ν ρ σ * η f * (W a b ν * dW μ c f ρ * W f d σ)
    let G1 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c d f =>
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        leviCivita4 μ ν ρ σ * η f * (dW μ a b ν * W c f ρ * W f d σ)
    have hL :
        (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * (W a b ν * dW μ c f ρ * W f d σ)) =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 a b c d * (G2 a b c d a + G2 a b c d b) := by
      rw [← hrestrict G2
        (fun a b c d => Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ =>
          Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun σ _ => by rw [hdW_self μ c ρ]; ring)
        (fun a b c d => Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ =>
          Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun σ _ => by rw [hW_self d σ]; ring)]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [sum_comm_4_1 (fun μ ν ρ σ f =>
        leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * (W a b ν * dW μ c f ρ * W f d σ))]
      refine Finset.sum_congr rfl fun f _ => ?_
      dsimp only [G2]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
    have hR :
        (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * (dW μ a b ν * W c f ρ * W f d σ)) =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 a b c d * (G1 a b c d a + G1 a b c d b) := by
      rw [← hrestrict G1
        (fun a b c d => Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ =>
          Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun σ _ => by rw [hW_self c ρ]; ring)
        (fun a b c d => Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ =>
          Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun σ _ => by rw [hW_self d σ]; ring)]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [sum_comm_4_1 (fun μ ν ρ σ f =>
        leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * (dW μ a b ν * W c f ρ * W f d σ))]
      refine Finset.sum_congr rfl fun f _ => ?_
      dsimp only [G1]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hL, hR]
    simp_rw [mul_add, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · -- `f = a`: swap `b ↔ c` and `ν ↔ ρ`
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun d _ => ?_
      dsimp only [G2, G1]
      rw [leviCivita4_swap12 a c b d, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [show (∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 μ ν ρ σ * η a * (W a c ν * dW μ b a ρ * W a d σ)) =
          ∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
            leviCivita4 μ ν ρ σ * η a * (W a c ν * dW μ b a ρ * W a d σ) from Finset.sum_comm]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [leviCivita4_swap12 μ ρ ν σ, hW a c ρ, hdW μ b a ν]
      ring
    · -- `f = b`: swap `a ↔ c` and `ν ↔ ρ`
      rw [Finset.sum_comm]
      trans (∑ b : Fin 4, ∑ c : Fin 4, ∑ a : Fin 4, ∑ d : Fin 4,
          leviCivita4 a b c d * G2 a b c d b)
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        dsimp only [G2, G1]
        rw [leviCivita4_swap02 c b a d, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [show (∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * η b * (W c b ν * dW μ a b ρ * W b d σ)) =
            ∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * η b * (W c b ν * dW μ a b ρ * W b d σ) from Finset.sum_comm]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [leviCivita4_swap12 μ ρ ν σ, hW c b ρ, hdW μ a b ν]
        ring
  rw [h32, h21]
  have hre :
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * (dW μ a b ν * W c f ρ * W f d σ)) =
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * η f * dW μ a b ν * W c f ρ * W f d σ) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [hre]; ring

/-- Divergence of `chernJ2`: equals `3 * ∑ ε_{abcd} ε_{μνρσ} η_f (∂_μ ω^{ab}_ν) ω^{cf}_ρ ω^{fd}_σ`. -/
private theorem sum_partialDeriv_J2 {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 2) :
    ∑ μ : Fin 4, partialDeriv μ (fun y => e.chernJ2 y μ) x =
      3 * ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
            partialDeriv μ (e.connUp a b ν) x * e.connUp c f ρ x * e.connUp f d σ x := by
  have he1 : e.IsSmooth 1 := he.of_le (by norm_num)
  have hd : ∀ a b ν : Fin 4, DifferentiableAt ℝ (e.connUp a b ν) x :=
    fun a b ν => e.differentiableAt_connUp hx he a b ν
  have hdiff_J2 : ∀ μ : Fin 4,
      partialDeriv μ (fun y => e.chernJ2 y μ) x =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
            leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
              (partialDeriv μ (e.connUp a b ν) x * e.connUp c f ρ x * e.connUp f d σ x +
               e.connUp a b ν x * partialDeriv μ (e.connUp c f ρ) x * e.connUp f d σ x +
               e.connUp a b ν x * e.connUp c f ρ x * partialDeriv μ (e.connUp f d σ) x) := by
    intro μ
    unfold chernJ2
    have hterm : ∀ a b c d ν ρ σ f : Fin 4,
        DifferentiableAt ℝ (fun y => leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
          e.connUp a b ν y * e.connUp c f ρ y * e.connUp f d σ y) x :=
      fun a b c d ν ρ σ f => (((hd a b ν).const_mul _).fun_mul (hd c f ρ)).fun_mul (hd f d σ)
    rw [partialDeriv_sum Finset.univ μ (fun a _ => DifferentiableAt.fun_sum fun b _ =>
          DifferentiableAt.fun_sum fun c _ => DifferentiableAt.fun_sum fun d _ =>
          DifferentiableAt.fun_sum fun ν _ => DifferentiableAt.fun_sum fun ρ _ =>
          DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.fun_sum fun f _ =>
            hterm a b c d ν ρ σ f)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun b _ => DifferentiableAt.fun_sum fun c _ =>
          DifferentiableAt.fun_sum fun d _ => DifferentiableAt.fun_sum fun ν _ =>
          DifferentiableAt.fun_sum fun ρ _ => DifferentiableAt.fun_sum fun σ _ =>
          DifferentiableAt.fun_sum fun f _ => hterm a b c d ν ρ σ f)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun c _ => DifferentiableAt.fun_sum fun d _ =>
          DifferentiableAt.fun_sum fun ν _ => DifferentiableAt.fun_sum fun ρ _ =>
          DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.fun_sum fun f _ =>
            hterm a b c d ν ρ σ f)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun d _ => DifferentiableAt.fun_sum fun ν _ =>
          DifferentiableAt.fun_sum fun ρ _ => DifferentiableAt.fun_sum fun σ _ =>
          DifferentiableAt.fun_sum fun f _ => hterm a b c d ν ρ σ f)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun ν _ => DifferentiableAt.fun_sum fun ρ _ =>
          DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.fun_sum fun f _ =>
            hterm a b c d ν ρ σ f)]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun ρ _ => DifferentiableAt.fun_sum fun σ _ =>
          DifferentiableAt.fun_sum fun f _ => hterm a b c d ν ρ σ f)]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun σ _ => DifferentiableAt.fun_sum fun f _ =>
            hterm a b c d ν ρ σ f)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [partialDeriv_sum Finset.univ μ (fun f _ => hterm a b c d ν ρ σ f)]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [partialDeriv_mul μ (((hd a b ν).const_mul _).fun_mul (hd c f ρ)) (hd f d σ),
        partialDeriv_mul μ ((hd a b ν).const_mul _) (hd c f ρ),
        partialDeriv_const_mul μ _ (hd a b ν)]
    ring
  simp_rw [hdiff_J2]
  rw [(sum_comm_4_1 (fun a b c d μ =>
        ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 μ ν ρ σ * sigDiag 3 s f *
            (partialDeriv μ (e.connUp a b ν) x * e.connUp c f ρ x * e.connUp f d σ x +
             e.connUp a b ν x * partialDeriv μ (e.connUp c f ρ) x * e.connUp f d σ x +
             e.connUp a b ν x * e.connUp c f ρ x * partialDeriv μ (e.connUp f d σ) x))).symm]
  exact chernJ2_leibniz_algebra (sigDiag 3 s)
    (fun a b ν => e.connUp a b ν x) (fun μ a b ν => partialDeriv μ (e.connUp a b ν) x)
    (fun a b ν => e.connUp_antisymm hx he1 a b ν)
    (fun μ a b ν => e.partialDeriv_connUp_antisymm hx he1 μ a b ν)

/-- **Theorem 2 (Pointwise 4D Chern–Gauss–Bonnet transgression identity)**:
for a `C^3` orthonormal coframe `e` on `g.domain`, the coordinate divergence of the Chern
transgression 4-vector density equals the 4D Pfaffian density:
`∑ μ, ∂_μ (e.chernTransgression · μ) x = e.pfaffianDensity x`. -/
theorem sum_partialDeriv_chernTransgression {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 3) :
    ∑ μ : Fin 4, partialDeriv μ (fun y => e.chernTransgression y μ) x = e.pfaffianDensity x := by
  have he2 : e.IsSmooth 2 := he.of_le (by norm_num)
  have h21 : (2 + 1 : WithTop ℕ∞) = 3 := by norm_num
  have hconn2 : ∀ a b ν : Fin 4, ContDiffOn ℝ 2 (e.connUp a b ν) g.domain :=
    fun a b ν => e.contDiffOn_connUp (k := 2) (h21.symm ▸ he) a b ν
  have hconn1 : ∀ a b ν : Fin 4, ContDiffOn ℝ 1 (e.connUp a b ν) g.domain :=
    fun a b ν => (hconn2 a b ν).of_le (by norm_num)
  have hstep : ∀ μ : Fin 4,
      partialDeriv μ (fun y => e.chernTransgression y μ) x =
        partialDeriv μ (fun y => e.chernJ1 y μ) x +
          (2 / 3 : ℝ) * partialDeriv μ (fun y => e.chernJ2 y μ) x := by
    intro μ
    rw [partialDeriv_congr_on μ g.isOpen_domain hx (fun y hy =>
      e.chernTransgression_eq_J1_add_J2 hy he2 μ)]
    have hdJ1 : DifferentiableAt ℝ (fun y => e.chernJ1 y μ) x := by
      refine differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl ?_
      unfold chernJ1
      refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ContDiffOn.sum fun c _ =>
        ContDiffOn.sum fun d _ => ContDiffOn.sum fun ν _ => ContDiffOn.sum fun ρ _ =>
          ContDiffOn.sum fun σ _ =>
            (contDiffOn_const.mul (hconn1 a b ν)).mul
              (contDiffOn_partialDeriv ρ g.isOpen_domain (hconn2 c d σ))
    have hdJ2 : DifferentiableAt ℝ (fun y => e.chernJ2 y μ) x := by
      refine differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl ?_
      unfold chernJ2
      refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ContDiffOn.sum fun c _ =>
        ContDiffOn.sum fun d _ => ContDiffOn.sum fun ν _ => ContDiffOn.sum fun ρ _ =>
          ContDiffOn.sum fun σ _ => ContDiffOn.sum fun f _ =>
            ((contDiffOn_const.mul (hconn1 a b ν)).mul (hconn1 c f ρ)).mul (hconn1 f d σ)
    rw [partialDeriv_add μ hdJ1 (hdJ2.const_mul _), partialDeriv_const_mul μ _ hdJ2]
  simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [e.sum_partialDeriv_J1 hx he, e.sum_partialDeriv_J2 hx he2,
      e.pfaffianDensity_eq_domega_plus_cubic hx he2]
  ring

/-- Pointwise 4D Chern–Gauss–Bonnet identity in terms of `det(e) * 𝒢`:
`∑ μ, ∂_μ (e.chernTransgression · μ) x = (e.coframe x).det * g.gaussBonnetDensity x`. -/
theorem sum_partialDeriv_chernTransgression_eq_det_mul_gaussBonnet {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 3) :
    ∑ μ : Fin 4, partialDeriv μ (fun y => e.chernTransgression y μ) x =
      (e.coframe x).det * g.gaussBonnetDensity x := by
  rw [e.sum_partialDeriv_chernTransgression hx he,
      e.pfaffianDensity_eq_det_mul_gaussBonnet hx (he.of_le (by norm_num))]

/-- Pointwise 4D Chern–Gauss–Bonnet identity for an oriented coframe (`0 < det e`):
`∑ μ, ∂_μ (e.chernTransgression · μ) x = g.volDensity x * g.gaussBonnetDensity x`. -/
theorem sum_partialDeriv_chernTransgression_eq_volDensity_mul_gaussBonnet {g : MetricField 4}
    {s : ℝ} (e : OrthonormalCoframe 3 g s) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) (he : e.IsSmooth 3)
    (hpos : 0 < (e.coframe x).det) :
    ∑ μ : Fin 4, partialDeriv μ (fun y => e.chernTransgression y μ) x =
      g.volDensity x * g.gaussBonnetDensity x := by
  rw [e.sum_partialDeriv_chernTransgression_eq_det_mul_gaussBonnet hx he,
      e.det_eq_volDensity hx hpos]

end OrthonormalCoframe

end PseudoRiemannian
