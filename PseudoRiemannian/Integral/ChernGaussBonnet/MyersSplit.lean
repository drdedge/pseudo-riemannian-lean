import PseudoRiemannian.Integral.ChernGaussBonnet.AdaptedCoframe

/-!
# Decomposition of the normal Chern transgression into Myers density plus spatial divergence

Part of the 4D Chern–Gauss–Bonnet formalization (`PseudoRiemannian.Integral.ChernGaussBonnet`).
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

namespace GaussianNormalMetric

variable {s : ℝ} (gn : GaussianNormalMetric 3 s)

/-- **Decomposition of the normal Chern transgression component**:
for any `C^2` orthonormal coframe `e` of `gn : GaussianNormalMetric 3 s`, the `0`-component
`e.chernTransgression x 0` equals the Myers–Chern relative transgression density
`gn.myersTransgression e x` plus the spatial divergence `∑ j, ∂_{j+1} (gn.myersSpatialFlux e · j) x`. -/
theorem chernTransgression_zero_eq_myersTransgression_add_div
    (e : OrthonormalCoframe 3 gn.toMetricField s) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain)
    (he : e.IsSmooth 2) :
    e.chernTransgression x 0 =
      gn.myersTransgression e x +
        ∑ j : Fin 3, partialDeriv j.succ (fun y => gn.myersSpatialFlux e y j) x := by
  have he1 : e.IsSmooth 1 := he.of_le (by norm_num)
  have hanti : ∀ a b μ, e.connUp a b μ x = -e.connUp b a μ x :=
    fun a b μ => e.connUp_antisymm hx he1 a b μ
  have hdanti : ∀ μ a b ν, partialDeriv μ (e.connUp a b ν) x = -partialDeriv μ (e.connUp b a ν) x :=
    fun μ a b ν => e.partialDeriv_connUp_antisymm hx he1 μ a b ν
  have hself : ∀ a μ, e.connUp a a μ x = 0 := fun a μ => by have := hanti a a μ; linarith
  -- Abbreviations for the 3 core 3D sums
  let D : ℝ := ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    leviCivita3 p q r * leviCivita3 i j k *
      e.connUp 0 p.succ i.succ x * partialDeriv j.succ (e.connUp q.succ r.succ k.succ) x
  let D' : ℝ := ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    leviCivita3 p q r * leviCivita3 i j k *
      e.connUp q.succ r.succ i.succ x * partialDeriv j.succ (e.connUp 0 p.succ k.succ) x
  let T0 : ℝ := ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    leviCivita3 p q r * leviCivita3 i j k * s *
      e.connUp 0 p.succ i.succ x * e.connUp q.succ 0 j.succ x * e.connUp 0 r.succ k.succ x
  let Tsp : ℝ := ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    ∑ m : Fin 3, leviCivita3 p q r * leviCivita3 i j k *
      e.connUp 0 p.succ i.succ x * e.connUp q.succ m.succ j.succ x * e.connUp m.succ r.succ k.succ x
  -- Step 1: `e.chernJ1 x 0 = 2 * D + 2 * D'`
  have hJ1 : e.chernJ1 x 0 = 2 * D + 2 * D' := by
    unfold OrthonormalCoframe.chernJ1
    have hre : ∀ a b c d : Fin 4,
        ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 a b c d * leviCivita4 0 ν ρ σ *
            e.connUp a b ν x * partialDeriv ρ (e.connUp c d σ) x =
        leviCivita4 a b c d *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            leviCivita3 i j k * e.connUp a b i.succ x * partialDeriv j.succ (e.connUp c d k.succ) x := by
      intro a b c d
      trans (leviCivita4 a b c d *
        ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 0 ν ρ σ * (e.connUp a b ν x * partialDeriv ρ (e.connUp c d σ) x))
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
      · rw [sum_leviCivita4_zero_spatial]
        refine congrArg (leviCivita4 a b c d * ·) (Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring)
    have hre' :
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 a b c d * leviCivita4 0 ν ρ σ *
              e.connUp a b ν x * partialDeriv ρ (e.connUp c d σ) x =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 a b c d *
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              leviCivita3 i j k * e.connUp a b i.succ x * partialDeriv j.succ (e.connUp c d k.succ) x :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => hre a b c d
    rw [hre', sum_leviCivita4_split0]
    have h1 :
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            leviCivita3 i j k * e.connUp 0 p.succ i.succ x *
              partialDeriv j.succ (e.connUp q.succ r.succ k.succ) x = D := by
      dsimp only [D]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have h2 :
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            leviCivita3 i j k * e.connUp p.succ 0 i.succ x *
              partialDeriv j.succ (e.connUp q.succ r.succ k.succ) x = -D := by
      dsimp only [D]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [hanti p.succ 0 i.succ]; ring
    have h3 :
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            leviCivita3 i j k * e.connUp p.succ q.succ i.succ x *
              partialDeriv j.succ (e.connUp 0 r.succ k.succ) x = D' := by
      dsimp only [D']
      -- Cyclic relabeling `(p, q, r) ↦ (q, r, p)` preserves `leviCivita3`
      trans (∑ q : Fin 3, ∑ p : Fin 3, ∑ r : Fin 3, leviCivita3 p q r *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            leviCivita3 i j k * e.connUp p.succ q.succ i.succ x *
              partialDeriv j.succ (e.connUp 0 r.succ k.succ) x)
      · exact Finset.sum_comm
      trans (∑ q : Fin 3, ∑ r : Fin 3, ∑ p : Fin 3, leviCivita3 p q r *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            leviCivita3 i j k * e.connUp p.succ q.succ i.succ x *
              partialDeriv j.succ (e.connUp 0 r.succ k.succ) x)
      · exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
      have hcyc : leviCivita3 q r p = leviCivita3 p q r := by
        rw [leviCivita3_swap01 r q p, leviCivita3_swap02 p q r]; ring
      rw [hcyc, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have h4 :
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            leviCivita3 i j k * e.connUp p.succ q.succ i.succ x *
              partialDeriv j.succ (e.connUp r.succ 0 k.succ) x = -D' := by
      rw [← h3, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_neg]; refine congrArg (leviCivita3 p q r * ·) ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [hdanti j.succ r.succ 0 k.succ]; ring
    rw [h1, h2, h3, h4]; ring
  -- Step 2: `∑ j, ∂_{j+1} (gn.myersSpatialFlux e · j) x = -2 * D + 2 * D'`
  have hdivFlux :
      ∑ j : Fin 3, partialDeriv j.succ (fun y => gn.myersSpatialFlux e y j) x = -2 * D + 2 * D' := by
    have hd : ∀ a b ν : Fin 4, DifferentiableAt ℝ (e.connUp a b ν) x :=
      fun a b ν => e.differentiableAt_connUp hx he a b ν
    have hj : ∀ j : Fin 3,
        partialDeriv j.succ (fun y => gn.myersSpatialFlux e y j) x =
        2 * (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k *
            partialDeriv j.succ (e.connUp q.succ r.succ i.succ) x * e.connUp 0 p.succ k.succ x) +
        2 * (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k *
            e.connUp q.succ r.succ i.succ x * partialDeriv j.succ (e.connUp 0 p.succ k.succ) x) := by
      intro j
      unfold myersSpatialFlux
      have hterm : ∀ p q r i k : Fin 3,
          DifferentiableAt ℝ (fun y => leviCivita3 p q r * leviCivita3 i j k *
            e.connUp q.succ r.succ i.succ y * e.connUp 0 p.succ k.succ y) x :=
        fun p q r i k => ((hd q.succ r.succ i.succ).const_mul _).fun_mul (hd 0 p.succ k.succ)
      change partialDeriv j.succ (fun y => 2 * ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
        ∑ i : Fin 3, ∑ k : Fin 3, leviCivita3 p q r * leviCivita3 i j k *
          e.connUp q.succ r.succ i.succ y * e.connUp 0 p.succ k.succ y) x = _
      rw [partialDeriv_const_mul j.succ 2 (DifferentiableAt.fun_sum fun p _ =>
            DifferentiableAt.fun_sum fun q _ => DifferentiableAt.fun_sum fun r _ =>
            DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun k _ => hterm p q r i k),
          ← mul_add]
      refine congrArg (2 * ·) ?_
      rw [partialDeriv_sum Finset.univ j.succ (fun p _ =>
            DifferentiableAt.fun_sum fun q _ => DifferentiableAt.fun_sum fun r _ =>
            DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun k _ => hterm p q r i k),
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [partialDeriv_sum Finset.univ j.succ (fun q _ =>
            DifferentiableAt.fun_sum fun r _ => DifferentiableAt.fun_sum fun i _ =>
            DifferentiableAt.fun_sum fun k _ => hterm p q r i k),
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [partialDeriv_sum Finset.univ j.succ (fun r _ =>
            DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun k _ => hterm p q r i k),
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [partialDeriv_sum Finset.univ j.succ (fun i _ =>
            DifferentiableAt.fun_sum fun k _ => hterm p q r i k),
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [partialDeriv_sum Finset.univ j.succ (fun k _ => hterm p q r i k),
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [partialDeriv_mul j.succ ((hd q.succ r.succ i.succ).const_mul _) (hd 0 p.succ k.succ),
          partialDeriv_const_mul j.succ _ (hd q.succ r.succ i.succ)]
    simp_rw [hj, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcomm_j : ∀ F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
        (∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, F p q r i j k) =
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, F p q r i j k := by
      intro F
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
      exact Finset.sum_comm
    rw [hcomm_j (fun p q r i j k => leviCivita3 p q r * leviCivita3 i j k *
          partialDeriv j.succ (e.connUp q.succ r.succ i.succ) x * e.connUp 0 p.succ k.succ x),
        hcomm_j (fun p q r i j k => leviCivita3 p q r * leviCivita3 i j k *
          e.connUp q.succ r.succ i.succ x * partialDeriv j.succ (e.connUp 0 p.succ k.succ) x)]
    have hswap_ik :
        (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k *
            partialDeriv j.succ (e.connUp q.succ r.succ i.succ) x * e.connUp 0 p.succ k.succ x) = -D := by
      dsimp only [D]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
      trans (∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k *
            partialDeriv j.succ (e.connUp q.succ r.succ i.succ) x * e.connUp 0 p.succ k.succ x)
      · exact Finset.sum_comm
      trans (∑ j : Fin 3, ∑ k : Fin 3, ∑ i : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k *
            partialDeriv j.succ (e.connUp q.succ r.succ i.succ) x * e.connUp 0 p.succ k.succ x)
      · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [leviCivita3_swap02 i j k]; ring
    rw [hswap_ik]; dsimp only [D']; ring
  -- Step 3: `e.chernJ2 x 0 = 2 * T0 + 6 * Tsp`
  have hJ2 : e.chernJ2 x 0 = 2 * T0 + 6 * Tsp := by
    unfold OrthonormalCoframe.chernJ2
    have hre : ∀ a b c d : Fin 4,
        ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
          leviCivita4 a b c d * leviCivita4 0 ν ρ σ * sigDiag 3 s f *
            e.connUp a b ν x * e.connUp c f ρ x * e.connUp f d σ x =
        leviCivita4 a b c d *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ f : Fin 4,
            leviCivita3 i j k * sigDiag 3 s f *
              e.connUp a b i.succ x * e.connUp c f j.succ x * e.connUp f d k.succ x := by
      intro a b c d
      trans (leviCivita4 a b c d *
        ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 0 ν ρ σ * (∑ f : Fin 4,
            sigDiag 3 s f * e.connUp a b ν x * e.connUp c f ρ x * e.connUp f d σ x))
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by ring
      · rw [sum_leviCivita4_zero_spatial]
        refine congrArg (leviCivita4 a b c d * ·) (Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by ring
    have hre' :
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ f : Fin 4,
            leviCivita4 a b c d * leviCivita4 0 ν ρ σ * sigDiag 3 s f *
              e.connUp a b ν x * e.connUp c f ρ x * e.connUp f d σ x =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 a b c d *
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ f : Fin 4,
              leviCivita3 i j k * sigDiag 3 s f *
                e.connUp a b i.succ x * e.connUp c f j.succ x * e.connUp f d k.succ x :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => hre a b c d
    rw [hre', sum_leviCivita4_split0]
    have h1 :
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ f : Fin 4,
            leviCivita3 i j k * sigDiag 3 s f *
              e.connUp 0 p.succ i.succ x * e.connUp q.succ f j.succ x * e.connUp f r.succ k.succ x =
        T0 + Tsp := by
      dsimp only [T0, Tsp]
      have hsplitf : ∀ p q r i j k : Fin 3,
          ∑ f : Fin 4, leviCivita3 i j k * sigDiag 3 s f *
            e.connUp 0 p.succ i.succ x * e.connUp q.succ f j.succ x * e.connUp f r.succ k.succ x =
          leviCivita3 i j k * s *
            e.connUp 0 p.succ i.succ x * e.connUp q.succ 0 j.succ x * e.connUp 0 r.succ k.succ x +
          ∑ m : Fin 3, leviCivita3 i j k *
            e.connUp 0 p.succ i.succ x * e.connUp q.succ m.succ j.succ x * e.connUp m.succ r.succ k.succ x := by
        intro p q r i j k
        rw [Fin.sum_univ_succ]
        simp only [sigDiag, Fin.cases_zero, Fin.cases_succ, mul_one]
      simp_rw [hsplitf, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    have h2 :
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ f : Fin 4,
            leviCivita3 i j k * sigDiag 3 s f *
              e.connUp p.succ 0 i.succ x * e.connUp q.succ f j.succ x * e.connUp f r.succ k.succ x =
        -(T0 + Tsp) := by
      rw [← h1, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_neg]; refine congrArg (leviCivita3 p q r * ·) ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun f _ => ?_
      rw [hanti p.succ 0 i.succ]; ring
    -- `c = 0` term equals `2 * Tsp`
    have h3 :
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ f : Fin 4,
            leviCivita3 i j k * sigDiag 3 s f *
              e.connUp p.succ q.succ i.succ x * e.connUp 0 f j.succ x * e.connUp f r.succ k.succ x =
        2 * Tsp := by
      -- For `f = 0`, `connUp 0 0 = 0`; for `f = m.succ`, `m` must be `p` or `q` (since `m = r` gives `0`)
      have hrestrict_c0 : ∀ p q r : Fin 3,
          leviCivita3 p q r *
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ f : Fin 4,
              leviCivita3 i j k * sigDiag 3 s f *
                e.connUp p.succ q.succ i.succ x * e.connUp 0 f j.succ x * e.connUp f r.succ k.succ x =
          leviCivita3 p q r *
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              leviCivita3 i j k *
                (e.connUp p.succ q.succ i.succ x * e.connUp 0 p.succ j.succ x * e.connUp p.succ r.succ k.succ x +
                 e.connUp p.succ q.succ i.succ x * e.connUp 0 q.succ j.succ x * e.connUp q.succ r.succ k.succ x) := by
        intro p q r
        by_cases hbij : Function.Bijective ![p, q, r]
        · refine congrArg (leviCivita3 p q r * ·) (Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_)
          rw [Fin.sum_univ_succ, hself 0 j.succ]; simp only [mul_zero, zero_mul, zero_add]
          have hperm := Fintype.sum_equiv (Equiv.ofBijective ![p, q, r] hbij)
            (fun l => leviCivita3 i j k * sigDiag 3 s (![p, q, r] l).succ *
              e.connUp p.succ q.succ i.succ x * e.connUp 0 (![p, q, r] l).succ j.succ x *
              e.connUp (![p, q, r] l).succ r.succ k.succ x)
            (fun m => leviCivita3 i j k * sigDiag 3 s m.succ *
              e.connUp p.succ q.succ i.succ x * e.connUp 0 m.succ j.succ x *
              e.connUp m.succ r.succ k.succ x)
            (fun _ => rfl)
          rw [← hperm, Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, sigDiag, Fin.cases_succ, mul_one,
            hself r.succ k.succ, mul_zero, add_zero]
          ring
        · have h0 : leviCivita3 p q r = 0 := by unfold leviCivita3; rw [dite_eq_right hbij]
          simp [h0]
      have hTsp_p : Tsp =
          ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r *
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              leviCivita3 i j k *
                e.connUp 0 p.succ i.succ x * e.connUp q.succ p.succ j.succ x *
                  e.connUp p.succ r.succ k.succ x := by
        dsimp only [Tsp]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun r _ => ?_
        by_cases hbij : Function.Bijective ![p, q, r]
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          have hperm := Fintype.sum_equiv (Equiv.ofBijective ![p, q, r] hbij)
            (fun l => leviCivita3 p q r * leviCivita3 i j k *
              e.connUp 0 p.succ i.succ x * e.connUp q.succ (![p, q, r] l).succ j.succ x *
              e.connUp (![p, q, r] l).succ r.succ k.succ x)
            (fun m => leviCivita3 p q r * leviCivita3 i j k *
              e.connUp 0 p.succ i.succ x * e.connUp q.succ m.succ j.succ x *
              e.connUp m.succ r.succ k.succ x)
            (fun _ => rfl)
          rw [← hperm, Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, hself q.succ j.succ, hself r.succ k.succ,
            mul_zero, zero_mul, add_zero]
          ring
        · have h0 : leviCivita3 p q r = 0 := by unfold leviCivita3; rw [dite_eq_right hbij]
          simp [h0]
      simp_rw [hrestrict_c0, mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
      have h3a :
          ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r *
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              leviCivita3 i j k *
                (e.connUp p.succ q.succ i.succ x * e.connUp 0 p.succ j.succ x *
                  e.connUp p.succ r.succ k.succ x) = Tsp := by
        rw [hTsp_p]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun r _ => ?_
        refine congrArg (leviCivita3 p q r * ·) ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => ?_
        rw [leviCivita3_swap01 i j k, hanti p.succ q.succ j.succ]; ring
      have h3b :
          ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r *
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              leviCivita3 i j k *
                (e.connUp p.succ q.succ i.succ x * e.connUp 0 q.succ j.succ x *
                  e.connUp q.succ r.succ k.succ x) = Tsp := by
        rw [hTsp_p, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun r _ => ?_
        rw [leviCivita3_swap01 p q r, neg_mul]
        rw [show (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              leviCivita3 i j k * (e.connUp q.succ p.succ i.succ x *
                e.connUp 0 p.succ j.succ x * e.connUp p.succ r.succ k.succ x)) =
            ∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
              leviCivita3 i j k * (e.connUp q.succ p.succ i.succ x *
                e.connUp 0 p.succ j.succ x * e.connUp p.succ r.succ k.succ x) from Finset.sum_comm]
        rw [← mul_neg]; refine congrArg (leviCivita3 p q r * ·) ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [leviCivita3_swap01 i j k]; ring
      rw [h3a, h3b]; ring
    -- `d = 0` term equals `-2 * Tsp` (swap `j ↔ k` and use antisymmetry)
    have h4 :
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r *
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ f : Fin 4,
            leviCivita3 i j k * sigDiag 3 s f *
              e.connUp p.succ q.succ i.succ x * e.connUp r.succ f j.succ x * e.connUp f 0 k.succ x =
        -(2 * Tsp) := by
      rw [← h3, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_neg]; refine congrArg (leviCivita3 p q r * ·) ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun f _ => ?_
      rw [leviCivita3_swap12 i j k, hanti r.succ f k.succ, hanti f 0 j.succ]; ring
    rw [h1, h2, h3, h4]; ring
  -- Step 4: `gn.myersTransgression e x = 4 * D + (4 / 3) * T0 + 4 * Tsp`
  have hMyers : gn.myersTransgression e x = 4 * D + (4 / 3 : ℝ) * T0 + 4 * Tsp := by
    unfold myersTransgression
    have hcurv_exp : ∀ q r j k : Fin 3,
        sigDiag 3 s r.succ * e.curvForm q.succ r.succ j.succ k.succ x =
        (partialDeriv j.succ (e.connUp q.succ r.succ k.succ) x +
          ∑ f : Fin 4, sigDiag 3 s f * e.connUp q.succ f j.succ x * e.connUp f r.succ k.succ x) -
        (partialDeriv k.succ (e.connUp q.succ r.succ j.succ) x +
          ∑ f : Fin 4, sigDiag 3 s f * e.connUp q.succ f k.succ x * e.connUp f r.succ j.succ x) := by
      intro q r j k
      rw [e.curvUp_eq hx he q.succ r.succ j.succ k.succ]
      have hsub : ∑ f : Fin 4, sigDiag 3 s f *
          (e.connUp q.succ f j.succ x * e.connUp f r.succ k.succ x -
           e.connUp q.succ f k.succ x * e.connUp f r.succ j.succ x) =
          (∑ f : Fin 4, sigDiag 3 s f * e.connUp q.succ f j.succ x * e.connUp f r.succ k.succ x) -
          (∑ f : Fin 4, sigDiag 3 s f * e.connUp q.succ f k.succ x * e.connUp f r.succ j.succ x) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun f _ => by ring
      rw [hsub]; ring
    have hsub_jk : ∀ (i : Fin 3) (B : Fin 3 → Fin 3 → ℝ),
        ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * (B j k - B k j) =
        2 * ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * B j k := by
      intro i B
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hsw : ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * B k j =
          - ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * B j k := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [leviCivita3_swap12 i j k]; ring
      rw [hsw]; ring
    have hinner : ∀ p q r i : Fin 3,
        ∑ j : Fin 3, ∑ k : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k *
            (sigDiag 3 s p.succ * e.connForm 0 p.succ i.succ x) *
            ((sigDiag 3 s r.succ * e.curvForm q.succ r.succ j.succ k.succ x) -
             (4 / 3 : ℝ) * sigDiag 3 s 0 *
               (sigDiag 3 s 0 * e.connForm q.succ 0 j.succ x) *
               (sigDiag 3 s r.succ * e.connForm 0 r.succ k.succ x)) =
        2 * (∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 p q r * leviCivita3 i j k *
              e.connUp 0 p.succ i.succ x * partialDeriv j.succ (e.connUp q.succ r.succ k.succ) x) +
        (2 / 3 : ℝ) * (∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 p q r * leviCivita3 i j k * s *
              e.connUp 0 p.succ i.succ x * e.connUp q.succ 0 j.succ x * e.connUp 0 r.succ k.succ x) +
        2 * (∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3, leviCivita3 p q r * leviCivita3 i j k *
              e.connUp 0 p.succ i.succ x * e.connUp q.succ m.succ j.succ x *
                e.connUp m.succ r.succ k.succ x) := by
      intro p q r i
      let K : ℝ := leviCivita3 p q r * e.connUp 0 p.succ i.succ x
      let B : Fin 3 → Fin 3 → ℝ := fun j k =>
        partialDeriv j.succ (e.connUp q.succ r.succ k.succ) x +
          ∑ f : Fin 4, sigDiag 3 s f * e.connUp q.succ f j.succ x * e.connUp f r.succ k.succ x
      have hstep : ∀ j k : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k *
            (sigDiag 3 s p.succ * e.connForm 0 p.succ i.succ x) *
            ((sigDiag 3 s r.succ * e.curvForm q.succ r.succ j.succ k.succ x) -
             (4 / 3 : ℝ) * sigDiag 3 s 0 *
               (sigDiag 3 s 0 * e.connForm q.succ 0 j.succ x) *
               (sigDiag 3 s r.succ * e.connForm 0 r.succ k.succ x)) =
          K * (leviCivita3 i j k * (B j k - B k j)) -
          (4 / 3 : ℝ) * (K * (leviCivita3 i j k * s *
            e.connUp q.succ 0 j.succ x * e.connUp 0 r.succ k.succ x)) := by
        intro j k
        rw [hcurv_exp q r j k]
        change leviCivita3 p q r * leviCivita3 i j k * e.connUp 0 p.succ i.succ x *
          ((B j k - B k j) - (4 / 3 : ℝ) * s * e.connUp q.succ 0 j.succ x * e.connUp 0 r.succ k.succ x) = _
        dsimp only [K]; ring
      simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsub_jk i B]
      have hBsplit :
          ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * B j k =
          (∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * partialDeriv j.succ (e.connUp q.succ r.succ k.succ) x) +
          (∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * s *
            e.connUp q.succ 0 j.succ x * e.connUp 0 r.succ k.succ x) +
          (∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3, leviCivita3 i j k *
            e.connUp q.succ m.succ j.succ x * e.connUp m.succ r.succ k.succ x) := by
        have hBterm : ∀ j k : Fin 3, leviCivita3 i j k * B j k =
            leviCivita3 i j k * partialDeriv j.succ (e.connUp q.succ r.succ k.succ) x +
            leviCivita3 i j k * s * e.connUp q.succ 0 j.succ x * e.connUp 0 r.succ k.succ x +
            ∑ m : Fin 3, leviCivita3 i j k * e.connUp q.succ m.succ j.succ x *
              e.connUp m.succ r.succ k.succ x := by
          intro j k
          dsimp only [B]
          rw [Fin.sum_univ_succ]
          simp only [sigDiag, Fin.cases_zero, Fin.cases_succ, one_mul]
          rw [mul_add, mul_add, Finset.mul_sum]
          have h1 : ∑ m : Fin 3, leviCivita3 i j k *
              (e.connUp q.succ m.succ j.succ x * e.connUp m.succ r.succ k.succ x) =
              ∑ m : Fin 3, leviCivita3 i j k *
                e.connUp q.succ m.succ j.succ x * e.connUp m.succ r.succ k.succ x :=
            Finset.sum_congr rfl fun m _ => by ring
          rw [h1]; ring
        simp_rw [hBterm, Finset.sum_add_distrib]
      rw [hBsplit]
      have hK1 : K * ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k *
            partialDeriv j.succ (e.connUp q.succ r.succ k.succ) x =
          ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 p q r * leviCivita3 i j k *
            e.connUp 0 p.succ i.succ x * partialDeriv j.succ (e.connUp q.succ r.succ k.succ) x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by dsimp only [K]; ring
      have hK2 : K * ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * s *
            e.connUp q.succ 0 j.succ x * e.connUp 0 r.succ k.succ x =
          ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 p q r * leviCivita3 i j k * s *
            e.connUp 0 p.succ i.succ x * e.connUp q.succ 0 j.succ x * e.connUp 0 r.succ k.succ x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by dsimp only [K]; ring
      have hK3 : K * ∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3, leviCivita3 i j k *
            e.connUp q.succ m.succ j.succ x * e.connUp m.succ r.succ k.succ x =
          ∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3, leviCivita3 p q r * leviCivita3 i j k *
            e.connUp 0 p.succ i.succ x * e.connUp q.succ m.succ j.succ x *
              e.connUp m.succ r.succ k.succ x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by dsimp only [K]; ring
      have h2K : ∀ A : ℝ, K * (2 * A) = 2 * (K * A) := fun A => by ring
      simp only [mul_add, h2K, hK1, hK2, hK3]
      ring
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only [D, T0, Tsp]; ring
  rw [e.chernTransgression_eq_J1_add_J2 hx he 0, hJ1, hJ2, hMyers, hdivFlux]
  ring

end GaussianNormalMetric

end PseudoRiemannian
