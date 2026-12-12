import PseudoRiemannian.Symmetry.KillingYano

/-!
# General theorems on Killing–Yano and closed conformal Killing–Yano 2-forms

* `MetricField.covDerivTensor02_kySquare`: Leibniz rule for the square `K = f g⁻¹ fᵀ`.
* `MetricField.IsKillingYanoAt.isKillingTensorAt_kySquare`: the square of a Killing–Yano 2-form is
  a Killing tensor.
* `MetricField.IsClosedCKYAt.sum_inv_covDeriv`: trace of the closed CKY equation,
  `g^{ca} ∇_c h_{ab} = (n - 1) ξ_b`.
* `MetricField.IsClosedCKYAt.isKillingTensorAt_cckyKillingTensor`: for a closed CKY 2-form `h`,
  `h_{ac} g^{cd} h_{bd} - ½ (h_{cd} h^{cd}) g_{ab}` is a Killing tensor (no Hodge star).
* `MetricField.IsKillingYanoAt.hasDerivAt_contract_curveVel`: for a Killing–Yano form `f`, the
  covector `f_{ab} γ'^b` is parallel along geodesics.
* `MetricField.IsKillingAt.isKillingTensorAt_symmProd`: the symmetrised product of two Killing
  vectors is a Killing tensor.

All index algebra is isolated in private lemmas about plain arrays `Fin n → Fin n → ℝ`.
-/

namespace PseudoRiemannian

section IndexAlgebra

variable {n : ℕ}

private lemma kyAlg_sum3_rot (φ : Fin n → Fin n → Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, φ i j k =
      ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, φ i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma kyAlg_sum3_swap13 (φ : Fin n → Fin n → Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, φ i j k =
      ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n, φ i j k := by
  calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, φ i j k
        = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, φ i j k :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, φ i j k := Finset.sum_comm
    _ = ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n, φ i j k :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Pure index algebra behind the Leibniz rule for `K_{bc} = f_{bd} g^{de} f_{ce}`. Here `D` is
`∂_a f`, `C r s = Γ^r_{a s}` and the bracket is `∂_a g^{de}`. -/
private lemma kyAlg_leibniz (F G D C : Fin n → Fin n → ℝ) (b c : Fin n) :
    (∑ d : Fin n, ∑ e : Fin n, (D b d * G d e * F c e +
        F b d * (-∑ ρ : Fin n, C d ρ * G ρ e - ∑ ρ : Fin n, C e ρ * G d ρ) * F c e +
        F b d * G d e * D c e)) -
      ∑ ρ : Fin n, C ρ b * (∑ d : Fin n, ∑ e : Fin n, F ρ d * G d e * F c e) -
      ∑ ρ : Fin n, C ρ c * (∑ d : Fin n, ∑ e : Fin n, F b d * G d e * F ρ e) =
    ∑ d : Fin n, ∑ e : Fin n,
        (D b d - ∑ ρ : Fin n, C ρ b * F ρ d - ∑ ρ : Fin n, C ρ d * F b ρ) * G d e * F c e +
      ∑ d : Fin n, ∑ e : Fin n,
        F b d * G d e * (D c e - ∑ ρ : Fin n, C ρ c * F ρ e - ∑ ρ : Fin n, C ρ e * F c ρ) := by
  have e1 : ∀ d e : Fin n, ∑ ρ : Fin n, F b d * C d ρ * G ρ e * F c e =
      F b d * (∑ ρ : Fin n, C d ρ * G ρ e) * F c e := by
    intro d e
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  have e2 : ∀ d e : Fin n, ∑ ρ : Fin n, F b d * C e ρ * G d ρ * F c e =
      F b d * (∑ ρ : Fin n, C e ρ * G d ρ) * F c e := by
    intro d e
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  have hL : ∑ d : Fin n, ∑ e : Fin n, (D b d * G d e * F c e +
        F b d * (-∑ ρ : Fin n, C d ρ * G ρ e - ∑ ρ : Fin n, C e ρ * G d ρ) * F c e +
        F b d * G d e * D c e) =
      ∑ d : Fin n, ∑ e : Fin n, D b d * G d e * F c e +
        ∑ d : Fin n, ∑ e : Fin n, F b d * G d e * D c e -
        ∑ d : Fin n, ∑ e : Fin n, ∑ ρ : Fin n, F b d * C d ρ * G ρ e * F c e -
        ∑ d : Fin n, ∑ e : Fin n, ∑ ρ : Fin n, F b d * C e ρ * G d ρ * F c e := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
    rw [e1, e2]
    ring
  have hR1 : ∑ d : Fin n, ∑ e : Fin n,
        (D b d - ∑ ρ : Fin n, C ρ b * F ρ d - ∑ ρ : Fin n, C ρ d * F b ρ) * G d e * F c e =
      ∑ d : Fin n, ∑ e : Fin n, D b d * G d e * F c e -
        ∑ d : Fin n, ∑ e : Fin n, ∑ ρ : Fin n, C ρ b * F ρ d * G d e * F c e -
        ∑ d : Fin n, ∑ e : Fin n, ∑ ρ : Fin n, C ρ d * F b ρ * G d e * F c e := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  have hR2 : ∑ d : Fin n, ∑ e : Fin n,
        F b d * G d e * (D c e - ∑ ρ : Fin n, C ρ c * F ρ e - ∑ ρ : Fin n, C ρ e * F c ρ) =
      ∑ d : Fin n, ∑ e : Fin n, F b d * G d e * D c e -
        ∑ d : Fin n, ∑ e : Fin n, ∑ ρ : Fin n, F b d * G d e * (C ρ c * F ρ e) -
        ∑ d : Fin n, ∑ e : Fin n, ∑ ρ : Fin n, F b d * G d e * (C ρ e * F c ρ) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have hX : ∑ ρ : Fin n, C ρ b * (∑ d : Fin n, ∑ e : Fin n, F ρ d * G d e * F c e) =
      ∑ d : Fin n, ∑ e : Fin n, ∑ ρ : Fin n, C ρ b * F ρ d * G d e * F c e := by
    rw [← kyAlg_sum3_rot]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun e _ => by ring
  have hY : ∑ ρ : Fin n, C ρ c * (∑ d : Fin n, ∑ e : Fin n, F b d * G d e * F ρ e) =
      ∑ d : Fin n, ∑ e : Fin n, ∑ ρ : Fin n, F b d * G d e * (C ρ c * F ρ e) := by
    rw [← kyAlg_sum3_rot]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun e _ => by ring
  have hZ1 : ∑ d : Fin n, ∑ e : Fin n, ∑ ρ : Fin n, F b d * C d ρ * G ρ e * F c e =
      ∑ d : Fin n, ∑ e : Fin n, ∑ ρ : Fin n, C ρ d * F b ρ * G d e * F c e := by
    rw [kyAlg_sum3_swap13]
    exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun d _ => by ring
  have hZ2 : ∑ d : Fin n, ∑ e : Fin n, ∑ ρ : Fin n, F b d * C e ρ * G d ρ * F c e =
      ∑ d : Fin n, ∑ e : Fin n, ∑ ρ : Fin n, F b d * G d e * (C ρ e * F c ρ) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun e _ => by ring
  rw [hL, hR1, hR2, hX, hY, hZ1, hZ2]
  ring

/-- Pure index algebra behind `∂_e (g^{ac} S_{ac}) = g^{ac} ∇_e S_{ac}`. Here `D = ∂_e S`,
`C r s = Γ^r_{e s}` and the bracket is `∂_e g^{ac}`. -/
private lemma kyAlg_trace (G S D C : Fin n → Fin n → ℝ) :
    ∑ a : Fin n, ∑ c : Fin n,
        ((-∑ ρ : Fin n, C a ρ * G ρ c - ∑ ρ : Fin n, C c ρ * G a ρ) * S a c + G a c * D a c) =
      ∑ a : Fin n, ∑ c : Fin n,
        G a c * (D a c - ∑ ρ : Fin n, C ρ a * S ρ c - ∑ ρ : Fin n, C ρ c * S a ρ) := by
  have hL : ∑ a : Fin n, ∑ c : Fin n,
        ((-∑ ρ : Fin n, C a ρ * G ρ c - ∑ ρ : Fin n, C c ρ * G a ρ) * S a c + G a c * D a c) =
      ∑ a : Fin n, ∑ c : Fin n, G a c * D a c -
        ∑ a : Fin n, ∑ c : Fin n, ∑ ρ : Fin n, C a ρ * G ρ c * S a c -
        ∑ a : Fin n, ∑ c : Fin n, ∑ ρ : Fin n, C c ρ * G a ρ * S a c := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    ring
  have hR : ∑ a : Fin n, ∑ c : Fin n,
        G a c * (D a c - ∑ ρ : Fin n, C ρ a * S ρ c - ∑ ρ : Fin n, C ρ c * S a ρ) =
      ∑ a : Fin n, ∑ c : Fin n, G a c * D a c -
        ∑ a : Fin n, ∑ c : Fin n, ∑ ρ : Fin n, G a c * (C ρ a * S ρ c) -
        ∑ a : Fin n, ∑ c : Fin n, ∑ ρ : Fin n, G a c * (C ρ c * S a ρ) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have h1 : ∑ a : Fin n, ∑ c : Fin n, ∑ ρ : Fin n, C a ρ * G ρ c * S a c =
      ∑ a : Fin n, ∑ c : Fin n, ∑ ρ : Fin n, G a c * (C ρ a * S ρ c) := by
    rw [kyAlg_sum3_swap13]
    exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun a _ => by ring
  have h2 : ∑ a : Fin n, ∑ c : Fin n, ∑ ρ : Fin n, C c ρ * G a ρ * S a c =
      ∑ a : Fin n, ∑ c : Fin n, ∑ ρ : Fin n, G a c * (C ρ c * S a ρ) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun c _ => by ring
  rw [hL, hR, h1, h2]

/-- Removing a Kronecker delta from a single sum. -/
private lemma kyAlg_sum_delta (v : Fin n → ℝ) (a : Fin n) :
    ∑ e : Fin n, (if a = e then (1 : ℝ) else 0) * v e = v a := by
  simp

/-- Pure index algebra: the covariant derivative of `Q = h g⁻¹ hᵀ` for a closed CKY form,
`∇_a Q_{bc} = g_{ab} w_c - ξ_b h_{ca} + g_{ac} w_b - ξ_c h_{ba}` with `w_i = h_{ie} ξ^e`. -/
private lemma kyAlg_ccky_Q (gv G H : Fin n → Fin n → ℝ) (ξ W : Fin n → ℝ)
    (hgG : ∀ i j : Fin n, ∑ k : Fin n, gv i k * G k j = if i = j then 1 else 0)
    (hG : ∀ i j : Fin n, G i j = G j i)
    (hW : ∀ i : Fin n, W i = ∑ d : Fin n, ∑ e : Fin n, ξ d * G d e * H i e) (a b c : Fin n) :
    ∑ d : Fin n, ∑ e : Fin n, (gv a b * ξ d - gv a d * ξ b) * G d e * H c e +
      ∑ d : Fin n, ∑ e : Fin n, H b d * G d e * (gv a c * ξ e - gv a e * ξ c) =
    gv a b * W c - ξ b * H c a + gv a c * W b - ξ c * H b a := by
  have hL1 : ∑ d : Fin n, ∑ e : Fin n, (gv a b * ξ d - gv a d * ξ b) * G d e * H c e =
      ∑ d : Fin n, ∑ e : Fin n, gv a b * ξ d * G d e * H c e -
        ∑ d : Fin n, ∑ e : Fin n, gv a d * ξ b * G d e * H c e := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  have hL2 : ∑ d : Fin n, ∑ e : Fin n, H b d * G d e * (gv a c * ξ e - gv a e * ξ c) =
      ∑ d : Fin n, ∑ e : Fin n, H b d * G d e * (gv a c * ξ e) -
        ∑ d : Fin n, ∑ e : Fin n, H b d * G d e * (gv a e * ξ c) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have p1 : ∑ d : Fin n, ∑ e : Fin n, gv a b * ξ d * G d e * H c e = gv a b * W c := by
    rw [hW c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
  have p2 : ∑ d : Fin n, ∑ e : Fin n, gv a d * ξ b * G d e * H c e = ξ b * H c a := by
    rw [Finset.sum_comm]
    calc ∑ e : Fin n, ∑ d : Fin n, gv a d * ξ b * G d e * H c e
        = ∑ e : Fin n, (if a = e then (1 : ℝ) else 0) * (ξ b * H c e) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← hgG a e, Finset.sum_mul]
          exact Finset.sum_congr rfl fun d _ => by ring
      _ = ξ b * H c a := kyAlg_sum_delta (fun e => ξ b * H c e) a
  have p3 : ∑ d : Fin n, ∑ e : Fin n, H b d * G d e * (gv a c * ξ e) = gv a c * W b := by
    rw [hW b, Finset.mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by rw [hG d e]; ring
  have p4 : ∑ d : Fin n, ∑ e : Fin n, H b d * G d e * (gv a e * ξ c) = ξ c * H b a := by
    calc ∑ d : Fin n, ∑ e : Fin n, H b d * G d e * (gv a e * ξ c)
        = ∑ d : Fin n, (if a = d then (1 : ℝ) else 0) * (ξ c * H b d) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← hgG a d, Finset.sum_mul]
          exact Finset.sum_congr rfl fun e _ => by rw [hG d e]; ring
      _ = ξ c * H b a := kyAlg_sum_delta (fun d => ξ c * H b d) a
  rw [hL1, hL2, p1, p2, p3, p4]
  ring

/-- Pure index algebra: the trace `g^{bc} ∇_a Q_{bc} = 4 w_a` for a closed CKY form. -/
private lemma kyAlg_ccky_trace (gv G H : Fin n → Fin n → ℝ) (ξ W : Fin n → ℝ)
    (hgG : ∀ i j : Fin n, ∑ k : Fin n, gv i k * G k j = if i = j then 1 else 0)
    (hG : ∀ i j : Fin n, G i j = G j i) (hH : ∀ i j : Fin n, H i j = -H j i)
    (hW : ∀ i : Fin n, W i = ∑ d : Fin n, ∑ e : Fin n, ξ d * G d e * H i e) (a : Fin n) :
    ∑ b : Fin n, ∑ c : Fin n,
        G b c * (gv a b * W c - ξ b * H c a + gv a c * W b - ξ c * H b a) = 4 * W a := by
  have hL : ∑ b : Fin n, ∑ c : Fin n,
        G b c * (gv a b * W c - ξ b * H c a + gv a c * W b - ξ c * H b a) =
      ∑ b : Fin n, ∑ c : Fin n, G b c * (gv a b * W c) -
        ∑ b : Fin n, ∑ c : Fin n, G b c * (ξ b * H c a) +
        ∑ b : Fin n, ∑ c : Fin n, G b c * (gv a c * W b) -
        ∑ b : Fin n, ∑ c : Fin n, G b c * (ξ c * H b a) := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have t1 : ∑ b : Fin n, ∑ c : Fin n, G b c * (gv a b * W c) = W a := by
    rw [Finset.sum_comm]
    calc ∑ c : Fin n, ∑ b : Fin n, G b c * (gv a b * W c)
        = ∑ c : Fin n, (if a = c then (1 : ℝ) else 0) * W c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← hgG a c, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ = W a := kyAlg_sum_delta W a
  have t2 : ∑ b : Fin n, ∑ c : Fin n, G b c * (ξ b * H c a) = -W a := by
    rw [hW a, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => by rw [hH c a]; ring
  have t3 : ∑ b : Fin n, ∑ c : Fin n, G b c * (gv a c * W b) = W a := by
    calc ∑ b : Fin n, ∑ c : Fin n, G b c * (gv a c * W b)
        = ∑ b : Fin n, (if a = b then (1 : ℝ) else 0) * W b := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← hgG a b, Finset.sum_mul]
          exact Finset.sum_congr rfl fun c _ => by rw [hG b c]; ring
      _ = W a := kyAlg_sum_delta W a
  have t4 : ∑ b : Fin n, ∑ c : Fin n, G b c * (ξ c * H b a) = -W a := by
    rw [hW a, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [hH b a, hG b c]; ring
  rw [hL, t1, t2, t3, t4]
  ring

/-- Pure index algebra behind the parallel transport of `w_a = f_{ab} γ'^b` along a geodesic.
`T l b` stands for `∇_l f_{ab}` (for fixed `a`), which is antisymmetric in `l, b`. -/
private lemma kyAlg_parallel (T F : Fin n → Fin n → ℝ) (Γ : Fin n → Fin n → Fin n → ℝ)
    (v : Fin n → ℝ) (a : Fin n) (hT : ∀ l b : Fin n, T l b = -T b l) :
    ∑ b : Fin n, ((∑ l : Fin n, (T l b + ∑ ρ : Fin n, Γ ρ l a * F ρ b +
        ∑ ρ : Fin n, Γ ρ l b * F a ρ) * v l) * v b +
      F a b * -∑ μ : Fin n, ∑ ν : Fin n, Γ b μ ν * v μ * v ν) =
    ∑ μ : Fin n, ∑ c : Fin n, Γ c μ a * v μ * ∑ b : Fin n, F c b * v b := by
  have hL : ∑ b : Fin n, ((∑ l : Fin n, (T l b + ∑ ρ : Fin n, Γ ρ l a * F ρ b +
        ∑ ρ : Fin n, Γ ρ l b * F a ρ) * v l) * v b +
      F a b * -∑ μ : Fin n, ∑ ν : Fin n, Γ b μ ν * v μ * v ν) =
      ∑ b : Fin n, ∑ l : Fin n, T l b * v l * v b +
        ∑ b : Fin n, ∑ l : Fin n, ∑ ρ : Fin n, Γ ρ l a * F ρ b * v l * v b +
        ∑ b : Fin n, ∑ l : Fin n, ∑ ρ : Fin n, Γ ρ l b * F a ρ * v l * v b -
        ∑ b : Fin n, ∑ μ : Fin n, ∑ ν : Fin n, F a b * (Γ b μ ν * v μ * v ν) := by
    have hb : ∀ b : Fin n,
        (∑ l : Fin n, (T l b + ∑ ρ : Fin n, Γ ρ l a * F ρ b +
          ∑ ρ : Fin n, Γ ρ l b * F a ρ) * v l) * v b +
          F a b * -∑ μ : Fin n, ∑ ν : Fin n, Γ b μ ν * v μ * v ν =
        ∑ l : Fin n, T l b * v l * v b +
          ∑ l : Fin n, ∑ ρ : Fin n, Γ ρ l a * F ρ b * v l * v b +
          ∑ l : Fin n, ∑ ρ : Fin n, Γ ρ l b * F a ρ * v l * v b -
          ∑ μ : Fin n, ∑ ν : Fin n, F a b * (Γ b μ ν * v μ * v ν) := by
      intro b
      simp only [add_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib, mul_neg]
      ring
    rw [Finset.sum_congr rfl fun b _ => hb b]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hA : ∑ b : Fin n, ∑ l : Fin n, T l b * v l * v b = 0 := by
    have h1 : ∑ b : Fin n, ∑ l : Fin n, T l b * v l * v b =
        ∑ l : Fin n, ∑ b : Fin n, T l b * v l * v b := Finset.sum_comm
    have h2 : ∑ l : Fin n, ∑ b : Fin n, T l b * v l * v b =
        -∑ l : Fin n, ∑ b : Fin n, T b l * v b * v l := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => by rw [hT l b]; ring
    linarith
  have hB : ∑ b : Fin n, ∑ l : Fin n, ∑ ρ : Fin n, Γ ρ l a * F ρ b * v l * v b =
      ∑ μ : Fin n, ∑ c : Fin n, Γ c μ a * v μ * ∑ b : Fin n, F c b * v b := by
    rw [kyAlg_sum3_rot]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hC : ∑ b : Fin n, ∑ l : Fin n, ∑ ρ : Fin n, Γ ρ l b * F a ρ * v l * v b =
      ∑ b : Fin n, ∑ μ : Fin n, ∑ ν : Fin n, F a b * (Γ b μ ν * v μ * v ν) := by
    rw [kyAlg_sum3_swap13]
    exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun b _ => by ring
  rw [hL, hA, hB, hC]
  ring

end IndexAlgebra

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-- **Leibniz rule for the square of a 2-form.** For `K_{bc} = f_{bd} g^{de} f_{ce}`
(`K = g.kySquare f`), with `f` differentiable at `x ∈ g.domain` and `g` of class `C^1`,
`∇_a K_{bc} = (∇_a f_{bd}) g^{de} f_{ce} + f_{bd} g^{de} (∇_a f_{ce})`. -/
theorem covDerivTensor02_kySquare {f : (Fin n → ℝ) → Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hf : ∀ i j : Fin n, DifferentiableAt ℝ (fun y => f y i j) x) (a b c : Fin n) :
    g.covDerivTensor02 (g.kySquare f) a b c x =
      ∑ d : Fin n, ∑ e : Fin n, g.covDerivTensor02 f a b d x * g.inv x d e * f x c e +
      ∑ d : Fin n, ∑ e : Fin n, f x b d * g.inv x d e * g.covDerivTensor02 f a c e x := by
  have hG : ∀ i j : Fin n, DifferentiableAt ℝ (fun y => g.inv y i j) x :=
    g.differentiableAt_inv hx le_rfl hg
  have hterm : ∀ d e : Fin n,
      partialDeriv a (fun y => f y b d * g.inv y d e * f y c e) x =
        partialDeriv a (fun y => f y b d) x * g.inv x d e * f x c e +
        f x b d * (-∑ ρ : Fin n, g.christoffel d a ρ x * g.inv x ρ e -
          ∑ ρ : Fin n, g.christoffel e a ρ x * g.inv x d ρ) * f x c e +
        f x b d * g.inv x d e * partialDeriv a (fun y => f y c e) x := by
    intro d e
    rw [partialDeriv_mul a ((hf b d).fun_mul (hG d e)) (hf c e),
      partialDeriv_mul a (hf b d) (hG d e), g.partialDeriv_inv_eq_christoffel hx hg a d e]
    ring
  have hdiff : ∀ d : Fin n, DifferentiableAt ℝ
      (fun y => ∑ e : Fin n, f y b d * g.inv y d e * f y c e) x :=
    fun d => DifferentiableAt.fun_sum fun e _ => ((hf b d).fun_mul (hG d e)).fun_mul (hf c e)
  have hpd : partialDeriv a (fun y => g.kySquare f y b c) x =
      ∑ d : Fin n, ∑ e : Fin n, partialDeriv a (fun y => f y b d * g.inv y d e * f y c e) x := by
    unfold kySquare
    rw [partialDeriv_sum Finset.univ a (fun d _ => hdiff d)]
    refine Finset.sum_congr rfl fun d _ => ?_
    exact partialDeriv_sum Finset.univ a
      (fun e _ => ((hf b d).fun_mul (hG d e)).fun_mul (hf c e))
  unfold covDerivTensor02
  rw [hpd]
  simp only [hterm]
  exact kyAlg_leibniz (fun i j => f x i j) (fun i j => g.inv x i j)
    (fun i j => partialDeriv a (fun y => f y i j) x) (fun i j => g.christoffel i a j x) b c

/-- **The square of a Killing–Yano 2-form is a Killing tensor.** If `f` satisfies the Killing–Yano
equation `∇_a f_{bc} + ∇_b f_{ac} = 0` at `x ∈ g.domain`, `f` is differentiable at `x` and `g` is
`C^1`, then `K_{ab} = f_{ac} g^{cd} f_{bd}` satisfies the cyclic Killing equation at `x`. No
antisymmetry of `f` is needed. -/
theorem IsKillingYanoAt.isKillingTensorAt_kySquare {f : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hf : ∀ i j : Fin n, DifferentiableAt ℝ (fun y => f y i j) x)
    (hKY : g.IsKillingYanoAt f x) :
    g.IsKillingTensorAt (g.kySquare f) x := by
  obtain ⟨M, hM⟩ : ∃ M : Fin n → Fin n → Fin n → ℝ, M = fun a b c =>
      ∑ d : Fin n, ∑ e : Fin n, g.covDerivTensor02 f a b d x * g.inv x d e * f x c e :=
    ⟨_, rfl⟩
  have hN : ∀ a b c : Fin n,
      ∑ d : Fin n, ∑ e : Fin n, f x b d * g.inv x d e * g.covDerivTensor02 f a c e x =
        ∑ d : Fin n, ∑ e : Fin n, g.covDerivTensor02 f a c d x * g.inv x d e * f x b e := by
    intro a b c
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
    rw [g.inv_symm_apply hx e d]
    ring
  have hcov : ∀ a b c : Fin n,
      g.covDerivTensor02 (g.kySquare f) a b c x = M a b c + M a c b := by
    intro a b c
    rw [g.covDerivTensor02_kySquare hx hg hf a b c, hN, hM]
  have hanti : ∀ a b c : Fin n, M b a c = -M a b c := by
    intro a b c
    rw [hM]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
    have h := hKY a b d
    rw [show g.covDerivTensor02 f b a d x = -g.covDerivTensor02 f a b d x by linarith]
    ring
  intro a b c
  rw [hcov, hcov, hcov]
  linarith [hanti a b c, hanti a c b, hanti b c a]

/-! ### Closed conformal Killing–Yano forms -/

/-- **Trace of the closed CKY equation.** If `∇_c h_{ab} = g_{ca} ξ_b - g_{cb} ξ_a` at
`x ∈ g.domain`, then `g^{ca} ∇_c h_{ab} = (n - 1) ξ_b`; in particular the 1-form `ξ` is uniquely
determined by `h` when `n ≠ 1`. -/
theorem IsClosedCKYAt.sum_inv_covDeriv {h : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {ξ : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (hCKY : g.IsClosedCKYAt h ξ x) (b : Fin n) :
    ∑ c : Fin n, ∑ a : Fin n, g.inv x c a * g.covDerivTensor02 h c a b x =
      ((n : ℝ) - 1) * ξ x b := by
  have hsub : ∑ c : Fin n, ∑ a : Fin n, g.inv x c a * g.covDerivTensor02 h c a b x =
      ∑ c : Fin n, ∑ a : Fin n,
        g.inv x c a * (g.val x c a * ξ x b - g.val x c b * ξ x a) :=
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by rw [hCKY c a b]
  rw [hsub]
  have hsplit : ∑ c : Fin n, ∑ a : Fin n,
        g.inv x c a * (g.val x c a * ξ x b - g.val x c b * ξ x a) =
      ∑ c : Fin n, ∑ a : Fin n, g.inv x c a * (g.val x c a * ξ x b) -
        ∑ c : Fin n, ∑ a : Fin n, g.inv x c a * (g.val x c b * ξ x a) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have e1 : ∑ c : Fin n, ∑ a : Fin n, g.inv x c a * (g.val x c a * ξ x b) = n * ξ x b := by
    calc ∑ c : Fin n, ∑ a : Fin n, g.inv x c a * (g.val x c a * ξ x b)
        = ∑ _c : Fin n, ξ x b := by
          refine Finset.sum_congr rfl fun c _ => ?_
          have hc : ∑ a : Fin n, g.inv x c a * g.val x a c = 1 := by
            simpa using g.sum_inv_mul hx c c
          calc ∑ a : Fin n, g.inv x c a * (g.val x c a * ξ x b)
              = (∑ a : Fin n, g.inv x c a * g.val x a c) * ξ x b := by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun a _ => by rw [g.symm_apply hx c a]; ring
            _ = ξ x b := by rw [hc, one_mul]
      _ = n * ξ x b := by simp
  have e2 : ∑ c : Fin n, ∑ a : Fin n, g.inv x c a * (g.val x c b * ξ x a) = ξ x b := by
    rw [Finset.sum_comm]
    calc ∑ a : Fin n, ∑ c : Fin n, g.inv x c a * (g.val x c b * ξ x a)
        = ∑ a : Fin n, (if a = b then (1 : ℝ) else 0) * ξ x a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← g.sum_inv_mul hx a b, Finset.sum_mul]
          exact Finset.sum_congr rfl fun c _ => by rw [g.inv_symm_apply hx c a]; ring
      _ = ξ x b := by simp
  rw [hsplit, e1, e2]
  ring

/-- The full contraction `h_{ab} h^{ab} = h_{ab} g^{ac} g^{bd} h_{cd}` of a 2-form. -/
noncomputable def twoFormSq (h : (Fin n → ℝ) → Fin n → Fin n → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
    h y a b * g.inv y a c * g.inv y b d * h y c d

/-- The Killing tensor of a closed CKY 2-form, built without the Hodge star:
`K_{ab} = h_{ac} g^{cd} h_{bd} - ½ (h_{cd} h^{cd}) g_{ab}`. -/
noncomputable def cckyKillingTensor (h : (Fin n → ℝ) → Fin n → Fin n → ℝ) (y : Fin n → ℝ)
    (a b : Fin n) : ℝ :=
  g.kySquare h y a b - 1 / 2 * g.twoFormSq h y * g.val y a b

/-- `h_{ab} h^{ab}` is the metric trace `g^{ac} K_{ac}` of the square `K = h g⁻¹ hᵀ`. -/
theorem twoFormSq_eq_trace (h : (Fin n → ℝ) → Fin n → Fin n → ℝ) (y : Fin n → ℝ) :
    g.twoFormSq h y = ∑ a : Fin n, ∑ c : Fin n, g.inv y a c * g.kySquare h y a c := by
  unfold twoFormSq kySquare
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

/-- Components of the square of a 2-form are differentiable where the form is (for `C^1` `g`). -/
theorem differentiableAt_kySquare {f : (Fin n → ℝ) → Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hf : ∀ i j : Fin n, DifferentiableAt ℝ (fun y => f y i j) x) (i j : Fin n) :
    DifferentiableAt ℝ (fun y => g.kySquare f y i j) x := by
  have hG : ∀ p q : Fin n, DifferentiableAt ℝ (fun y => g.inv y p q) x :=
    g.differentiableAt_inv hx le_rfl hg
  unfold kySquare
  exact DifferentiableAt.fun_sum fun c _ => DifferentiableAt.fun_sum fun d _ =>
    ((hf i c).fun_mul (hG c d)).fun_mul (hf j d)

/-- **Metric trace commutes with `∇`.** For a `(0, 2)` tensor `S` differentiable at
`x ∈ g.domain` and `C^1` `g`: `∂_e (g^{ac} S_{ac}) = g^{ac} ∇_e S_{ac}`. -/
theorem partialDeriv_trace_eq_covDeriv {S : (Fin n → ℝ) → Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hS : ∀ i j : Fin n, DifferentiableAt ℝ (fun y => S y i j) x) (e : Fin n) :
    partialDeriv e (fun y => ∑ a : Fin n, ∑ c : Fin n, g.inv y a c * S y a c) x =
      ∑ a : Fin n, ∑ c : Fin n, g.inv x a c * g.covDerivTensor02 S e a c x := by
  have hG : ∀ p q : Fin n, DifferentiableAt ℝ (fun y => g.inv y p q) x :=
    g.differentiableAt_inv hx le_rfl hg
  have hterm : ∀ a c : Fin n, partialDeriv e (fun y => g.inv y a c * S y a c) x =
      (-∑ ρ : Fin n, g.christoffel a e ρ x * g.inv x ρ c -
        ∑ ρ : Fin n, g.christoffel c e ρ x * g.inv x a ρ) * S x a c +
        g.inv x a c * partialDeriv e (fun y => S y a c) x := by
    intro a c
    rw [partialDeriv_mul e (hG a c) (hS a c), g.partialDeriv_inv_eq_christoffel hx hg e a c]
  have hpd : partialDeriv e (fun y => ∑ a : Fin n, ∑ c : Fin n, g.inv y a c * S y a c) x =
      ∑ a : Fin n, ∑ c : Fin n, partialDeriv e (fun y => g.inv y a c * S y a c) x := by
    rw [partialDeriv_sum Finset.univ e
      (fun a _ => DifferentiableAt.fun_sum fun c _ => (hG a c).fun_mul (hS a c))]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact partialDeriv_sum Finset.univ e (fun c _ => (hG a c).fun_mul (hS a c))
  rw [hpd]
  simp only [hterm]
  unfold covDerivTensor02
  exact kyAlg_trace (fun i j => g.inv x i j) (fun i j => S x i j)
    (fun i j => partialDeriv e (fun y => S y i j) x) (fun i j => g.christoffel i e j x)

/-- Linearity of `∇` on `(0, 2)` tensors: `∇(S - T) = ∇S - ∇T` for differentiable `S, T`. -/
theorem covDerivTensor02_sub {S T : (Fin n → ℝ) → Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (hS : ∀ i j : Fin n, DifferentiableAt ℝ (fun y => S y i j) x)
    (hT : ∀ i j : Fin n, DifferentiableAt ℝ (fun y => T y i j) x) (l a b : Fin n) :
    g.covDerivTensor02 (fun y i j => S y i j - T y i j) l a b x =
      g.covDerivTensor02 S l a b x - g.covDerivTensor02 T l a b x := by
  unfold covDerivTensor02
  rw [partialDeriv_sub l (hS a b) (hT a b)]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- **A closed CKY 2-form yields a Killing tensor (no Hodge star).** Let `h` satisfy
`∇_c h_{ab} = g_{ca} ξ_b - g_{cb} ξ_a` at `x ∈ g.domain` for some 1-form `ξ`, with `h`
antisymmetric at `x` and differentiable at `x`, and `g` of class `C^1`. Then
`K_{ab} = h_{ac} g^{cd} h_{bd} - ½ (h_{cd} h^{cd}) g_{ab}` satisfies the cyclic Killing equation
at `x`. -/
theorem IsClosedCKYAt.isKillingTensorAt_cckyKillingTensor
    {h : (Fin n → ℝ) → Fin n → Fin n → ℝ} {ξ : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hh : ∀ i j : Fin n, DifferentiableAt ℝ (fun y => h y i j) x)
    (hanti : ∀ i j : Fin n, h x i j = -h x j i)
    (hCKY : g.IsClosedCKYAt h ξ x) :
    g.IsKillingTensorAt (g.cckyKillingTensor h) x := by
  have hG : ∀ p q : Fin n, DifferentiableAt ℝ (fun y => g.inv y p q) x :=
    g.differentiableAt_inv hx le_rfl hg
  have hQd := g.differentiableAt_kySquare hx hg hh
  have htr : (fun y => g.twoFormSq h y) =
      fun y => ∑ a : Fin n, ∑ c : Fin n, g.inv y a c * g.kySquare h y a c :=
    funext (g.twoFormSq_eq_trace h)
  have hP : DifferentiableAt ℝ (fun y => g.twoFormSq h y) x := by
    rw [htr]
    exact DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun c _ =>
      (hG a c).fun_mul (hQd a c)
  obtain ⟨W, hW⟩ : ∃ W : Fin n → ℝ, ∀ i : Fin n,
      W i = ∑ d : Fin n, ∑ e : Fin n, ξ x d * g.inv x d e * h x i e :=
    ⟨_, fun _ => rfl⟩
  have hgG : ∀ i j : Fin n, ∑ k : Fin n, g.val x i k * g.inv x k j = if i = j then 1 else 0 :=
    g.sum_mul_inv hx
  have hGs : ∀ i j : Fin n, g.inv x i j = g.inv x j i := g.inv_symm_apply hx
  have hQ : ∀ a b c : Fin n, g.covDerivTensor02 (g.kySquare h) a b c x =
      g.val x a b * W c - ξ x b * h x c a + g.val x a c * W b - ξ x c * h x b a := by
    intro a b c
    rw [g.covDerivTensor02_kySquare hx hg hh a b c]
    have h1 : ∑ d : Fin n, ∑ e : Fin n, g.covDerivTensor02 h a b d x * g.inv x d e * h x c e =
        ∑ d : Fin n, ∑ e : Fin n,
          (g.val x a b * ξ x d - g.val x a d * ξ x b) * g.inv x d e * h x c e :=
      Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by rw [hCKY a b d]
    have h2 : ∑ d : Fin n, ∑ e : Fin n, h x b d * g.inv x d e * g.covDerivTensor02 h a c e x =
        ∑ d : Fin n, ∑ e : Fin n,
          h x b d * g.inv x d e * (g.val x a c * ξ x e - g.val x a e * ξ x c) :=
      Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by rw [hCKY a c e]
    rw [h1, h2]
    exact kyAlg_ccky_Q (fun i j => g.val x i j) (fun i j => g.inv x i j) (fun i j => h x i j)
      (fun i => ξ x i) W hgG hGs hW a b c
  have hPd : ∀ a : Fin n, partialDeriv a (fun y => g.twoFormSq h y) x = 4 * W a := by
    intro a
    rw [htr, g.partialDeriv_trace_eq_covDeriv hx hg hQd a]
    simp only [hQ]
    exact kyAlg_ccky_trace (fun i j => g.val x i j) (fun i j => g.inv x i j)
      (fun i j => h x i j) (fun i => ξ x i) W hgG hGs hanti hW a
  have hT : ∀ i j : Fin n,
      DifferentiableAt ℝ (fun y => 1 / 2 * g.twoFormSq h y * g.val y i j) x :=
    fun i j => (hP.const_mul _).fun_mul (g.differentiableAt_val hx le_rfl hg i j)
  have hK : ∀ a b c : Fin n, g.covDerivTensor02 (g.cckyKillingTensor h) a b c x =
      (g.val x a b * W c - ξ x b * h x c a + g.val x a c * W b - ξ x c * h x b a) -
        2 * W a * g.val x b c := by
    intro a b c
    have hdef : g.cckyKillingTensor h =
        fun y i j => g.kySquare h y i j - 1 / 2 * g.twoFormSq h y * g.val y i j := rfl
    rw [hdef, g.covDerivTensor02_sub hQd hT a b c,
      g.covDerivTensor02_smul_metric (f := fun y => 1 / 2 * g.twoFormSq h y) hx hg
        (hP.const_mul _) a b c,
      partialDeriv_const_mul a _ hP, hPd, hQ]
    ring
  intro a b c
  rw [hK, hK, hK]
  have s := g.symm_apply hx
  linear_combination (-W c) * s a b + (-W a) * s b c + W b * s a c - ξ x b * hanti c a -
    ξ x c * hanti b a - ξ x a * hanti c b

/-! ### Killing–Yano forms along geodesics -/

/-- If a 2-form is antisymmetric on the (open) chart domain, so is its covariant derivative in the
last two indices: `∇_l f_{ab} = -∇_l f_{ba}` at `x ∈ g.domain`. -/
theorem covDerivTensor02_antisymm_of_isAntisymmOn {f : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {x : Fin n → ℝ} (hx : x ∈ g.domain) (hanti : IsAntisymmOn f g.domain) (l a b : Fin n) :
    g.covDerivTensor02 f l a b x = -g.covDerivTensor02 f l b a x := by
  unfold covDerivTensor02
  have hp : partialDeriv l (fun y => f y a b) x = -partialDeriv l (fun y => f y b a) x := by
    rw [partialDeriv_congr_on l g.isOpen_domain hx (fun y hy => hanti y hy a b),
      partialDeriv_neg]
  have h1 : ∑ ρ : Fin n, g.christoffel ρ l a x * f x ρ b =
      -∑ ρ : Fin n, g.christoffel ρ l a x * f x b ρ := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ρ _ => by rw [hanti x hx ρ b]; ring
  have h2 : ∑ ρ : Fin n, g.christoffel ρ l b x * f x a ρ =
      -∑ ρ : Fin n, g.christoffel ρ l b x * f x ρ a := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ρ _ => by rw [hanti x hx a ρ]; ring
  rw [hp, h1, h2]
  ring

/-- For an antisymmetric Killing–Yano form, `∇f` is totally antisymmetric; in particular
`∇_c f_{ab} = -∇_b f_{ac}`. -/
theorem IsKillingYanoAt.covDerivTensor02_swap13 {f : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {x : Fin n → ℝ} (hx : x ∈ g.domain) (hanti : IsAntisymmOn f g.domain)
    (hKY : g.IsKillingYanoAt f x) (c a b : Fin n) :
    g.covDerivTensor02 f c a b x = -g.covDerivTensor02 f b a c x := by
  have h1 := hKY c a b
  have h2 := hKY a b c
  have h3 := g.covDerivTensor02_antisymm_of_isAntisymmOn hx hanti a c b
  linarith

/-- **Killing–Yano forms are parallel-transported along geodesics.** If `f` is an antisymmetric
(on `g.domain`) Killing–Yano 2-form at `γ s ∈ g.domain`, differentiable there, and `γ` is a
geodesic that is `C^2` at `s`, then the covector `w_a = f_{ab} γ'^b` satisfies the
parallel-transport equation `d w_a / ds = Γ^c_{μa} γ'^μ w_c`. -/
theorem IsKillingYanoAt.hasDerivAt_contract_curveVel {f : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {γ : ℝ → Fin n → ℝ} {s : ℝ} (hx : γ s ∈ g.domain) (hanti : IsAntisymmOn f g.domain)
    (hf : ∀ i j : Fin n, DifferentiableAt ℝ (fun y => f y i j) (γ s))
    (hγ : ∀ μ : Fin n, ContDiffAt ℝ 2 (fun t => γ t μ) s)
    (hgeo : g.IsGeodesicAt γ s) (hKY : g.IsKillingYanoAt f (γ s)) (a : Fin n) :
    HasDerivAt (fun t => ∑ b : Fin n, f (γ t) a b * curveVel γ b t)
      (∑ μ : Fin n, ∑ c : Fin n, g.christoffel c μ a (γ s) * curveVel γ μ s *
        ∑ b : Fin n, f (γ s) c b * curveVel γ b s) s := by
  have hγd : ∀ μ : Fin n, DifferentiableAt ℝ (fun t => γ t μ) s :=
    fun μ => (hγ μ).differentiableAt (by norm_num)
  have hacc : ∀ ρ : Fin n, curveAcc γ ρ s =
      -∑ μ : Fin n, ∑ ν : Fin n, g.christoffel ρ μ ν (γ s) * curveVel γ μ s * curveVel γ ν s :=
    fun ρ => by linarith [hgeo ρ]
  have hterm : ∀ b : Fin n, HasDerivAt (fun t => f (γ t) a b * curveVel γ b t)
      ((∑ lam : Fin n, partialDeriv lam (fun y => f y a b) (γ s) * curveVel γ lam s) *
          curveVel γ b s + f (γ s) a b * curveAcc γ b s) s :=
    fun b => (hasDerivAt_comp_curve' (hf a b) hγd).fun_mul (hasDerivAt_curveVel' (hγ b))
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun b _ => hterm b
  have hpd : ∀ l b : Fin n, partialDeriv l (fun y => f y a b) (γ s) =
      g.covDerivTensor02 f l a b (γ s) + ∑ ρ : Fin n, g.christoffel ρ l a (γ s) * f (γ s) ρ b +
        ∑ ρ : Fin n, g.christoffel ρ l b (γ s) * f (γ s) a ρ := by
    intro l b
    unfold covDerivTensor02
    ring
  convert hsum using 1
  simp only [hpd, hacc]
  exact (kyAlg_parallel (fun l b => g.covDerivTensor02 f l a b (γ s)) (fun i j => f (γ s) i j)
    (fun r m k => g.christoffel r m k (γ s)) (fun μ => curveVel γ μ s) a
    (fun l b => hKY.covDerivTensor02_swap13 g hx hanti l a b)).symm

/-! ### Symmetrised products of Killing vectors -/

/-- Index lowering of a vector field: `(V♭)_a = g_{ab} V^b`. -/
noncomputable def lowerVecField (V : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) (a : Fin n) : ℝ :=
  ∑ b : Fin n, g.val y a b * V y b

/-- `∇` commutes with lowering: `∇_c (V♭)_a = g_{aα} ∇_c V^α` (for `C^1` `g` and differentiable
`V` at `x ∈ g.domain`). -/
theorem covDerivCovector_lowerVecField {V : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hV : ∀ i : Fin n, DifferentiableAt ℝ (fun y => V y i) x) (c a : Fin n) :
    g.covDerivCovector (g.lowerVecField V) c a x =
      ∑ α : Fin n, g.val x a α * g.covDerivVector V c α x := by
  have hgd : ∀ p q : Fin n, DifferentiableAt ℝ (fun y => g.val y p q) x :=
    g.differentiableAt_val hx le_rfl hg
  have hpd : partialDeriv c (fun y => g.lowerVecField V y a) x =
      ∑ b : Fin n, (partialDeriv c (fun y => g.val y a b) x * V x b +
        g.val x a b * partialDeriv c (fun y => V y b) x) := by
    unfold lowerVecField
    rw [partialDeriv_sum Finset.univ c (fun b _ => (hgd a b).fun_mul (hV b))]
    exact Finset.sum_congr rfl fun b _ => partialDeriv_mul c (hgd a b) (hV b)
  unfold covDerivCovector covDerivVector
  rw [hpd]
  simp only [g.partialDeriv_val_eq_christoffel hx]
  unfold lowerVecField
  have e1 : ∑ b : Fin n, ∑ ρ : Fin n, g.christoffel ρ c a x * g.val x ρ b * V x b =
      ∑ σ : Fin n, g.christoffel σ c a x * ∑ b : Fin n, g.val x σ b * V x b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  have e2 : ∑ b : Fin n, ∑ ρ : Fin n, g.christoffel ρ c b x * g.val x a ρ * V x b =
      ∑ α : Fin n, g.val x a α * ∑ σ : Fin n, g.christoffel α c σ x * V x σ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => by ring
  have hsplit : ∑ b : Fin n,
      ((∑ ρ : Fin n, g.christoffel ρ c a x * g.val x ρ b +
          ∑ ρ : Fin n, g.christoffel ρ c b x * g.val x a ρ) * V x b +
        g.val x a b * partialDeriv c (fun y => V y b) x) =
      ∑ b : Fin n, ∑ ρ : Fin n, g.christoffel ρ c a x * g.val x ρ b * V x b +
        ∑ b : Fin n, ∑ ρ : Fin n, g.christoffel ρ c b x * g.val x a ρ * V x b +
        ∑ b : Fin n, g.val x a b * partialDeriv c (fun y => V y b) x := by
    simp only [add_mul, Finset.sum_mul, Finset.sum_add_distrib]
  have hR : ∑ α : Fin n, g.val x a α *
      (partialDeriv c (fun y => V y α) x + ∑ σ : Fin n, g.christoffel α c σ x * V x σ) =
      ∑ α : Fin n, g.val x a α * partialDeriv c (fun y => V y α) x +
        ∑ α : Fin n, g.val x a α * ∑ σ : Fin n, g.christoffel α c σ x * V x σ := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hsplit, hR, e1, e2]
  ring

/-- Leibniz rule for a tensor product of covectors: `∇_c (u_a v_b) = (∇_c u_a) v_b + u_a ∇_c v_b`. -/
theorem covDerivTensor02_mul_covector {u v : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hu : ∀ i : Fin n, DifferentiableAt ℝ (fun y => u y i) x)
    (hv : ∀ i : Fin n, DifferentiableAt ℝ (fun y => v y i) x) (c a b : Fin n) :
    g.covDerivTensor02 (fun y i j => u y i * v y j) c a b x =
      g.covDerivCovector u c a x * v x b + u x a * g.covDerivCovector v c b x := by
  unfold covDerivTensor02 covDerivCovector
  rw [partialDeriv_mul c (hu a) (hv b)]
  have e1 : ∑ ρ : Fin n, g.christoffel ρ c a x * (u x ρ * v x b) =
      (∑ ρ : Fin n, g.christoffel ρ c a x * u x ρ) * v x b := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ρ _ => by ring
  have e2 : ∑ ρ : Fin n, g.christoffel ρ c b x * (u x a * v x ρ) =
      u x a * ∑ ρ : Fin n, g.christoffel ρ c b x * v x ρ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ρ _ => by ring
  rw [e1, e2]
  ring

/-- Linearity of `∇` on `(0, 2)` tensors: `∇(S + T) = ∇S + ∇T` for differentiable `S, T`. -/
theorem covDerivTensor02_add {S T : (Fin n → ℝ) → Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (hS : ∀ i j : Fin n, DifferentiableAt ℝ (fun y => S y i j) x)
    (hT : ∀ i j : Fin n, DifferentiableAt ℝ (fun y => T y i j) x) (l a b : Fin n) :
    g.covDerivTensor02 (fun y i j => S y i j + T y i j) l a b x =
      g.covDerivTensor02 S l a b x + g.covDerivTensor02 T l a b x := by
  unfold covDerivTensor02
  rw [partialDeriv_add l (hS a b) (hT a b)]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-- **Symmetrised product of Killing vectors is a Killing tensor.** If `ξ, η` are Killing vectors
at `x ∈ g.domain` (differentiable there, `g` of class `C^1`), then
`K_{ab} = ξ_a η_b + η_a ξ_b` (indices lowered with `g`) satisfies the cyclic Killing equation at
`x`. -/
theorem IsKillingAt.isKillingTensorAt_symmProd {ξ η : (Fin n → ℝ) → Fin n → ℝ}
    {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hξd : ∀ i : Fin n, DifferentiableAt ℝ (fun y => ξ y i) x)
    (hηd : ∀ i : Fin n, DifferentiableAt ℝ (fun y => η y i) x)
    (hξ : g.IsKillingAt ξ x) (hη : g.IsKillingAt η x) :
    g.IsKillingTensorAt
      (fun y a b => g.lowerVecField ξ y a * g.lowerVecField η y b + g.lowerVecField η y a * g.lowerVecField ξ y b)
      x := by
  have hgd : ∀ p q : Fin n, DifferentiableAt ℝ (fun y => g.val y p q) x :=
    g.differentiableAt_val hx le_rfl hg
  have hU : ∀ i : Fin n, DifferentiableAt ℝ (fun y => g.lowerVecField ξ y i) x := fun i => by
    unfold lowerVecField
    exact DifferentiableAt.fun_sum fun b _ => (hgd i b).fun_mul (hξd b)
  have hV : ∀ i : Fin n, DifferentiableAt ℝ (fun y => g.lowerVecField η y i) x := fun i => by
    unfold lowerVecField
    exact DifferentiableAt.fun_sum fun b _ => (hgd i b).fun_mul (hηd b)
  have hA : ∀ c a : Fin n, g.covDerivCovector (g.lowerVecField ξ) c a x =
      -g.covDerivCovector (g.lowerVecField ξ) a c x := by
    intro c a
    have h := hξ c a
    rw [g.covDerivCovector_lowerVecField hx hg hξd c a, g.covDerivCovector_lowerVecField hx hg hξd a c]
    linarith
  have hB : ∀ c a : Fin n, g.covDerivCovector (g.lowerVecField η) c a x =
      -g.covDerivCovector (g.lowerVecField η) a c x := by
    intro c a
    have h := hη c a
    rw [g.covDerivCovector_lowerVecField hx hg hηd c a, g.covDerivCovector_lowerVecField hx hg hηd a c]
    linarith
  have hK : ∀ c a b : Fin n, g.covDerivTensor02
      (fun y a b => g.lowerVecField ξ y a * g.lowerVecField η y b + g.lowerVecField η y a * g.lowerVecField ξ y b)
      c a b x =
      g.covDerivCovector (g.lowerVecField ξ) c a x * g.lowerVecField η x b +
        g.lowerVecField ξ x a * g.covDerivCovector (g.lowerVecField η) c b x +
        (g.covDerivCovector (g.lowerVecField η) c a x * g.lowerVecField ξ x b +
          g.lowerVecField η x a * g.covDerivCovector (g.lowerVecField ξ) c b x) := by
    intro c a b
    rw [g.covDerivTensor02_add (fun i j => (hU i).fun_mul (hV j))
      (fun i j => (hV i).fun_mul (hU j)),
      g.covDerivTensor02_mul_covector hU hV, g.covDerivTensor02_mul_covector hV hU]
  intro a b c
  rw [hK, hK, hK]
  linear_combination (g.lowerVecField η x c) * hA a b + (g.lowerVecField η x b) * hA c a +
    (g.lowerVecField η x a) * hA b c + (g.lowerVecField ξ x b) * hB c a + (g.lowerVecField ξ x c) * hB a b +
    (g.lowerVecField ξ x a) * hB b c

end MetricField

end PseudoRiemannian
