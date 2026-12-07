import PseudoRiemannian.Integral.ChernGaussBonnet.MyersSplit

/-!
# Theorem 3: Gaussian-normal Myers–Chern boundary density and Riemannian/Lorentzian corollaries

Part of the 4D Chern–Gauss–Bonnet formalization (`PseudoRiemannian.Integral.ChernGaussBonnet`).
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

namespace GaussianNormalMetric

variable {s : ℝ} (gn : GaussianNormalMetric 3 s)

/-- **Theorem 3a (Myers–Chern boundary density in Gaussian normal coordinates, general `s`)**:
for a `C^2` adapted orthonormal coframe `e` with `0 < (e.coframe x).det`, the Myers–Chern relative
transgression normal density equals:
`gn.myersTransgression e x = 8 * √|det h| * (det K + s * ∑ i j, Ĝ_{ij} K^{ij})`. -/
theorem myersTransgression_eq_myers {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (he : e.IsSmooth 2)
    (hpos : 0 < (e.coframe x).det) :
    gn.myersTransgression e x =
      8 * Real.sqrt |(gn.h x).det| *
        ((Matrix.of fun i j : Fin 3 => gn.extCurvMixed i j x).det +
          s * ∑ i : Fin 3, ∑ j : Fin 3,
            (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
              (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x)) := by
  have he1 : e.IsSmooth 1 := he.of_le (by norm_num)
  have hg2 : gn.toMetricField.IsSmooth 2 := e.metric_isSmooth he
  have hx_slice : Fin.tail x ∈ (gn.sliceMetric (x 0)).domain := gn.mem_sliceMetric_domain hx
  have hslice_smooth : (gn.sliceMetric (x 0)).IsSmooth 2 := gn.sliceMetric_isSmooth hg2 (x 0)
  let E : Matrix (Fin 3) (Fin 3) ℝ := gn.spatialCoframe e x
  let Km : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => gn.extCurvMixed i j x
  let EK : Matrix (Fin 3) (Fin 3) ℝ := E * Km
  have hEK : ∀ p i : Fin 3, EK p i = ∑ m : Fin 3, E p m * gn.extCurvMixed m i x :=
    fun p i => rfl
  let Rhat : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun a d j k =>
    ∑ b : Fin 3, gn.hInv x d b * (gn.sliceMetric (x 0)).riemann a b j k (Fin.tail x)
  -- Expand `myersTransgression` into intrinsic `\hat{R}` term and extrinsic `K^3` term
  have hstep :
      gn.myersTransgression e x =
      -2 * s * (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            leviCivita3 p q r * leviCivita3 i j k * EK p i *
              (∑ a : Fin 3, ∑ d : Fin 3, E q a * E r d * Rhat a d j k)) +
      (4 / 3 : ℝ) * (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            leviCivita3 p q r * leviCivita3 i j k * EK p i * EK q j * EK r k) := by
    unfold myersTransgression
    have hinner : ∀ p q r i : Fin 3,
        ∑ j : Fin 3, ∑ k : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k *
            (sigDiag 3 s p.succ * e.connForm 0 p.succ i.succ x) *
            ((sigDiag 3 s r.succ * e.curvForm q.succ r.succ j.succ k.succ x) -
             (4 / 3 : ℝ) * sigDiag 3 s 0 *
               (sigDiag 3 s 0 * e.connForm q.succ 0 j.succ x) *
               (sigDiag 3 s r.succ * e.connForm 0 r.succ k.succ x)) =
        (-s) * (∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 p q r * leviCivita3 i j k * EK p i *
          (∑ a : Fin 3, ∑ d : Fin 3, E q a * E r d * Rhat a d j k)) +
        (2 / 3 : ℝ) * (∑ j : Fin 3, ∑ k : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k * EK p i * EK q j * EK r k) := by
      intro p q r i
      have hterm : ∀ j k : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k *
            (sigDiag 3 s p.succ * e.connForm 0 p.succ i.succ x) *
            ((sigDiag 3 s r.succ * e.curvForm q.succ r.succ j.succ k.succ x) -
             (4 / 3 : ℝ) * sigDiag 3 s 0 *
               (sigDiag 3 s 0 * e.connForm q.succ 0 j.succ x) *
               (sigDiag 3 s r.succ * e.connForm 0 r.succ k.succ x)) =
          (-s) * (leviCivita3 p q r * leviCivita3 i j k * EK p i *
            (∑ a : Fin 3, ∑ d : Fin 3, E q a * E r d * Rhat a d j k)) +
          (-s * s) * (leviCivita3 p q r * leviCivita3 i j k * EK p i * (EK q k * EK r j)) +
          ((1 / 3 : ℝ) * (-s * s)) *
            (leviCivita3 p q r * leviCivita3 i j k * EK p i * (EK q j * EK r k)) := by
        intro j k
        have hw1 : sigDiag 3 s p.succ * e.connForm 0 p.succ i.succ x = -s * EK p i :=
          gn.adapted_connUp_0_succ_succ had hx p i
        have hw2 : sigDiag 3 s 0 * e.connForm q.succ 0 j.succ x = s * EK q j :=
          gn.adapted_connUp_succ_0_succ had hx he1 q j
        have hw3 : sigDiag 3 s r.succ * e.connForm 0 r.succ k.succ x = -s * EK r k :=
          gn.adapted_connUp_0_succ_succ had hx r k
        have hΩ : sigDiag 3 s r.succ * e.curvForm q.succ r.succ j.succ k.succ x =
            (∑ a : Fin 3, ∑ d : Fin 3, E q a * E r d * Rhat a d j k) +
            s * (EK q k * EK r j - EK q j * EK r k) := by
          rw [gn.adapted_curvForm_succ_succ had hx he q r j k]
          refine congrArg (· + s * (EK q k * EK r j - EK q j * EK r k)) ?_
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          dsimp only [Rhat, E, spatialCoframe]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        rw [hw1, hw2, hw3, hΩ]
        simp only [sigDiag, Fin.cases_zero]
        have hs2 : s * s = 1 := gn.s_mul_s
        calc
          leviCivita3 p q r * leviCivita3 i j k * (-s * EK p i) *
              (((∑ a : Fin 3, ∑ d : Fin 3, E q a * E r d * Rhat a d j k) +
                s * (EK q k * EK r j - EK q j * EK r k)) -
                (4 / 3 : ℝ) * s * (s * EK q j) * (-s * EK r k))
            = (-s) * (leviCivita3 p q r * leviCivita3 i j k * EK p i *
                (∑ a : Fin 3, ∑ d : Fin 3, E q a * E r d * Rhat a d j k)) +
              (-s * s) * (leviCivita3 p q r * leviCivita3 i j k * EK p i * (EK q k * EK r j)) +
              (s * s - (4 / 3 : ℝ) * (s * s) * (s * s)) *
                (leviCivita3 p q r * leviCivita3 i j k * EK p i * (EK q j * EK r k)) := by ring
          _ = _ := by
                have hnss : -s * s = -1 := by linarith [hs2]
                rw [hs2, hnss]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hswap :
          ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 p q r * leviCivita3 i j k * EK p i * (EK q k * EK r j) =
          - ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 p q r * leviCivita3 i j k * EK p i * (EK q j * EK r k) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [leviCivita3_swap12 i j k]; ring
      have hneg_ss : -s * s = -1 := by linarith [gn.s_mul_s]
      rw [hswap, hneg_ss]
      have hassoc :
          ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 p q r * leviCivita3 i j k * EK p i * (EK q j * EK r k) =
          ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 p q r * leviCivita3 i j k * EK p i * EK q j * EK r k :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hassoc]; ring
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  -- Term 2 (extrinsic `K^3` term): equals `8 * E.det * Km.det`
  have hK3 :
      (4 / 3 : ℝ) * (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k * EK p i * EK q j * EK r k) =
      8 * E.det * Km.det := by
    have hinner : ∀ p q r : Fin 3,
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k * EK p i * EK q j * EK r k =
        leviCivita3 p q r * leviCivita3 p q r * EK.det := by
      intro p q r
      rw [mul_assoc, ← sum_leviCivita3_matrix_mul EK p q r]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hinner, ← Finset.sum_mul, sum_leviCivita3_sq]
    dsimp only [EK]
    rw [Matrix.det_mul]; ring
  -- Term 1 (intrinsic `\hat{R}` term): equals `8 * s * E.det * ∑ i j, Ĝ_{ij} K^{ij}`
  have hIntr :
      -2 * s * (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          leviCivita3 p q r * leviCivita3 i j k * EK p i *
            (∑ a : Fin 3, ∑ d : Fin 3, E q a * E r d * Rhat a d j k)) =
      8 * s * E.det * ∑ i : Fin 3, ∑ j : Fin 3,
        (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
          (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x) := by
    -- Contract `p, q, r` with `E` via `sum_leviCivita3_matrix_mul Eᵀ`
    have hpullE :
        ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            leviCivita3 p q r * leviCivita3 i j k * EK p i *
              (∑ a : Fin 3, ∑ d : Fin 3, E q a * E r d * Rhat a d j k) =
        E.det * ∑ m : Fin 3, ∑ a : Fin 3, ∑ d : Fin 3,
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            leviCivita3 m a d * leviCivita3 i j k * gn.extCurvMixed m i x * Rhat a d j k := by
      -- Move `m, a, d, i, j, k` outside `p, q, r`
      have h1 :
          ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              leviCivita3 p q r * leviCivita3 i j k * EK p i *
                (∑ a : Fin 3, ∑ d : Fin 3, E q a * E r d * Rhat a d j k) =
          ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
            ∑ m : Fin 3, ∑ a : Fin 3, ∑ d : Fin 3,
              (leviCivita3 p q r * Eᵀ m p * Eᵀ a q * Eᵀ d r) *
                (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
                  leviCivita3 i j k * gn.extCurvMixed m i x * Rhat a d j k) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun r _ => ?_
        have hstep1 : ∀ i j k : Fin 3,
            leviCivita3 p q r * leviCivita3 i j k * EK p i *
              (∑ a : Fin 3, ∑ d : Fin 3, E q a * E r d * Rhat a d j k) =
            ∑ m : Fin 3, ∑ a : Fin 3, ∑ d : Fin 3,
              (leviCivita3 p q r * Eᵀ m p * Eᵀ a q * Eᵀ d r) *
                (leviCivita3 i j k * gn.extCurvMixed m i x * Rhat a d j k) := by
          intro i j k
          rw [hEK p i]
          have hm : leviCivita3 p q r * leviCivita3 i j k * (∑ m : Fin 3, E p m * gn.extCurvMixed m i x) =
              ∑ m : Fin 3, leviCivita3 p q r * leviCivita3 i j k * (E p m * gn.extCurvMixed m i x) :=
            Finset.mul_sum _ _ _
          rw [hm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by
            simp only [Matrix.transpose_apply]; ring
        simp_rw [hstep1]
        have hcomm33 : ∀ F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
            (∑ i, ∑ j, ∑ k, ∑ m, ∑ a, ∑ d, F i j k m a d) =
            ∑ m, ∑ a, ∑ d, ∑ i, ∑ j, ∑ k, F i j k m a d := by
          intro F
          have h31 : ∀ G : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
              (∑ i, ∑ j, ∑ k, ∑ x, G i j k x) = ∑ x, ∑ i, ∑ j, ∑ k, G i j k x := by
            intro G
            trans (∑ i, ∑ j, ∑ x, ∑ k, G i j k x)
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            trans (∑ i, ∑ x, ∑ j, ∑ k, G i j k x)
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            exact Finset.sum_comm
          rw [h31 (fun i j k m => ∑ a, ∑ d, F i j k m a d)]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [h31 (fun i j k a => ∑ d, F i j k m a d)]
          refine Finset.sum_congr rfl fun a _ => h31 (fun i j k d => F i j k m a d)
        rw [hcomm33]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
      rw [h1]
      have hcomm33' : ∀ F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
          (∑ p, ∑ q, ∑ r, ∑ m, ∑ a, ∑ d, F p q r m a d) =
          ∑ m, ∑ a, ∑ d, ∑ p, ∑ q, ∑ r, F p q r m a d := by
        intro F
        have h31 : ∀ G : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
            (∑ p, ∑ q, ∑ r, ∑ x, G p q r x) = ∑ x, ∑ p, ∑ q, ∑ r, G p q r x := by
          intro G
          trans (∑ p, ∑ q, ∑ x, ∑ r, G p q r x)
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          trans (∑ p, ∑ x, ∑ q, ∑ r, G p q r x)
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          exact Finset.sum_comm
        rw [h31 (fun p q r m => ∑ a, ∑ d, F p q r m a d)]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [h31 (fun p q r a => ∑ d, F p q r m a d)]
        refine Finset.sum_congr rfl fun a _ => h31 (fun p q r d => F p q r m a d)
      rw [hcomm33']
      simp_rw [← Finset.sum_mul, sum_leviCivita3_matrix_mul Eᵀ, Matrix.det_transpose]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [mul_comm (leviCivita3 m a d) E.det, mul_assoc]
      refine congrArg (E.det * ·) ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    -- Antisymmetry of `Rhat a d j k`
    have hRhat1 : ∀ a d j k : Fin 3, Rhat d a j k = -Rhat a d j k := by
      intro a d j k
      dsimp only [Rhat]
      have hinv_eq : ∀ u v : Fin 3, (gn.sliceMetric (x 0)).inv (Fin.tail x) u v = gn.hInv x u v := by
        intro u v; rw [gn.sliceMetric_inv_eq (x 0) (Fin.tail x), Fin.cons_self_tail]
      have hlow : ∀ u v : Fin 3,
          ∑ b : Fin 3, gn.hInv x v b * (gn.sliceMetric (x 0)).riemann u b j k (Fin.tail x) =
          ∑ b : Fin 3, ∑ l : Fin 3, gn.hInv x u l * gn.hInv x v b *
            (gn.sliceMetric (x 0)).riemannLower l b j k (Fin.tail x) := by
        intro u v
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← (gn.sliceMetric (x 0)).sum_inv_mul_riemannLower hx_slice u b j k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by rw [hinv_eq u l]; ring
      rw [hlow d a, hlow a d, Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [(gn.sliceMetric (x 0)).riemannLower_antisymm_first hx_slice hslice_smooth b l j k]; ring
    have hRhat2 : ∀ a d j k : Fin 3, Rhat a d k j = -Rhat a d j k := by
      intro a d j k
      dsimp only [Rhat]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [(gn.sliceMetric (x 0)).riemann_antisymm_last a b j k (Fin.tail x)]; ring
    -- Contractions of `Rhat` to slice Ricci and scalar curvature
    have hRhat_ricci : ∀ i a : Fin 3,
        ∑ d : Fin 3, Rhat i d a d =
        ∑ l : Fin 3, gn.hInv x i l * (gn.sliceMetric (x 0)).ricci l a (Fin.tail x) := by
      intro i a
      dsimp only [Rhat]
      have hinv_eq : ∀ u v : Fin 3, (gn.sliceMetric (x 0)).inv (Fin.tail x) u v = gn.hInv x u v := by
        intro u v; rw [gn.sliceMetric_inv_eq (x 0) (Fin.tail x), Fin.cons_self_tail]
      have hstep : ∀ d b : Fin 3,
          gn.hInv x d b * (gn.sliceMetric (x 0)).riemann i b a d (Fin.tail x) =
          ∑ l : Fin 3, gn.hInv x i l *
            (gn.hInv x d b * (gn.sliceMetric (x 0)).riemannLower d a b l (Fin.tail x)) := by
        intro d b
        rw [← (gn.sliceMetric (x 0)).sum_inv_mul_riemannLower hx_slice i b a d, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hinv_eq i l]
        have hsym : (gn.sliceMetric (x 0)).riemannLower l b a d (Fin.tail x) =
            (gn.sliceMetric (x 0)).riemannLower d a b l (Fin.tail x) := by
          rw [(gn.sliceMetric (x 0)).riemannLower_antisymm_last l b a d (Fin.tail x),
              (gn.sliceMetric (x 0)).riemannLower_pair_symm hx_slice hslice_smooth l b d a,
              (gn.sliceMetric (x 0)).riemannLower_antisymm_last d a l b (Fin.tail x)]
          ring
        rw [hsym]; ring
      simp_rw [hstep]
      trans (∑ d : Fin 3, ∑ l : Fin 3, ∑ b : Fin 3,
          gn.hInv x i l * (gn.hInv x d b * (gn.sliceMetric (x 0)).riemannLower d a b l (Fin.tail x)))
      · exact Finset.sum_congr rfl fun d _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [(gn.sliceMetric (x 0)).ricci_symm hx_slice hslice_smooth l a]
      unfold MetricField.ricci
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum]
      refine congrArg (gn.hInv x i l * ·) ?_
      rw [← (gn.sliceMetric (x 0)).sum_inv_mul_riemannLower hx_slice b a b l]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hinv_eq b d, gn.hInv_symm_apply hx b d]
    have hRhat_scalar :
        ∑ a : Fin 3, ∑ d : Fin 3, Rhat a d a d =
        (gn.sliceMetric (x 0)).scalarCurvature (Fin.tail x) := by
      simp_rw [hRhat_ricci]
      unfold MetricField.scalarCurvature
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      rw [gn.sliceMetric_inv_eq (x 0) (Fin.tail x), Fin.cons_self_tail,
          (gn.sliceMetric (x 0)).ricci_symm hx_slice hslice_smooth i l]
    rw [hpullE, sum_leviCivita3_double_contract (fun m i => gn.extCurvMixed m i x) Rhat hRhat1 hRhat2]
    simp_rw [hRhat_scalar]
    have hRicTerm :
        ∑ a : Fin 3, ∑ i : Fin 3, ∑ d : Fin 3, gn.extCurvMixed a i x * Rhat i d a d =
        ∑ a : Fin 3, ∑ l : Fin 3, (gn.sliceMetric (x 0)).ricci l a (Fin.tail x) *
          (∑ i : Fin 3, gn.hInv x l i * gn.extCurvMixed a i x) := by
      have h1 : ∀ a i : Fin 3,
          ∑ d : Fin 3, gn.extCurvMixed a i x * Rhat i d a d =
          ∑ l : Fin 3, gn.extCurvMixed a i x * gn.hInv x i l *
            (gn.sliceMetric (x 0)).ricci l a (Fin.tail x) := by
        intro a i
        rw [← Finset.mul_sum, hRhat_ricci i a, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      simp_rw [h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [gn.hInv_symm_apply hx i l]; ring
    rw [hRicTerm]
    have hEin :
        ∑ i : Fin 3, ∑ j : Fin 3,
          (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
            (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x) =
        (∑ j : Fin 3, ∑ i : Fin 3, (gn.sliceMetric (x 0)).ricci i j (Fin.tail x) *
          (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x)) -
        (1 / 2 : ℝ) * (∑ a : Fin 3, gn.extCurvMixed a a x) *
          (gn.sliceMetric (x 0)).scalarCurvature (Fin.tail x) := by
      unfold MetricField.einstein
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      refine congrArg₂ (· - ·) Finset.sum_comm ?_
      have htr :
          ∑ i : Fin 3, ∑ j : Fin 3,
            (1 / 2 : ℝ) * (gn.sliceMetric (x 0)).scalarCurvature (Fin.tail x) *
              (gn.sliceMetric (x 0)).val (Fin.tail x) i j *
              (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x) =
          (1 / 2 : ℝ) * (gn.sliceMetric (x 0)).scalarCurvature (Fin.tail x) *
            ∑ j : Fin 3, ∑ k : Fin 3,
              (∑ i : Fin 3, gn.h x j i * gn.hInv x i k) * gn.extCurvMixed j k x := by
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        have hstep : ∀ i : Fin 3,
            (1 / 2 : ℝ) * (gn.sliceMetric (x 0)).scalarCurvature (Fin.tail x) *
              (gn.sliceMetric (x 0)).val (Fin.tail x) i j *
              (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x) =
            ∑ k : Fin 3, (1 / 2 : ℝ) * (gn.sliceMetric (x 0)).scalarCurvature (Fin.tail x) *
              ((gn.h x j i * gn.hInv x i k) * gn.extCurvMixed j k x) := by
          intro i
          have hval : (gn.sliceMetric (x 0)).val (Fin.tail x) i j = gn.h x j i := by
            change gn.h (Fin.cons (x 0) (Fin.tail x)) i j = gn.h x j i
            rw [Fin.cons_self_tail, gn.h_symm_apply hx i j]
          rw [hval, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
      rw [htr]
      simp_rw [gn.sum_h_mul_hInv hx]
      have hdiag : ∑ j : Fin 3, ∑ k : Fin 3,
          (if j = k then (1 : ℝ) else 0) * gn.extCurvMixed j k x =
          ∑ a : Fin 3, gn.extCurvMixed a a x := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j (fun k _ hk => by simp [Ne.symm hk])
          (fun h => absurd (Finset.mem_univ j) h)]
        simp
      rw [hdiag]; ring
    rw [hEin]; ring
  rw [hstep, hK3, hIntr]
  have hdet : E.det = Real.sqrt |(gn.h x).det| := by
    rw [← gn.adapted_det_eq_spatial_det had hx, gn.adapted_det_eq_sqrt_h hx hpos]
  rw [hdet]; ring

/-- **Theorem 3b (Normal-signed Myers–Chern boundary density, general `s`)**:
multiplying `gn.myersTransgression e x` by `s` (`g_{00} = s`) yields
`8 * √|det h| * (s * det K + ∑ i j, Ĝ_{ij} K^{ij})`. -/
theorem s_mul_myersTransgression_eq_myers {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (he : e.IsSmooth 2)
    (hpos : 0 < (e.coframe x).det) :
    s * gn.myersTransgression e x =
      8 * Real.sqrt |(gn.h x).det| *
        (s * (Matrix.of fun i j : Fin 3 => gn.extCurvMixed i j x).det +
          ∑ i : Fin 3, ∑ j : Fin 3,
            (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
              (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x)) := by
  rw [gn.myersTransgression_eq_myers had hx he hpos]
  have hs2 : s * s = 1 := gn.s_mul_s
  calc
    s * (8 * Real.sqrt |(gn.h x).det| *
      ((Matrix.of fun i j : Fin 3 => gn.extCurvMixed i j x).det +
        s * ∑ i : Fin 3, ∑ j : Fin 3,
          (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
            (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x)))
      = 8 * Real.sqrt |(gn.h x).det| *
          (s * (Matrix.of fun i j : Fin 3 => gn.extCurvMixed i j x).det +
            (s * s) * ∑ i : Fin 3, ∑ j : Fin 3,
              (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
                (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x)) := by ring
    _ = _ := by rw [hs2, one_mul]

/-- **Theorem 3 (Gaussian-normal Chern transgression boundary term, general `s`)**:
for a `C^2` adapted orthonormal coframe `e` with `0 < (e.coframe x).det`, the normal component
`e.chernTransgression x 0` equals the Myers–Chern boundary density
`8 * √|det h| * (det K + s * ∑ i j, Ĝ_{ij} K^{ij})` plus the spatial divergence
`∑ j, ∂_{j+1} (gn.myersSpatialFlux e · j) x`. -/
theorem chernTransgression_zero_eq_myers {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (he : e.IsSmooth 2)
    (hpos : 0 < (e.coframe x).det) :
    e.chernTransgression x 0 =
      8 * Real.sqrt |(gn.h x).det| *
        ((Matrix.of fun i j : Fin 3 => gn.extCurvMixed i j x).det +
          s * ∑ i : Fin 3, ∑ j : Fin 3,
            (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
              (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x)) +
        ∑ j : Fin 3, partialDeriv j.succ (fun y => gn.myersSpatialFlux e y j) x := by
  rw [gn.chernTransgression_zero_eq_myersTransgression_add_div e hx he,
      gn.myersTransgression_eq_myers had hx he hpos]

/-- **Riemannian (`s = +1`) Myers–Chern boundary density**:
`gn.myersTransgression e x = 8 * √|det h| * (det K + ∑ i j, Ĝ_{ij} K^{ij})`.
On the unit 3-sphere `S^3 = ∂B^4` (`K = I`, `Ĝ = -h`, `Ĝ_{ij} K^{ij} = -3`), this evaluates to
`8 * (1 - 3) = -16`, integrating over `S^3` (volume `2π²`) to `-32π² = -32π² χ(B^4)`. -/
theorem myersTransgression_eq_myers_riemannian (gn : GaussianNormalMetric 3 1)
    {e : OrthonormalCoframe 3 gn.toMetricField 1} (had : gn.IsAdaptedCoframe e)
    {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (he : e.IsSmooth 2) (hpos : 0 < (e.coframe x).det) :
    gn.myersTransgression e x =
      8 * Real.sqrt |(gn.h x).det| *
        ((Matrix.of fun i j : Fin 3 => gn.extCurvMixed i j x).det +
          ∑ i : Fin 3, ∑ j : Fin 3,
            (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
              (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x)) := by
  simpa using gn.myersTransgression_eq_myers had hx he hpos

/-- **Lorentzian (`s = -1`) Myers–Chern boundary density**:
`gn.myersTransgression e x = 8 * √|det h| * (det K - ∑ i j, Ĝ_{ij} K^{ij})`
(equivalently `-gn.myersTransgression e x = -8 * √|det h| * (det K - ∑ i j, Ĝ_{ij} K^{ij})`). -/
theorem myersTransgression_eq_myers_lorentzian (gn : GaussianNormalMetric 3 (-1))
    {e : OrthonormalCoframe 3 gn.toMetricField (-1)} (had : gn.IsAdaptedCoframe e)
    {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (he : e.IsSmooth 2) (hpos : 0 < (e.coframe x).det) :
    gn.myersTransgression e x =
      8 * Real.sqrt |(gn.h x).det| *
        ((Matrix.of fun i j : Fin 3 => gn.extCurvMixed i j x).det -
          ∑ i : Fin 3, ∑ j : Fin 3,
            (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
              (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x)) := by
  rw [gn.myersTransgression_eq_myers had hx he hpos]; ring

/-- **Riemannian (`s = +1`) normal Chern transgression identity**:
`e.chernTransgression x 0 = 8 * √|det h| * (det K + ∑ i j, Ĝ_{ij} K^{ij}) + div_spatial(F)`. -/
theorem chernTransgression_zero_eq_myers_riemannian (gn : GaussianNormalMetric 3 1)
    {e : OrthonormalCoframe 3 gn.toMetricField 1} (had : gn.IsAdaptedCoframe e)
    {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (he : e.IsSmooth 2) (hpos : 0 < (e.coframe x).det) :
    e.chernTransgression x 0 =
      8 * Real.sqrt |(gn.h x).det| *
        ((Matrix.of fun i j : Fin 3 => gn.extCurvMixed i j x).det +
          ∑ i : Fin 3, ∑ j : Fin 3,
            (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
              (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x)) +
        ∑ j : Fin 3, partialDeriv j.succ (fun y => gn.myersSpatialFlux e y j) x := by
  simpa using gn.chernTransgression_zero_eq_myers had hx he hpos

/-- **Lorentzian (`s = -1`) normal Chern transgression identity**:
`e.chernTransgression x 0 = 8 * √|det h| * (det K - ∑ i j, Ĝ_{ij} K^{ij}) + div_spatial(F)`. -/
theorem chernTransgression_zero_eq_myers_lorentzian (gn : GaussianNormalMetric 3 (-1))
    {e : OrthonormalCoframe 3 gn.toMetricField (-1)} (had : gn.IsAdaptedCoframe e)
    {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (he : e.IsSmooth 2) (hpos : 0 < (e.coframe x).det) :
    e.chernTransgression x 0 =
      8 * Real.sqrt |(gn.h x).det| *
        ((Matrix.of fun i j : Fin 3 => gn.extCurvMixed i j x).det -
          ∑ i : Fin 3, ∑ j : Fin 3,
            (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
              (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x)) +
        ∑ j : Fin 3, partialDeriv j.succ (fun y => gn.myersSpatialFlux e y j) x := by
  rw [gn.chernTransgression_zero_eq_myers had hx he hpos]; ring

end GaussianNormalMetric

end PseudoRiemannian
