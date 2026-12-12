import PseudoRiemannian.Solutions.KerrInvariants
import PseudoRiemannian.Integral.ChernGaussBonnet.LeviCivita4
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Orientation and a cancellation path for the Kerr invariants

We check the component rule for the left dual against the permutation-sign
definition of the Levi-Civita symbol. The chart admits an explicit approach to
the ring on which the Kretschmann scalar vanishes identically near the limit.
-/

namespace PseudoRiemannian

open Filter
open scoped Matrix Topology

private theorem sum_symmetric_pairs (f : Fin 4 → Fin 4 → ℝ)
    (hs : ∀ i j, f i j = f j i) (hz : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) / 2 =
      f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3 := by
  simp only [Fin.sum_univ_four, hz, hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2]
  ring

private theorem eps_cross (p q i : Fin 4) :
    leviCivita4 p q p i = 0 ∧ leviCivita4 p q i p = 0 ∧
    leviCivita4 p q q i = 0 ∧ leviCivita4 p q i q = 0 := by
  have h₁ := leviCivita4_swap02 p q p i
  have h₂ := leviCivita4_swap12 p q q i
  rw [leviCivita4_swap23 p q p i, leviCivita4_swap23 p q q i]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

variable (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
  (hR : ∀ p q c d, R p q c d = -R q p c d)

include hR in
/-- For an alternating first index pair, the complementary-pair rule is exactly
the epsilon contraction with the last two indices of ε raised using η. -/
theorem lorentzLeftDual_eq_leviCivita4 (p q c d : Fin 4) :
    lorentzLeftDual R p q c d =
      (∑ i : Fin 4, ∑ j : Fin 4, leviCivita4 p q i j *
        sigDiag 3 (-1) i * sigDiag 3 (-1) j * R i j c d) / 2 := by
  rw [sum_symmetric_pairs (fun i j => leviCivita4 p q i j *
    sigDiag 3 (-1) i * sigDiag 3 (-1) j * R i j c d)]
  · have ha (i j k : Fin 4) : leviCivita4 i i j k = 0 := by
      linarith [leviCivita4_swap01 i i j k]
    have hb (i j k : Fin 4) := (eps_cross i j k).1
    have hc (i j k : Fin 4) := (eps_cross i j k).2.1
    have hd (i j k : Fin 4) := (eps_cross i j k).2.2.1
    have he (i j k : Fin 4) := (eps_cross i j k).2.2.2
    have h02 : leviCivita4 0 2 1 3 = -1 := by rw [leviCivita4_swap12, leviCivita4_0123]
    have h03 : leviCivita4 0 3 1 2 = 1 := by
      rw [leviCivita4_swap12, leviCivita4_swap23, leviCivita4_0123, neg_neg]
    have h12 := leviCivita4_swap_pairs 0 3 1 2
    have h13 := leviCivita4_swap_pairs 0 2 1 3
    have h23 := leviCivita4_swap_pairs 0 1 2 3
    have hs0 : sigDiag 3 (-1) 0 = -1 := rfl
    have hs1 : sigDiag 3 (-1) 1 = 1 := rfl
    have hs2 : sigDiag 3 (-1) 2 = 1 := rfl
    have hs3 : sigDiag 3 (-1) 3 = 1 := rfl
    fin_cases p <;> fin_cases q <;>
      simp [lorentzLeftDual, ha, hb, hc, hd, he, hs0, hs1, hs2, hs3,
        h02, h03, h12, h13, h23, leviCivita4_swap01 0 1,
        leviCivita4_swap01 0 2, leviCivita4_swap01 0 3,
        leviCivita4_swap01 1 2, leviCivita4_swap01 1 3, leviCivita4_swap01 2 3]
  · intro i j
    rw [leviCivita4_swap23 p q i j, hR j i c d]
    ring
  · intro i
    have h : R i i c d = 0 := by linarith [hR i i c d]
    simp [h]

include hR in
/-- The Lorentzian Hodge star squares to minus the identity on two-forms. -/
theorem lorentzLeftDual_twice (p q c d : Fin 4) :
    lorentzLeftDual (lorentzLeftDual R) p q c d = -R p q c d := by
  have hz (i : Fin 4) : R i i c d = 0 := by linarith [hR i i c d]
  fin_cases p <;> fin_cases q <;>
    simp [lorentzLeftDual, hz, hR 1 0, hR 2 0, hR 3 0, hR 2 1, hR 3 1, hR 3 2]

/-- For unit spin, r = cos θ. This path lies on the cancellation locus. -/
noncomputable def kerrCancellationPath (r : ℝ) : Fin 4 → ℝ :=
  ![0, r, Real.arccos r, 0]

/-- Explicit nonvacuity check. Along a path in the inner region of a subextremal
Kerr metric, K is eventually zero while the squared dual contraction diverges. -/
theorem kerr_cancellation_path :
    (∀ᶠ r in 𝓝[>] (0 : ℝ), kerrCancellationPath r ∈ kerrDomain (9/8) 1 ∧
      (kerrMetric (9/8) 1).kretschmann (kerrCancellationPath r) = 0) ∧
    Tendsto (fun r => kerrPontryagin (9/8) 1 (kerrCancellationPath r) ^ 2)
      (𝓝[>] (0 : ℝ)) atTop := by
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < 1/4 :=
    (eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))))
  have hz : ∀ᶠ r in 𝓝[>] (0 : ℝ), kerrCancellationPath r ∈ kerrDomain (9/8) 1 ∧
      (kerrMetric (9/8) 1).kretschmann (kerrCancellationPath r) = 0 := by
    filter_upwards [hsmall] with r hr
    have hc := Real.cos_arccos (x := r) (by linarith [hr.1]) (by linarith [hr.2])
    have hx : kerrCancellationPath r ∈ kerrDomain (9/8) 1 := by
      change 0 < kerrSigma 1 r (Real.arccos r) ∧ 0 < kerrDelta (9/8) 1 r ∧
        Real.sin (Real.arccos r) ≠ 0
      refine ⟨?_, ?_, ?_⟩
      · unfold kerrSigma
        rw [hc]
        have := hr.1
        positivity
      · unfold kerrDelta
        nlinarith [hr.2, sq_nonneg r]
      · exact (Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr (by linarith [hr.2]))
          (Real.arccos_lt_pi.mpr (by linarith [hr.1]))).ne'
    refine ⟨hx, (kerr_invariants_on_cancellation_locus _ _ hx ?_).1⟩
    change r = 1 * Real.cos (Real.arccos r)
    rw [hc, one_mul]
  have hs : Tendsto (fun r => kerrSigma 1 (kerrCancellationPath r 1)
      (kerrCancellationPath r 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ => r ^ 2 + r ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (h.pow 2).add (h.pow 2)
    apply ht.congr'
    filter_upwards [hsmall] with r hr
    change r ^ 2 + r ^ 2 = kerrSigma 1 r (Real.arccos r)
    simp [kerrSigma, Real.cos_arccos (x := r) (by linarith [hr.1]) (by linarith [hr.2])]
  refine ⟨hz, (kerr_curvature_tendsto_atTop (by norm_num : (9:ℝ)/8 ≠ 0)
    1 kerrCancellationPath (hz.mono fun _ h => h.1) hs).congr' ?_⟩
  filter_upwards [hz] with r hr
  simp [hr.2]

end PseudoRiemannian
