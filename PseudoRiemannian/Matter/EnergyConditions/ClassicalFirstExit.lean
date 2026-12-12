import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# First exit under an almost-everywhere energy inequality

Before the first possible exit, the energy derivative is nonpositive almost
everywhere. Local Lipschitz regularity gives the absolute continuity needed to
integrate this inequality up to the first exit, even at a corner of the curve.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set MeasureTheory

/-- Negative energy and positive time component persist on a closed interval. -/
theorem no_first_exit_ae {a b : ℝ} (hab : a ≤ b) {E T : ℝ → ℝ}
    (he : LocallyLipschitzOn (Icc a b) E) (ht : ContinuousOn T (Icc a b))
    (h0 : E a < 0 ∧ 0 < T a)
    (hne : ∀ t ∈ Icc a b, E t < 0 → T t ≠ 0)
    (hd : ∀ᵐ t : ℝ ∂volume, t ∈ Ioo a b → E t < 0 → 0 < T t → deriv E t ≤ 0) :
    E b < 0 ∧ 0 < T b := by
  let B := {t | t ∈ Icc a b ∧ 0 ≤ E t} ∪ {t | t ∈ Icc a b ∧ T t ≤ 0}
  have closed : IsClosed B :=
    (isClosed_Icc.isClosed_le continuousOn_const he.continuousOn).union
      (isClosed_Icc.isClosed_le ht continuousOn_const)
  have sub : B ⊆ Icc a b := fun _ h => h.elim And.left And.left
  have good (t) (h : t ∈ Icc a b) (hn : t ∉ B) : E t < 0 ∧ 0 < T t :=
    ⟨lt_of_not_ge fun h' => hn (.inl ⟨h, h'⟩), lt_of_not_ge fun h' => hn (.inr ⟨h, h'⟩)⟩
  apply good b (right_mem_Icc.mpr hab)
  intro hb
  obtain ⟨s, hs, hle⟩ := (isCompact_Icc.of_isClosed_subset closed sub).exists_isLeast ⟨b, hb⟩
  have hsub := Icc_subset_Icc_right (b := a) (sub hs).2
  obtain ⟨K, hK⟩ := he.exists_lipschitzOnWith_of_compact isCompact_Icc
  have neg (t) (h : t ∈ Icc a s) : E t < 0 := by
    have hac : AbsolutelyContinuousOnInterval E a t := by
      apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
      rw [uIcc_of_le h.1]
      exact hK.mono (Icc_subset_Icc_right (hsub h).2)
    refine lt_of_le_of_lt (sub_nonpos.mp ?_) h0.1
    rw [← hac.integral_deriv_eq_sub, intervalIntegral.integral_of_le h.1,
      integral_Ioc_eq_integral_Ioo]
    apply setIntegral_nonpos_ae measurableSet_Ioo
    filter_upwards [hd] with u hu hu'
    have hub : u ∈ Ioo a b := ⟨hu'.1, hu'.2.trans_le (hsub h).2⟩
    have hg := good u (Ioo_subset_Icc_self hub)
      (fun hbad => (hu'.2.trans_le h.2).not_ge (hle hbad))
    exact hu hub hg.1 hg.2
  rcases hs with h | h
  · exact (neg s (right_mem_Icc.mpr h.1.1)).not_ge h.2
  obtain ⟨t, hts, hz⟩ := intermediate_value_Icc' h.1.1 (ht.mono hsub)
    (show (0 : ℝ) ∈ Icc (T s) (T a) from ⟨h.2, h0.2.le⟩)
  exact hne t (hsub hts) (neg t hts) hz

end PseudoRiemannian.Penrose.SpacetimeAtlas
