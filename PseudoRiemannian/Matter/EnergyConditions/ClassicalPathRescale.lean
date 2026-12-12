import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.UnitInterval

/-!
# Time derivatives of endpoints of rescaled integral curves
-/

noncomputable section

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → E} {p : E} {U : Set E} {K : ℝ≥0}

private def ScaledSolves (f : E → E) (U : Set E) (q : E) (s : ℝ) (γ : C(unitInterval, E)) : Prop :=
  γ 0 = q ∧ (∀ t, γ t ∈ U) ∧
    ∀ t ∈ unitInterval, HasDerivWithinAt (IccExtend zero_le_one γ)
      (s • f (IccExtend zero_le_one γ t)) unitInterval t

/-- A shorter solution is the corresponding initial segment of a longer solution.
The two times may both be negative. -/
private theorem pathEnd_eq_rescale {q : E} {s d : ℝ} {γ η : C(unitInterval, E)}
    (hl : LipschitzOnWith K f U) (hγ : ScaledSolves f U q s γ)
    (hη : ScaledSolves f U q d η) (hd : d ≠ 0) (hs : s / d ∈ unitInterval) :
    γ 1 = IccExtend zero_le_one η (s / d) := by
  let α := IccExtend zero_le_one γ
  let β := IccExtend zero_le_one η
  let r : ℝ → ℝ := fun t => s / d * t
  have hr : MapsTo r unitInterval unitInterval := fun _ ht => unitInterval.mul_mem hs ht
  have hβ : ∀ t ∈ unitInterval, HasDerivWithinAt (β ∘ r)
      (s • f ((β ∘ r) t)) unitInterval t := by
    intro t ht
    have dr : HasDerivWithinAt r (s / d) unitInterval t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (s / d)).hasDerivWithinAt
    simpa only [smul_smul, div_mul_cancel₀ _ hd, Function.comp_apply] using
      (hη.2.2 _ (hr ht)).scomp t dr hr
  have heq : EqOn α (β ∘ r) unitInterval := by
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ x => s • f x)
      (s := fun _ => U) (K := ‖s‖₊ * K)
      (fun _ _ => (lipschitzWith_smul s).comp_lipschitzOnWith hl)
      (fun t ht => (hγ.2.2 t ht).continuousWithinAt)
      (fun t ht => (hγ.2.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (fun _ _ => hγ.2.1 _)
      (fun t ht => (hβ t ht).continuousWithinAt)
      (fun t ht => (hβ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (fun _ _ => hη.2.1 _) ?_
    simp only [α, β, Function.comp_apply, r, mul_zero,
      IccExtend_of_mem zero_le_one _ unitInterval.zero_mem]
    exact hγ.1.trans hη.1.symm
  have h1 := heq unitInterval.one_mem
  simp only [α, β, Function.comp_apply, r, mul_one,
    IccExtend_of_mem zero_le_one _ unitInterval.one_mem] at h1
  exact h1

private theorem time_rescale_chain {S : Set ℝ} {g β : ℝ → E} {s d : ℝ}
    (hs : s ∈ S) (hd : d ≠ 0) (hr : MapsTo (fun t => t / d) S unitInterval)
    (heq : EqOn g (β ∘ (fun t => t / d)) S)
    (hβ : HasDerivWithinAt β (d • f (β (s / d))) unitInterval (s / d)) :
    HasDerivWithinAt g (f (g s)) S s := by
  have hdiv : HasDerivWithinAt (fun t => t / d) d⁻¹ S s := by
    simp only [div_eq_mul_inv]
    exact (hasDerivAt_mul_const d⁻¹).hasDerivWithinAt
  have hder := hβ.scomp (h := fun t : ℝ => t / d) s hdiv hr
  have hval : d⁻¹ • d • f (β (s / d)) = f (g s) := by
    rw [inv_smul_smul₀ hd]
    exact congrArg f (heq hs).symm
  exact (hder.congr_deriv hval).congr_of_mem (fun _ ht => heq ht) hs

/-- Recover the endpoint derivative on either half of the time interval. -/
private theorem pathEnd_derivWithin {q : E} {d : ℝ} {S : Set ℝ}
    (Ψ : ℝ × E → C(unitInterval, E)) (hl : LipschitzOnWith K f U)
    (hd : d ≠ 0) (hdS : d ∈ S) (hr : MapsTo (fun s => s / d) S unitInterval)
    (h : ∀ s ∈ S, ScaledSolves f U q s (Ψ (s, q))) (s : ℝ) (hs : s ∈ S) :
    HasDerivWithinAt (fun t => Ψ (t, q) 1) (f (Ψ (s, q) 1)) S s := by
  refine time_rescale_chain (β := IccExtend zero_le_one (Ψ (d, q))) hs hd hr ?_ ?_
  · exact fun t ht => pathEnd_eq_rescale hl (h t ht) (h d hdS) hd (hr ht)
  · exact (h d hdS).2.2 (s / d) (hr hs)

/-- The endpoint map of the scaled solutions satisfies the original ODE in the time
variable. Uniqueness on the unit interval suffices, with no parameter differentiability
assumption on the family of paths. -/
theorem eventually_hasDerivAt_pathEnd (Ψ : ℝ × E → C(unitInterval, E))
    (hl : LipschitzOnWith K f U)
    (h : ∀ᶠ z in 𝓝 ((0 : ℝ), p), Ψ z 0 = z.2 ∧ (∀ t, Ψ z t ∈ U) ∧
      (∀ t ∈ unitInterval, HasDerivWithinAt (IccExtend zero_le_one (Ψ z))
        (z.1 • f (IccExtend zero_le_one (Ψ z) t)) unitInterval t)) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), p), HasDerivAt (fun s => Ψ (s, z.2) 1) (f (Ψ z 1)) z.1 := by
  obtain ⟨T, hT, V, hV, hTV⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hT
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hsub
  have hneg := neg_lt_zero.mpr hδ
  filter_upwards [prod_mem_nhds (Ioo_mem_nhds hneg hδ) hV] with z hz
  rcases z with ⟨s, q⟩
  obtain ⟨⟨hlo, hhi⟩, hq⟩ := hz
  have hsol : ∀ t ∈ Icc (-δ) δ, ScaledSolves f U q t (Ψ (t, q)) :=
    fun t ht => hTV (show (t, q) ∈ T ×ˢ V from ⟨hsub ht, hq⟩)
  have hleft := pathEnd_derivWithin (q := q) (S := Icc (-δ) 0) Ψ hl hneg.ne
    (left_mem_Icc.mpr hneg.le)
    (fun _ ht => ⟨div_nonneg_of_nonpos ht.2 hneg.le,
      (div_le_iff_of_neg hneg).mpr (by rw [one_mul]; exact ht.1)⟩)
    (fun t ht => hsol t ⟨ht.1, ht.2.trans hδ.le⟩)
  have hright := pathEnd_derivWithin (q := q) (S := Icc 0 δ) Ψ hl hδ.ne'
    (right_mem_Icc.mpr hδ.le)
    (fun _ ht => ⟨div_nonneg ht.1 hδ.le,
      (div_le_iff₀ hδ).mpr (by rw [one_mul]; exact ht.2)⟩)
    (fun t ht => hsol t ⟨hneg.le.trans ht.1, ht.2⟩)
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · exact (hleft s ⟨hlo.le, hs.le⟩).hasDerivAt (Icc_mem_nhds hlo hs)
  · have hboth := (hleft 0 ⟨hneg.le, le_rfl⟩).union (hright 0 ⟨le_rfl, hδ.le⟩)
    rw [Icc_union_Icc_eq_Icc hneg.le hδ.le] at hboth
    exact hboth.hasDerivAt (Icc_mem_nhds hneg hδ)
  · exact (hright s ⟨hs.le, hhi.le⟩).hasDerivAt (Icc_mem_nhds hs hhi)

end PseudoRiemannian.Penrose.SpacetimeAtlas
