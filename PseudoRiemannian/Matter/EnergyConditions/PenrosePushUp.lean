import PseudoRiemannian.Matter.EnergyConditions.PenrosePushUpLocal

/-!
# Push-up for the broken causal relation

A final null arc after a chronological chain can be absorbed by considering
the first point where chronology fails. A short timelike perturbation keeping
that point fixed starts within the open chronological future, a contradiction.
The same argument with a last failure in the open past handles an initial
null arc. Induction on chains leaves only closedness of the causal graph.
-/

namespace PseudoRiemannian.Penrose.SplitAtlas

open Set Filter Topology
open scoped ContDiff

local notation "V" => (Fin 4 → ℝ)

variable {X : Type*} [TopologicalSpace X] {ι : Type*} (A : SplitAtlas X ι)


private theorem arc_compact (A : SplitAtlas X ι) {γ : ℝ → ℝ × X} {a b : ℝ}
    (ha : A.NullArc γ a b) {U : Set (ℝ × X)} (ho : IsOpen U) :
    IsCompact (Icc a b ∩ γ ⁻¹' Uᶜ) := by
  have h : ContinuousOn γ (Icc a b) := fun t ht => (ha t ht).1.continuousWithinAt
  exact (isCompact_Icc : IsCompact (Icc a b)).of_isClosed_subset
    (h.preimage_isClosed_of_isClosed isClosed_Icc ho.isClosed_compl) inter_subset_left

/-- A chronological chain followed by a future null arc is chronological. -/
theorem push_right_arc (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    {γ : ℝ → ℝ × X} {a b : ℝ} (ha : A.NullArc γ a b) (hab : a ≤ b)
    {p : ℝ × X} (h : Relation.TransGen A.TimelikeStep p (γ a)) :
    Relation.TransGen A.TimelikeStep p (γ b) := by
  let U := A.future {p}
  have ho : IsOpen U := A.isOpen_future ht hc _
  have hpa : γ a ∈ U := ⟨p,rfl,h⟩
  suffices γ b ∈ U by
    obtain ⟨_,rfl,hb⟩ := this
    exact hb
  by_contra hpb
  obtain ⟨r, ⟨hr,hpr⟩, hmin⟩ := (arc_compact A ha ho).exists_isMinOn
    ⟨b,⟨hab,le_rfl⟩,hpb⟩ continuous_id.continuousOn
  have har : a < r := hr.1.lt_of_ne (by rintro rfl; exact hpr hpa)
  obtain ⟨δ,hδ,F,hF,hnear⟩ := A.local_push ht hc ha hr
  obtain ⟨s,hs,hsr⟩ := exists_between (max_lt har (sub_lt_self r hδ))
  obtain ⟨has,hδs⟩ := max_lt_iff.mp hs
  have hs' : s ∈ Icc a b := ⟨has.le, hsr.le.trans hr.2⟩
  have hps : γ s ∈ U := by
    by_contra hps
    exact hsr.not_ge (hmin (show s ∈ Icc a b ∩ γ ⁻¹' Uᶜ from ⟨hs',hps⟩))
  have hlim := (hnear s hs' (abs_lt.mpr (by constructor <;> linarith))).1
  have he : ∀ᶠ u in 𝓝[>] (0:ℝ), F u s ∈ U :=
    (hlim.mono_left nhdsWithin_le_nhds) (ho.mem_nhds hps)
  obtain ⟨u, hu, hp, hl⟩ := (he.and (eventually_mem_nhdsWithin.and
    ((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds))).exists
  have hstep : A.TimelikeStep (F u s) (γ r) := by
    refine ⟨F u,s,r,hsr,rfl,hF u,?_⟩
    intro t hst
    exact (hnear t ⟨has.le.trans hst.1,hst.2.trans hr.2⟩
      (abs_lt.mpr (by constructor <;> linarith [hst.1,hst.2]))).2 u ⟨hp,hl⟩
  obtain ⟨z,hz,hzu⟩ := hu
  exact hpr ⟨z,hz,hzu.tail hstep⟩

/-- A future null arc followed by a chronological chain is chronological. -/
theorem push_left_arc (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    {γ : ℝ → ℝ × X} {a b : ℝ} (ha : A.NullArc γ a b) (hab : a ≤ b)
    {p : ℝ × X} (h : Relation.TransGen A.TimelikeStep (γ b) p) :
    Relation.TransGen A.TimelikeStep (γ a) p := by
  let U := {x | Relation.TransGen A.TimelikeStep x p}
  have ho : IsOpen U := A.isOpen_past ht hc _
  have hpb : γ b ∈ U := h
  change γ a ∈ U
  by_contra hpa
  obtain ⟨r, ⟨hr,hpr⟩, hmax⟩ := (arc_compact A ha ho).exists_isMaxOn
    ⟨a,⟨le_rfl,hab⟩,hpa⟩ continuous_id.continuousOn
  have hrb : r < b := hr.2.lt_of_ne (by rintro rfl; exact hpr hpb)
  obtain ⟨δ,hδ,F,hF,hnear⟩ := A.local_push ht hc ha hr
  obtain ⟨s,hrs,hs⟩ := exists_between (lt_min hrb (lt_add_of_pos_right r hδ))
  obtain ⟨hsb,hsδ⟩ := lt_min_iff.mp hs
  have hs' : s ∈ Icc a b := ⟨hr.1.trans hrs.le,hsb.le⟩
  have hps : γ s ∈ U := by
    by_contra hps
    exact hrs.not_ge (hmax (show s ∈ Icc a b ∩ γ ⁻¹' Uᶜ from ⟨hs',hps⟩))
  have hlim := (hnear s hs' (abs_lt.mpr (by constructor <;> linarith))).1
  have he : ∀ᶠ u in 𝓝[>] (0:ℝ), F u s ∈ U :=
    (hlim.mono_left nhdsWithin_le_nhds) (ho.mem_nhds hps)
  obtain ⟨u, hu, hp, hl⟩ := (he.and (eventually_mem_nhdsWithin.and
    ((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds))).exists
  have hstep : A.TimelikeStep (γ r) (F u s) := by
    refine ⟨F u,r,s,hrs,hF u,rfl,?_⟩
    intro t hst
    exact (hnear t ⟨hr.1.trans hst.1,hst.2.trans hsb.le⟩
      (abs_lt.mpr (by constructor <;> linarith [hst.1,hst.2]))).2 u ⟨hp,hl⟩
  exact hpr (Relation.TransGen.head hstep hu)

/-- A causal chain can be absorbed on the right of a chronological one. -/
theorem push_right (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    {p q r : ℝ × X} (h : Relation.TransGen A.TimelikeStep p q)
    (h' : A.Reaches q r) : Relation.TransGen A.TimelikeStep p r := by
  induction h' with
  | refl => exact h
  | tail _ leg ih =>
    rcases leg with step | ⟨γ,a,b,hab,he,he',ha⟩
    · exact ih.tail step
    · rw [← he] at ih
      rw [← he']
      exact A.push_right_arc ht hc ha hab.le ih

/-- A causal chain can be absorbed on the left of a chronological one. -/
theorem push_left (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    {p q r : ℝ × X} (h : A.Reaches p q) (h' : Relation.TransGen A.TimelikeStep q r) :
    Relation.TransGen A.TimelikeStep p r := by
  induction h with
  | refl => exact h'
  | tail _ leg ih =>
    apply ih
    rcases leg with step | ⟨γ,a,b,hab,he,he',ha⟩
    · exact h'.head step
    · rw [← he'] at h'
      rw [← he]
      exact A.push_left_arc ht hc ha hab.le h'

/-- Only closedness remains as a global condition on the causal relation. -/
theorem causalLaws_of_closed (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (hclosed : IsClosed {z : (ℝ × X) × (ℝ × X) | A.Reaches z.1 z.2}) :
    A.CausalLaws where
  closed := hclosed
  push_left := A.push_left ht hc
  push_right := A.push_right ht hc

end PseudoRiemannian.Penrose.SplitAtlas
