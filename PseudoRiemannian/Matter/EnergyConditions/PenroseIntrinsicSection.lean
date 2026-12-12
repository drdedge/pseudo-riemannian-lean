import PseudoRiemannian.Matter.EnergyConditions.PenroseNextCauchy
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextSmoothCover

/-! # Achronality from unique crossing of endless chronological curves -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology
open scoped Manifold ContDiff

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

private def OrderedOn (f : ℝ → M) (S : Set ℝ) : Prop :=
  ContinuousOn f S ∧ ∀ s ∈ S, ∀ t ∈ S, s < t → A.Before (f s) (f t)

private theorem splice {f g : ℝ → M} {a : ℝ} {S : Set ℝ}
    (hs : IsClosed S) (ha : a ∈ S)
    (hf : A.OrderedOn f (Iic a)) (hg : A.OrderedOn g (S ∩ Ici a)) (he : f a = g a) :
    A.OrderedOn (fun t => if t ≤ a then f t else g t) S := by
  let h := fun t => if t ≤ a then f t else g t
  have hl (t) (ht : t ≤ a) : h t = f t := ite_eq_left ht
  have hr (t) (ht : a ≤ t) : h t = g t := by
    rcases ht.eq_or_lt with rfl | ht
    · exact (hl _ le_rfl).trans he
    · exact ite_eq_right ht.not_ge
  constructor
  · have hc : ContinuousOn h (Iic a ∪ (S ∩ Ici a)) :=
      (hf.1.congr (fun t ht => hl t ht)).union_of_isClosed
        (hg.1.congr (fun t ht => hr t ht.2)) isClosed_Iic (hs.inter isClosed_Ici)
    exact hc.mono (fun t ht => (le_total t a).imp id (fun hta => ⟨ht,hta⟩))
  intro s hs' t ht hst
  change A.Before (h s) (h t)
  by_cases hta : t ≤ a
  · have hsa := hst.le.trans hta
    rw [hl s hsa, hl t hta]
    exact hf.2 s hsa t hta hst
  have hat := lt_of_not_ge hta
  rw [hr t hat.le]
  rcases lt_or_ge s a with hsa | hsa
  · rw [hl s hsa.le]
    have h₁ := hf.2 s hsa.le a self_mem_Iic hsa
    rw [he] at h₁
    exact h₁.trans (hg.2 a ⟨ha,self_mem_Ici⟩ t ⟨ht,hat.le⟩ hat)
  · rw [hr s hsa]
    exact hg.2 s ⟨hs',hsa⟩ t ⟨ht,hat.le⟩ hst

private def PastThrough (p q : M) : Prop :=
  ∃ (f : ℝ → M) (b : ℝ), A.OrderedOn f (Iic b) ∧ f b = q ∧
    (∀ x, ¬ Tendsto f atBot (𝓝 x)) ∧ ∃ t < b, f t = p

private theorem append_step {p q z : M} {f : ℝ → M} {a : ℝ}
    (hf : A.OrderedOn f (Iic a)) (hq : f a = q) (hpast : ∀ x, ¬ Tendsto f atBot (𝓝 x))
    (hp : ∃ t ≤ a, f t = p) (h : A.TimelikeStep q z) : A.PastThrough p z := by
  obtain ⟨γ,u,v,hu,h₁,h₂,hd⟩ := h
  let b := a + (v - u)
  let r := fun t => t - a + u
  have ha : a < b := lt_add_of_pos_right _ (sub_pos.mpr hu)
  have hb : r b = v := by dsimp [r,b]; ring
  have he : f a = (γ ∘ r) a := by simp [r,hq,h₁]
  have hm (t) (ht : t ∈ Iic b ∩ Ici a) : r t ∈ Icc u v := by
    obtain ⟨h₃,h₄⟩ := ht
    change t ≤ b at h₃
    change a ≤ t at h₄
    dsimp [r]
    dsimp [b] at h₃
    constructor <;> linarith
  have hg : A.OrderedOn (γ ∘ r) (Iic b ∩ Ici a) := by
    constructor
    · exact fun t ht => ((hd _ (hm t ht)).1.comp
        (show Continuous r by unfold r; fun_prop).continuousAt).continuousWithinAt
    intro s hs t ht hst
    have hlt : r s < r t := by dsimp [r]; linarith
    exact .single ⟨γ, r s, r t, hlt, rfl, rfl,
      fun w hw => hd w ⟨(hm s hs).1.trans hw.1,hw.2.trans (hm t ht).2⟩⟩
  obtain ⟨t,ht,heq⟩ := hp
  refine ⟨_,b,A.splice isClosed_Iic ha.le hf hg he,
    by simp [ha.not_ge,hb,h₂],?_,t,ht.trans_lt ha,by simp [ht,heq]⟩
  intro x hx
  apply hpast x
  apply hx.congr'
  filter_upwards [eventually_le_atBot a] with w hw
  exact ite_eq_left hw

variable [T2Space M]

theorem achronal_of_cauchy_flow (φ : Flow ℝ M)
    (hφ : ∀ p r, A.FutureTimelikeAt (fun t => φ t p) r)
    (ho : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    (ha : ∀ p q, A.Reaches p q → A.Reaches q p → p = q)
    {C : Set M} (hC : CauchySection A.Before C) :
    ∀ p ∈ C, ∀ q ∈ C, ¬ A.Before p q := by
  intro p hp q hq h
  have hpath : A.PastThrough p q := by
    clear hq
    induction h with
    | single h =>
      have hf : A.OrderedOn (fun t => φ t p) (Iic 0) :=
        ⟨(φ.continuous continuous_id continuous_const).continuousOn,
          fun s _ t _ => A.before_flow φ hφ p s t⟩
      exact A.append_step hf (φ.map_zero_apply p) (A.orbit_endless φ hφ ho hc ha p).1
        ⟨0,le_rfl,φ.map_zero_apply p⟩ h
    | tail _ h ih =>
      obtain ⟨f,a,hf,he,hn,t,ht,hp'⟩ := ih
      exact A.append_step hf he hn ⟨t,ht.le,hp'⟩ h
  obtain ⟨f,a,hf,he,hn,t,ht,hp'⟩ := hpath
  let g := fun s => φ (s - a) q
  have hg : A.OrderedOn g (univ ∩ Ici a) :=
    ⟨(φ.continuous (continuous_id.sub continuous_const) continuous_const).continuousOn,
      fun s _ w _ hsw => A.before_flow φ hφ q _ _ (sub_lt_sub_right hsw a)⟩
  let γ := fun s => if s ≤ a then f s else g s
  have hγ : A.OrderedOn γ univ := A.splice isClosed_univ (mem_univ _) hf hg
    (by simp [g, he, φ.map_zero_apply])
  have h₁ (x) : ¬ Tendsto γ atBot (𝓝 x) := by
    intro hx
    apply hn x
    apply hx.congr'
    filter_upwards [eventually_le_atBot a] with w hw
    exact ite_eq_left hw
  have h₂ (x) : ¬ Tendsto γ atTop (𝓝 x) := by
    intro hx
    apply (A.orbit_endless φ hφ ho hc ha q).2 x
    apply (hx.comp (tendsto_atTop_add_const_right _ a tendsto_id)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
    have hwa : a < w + a := by linarith
    simp [Function.comp, γ, g, hwa.not_ge]
  have hu := hC γ (continuousOn_univ.mp hγ.1)
    (fun s w => hγ.2 s (mem_univ _) w (mem_univ _)) h₁ h₂
  exact ht.ne (hu.unique (y₁ := t) (y₂ := a)
    (by simpa [γ,ht.le,hp'] using hp) (by simpa [γ,he] using hq))

variable [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] [SecondCountableTopology M]

theorem achronal_of_cauchy (hs : A.SmoothCover)
    (ho : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    (ha : ∀ p q, A.Reaches p q → A.Reaches q p → p = q)
    {C : Set M} (hC : CauchySection A.Before C) :
    ∀ p ∈ C, ∀ q ∈ C, ¬ A.Before p q := by
  obtain ⟨φ,hφ⟩ := A.exists_complete_timelike_flow_of_cover hs ho hc
  exact A.achronal_of_cauchy_flow φ hφ ho hc ha hC

end PseudoRiemannian.Penrose.SpacetimeAtlas
