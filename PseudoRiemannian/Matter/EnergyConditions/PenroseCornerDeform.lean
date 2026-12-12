import PseudoRiemannian.Matter.EnergyConditions.PenroseDeform

/-!
# Timelike variations with one corner

A negative energy jet on each of two closed pieces produces timelike
curves with the same small positive variation parameter. The endpoint
matching condition joins the pieces into a chronological chain. Tangents
at the join are tested separately and need not match.
-/

namespace PseudoRiemannian.Penrose

open Set Filter Topology

/-- Half-squared-speed jet on an arbitrary closed interval. -/
structure EnergyJetOn (l r : ℝ) (Q : ℝ → ℝ) (E : ℝ → ℝ → ℝ) : Prop where
  value : ∀ t ∈ Icc l r, E 0 t = 0
  first : ∀ t ∈ Icc l r, HasDerivAt (fun ε => E ε t) 0 0
  second : ∀ t ∈ Icc l r, HasDerivAt (deriv (fun ε => E ε t)) (Q t) 0
  continuous : ∀ t ∈ Icc l r, ContinuousAt
    (fun p : ℝ × ℝ => deriv (deriv (fun ε => E ε p.2)) p.1) (0,t)

/-- Translating the time variable reduces this to the compact Taylor
estimate on an interval starting at zero. -/
theorem EnergyJetOn.uniform_neg {l r : ℝ} {Q : ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    (h : EnergyJetOn l r Q E) (hneg : ∀ t ∈ Icc l r, Q t < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc l r, E ε t < 0 := by
  have hm (t : ℝ) (ht : t ∈ Icc 0 (r-l)) : t + l ∈ Icc l r :=
    ⟨le_add_of_nonneg_left ht.1, le_sub_iff_add_le.mp ht.2⟩
  have hj : EnergyJet (r-l) (fun t => Q (t+l)) (fun ε t => E ε (t+l)) := by
    refine ⟨fun t ht => h.value _ (hm t ht), fun t ht => h.first _ (hm t ht),
      fun t ht => h.second _ (hm t ht), ?_⟩
    intro t ht
    have hc : ContinuousAt (fun p : ℝ × ℝ => (p.1, p.2 + l)) (0,t) := by fun_prop
    exact (h.continuous _ (hm t ht)).comp (f := fun p : ℝ × ℝ => (p.1, p.2 + l)) hc
  filter_upwards [hj.uniform_neg (fun t ht => hneg _ (hm t ht))] with ε hε t ht
  simpa only [sub_add_cancel] using hε (t-l) ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩

namespace SplitAtlas

variable {X : Type*} [TopologicalSpace X] {ι : Type*} (A : SplitAtlas X ι)

/-- The energy sign along this piece witnesses a future timelike tangent. -/
def VariationPiece (l r : ℝ) (c : ℝ → ℝ → ℝ × X) (E : ℝ → ℝ → ℝ) : Prop :=
  ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ Icc l r, E ε t < 0 → A.FutureTimelikeAt (c ε) t

/-- The two variations agree at their shared endpoint, with the outer
endpoints constrained to the starting surface and target respectively. -/
def CornerCompetitor (S : Set (ℝ × X)) (q : ℝ × X) (s T : ℝ) (Q₁ Q₂ : ℝ → ℝ) : Prop :=
  ∃ c₁ c₂ E₁ E₂, (∀ᶠ ε in 𝓝 (0:ℝ), c₁ ε 0 ∈ S ∧ c₁ ε s = c₂ ε s ∧ c₂ ε T = q) ∧
    A.VariationPiece 0 s c₁ E₁ ∧ A.VariationPiece s T c₂ E₂ ∧
    EnergyJetOn 0 s Q₁ E₁ ∧ EnergyJetOn s T Q₂ E₂

/-- Piecewise strict negativity suffices for chronology, including both
one-sided conditions at the corner. -/
theorem future_of_negative_corner_jet {S : Set (ℝ × X)} {q : ℝ × X}
    {s T : ℝ} {Q₁ Q₂ : ℝ → ℝ} (hs : 0 < s) (hsT : s < T)
    (hc : A.CornerCompetitor S q s T Q₁ Q₂)
    (h₁ : ∀ t ∈ Icc 0 s, Q₁ t < 0) (h₂ : ∀ t ∈ Icc s T, Q₂ t < 0) :
    q ∈ A.future S := by
  obtain ⟨c₁,c₂,E₁,E₂,he,hv₁,hv₂,hj₁,hj₂⟩ := hc
  have h : ∀ᶠ ε in 𝓝[>] (0:ℝ), c₁ ε 0 ∈ S ∧
      A.TimelikeStep (c₁ ε 0) (c₂ ε s) ∧ A.TimelikeStep (c₂ ε s) q := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, hv₁.filter_mono nhdsWithin_le_nhds,
      hv₂.filter_mono nhdsWithin_le_nhds, hj₁.uniform_neg h₁, hj₂.uniform_neg h₂]
      with ε hm h₁' h₂' hn₁ hn₂
    exact ⟨hm.1, ⟨c₁ ε, 0, s, hs, rfl, hm.2.1, fun t ht => h₁' t ht (hn₁ t ht)⟩,
      ⟨c₂ ε, s, T, hsT, rfl, hm.2.2, fun t ht => h₂' t ht (hn₂ t ht)⟩⟩
  obtain ⟨ε,h₀,hfirst,hlast⟩ := h.exists
  exact ⟨_, h₀, (Relation.TransGen.single hfirst).tail hlast⟩

end SplitAtlas
end PseudoRiemannian.Penrose
