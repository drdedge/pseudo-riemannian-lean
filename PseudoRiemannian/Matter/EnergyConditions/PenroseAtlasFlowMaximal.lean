import PseudoRiemannian.Matter.EnergyConditions.PenroseAtlasFlow
import PseudoRiemannian.Matter.EnergyConditions.PenroseAtlasFlowExtend

/-!
# From a finite existence bound to an incomplete geodesic

Endpoint uniqueness for a fixed datum allows one to glue all shorter
solutions into a single null geodesic on an affine interval. This construction
does not require the entire family of initial velocities to be continuous.
-/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {K : Type*} {N : NullData A K} {k : K} {f g : ℝ → ℝ × X} {t r : ℝ}

namespace NullData

private def single (N : NullData A K) (k : K) : NullData A Unit where
  start _ := N.start k
  index _ := N.index k
  vel _ := N.vel k
  source _ := N.source k
  nonzero _ := N.nonzero k
  future _ := N.future k
  null _ := N.null k

/-- Endpoint uniqueness for a single initial condition. -/
theorem Segment.same_endpoint [T2Space X] (hf : N.Segment k f t) (hg : N.Segment k g t)
    (ht : 0 ≤ t) : f t = g t := by
  have hi : (N.single k).ContinuousInitial :=
    ⟨continuous_const, fun _ => continuous_of_discreteTopology.continuousOn⟩
  let p : (N.single k).Ray := ⟨(), t, ht, f, hf⟩
  let q : (N.single k).Ray := ⟨(), t, ht, g, hg⟩
  exact q.endpoint_unique hi p rfl rfl

/-- All positive times realized by some solution with these initial data. -/
def times (N : NullData A K) (k : K) : Set ℝ :=
  {t | 0 < t ∧ ∃ f, N.Segment k f t}

/-- A bounded set of solution times yields one geodesic on a maximal
right-open interval. Every solution with the same initial data agrees
with this geodesic throughout the common interval. -/
theorem maximal_ray [T2Space X] (N : NullData A K) (k : K) {B : ℝ} (_hB : 0 < B)
    (hmiss : ∀ f, ¬N.Segment k f B) :
    ∃ T ∈ Ioc 0 B, ∃ γ, (∀ t ∈ Ico 0 T, N.Segment k γ t) ∧
      (∀ t ≥ T, ∀ f, ¬N.Segment k f t) ∧
      ∀ t f, N.Segment k f t → ∀ r ∈ Ico 0 T, r ≤ t → γ r = f r := by
  classical
  obtain ⟨a, ha, α, hα⟩ := exists_short_null_segment N k
  have ha' : a ∈ N.times k := ⟨ha, α, hα⟩
  have hne : (N.times k).Nonempty := ⟨a, ha'⟩
  have hu : B ∈ upperBounds (N.times k) := by
    rintro t ⟨_, f, hf⟩
    exact le_of_not_ge fun h => hmiss f (hf.restrict h)
  have hbd : BddAbove (N.times k) := ⟨B, hu⟩
  let T := sSup (N.times k)
  have hT : 0 < T := lt_of_lt_of_le ha (le_csSup hbd ha')
  let γ (r : ℝ) := if h : 0 ≤ r ∧ ∃ f, N.Segment k f r then h.2.choose r else α r
  have hagree (u : ℝ) (f) (hf : N.Segment k f u) (r : ℝ) (hr : 0 ≤ r)
      (hru : r ≤ u) : γ r = f r := by
    have h : 0 ≤ r ∧ ∃ c, N.Segment k c r := ⟨hr, f, hf.restrict hru⟩
    unfold γ
    rw [dite_eq_left h]
    exact h.2.choose_spec.same_endpoint (hf.restrict hru) hr
  have hzero : γ =ᶠ[𝓝 0] α := by
    filter_upwards [gt_mem_nhds ha] with r hr
    by_cases h : 0 ≤ r
    · exact hagree a α hα r h hr.le
    · unfold γ; rw [dite_eq_right (fun he => h he.1)]
  refine ⟨T, ⟨hT, csSup_le hne hu⟩, γ, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨hzero.eq_of_nhds.trans hα.1, hα.2.1.congr_of_eventuallyEq
      (hzero.fun_comp (A.coord (N.index k))), ?_⟩
    intro r hr
    rcases hr.1.eq_or_lt with h | h
    · subst r
      exact SplitAtlas.RegularNullAt.congr (A := A)
        (hα.2.2 0 (left_mem_Icc.mpr ha.le)) hzero
    obtain ⟨u, ⟨_, f, hf⟩, htu⟩ := exists_lt_of_lt_csSup hne ht.2
    have hru : r < u := hr.2.trans_lt htu
    refine SplitAtlas.RegularNullAt.congr (A := A) (hf.2.2 r ⟨h.le, hru.le⟩) ?_
    filter_upwards [gt_mem_nhds hru, lt_mem_nhds h] with s hs hs'
    exact hagree u f hf s hs'.le hs.le
  · intro t ht f hf
    obtain ⟨u, hu', g, hg⟩ := hf.extend (hT.le.trans ht)
    exact (ht.trans_lt hu').not_ge (le_csSup hbd ⟨hT.trans (ht.trans_lt hu'), g, hg⟩)
  · exact fun t f h r hr hrt => hagree t f h r hr.1 hrt

end NullData


end PseudoRiemannian.Penrose
