import PseudoRiemannian.Matter.EnergyConditions.PenroseClassicalLimit
import PseudoRiemannian.Matter.EnergyConditions.ClassicalExit
import PseudoRiemannian.Matter.EnergyConditions.ClassicalEscape

/-!
# From local timelike endpoint control to a closed global causal graph

Suppose a limit of chronological pairs has no causal connecting chain.
Repeated first exits advance its left endpoint. Past perturbations of
these endpoints form an endless increasing timelike sequence. Cauchy
crossing puts some left endpoint strictly after a point of the section.
Fix that endpoint and repeat in reverse time at the right endpoint.
The new limit pair lies strictly between two points of the section.
Openness now contradicts achronality.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  {ι : Type*} (A : SpacetimeAtlas M ι)

theorem no_badPair_of_cauchy [LocallyCompactSpace M] (φ : Flow ℝ M)
    (hφ : ∀ p r, A.FutureTimelikeAt (fun t => φ t p) r)
    (ho : A.ConsistentTimeOrientation) (ht : A.ContinuousTimeCoframe)
    {C : Set M} (hC : A.TimelikeCauchy C) (hl : A.LocalTimelikeClosure)
    {p q : M} (hbad : A.BadPair p q) : False := by
  obtain ⟨x,u,_,hxu,hu,hue⟩ := escape_sequence A.Before A.Reaches (fun z => A.BadPair z q)
    (A.future_open ho ht) (A.mem_closure_chronological_past ho ht)
    (fun _ _ _ => A.push_right ho ht) (A.badPair_step_left hl q) hbad
  obtain ⟨c,hc,n,hn⟩ := A.crossing_before_sample φ hφ hC u hu hue
  have hcx := hn.trans (hxu n).2
  obtain ⟨y,v,_,hyv,hv,hve⟩ := escape_sequence (fun a b => A.Before b a)
    (fun a b => A.Reaches b a) (fun z => A.BadPair (x n) z)
    (A.isOpen_past ho ht) (A.mem_closure_future φ hφ)
    (fun _ _ _ h₁ h₂ => A.push_left ho ht h₂ h₁) (A.badPair_step_right hl (x n)) (hxu n).1
  obtain ⟨d,hd,m,hm⟩ := A.crossing_after_sample φ hφ hC v hv hve
  have hyd := (hyv m).2.trans hm
  exact A.achronal_of_timelikeCauchy φ hφ (A.orbit_endless_unconditional φ hφ) hC c hc d hd
    (A.before_of_sandwich ho ht hcx hyd (hyv m).1.1)

/-- With a Cauchy set, a purely local timelike endpoint property is
equivalent to closedness of the global regular causal relation. -/
theorem closed_curve_graph_iff_local [ChartedSpace (Fin 4 → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin 4 → ℝ) ∞ M] (hs : A.SmoothCover)
    (ho : A.ConsistentTimeOrientation) (ht : A.ContinuousTimeCoframe)
    {C : Set M} (hC : A.TimelikeCauchy C) :
    IsClosed {z : M × M | A.CurveReaches z.1 z.2} ↔ A.LocalTimelikeClosure := by
  simp only [A.curveReaches_iff_of_orientation ho ht]
  constructor
  · intro hclosed x
    refine ⟨univ,univ_mem,fun K _ _ => closure_minimal ?_ hclosed⟩
    rintro ⟨a,b⟩ hab
    change Relation.TransGen (A.TimelikeStepIn K) a b at hab
    apply A.reaches_before
    induction hab with
    | single h =>
      obtain ⟨γ,u,v,hu,h₁,h₂,_,hc⟩ := h
      exact .single ⟨γ,u,v,hu,h₁,h₂,hc⟩
    | tail _ h ih =>
      obtain ⟨γ,u,v,hu,h₁,h₂,_,hc⟩ := h
      exact .tail ih ⟨γ,u,v,hu,h₁,h₂,hc⟩
  · intro hl
    let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin 4 → ℝ) M
    obtain ⟨φ,hφ⟩ := A.exists_complete_timelike_flow_of_cover hs ho ht
    apply isClosed_of_closure_subset
    rintro ⟨p,q⟩ hpq
    have hsub : {z : M × M | A.Reaches z.1 z.2} ⊆ closure {z : M × M | A.Before z.1 z.2} :=
      fun _ h => A.reaches_in_closure_before ho ht h
    by_contra hn
    exact A.no_badPair_of_cauchy φ hφ ho ht hC hl
      (p := p) (q := q) ⟨closure_minimal hsub isClosed_closure hpq,hn⟩

end PseudoRiemannian.Penrose.SpacetimeAtlas
