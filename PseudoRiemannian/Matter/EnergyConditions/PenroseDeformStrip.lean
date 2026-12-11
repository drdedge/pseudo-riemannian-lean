import PseudoRiemannian.Matter.EnergyConditions.PenroseDeformGlue
import PseudoRiemannian.Matter.EnergyConditions.PenroseVariationStrip

/-!
# Admissible screen variations from one three-parameter strip

A single map into the spacetime, represented in local charts along the
central segment, supplies every smooth longitudinal correction. The
auxiliary third axis needs unit pairing with the geodesic velocity only
on the central curve. A single-chart strip suffices as a special case.
-/

namespace PseudoRiemannian.Penrose.SplitAtlas

open Set Filter Topology
open scoped ContDiff

local notation "Z" => (Fin 3 → ℝ)

variable {X : Type*} [TopologicalSpace X] {ι : Type*} (A : SplitAtlas X ι)
  {K : Type*} {N : NullData A K} {a : K} {C : Set (ℝ × X)} {γ : ℝ → ℝ × X}
  {T : ℝ} {R B b : ℝ → ℝ}

/-- One strip for a prescribed screen direction. The starting edge
moves in C, the final edge is fixed, and the map has local chart
representatives near each point of the central segment. -/
def HasStrip (C : Set (ℝ × X)) (γ : ℝ → ℝ × X) (T : ℝ) (R B : ℝ → ℝ) : Prop :=
  ∃ H : Z → ℝ × X, (∀ᶠ u in 𝓝 (0 : ℝ), H ![0,u,0] ∈ C ∧ H ![T,u,0] = γ T) ∧
    (∀ r ∈ Icc 0 T, H ![r,0,0] = γ r) ∧
    ∀ r ∈ Icc 0 T, ∃ (i : ι) (G : Variation 3 4) (e : Fin 4 → ℝ),
      G.ambient = A.atlas.chart i ∧
      (∀ᶠ p : Z in 𝓝 ![r,0,0], H p ∈ (A.coord i).source ∧ G.point p = A.coord i (H p)) ∧
      G.StripProfile r T (R r) B e

private theorem bend_fixed {r : ℝ} (h : b r = 0) (u : ℝ) :
    Variation.bend b ![r,u] = ![r,u,0] := by
  ext i
  fin_cases i <;> simp [Variation.bend, h]

private theorem bend_cont (hb : ContDiff ℝ ∞ b) (r : ℝ) :
    Tendsto (fun p : ℝ × ℝ => Variation.bend b ![p.2,p.1]) (𝓝 ((0 : ℝ),r)) (𝓝 ![r,0,0]) := by
  have hc : Continuous (fun p : ℝ × ℝ => Variation.bend b ![p.2,p.1]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_snd
    · exact continuous_fst
    · exact ((continuous_fst.pow 2).mul (hb.continuous.comp continuous_snd)).div_const 2
  have he := hc.tendsto ((0 : ℝ),r)
  simpa only [Variation.bend_zero] using he

/-- A strip yields a genuine profile family for every smooth correction
vanishing at the two ends. The energy is supplied by chart transport. -/
theorem profileFamily_of_strip (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (hT : 0 < T) (h : N.Segment a γ T) (hstrip : A.HasStrip C γ T R B)
    (hb : ContDiff ℝ ∞ b) (h0 : b 0 = 0) (hend : b T = 0) :
    A.ProfileFamily C γ T R (fun t => B t + b t) := by
  obtain ⟨H, hedge, hbase, hpatch⟩ := hstrip
  let c (u t : ℝ) := H (Variation.bend b ![t,u])
  apply A.profileFamily_of_local (c := c) ht hc hT h
  · filter_upwards [hedge] with u hu
    unfold c
    rw [bend_fixed h0, bend_fixed hend]
    exact hu
  · intro r hr
    unfold c
    rw [Variation.bend_zero]
    exact hbase r hr
  · intro r hr
    obtain ⟨i,G,e,hg,hrepr,hp⟩ := hpatch r hr
    refine ⟨i,G.corrected hb,e,hg,?_,Variation.StripProfile.realize hb hp⟩
    exact (bend_cont hb r).eventually hrepr

/-- A single-chart realization can be mapped back by the chart inverse.
The normal and longitudinal deformations need only lie in its target
near the central segment. -/
theorem hasStrip_of_chart (i : ι) (G : Variation 3 4)
    (hg : G.ambient = A.atlas.chart i)
    (hedge : ∀ᶠ u in 𝓝 (0 : ℝ), (A.coord i).symm (G.point ![0,u,0]) ∈ C ∧
      (A.coord i).symm (G.point ![T,u,0]) = γ T)
    (hbase : ∀ r ∈ Icc 0 T, γ r ∈ (A.coord i).source ∧ G.point ![r,0,0] = A.coord i (γ r))
    (hp : ∀ r ∈ Icc 0 T, ∃ e, G.StripProfile r T (R r) B e) :
    A.HasStrip C γ T R B := by
  refine ⟨(A.coord i).symm ∘ G.point, hedge, ?_, ?_⟩
  · intro r hr
    rw [Function.comp_apply, (hbase r hr).2]
    exact (A.coord i).left_inv (hbase r hr).1
  · intro r hr
    obtain ⟨e,he⟩ := hp r hr
    refine ⟨i,G,e,hg,?_,he⟩
    filter_upwards [G.isOpen_domain.mem_nhds he.mem] with p hmem
    have hm : G.point p ∈ (A.coord i).target := by
      rw [A.target, ← hg]
      exact G.maps hmem
    exact ⟨(A.coord i).map_target hm, ((A.coord i).right_inv hm).symm⟩

end PseudoRiemannian.Penrose.SplitAtlas
