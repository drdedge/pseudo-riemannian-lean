import PseudoRiemannian.Matter.EnergyConditions.PenroseAtlasFlowExtend
import PseudoRiemannian.Matter.EnergyConditions.PenroseAtlasFlow
import PseudoRiemannian.Matter.EnergyConditions.PenroseCorners
import PseudoRiemannian.Matter.EnergyConditions.PenroseOrientation

/-!
# Generating the future frontier up to a finite affine cutoff

Use the first leg of a broken causal chain, orthogonality at departure
and the two null directions of the normal plane. On any chosen solution
with that initial direction, take the latest parameter still preceding
the target. At an interior stopping time, corner rigidity and local
uniqueness force the ray to continue towards the target. Thus a ray
surviving beyond the achronal length bound must actually hit the target.
-/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S}


variable {γ η : ℝ → ℝ × X} {T u U : ℝ} {q : ℝ × X}

theorem NullData.Segment.nullArc {K : Type*} {N : NullData A K} {a : K}
    (h : N.Segment a γ T) (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe) :
    A.NullArc γ 0 T := by
  intro t htm
  refine ⟨(h.2.2 t htm).1, fun i hi => ?_⟩
  obtain ⟨hd,hg,hn,_⟩ := (h.2.2 t htm).2 i hi
  exact ⟨hd,hg,hn,A.segment_future ht hc N a γ T h t htm i hi⟩

private theorem match_step {t : ℝ} (hγ : A.NullArc γ 0 T) (hat : 0 ≤ t)
    (htT : t < T) (ha : A.NullArc η u U) (hu : u < U)
    (he : γ t = η u) {i : ι} (hi : γ t ∈ (A.coord i).source)
    (hafter : A.Reaches (η U) q)
    (hv : ∃ c : ℝ, 0 < c ∧ deriv (A.coord i ∘ γ) t = c • deriv (A.coord i ∘ η) u) :
    ∃ r ∈ Ioc t T, A.Reaches (γ r) q := by
  obtain ⟨c,hc,hv⟩ := hv
  obtain ⟨r,hr,s,hs,heq⟩ := local_ray_match A i γ η t u T U htT hu he hi
    (fun l hl => by
      obtain ⟨hd,h⟩ := hγ l ⟨hat.trans hl.1,hl.2⟩
      exact ⟨hd,fun hi => ⟨(h i hi).1,(h i hi).2.1⟩⟩)
    (fun l hl => by
      obtain ⟨hd,h⟩ := ha l hl
      exact ⟨hd,fun hi => ⟨(h i hi).1,(h i hi).2.1⟩⟩) c hc hv
  refine ⟨r,hr,?_⟩
  rw [heq]
  exact Relation.ReflTransGen.trans (ha.reaches hs.1.le hs.2 le_rfl) hafter

theorem SplitAtlas.hit_or_reach_end (H : A.CausalLaws)
    (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe) (hγ : A.NullArc γ 0 T)
    (hnot : ¬ Relation.TransGen A.TimelikeStep (γ 0) q)
    (hmid : ∃ r ∈ Ioc 0 T, A.Reaches (γ r) q) :
    (∃ r ∈ Ioc 0 T, γ r = q) ∨ A.Reaches (γ T) q := by
  obtain ⟨r,hr,hrq⟩ := hmid
  obtain ⟨t,htm,hbefore,hmax⟩ := H.last_time hγ ⟨hr.1.le,hr.2⟩ hrq
  have ht0 := hr.1.trans_le htm.1
  rcases htm.2.eq_or_lt with rfl | htT
  · exact Or.inr hbefore
  by_cases he : γ t = q
  · exact Or.inl ⟨t,⟨ht0,htT.le⟩,he⟩
  have hne : ¬ Relation.TransGen A.TimelikeStep (γ t) q :=
    fun h => hnot (H.push_left (hγ.reaches le_rfl ht0.le htT.le) h)
  obtain ⟨η,u,U,hu,hstart,ha,haq⟩ := H.first_null hbefore he hne
  obtain ⟨i,hi⟩ := A.cover (γ t)
  have hv := no_null_corner H ht hc hγ ht0 htT.le ha hu hstart.symm hi haq hnot
  obtain ⟨l,hl,hlq⟩ := match_step hγ ht0.le htT ha hu hstart.symm hi haq hv
  exact (hmax l hl hlq).elim

namespace Surface.InitialNormals

variable (I : L.InitialNormals)

/-- Some labelled normal is positively proportional to the first null leg. -/
theorem initial_parallel (H : A.CausalLaws)
    (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (hq : q ∉ A.future (range L.embed)) (ha : A.NullArc η u U) (hu : u < U)
    (hafter : A.Reaches (η U) q) (s : S) (he : η u = L.embed s) :
    ∃ b : Bool, ∃ c : ℝ, 0 < c ∧ I.data.vel (s,b) =
      c • deriv (A.coord (L.index s) ∘ η) u := by
  let i := L.index s
  let g := A.atlas.chart i
  let k := deriv (A.coord i ∘ η) u
  have hi : η u ∈ (A.coord i).source := by rw [he]; exact L.inside s (L.centre s)
  obtain ⟨_,_,hk,hkf⟩ := (ha u (left_mem_Icc.mpr hu.le)).2 i hi
  change g.IsNull (A.coord i (η u)) k at hk
  change (A.coframe i).IsFutureDirected (A.coord i (η u)) k at hkf
  rw [he] at hk hkf
  have hperp := L.orthogonal_departure H ht hc hq ha hu hafter s he
  have hchoice : ∃ b, g.inner (L.point s) k (I.field s b s) = 0 := by
    have h := screen_dichotomy (L.point_mem s) (I.field s false s) (I.field s true s)
      (L.tangent s s) (I.null s false s (L.centre s)) (I.null s true s (L.centre s))
      (I.transverse s false).ne (I.normal s false s (L.centre s))
      (I.normal s true s (L.centre s)) (L.orthonormal s) hk hperp
    exact h.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨b,hb⟩ := hchoice
  refine ⟨b, parallel_null (A.coframe i) (L.point_mem s) (I.null s b s (L.centre s))
    hk (I.future s b) hkf ?_⟩
  exact (g.inner_symm (L.point_mem s) _ _).trans hb

/-- The quantitative obstruction used in the global argument. It suffices
to test rays only while they have no timelike competitor from the surface. -/
def OutsideBound (b : S × Bool → ℝ) : Prop :=
  ∀ a γ t, I.data.Segment a γ t → 0 < t → γ t ∉ A.future (range L.embed) → t ≤ b a

/-- If the normal rays exist through their respective bounds, they cover
the frontier. We derive this using a broken causal chain, without assuming
a global theorem about generators or null cut points. -/
theorem cover_of_survival [CompactSpace S] (H : A.CausalLaws)
    (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (b : S × Bool → ℝ) (hb : ∀ a, 0 < b a) (hbound : I.OutsideBound b)
    (hall : ∀ a, ∃ γ, I.data.Segment a γ (b a))
    (hq : q ∈ frontier (A.future (range L.embed))) :
    ∃ a γ t, t ∈ Icc 0 (b a) ∧ I.data.Segment a γ t ∧ γ t = q := by
  have hnot := A.notMem_future_of_mem_frontier ht hc hq
  obtain ⟨_,⟨s,rfl⟩,hsq⟩ := H.from_closure (isCompact_range L.embedding.continuous) hq.1
  by_cases he : L.embed s = q
  · let a := (s,false)
    obtain ⟨γ,hγ⟩ := hall a
    exact ⟨a,γ,0,⟨le_rfl,(hb a).le⟩,hγ.restrict (hb a).le,hγ.1.trans he⟩
  have hne : ¬ Relation.TransGen A.TimelikeStep (L.embed s) q :=
    fun h => hnot ⟨_,mem_range_self s,h⟩
  obtain ⟨η,u,U,hu,hstart,ha,haq⟩ := H.first_null hsq he hne
  obtain ⟨j,c,hc',hvel⟩ := I.initial_parallel H ht hc hnot ha hu haq s hstart
  let a := (s,j)
  obtain ⟨_,hray⟩ := hall a
  obtain ⟨T,hT,γ,hγ⟩ := hray.extend (hb a).le
  have ht0 := (hb a).trans hT
  have hdir := hγ.nullArc ht hc
  have h0 : γ 0 = L.embed s := hγ.1
  have hi : γ 0 ∈ (A.coord (L.index s)).source := by rw [h0]; exact L.inside s (L.centre s)
  have hmid := match_step hdir le_rfl ht0 ha hu (h0.trans hstart.symm) hi haq
    ⟨c,hc',hγ.2.1.deriv.trans hvel⟩
  have hn : ¬ Relation.TransGen A.TimelikeStep (γ 0) q := h0.symm ▸ hne
  rcases SplitAtlas.hit_or_reach_end H ht hc hdir hn hmid with ⟨r,hr,heq⟩ | hlast
  · have hseg := hγ.restrict hr.2
    have hle := hbound a γ r hseg hr.1 (heq.symm ▸ hnot)
    exact ⟨a,γ,r,⟨hr.1.le,hle⟩,hseg,heq⟩
  · have hno : γ T ∉ A.future (range L.embed) := by
      rintro ⟨x,hx,h⟩
      exact hnot ⟨x,hx,H.push_right h hlast⟩
    exact (hT.not_ge (hbound a γ T hγ ht0 hno)).elim

/-- Global compactness contradiction for a continuous family of bounds.
Neither an ambient phase-space embedding nor a frontier cover is input. -/
theorem missing_segment_of_proper [CompactSpace S] [Nonempty S] [T2Space X]
    [PreconnectedSpace X] [NoncompactSpace X] (H : A.CausalLaws)
    (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (hp : A.future (range L.embed) ≠ univ)
    (hi : I.data.ContinuousInitial) (b : S × Bool → ℝ) (hb : ∀ a, 0 < b a)
    (hbc : Continuous b) (hbound : I.OutsideBound b) :
    ∃ a, ∀ γ, ¬ I.data.Segment a γ (b a) := by
  by_contra! hall
  obtain ⟨F,hflow,heval⟩ := exists_continuous_atlas_flow I.data hi
  have hn := range_nonempty L.embed
  have hcover : ∀ q ∈ frontier (A.future (range L.embed)),
      ∃ a t, t ∈ Icc 0 (b a) ∧ F (a,t) = q := by
    intro q hq
    obtain ⟨a,γ,t,htm,hseg,heq⟩ := I.cover_of_survival H ht hc b hb hbound hall hq
    exact ⟨a,t,htm,(heval a γ t htm.1 hseg).trans heq⟩
  obtain ⟨a,t,htm,hm⟩ := exists_missing_time (A.future_vertical ht _)
    (A.future_nonempty ht hn) hp hbc hflow hcover
  obtain ⟨γ,hγ⟩ := hall a
  exact hm ⟨htm.1,γ,hγ.restrict htm.2⟩

theorem missing_segment [CompactSpace S] [Nonempty S] [T2Space X]
    [PreconnectedSpace X] [NoncompactSpace X] (H : A.CausalLaws)
    (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe) (htime : A.Temporal)
    (hi : I.data.ContinuousInitial) (b : S × Bool → ℝ) (hb : ∀ a, 0 < b a)
    (hbc : Continuous b) (hbound : I.OutsideBound b) :
    ∃ a, ∀ γ, ¬ I.data.Segment a γ (b a) := by
  exact I.missing_segment_of_proper H ht hc
    (A.future_proper htime (isCompact_range L.embedding.continuous) (range_nonempty L.embed))
    hi b hb hbc hbound

end Surface.InitialNormals
end PseudoRiemannian.Penrose
