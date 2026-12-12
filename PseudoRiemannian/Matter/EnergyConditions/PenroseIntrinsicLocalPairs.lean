import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicExpansion
import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicMatch

/-!
# Local continuity of the unordered normal data

A reference ordering suffices on a compact neighbourhood. The matching
permutation can vary arbitrarily with the centre, since both observables
agree with the continuous quantities calculated in the reference patch.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface

open Set Filter Function
open scoped Topology ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A : SpacetimeAtlas M ι}
  {S : Type*} [TopologicalSpace S] (L : A.EventSurface S) {T : A.TimelikeField}

namespace NormalGerms

variable {L} {N : L.NormalGerms}

private theorem pair_continuousAt {Y : Type*} [TopologicalSpace Y]
    {U : Set S} {z : U × Bool} {f : Bool → S → Y}
    (h : ContinuousAt (f z.2) z.1.val) :
    ContinuousAt (fun w : U × Bool => f w.2 w.1.val) z := by
  have hz : ∀ᶠ w : U × Bool in 𝓝 z, w.2 = z.2 :=
    continuous_snd.continuousAt ((isOpen_discrete {z.2}).mem_nhds (mem_singleton _))
  have hp : ContinuousAt (fun w : U × Bool => w.1.val) z :=
    (continuous_subtype_val.comp continuous_fst).continuousAt
  apply (h.comp (f := fun w : U × Bool => w.1.val) (x := z) hp).congr_of_eventuallyEq
  filter_upwards [hz] with w hw
  simp only [comp_apply, hw]

private def Good (N : L.NormalGerms) (s t : S) : Prop :=
  t ∈ (L.patch s).source ∧
  patchGramDet (A.atlas.chart (L.index s)) (L.param s) (L.patch s t) ≠ 0 ∧
  (∀ b, ContDiffAt ℝ 1 (N.field s b ∘ (L.patch s).symm) (L.patch s t)) ∧
  (∀ b, ContinuousAt (N.field s b) t) ∧
  ∃ σ : Equiv.Perm Bool, ∀ b,
    (fun y => A.tangentChange (L.index s) (L.index t) (L.embed y) (N.field s b y))
      =ᶠ[𝓝 t] N.field t (σ b)

private theorem good_near (h : N.Ordered T) (s : S) : ∀ᶠ t in 𝓝 s, N.Good s t := by
  have hk : ∀ᶠ u in 𝓝 (L.patch s s), ∀ b,
      ContDiffAt ℝ 1 (N.field s b ∘ (L.patch s).symm) u :=
    eventually_all.mpr fun b => (h.smooth s b).eventually (by norm_num)
  filter_upwards [(L.patch s).open_source.mem_nhds (L.centre s), L.paramGram_near s,
    ((L.patch s).continuousAt (L.centre s)).tendsto.eventually hk, h.local_pair s,
    h.eventually_match s] with t ht hd hc hp hm
  exact ⟨ht,hd,hc,hp.1,hm⟩

theorem Ordered.localPairs [T2Space M] [CompactSpace S] (h : N.Ordered T) :
    N.LocalPairs := by
  intro s
  let _ : T2Space S := L.embedding.t2Space
  obtain ⟨O,hO,ho,hs⟩ := mem_nhds_iff.mp (show {t | N.Good s t} ∈ 𝓝 s from good_near h s)
  obtain ⟨U,hc,hu,hsub⟩ := exists_compact_subset ho hs
  have hg (x : U) : N.Good s x.val := hO (hsub x.property)
  choose σ hσ using fun x : U => (hg x).2.2.2.2
  refine ⟨U,mem_interior_iff_mem_nhds.mp hu,hc,σ,?_,?_⟩
  · intro i
    let f := fun b y => A.tangentChange (L.index s) i (L.embed y) (N.field s b y)
    have hf : ContinuousOn (fun w : U × Bool => f w.2 w.1.val)
        {z | L.embed z.1.val ∈ (A.coord i).source} := by
      intro z hz
      apply ContinuousAt.continuousWithinAt
      exact pair_continuousAt (f := f) (A.continuousAt_tangentChange
        (L.inside s (hg z.1).1) hz L.embedding.continuous.continuousAt ((hg z.1).2.2.2.1 z.2))
    refine hf.congr ?_
    intro z hz
    have he := (hσ z.1 z.2).eq_of_nhds
    dsimp only
    rw [← he]
    exact A.fderiv_tangentChange_comp (L.inside s (hg z.1).1)
      (L.inside _ (L.centre _)) hz _
  · have he : Continuous (fun z : U × Bool => N.traceIn s z.2 z.1.val) := by
      refine continuous_iff_continuousAt.mpr fun z => pair_continuousAt (f := N.traceIn s) ?_
      exact N.traceIn_continuous (hg z.1).1 (hg z.1).2.1 ((hg z.1).2.2.1 z.2)
    refine he.congr fun z => ?_
    exact N.traceIn_change (hg z.1).1 (hg z.1).2.1
      (((hg z.1).2.2.1 z.2).differentiableAt (by norm_num))
      (match_params (hg z.1).1 (hσ z.1 z.2))

end NormalGerms
end PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface
