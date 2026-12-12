import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicMatchBase
import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicReparam

/-! # Matching the observer-normalized pairs on overlapping surface patches -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface

open Filter
open scoped Topology Matrix

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A : SpacetimeAtlas M ι}
  {S : Type*} [TopologicalSpace S] {L : A.EventSurface S} {T : A.TimelikeField}
  {s t y : S} {v : V}

private theorem IsRay.normal_param (hv : L.IsRay T s y v) (z : B) :
    (A.atlas.chart (L.index s)).inner (A.coord (L.index s) (L.embed y)) v
      (fderiv ℝ (L.param s) (L.patch s y) z) = 0 := by
  have hz : z = z 0 • Pi.single 0 1 + z 1 • Pi.single 1 1 := by
    ext j
    fin_cases j <;> simp
  have hn (i : Fin 2) : (A.atlas.chart (L.index s)).inner (A.coord (L.index s) (L.embed y))
      v (fderiv ℝ (L.param s) (L.patch s y) (Pi.single i 1)) = 0 := hv.2.2.1 i
  rw [hz, map_add, map_smul, map_smul]
  let g := A.atlas.chart (L.index s)
  let x := A.coord (L.index s) (L.embed y)
  have hadd (a b : V) : g.inner x v (a + b) = g.inner x v a + g.inner x v b :=
    g.inner_add_right x v a b
  have hsmul (r : ℝ) (a : V) : g.inner x v (r • a) = r * g.inner x v a :=
    g.inner_smul_right x r v a
  rw [hadd, hsmul, hsmul, hn, hn, mul_zero, mul_zero, add_zero]

/-- Transport preserves normalization by the global observer. The reverse change
of parameters expresses every new tangent in the old tangent plane. -/
theorem IsRay.transport (hv : L.IsRay T s y v) (hs : y ∈ (L.patch s).source)
    (ht : y ∈ (L.patch t).source) (hr : ContDiffAt ℝ 2 (L.reparam t s) (L.patch t y)) :
    L.IsRay T t y (A.tangentChange (L.index s) (L.index t) (L.embed y) v) := by
  have hi := L.inside s hs
  have hj := L.inside t ht
  let w := A.tangentChange (L.index s) (L.index t) (L.embed y) v
  let g := A.atlas.chart (L.index t)
  let x := A.coord (L.index t) (L.embed y)
  have hnull : g.IsNull x w := (A.tangentChange_inner hi hj v v).trans hv.1
  have hnorm : g.inner x w (T.val (L.index t) x) = -1 := by
    unfold x
    rw [← T.change _ _ _ hi hj]
    exact (A.tangentChange_inner hi hj _ _).trans hv.2.2.2
  refine ⟨hnull, ?_, ?_, hnorm⟩
  · have hne : w ≠ 0 := by
      intro h
      rw [h] at hnorm
      simp [MetricField.inner] at hnorm
    obtain ⟨htime, hf⟩ := T.future _ _ (A.coord_mem_domain hj)
    exact (SplitAtlas.null_future_iff_inner_neg _ (A.coord_mem_domain hj) hnull hne htime hf).mpr
      (hnorm.trans_lt (by norm_num))
  · intro i
    have he := L.reparam_tangent_at ht hs hr (Pi.single i 1)
    rw [L.param_apply ht, ← A.tangentChange_eq_fderiv hj hi] at he
    rw [← A.tangentChange_inner hj hi, A.tangentChange_inverse hi hj]
    change (A.atlas.chart (L.index s)).inner (A.coord (L.index s) (L.embed y)) v
      (A.tangentChange _ _ _ (fderiv ℝ (L.param t) (L.patch t y) (Pi.single i 1))) = 0
    rw [← he]
    exact hv.normal_param _

namespace NormalGerms

variable {N : L.NormalGerms}

/-- At each sufficiently close centre, one permutation works on an entire germ. -/
theorem Ordered.eventually_match (h : N.Ordered T) (s : S) :
    ∀ᶠ t in 𝓝 s, ∃ σ : Equiv.Perm Bool, ∀ b,
      (fun y => A.tangentChange (L.index s) (L.index t) (L.embed y) (N.field s b y))
        =ᶠ[𝓝 t] N.field t (σ b) := by
  filter_upwards [(L.patch s).open_source.mem_nhds (L.centre s),
    eventually_eventually_nhds.mpr (h.local_pair s), L.reparam_smooth_near s] with t hs hp hr
  have hi := L.inside s hs
  have hj := L.inside t (L.centre t)
  have ht := h.local_pair t
  refine match_continuous_pair (a := N.field t)
    (c := fun b y => A.tangentChange (L.index s) (L.index t) (L.embed y) (N.field s b y))
    ht.self_of_nhds.1 (fun b => A.continuousAt_tangentChange hi hj
      L.embedding.continuous.continuousAt (hp.self_of_nhds.1 b)) ht.self_of_nhds.2.1 ?_ ?_
  · intro b c hbc
    have he := congrArg (A.tangentChange (L.index t) (L.index s) (L.embed t)) hbc
    simp only [A.tangentChange_inverse hi hj] at he
    exact hp.self_of_nhds.2.1 he
  · have hu := ((L.patch t).continuousAt (L.centre t)).tendsto
    filter_upwards [hp, ht, (L.patch s).open_source.mem_nhds hs,
      (L.patch t).open_source.mem_nhds (L.centre t), hu.eventually (hr.eventually (by norm_num))]
      with y hy hz hys hyt hry
    intro b
    exact (hz.2.2 _).mp (((hy.2.2 _).mpr ⟨b, rfl⟩).transport hys hyt hry)

/-- Read the matching germ in the reference parameters for differentiation. -/
theorem match_params (h : t ∈ (L.patch s).source) {b c : Bool}
    (hm : (fun y => A.tangentChange (L.index s) (L.index t) (L.embed y) (N.field s b y))
      =ᶠ[𝓝 t] N.field t c) :
    (N.field t c ∘ (L.patch t).symm) ∘ L.reparam s t =ᶠ[𝓝 (L.patch s t)]
      fun u => jacobian (A.atlas.transition (L.index s) (L.index t)).toFun (L.param s u) *ᵥ
        (N.field s b ∘ (L.patch s).symm) u := by
  filter_upwards [(L.symm_tendsto h).eventually ((L.patch t).open_source.eventually_mem (L.centre t)),
    hm.comp_tendsto (L.symm_tendsto h)] with u hu he
  simp only [Function.comp_apply, reparam, (L.patch t).left_inv hu]
  exact he.symm

end NormalGerms
end PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface
