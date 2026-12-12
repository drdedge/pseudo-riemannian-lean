import PseudoRiemannian.Matter.EnergyConditions.PenroseOrder
import PseudoRiemannian.Matter.EnergyConditions.PenroseOpen
import PseudoRiemannian.Matter.EnergyConditions.PenroseRayUnique

/-!
# Orthogonal departure and null corner rigidity

Two curves with timelike initial separation give a timelike chord.
Applied to a surface variation this forces orthogonality. Applied at a
joint of two lightlike arcs it forces proportional positive velocities.
-/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S}


variable {q : ℝ × X} {η : ℝ → ℝ × X} {u U : ℝ}
  {i : ι} {v : V}

private theorem departure_excludes (H : A.CausalLaws) (ht : A.TimelikeLines)
    (hc : A.ContinuousTimeCoframe) (ha : A.NullArc η u U) (hu : u < U)
    (hafter : A.Reaches (η U) q) (hi : η u ∈ (A.coord i).source)
    (c : ℝ → ℝ × X) (he : c 0 = η u) (hcont : ContinuousAt c 0)
    (hd : HasDerivAt (A.coord i ∘ c) v 0)
    (hne : ∀ᶠ r in 𝓝[>] (0 : ℝ), ¬ Relation.TransGen A.TimelikeStep (c r) q)
    (hf : (A.coframe i).IsFutureDirected (A.coord i (η u))
      (deriv (A.coord i ∘ η) u - v)) :
    ¬ (A.atlas.chart i).IsTimelike (A.coord i (η u)) (deriv (A.coord i ∘ η) u - v) := by
  intro hn
  let d := fun s : ℝ => η (u+s)
  have h0 : c 0 = d 0 := by simpa [d] using he
  obtain ⟨hη,hreg⟩ := ha u (left_mem_Icc.mpr hu.le)
  have hdc : ContinuousAt d 0 :=
    ContinuousAt.comp (f := fun t => u+t) (by simpa using hη)
      (continuousAt_const.add continuousAt_id)
  have hw := ((hreg i hi).1.differentiableAt (by norm_num)).hasDerivAt
  have hdv : HasDerivAt (A.coord i ∘ d) (deriv (A.coord i ∘ η) u) 0 :=
    HasDerivAt.comp_const_add (f := A.coord i ∘ η) u 0 (by simpa using hw)
  have hstep := A.timelike_chord ht hc h0 (by rw [he]; exact hi) hcont hdc hd hdv
    (by rw [he]; exact hn) (by rw [he]; exact hf)
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < U - u :=
    (gt_mem_nhds (sub_pos.mpr hu) : ∀ᶠ t in 𝓝 (0 : ℝ), t < U-u).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,hlt,hneg,hst⟩ :=
    (eventually_mem_nhdsWithin.and (hsmall.and (hne.and hstep))).exists
  have hr0 : 0 < r := hr
  have hmid : A.Reaches (d r) (η U) := ha.reaches (by linarith) (by linarith) le_rfl
  exact hneg (H.push_right (.single hst) (Relation.ReflTransGen.trans hmid hafter))

/-- The first tangent of any null departure toward a point outside the
chronological future is perpendicular to both surface directions. -/
theorem Surface.orthogonal_departure (L : Surface A S) (H : A.CausalLaws)
    (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (hq : q ∉ A.future (range L.embed)) (ha : A.NullArc η u U) (hu : u < U)
    (hafter : A.Reaches (η U) q) (s : S) (he : η u = L.embed s) (j : Fin 2) :
    (A.atlas.chart (L.index s)).inner (L.point s)
      (deriv (A.coord (L.index s) ∘ η) u) (L.tangent s s j) = 0 := by
  by_contra h
  have hi : η u ∈ (A.coord (L.index s)).source := by rw [he]; exact L.inside s (L.centre s)
  have hv := ((ha u (left_mem_Icc.mpr hu.le)).2 (L.index s) hi).2.2
  simp only [Function.comp_apply, he] at hv
  obtain ⟨a, hn, hf⟩ := timelike_tilt (A.coframe (L.index s)) (L.point_mem s)
    hv.1 hv.2 (show (A.atlas.chart (L.index s)).inner (L.point s)
      (L.tangent s s j) (L.tangent s s j) = 1 by simpa [point, tangent] using L.orthonormal s j j) h
  let e := L.patch s
  let z := e s
  let b : B := Pi.single j 1
  let w : ℝ → B := fun r => z + r • (a • b)
  have hw0 : w 0 = z := by simp [w]
  have hwd : HasDerivAt w (a • b) 0 := by
    simpa [w] using (((hasDerivAt_id' (0 : ℝ)).smul_const (a • b)).const_add z)
  have hz : z ∈ e.target := e.map_source (L.centre s)
  let c := L.embed ∘ e.symm ∘ w
  have h0 : c 0 = η u := by simp [c, hw0, z, e, he, L.centre s]
  have hd : HasDerivAt (A.coord (L.index s) ∘ c) (a • L.tangent s s j) 0 := by
    have hw : w 0 ∈ e.target := hw0.symm ▸ hz
    have hF := ((L.regular s).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt
      (by norm_num)
    have hd' := hF.hasFDerivAt.comp_hasDerivAt 0 hwd
    rw [map_smul, hw0] at hd'
    exact hd'
  have hcont : ContinuousAt c 0 :=
    L.embedding.continuous.continuousAt.comp
      ((e.continuousAt_symm (by rw [hw0]; exact hz)).comp hwd.continuousAt)
  exact departure_excludes H ht hc ha hu hafter hi c h0 hcont hd
    (Eventually.of_forall fun r htim => hq ⟨c r, ⟨_, rfl⟩, htim⟩)
    (by rw [he]; exact hf) (by rw [he]; exact hn)

/-- A bent null joint admits a timelike shortcut. Therefore a joint on
a chain that cannot be shortened must preserve its null direction. -/
theorem SplitAtlas.no_null_corner (H : A.CausalLaws)
    (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    {γ : ℝ → ℝ × X} {t T : ℝ} (hγ : A.NullArc γ 0 T)
    (ht0 : 0 < t) (htT : t ≤ T) (ha : A.NullArc η u U) (hu : u < U)
    (he : γ t = η u) (hi : γ t ∈ (A.coord i).source)
    (hafter : A.Reaches (η U) q) (hnot : ¬ Relation.TransGen A.TimelikeStep (γ 0) q) :
    ∃ c : ℝ, 0 < c ∧ deriv (A.coord i ∘ γ) t = c • deriv (A.coord i ∘ η) u := by
  let g := A.atlas.chart i
  let e := A.coframe i
  let x := A.coord i (γ t)
  let w := deriv (A.coord i ∘ γ) t
  let k := deriv (A.coord i ∘ η) u
  have hx : x ∈ g.domain := by
    change _ ∈ (A.atlas.chart i).domain
    rw [← A.target]
    exact (A.coord i).map_source hi
  obtain ⟨hct,hgt⟩ := hγ t ⟨ht0.le,htT⟩
  obtain ⟨hreg,_,hw,hfw⟩ := hgt i hi
  obtain ⟨_,_,hk,hfk⟩ := (ha u (left_mem_Icc.mpr hu.le)).2 i (he ▸ hi)
  change g.IsNull x w at hw
  change e.IsFutureDirected x w at hfw
  change g.IsNull (A.coord i (η u)) k at hk
  change e.IsFutureDirected (A.coord i (η u)) k at hfk
  rw [← he] at hk hfk
  refine parallel_null e hx hw hk hfw hfk (le_antisymm
    (e.futureCausal_inner_nonpos hx hw.isCausal hk.isCausal hfw hfk) ?_)
  by_contra! hneg
  let c := fun r : ℝ => γ (t-r)
  have h0 : c 0 = η u := by simpa [c] using he
  have hcont : ContinuousAt c 0 :=
    ContinuousAt.comp (f := fun r => t-r) (by simpa using hct)
      (continuousAt_const.sub continuousAt_id)
  have hd : HasDerivAt (A.coord i ∘ c) (-w) 0 :=
    HasDerivAt.comp_const_sub (f := A.coord i ∘ γ) t 0
      (by simpa [w] using (hreg.differentiableAt (by norm_num)).hasDerivAt)
  have hne : ∀ᶠ r in 𝓝[>] (0 : ℝ), ¬ Relation.TransGen A.TimelikeStep (c r) q := by
    have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < t :=
      (gt_mem_nhds ht0 : ∀ᶠ r in 𝓝 (0 : ℝ), r < t).filter_mono nhdsWithin_le_nhds
    filter_upwards [hsmall, self_mem_nhdsWithin] with r h1 h2
    have hr : 0 < r := h2
    exact fun hcq => hnot (H.push_left (hγ.reaches le_rfl (sub_nonneg.mpr h1.le)
      (by linarith)) hcq)
  have hsum : g.IsTimelike x (k+w) := by
    change g.inner x (fun j => k j + w j) (fun j => k j + w j) < 0
    rw [g.inner_add_left, g.inner_add_right, g.inner_add_right, g.inner_symm hx k w]
    change g.inner x w w = 0 at hw
    change g.inner x k k = 0 at hk
    change g.inner x w k < 0 at hneg
    linarith
  exact departure_excludes H ht hc ha hu hafter (he ▸ hi : η u ∈ (A.coord i).source)
    c h0 hcont hd hne (by rw [← he, sub_neg_eq_add]; exact hfk.add hfw)
    (by rw [← he, sub_neg_eq_add]; exact hsum)

end PseudoRiemannian.Penrose
