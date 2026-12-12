import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicPair
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextBundleLocal

namespace PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface

open Set Filter
open scoped Topology ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A : SpacetimeAtlas M ι}
  {S : Type*} [TopologicalSpace S] (L : A.EventSurface S) (T : A.TimelikeField)

private theorem ray_pair (s : S) :
    ∃ F : Bool → B → V, (∀ b, ContDiffAt ℝ 1 (F b) (L.patch s s)) ∧
      ∀ᶠ y in 𝓝 s, Function.Injective (fun b => F b (L.patch s y)) ∧
        ∀ v, L.IsRay T s y v ↔ ∃ b, F b (L.patch s y) = v := by
  let p := A.coord (L.index s) ∘ L.embed ∘ (L.patch s).symm
  let u := L.patch s s
  let g := A.atlas.chart (L.index s)
  let D (i : Fin 2) (y : B) := fderiv ℝ p y (Pi.single i 1)
  have he : p u = L.point s := by
    simp [p, u, point, (L.patch s).left_inv (L.centre s)]
  have hp : ContDiffAt ℝ 2 p u := (L.regular s).contDiffAt
    ((L.patch s).open_target.mem_nhds ((L.patch s).map_source (L.centre s)))
  have hp' := hp.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hx : p u ∈ g.domain := by
    rw [he]
    exact A.coord_mem_domain (L.inside s (L.centre s))
  have hg : g.IsSmooth 1 := fun i j =>
    (A.atlas.smooth_chart (L.index s) i j).of_le (by norm_num)
  have hD (i : Fin 2) : ContDiffAt ℝ 1 (D i) u :=
    (hp.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const
  have h₀ : ∀ i j, g.inner (p u) (D i u) (D j u) = if i = j then 1 else 0 := by
    intro i j
    rw [he]
    exact L.orthonormal s i j
  have hT : ContDiffAt ℝ 1 (T.val (L.index s) ∘ p) u :=
    (((T.contDiffOn (L.index s)).contDiffAt (g.isOpen_domain.mem_nhds hx)).comp u hp).of_le
      (by norm_num)
  obtain ⟨E, hE, hold⟩ := NormalizedNull.locally_orthonormal_screen hg hp' hx hD h₀
  obtain ⟨a, b, ha, hb, hpair⟩ := NormalizedNull.locally_normalized_pair
    (A.coframe (L.index s)) hg hp' hx hE (hold.mono fun _ hz => hz.1) hT
    ((hp.continuousAt.eventually (g.isOpen_domain.eventually_mem hx)).mono
      fun _ hy => T.future _ _ hy)
  refine ⟨fun c => if c then b else a, ?_, ?_⟩
  · intro c
    cases c
    · exact ha
    · exact hb
  have hpatch : Tendsto (L.patch s) (𝓝 s) (𝓝 u) :=
    (L.patch s).continuousAt (L.centre s)
  filter_upwards [(L.patch s).open_source.eventually_mem (L.centre s),
    hpatch.eventually hold, hpatch.eventually hpair] with y hy ho hpw
  obtain ⟨v,w,hv,hw,hne,hall⟩ := hpw
  have hxy : A.coord (L.index s) (L.embed y) = p (L.patch s y) := by
    simp [p, (L.patch s).left_inv hy]
  have hr (z : V) : L.IsRay T s y z ↔
      ∃ k : NormalizedNull g (p (L.patch s y)) (A.coframe (L.index s))
        (fun i => E i (L.patch s y)) (T.val (L.index s) (p (L.patch s y))), k.val = z := by
    unfold IsRay
    rw [hxy]
    constructor
    · rintro ⟨hn,hf,hd,ht⟩
      exact ⟨⟨z, hn, hf, (ho.2 z).mp hd, ht⟩, rfl⟩
    · rintro ⟨k,rfl⟩
      exact ⟨k.property.1, k.property.2.1, (ho.2 _).mpr k.property.2.2.1, k.property.2.2.2⟩
  have hab : a (L.patch s y) ≠ b (L.patch s y) :=
    fun h => hne (Subtype.ext (hv.trans (h.trans hw.symm)))
  constructor
  · intro c d h
    cases c <;> cases d
    · rfl
    · exact (hab h).elim
    · exact (hab h.symm).elim
    · rfl
  intro z
  rw [hr]
  constructor
  · rintro ⟨k,rfl⟩
    rcases hall k with rfl | rfl
    · exact ⟨false,hv.symm⟩
    · exact ⟨true,hw.symm⟩
  · rintro ⟨c,rfl⟩
    cases c
    · exact ⟨v,hv⟩
    · exact ⟨w,hw⟩

private theorem transverse_rays {s : S} {v w : V}
    (hv : L.IsRay T s s v) (hw : L.IsRay T s s w) (h : v ≠ w) :
    (A.atlas.chart (L.index s)).inner (L.point s) v w < 0 := by
  have hx := A.coord_mem_domain (L.inside s (L.centre s))
  let e := A.coframe (L.index s)
  refine lt_of_le_of_ne (e.futureCausal_inner_nonpos hx hv.1.isCausal hw.1.isCausal
    hv.2.1 hw.2.1) ?_
  intro ho
  obtain ⟨r,_,hr⟩ := parallel_null e hx hv.1 hw.1 hv.2.1 hw.2.1 ho
  let R := NormalizedNull (A.atlas.chart (L.index s)) (L.point s) e (L.tangent s s)
    (T.val (L.index s) (L.point s))
  let a : R := ⟨v,hv⟩
  let b : R := ⟨w,hw⟩
  exact h (congrArg Subtype.val (NormalizedNull.eq_of_smul a b (r := r) hr).1)

/-- The local ordering can be chosen independently at each patch centre. -/
theorem exists_ordered : ∃ N : L.NormalGerms, N.Ordered T := by
  classical
  choose F hF hp using L.ray_pair T
  let k (s : S) (b : Bool) (y : S) := F s b (L.patch s y)
  let f (s : S) (b : Bool) (y : S) := if L.IsRay T s y (k s b y) then k s b y else 0
  have he (s : S) : ∀ᶠ y in 𝓝 s, ∀ b, f s b y = k s b y := by
    filter_upwards [hp s] with y hy b
    exact ite_eq_left ((hy.2 _).mpr ⟨b,rfl⟩)
  have hs (s : S) (b : Bool) : ContDiffAt ℝ 1 (f s b ∘ (L.patch s).symm) (L.patch s s) := by
    apply (hF s b).congr_of_eventuallyEq
    have hu := (L.patch s).map_source (L.centre s)
    have ht : Tendsto (L.patch s).symm (𝓝 (L.patch s s)) (𝓝 s) := by
      simpa only [(L.patch s).left_inv (L.centre s)] using
        ((L.patch s).symm.continuousAt hu).tendsto
    filter_upwards [ht.eventually (he s), (L.patch s).open_target.eventually_mem hu] with u hu' h
    simp only [Function.comp_apply, hu' b, k, (L.patch s).right_inv h]
  have hr (s : S) (b : Bool) : L.IsRay T s s (f s b s) :=
    ((hp s).self_of_nhds.2 _).mpr ⟨b, ((he s).self_of_nhds b).symm⟩
  have hn (s : S) (b : Bool) (y : S) : L.IsRay T s y (f s b y) ∨ f s b y = 0 := by
    unfold f
    split
    · exact Or.inl (by assumption)
    · exact Or.inr rfl
  let N : L.NormalGerms := {
    field := f
    diff := fun s b μ => (contDiffAt_pi.mp (hs s b) μ).differentiableAt (by norm_num)
    null := by
      intro s b y _
      rcases hn s b y with h | h
      · exact h.1
      · simp [h, MetricField.IsNull, MetricField.inner]
    future := fun s b => (hr s b).2.1
    nonzero := fun s b => (hr s b).2.1.ne_zero
    transverse := by
      intro s b
      apply L.transverse_rays T (hr s b) (hr s (!b))
      rw [(he s).self_of_nhds b, (he s).self_of_nhds (!b)]
      exact (hp s).self_of_nhds.1.ne (by cases b <;> decide)
    normal := by
      intro s b y _ i
      rcases hn s b y with h | h
      · exact h.2.2.1 i
      · simp [h, MetricField.inner] }
  refine ⟨N,hs,?_⟩
  intro s
  have hcont (b : Bool) : ∀ᶠ y in 𝓝 s, ContinuousAt (k s b) y := by
    have ht := (L.patch s).continuousAt (L.centre s)
    filter_upwards [ht.tendsto.eventually ((hF s b).eventually (by simp)),
      (L.patch s).open_source.eventually_mem (L.centre s)] with y hy h
    exact hy.continuousAt.comp ((L.patch s).continuousAt h)
  filter_upwards [hp s, eventually_eventually_nhds.mpr (he s),
    eventually_all.mpr hcont] with y hy he' hc
  change (∀ b, ContinuousAt (f s b) y) ∧ Function.Injective (fun b => f s b y) ∧
    ∀ v, L.IsRay T s y v ↔ ∃ b, f s b y = v
  constructor
  · intro b
    exact (hc b).congr_of_eventuallyEq (he'.mono fun _ h => h b)
  simp only [he'.self_of_nhds]
  exact hy

end PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface
