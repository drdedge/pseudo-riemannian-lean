import PseudoRiemannian.Matter.EnergyConditions.PenroseNextTubeAssembly
import PseudoRiemannian.Matter.EnergyConditions.PenroseSplitAtlas
import PseudoRiemannian.Matter.EnergyConditions.PenroseAdapted

/-! # Assembly of finitely many coordinate tubes along an embedded arc -/

namespace PseudoRiemannian.Penrose

open Set Filter Topology FermiJet
open scoped ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*}
  {u : ℕ → ℝ} {n : ℕ} {γ : ℝ → M}

omit [TopologicalSpace M] in
private theorem concat_germs (p : ℕ → V → M) (hu : Monotone u)
    (hj : ∀ i, i + 1 < n → p i =ᶠ[𝓝 (axis (u (i + 1)))] p (i + 1)) :
    ∃ f : V → M, ∀ i < n, ∀ t ∈ Icc (u i) (u (i + 1)), f =ᶠ[𝓝 (axis t)] p i := by
  induction n with
  | zero => exact ⟨p 0, fun i hi => by omega⟩
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      refine ⟨p 0, fun i hi _ _ => ?_⟩
      rw [show i = 0 by omega]
    obtain ⟨f,hf⟩ := ih fun i hi => hj i (by omega)
    have he : f =ᶠ[𝓝 (axis (u k))] p k := by
      have h := hf (k-1) (by omega)
      have g := hj (k-1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h g
      exact (h _ ⟨hu (by omega),le_rfl⟩).trans g
    let q (x : V) := if x 0 ≤ u k then f x else p k x
    have heq : q =ᶠ[𝓝 (axis (u k))] f := by
      filter_upwards [he] with x hx
      simp [q, hx]
    refine ⟨q, fun i hi t ht => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · apply EventuallyEq.trans _ (hf i h t ht)
      rcases (ht.2.trans (hu h)).lt_or_eq with hlt | rfl
      · have ho : IsOpen {x : V | x 0 < u k} := isOpen_lt (continuous_apply 0) continuous_const
        filter_upwards [ho.mem_nhds (show axis t ∈ _ from by simpa using hlt)] with x hx
        exact ite_eq_left (le_of_lt hx)
      · exact heq
    · rcases ht.1.lt_or_eq with hlt | h
      · have ho : IsOpen {x : V | u i < x 0} := isOpen_lt continuous_const (continuous_apply 0)
        filter_upwards [ho.mem_nhds (show axis t ∈ _ from by simpa using hlt)] with x hx
        exact ite_eq_right (not_le_of_gt hx)
      · rw [← h]
        exact heq.trans he

private theorem cover_intervals (hn : 0 < n)
    {t : ℝ} (ht : t ∈ Icc (u 0) (u n)) :
    ∃ i < n, t ∈ Icc (u i) (u (i+1)) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases le_or_gt (u k) t with h | h
    · exact ⟨k, Nat.lt_succ_self _, h, ht.2⟩
    have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact h.not_ge ht.1)
    obtain ⟨i,hi,hx⟩ := ih hk ⟨ht.1,h.le⟩
    exact ⟨i,by omega,hx⟩

/-- Only the neighbouring germs at each cut must coincide. The resulting
chart retains every prescribed germ, including both sides of each cut. -/
theorem exists_chain_eventTube [T2Space M] (p : ℕ → OpenPartialHomeomorph V M)
    (hu : Monotone u) (hn : 0 < n) (hi : InjOn γ (Icc (u 0) (u n)))
    (hp : ∀ i < n, ∀ t ∈ Icc (u i) (u (i+1)),
      axis t ∈ (p i).source ∧ p i (axis t) = γ t)
    (hj : ∀ i, i + 1 < n → ⇑(p i) =ᶠ[𝓝 (axis (u (i + 1)))] ⇑(p (i + 1))) :
    ∃ e : OpenPartialHomeomorph V M, ∃ ε > 0,
      (∀ t ∈ Icc (u 0) (u n), Metric.ball (axis t) ε ⊆ e.source ∧ e (axis t) = γ t) ∧
      ∀ i < n, ∀ t ∈ Icc (u i) (u (i+1)), ⇑e =ᶠ[𝓝 (axis t)] ⇑(p i) := by
  obtain ⟨f,hf⟩ := concat_germs (fun i => p i) hu hj
  have he (t : ℝ) (ht : t ∈ Icc (u 0) (u n)) : f (axis t) = γ t := by
    obtain ⟨i,hi',hx⟩ := cover_intervals hn ht
    exact (hf i hi' t hx).eq_of_nhds.trans (hp i hi' t hx).2
  let K := axis '' Icc (u 0) (u n)
  have hk : IsCompact K := isCompact_Icc.image continuous_axis
  have hin : InjOn f K := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ h
    rw [he _ ha,he _ hb] at h
    exact congrArg axis (hi ha hb h)
  have hl : IsLocalHomeomorphOn f K := by
    apply IsLocalHomeomorphOn.mk
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨i,hi',hx⟩ := cover_intervals hn ht
    obtain ⟨U,hU,ho,htU⟩ := mem_nhds_iff.mp (hf i hi' t hx)
    refine ⟨(p i).restr U, ?_, ?_⟩
    · rw [(p i).restr_source' _ ho]
      exact ⟨(hp i hi' t hx).1, htU⟩
    · intro x hx'
      rw [(p i).restr_source' _ ho] at hx'
      exact hU hx'.2
  obtain ⟨e,hke,_,hE⟩ := exists_compact_tube hk hin hl (U := univ) univ_mem
  obtain ⟨ε,hε,hb⟩ := lebesgue_number_lemma_of_metric (c := fun _ : Unit => e.source)
    hk (fun _ => e.open_source) (hke.trans (subset_iUnion (fun _ : Unit => e.source) ()))
  refine ⟨e,ε,hε,fun t ht => ⟨(hb _ (mem_image_of_mem _ ht)).choose_spec,
    (congrFun hE _).trans (he t ht)⟩,?_⟩
  rw [hE]
  exact hf

namespace SpacetimeAtlas

variable {A : SpacetimeAtlas M ι} {i j : ι}

/-- The jet and the ambient coordinates represent the same part of the arc. -/
def RepresentsJet (A : SpacetimeAtlas M ι) (i : ι) (F : FermiJet (A.atlas.chart i))
    (γ : ℝ → M) (K : Set ℝ) : Prop :=
  K ⊆ F.I ∧ MapsTo γ K (A.coord i).source ∧ EqOn F.c (A.coord i ∘ γ) K

private theorem RepresentsJet.inj {F : FermiJet (A.atlas.chart i)} {K : Set ℝ}
    (h : A.RepresentsJet i F γ K) (hi : InjOn γ K) : InjOn F.c K :=
  fun _ hs _ ht he => hi hs ht
    ((A.coord i).injOn (h.2.1 hs) (h.2.1 ht) ((h.2.2 hs).symm.trans (he.trans (h.2.2 ht))))

private theorem jet_same {g h : MetricField 4} {F : FermiJet g} {G : FermiJet h}
    {W : Set V} (ho : IsOpen W) (hw : W ⊆ G.strip) (hm : MapsTo G.tube W h.domain)
    (hd : ∀ x ∈ W, (jacobian G.tube x).det ≠ 0)
    (e : ChartTransition h g) (hg : g.IsSmooth 1) (hh : h.IsSmooth 1)
    {t : ℝ} (ht : t ∈ F.I) (hs : axis t ∈ W) (hy : G.c t ∈ e.overlap)
    (hc : F.c t = e.toFun (G.c t))
    (hE : F.E t = jacobian e.toFun (G.c t) * G.E t) :
    TubeSameJet F.tube (e.toFun ∘ G.tube) (axis t) := by
  let m := h.pullback G.tube W ho hm hd
  let d : ChartTransition m h := ⟨G.tube,W,ho,Subset.rfl,hm,G.regular_tube.mono hw,hd,
    fun _ _ => rfl⟩
  let q := tubeTransitionComp d e
  have hp : G.tube (axis t) ∈ e.overlap := by rwa [G.tube_axis]
  have hq : axis t ∈ q.overlap := ⟨hs,hp⟩
  have ht' : t ∈ G.I := by simpa [FermiJet.strip] using hw hs
  refine TubeSameJet.of_covariantHessian (g := g) ?_ ?_
    (F.tube_axis_nonsingular_covariant ht).2 ?_
  · simpa [Function.comp_apply] using hc
  · have he := differentiableAt_of_contDiffOn e.isOpen_overlap hp (by norm_num) e.smooth
    have hu := differentiableAt_of_contDiffOn G.open_strip (G.axis_mem ht') (by norm_num)
      G.regular_tube
    rw [show jacobian (e.toFun ∘ G.tube) (axis t) =
        jacobian e.toFun (G.tube (axis t)) * jacobian G.tube (axis t) from by
      ext a j
      change partialDeriv j (fun y => e.toFun (G.tube y) a) _ = _
      rw [partialDeriv_comp j ((differentiableAt_pi.mp he) a) hu, Matrix.mul_apply]
      exact Finset.sum_congr rfl (fun k _ => mul_comm _ _),
      F.jacobian_axis ht, G.jacobian_axis ht', G.tube_axis]
    exact hE
  · intro a i j
    have hq' := q.jacobian_christoffel hq hg a i j
    have hz : (∑ k, jacobian q.toFun (axis t) a k * m.christoffel k i j (axis t)) = 0 := by
      unfold m
      exact Finset.sum_eq_zero fun k _ => by rw [G.pullback_zero hh ho hw hm hd hs k i j, mul_zero]
    rw [hz, add_comm] at hq'
    exact hq'.symm

theorem jet_congr {f g q : V → V} {x : V}
    (h : f =ᶠ[𝓝 x] g) (hj : TubeSameJet g q x) : TubeSameJet f q x := by
  have hd : jacobian f =ᶠ[𝓝 x] jacobian g := by
    filter_upwards [eventually_eventually_nhds.mpr h] with y hy
    ext a b
    have he : (fun z => f z a) =ᶠ[𝓝 y] (fun z => g z a) :=
      hy.mono fun z hz => congrFun hz a
    unfold jacobian partialDeriv
    rw [he.fderiv_eq]
  refine ⟨h.eq_of_nhds.trans hj.value, hd.eq_of_nhds.trans hj.first, ?_⟩
  intro a i j
  have he : (fun z => jacobian f z a j) =ᶠ[𝓝 x] (fun z => jacobian g z a j) :=
    hd.mono fun z hz => congrArg (fun m => m a j) hz
  rw [← hj.second a i j]
  unfold partialDeriv
  rw [he.fderiv_eq]

private theorem event_germ {f : V → V} {x : V} {p : M}
    (hi : p ∈ (A.coord i).source) (hj : p ∈ (A.coord j).source)
    (hf : ContinuousAt f x) (hx : f x = A.coord j p) :
    (A.coord i).symm ∘ (A.atlas.transition j i).toFun ∘ f =ᶠ[𝓝 x] (A.coord j).symm ∘ f := by
  have ht : Tendsto f (𝓝 x) (𝓝 (A.coord j p)) := hx ▸ hf.tendsto
  have hj' := (A.coord j).map_source hj
  have hc := ((A.coord j).symm.continuousAt hj').tendsto.comp ht
  rw [(A.coord j).left_inv hj] at hc
  filter_upwards [ht.eventually ((A.coord j).open_target.eventually_mem hj'),
    hc.eventually ((A.coord i).open_source.eventually_mem hi)] with y hy hy'
  have e := A.change j i _ ((A.coord j).map_target hy) hy'
  rw [(A.coord j).right_inv hy] at e
  exact (congrArg (A.coord i).symm e).trans ((A.coord i).left_inv hy')

/-- A single step can be taken anywhere on the parameter line. The chart
agreement required at its right end follows from the event atlas laws. -/
theorem exists_jet_step {a b : ℝ} (hab : a < b) (hi : InjOn γ (Icc a b))
    {F : FermiJet (A.atlas.chart i)} {G : FermiJet (A.atlas.chart j)}
    (hF : A.RepresentsJet i F γ (Icc a b)) (hG : A.RepresentsJet j G γ (Icc a b))
    (hE : ∀ t ∈ Icc a b, F.E t = jacobian (A.atlas.transition j i).toFun (G.c t) * G.E t) :
    ∃ S : OpenPartialHomeomorph V M,
      (⇑S =ᶠ[𝓝 (axis a)] (A.coord i).symm ∘ F.tube) ∧
      (⇑S =ᶠ[𝓝 (axis b)] (A.coord j).symm ∘ G.tube) ∧
      ∀ t ∈ Icc a b, axis t ∈ S.source ∧ S (axis t) = γ t ∧
        ContDiffAt ℝ 3 (A.coord i ∘ S) (axis t) ∧
        TubeSameJet (A.coord i ∘ S) F.tube (axis t) := by
  obtain ⟨D,_,hv,hw,hm,hd,_⟩ := G.tube_neighbourhood isCompact_Icc hG.1 (hG.inj hi)
  let e := A.atlas.transition j i
  let W := D.source ∩ G.tube ⁻¹' e.overlap
  have hW : IsOpen W :=
    (G.regular_tube.mono hw).continuousOn.isOpen_inter_preimage D.open_source e.isOpen_overlap
  have he (t) (ht : t ∈ Icc a b) : G.c t ∈ e.overlap ∧ F.c t = e.toFun (G.c t) := by
    rw [hG.2.2 ht, hF.2.2 ht]
    exact ⟨A.overlap j i _ (hG.2.1 ht) (hF.2.1 ht),
      (A.change j i _ (hG.2.1 ht) (hF.2.1 ht)).symm⟩
  have hU : axis '' Icc a b ⊆ F.strip ∩ W := by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨F.axis_mem (hF.1 ht), hv (mem_image_of_mem _ ht), ?_⟩
    change G.tube (axis t) ∈ e.overlap
    rw [G.tube_axis]
    exact (he t ht).1
  have hj : ∀ x ∈ axis '' Icc a b, TubeSameJet F.tube (e.toFun ∘ G.tube) x := by
    rintro _ ⟨t,ht,rfl⟩
    have hg (k : ι) : (A.atlas.chart k).IsSmooth 1 :=
      fun r s => (A.atlas.smooth_chart k r s).of_le (by norm_num)
    exact jet_same D.open_source hw hm hd e (hg i) (hg j) (hF.1 ht)
      (hv (mem_image_of_mem _ ht)) (he t ht).1 (he t ht).2 (hE t ht)
  have hf : InjOn F.tube (axis '' Icc a b) := by
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ h
    rw [F.tube_axis,F.tube_axis] at h
    exact congrArg axis (hF.inj hi hs ht h)
  have htgt : MapsTo F.tube (axis '' Icc a b) (A.coord i).target := by
    rintro _ ⟨t,ht,rfl⟩
    rw [F.tube_axis, A.target]
    exact F.inside (hF.1 ht)
  have hn : ∀ x ∈ axis '' Icc a b, (jacobian F.tube x).det ≠ 0 := by
    rintro _ ⟨t,ht,rfl⟩
    exact (F.tube_axis_nonsingular_covariant (hF.1 ht)).1
  obtain ⟨l,hal,hlb⟩ := exists_between hab
  obtain ⟨r,hlr,hrb⟩ := exists_between hlb
  obtain ⟨J,ε,hε,hball,_,ht,_,hJ,_,hl,hr,hjet⟩ :=
    exists_timeSplice_tube hlr (F.open_strip.inter hW) (A.coord i).open_target
      isCompact_Icc hU (F.regular_tube.mono inter_subset_left)
      (e.smooth.comp (G.regular_tube.mono (fun _ hx => hw hx.2.1)) (fun _ hx => hx.2.2))
      htgt hf hn hj
  let S := J.trans (A.coord i).symm
  have hS (t) (ht' : t ∈ Icc a b) : axis t ∈ S.source := by
    have hx := hball t ht' (Metric.mem_ball_self hε)
    exact ⟨hx,ht (J.map_source hx)⟩
  refine ⟨S,?_,?_,?_⟩
  · have ho : IsOpen {x : V | x 0 < l} := isOpen_lt (continuous_apply 0) continuous_const
    filter_upwards [ho.mem_nhds (show axis a ∈ {x : V | x 0 < l} by simpa using hal)] with x hx
    exact congrArg (A.coord i).symm (hl hx)
  · have hb : b ∈ Icc a b := ⟨hab.le,le_rfl⟩
    have hg := event_germ (hF.2.1 hb) (hG.2.1 hb)
      (G.regular_tube.continuousOn.continuousAt (G.open_strip.mem_nhds (G.axis_mem (hG.1 hb))))
      ((G.tube_axis b).trans (hG.2.2 hb))
    have ho : IsOpen {x : V | r < x 0} := isOpen_lt continuous_const (continuous_apply 0)
    filter_upwards [ho.mem_nhds (show axis b ∈ {x : V | r < x 0} by simpa using hrb),hg] with x hx h
    exact (congrArg (A.coord i).symm (hr hx)).trans h
  · intro t ht'
    have hv' := hS t ht'
    have hj' := hjet _ (mem_image_of_mem _ ht')
    have ha : A.coord i ∘ S =ᶠ[𝓝 (axis t)] ⇑J := by
      filter_upwards [J.open_source.mem_nhds hv'.1] with x hx
      exact (A.coord i).right_inv (ht (J.map_source hx))
    refine ⟨hv',?_, (hJ.contDiffAt (J.open_source.mem_nhds hv'.1)).congr_of_eventuallyEq ha,
      jet_congr ha hj'⟩
    exact (congrArg (A.coord i).symm
      (hj'.value.trans ((F.tube_axis t).trans (hF.2.2 ht')))).trans
      ((A.coord i).left_inv (hF.2.1 ht'))

/-- Successive jets need only represent the arc on their shared subinterval
and have matching frames there. No global ambient chart or pre-existing
tube, nor any off-axis agreement of the original jets, is required. -/
theorem exists_spliced_eventTube [T2Space M] (c : ℕ → ι)
    (F : ∀ k, FermiJet (A.atlas.chart (c k)))
    (hu : StrictMono u) (hn : 0 < n) (hi : InjOn γ (Icc (u 0) (u n)))
    (hf : ∀ k < n, let K := Icc (u k) (u (k+1))
      A.RepresentsJet (c k) (F k) γ K ∧ A.RepresentsJet (c (k+1)) (F (k+1)) γ K ∧
      ∀ t ∈ K, (F k).E t =
        jacobian (A.atlas.transition (c (k+1)) (c k)).toFun ((F (k+1)).c t) * (F (k+1)).E t) :
    ∃ e : OpenPartialHomeomorph V M, ∃ ε > 0,
      (∀ t ∈ Icc (u 0) (u n), Metric.ball (axis t) ε ⊆ e.source ∧ e (axis t) = γ t) ∧
      (⇑e =ᶠ[𝓝 (axis (u 0))] (A.coord (c 0)).symm ∘ (F 0).tube) ∧
      (⇑e =ᶠ[𝓝 (axis (u n))] (A.coord (c n)).symm ∘ (F n).tube) ∧
      ∀ k < n, ∀ t ∈ Icc (u k) (u (k+1)),
        ContDiffAt ℝ 3 (A.coord (c k) ∘ e) (axis t) ∧
        TubeSameJet (A.coord (c k) ∘ e) (F k).tube (axis t) := by
  classical
  have H (k : ℕ) (hk : k < n) :=
    exists_jet_step (hu (Nat.lt_succ_self k))
      (hi.mono (Icc_subset_Icc (hu.monotone (Nat.zero_le k)) (hu.monotone hk)))
      (hf k hk).1 (hf k hk).2.1 (hf k hk).2.2
  have : Nonempty (OpenPartialHomeomorph V M) := ⟨(H 0 hn).choose⟩
  have H' := H
  choose! p hp using H'
  have hjoin (k : ℕ) (hk : k+1 < n) :
      ⇑(p k) =ᶠ[𝓝 (axis (u (k+1)))] ⇑(p (k+1)) :=
    (hp k (by omega)).2.1.trans (hp (k+1) hk).1.symm
  obtain ⟨e,ε,hε,hb,he⟩ := exists_chain_eventTube p hu.monotone hn hi
    (fun k hk t ht => ⟨((hp k hk).2.2 t ht).1, ((hp k hk).2.2 t ht).2.1⟩) hjoin
  refine ⟨e,ε,hε,hb,?_,?_,?_⟩
  · exact (he 0 hn _ (left_mem_Icc.mpr (hu (Nat.lt_succ_self 0)).le)).trans (hp 0 hn).1
  · have hk : n-1 < n := by omega
    have h := he (n-1) hk
    have g := (hp (n-1) hk).2.1
    rw [Nat.sub_add_cancel hn] at h g
    rw [show (n-1).succ = n by omega] at g
    exact (h _ (right_mem_Icc.mpr (hu hk).le)).trans g
  intro k hk t ht
  have h : A.coord (c k) ∘ e =ᶠ[𝓝 (axis t)] A.coord (c k) ∘ p k :=
    (he k hk t ht).mono fun x hx => congrArg (A.coord (c k)) hx
  obtain ⟨_,_,hs,hj⟩ := (hp k hk).2.2 t ht
  exact ⟨hs.congr_of_eventuallyEq h, jet_congr h hj⟩

/-- The axis follows the arc; the coordinate two-jet is of Fermi type on
a two-sided neighbourhood of every parameter, including the endpoints. -/
def SplicedTube (A : SpacetimeAtlas M ι) (γ : ℝ → M) (T : ℝ)
    (e : OpenPartialHomeomorph V M) : Prop :=
  (∀ t ∈ Icc 0 T, e (axis t) = γ t) ∧
  ∀ t ∈ Icc 0 T, ∀ᶠ u in 𝓝 t, axis u ∈ e.source ∧
    ∃ (i : ι) (F : FermiJet (A.atlas.chart i)), u ∈ F.I ∧
      e (axis u) ∈ (A.coord i).source ∧ TubeSameJet (A.coord i ∘ e) F.tube (axis u)

private theorem flat_of_jet {e : OpenPartialHomeomorph V M}
    (hr : ∀ y ∈ e.source, e y ∈ (A.coord j).source ∧ A.coord j (e y) = y)
    {t : ℝ} (ht : axis t ∈ e.source)
    {F : FermiJet (A.atlas.chart i)} (ht' : t ∈ F.I)
    (hi : e (axis t) ∈ (A.coord i).source) (hj : TubeSameJet (A.coord i ∘ e) F.tube (axis t)) :
    axis t ∈ (A.atlas.chart j).domain ∧
      ∀ a b c, (A.atlas.chart j).christoffel a b c (axis t) = 0 := by
  let τ := A.atlas.transition j i
  have hx : axis t ∈ τ.overlap := by
    have h := A.overlap j i _ (hr _ ht).1 hi
    rwa [(hr _ ht).2] at h
  have hg : τ.toFun =ᶠ[𝓝 (axis t)] A.coord i ∘ e := by
    filter_upwards [e.open_source.mem_nhds ht, (e.continuousAt ht).eventually
      ((A.coord i).open_source.eventually_mem hi)] with y hy hy'
    have h := A.change j i _ (hr y hy).1 hy'
    rwa [(hr y hy).2] at h
  refine ⟨τ.subset_domain hx, fun a b c => ?_⟩
  have h1 : (A.atlas.chart i).IsSmooth 1 :=
    fun k l => (A.atlas.smooth_chart i k l).of_le (by norm_num)
  rw [MetricField.christoffel_eq_of_eqOn (g₂ := τ.pullbackMetric)
    τ.isOpen_overlap hx τ.isometry a b c]
  exact F.splice_pullback_christoffel_zero ht' τ.isOpen_overlap hx h1 τ.smooth
    τ.mapsTo τ.det_ne_zero (jet_congr hg hj) a b c

theorem SplicedTube.adapted {X : Type*} [TopologicalSpace X]
    {e : OpenPartialHomeomorph V M} {d : (ℝ × X) ≃ₜ M} {δ : ℝ → ℝ × X} {T : ℝ}
    (hs : A.SplicedTube (d ∘ δ) T e) (hT : 0 < T) (h : (A.pullback d).NullArc δ 0 T)
    (j : ι) (hr : ∀ y ∈ e.source, e y ∈ (A.coord j).source ∧ A.coord j (e y) = y) :
    (A.pullback d).Adapted δ T := by
  let B := A.pullback d
  let g := A.atlas.chart j
  let P (u : ℝ) := axis u ∈ g.domain ∧ ∀ a b c, g.christoffel a b c (axis u) = 0
  have hp (t) (ht : t ∈ Icc 0 T) : ∀ᶠ u in 𝓝 t, P u := by
    filter_upwards [hs.2 t ht] with u hu
    obtain ⟨hu,i,F,hI,hi,hj⟩ := hu
    exact flat_of_jet hr hu hI hi hj
  have hcoord (t) (ht : t ∈ Icc 0 T) :
      δ t ∈ (B.coord j).source ∧ B.coord j (δ t) = axis t := by
    have hh := hr _ ((hs.2 t ht).self_of_nhds.1)
    rw [hs.1 t ht] at hh
    exact hh
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hd := ((h 0 h0).2 j (hcoord 0 h0).1).1.differentiableAt (by norm_num)
  have hv : deriv (B.coord j ∘ δ) 0 = (Pi.single 0 1 : V) :=
    (uniqueDiffOn_Icc hT 0 h0).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt
      ((axis_hasDerivAt 0).hasDerivWithinAt.congr (fun t ht => (hcoord _ ht).2)
        (hcoord 0 h0).2)
  have hline (t : ℝ) : B.coord j (δ 0) + t • deriv (B.coord j ∘ δ) 0 = axis t := by
    rw [(hcoord 0 h0).2, hv]
    ext k
    simp [axis, Pi.single_apply, mul_ite]
  refine ⟨j,fun t ht => (hcoord t ht).1,fun t ht => (hcoord t ht).2.trans (hline t).symm,?_⟩
  intro t ht
  have hm : g.IsSmooth 1 := fun k l => (A.atlas.smooth_chart j k l).of_le (by norm_num)
  have hc : g.val (axis t) = g.val (axis 0) :=
    constant_metric_axis g (convex_Icc 0 T) (fun u hu => (hp u hu).self_of_nhds.1) hm
      (fun u hu => (hp u hu).self_of_nhds.2) h0 ht
  obtain ⟨r,hr',hrP⟩ := Metric.mem_nhds_iff.mp (hp t ht)
  filter_upwards [Metric.ball_mem_nhds t hr'] with u hu
  rw [hline, (hcoord 0 h0).2]
  exact ⟨(constant_metric_axis g (convex_ball t r) (fun _ hv => (hrP hv).1) hm
    (fun _ hv => (hrP hv).2) (Metric.mem_ball_self hr') hu).trans hc, (hrP hu).2⟩

private theorem jet_near_end {e : OpenPartialHomeomorph V M} {a : ℝ}
    {F : FermiJet (A.atlas.chart i)} (ha : a ∈ F.I) (he : axis a ∈ e.source)
    (hg : ⇑e =ᶠ[𝓝 (axis a)] (A.coord i).symm ∘ F.tube) :
    ∀ᶠ u in 𝓝 a, axis u ∈ e.source ∧
      ∃ (j : ι) (G : FermiJet (A.atlas.chart j)), u ∈ G.I ∧
        e (axis u) ∈ (A.coord j).source ∧ TubeSameJet (A.coord j ∘ e) G.tube (axis u) := by
  have hdom : F.tube (axis a) ∈ (A.coord i).target := by
    rw [F.tube_axis, A.target]
    exact F.inside ha
  have h : A.coord i ∘ e =ᶠ[𝓝 (axis a)] F.tube := by
    filter_upwards [hg, (F.regular_tube.continuousOn.continuousAt
      (F.open_strip.mem_nhds (F.axis_mem ha))).eventually
      ((A.coord i).open_target.eventually_mem hdom)] with y hy hy'
    exact (congrArg (A.coord i) hy).trans ((A.coord i).right_inv hy')
  have hc := (continuous_axis.continuousAt (x := a)).tendsto
  filter_upwards [hc.eventually (eventually_eventually_nhds.mpr h), hc.eventually hg,
    hc.eventually (e.open_source.eventually_mem he), F.isOpen_I.eventually_mem ha]
      with u hu hu' hmem hI
  refine ⟨hmem,i,F,hI,?_,jet_congr hu ⟨rfl,rfl,fun _ _ _ => rfl⟩⟩
  change e (axis u) = (A.coord i).symm (F.tube (axis u)) at hu'
  rw [hu']
  apply (A.coord i).map_target
  rw [F.tube_axis, A.target]
  exact F.inside hI

/-- At every point of the axis there is an existing event chart in which
the assembled map is C³ with nonsingular derivative. -/
def RegularAxis (A : SpacetimeAtlas M ι) (T : ℝ) (e : OpenPartialHomeomorph V M) : Prop :=
  ∀ t ∈ Icc 0 T, ∃ i, e (axis t) ∈ (A.coord i).source ∧
    ContDiffAt ℝ 3 (A.coord i ∘ e) (axis t) ∧
    (jacobian (A.coord i ∘ e) (axis t)).det ≠ 0

/-- The unchanged outer germs supply two-sided data at the endpoints
without requiring the given arc to extend beyond the closed interval. -/
theorem exists_splicedTube [T2Space M] (c : ℕ → ι)
    (F : ∀ k, FermiJet (A.atlas.chart (c k))) {T : ℝ}
    (hu : StrictMono u) (hn : 0 < n) (hi : InjOn γ (Icc (u 0) (u n)))
    (h0 : u 0 = 0) (hT : u n = T)
    (hf : ∀ k < n, let K := Icc (u k) (u (k+1))
      A.RepresentsJet (c k) (F k) γ K ∧ A.RepresentsJet (c (k+1)) (F (k+1)) γ K ∧
      ∀ t ∈ K, (F k).E t =
        jacobian (A.atlas.transition (c (k+1)) (c k)).toFun ((F (k+1)).c t) * (F (k+1)).E t) :
    ∃ e, A.SplicedTube γ T e ∧ A.RegularAxis T e := by
  obtain ⟨e,ε,hε,hb,hl,hr',hj⟩ := exists_spliced_eventTube c F hu hn hi hf
  have ha : A.RegularAxis T e := by
    intro t ht
    have hmem : t ∈ Icc (u 0) (u n) := ⟨h0.le.trans ht.1, ht.2.trans hT.ge⟩
    obtain ⟨k,hk,hk'⟩ := cover_intervals hn hmem
    refine ⟨c k,?_,(hj k hk t hk').1,?_⟩
    · rw [(hb t hmem).2]
      exact (hf k hk).1.2.1 hk'
    · rw [(hj k hk t hk').2.first]
      exact ((F k).tube_axis_nonsingular_covariant ((hf k hk).1.1 hk')).1
  refine ⟨e,⟨fun t ht => (hb t ⟨h0.le.trans ht.1, ht.2.trans hT.ge⟩).2, ?_⟩,ha⟩
  intro t ht
  rcases (h0.le.trans ht.1).lt_or_eq with hl' | hl'
  · rcases (ht.2.trans hT.ge).lt_or_eq with hu' | hu'
    · filter_upwards [Ioo_mem_nhds hl' hu'] with r hr
      have hmem : r ∈ Icc (u 0) (u n) := Ioo_subset_Icc_self hr
      obtain ⟨k,hk,hk'⟩ := cover_intervals hn hmem
      refine ⟨(hb r hmem).1 (Metric.mem_ball_self hε),c k,F k,(hf k hk).1.1 hk',?_,
        (hj k hk r hk').2⟩
      rw [(hb r hmem).2]
      exact (hf k hk).1.2.1 hk'
    · rw [hu']
      have hk : n-1 < n := by omega
      have h := (hf (n-1) hk).2.1.1
      rw [Nat.sub_add_cancel hn] at h
      exact jet_near_end (h (right_mem_Icc.mpr (hu hk).le))
        ((hb _ (right_mem_Icc.mpr (hu hn).le)).1 (Metric.mem_ball_self hε)) hr'
  · rw [← hl']
    exact jet_near_end ((hf 0 hn).1.1 (left_mem_Icc.mpr (hu (Nat.lt_succ_self 0)).le))
      ((hb _ (left_mem_Icc.mpr (hu hn).le)).1 (Metric.mem_ball_self hε)) hl

end SpacetimeAtlas
end PseudoRiemannian.Penrose
