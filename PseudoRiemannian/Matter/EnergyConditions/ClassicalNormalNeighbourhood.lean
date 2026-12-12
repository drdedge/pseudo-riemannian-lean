import PseudoRiemannian.Matter.EnergyConditions.ClassicalConfinement
import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicLift
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextTransport

/-!
# Local limits of timelike chains in a normal neighbourhood

The radial vector at the **terminal** point of an affine segment from x to y
is minus the logarithm of x at y. Its squared length is the signed squared
geodesic interval. The endpoint form of the Gauss lemma makes this interval
nonincreasing along a future timelike curve while its radial vector is future
timelike. This rules out a first exit from the open future cone, including
an exit at its vertex. The closed cone then controls limits of endpoints.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology
open scoped ContDiff

local notation "V" => (Fin 4 → ℝ)

/-- Local normal coordinate data for one metric chart. The vector R x y
is the terminal velocity on the affine parameter interval [0,1]. The last
field is the endpoint first variation of the signed squared interval. -/
structure NormalPatch (g : MetricField 4) (D : Set V) where
  isOpen : IsOpen D
  domain : D ⊆ g.domain
  R : V → V → V
  continuous : ContinuousOn (fun z : V × V => R z.1 z.2) (D ×ˢ D)
  diagonal : ∀ x ∈ D, R x x = 0
  linearization : ∀ x ∈ D, HasFDerivAt (R x) (ContinuousLinearMap.id ℝ V) x
  radial : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∃ c : ℝ → V,
    c 0 = x ∧ c 1 = y ∧ deriv c 1 = R x y ∧ g.IsGeodesic c (Icc 0 1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 c t ∧ deriv c t ≠ 0
  gauss : ∀ x ∈ D, ∀ (c : ℝ → V) (t : ℝ), c t ∈ D → DifferentiableAt ℝ c t →
    HasDerivAt (fun s => g.inner (c s) (R x (c s)) (R x (c s)))
      (2 * g.inner (c t) (R x (c t)) (deriv c t)) t

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

/-- Every event lies in a chart with normal data on an open patch. -/
def HasNormalNeighbourhoods : Prop :=
  ∀ p : M, ∃ i, p ∈ (A.coord i).source ∧ ∃ D : Set V,
    A.coord i p ∈ D ∧ Nonempty (NormalPatch (A.atlas.chart i) D)


private theorem no_first_exit {a b : ℝ} (hab : a ≤ b) {E T : ℝ → ℝ}
    (he : ContinuousOn E (Icc a b)) (ht : ContinuousOn T (Icc a b))
    (h0 : E a < 0 ∧ 0 < T a)
    (hne : ∀ t ∈ Icc a b, E t < 0 → T t ≠ 0)
    (hd : ∀ t ∈ Icc a b, E t < 0 → 0 < T t →
      DifferentiableAt ℝ E t ∧ deriv E t ≤ 0) :
    E b < 0 ∧ 0 < T b := by
  let B := {t | t ∈ Icc a b ∧ 0 ≤ E t} ∪ {t | t ∈ Icc a b ∧ T t ≤ 0}
  have closed : IsClosed B :=
    (isClosed_Icc.isClosed_le continuousOn_const he).union
      (isClosed_Icc.isClosed_le ht continuousOn_const)
  have sub : B ⊆ Icc a b := fun _ h => h.elim And.left And.left
  have good (t) (h : t ∈ Icc a b) (hn : t ∉ B) : E t < 0 ∧ 0 < T t :=
    ⟨lt_of_not_ge fun h' => hn (.inl ⟨h,h'⟩), lt_of_not_ge fun h' => hn (.inr ⟨h,h'⟩)⟩
  apply good b (right_mem_Icc.mpr hab)
  intro hb
  obtain ⟨s,hs,hle⟩ := (isCompact_Icc.of_isClosed_subset closed sub).exists_isLeast ⟨b,hb⟩
  have hsub := Icc_subset_Icc_right (b := a) (sub hs).2
  have hder (t) (h : t ∈ interior (Icc a s)) : DifferentiableAt ℝ E t ∧ deriv E t ≤ 0 := by
    have hh := hsub (interior_subset h)
    rw [interior_Icc] at h
    have hg := good t hh (fun h' => h.2.not_ge (hle h'))
    exact hd t hh hg.1 hg.2
  have hm := antitoneOn_of_deriv_nonpos (convex_Icc a s) (he.mono hsub)
    (fun t h => (hder t h).1.differentiableWithinAt) (fun t h => (hder t h).2)
  have neg (t) (h : t ∈ Icc a s) : E t < 0 :=
    (hm (left_mem_Icc.mpr (sub hs).1) h h.1).trans_lt h0.1
  rcases hs with h | h
  · exact (neg s (right_mem_Icc.mpr h.1.1)).not_ge h.2
  obtain ⟨t, hts, hz⟩ := intermediate_value_Icc' h.1.1 (ht.mono hsub)
    (show (0 : ℝ) ∈ Icc (T s) (T a) from ⟨h.2,h0.2.le⟩)
  exact hne t (hsub hts) (neg t hts) hz

variable {i : ι} {D : Set V}

private noncomputable def timeRow (i : ι) (x v : V) : ℝ :=
  ∑ μ, (A.coframe i).coframe x 0 μ * v μ

private theorem timeRow_cont (hc : A.ContinuousTimeCoframe) {Z : Type*} [TopologicalSpace Z]
    {S : Set Z} {u v : Z → V} (hu : ContinuousOn u S) (hv : ContinuousOn v S)
    (hm : MapsTo u S (A.atlas.chart i).domain) :
    ContinuousOn (fun z => A.timeRow i (u z) (v z)) S := by
  unfold timeRow
  exact continuousOn_finsetSum _ fun μ _ =>
    ((hc i μ).comp hu hm).mul ((continuous_apply μ).comp_continuousOn hv)

private theorem timeRow_ne {x v : V} (hx : x ∈ (A.atlas.chart i).domain)
    (hv : (A.atlas.chart i).IsCausal x v) (hne : v ≠ 0) : A.timeRow i x v ≠ 0 := by
  rcases ((A.atlas.chart i).isCausal_iff_timelike_or_null _ _).mp hv with h | h
  · intro he
    unfold timeRow at he
    unfold MetricField.IsTimelike at h
    rw [(A.coframe i).inner_eq_frame hx, he, neg_zero, zero_mul, zero_add] at h
    exact h.not_ge (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  exact SplitAtlas.null_time_ne_zero (A.coframe i) hx h hne

private theorem energy_cont {Z : Type*} [TopologicalSpace Z] {S : Set Z} {u v : Z → V}
    (hu : ContinuousOn u S) (hv : ContinuousOn v S)
    (hm : MapsTo u S (A.atlas.chart i).domain) :
    ContinuousOn (fun z => (A.atlas.chart i).inner (u z) (v z) (v z)) S := by
  unfold MetricField.inner
  have hv' (μ : Fin 4) := (continuous_apply μ).comp_continuousOn hv
  exact continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ =>
    ((((A.atlas.smooth_chart i μ ν).continuousOn.comp hu hm).mul (hv' μ)).mul (hv' ν))

variable (P : NormalPatch (A.atlas.chart i) D)

private def RadialFuture (x y : V) : Prop :=
  (A.atlas.chart i).IsTimelike y (P.R x y) ∧ (A.coframe i).IsFutureDirected y (P.R x y)

private theorem radial_initial (hc : A.ContinuousTimeCoframe)
    {c : ℝ → V} {a b : ℝ} (hab : a < b) (ha : c a ∈ D)
    (hd : DifferentiableAt ℝ c a) (hn : (A.atlas.chart i).IsTimelike (c a) (deriv c a))
    (hf : (A.coframe i).IsFutureDirected (c a) (deriv c a)) :
    ∃ t ∈ Icc a b, A.RadialFuture P (c a) (c t) := by
  have hx : c a ∈ (A.coord i).target := by rw [A.target]; exact P.domain ha
  obtain ⟨ε,hε,W,hW,hw,hcone⟩ := A.future_cone_nhds hc (i := i) hx hn hf
  have hR : HasDerivAt (P.R (c a) ∘ c) (deriv c a) a :=
    (P.linearization _ ha).comp_hasDerivAt a hd.hasDerivAt
  have hev : ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a b ∧ c t ∈ Metric.ball (c a) ε ∧
      slope (P.R (c a) ∘ c) a t ∈ W :=
    (show ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a b from Ioo_mem_nhdsGT hab).and
      (Filter.Eventually.and (nhdsWithin_le_nhds (hd.continuousAt (Metric.ball_mem_nhds _ hε)))
        ((hasDerivAt_iff_tendsto_slope_left_right.mp hR).2 (hW.mem_nhds hw)))
  obtain ⟨t,ht,ht',ht''⟩ := hev.exists
  obtain ⟨_,hn',hf'⟩ := hcone _ ht' _ ht''
  have he : (fun μ => (t - a) * slope (P.R (c a) ∘ c) a t μ) = P.R (c a) (c t) := by
    change (t - a) • slope (P.R (c a) ∘ c) a t = _
    rw [slope_def_module, smul_inv_smul₀ (sub_ne_zero.mpr ht.1.ne'), Function.comp_apply,
      Function.comp_apply, P.diagonal _ ha, sub_zero]
  exact ⟨t,⟨ht.1.le,ht.2.le⟩,he ▸ hn'.smul (sub_ne_zero.mpr ht.1.ne'),
    he ▸ hf'.smul (sub_pos.mpr ht.1)⟩

private theorem radial_step (hc : A.ContinuousTimeCoframe)
    {x : V} (hx : x ∈ D) {c : ℝ → V} {a b : ℝ} (hab : a < b) (hm : MapsTo c (Icc a b) D)
    (hd : ∀ t ∈ Icc a b, DifferentiableAt ℝ c t ∧
      (A.atlas.chart i).IsTimelike (c t) (deriv c t) ∧
      (A.coframe i).IsFutureDirected (c t) (deriv c t))
    (hs : x = c a ∨ A.RadialFuture P x (c a)) :
    A.RadialFuture P x (c b) := by
  obtain ⟨s,hs',h0⟩ : ∃ s ∈ Icc a b, A.RadialFuture P x (c s) := by
    rcases hs with rfl | h
    · obtain ⟨hd',hn,hf⟩ := hd a (left_mem_Icc.mpr hab.le)
      exact A.radial_initial P hc hab hx hd' hn hf
    exact ⟨a,left_mem_Icc.mpr hab.le,h⟩
  have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs'.1
  have hcon : ContinuousOn c (Icc s b) :=
    fun t ht => (hd t (hsub ht)).1.continuousAt.continuousWithinAt
  have hR : ContinuousOn (fun t => P.R x (c t)) (Icc s b) :=
    P.continuous.comp (continuousOn_const.prodMk hcon) (fun _ h => ⟨hx,hm (hsub h)⟩)
  have hdom : MapsTo c (Icc s b) (A.atlas.chart i).domain := fun _ h => P.domain (hm (hsub h))
  refine no_first_exit hs'.2 (A.energy_cont hcon hR hdom) (A.timeRow_cont hc hcon hR hdom)
    h0 ?_ ?_
  · intro t ht hn
    have h : (A.atlas.chart i).IsTimelike (c t) (P.R x (c t)) := hn
    exact A.timeRow_ne (hdom ht) h.isCausal h.ne_zero
  intro t ht hn hf
  have h : (A.atlas.chart i).IsTimelike (c t) (P.R x (c t)) := hn
  obtain ⟨hd',hn',hf'⟩ := hd t (hsub ht)
  have hG := P.gauss x hx c t (hm (hsub ht)) hd'
  exact ⟨hG.differentiableAt, hG.deriv.trans_le (mul_nonpos_of_nonneg_of_nonpos
    zero_le_two ((A.coframe i).futureCausal_inner_nonpos (hdom ht) h.isCausal hn'.isCausal hf hf'))⟩

private theorem radial_reaches (ho : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe)
    {x y : V} (hx : x ∈ D) (hy : y ∈ D)
    (hn : (A.atlas.chart i).IsCausal y (P.R x y)) (hf : 0 ≤ A.timeRow i y (P.R x y)) :
    A.Reaches ((A.coord i).symm x) ((A.coord i).symm y) := by
  by_cases he : x = y
  · subst y
    exact .refl
  obtain ⟨c,hx',hy',hv,hg,hreg⟩ := P.radial x hx y hy he
  let g := A.atlas.chart i
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hne : P.R x y ≠ 0 := hv ▸ (hreg 1 h1).2
  have hpos := hf.lt_of_ne (A.timeRow_ne (P.domain hy) hn hne).symm
  have hm : MapsTo c (Icc 0 1) g.domain := fun _ h => (hg _ h).1
  have hnorm (t : ℝ) (ht : t ∈ Icc 0 1) :
      g.curveNormSq c t = g.inner (c t) (deriv c t) (deriv c t) := by
    have hd := ((hreg t ht).1.differentiableAt (by norm_num)).hasDerivAt
    have h (j : Fin 4) : curveVel c j t = deriv c t j := (hasDerivAt_pi.mp hd j).deriv
    simp only [MetricField.curveNormSq, MetricField.inner, h]
  have hE (t : ℝ) (ht : t ∈ Icc 0 1) :
      g.inner (c t) (deriv c t) (deriv c t) = g.inner y (P.R x y) (P.R x y) := by
    have h := g.geodesic_normSq_const (convex_Icc 0 1)
      (fun j k => (A.atlas.smooth_chart i j k).of_le (by norm_num))
      (fun r hr μ => contDiffAt_pi.mp (hreg r hr).1 μ) hg ht h1
    rwa [hnorm _ ht, hnorm _ h1, hy', hv] at h
  have hvel : ContinuousOn (deriv c) (Icc 0 1) := by
    intro t ht
    exact (((hreg t ht).1.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))).continuousAt.continuousWithinAt
  have hcon : ContinuousOn c (Icc 0 1) :=
    fun t ht => (hreg t ht).1.continuousAt.continuousWithinAt
  have hT := A.timeRow_cont hc hcon hvel (i := i) hm
  have hfuture (t) (ht : t ∈ Icc 0 1) :
      (A.coframe i).IsFutureDirected (c t) (deriv c t) := by
    change 0 < A.timeRow i (c t) (deriv c t)
    by_contra! h
    have hp : 0 ≤ A.timeRow i (c 1) (deriv c 1) := by rw [hy', hv]; exact hpos.le
    have hsub : Icc t 1 ⊆ Icc 0 1 := Icc_subset_Icc_left ht.1
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc ht.2 (hT.mono hsub)
      (show (0 : ℝ) ∈ Icc (A.timeRow i (c t) (deriv c t)) (A.timeRow i (c 1) (deriv c 1))
        from ⟨h,hp⟩)
    exact A.timeRow_ne (i := i) (hm (hsub hs)) ((hE s (hsub hs)).trans_le hn)
      (hreg s (hsub hs)).2 hs'
  rw [← hx', ← hy']
  rcases (g.isCausal_iff_timelike_or_null _ _).mp hn with hneg | hnull
  · let γ := (A.coord i).symm ∘ c
    refine .single (.inl ⟨γ,0,1,zero_lt_one,rfl,rfl,?_⟩)
    intro t ht
    have htr : c t ∈ (A.coord i).target := by rw [A.target]; exact hm ht
    have hγ : ContinuousAt γ t := ((A.coord i).continuousAt_symm htr).comp
      (hreg t ht).1.continuousAt
    have heq : A.coord i ∘ γ =ᶠ[𝓝 t] c := by
      filter_upwards [(hreg t ht).1.continuousAt ((A.coord i).open_target.mem_nhds htr)] with s hs
      exact (A.coord i).right_inv hs
    apply A.futureTimelikeAt_of_chart ho (i := i) hγ ((A.coord i).map_target htr)
    · exact ((hreg t ht).1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).congr_of_eventuallyEq heq
    · rw [heq.deriv_eq, show A.coord i (γ t) = c t from heq.eq_of_nhds]
      exact (hE t ht).trans_lt hneg
    · rw [heq.deriv_eq, show A.coord i (γ t) = c t from heq.eq_of_nhds]
      exact hfuture t ht
  exact A.reaches_of_chart_null ho zero_lt_one hm (fun t ht => (hreg t ht).1)
    (fun t ht => (hg t ht).2) (fun t ht => (hE t ht).trans hnull) hfuture

private theorem radial_chain (hc : A.ContinuousTimeCoframe) {K : Set M}
    (hK : K ⊆ (A.coord i).source ∩ A.coord i ⁻¹' D) {p q : M}
    (h : Relation.TransGen (A.TimelikeStepIn K) p q) :
    p ∈ K ∧ q ∈ K ∧ A.RadialFuture P (A.coord i p) (A.coord i q) := by
  have step {u v z : M} (huv : A.TimelikeStepIn K u v) (hz : z = u ∨
      (z ∈ K ∧ A.RadialFuture P (A.coord i z) (A.coord i u))) :
      z ∈ K ∧ v ∈ K ∧ A.RadialFuture P (A.coord i z) (A.coord i v) := by
    obtain ⟨γ,a,b,hab,rfl,rfl,hm,hγ⟩ := huv
    have hk : z ∈ K := hz.elim (fun he => he.symm ▸ hm (left_mem_Icc.mpr hab.le)) And.left
    refine ⟨hk,hm (right_mem_Icc.mpr hab.le),A.radial_step P hc (hK hk).2
      (c := A.coord i ∘ γ) hab (fun _ ht => (hK (hm ht)).2) ?_
      (hz.imp (congrArg (A.coord i)) And.right)⟩
    intro t ht
    obtain ⟨h1,h2,h3⟩ := (hγ t ht).2 i (hK (hm ht)).1
    exact ⟨h1.differentiableAt one_ne_zero,h2,h3⟩
  induction h with
  | single h => exact step h (.inl rfl)
  | tail _ h ih => exact step h (.inr ⟨ih.1,ih.2.2⟩)

/-- A compact set inside a normal patch admits the local endpoint limit
theorem. No causal convexity of the compact set is needed. -/
theorem localTimelikeClosure_of_normal [T2Space M] (ho : A.ConsistentTimeOrientation)
    (hc : A.ContinuousTimeCoframe) (hn : A.HasNormalNeighbourhoods) :
    A.LocalTimelikeClosure := by
  intro x
  obtain ⟨j,hx,U,hxU,⟨N⟩⟩ := hn x
  let e := A.coord j
  refine ⟨e.source ∩ e ⁻¹' U, inter_mem (e.open_source.mem_nhds hx)
    (e.continuousAt hx (N.isOpen.mem_nhds hxU)),?_⟩
  intro K hK hsub
  let u := fun z : M × M => e z.1
  let v := fun z : M × M => e z.2
  let w := fun z : M × M => N.R (u z) (v z)
  have hsrc : K ⊆ e.source := hsub.trans inter_subset_left
  have hu : ContinuousOn u (K ×ˢ K) :=
    e.continuousOn.comp continuousOn_fst fun _ h => hsrc h.1
  have hv : ContinuousOn v (K ×ˢ K) :=
    e.continuousOn.comp continuousOn_snd fun _ h => hsrc h.2
  have hw : ContinuousOn w (K ×ˢ K) :=
    N.continuous.comp (hu.prodMk hv) fun _ h => ⟨(hsub h.1).2,(hsub h.2).2⟩
  have hdom : MapsTo v (K ×ˢ K) (A.atlas.chart j).domain := fun _ h => N.domain (hsub h.2).2
  have hclosed := (hK.prod hK).isClosed
  have hE := hclosed.isClosed_le (A.energy_cont (i := j) hv hw hdom) (continuousOn_const (c := 0))
  have hT := hclosed.isClosed_le (continuousOn_const (c := 0)) (A.timeRow_cont (i := j) hc hv hw hdom)
  let B := {z : M × M | Relation.TransGen (A.TimelikeStepIn K) z.1 z.2}
  have hlim := closure_minimal (s := B) (by
    intro z hz
    obtain ⟨hp,hq,he,ht⟩ := A.radial_chain N hc hsub hz
    exact ⟨⟨⟨hp,hq⟩,he.isCausal⟩,⟨hp,hq⟩,le_of_lt ht⟩) (hE.inter hT)
  rintro ⟨p,q⟩ h
  obtain ⟨⟨⟨hp,hq⟩,he⟩,_,ht⟩ := hlim h
  have hr := A.radial_reaches N ho hc (hsub hp).2 (hsub hq).2 he ht
  rwa [e.left_inv (hsrc hp),e.left_inv (hsrc hq)] at hr



/-- A nonconstant affine segment has no stationary point. Its velocity and
the zero field solve the same parallel transport equation, so agreement at
one point would imply agreement on the entire interval. -/
theorem geodesic_velocity_ne_zero {g : MetricField 4} (hg : g.IsSmooth 2) {c : ℝ → V}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 c t)
    (hgeo : g.IsGeodesic c (Icc 0 1)) (hne : c 0 ≠ c 1)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : deriv c t ≠ 0 := by
  intro hz
  have hm : MapsTo c (Icc 0 1) g.domain := fun _ h => (hgeo _ h).1
  have h1 : g.IsSmooth 1 := fun j k => (hg j k).of_le (by norm_num)
  have he : EqOn (deriv c) (fun _ => (0 : V)) (Icc 0 1) := by
    refine matrix_solution_unique (parallelCoeff_continuousOn h1 hm hc)
      (fun s hs => velocity_parallel (hc s hs) (hgeo s hs).2) ?_ ht hz
    intro s _
    rw [Matrix.mulVec_zero]
    exact hasDerivAt_const s 0
  have hd (s) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt c 0 s :=
    ((hc s hs).differentiableAt (by norm_num)).hasDerivAt.congr_deriv (he hs)


  apply hne
  funext μ
  have hμ (s) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun r => c r μ) 0 s :=
    hasDerivAt_pi.mp (hd s hs) μ
  have hle : ‖c 1 μ - c 0 μ‖ ≤ (0 : ℝ) * ‖(1 : ℝ) - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun r => c r μ)
      (fun s hs => by simpa using (hμ s hs).hasFDerivAt.hasFDerivWithinAt)
      (fun _ _ => by simp) (convex_Icc (0 : ℝ) 1)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle.symm

end PseudoRiemannian.Penrose.SpacetimeAtlas
