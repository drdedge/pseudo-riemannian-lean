import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicCurveSection
import Mathlib.Topology.Order.AtTopBotIxx

/-! # Cauchy sets for piecewise timelike curves -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

/-- A parametrized timelike piece, with a positive affine change from its
given parameter to that of a curve with timelike germs at both ends. -/
def TimelikePieceOn (f : ℝ → M) (a b : ℝ) : Prop :=
  a < b ∧ ∃ (γ : ℝ → M) (m d : ℝ), 0 < m ∧
    (∀ t ∈ Icc a b, A.FutureTimelikeAt γ (m * t + d)) ∧
    EqOn f (fun t => γ (m * t + d)) (Icc a b)

/-- A continuous curve made of finitely many timelike pieces on each unit
interval. Cutting a locally finite subdivision at integer parameters gives
this form without changing the curve. -/
def PiecewiseTimelike (f : ℝ → M) : Prop :=
  Continuous f ∧ ∀ n : ℤ,
    Relation.ReflTransGen (A.TimelikePieceOn f) (n : ℝ) ((n : ℝ) + 1)

/-- Every inextendible future timelike piecewise C¹ curve crosses the set
exactly once. At either infinite end, inextendibility means the absence of
an endpoint limit in the spacetime. -/
def TimelikeCauchy (C : Set M) : Prop :=
  ∀ f : ℝ → M, A.PiecewiseTimelike f →
    (∀ x : M, ¬ Tendsto f atBot (𝓝 x)) → (∀ x : M, ¬ Tendsto f atTop (𝓝 x)) →
    ∃! t, f t ∈ C

private theorem TimelikePieceOn.before {f : ℝ → M} {a b s t : ℝ}
    (h : A.TimelikePieceOn f a b) (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) :
    A.Before (f s) (f t) := by
  obtain ⟨_,γ,m,d,hm,hγ,he⟩ := h
  refine .single ⟨γ,m*s+d,m*t+d,add_lt_add_left (mul_lt_mul_of_pos_left hst hm) d,
    (he ⟨hs,hst.le.trans ht⟩).symm,(he ⟨hs.trans hst.le,ht⟩).symm,?_⟩
  intro r hr
  have hr' : m * ((r - d) / m) = r - d := by field_simp
  have hsub : (r - d) / m ∈ Icc a b := by
    constructor
    · apply (le_div_iff₀ hm).2
      rw [mul_comm]
      linarith [mul_le_mul_of_nonneg_left hs hm.le, hr.1]
    · apply (div_le_iff₀ hm).2
      rw [mul_comm]
      linarith [mul_le_mul_of_nonneg_left ht hm.le, hr.2]
  convert hγ _ hsub using 1
  rw [hr']
  ring

private theorem pieceChain_le {f : ℝ → M} {a b : ℝ}
    (h : Relation.ReflTransGen (A.TimelikePieceOn f) a b) : a ≤ b := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans h.1.le

private theorem before_of_pieceChain {f : ℝ → M} {a b : ℝ}
    (h : Relation.ReflTransGen (A.TimelikePieceOn f) a b)
    {s t : ℝ} (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) : A.Before (f s) (f t) := by
  induction h generalizing s t with
  | refl => exact (hst.not_ge (ht.trans hs)).elim
  | @tail b c hab hbc ih =>
      rcases le_or_gt b s with hbs | hsb
      · exact TimelikePieceOn.before A hbc hbs hst ht
      rcases le_or_gt t b with htb | hbt
      · exact ih hs hst htb
      exact (ih hs hsb le_rfl).trans (TimelikePieceOn.before A hbc le_rfl hbt ht)

private theorem pieceChain_congr {f g : ℝ → M} {a b : ℝ}
    (h : Relation.ReflTransGen (A.TimelikePieceOn f) a b)
    (he : EqOn g f (Icc a b)) : Relation.ReflTransGen (A.TimelikePieceOn g) a b := by
  induction h with
  | refl => exact .refl
  | @tail b c hab hbc ih =>
      obtain ⟨hbc,γ,m,d,hm,hγ,he'⟩ := hbc
      refine .tail (ih (he.mono (Icc_subset_Icc_right hbc.le)))
        ⟨hbc,γ,m,d,hm,hγ,?_⟩
      exact (he.mono (Icc_subset_Icc_left (A.pieceChain_le hab))).trans he'

theorem PiecewiseTimelike.before {f : ℝ → M} (hf : A.PiecewiseTimelike f) :
    ∀ s t, s < t → A.Before (f s) (f t) := by
  have hchain (n m : ℤ) (hnm : n ≤ m) :
      Relation.ReflTransGen (A.TimelikePieceOn f) (n : ℝ) (m : ℝ) := by
    induction m, hnm using Int.leInduction with
    | base => exact .refl
    | succ m _ ih => exact ih.trans (by simpa only [Int.cast_add,Int.cast_one] using hf.2 m)
  intro s t hst
  have hs := Int.floor_le s
  have ht := Int.le_ceil t
  have hnm : ⌊s⌋ ≤ ⌈t⌉ := by exact_mod_cast hs.trans (hst.le.trans ht)
  exact A.before_of_pieceChain (hchain _ _ hnm) hs hst ht

theorem timelikeCauchy_of_cauchySection {C : Set M} (hC : CauchySection A.Before C) :
    A.TimelikeCauchy C :=
  fun f hf hp hfut => hC f hf.1 (PiecewiseTimelike.before A hf) hp hfut

private theorem exists_piece {p q : M} (h : A.TimelikeStep p q) :
    ∀ a b : ℝ, a < b → ∃ f : ℝ → M, ContinuousOn f (Icc a b) ∧ f a = p ∧ f b = q ∧
      Relation.ReflTransGen (A.TimelikePieceOn f) a b := by
  obtain ⟨γ,u,v,hu,hp,hq,hγ⟩ := h
  intro a b hab
  let m := (v-u)/(b-a)
  have hm : 0 < m := div_pos (sub_pos.mpr hu) (sub_pos.mpr hab)
  let r := fun t : ℝ => m * t + (u - m * a)
  have hra : r a = u := by dsimp [r]; ring
  have hrb : r b = v := by
    have hprod : m * (b-a) = v-u := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
    dsimp [r]
    linear_combination hprod
  have hr : StrictMono r := fun s t hst => add_lt_add_left (mul_lt_mul_of_pos_left hst hm) _
  have hmem (t : ℝ) (ht : t ∈ Icc a b) : r t ∈ Icc u v :=
    ⟨hra ▸ hr.monotone ht.1, hrb ▸ hr.monotone ht.2⟩
  refine ⟨γ ∘ r, ?_, by simpa only [Function.comp_apply,hra] using hp,
    by simpa only [Function.comp_apply,hrb] using hq, .single ⟨hab,γ,m,u-m*a,hm,?_,?_⟩⟩
  · have hc : ContinuousOn γ (Icc u v) := fun t ht => (hγ t ht).1.continuousWithinAt
    exact hc.comp (show Continuous r by unfold r; fun_prop).continuousOn hmem
  · exact fun t ht => hγ (r t) (hmem t ht)
  · exact fun _ _ => rfl

private theorem exists_pieceChain {p q : M} (h : A.Before p q) :
    ∀ a b : ℝ, a < b → ∃ f : ℝ → M, ContinuousOn f (Icc a b) ∧ f a = p ∧ f b = q ∧
      Relation.ReflTransGen (A.TimelikePieceOn f) a b := by
  induction h with
  | single h => exact A.exists_piece h
  | @tail p' q' _ h ih =>
      intro a b hab
      let c := (a+b)/2
      have hac : a < c := by dsimp [c]; linarith
      have hcb : c < b := by dsimp [c]; linarith
      obtain ⟨f,hf,hfa,hfc,hfc'⟩ := ih a c hac
      obtain ⟨g,hg,hgc,hgb,hgc'⟩ := A.exists_piece h c b hcb
      let k := fun t => if t ≤ c then f t else g t
      have hkf : EqOn k f (Icc a c) := fun _ ht => ite_eq_left ht.2
      have hkg : EqOn k g (Icc c b) := by
        intro t ht
        rcases ht.1.eq_or_lt with rfl | hct
        · simp [k,hfc,hgc]
        · exact ite_eq_right hct.not_ge
      refine ⟨k,?_,(hkf ⟨le_rfl,hac.le⟩).trans hfa,(hkg ⟨hcb.le,le_rfl⟩).trans hgb,
        (A.pieceChain_congr hfc' hkf).trans (A.pieceChain_congr hgc' hkg)⟩
      rw [← Icc_union_Icc_eq_Icc hac.le hcb.le]
      exact (hf.congr hkf).union_of_isClosed (hg.congr hkg) isClosed_Icc isClosed_Icc

/-- Join an integer-indexed chronological sequence by a piecewise timelike curve. -/
theorem exists_piecewiseTimelike_interpolation (x : ℤ → M)
    (hx : ∀ n, A.Before (x n) (x (n+1))) :
    ∃ f : ℝ → M, A.PiecewiseTimelike f ∧ ∀ n : ℤ, f (n : ℝ) = x n := by
  classical
  let slice := fun n : ℤ => Icc (n : ℝ) ((n : ℝ) + 1)
  have hex (n : ℤ) := A.exists_pieceChain (hx n) (n : ℝ) ((n : ℝ) + 1) (by linarith)
  choose g hgc hstart hstop hchain using hex
  let f := fun t : ℝ => g ⌊t⌋ t
  have hsample (n : ℤ) : f (n : ℝ) = x n := by simpa [f] using hstart n
  have he (n : ℤ) : EqOn f (g n) (slice n) := by
    intro t ht
    rcases ht.2.eq_or_lt with htn | htn
    · have hcast : t = ((n+1 : ℤ) : ℝ) := by simpa using htn
      exact (hcast ▸ hsample (n+1)).trans (htn ▸ hstop n).symm
    · have hfloor : ⌊t⌋ = n := Int.floor_eq_iff.mpr ⟨ht.1,htn⟩
      simp [f,hfloor]
  have hcastBot : Tendsto ((↑) : ℤ → ℝ) atBot atBot := tendsto_intCast_atBot_iff.2 tendsto_id
  have hfinite : LocallyFinite slice :=
    locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
      (tendsto_atBot_add_const_right _ 1 hcastBot)
  have hcover : ⋃ n : ℤ, slice n = univ := by
    refine eq_univ_iff_forall.mpr fun t => mem_iUnion.mpr ⟨⌊t⌋,?_⟩
    exact ⟨Int.floor_le t,(Int.lt_floor_add_one t).le⟩
  exact ⟨f,⟨hfinite.continuous hcover (fun _ => isClosed_Icc)
    (fun n => (hgc n).congr (he n)), fun n => A.pieceChain_congr (hchain n) (he n)⟩,hsample⟩

variable (φ : Flow ℝ M) (hflow : ∀ p r, A.FutureTimelikeAt (fun t => φ t p) r)

include hflow in
private theorem shiftedOrbit_piece (p : M) (d a b : ℝ) (hab : a < b) :
    A.TimelikePieceOn (fun t => φ (t+d) p) a b :=
  ⟨hab,fun t => φ t p,1,d,zero_lt_one,fun t _ => hflow p (1*t+d),fun _ _ => by simp⟩

include hflow in
theorem piecewiseTimelike_orbit (p : M) : A.PiecewiseTimelike (fun t => φ t p) := by
  refine ⟨φ.continuous continuous_id continuous_const, fun n => .single ?_⟩
  simpa only [add_zero] using A.shiftedOrbit_piece φ hflow p 0 n (n+1) (by linarith)

include hflow in
/-- Attach the past orbit of the first endpoint and the future orbit of the
second endpoint to a finite timelike chain. -/
theorem exists_piecewiseTimelike_with_orbit_tails {p q : M} (h : A.Before p q) :
    ∃ f : ℝ → M, A.PiecewiseTimelike f ∧ f 0 = p ∧ f 1 = q ∧
      EqOn f (fun t => φ t p) (Iic 0) ∧ EqOn f (fun t => φ (t-1) q) (Ici 1) := by
  obtain ⟨g,hgc,hg0,hg1,hg⟩ := A.exists_pieceChain h 0 1 zero_lt_one
  let f := fun t : ℝ => if t ≤ 0 then φ t p else if t ≤ 1 then g t else φ (t-1) q
  have hl : EqOn f (fun t => φ t p) (Iic 0) := fun _ ht => ite_eq_left ht
  have hm : EqOn f g (Icc 0 1) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp [f,φ.map_zero_apply,hg0]
    · simp [f,ht0.not_ge,ht.2]
  have hr : EqOn f (fun t => φ (t-1) q) (Ici 1) := by
    intro t ht
    change 1 ≤ t at ht
    rcases ht.eq_or_lt with rfl | ht1
    · simp [f,hg1,φ.map_zero_apply]
    · have ht0 : 0 < t := zero_lt_one.trans ht1
      simp [f,ht0.not_ge,ht1.not_ge]
  have hc : Continuous f := by
    rw [← continuousOn_univ, ← Iic_union_Ici (a := (0 : ℝ)),
      ← Icc_union_Ici_eq_Ici (a := (0 : ℝ)) (b := (1 : ℝ)) zero_le_one]
    refine ((φ.continuous continuous_id continuous_const).continuousOn.congr hl).union_of_isClosed
      ((hgc.congr hm).union_of_isClosed ?_ isClosed_Icc isClosed_Ici) isClosed_Iic ?_
    · exact ((φ.continuous (continuous_id.sub continuous_const)
        continuous_const).continuousOn.congr hr)
    · rw [Icc_union_Ici_eq_Ici zero_le_one]
      exact isClosed_Ici
  refine ⟨f,⟨hc,?_⟩, by simpa only [φ.map_zero_apply] using hl (self_mem_Iic),
    (hm ⟨zero_le_one,le_rfl⟩).trans hg1, hl, hr⟩
  intro n
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hn' : (n : ℝ) + 1 ≤ 0 := by exact_mod_cast Int.add_one_le_iff.mpr hn
    have hleg : A.TimelikePieceOn (fun t => φ t p) n (n+1) :=
      by simpa only [add_zero] using A.shiftedOrbit_piece φ hflow p 0 n (n+1) (by linarith)
    exact A.pieceChain_congr (.single hleg) (hl.mono fun _ ht => ht.2.trans hn')
  · simpa only [Int.cast_zero,zero_add] using A.pieceChain_congr hg hm
  · have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hn
    have hleg : A.TimelikePieceOn (fun t => φ (t-1) q) n (n+1) := by
      simpa only [sub_eq_add_neg] using A.shiftedOrbit_piece φ hflow q (-1) n (n+1) (by linarith)
    exact A.pieceChain_congr (.single hleg) (hr.mono fun _ ht => hn'.trans ht.1)

variable (hend : ∀ p, (∀ x : M, ¬ Tendsto (fun t => φ t p) atBot (𝓝 x)) ∧
    (∀ x : M, ¬ Tendsto (fun t => φ t p) atTop (𝓝 x)))

include hflow hend in
/-- A timelike Cauchy set is achronal given a complete timelike flow whose
orbits have no endpoints. This requires no assumptions on causal diamonds. -/
theorem achronal_of_timelikeCauchy {C : Set M} (hC : A.TimelikeCauchy C) :
    ∀ p ∈ C, ∀ q ∈ C, ¬ A.Before p q := by
  intro p hp q hq h
  obtain ⟨f,hf,hf0,hf1,hl,hr⟩ := A.exists_piecewiseTimelike_with_orbit_tails φ hflow h
  have hpast (x : M) : ¬ Tendsto f atBot (𝓝 x) := by
    intro hx
    apply (hend p).1 x
    apply hx.congr'
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht using hl ht
  have hfuture (x : M) : ¬ Tendsto f atTop (𝓝 x) := by
    intro hx
    apply (hend q).2 x
    apply (hx.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have ht' : t+1 ∈ Ici (1 : ℝ) := by change 1 ≤ t+1; linarith
    simpa only [Function.comp_apply, id_eq, add_sub_cancel_right] using hr ht'
  exact zero_ne_one ((hC f hf hpast hfuture).unique
    (y₁ := (0 : ℝ)) (y₂ := (1 : ℝ)) (hf0 ▸ hp) (hf1 ▸ hq))

include hflow hend in
/-- Every complete orbit meets a timelike Cauchy set. -/
theorem flowSection_of_timelikeCauchy (ho : A.ConsistentTimeOrientation)
    (hc : A.ContinuousTimeCoframe) {C : Set M} (hC : A.TimelikeCauchy C) :
    FlowSection φ A.Before C where
  transitive h k := h.trans k
  future_open := A.future_open ho hc
  past_open := A.isOpen_past ho hc
  timelike := A.before_flow φ hflow
  achronal := A.achronal_of_timelikeCauchy φ hflow hend hC
  meets p := (hC _ (A.piecewiseTimelike_orbit φ hflow p) (hend p).1 (hend p).2).exists

private theorem no_past_limit_of_samples {ψ : Flow ℝ M} {R J : M → M → Prop}
    (H : ClockData ψ R J) (ha : ∀ p q, J p q → J q p → p = q)
    {γ f : ℝ → M} (hγ : ∀ s t, s < t → R (γ s) (γ t))
    (hp : ∀ x : M, ¬ Tendsto γ atBot (𝓝 x)) (he : ∀ n : ℤ, f (n : ℝ) = γ (n : ℝ)) :
    ∀ y : M, ¬ Tendsto f atBot (𝓝 y) := by
  intro y hy
  let x := ψ (-1) y
  have hyx : R x y := by
    simpa only [ψ.map_zero_apply] using H.timelike y (-1) 0 (by norm_num)
  have hevent : ∀ᶠ t in atBot, R x (f t) := hy ((H.future_open x).mem_nhds hyx)
  obtain ⟨a,ha'⟩ := eventually_atBot.mp hevent
  obtain ⟨t,ht⟩ := H.escape_of_no_endpoint ha hγ hp x
  let n := ⌊min a t - 1⌋
  have hn := Int.floor_le (min a t - 1)
  have hna : (n : ℝ) ≤ a := by dsimp [n]; linarith [min_le_left a t]
  have hnt : (n : ℝ) < t := by dsimp [n]; linarith [min_le_right a t]
  exact ht (H.causal (H.transitive (he n ▸ ha' _ hna) (hγ n t hnt)))

/-- Interpolating an endless chronological curve at the integers transfers
the unique crossing property for piecewise timelike curves. -/
theorem cauchySection_of_timelikeCauchy_of_clockData {C : Set M}
    (D : FlowSection φ A.Before C) (H : ClockData φ A.Before A.Reaches)
    (ha : ∀ p q, A.Reaches p q → A.Reaches q p → p = q)
    (hC : A.TimelikeCauchy C) : CauchySection A.Before C := by
  intro γ hc hγ hp hf
  obtain ⟨f,hf',he⟩ := A.exists_piecewiseTimelike_interpolation (fun n => γ n)
    (fun n => hγ _ _ (by push_cast; linarith))
  have hpast := no_past_limit_of_samples H ha hγ hp he
  have hfut (x : M) : ¬ Tendsto f atTop (𝓝 x) := by
    intro hx
    have hrevγ : ∀ y : M, ¬ Tendsto (fun t => γ (-t)) atBot (𝓝 y) := by
      intro y hy
      apply hf y
      simpa only [Function.comp_def,neg_neg] using hy.comp tendsto_neg_atTop_atBot
    have hrev := no_past_limit_of_samples H.reverse (fun p q h k => ha p q k h)
      (γ := fun t => γ (-t)) (f := fun t => f (-t))
      (fun s t hst => hγ (-t) (-s) (neg_lt_neg hst)) hrevγ
      (fun n => by simpa only [Int.cast_neg] using he (-n))
    exact hrev x (hx.comp tendsto_neg_atBot_atTop)
  obtain ⟨s,hs,_⟩ := hC f hf' hpast hfut
  have hexc : ∃ t, γ t ∈ C := by
    let n := ⌊s⌋
    have hn := Int.floor_le s
    have hsn := Int.lt_floor_add_one s
    rcases hn.eq_or_lt with hns | hns
    · exact ⟨n, he n ▸ (hns.symm ▸ hs)⟩
    have hb := PiecewiseTimelike.before A hf'
    have hl : A.Before (γ n) (f s) := he n ▸ hb n s hns
    have hr : A.Before (f s) (γ (↑(n+1) : ℝ)) := by
      rw [← he (n+1)]
      exact hb s _ (by simpa only [Int.cast_add,Int.cast_one] using hsn)
    have hleft : 0 < D.hit (γ n) := (D.lt_hit_iff _ 0).mpr
      ⟨f s,hs,by simpa only [φ.map_zero_apply] using hl⟩
    have hright : D.hit (γ (↑(n+1) : ℝ)) < 0 := (D.hit_lt_iff _ 0).mpr
      ⟨f s,hs,by simpa only [φ.map_zero_apply] using hr⟩
    have hnn : (n : ℝ) ≤ (↑(n+1) : ℝ) := by push_cast; linarith
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc' hnn
      (D.continuous_hit.comp hc).continuousOn ⟨hright.le,hleft.le⟩
    exact ⟨t,(D.hit_zero_iff _).mp ht⟩
  obtain ⟨t,ht⟩ := hexc
  refine ⟨t,ht,fun s hs => ?_⟩
  rcases lt_trichotomy s t with hst | hst | hst
  · exact (D.achronal _ hs _ ht (hγ s t hst)).elim
  · exact hst
  · exact (D.achronal _ ht _ hs (hγ t s hst)).elim

variable [T2Space M]

include hflow in
/-- On the globally hyperbolic event space, locally finite piecewise
timelike curves and strictly chronological continuous curves test the
same Cauchy crossing condition. -/
theorem timelikeCauchy_iff_cauchySection (ho : A.ConsistentTimeOrientation)
    (hc : A.ContinuousTimeCoframe)
    (hd : ∀ p q, IsCompact {z | A.Reaches p z ∧ A.Reaches z q})
    (ha : ∀ p q, A.Reaches p q → A.Reaches q p → p = q) {C : Set M} :
    A.TimelikeCauchy C ↔ CauchySection A.Before C := by
  refine ⟨fun hC => ?_,A.timelikeCauchy_of_cauchySection⟩
  have H := A.clockData φ hflow (A.future_open ho hc) (A.isOpen_past ho hc)
    hd ha (A.push_left ho hc) (A.push_right ho hc)
  have D := A.flowSection_of_timelikeCauchy φ hflow (A.orbit_endless φ hflow ho hc ha) ho hc hC
  exact A.cauchySection_of_timelikeCauchy_of_clockData φ D H ha hC

namespace CauchyData

open scoped Manifold ContDiff

local notation "V" => (Fin 4 → ℝ)

variable [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] [SecondCountableTopology M]

/-- Supply the Cauchy data for either Penrose comparison using compact
diamonds for piecewise C¹ causal curves and a timelike Cauchy set. -/
theorem of_timelike_cauchy (hs : A.SmoothCover) (ho : A.ConsistentTimeOrientation)
    (ht : A.ContinuousTimeCoframe)
    (hd : ∀ p q, IsCompact {z | A.CurveReaches p z ∧ A.CurveReaches z q})
    (ha : ∀ p q, A.CurveReaches p q → A.CurveReaches q p → p = q)
    {C : Set M} (hC : A.TimelikeCauchy C)
    (hn : ∀ i, ∀ y ∈ (A.atlas.chart i).domain,
      (A.atlas.chart i).SatisfiesNEC (A.atlas.chart i).einstein y) : A.CauchyData C := by
  obtain ⟨φ,hφ⟩ := A.exists_complete_timelike_flow_of_cover hs ho ht
  have hd' := A.chain_diamonds_of_curve_diamonds ho ht hd
  have ha' := A.reaches_antisymm_of_curveReaches ha
  have hsec := (A.timelikeCauchy_iff_cauchySection φ hφ ho ht hd' ha').mp hC
  exact ⟨ho,ht,hd',ha',
    A.achronal_of_timelikeCauchy φ hφ (A.orbit_endless φ hφ ho ht ha') hC,hsec,hn⟩

end CauchyData

end PseudoRiemannian.Penrose.SpacetimeAtlas
