import PseudoRiemannian.Matter.EnergyConditions.PenroseFermiJetTube
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Compatible Fermi tubes by a smooth splice in common coordinates -/

namespace PseudoRiemannian.Penrose

open Set Filter Topology
open scoped ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)

noncomputable section

/-- The coordinate covariant Hessian of a map at a point in its domain. -/
def tubeCovariantHessian (g : MetricField 4) (f : V → V)
    (x : V) (a i j : Fin 4) : ℝ :=
  partialDeriv i (fun y => jacobian f y a j) x +
    ∑ b, ∑ d, jacobian f x b i * jacobian f x d j * g.christoffel a b d (f x)

theorem FermiJet.tube_axis_nonsingular_covariant {g : MetricField 4} (F : FermiJet g)
    {t : ℝ} (ht : t ∈ F.I) :
    (jacobian F.tube (FermiJet.axis t)).det ≠ 0 ∧
      ∀ a i j, tubeCovariantHessian g F.tube (FermiJet.axis t) a i j = 0 := by
  refine ⟨by rw [F.jacobian_axis ht]; exact F.basis t ht, ?_⟩
  intro a i j
  rw [tubeCovariantHessian, F.hessian_axis ht, F.jacobian_axis ht,
    F.tube_axis, F.connection t ht, neg_add_cancel]

/-- The second jet in one target chart, expressed using the coordinate partial derivatives. -/
structure TubeSameJet (f q : V → V) (x : V) : Prop where
  value : f x = q x
  first : jacobian f x = jacobian q x
  second : ∀ a i j, partialDeriv i (fun y => jacobian f y a j) x =
    partialDeriv i (fun y => jacobian q y a j) x

theorem TubeSameJet.of_covariantHessian {g : MetricField 4} {f q : V → V} {x : V}
    (hv : f x = q x) (hd : jacobian f x = jacobian q x)
    (hf : ∀ a i j, tubeCovariantHessian g f x a i j = 0)
    (hq : ∀ a i j, tubeCovariantHessian g q x a i j = 0) :
    TubeSameJet f q x := by
  refine ⟨hv, hd, fun a i j => ?_⟩
  specialize hf a i j
  specialize hq a i j
  unfold tubeCovariantHessian at hf hq
  rw [hd, hv] at hf
  exact add_right_cancel (hf.trans hq.symm)

/-- A smooth splice is formed after expressing both maps in a common target chart. -/
def tubeSplice (w : V → ℝ) (f q : V → V) (x : V) : V :=
  fun a => f x a + w x * (q x a - f x a)

theorem tubeSplice_regular {w : V → ℝ} {f q : V → V} {U : Set V}
    (hw : ContDiffOn ℝ 3 w U) (hf : ContDiffOn ℝ 3 f U) (hq : ContDiffOn ℝ 3 q U) :
    ContDiffOn ℝ 3 (tubeSplice w f q) U :=
  contDiffOn_pi.mpr fun a =>
    (contDiffOn_pi.mp hf a).add (hw.mul ((contDiffOn_pi.mp hq a).sub (contDiffOn_pi.mp hf a)))

theorem tubeSplice_eq_left {w : V → ℝ} {f q : V → V} {x : V} (h : w x = 0) :
    tubeSplice w f q x = f x := by ext a; simp [tubeSplice, h]

theorem tubeSplice_eq_right {w : V → ℝ} {f q : V → V} {x : V} (h : w x = 1) :
    tubeSplice w f q x = q x := by ext a; simp [tubeSplice, h]

private theorem partialDeriv_mul_twice {u v : V → ℝ} {U : Set V} {x : V}
    (ho : IsOpen U) (hx : x ∈ U) (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    (i j : Fin 4) :
    partialDeriv i (partialDeriv j (fun y => u y * v y)) x =
      (partialDeriv i (partialDeriv j u) x * v x +
       partialDeriv j u x * partialDeriv i v x) +
      (partialDeriv i u x * partialDeriv j v x +
       u x * partialDeriv i (partialDeriv j v) x) := by
  have du y (hy : y ∈ U) := differentiableAt_of_contDiffOn ho hy (by norm_num) hu
  have dv y (hy : y ∈ U) := differentiableAt_of_contDiffOn ho hy (by norm_num) hv
  have duj := differentiableAt_partialDeriv j ho hx le_rfl hu
  have dvj := differentiableAt_partialDeriv j ho hx le_rfl hv
  rw [partialDeriv_congr_on i ho hx
    (g := fun y => partialDeriv j u y * v y + u y * partialDeriv j v y)
    (fun y hy => partialDeriv_mul j (du y hy) (dv y hy)),
    partialDeriv_add i (duj.fun_mul (dv x hx)) ((du x hx).fun_mul dvj),
    partialDeriv_mul i duj (dv x hx), partialDeriv_mul i (du x hx) dvj]

/-- Multiplication by an arbitrary smooth cutoff preserves the second jet of the
common axis when the two coordinate representatives have matching second jets. -/
theorem TubeSameJet.splice {w : V → ℝ} {f q : V → V} {U : Set V} {x : V}
    (h : TubeSameJet f q x) (ho : IsOpen U) (hx : x ∈ U)
    (hw : ContDiffOn ℝ 3 w U) (hf : ContDiffOn ℝ 3 f U) (hq : ContDiffOn ℝ 3 q U) :
    TubeSameJet (tubeSplice w f q) f x := by
  have hv a : q x a - f x a = 0 := by rw [h.value, sub_self]
  let d := fun a (y : V) => q y a - f y a
  have sf a := contDiffOn_pi.mp hf a
  have sq a := contDiffOn_pi.mp hq a
  have sd a := (sq a).sub (sf a)
  have df a y (hy : y ∈ U) := differentiableAt_of_contDiffOn ho hy (by norm_num) (sf a)
  have dq a y (hy : y ∈ U) := differentiableAt_of_contDiffOn ho hy (by norm_num) (sq a)
  have dw y (hy : y ∈ U) := differentiableAt_of_contDiffOn ho hy (by norm_num) hw
  have hd1 a j : partialDeriv j (d a) x = 0 := by
    rw [show partialDeriv j (d a) x = jacobian q x a j - jacobian f x a j from
      partialDeriv_sub j (dq a x hx) (df a x hx), h.first, sub_self]
  have hd2 a i j : partialDeriv i (partialDeriv j (d a)) x = 0 := by
    erw [partialDeriv_congr_on i ho hx
      (g := fun y => jacobian q y a j - jacobian f y a j)
      (fun y hy => partialDeriv_sub j (dq a y hy) (df a y hy)),
      partialDeriv_sub i (differentiableAt_partialDeriv j ho hx (by norm_num) (sq a))
        (differentiableAt_partialDeriv j ho hx (by norm_num) (sf a)), h.second, sub_self]
  have deriv_sum a j y (hy : y ∈ U) :
      jacobian (tubeSplice w f q) y a j =
      jacobian f y a j + partialDeriv j (fun z => w z * d a z) y :=
    partialDeriv_add j (df a y hy) ((dw y hy).mul ((dq a y hy).sub (df a y hy)))
  refine ⟨by ext a; simp [tubeSplice, hv], ?_, ?_⟩
  · ext a j
    have dd : DifferentiableAt ℝ (d a) x :=
      differentiableAt_of_contDiffOn ho hx (by norm_num) (sd a)
    rw [deriv_sum a j x hx, partialDeriv_mul j (dw x hx) dd]
    simp [show d a x = 0 from hv a, hd1]
  · intro a i j
    erw [partialDeriv_congr_on i ho hx (deriv_sum a j),
      partialDeriv_add i (differentiableAt_partialDeriv j ho hx (by norm_num) (sf a))
        (differentiableAt_partialDeriv j ho hx (by norm_num) (hw.mul (sd a))),
      partialDeriv_mul_twice ho hx (hw.of_le (by norm_num)) ((sd a).of_le (by norm_num))]
    change partialDeriv i (partialDeriv j (fun y => f y a)) x +
      ((partialDeriv i (partialDeriv j w) x * d a x + partialDeriv j w x * partialDeriv i (d a) x) +
        (partialDeriv i w x * partialDeriv j (d a) x + w x * partialDeriv i (partialDeriv j (d a)) x)) = _
    rw [show partialDeriv i (partialDeriv j (fun y => f y a)) x =
      partialDeriv i (fun y => jacobian f y a j) x from rfl]
    simp [show d a x = 0 from hv a, hd1, hd2]

/-- A time cutoff that is constant on the open left and right ends of the seam. -/
def tubeTimeCutoff (l r : ℝ) (x : V) : ℝ :=
  Real.smoothTransition ((x 0 - l) / (r - l))

theorem tubeTimeCutoff_regular (l r : ℝ) : ContDiff ℝ 3 (tubeTimeCutoff l r) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).sub contDiff_const).div_const _)

theorem tubeTimeCutoff_zero {l r : ℝ} (hlr : l < r) {x : V} (hx : x 0 ≤ l) :
    tubeTimeCutoff l r x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hx) (sub_pos.mpr hlr).le)

theorem tubeTimeCutoff_one {l r : ℝ} (hlr : l < r) {x : V} (hx : r ≤ x 0) :
    tubeTimeCutoff l r x = 1 :=
  Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (sub_pos.mpr hlr)).mpr (by linarith))

/-- Take a uniform tube in a common chart around a compact portion of the seam.
The splice agrees on open ends, and its Jacobian and second derivatives on the
axis agree with those of the left tube. -/
theorem exists_timeSplice_tube {f q : V → V} {U W : Set V} {K : Set ℝ} {l r : ℝ}
    (hlr : l < r) (ho : IsOpen U) (hW : IsOpen W) (hk : IsCompact K)
    (hs : FermiJet.axis '' K ⊆ U) (hf : ContDiffOn ℝ 3 f U) (hq : ContDiffOn ℝ 3 q U)
    (hm : MapsTo f (FermiJet.axis '' K) W) (hi : InjOn f (FermiJet.axis '' K))
    (hd : ∀ x ∈ FermiJet.axis '' K, (jacobian f x).det ≠ 0)
    (hj : ∀ x ∈ FermiJet.axis '' K, TubeSameJet f q x) :
    ∃ e : OpenPartialHomeomorph V V, ∃ ε > 0,
      (∀ t ∈ K, Metric.ball (FermiJet.axis t) ε ⊆ e.source) ∧
      e.source ⊆ U ∧ e.target ⊆ W ∧
      ⇑e = tubeSplice (tubeTimeCutoff l r) f q ∧
      ContDiffOn ℝ 3 e e.source ∧ ContDiffOn ℝ 3 e.symm e.target ∧
      EqOn e f {x | x 0 < l} ∧ EqOn e q {x | r < x 0} ∧
      ∀ x ∈ FermiJet.axis '' K, TubeSameJet e f x := by
  let p := tubeSplice (tubeTimeCutoff l r) f q
  have hp : ContDiffOn ℝ 3 p U :=
    tubeSplice_regular (tubeTimeCutoff_regular l r).contDiffOn hf hq
  have hj' x (hx : x ∈ FermiJet.axis '' K) : TubeSameJet p f x :=
    (hj x hx).splice ho (hs hx) (tubeTimeCutoff_regular l r).contDiffOn hf hq
  let O := U ∩ p ⁻¹' W
  have hO : IsOpen O := hp.continuousOn.isOpen_inter_preimage ho hW
  have hK : FermiJet.axis '' K ⊆ O := fun x hx =>
    ⟨hs hx, show p x ∈ W by rw [(hj' x hx).value]; exact hm hx⟩
  obtain ⟨N, hN, hKN, hNO, hD⟩ := exists_nonsingular_neighbourhood hO hK
    (hp.mono inter_subset_left) (fun x hx => by rw [(hj' x hx).first]; exact hd x hx)
  have hI : InjOn p (FermiJet.axis '' K) := by
    intro x hx y hy h
    exact hi hx hy ((hj' x hx).value.symm.trans (h.trans (hj' y hy).value))
  have hk' := hk.image FermiJet.continuous_axis
  obtain ⟨e, hKe, heN, he, he'⟩ := exists_smooth_tube hN hKN hk' hI
    (hp.mono (hNO.trans inter_subset_left)) hD
  have heO := heN.trans hNO
  have heU : e.source ⊆ U := heO.trans inter_subset_left
  obtain ⟨ε, hε, hballs⟩ := lebesgue_number_lemma_of_metric (c := fun _ : Unit => e.source)
    hk' (fun _ => e.open_source) (hKe.trans (subset_iUnion (fun _ : Unit => e.source) ()))
  refine ⟨e, ε, hε, fun t ht => ?_, heU, ?_, he, ?_, he', ?_, ?_, ?_⟩
  · obtain ⟨_, h⟩ := hballs _ (mem_image_of_mem _ ht)
    exact h
  · intro y hy
    have ht := (heO (e.map_target hy)).2
    change p (e.symm y) ∈ W at ht
    rw [← he, e.right_inv hy] at ht
    exact ht
  · rw [he]
    exact hp.mono heU
  · intro x hx
    rw [he]
    exact tubeSplice_eq_left (tubeTimeCutoff_zero hlr hx.le)
  · intro x hx
    rw [he]
    exact tubeSplice_eq_right (tubeTimeCutoff_one hlr hx.le)
  · rw [he]
    exact hj'

private theorem tube_jacobian_comp {f q : V → V} {x : V}
    (hf : DifferentiableAt ℝ f (q x)) (hq : DifferentiableAt ℝ q x) :
    jacobian (f ∘ q) x = jacobian f (q x) * jacobian q x := by
  ext a j
  change partialDeriv j (fun y => f (q y) a) x = _
  rw [partialDeriv_comp j ((differentiableAt_pi.mp hf) a) hq, Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

/-- Compose metric transitions on the open preimage of the second overlap. -/
def tubeTransitionComp {g₁ g₂ g₃ : MetricField 4}
    (q : ChartTransition g₁ g₂) (e : ChartTransition g₂ g₃) : ChartTransition g₁ g₃ where
  toFun := e.toFun ∘ q.toFun
  overlap := q.overlap ∩ q.toFun ⁻¹' e.overlap
  isOpen_overlap := q.smooth.continuousOn.isOpen_inter_preimage q.isOpen_overlap e.isOpen_overlap
  subset_domain := fun _ hx => q.subset_domain hx.1
  mapsTo := fun _ hx => e.mapsTo hx.2
  smooth := e.smooth.comp (q.smooth.mono inter_subset_left) (fun _ hx => hx.2)
  det_ne_zero := by
    intro x hx
    rw [tube_jacobian_comp (differentiableAt_of_contDiffOn e.isOpen_overlap hx.2
      (by norm_num) e.smooth) (differentiableAt_of_contDiffOn q.isOpen_overlap hx.1
      (by norm_num) q.smooth), Matrix.det_mul]
    exact mul_ne_zero (e.det_ne_zero _ hx.2) (q.det_ne_zero _ hx.1)
  isometry := by
    intro x hx
    rw [tube_jacobian_comp (differentiableAt_of_contDiffOn e.isOpen_overlap hx.2
      (by norm_num) e.smooth) (differentiableAt_of_contDiffOn q.isOpen_overlap hx.1
      (by norm_num) q.smooth), Matrix.transpose_mul, q.isometry x hx.1,
      e.isometry _ hx.2, Function.comp_apply]
    simp only [Matrix.mul_assoc]

/-- Two parallel local tube charts have the same second jet in their common target chart.
The two frame columns are compared by the transition Jacobian. -/
theorem FermiJet.tube_sameJet_transition {g h : MetricField 4}
    {F : FermiJet g} {G : FermiJet h} {T : ℝ}
    (P : G.Tube T) (e : ChartTransition h g) (hg : g.IsSmooth 1) (hh : h.IsSmooth 1)
    {t : ℝ} (ht : t ∈ F.I) (hs : FermiJet.axis t ∈ P.e.source) (hy : G.c t ∈ e.overlap)
    (hc : F.c t = e.toFun (G.c t))
    (hE : F.E t = jacobian e.toFun (G.c t) * G.E t) :
    TubeSameJet F.tube (e.toFun ∘ G.tube) (FermiJet.axis t) := by
  let q := tubeTransitionComp P.transition e
  have hq : FermiJet.axis t ∈ q.overlap :=
    ⟨hs, by change G.tube (FermiJet.axis t) ∈ e.overlap; rwa [G.tube_axis]⟩
  have ht' : t ∈ G.I := by simpa [FermiJet.strip] using P.inStrip hs
  refine TubeSameJet.of_covariantHessian (g := g) ?_ ?_
    (F.tube_axis_nonsingular_covariant ht).2 ?_
  · simpa [Function.comp_apply] using hc
  · have hp : G.tube (FermiJet.axis t) ∈ e.overlap := hq.2
    rw [tube_jacobian_comp
      (differentiableAt_of_contDiffOn e.isOpen_overlap hp (by norm_num) e.smooth)
      (differentiableAt_of_contDiffOn G.open_strip (G.axis_mem ht') (by norm_num) G.regular_tube),
      F.jacobian_axis ht, G.jacobian_axis ht', G.tube_axis]
    exact hE
  · intro a i j
    have h := q.jacobian_christoffel hq hg a i j
    have hz : (∑ k, jacobian q.toFun (FermiJet.axis t) a k *
        P.metric.christoffel k i j (FermiJet.axis t)) = 0 := by
      exact Finset.sum_eq_zero fun k _ => by rw [P.gamma_zero hh hs k i j, mul_zero]
    rw [hz, add_comm] at h
    exact h.symm

/-- Refine two local Fermi tubes over a compact seam. The result represents
the left tube near the left edge and the right tube, in common coordinates,
near the right edge. Its source contains one uniform transverse neighbourhood. -/
theorem FermiJet.exists_transition_splice {g h : MetricField 4}
    {F : FermiJet g} {G : FermiJet h} {T l r : ℝ} {K : Set ℝ}
    (P : G.Tube T) (e : ChartTransition h g) (hg : g.IsSmooth 1) (hh : h.IsSmooth 1)
    (hlr : l < r) (hk : IsCompact K) (hF : K ⊆ F.I)
    (hs : ∀ t ∈ K, FermiJet.axis t ∈ P.e.source)
    (hy : MapsTo G.c K e.overlap) (hc : EqOn F.c (e.toFun ∘ G.c) K)
    (hE : ∀ t ∈ K, F.E t = jacobian e.toFun (G.c t) * G.E t) (hi : InjOn F.c K) :
    ∃ J : OpenPartialHomeomorph V V, ∃ ε > 0,
      (∀ t ∈ K, Metric.ball (FermiJet.axis t) ε ⊆ J.source) ∧
      J.target ⊆ g.domain ∧ MapsTo G.tube J.source e.overlap ∧
      ContDiffOn ℝ 3 J J.source ∧ ContDiffOn ℝ 3 J.symm J.target ∧
      EqOn J F.tube {x | x 0 < l} ∧ EqOn J (e.toFun ∘ G.tube) {x | r < x 0} ∧
      ∀ t ∈ K, TubeSameJet J F.tube (FermiJet.axis t) := by
  let q := tubeTransitionComp P.transition e
  let U := F.strip ∩ q.overlap
  have ho : IsOpen U := F.open_strip.inter q.isOpen_overlap
  have ha : FermiJet.axis '' K ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨F.axis_mem (hF ht), hs t ht, ?_⟩
    change G.tube (FermiJet.axis t) ∈ e.overlap
    rw [G.tube_axis]
    exact hy ht
  have hm : MapsTo F.tube (FermiJet.axis '' K) g.domain := by
    rintro _ ⟨t, ht, rfl⟩
    rw [F.tube_axis]
    exact F.inside (hF ht)
  have hinj : InjOn F.tube (FermiJet.axis '' K) := by
    rintro _ ⟨s, hs', rfl⟩ _ ⟨t, ht', rfl⟩ he
    rw [F.tube_axis, F.tube_axis] at he
    exact congrArg FermiJet.axis (hi hs' ht' he)
  have hd : ∀ x ∈ FermiJet.axis '' K, (jacobian F.tube x).det ≠ 0 := by
    rintro _ ⟨t, ht, rfl⟩
    exact (F.tube_axis_nonsingular_covariant (hF ht)).1
  have hj : ∀ x ∈ FermiJet.axis '' K, TubeSameJet F.tube q.toFun x := by
    rintro _ ⟨t, ht, rfl⟩
    exact FermiJet.tube_sameJet_transition P e hg hh (hF ht)
      (hs t ht) (hy ht) (hc ht) (hE t ht)
  obtain ⟨J, ε, hε, hb, hJU, htarget, _, hJ, hJinv, hleft, hright, hjets⟩ :=
    exists_timeSplice_tube hlr ho g.isOpen_domain hk ha (F.regular_tube.mono inter_subset_left)
      (q.smooth.mono inter_subset_right) hm hinj hd hj
  exact ⟨J, ε, hε, hb, htarget, fun _ hx => (hJU hx).2.2, hJ, hJinv, hleft, hright,
    fun t ht => hjets _ (mem_image_of_mem _ ht)⟩

/-- Compatible local tube maps into the event space give a single tube around
any compact core on which their common map is injective. -/
theorem exists_glued_eventTube {X : Type*} [TopologicalSpace X] [T2Space X] [Nonempty X]
    {ι : Type*} (p : ι → OpenPartialHomeomorph V X) {K : Set V} {c : V → X}
    (hk : IsCompact K) (hs : K ⊆ ⋃ i, (p i).source)
    (ha : ∀ i j, EqOn (p i) (p j) ((p i).source ∩ (p j).source))
    (hc : ∀ i, EqOn (p i) c ((p i).source ∩ K))
    (hi : InjOn c K) :
    ∃ e : OpenPartialHomeomorph V X, ∃ ε > 0,
      (∀ x ∈ K, Metric.ball x ε ⊆ e.source) ∧
      e.source ⊆ ⋃ i, (p i).source ∧
      EqOn e c K ∧ ∀ i, EqOn e (p i) (e.source ∩ (p i).source) := by
  classical
  let U := ⋃ i, (p i).source
  let f (x : V) : X := if h : ∃ i, x ∈ (p i).source then p h.choose x else Classical.choice ‹Nonempty X›
  have hf (i : ι) : EqOn f (p i) (p i).source := by
    intro x hx
    have hm : ∃ j, x ∈ (p j).source := ⟨i, hx⟩
    rw [show f x = p hm.choose x from dite_eq_left hm]
    exact ha _ _ ⟨hm.choose_spec, hx⟩
  have ho : IsOpen U := isOpen_iUnion fun i => (p i).open_source
  have heq : EqOn f c K := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hs hx)
    exact (hf i hxi).trans (hc i ⟨hxi, hx⟩)
  have hl : IsLocalHomeomorphOn f K := by
    apply IsLocalHomeomorphOn.mk
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hs hx)
    exact ⟨p i, hxi, hf i⟩
  have hinj : InjOn f K := by
    intro x hx y hy h
    exact hi hx hy ((heq hx).symm.trans (h.trans (heq hy)))
  obtain ⟨e, hke, heu, he⟩ := exists_compact_tube hk hinj hl (ho.mem_nhdsSet.mpr hs)
  obtain ⟨ε, hε, hb⟩ := lebesgue_number_lemma_of_metric (c := fun _ : Unit => e.source)
    hk (fun _ => e.open_source) (hke.trans (subset_iUnion (fun _ : Unit => e.source) ()))
  refine ⟨e, ε, hε, fun x hx => (hb x hx).choose_spec, heu, ?_, ?_⟩
  · rw [he]; exact heq
  · intro i
    rw [he]
    exact (hf i).mono inter_subset_right

/-- The splice represents the same events as the original tube on each open end.
The middle is represented in the left event chart with the prescribed second jet. -/
theorem FermiJet.exists_event_transition_splice {X : Type*} [TopologicalSpace X]
    {g h : MetricField 4} {F : FermiJet g} {G : FermiJet h} {T l r : ℝ} {K : Set ℝ}
    (L R : OpenPartialHomeomorph V X) (P : G.Tube T)
    (e : ChartTransition h g) (hg : g.IsSmooth 1) (hh : h.IsSmooth 1)
    (hL : g.domain ⊆ L.source)
    (he : EqOn (L ∘ e.toFun) R e.overlap)
    (hlr : l < r) (hk : IsCompact K) (hF : K ⊆ F.I)
    (hs : ∀ t ∈ K, FermiJet.axis t ∈ P.e.source)
    (hy : MapsTo G.c K e.overlap) (hc : EqOn F.c (e.toFun ∘ G.c) K)
    (hE : ∀ t ∈ K, F.E t = jacobian e.toFun (G.c t) * G.E t) (hi : InjOn F.c K) :
    ∃ S : OpenPartialHomeomorph V X, ∃ ε > 0,
      (∀ t ∈ K, Metric.ball (FermiJet.axis t) ε ⊆ S.source) ∧
      EqOn S (L ∘ F.tube) (S.source ∩ {x | x 0 < l}) ∧
      EqOn S (R ∘ G.tube) (S.source ∩ {x | r < x 0}) ∧
      ContDiffOn ℝ 3 (L.symm ∘ S) S.source ∧
      ∀ t ∈ K, TubeSameJet (L.symm ∘ S) F.tube (FermiJet.axis t) := by
  obtain ⟨J, ε, hε, hb, ht, hm, hJ, _, hleft, hright, hjet⟩ :=
    FermiJet.exists_transition_splice P e hg hh hlr hk hF hs hy hc hE hi
  let S := J.trans L
  have hS : S.source = J.source := by
    ext x
    constructor
    · exact fun hx => hx.1
    · intro hx
      exact ⟨hx, hL (ht (J.map_source hx))⟩
  have heq : EqOn (L.symm ∘ S) J J.source := fun x hx =>
    L.left_inv (hL (ht (J.map_source hx)))
  refine ⟨S, ε, hε, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hS] using hb
  · intro x hx
    change L (J x) = L (F.tube x)
    rw [hleft hx.2]
  · intro x hx
    change L (J x) = R (G.tube x)
    rw [hright hx.2]
    have hx' : x ∈ J.source := by simpa only [hS] using hx.1
    exact he (hm hx')
  · rw [hS]
    exact hJ.congr heq
  · intro t ht'
    have haxis : FermiJet.axis t ∈ J.source := hb t ht' (Metric.mem_ball_self hε)
    have hv : (L.symm ∘ S) =ᶠ[𝓝 (FermiJet.axis t)] (J : V → V) :=
      eventuallyEq_of_mem (J.open_source.mem_nhds haxis) heq
    have hD (y : V) (hy' : y ∈ J.source) : jacobian (L.symm ∘ S) y = jacobian J y := by
      ext a j
      exact partialDeriv_congr_on j J.open_source hy' (fun z hz => congrFun (heq hz) a)
    refine ⟨hv.eq_of_nhds.trans (hjet t ht').value,
      (hD _ haxis).trans (hjet t ht').first, ?_⟩
    intro a i j
    exact (partialDeriv_congr_on i J.open_source haxis
      (fun z hz => congrArg (fun m => m a j) (hD z hz))).trans ((hjet t ht').second a i j)
end
end PseudoRiemannian.Penrose
