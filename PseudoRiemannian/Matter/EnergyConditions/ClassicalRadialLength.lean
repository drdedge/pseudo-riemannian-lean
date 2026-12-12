import PseudoRiemannian.Matter.EnergyConditions.ClassicalNormalNeighbourhood
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Proper time comparison in a normal patch

Gauss' lemma and the reverse Cauchy–Schwarz inequality give a proper time
bound for future timelike C¹ competitors confined to D. Only interior
parameters are differentiated, so the radial vertex can be the initial point.

Given such a competitor on a nondegenerate interval, a future timelike
affine geodesic between its endpoints realizes the bound. The geodesic
lies in the ambient metric chart and may leave D.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set MeasureTheory
open scoped ContDiff Interval

local notation "V" => (Fin 4 → ℝ)

private theorem integral_le_change {a b : ℝ} (hab : a ≤ b) {r f : ℝ → ℝ}
    (hr : ContinuousOn r (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ v, HasDerivAt r v t ∧ f t ≤ v) :
    (∫ t in a..b, f t) ≤ r b - r a := by
  let J := fun x => ∫ t in a..x, f t
  have hint : IntervalIntegrable f volume a b :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab])
  have hJ : ContinuousOn J (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hint (left_mem_uIcc (a := a))
    rwa [uIcc_of_le hab] at h
  have hder (t) (ht : t ∈ interior (Icc a b)) :
      DifferentiableAt ℝ (r - J) t ∧ 0 ≤ deriv (r - J) t := by
    rw [interior_Icc] at ht
    have hi : IntervalIntegrable f volume a t := hint.mono_set (by
      rw [uIcc_of_le ht.1.le, uIcc_of_le hab]
      exact Icc_subset_Icc_right ht.2.le)
    have hfc := hf.mono Ioo_subset_Icc_self
    have hJ' : HasDerivAt J (f t) t := intervalIntegral.integral_hasDerivAt_right hi
      (hfc.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hfc.continuousAt (isOpen_Ioo.mem_nhds ht))
    obtain ⟨v,hv,hfv⟩ := hd t ht
    exact ⟨(hv.sub hJ').differentiableAt, (hv.sub hJ').deriv.symm ▸ sub_nonneg.mpr hfv⟩
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b) (hr.sub hJ)
    (fun t ht => (hder t ht).1.differentiableWithinAt) (fun t ht => (hder t ht).2)
  have h := hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  exact le_sub_comm.mp (show r a ≤ r b - J b from by simpa [J] using h)

private theorem speed_le_radial_slope {g : MetricField 4}
    (e : OrthonormalCoframe 3 g (-1)) {x u v : V} (hx : x ∈ g.domain)
    (hu : g.IsTimelike x u) (hu' : e.IsFutureDirected x u)
    (hv : g.IsCausal x v) (hv' : e.IsFutureDirected x v) :
    Real.sqrt (-g.inner x v v) ≤ -(2 * g.inner x u v) / (2 * Real.sqrt (-g.inner x u u)) := by
  have hp : 0 < -g.inner x u u := neg_pos.mpr hu
  have hn := e.futureCausal_inner_nonpos hx hu.isCausal hv hu' hv'
  have h := Real.sqrt_le_sqrt (e.reverseCauchySchwarz hx u v hu.isCausal hv)
  rw [← neg_mul_neg (g.inner x u u) (g.inner x v v), Real.sqrt_mul hp.le,
    Real.sqrt_sq_eq_abs, abs_of_nonpos hn] at h
  rw [le_div_iff₀ (mul_pos zero_lt_two (Real.sqrt_pos.mpr hp))]
  linarith only [h]

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)
  {i : ι} {D : Set V} (P : NormalPatch (A.atlas.chart i) D)

/-- Proper time of a parameterized chart curve on a specified interval. -/
noncomputable def properTime (i : ι) (c : ℝ → V) (a b : ℝ) : ℝ :=
  ∫ t in a..b, Real.sqrt (-(A.atlas.chart i).inner (c t) (deriv c t) (deriv c t))

/-- Proper time of the radial geodesic on the future causal cone. -/
noncomputable def radialTime (x y : V) : ℝ :=
  Real.sqrt (-(A.atlas.chart i).inner y (P.R x y) (P.R x y))

/-- A geodesic radial time bounds the proper time of a competing curve.
The vertex may be the initial point, since no derivative of the radial
time is needed at either endpoint. -/
theorem properTime_le_radialTime_sub (hc : A.ContinuousTimeCoframe)
    {z : V} (hz : z ∈ D) {c : ℝ → V} {a b : ℝ} (hab : a ≤ b)
    (hm : MapsTo c (Icc a b) D)
    (hd : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 c t ∧
      (A.atlas.chart i).IsTimelike (c t) (deriv c t) ∧
      (A.coframe i).IsFutureDirected (c t) (deriv c t))
    (hs : z = c a ∨ A.RadialFuture P z (c a)) :
    A.properTime i c a b ≤ A.radialTime P z (c b) - A.radialTime P z (c a) := by
  have hcon : ContinuousOn c (Icc a b) :=
    fun t ht => (hd t ht).1.continuousAt.continuousWithinAt
  have hR : ContinuousOn (fun t => P.R z (c t)) (Icc a b) :=
    P.continuous.comp (continuousOn_const.prodMk hcon) (fun _ h => ⟨hz,hm h⟩)
  have hvel : ContinuousOn (deriv c) (Icc a b) := by
    intro t ht
    exact (((hd t ht).1.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))).continuousAt.continuousWithinAt
  have hdom : MapsTo c (Icc a b) (A.atlas.chart i).domain := fun _ h => P.domain (hm h)
  refine integral_le_change hab (A.energy_cont (i := i) hcon hR hdom).neg.sqrt
    (A.energy_cont (i := i) hcon hvel hdom).neg.sqrt ?_
  intro t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2.le
  have hr : A.RadialFuture P z (c t) :=
    A.radial_step P hc hz ht.1 (hm.mono_left hsub)
      (fun s h => ⟨(hd s (hsub h)).1.differentiableAt one_ne_zero,(hd s (hsub h)).2⟩) hs
  have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
  obtain ⟨hd',hn,hf⟩ := hd t ht'
  have hG := P.gauss z hz c t (hm ht') (hd'.differentiableAt one_ne_zero)
  exact ⟨_, hG.neg.sqrt (neg_ne_zero.mpr (ne_of_lt hr.1)),
    speed_le_radial_slope (A.coframe i) (hdom ht') hr.1 hr.2 hn.isCausal hf⟩

/-- Radial time bounds the proper time of each future timelike C¹
competitor confined to D. -/
theorem properTime_le_radialTime (hc : A.ContinuousTimeCoframe)
    {c : ℝ → V} {a b : ℝ} (hab : a ≤ b) (hm : MapsTo c (Icc a b) D)
    (hd : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 c t ∧
      (A.atlas.chart i).IsTimelike (c t) (deriv c t) ∧
      (A.coframe i).IsFutureDirected (c t) (deriv c t)) :
    A.properTime i c a b ≤ A.radialTime P (c a) (c b) := by
  have ha := hm (left_mem_Icc.mpr hab)
  have h := A.properTime_le_radialTime_sub P hc ha hab hm hd (.inl rfl)
  simpa only [radialTime, P.diagonal _ ha, MetricField.inner_zero_self, neg_zero,
    Real.sqrt_zero, sub_zero] using h

private theorem radial_segment {x y : V} (hx : x ∈ D)
    (hy : y ∈ D) (hne : x ≠ y) :
    ∃ c : ℝ → V, c 0 = x ∧ c 1 = y ∧ (A.atlas.chart i).IsGeodesic c (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 c t ∧ deriv c t ≠ 0) ∧
      deriv c 1 = P.R x y ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (A.atlas.chart i).inner (c t) (deriv c t) (deriv c t) =
        (A.atlas.chart i).inner y (P.R x y) (P.R x y)) ∧
      A.properTime i c 0 1 = A.radialTime P x y := by
  obtain ⟨c,hx',hy',hv,hg,hreg⟩ := P.radial x hx y hy hne
  let g := A.atlas.chart i
  have hnorm (t : ℝ) (ht : t ∈ Icc 0 1) :
      g.curveNormSq c t = g.inner (c t) (deriv c t) (deriv c t) := by
    have hd := ((hreg t ht).1.differentiableAt (by norm_num)).hasDerivAt
    have h (j : Fin 4) : curveVel c j t = deriv c t j := (hasDerivAt_pi.mp hd j).deriv
    simp only [MetricField.curveNormSq, MetricField.inner, h]
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hE (t : ℝ) (ht : t ∈ Icc 0 1) :
      g.inner (c t) (deriv c t) (deriv c t) = g.inner y (P.R x y) (P.R x y) := by
    have h := g.geodesic_normSq_const (convex_Icc 0 1)
      (fun j k => (A.atlas.smooth_chart i j k).of_le (by norm_num))
      (fun r hr μ => contDiffAt_pi.mp (hreg r hr).1 μ) hg ht h1
    rwa [hnorm _ ht, hnorm _ h1, hy', hv] at h
  refine ⟨c,hx',hy',hg,hreg,hv,hE,?_⟩
  unfold properTime
  rw [intervalIntegral.integral_congr (g := fun _ => A.radialTime P x y) (by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    exact congrArg (fun e : ℝ => Real.sqrt (-e)) (hE t ht))]
  simp

/-- The affine segment chosen by the normal patch realizes the upper
bound. It stays in the ambient metric chart, although the definition of
a normal patch does not require its interior to stay in D. -/
theorem exists_geodesic_properTime_eq_radialTime {x y : V} (hx : x ∈ D)
    (hy : y ∈ D) (hne : x ≠ y) :
    ∃ c : ℝ → V, c 0 = x ∧ c 1 = y ∧ (A.atlas.chart i).IsGeodesic c (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 c t ∧ deriv c t ≠ 0) ∧
      A.properTime i c 0 1 = A.radialTime P x y := by
  obtain ⟨c,hx',hy',hg,hreg,_,_,hT⟩ := A.radial_segment P hx hy hne
  exact ⟨c,hx',hy',hg,hreg,hT⟩

/-- A future timelike competitor in D gives a future timelike affine
geodesic attaining the radial bound in the ambient metric chart. -/
theorem exists_futureTimelike_geodesic_properTime_eq_radialTime (hc : A.ContinuousTimeCoframe)
    {c : ℝ → V} {a b : ℝ} (hab : a < b) (hm : MapsTo c (Icc a b) D)
    (hd : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 c t ∧
      (A.atlas.chart i).IsTimelike (c t) (deriv c t) ∧
      (A.coframe i).IsFutureDirected (c t) (deriv c t)) :
    ∃ γ : ℝ → V, γ 0 = c a ∧ γ 1 = c b ∧ (A.atlas.chart i).IsGeodesic γ (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 γ t ∧
        (A.atlas.chart i).IsTimelike (γ t) (deriv γ t) ∧
        (A.coframe i).IsFutureDirected (γ t) (deriv γ t)) ∧
      A.properTime i γ 0 1 = A.radialTime P (c a) (c b) := by
  have ha := hm (left_mem_Icc.mpr hab.le)
  have hb := hm (right_mem_Icc.mpr hab.le)
  have hr : A.RadialFuture P (c a) (c b) :=
    A.radial_step P hc ha hab hm
      (fun t ht => ⟨(hd t ht).1.differentiableAt one_ne_zero,(hd t ht).2⟩) (.inl rfl)
  have hne : c a ≠ c b := by
    intro he
    apply hr.1.ne_zero
    rw [← he, P.diagonal _ ha]
  obtain ⟨γ,hx,hy,hg,hreg,hv,hE,hT⟩ := A.radial_segment P ha hb hne
  refine ⟨γ,hx,hy,hg,?_,hT⟩
  have htim (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      (A.atlas.chart i).IsTimelike (γ t) (deriv γ t) := (hE t ht).trans_lt hr.1
  have hvel : ContinuousOn (deriv γ) (Icc 0 1) := by
    intro t ht
    exact (((hreg t ht).1.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))).continuousAt.continuousWithinAt
  have hcon : ContinuousOn γ (Icc 0 1) :=
    fun t ht => (hreg t ht).1.continuousAt.continuousWithinAt
  have htime := A.timeRow_cont hc hcon hvel (i := i) (fun t ht => (hg t ht).1)
  intro t ht
  refine ⟨(hreg t ht).1,htim t ht,?_⟩
  change 0 < A.timeRow i (γ t) (deriv γ t)
  by_contra! h
  have hp : 0 < A.timeRow i (γ 1) (deriv γ 1) := by rw [hy,hv]; exact hr.2
  have hsub : Icc t 1 ⊆ Icc 0 1 := Icc_subset_Icc_left ht.1
  obtain ⟨s,hs,hzero⟩ := intermediate_value_Icc ht.2 (htime.mono hsub)
    (show (0 : ℝ) ∈ Icc (A.timeRow i (γ t) (deriv γ t)) (A.timeRow i (γ 1) (deriv γ 1))
      from ⟨h,hp.le⟩)
  exact A.timeRow_ne (i := i) (hg s (hsub hs)).1 (htim s (hsub hs)).isCausal
    (hreg s (hsub hs)).2 hzero

end PseudoRiemannian.Penrose.SpacetimeAtlas
