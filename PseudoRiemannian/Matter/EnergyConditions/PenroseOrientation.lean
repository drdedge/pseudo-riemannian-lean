import PseudoRiemannian.Matter.EnergyConditions.PenroseOpenTransport

/-!
# Future orientation of null geodesic segments

A nonzero null tangent has nonzero temporal component. Timelike verticals
determine the same sign in overlapping charts. Its sign is locally constant
along a segment, so the initial condition determines the entire segment.
-/

namespace PseudoRiemannian.Penrose.SplitAtlas

open Set Filter Topology
open scoped Matrix ContDiff

local notation "V" => (Fin 4 → ℝ)

/-- Nullity and a zero temporal component force the vector to vanish. -/
theorem null_time_ne_zero {g : MetricField 4} (e : OrthonormalCoframe 3 g (-1))
    {x v : V} (hx : x ∈ g.domain) (hn : g.IsNull x v) (hv : v ≠ 0) :
    (∑ μ, e.coframe x 0 μ * v μ) ≠ 0 := by
  intro hz
  unfold MetricField.IsNull at hn
  rw [e.inner_eq_frame hx, hz] at hn
  simp only [neg_zero, zero_mul, zero_add] at hn
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)).mp hn
  have he : e.coframe x *ᵥ v = 0 := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hz
    exact mul_self_eq_zero.mp (hzero j (Finset.mem_univ j))
  have h := congrArg (fun w => e.frame x *ᵥ w) he
  rw [Matrix.mulVec_mulVec, e.frame_mul_coframe hx, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h
  exact hv h

/-- A timelike reference identifies the future sheet of the punctured null cone. -/
theorem null_future_iff_inner_neg {g : MetricField 4} (e : OrthonormalCoframe 3 g (-1))
    {x v w : V} (hx : x ∈ g.domain) (hn : g.IsNull x v) (hv : v ≠ 0)
    (hw : g.IsTimelike x w) (hf : e.IsFutureDirected x w) :
    e.IsFutureDirected x v ↔ g.inner x v w < 0 := by
  let a := ∑ μ, e.coframe x 0 μ * v μ
  let b := ∑ μ, e.coframe x 0 μ * w μ
  have hb : 0 < b := hf
  let u := a / b
  have hu : u ≠ 0 := div_ne_zero (null_time_ne_zero e hx hn hv) hb.ne'
  have hz : (∑ μ, e.coframe x 0 μ * (v μ + -u * w μ)) = 0 := by
    simp_rw [mul_add, mul_left_comm (e.coframe x 0 _) (-u), Finset.sum_add_distrib,
      ← Finset.mul_sum]
    change a + -u * b = 0
    simp [u, div_mul_cancel₀ _ hb.ne']
  have h : 0 ≤ g.inner x (fun μ => v μ + -u * w μ) (fun μ => v μ + -u * w μ) := by
    rw [e.inner_eq_frame hx, hz]
    simp only [neg_zero, zero_mul, zero_add]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [g.inner_add_left, g.inner_add_right, g.inner_add_right, g.inner_smul_left,
    g.inner_smul_right, g.inner_smul_left, g.inner_smul_right, g.inner_symm hx w v] at h
  have hsq : -u * (-u * g.inner x w w) < 0 := by
    rw [← mul_assoc]
    exact mul_neg_of_pos_of_neg (mul_self_pos.mpr (neg_ne_zero.mpr hu)) hw
  have hcross : 0 < -u * g.inner x v w := by
    unfold MetricField.IsNull at hn
    linarith only [h, hn, hsq]
  constructor
  · intro hp
    have ht : 0 < u := div_pos hp hb
    exact neg_of_mul_pos_right hcross (neg_nonpos.mpr ht.le)
  · intro hneg
    have ht : 0 < u := neg_neg_iff_pos.mp (neg_of_mul_pos_left hcross hneg.le)
    exact (div_pos_iff_of_pos_right hb).mp ht

variable {X : Type*} [TopologicalSpace X] {ι : Type*} (A : SplitAtlas X ι)
  {K : Type*} {N : NullData A K} {a : K} {γ : ℝ → ℝ × X} {T t : ℝ}

private theorem segment_change_future (ht : A.TimelikeLines) (h : N.Segment a γ T)
    (htm : t ∈ Icc 0 T) {i j : ι} (hi : γ t ∈ (A.coord i).source)
    (hj : γ t ∈ (A.coord j).source)
    (hf : (A.coframe i).IsFutureDirected (A.coord i (γ t)) (deriv (A.coord i ∘ γ) t)) :
    (A.coframe j).IsFutureDirected (A.coord j (γ t)) (deriv (A.coord j ∘ γ) t) := by
  let L (r : ℝ) := (r, (γ t).2)
  let r := (γ t).1
  have hL : A.FutureTimelikeAt L r := ht _ _
  have hv := hL.2 i hi
  have hw := hL.2 j hj
  have hx := (A.coord i).map_source hi
  have hy := (A.coord j).map_source hj
  rw [A.target] at hx hy
  obtain ⟨hγ,hc⟩ := h.2.2 t htm
  obtain ⟨hci, _, hni, hvi⟩ := hc i hi
  obtain ⟨_, _, hnj, hvj⟩ := hc j hj
  have hpair := (null_future_iff_inner_neg (A.coframe i) hx hni hvi hv.2.1 hv.2.2).mp hf
  have hdv := (A.change_velocity hγ hi hj (hci.of_le (by norm_num))).2
  have hwv := (A.change_velocity (γ := L) (s := r) hL.1 hi hj hv.1).2
  apply (null_future_iff_inner_neg (A.coframe j) hy hnj hvj hw.2.1 hw.2.2).mpr
  rw [hdv, hwv, ← A.change i j _ hi hj]
  exact (inner_mulVec_transition (A.atlas.transition i j) (A.overlap i j _ hi hj)
    (deriv (A.coord i ∘ γ) t) (deriv (A.coord i ∘ L) r)).trans_lt hpair

private theorem segment_time_continuous (hc : A.ContinuousTimeCoframe)
    (h : N.Segment a γ T) (htm : t ∈ Icc 0 T) {i : ι} (hi : γ t ∈ (A.coord i).source) :
    ContinuousAt (fun u => ∑ μ, (A.coframe i).coframe (A.coord i (γ u)) 0 μ *
      deriv (A.coord i ∘ γ) u μ) t := by
  let c := A.coord i ∘ γ
  have hx : c t ∈ (A.atlas.chart i).domain := by
    rw [← A.target]; exact (A.coord i).map_source hi
  have hd : ContDiffAt ℝ 2 c t := ((h.2.2 t htm).2 i hi).1
  have hv : ContinuousAt (deriv c) t :=
    ((hd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))).continuousAt
  refine tendsto_finsetSum _ fun μ _ => ?_
  exact (((hc i μ).continuousAt ((A.atlas.chart i).isOpen_domain.mem_nhds hx)).comp
    hd.continuousAt).mul ((continuous_apply μ).continuousAt.comp hv)

/-- The initial future condition propagates across the entire closed
segment in all charts, including at both endpoints. -/
theorem segment_future (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (N : NullData A K) (a : K) (γ : ℝ → ℝ × X) (T : ℝ) (h : N.Segment a γ T) :
    ∀ t ∈ Icc 0 T, ∀ i, γ t ∈ (A.coord i).source →
      (A.coframe i).IsFutureDirected (A.coord i (γ t)) (deriv (A.coord i ∘ γ) t) := by
  intro t htm j hj
  let w (i : ι) (u : ℝ) := ∑ μ, (A.coframe i).coframe (A.coord i (γ u)) 0 μ *
    deriv (A.coord i ∘ γ) u μ
  let U := {u | ∃ i, γ u ∈ (A.coord i).source ∧ 0 < w i u}
  let V' := {u | ∃ i, γ u ∈ (A.coord i).source ∧ w i u < 0}
  have hpos {u : ℝ} (hu : u ∈ Icc 0 T) {i : ι} (hi : γ u ∈ (A.coord i).source)
      (hp : 0 < w i u) : u ∈ interior U := by
    apply mem_interior_iff_mem_nhds.mpr
    have hw : ContinuousAt (w i) u := A.segment_time_continuous hc h hu hi
    filter_upwards [(h.2.2 u hu).1 ((A.coord i).open_source.mem_nhds hi),
      continuousAt_const.eventually_lt hw hp] with s hs hs'
    exact ⟨i, hs, hs'⟩
  have hneg {u : ℝ} (hu : u ∈ Icc 0 T) {i : ι} (hi : γ u ∈ (A.coord i).source)
      (hp : w i u < 0) : u ∈ interior V' := by
    apply mem_interior_iff_mem_nhds.mpr
    have hw : ContinuousAt (w i) u := A.segment_time_continuous hc h hu hi
    filter_upwards [(h.2.2 u hu).1 ((A.coord i).open_source.mem_nhds hi),
      hw.eventually_lt continuousAt_const hp] with s hs hs'
    exact ⟨i, hs, hs'⟩
  have hne {u : ℝ} (hu : u ∈ Icc 0 T) {i : ι} (hi : γ u ∈ (A.coord i).source) :
      w i u ≠ 0 := by
    have hx := (A.coord i).map_source hi
    rw [A.target] at hx
    have hv := ((h.2.2 u hu).2 i hi).2.2
    exact null_time_ne_zero (A.coframe i) hx hv.1 hv.2
  have hcover : Icc 0 T ⊆ interior U ∪ interior V' := by
    intro u hu
    obtain ⟨i,hi⟩ := A.cover (γ u)
    rcases (hne hu hi).lt_or_gt with hn | hp
    · exact Or.inr (hneg hu hi hn)
    · exact Or.inl (hpos hu hi hp)
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr (htm.1.trans htm.2)
  have hstart : (0 : ℝ) ∈ interior U := by
    apply hpos h0 (i := N.index a) (by rw [h.1]; exact N.source a)
    unfold w
    rw [h.2.1.deriv, h.1]
    exact N.future a
  rcases (hne htm hj).lt_or_gt with hn | hp
  · obtain ⟨u, hu, hU, hV⟩ := isPreconnected_Icc _ _ isOpen_interior isOpen_interior
      hcover ⟨0, h0, hstart⟩ ⟨t, htm, hneg htm hj hn⟩
    obtain ⟨i, hi, hpi⟩ := (show u ∈ U from interior_subset hU)
    obtain ⟨k, hk, hnk⟩ := (show u ∈ V' from interior_subset hV)
    have hp' : 0 < w k u := A.segment_change_future ht h hu hi hk hpi
    exact False.elim (hp'.asymm hnk)
  · exact hp

end PseudoRiemannian.Penrose.SplitAtlas
