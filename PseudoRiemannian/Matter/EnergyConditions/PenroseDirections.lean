import PseudoRiemannian.Matter.EnergyConditions.PenroseInitial

/-! # Null direction rigidity and the two normal rays of a spacelike screen -/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S}


variable {g : MetricField 4} {x v w : V} (e : OrthonormalCoframe 3 g (-1))

private theorem addL (a b c : V) : g.inner x (a+b) c = g.inner x a c + g.inner x b c :=
  g.inner_add_left x a b c
private theorem addR (a b c : V) : g.inner x a (b+c) = g.inner x a b + g.inner x a c :=
  g.inner_add_right x a b c
private theorem smulL (r : ℝ) (a b : V) : g.inner x (r • a) b = r * g.inner x a b :=
  g.inner_smul_left x r a b
private theorem smulR (r : ℝ) (a b : V) : g.inner x a (r • b) = r * g.inner x a b :=
  g.inner_smul_right x r a b

/-- A null vector orthogonal to another future null vector is parallel to it. -/
theorem parallel_null (hx : x ∈ g.domain) (hv : g.IsNull x v) (hw : g.IsNull x w)
    (vf : e.IsFutureDirected x v) (wf : e.IsFutureDirected x w) (ho : g.inner x v w = 0) :
    ∃ c : ℝ, 0 < c ∧ v = c • w := by
  let τ (z : V) := ∑ μ, e.coframe x 0 μ * z μ
  let c := τ v / τ w
  have hw0 : 0 < τ w := wf
  refine ⟨c, div_pos vf hw0, ?_⟩
  let d : V := v + (-c) • w
  have hz : τ d = 0 := by
    have hc : c * τ w = τ v := div_mul_cancel₀ _ hw0.ne'
    have hd : τ d = τ v + -c * τ w := by
      simp only [d, τ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun μ _ => by ring
    rw [hd, neg_mul, hc, add_neg_cancel]
  have hdd : g.inner x d d = 0 := by
    unfold d
    simp only [addL, addR, smulL, smulR,
      g.inner_symm hx w v, ho, show g.inner x v v = 0 from hv,
      show g.inner x w w = 0 from hw, mul_zero, add_zero]
  rw [e.inner_eq_frame hx] at hdd
  unfold τ at hz
  rw [hz, neg_zero, zero_mul, zero_add] at hdd
  have hm : (e.coframe x).mulVec d = 0 := by
    funext i
    cases i using Fin.cases with
    | zero => exact hz
    | succ i =>
      exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => mul_self_nonneg _)).mp hdd i (Finset.mem_univ i))
  have he := congrArg (e.frame x).mulVec hm
  rw [Matrix.mulVec_mulVec, e.frame_mul_coframe hx, Matrix.one_mulVec, Matrix.mulVec_zero] at he
  exact sub_eq_zero.mp (by simpa only [d, neg_smul, ← sub_eq_add_neg] using he)

/-- In the orthogonal complement of the two spacelike axes the null
cone consists precisely of the two already chosen directions. -/
theorem screen_dichotomy (hx : x ∈ g.domain) (u w : V) (E : Fin 2 → V)
    (hu : g.IsNull x u) (hw : g.IsNull x w) (huw : g.inner x u w ≠ 0)
    (huE : ∀ i, g.inner x u (E i) = 0) (hwE : ∀ i, g.inner x w (E i) = 0)
    (hE : ∀ i j, g.inner x (E i) (E j) = if i = j then 1 else 0)
    (hv : g.IsNull x v) (hvE : ∀ i, g.inner x v (E i) = 0) :
    g.inner x v u = 0 ∨ g.inner x v w = 0 := by
  let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ ρ =>
    (∑ ν, g.val x μ ν * v ν) * v ρ
  have hP (z : V) : (fun ρ => ∑ μ, z μ * P μ ρ) = g.inner x z v • v := by
    ext ρ
    simp only [P, Matrix.of_apply, MetricField.inner, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  have htr : P.trace = 0 := by
    change (∑ μ, (∑ ν, g.val x μ ν * v ν) * v μ) = 0
    refine Eq.trans ?_ (show g.inner x v v = 0 from hv)
    unfold MetricField.inner
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  rw [g.trace_eq_null_screen hx u w E hu hw huw huE hwE hE P] at htr
  simp_rw [hP, smulL, hvE, mul_zero, Finset.sum_const_zero, add_zero,
    g.inner_symm hx u v, g.inner_symm hx w v] at htr
  field_simp at htr
  exact mul_eq_zero.mp (by linarith only [htr])

/-- A nonorthogonal departure can be made timelike by moving its starting
point a small amount in one surface direction. -/
theorem timelike_tilt (hx : x ∈ g.domain) (hv : g.IsNull x v) (vf : e.IsFutureDirected x v)
    (hw : g.inner x w w = 1) (hne : g.inner x v w ≠ 0) :
    ∃ c : ℝ, g.IsTimelike x (v - c • w) ∧ e.IsFutureDirected x (v - c • w) := by
  let a := g.inner x v w
  have hc : Continuous (fun t : ℝ => ∑ μ, e.coframe x 0 μ * (v - (t * a) • w) μ) :=
    by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
  have h0 : 0 < ∑ μ, e.coframe x 0 μ * (v - ((0 : ℝ) * a) • w) μ := by
    simpa using (show 0 < ∑ μ, e.coframe x 0 μ * v μ from vf)
  have htf' : ∀ᶠ t in 𝓝[>] (0 : ℝ), e.IsFutureDirected x (v - (t*a) • w) :=
    (hc.continuousAt.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num) : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t, ht, ht', htf⟩ := (eventually_mem_nhdsWithin.and (hsmall.and htf')).exists
  refine ⟨t * a, ?_, htf⟩
  have ht0 : 0 < t := ht
  have h : 0 < t * (2 - t) * a^2 :=
    mul_pos (mul_pos ht0 (by linarith)) (sq_pos_of_ne_zero hne)
  simp only [MetricField.IsTimelike, sub_eq_add_neg, ← neg_smul, addL,
    addR, smulL, smulR, g.inner_symm hx w v,
    hw, show g.inner x v v = 0 from hv]
  unfold a at *
  linarith only [h]

end PseudoRiemannian.Penrose
