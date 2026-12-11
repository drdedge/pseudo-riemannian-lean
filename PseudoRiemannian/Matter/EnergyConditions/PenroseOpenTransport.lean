import PseudoRiemannian.Matter.EnergyConditions.PenroseFuture
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Future timelike curves on a covering atlas

The future timelike vertical through the point fixes a common time orientation
at that point. Thus a timelike curve future-directed in one chart is
future-directed in every chart, without an orientation assumption on the
transition matrices.
-/

namespace PseudoRiemannian.Penrose.SplitAtlas

open Set Filter Topology
open scoped ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)

variable {X : Type*} [TopologicalSpace X] {ι : Type*} (A : SplitAtlas X ι)

private theorem temporal_zero {g : MetricField 4} (e : OrthonormalCoframe 3 g (-1))
    {x v : V} (hx : x ∈ g.domain) (hz : (∑ μ, e.coframe x 0 μ * v μ) = 0) :
    0 ≤ g.inner x v v := by
  rw [e.inner_eq_frame hx, hz]
  simp only [neg_zero, zero_mul, zero_add]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- Use any future timelike reference vector to detect the chosen component
of the timelike cone. -/
theorem future_iff_inner_neg {g : MetricField 4} (e : OrthonormalCoframe 3 g (-1))
    {x v w : V} (hx : x ∈ g.domain) (hv : g.IsTimelike x v)
    (hw : g.IsTimelike x w) (hf : e.IsFutureDirected x w) :
    e.IsFutureDirected x v ↔ g.inner x v w < 0 := by
  let a := ∑ μ, e.coframe x 0 μ * v μ
  let b := ∑ μ, e.coframe x 0 μ * w μ
  have hb : 0 < b := hf
  let t := a / b
  have hz : (∑ μ, e.coframe x 0 μ * (v μ + -t * w μ)) = 0 := by
    simp_rw [mul_add, mul_left_comm (e.coframe x 0 _) (-t), Finset.sum_add_distrib,
      ← Finset.mul_sum]
    change a + -t * b = 0
    simp [t, div_mul_cancel₀ _ hb.ne']
  have h := temporal_zero (v := fun μ => v μ + -t * w μ) e hx hz
  rw [g.inner_add_left, g.inner_add_right, g.inner_add_right, g.inner_smul_left,
    g.inner_smul_right, g.inner_smul_left, g.inner_smul_right, g.inner_symm hx w v] at h
  have hsq : -t * (-t * g.inner x w w) ≤ 0 := by
    rw [← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) hw.le
  have hcross : 0 < -t * g.inner x v w := by
    unfold MetricField.IsTimelike at hv
    linarith only [h, hv, hsq]
  constructor
  · intro hp
    have ht : 0 < t := div_pos hp hb
    exact neg_of_mul_pos_right hcross (neg_nonpos.mpr ht.le)
  · intro hn
    have ht : 0 < t := neg_neg_iff_pos.mp (neg_of_mul_pos_left hcross hn.le)
    exact (div_pos_iff_of_pos_right hb).mp ht

/-- Continuity of the time row suffices to make the future cone open. -/
def ContinuousTimeCoframe : Prop :=
  ∀ i (μ : Fin 4), ContinuousOn (fun x => (A.coframe i).coframe x 0 μ) (A.atlas.chart i).domain

/-- A chart transition preserves the metric pairing of tangent vectors. -/
theorem inner_mulVec_transition {g g' : MetricField 4} (e : ChartTransition g g')
    {x : V} (hx : x ∈ e.overlap) (v w : V) :
    let J := jacobian e.toFun x
    g'.inner (e.toFun x) (J *ᵥ v) (J *ᵥ w) = g.inner x v w := by
  intro J
  unfold MetricField.inner
  simp_rw [e.val_eq_pullback hx]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs =>
    enter [2, a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  unfold J
  ring

/-- First derivatives of curves transform by the Jacobian of the transition. -/
theorem change_velocity {γ : ℝ → ℝ × X} {s : ℝ} {i j : ι}
    (hγ : ContinuousAt γ s) (hi : γ s ∈ (A.coord i).source)
    (hj : γ s ∈ (A.coord j).source) (hc : ContDiffAt ℝ 1 (A.coord i ∘ γ) s) :
    let c := A.coord i ∘ γ
    let d := A.coord j ∘ γ
    ContDiffAt ℝ 1 d s ∧ deriv d s =
      jacobian (A.atlas.transition i j).toFun (c s) *ᵥ deriv c s := by
  intro c d
  let e := A.atlas.transition i j
  have he : d =ᶠ[𝓝 s] e.toFun ∘ c := by
    filter_upwards [hγ ((A.coord i).open_source.mem_nhds hi),
      hγ ((A.coord j).open_source.mem_nhds hj)] with t hti htj
    exact (A.change i j _ hti htj).symm
  have hx : c s ∈ e.overlap := A.overlap i j _ hi hj
  have hd : ContDiffAt ℝ 1 d s :=
    (((e.smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (e.isOpen_overlap.mem_nhds hx)).comp s hc).congr_of_eventuallyEq he
  refine ⟨hd, ?_⟩
  ext a
  have hd' : DifferentiableAt ℝ c s := hc.differentiableAt (by norm_num)
  have hΦ : DifferentiableAt ℝ (fun y => e.toFun y a) (c s) :=
    ((contDiffOn_pi.mp e.smooth a).contDiffAt (e.isOpen_overlap.mem_nhds hx)).differentiableAt
      (by norm_num)
  have hcomp := hΦ.hasFDerivAt.comp_hasDerivAt s hd'.hasDerivAt
  have hae : (fun t => d t a) =ᶠ[𝓝 s] (fun y => e.toFun y a) ∘ c :=
    he.mono fun t ht => congrFun ht a
  have hdd : DifferentiableAt ℝ d s := hd.differentiableAt (by norm_num)
  have hdv : deriv (fun t => d t a) s = deriv d s a := (hasDerivAt_pi.mp hdd.hasDerivAt a).deriv
  rw [← hdv,
    (hcomp.congr_of_eventuallyEq hae).deriv]
  have hv : deriv c s = ∑ μ, deriv c s μ • Pi.single μ (1 : ℝ) := by
    ext μ
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun μ _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl

/-- Future timelikeness in one chart suffices, since every chart regards
the constant-space vertical as future timelike. -/
theorem futureTimelikeAt_of_chart (ht : A.TimelikeLines)
    {γ : ℝ → ℝ × X} {s : ℝ} {i : ι} (hγ : ContinuousAt γ s)
    (hi : γ s ∈ (A.coord i).source) (hc : ContDiffAt ℝ 1 (A.coord i ∘ γ) s)
    (hneg : (A.atlas.chart i).IsTimelike (A.coord i (γ s)) (deriv (A.coord i ∘ γ) s))
    (hf : (A.coframe i).IsFutureDirected (A.coord i (γ s)) (deriv (A.coord i ∘ γ) s)) :
    A.FutureTimelikeAt γ s := by
  refine ⟨hγ, ?_⟩
  intro j hj
  let L (r : ℝ) := (r, (γ s).2)
  let r := (γ s).1
  have hL : A.FutureTimelikeAt L r := ht _ _
  have hv := hL.2 i hi
  have hw := hL.2 j hj
  have hx := (A.coord i).map_source hi
  have hy := (A.coord j).map_source hj
  rw [A.target] at hx hy
  have hpair := (future_iff_inner_neg (A.coframe i) hx hneg hv.2.1 hv.2.2).mp hf
  obtain ⟨hd, hdv⟩ := A.change_velocity hγ hi hj hc
  have hwv := (A.change_velocity (γ := L) (s := r) hL.1 hi hj hv.1).2
  have hxy := A.overlap i j _ hi hj
  have hchange := A.change i j _ hi hj
  have htim : (A.atlas.chart j).IsTimelike (A.coord j (γ s)) (deriv (A.coord j ∘ γ) s) := by
    unfold MetricField.IsTimelike
    rw [hdv, ← hchange]
    exact (inner_mulVec_transition (A.atlas.transition i j) hxy
      (deriv (A.coord i ∘ γ) s)
      (deriv (A.coord i ∘ γ) s)).trans_lt hneg
  refine ⟨hd, htim, (future_iff_inner_neg (A.coframe j) hy htim hw.2.1 hw.2.2).mpr ?_⟩
  rw [hdv, hwv, ← hchange]
  exact (inner_mulVec_transition (A.atlas.transition i j) hxy
      (deriv (A.coord i ∘ γ) s) (deriv (A.coord i ∘ L) r)).trans_lt hpair

end PseudoRiemannian.Penrose.SplitAtlas
