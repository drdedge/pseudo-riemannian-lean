import PseudoRiemannian.Matter.EnergyConditions.PenroseLocalData
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextField

/-! # The observer's time covector in new coordinates -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart

open Set Filter Topology
open scoped ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A : SpacetimeAtlas M ι}
  (D : A.RegularChart) (W : A.TimelikeField)

/-- Pull back the negative metric dual of the unit observer. -/
noncomputable def timeRow (i : ι) (y : V) (μ : Fin 4) : ℝ :=
  let g := A.atlas.chart i
  let x := A.coord i (D.e y)
  let J := jacobian (A.coord i ∘ D.e) y
  let w := W.val i x
  (-g.inner x (J *ᵥ Pi.single μ 1) w) / Real.sqrt (-g.inner x w w)

private theorem inner_column_sum (g : MetricField 4) (x w v : V)
    (J : Matrix (Fin 4) (Fin 4) ℝ) :
    (∑ μ, g.inner x (J *ᵥ Pi.single μ 1) w * v μ) = g.inner x (J *ᵥ v) w := by
  simp only [Matrix.mulVec_single_one]
  simp only [Matrix.col, Matrix.transpose_apply, MetricField.inner, Matrix.mulVec,
    dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem timeRow_pos {i : ι} {y : V} (hi : D.e y ∈ (A.coord i).source)
    (v : V) (ht : (A.atlas.chart i).IsTimelike (A.coord i (D.e y))
      (jacobian (A.coord i ∘ D.e) y *ᵥ v))
    (hf : (A.coframe i).IsFutureDirected (A.coord i (D.e y))
      (jacobian (A.coord i ∘ D.e) y *ᵥ v)) :
    0 < ∑ μ, D.timeRow W i y μ * v μ := by
  have hx := A.coord_mem_domain hi
  obtain ⟨hw,hwf⟩ := W.future i _ hx
  have hn := (SplitAtlas.future_iff_inner_neg (A.coframe i) hx ht hw hwf).mp hf
  simp only [timeRow, div_mul_eq_mul_div, neg_mul, ← Finset.sum_div,
    Finset.sum_neg_distrib, inner_column_sum]
  exact div_pos (neg_pos.mpr hn) (Real.sqrt_pos.mpr (neg_pos.mpr hw))

private theorem continuous_inner (g : MetricField 4) (hg : g.IsSmooth 2)
    {p a b : V → V} {y : V} (hx : p y ∈ g.domain)
    (hp : ContinuousAt p y) (ha : ContinuousAt a y) (hb : ContinuousAt b y) :
    ContinuousAt (fun z => g.inner (p z) (a z) (b z)) y := by
  unfold MetricField.inner ContinuousAt
  refine tendsto_finsetSum _ fun μ _ => tendsto_finsetSum _ fun ν _ => ?_
  have h := (hg μ ν).continuousOn.continuousAt (g.isOpen_domain.mem_nhds hx)
  exact (((h.comp hp).mul ((continuous_apply μ).continuousAt.comp ha)).mul
    ((continuous_apply ν).continuousAt.comp hb))

theorem continuousAt_timeRow {i : ι} {y : V} (hy : y ∈ D.e.source)
    (hi : D.e y ∈ (A.coord i).source) (μ : Fin 4) :
    ContinuousAt (fun z => D.timeRow W i z μ) y := by
  let p := A.coord i ∘ D.e
  let g := A.atlas.chart i
  have hx : p y ∈ g.domain := A.coord_mem_domain hi
  have hp : ContDiffAt ℝ 3 p y := (D.forward i y hy hi).1
  have hw : ContinuousAt (W.val i ∘ p) y :=
    ((W.contDiffOn i).continuousOn.continuousAt
      (g.isOpen_domain.mem_nhds hx)).comp hp.continuousAt
  have hJ : ContinuousAt (fun z => jacobian p z *ᵥ Pi.single μ 1) y := by
    simp only [Matrix.mulVec_single_one]
    apply continuousAt_pi.mpr
    intro ν
    exact (((contDiffAt_pi.mp hp ν).fderiv_right
      (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply contDiffAt_const).continuousAt
  have h₁ := continuous_inner g (A.atlas.smooth_chart i) hx hp.continuousAt hJ hw
  have h₂ := continuous_inner g (A.atlas.smooth_chart i) hx hp.continuousAt hw hw
  exact h₁.neg.div h₂.neg.sqrt (Real.sqrt_pos.mpr (neg_pos.mpr (W.future i _ hx).1)).ne'

theorem chartTime_of_rows (H : D.ChartMetric) (C : V → Matrix (Fin 4) (Fin 4) ℝ)
    (hd : ∀ y ∈ H.g.domain, (C y).det ≠ 0)
    (hm : ∀ y ∈ H.g.domain, ∀ μ ν, H.g.val y μ ν =
      ∑ a, sigDiag 3 (-1) a * C y a μ * C y a ν)
    (hr : ∀ y ∈ H.g.domain, ∀ i, D.e y ∈ (A.coord i).source →
      ∀ μ, C y 0 μ = D.timeRow W i y μ) :
    Nonempty (D.ChartTime H) := by
  let frame : OrthonormalCoframe 3 H.g (-1) :=
    { hs := by norm_num
      coframe := C
      det_ne_zero := hd
      metric_eq := hm }
  refine ⟨⟨frame, ?_, ?_⟩⟩
  · intro μ y hy
    rw [H.domain] at hy
    obtain ⟨i,hi⟩ := A.cover (D.e y)
    apply ContinuousAt.continuousWithinAt
    apply (D.continuousAt_timeRow W hy hi μ).congr_of_eventuallyEq
    filter_upwards [H.g.isOpen_domain.eventually_mem (H.domain.symm ▸ hy),
      (D.e.continuousAt hy).eventually ((A.coord i).open_source.eventually_mem hi)] with z hz hzi
    exact hr z hz i hzi μ
  · intro i y hy hi v J ht hf
    change 0 < ∑ μ, C y 0 μ * v μ
    simp only [hr y (H.domain.symm ▸ hy) i hi]
    exact D.timeRow_pos W hi v ht hf

end PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart
