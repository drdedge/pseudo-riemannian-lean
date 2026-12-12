import PseudoRiemannian.Matter.EnergyConditions.PenroseSplitAtlas
import PseudoRiemannian.Matter.EnergyConditions.PenroseOpenTransport

/-!
# Timelike fields in a spacetime atlas

The temporal column of the dual frame gives a local choice of unit future
timelike vector. Compatible time orientations let us compare and combine
these choices in any chart.
-/

namespace PseudoRiemannian

open Set Filter Topology
open scoped BigOperators ContDiff Matrix

namespace OrthonormalCoframe

variable {m : ℕ} {g : MetricField (m + 1)} (e : OrthonormalCoframe m g (-1))

/-- Only terms with strictly positive weights need lie in the future timelike cone. -/
theorem futureTimelike_finset_sum {x : Fin (m + 1) → ℝ} (hx : x ∈ g.domain)
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (v : ι → Fin (m + 1) → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hv : ∀ i ∈ s, 0 < w i → g.IsTimelike x (v i) ∧ e.IsFutureDirected x (v i))
    (hp : ∃ i ∈ s, 0 < w i) :
    g.IsTimelike x (∑ i ∈ s, w i • v i) ∧
      e.IsFutureDirected x (∑ i ∈ s, w i • v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hp
  | @insert i s hi ih =>
    have hws : ∀ j ∈ s, 0 ≤ w j := fun j hj => hw j (Finset.mem_insert_of_mem hj)
    have hvs : ∀ j ∈ s, 0 < w j → g.IsTimelike x (v j) ∧ e.IsFutureDirected x (v j) :=
      fun j hj => hv j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi]
    rcases (hw i (Finset.mem_insert_self i s)).eq_or_lt with hzero | hpos
    · rw [← hzero, zero_smul, zero_add]
      apply ih hws hvs
      obtain ⟨j, hj, hjpos⟩ := hp
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hjpos.ne hzero).elim
      · exact ⟨j, hj, hjpos⟩
    · obtain ⟨ht, hf⟩ := hv i (Finset.mem_insert_self i s) hpos
      have hscaled : g.IsTimelike x (w i • v i) := by
        unfold MetricField.IsTimelike at ht ⊢
        change g.inner x (fun j => w i * v i j) (fun j => w i * v i j) < 0
        rw [g.inner_smul_left, g.inner_smul_right]
        exact mul_neg_of_pos_of_neg hpos (mul_neg_of_pos_of_neg hpos ht)
      have hfuture : e.IsFutureDirected x (w i • v i) := hf.smul hpos
      by_cases hs : ∃ j ∈ s, 0 < w j
      · obtain ⟨hts, hfs⟩ := ih hws hvs hs
        exact e.futureTimelike_add_futureCausal_isTimelike hx hscaled hts.isCausal hfuture hfs
      · have hz : ∑ j ∈ s, w j • v j = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hjz := (hws j hj).antisymm' (le_of_not_gt (fun h => hs ⟨j, hj, h⟩))
          simp [hjz]
        rw [hz, add_zero]
        exact ⟨hscaled, hfuture⟩

end OrthonormalCoframe

namespace Penrose.SpacetimeAtlas

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

/-- The temporal dual-frame column in the given chart's coordinates. -/
noncomputable def localTimelike (i : ι) (x : V) : V :=
  fun μ => (A.coframe i).frame x μ 0

theorem localTimelike_future (i : ι) {x : V} (hx : x ∈ (A.atlas.chart i).domain) :
    (A.atlas.chart i).IsTimelike x (A.localTimelike i x) ∧
      (A.coframe i).IsFutureDirected x (A.localTimelike i x) :=
  ⟨(A.coframe i).frame_zero_isTimelike hx, (A.coframe i).frame_zero_isFutureDirected hx⟩

theorem localTimelike_contDiffOn (i : ι) {k : WithTop ℕ∞}
    (he : (A.coframe i).IsSmooth k) :
    ContDiffOn ℝ k (A.localTimelike i) (A.atlas.chart i).domain :=
  contDiffOn_pi.mpr fun μ => (A.coframe i).contDiffOn_frame he μ 0

/-- Tangent coordinate change at an event. -/
noncomputable def tangentChange (i j : ι) (p : M) (v : V) : V :=
  jacobian (A.atlas.transition i j).toFun (A.coord i p) *ᵥ v

theorem coord_mem_domain {i : ι} {p : M} (hi : p ∈ (A.coord i).source) :
    A.coord i p ∈ (A.atlas.chart i).domain := by
  rw [← A.target]
  exact (A.coord i).map_source hi

/-- All charts select the same time orientation: their transitions preserve the
future direction of the local temporal dual-frame columns. -/
def ConsistentTimeOrientation : Prop :=
  ∀ i j p, p ∈ (A.coord i).source → p ∈ (A.coord j).source →
    (A.coframe j).IsFutureDirected (A.coord j p)
      (A.tangentChange i j p (A.localTimelike i (A.coord i p)))

theorem tangentChange_inner {i j : ι} {p : M}
    (hi : p ∈ (A.coord i).source) (hj : p ∈ (A.coord j).source) (v w : V) :
    (A.atlas.chart j).inner (A.coord j p) (A.tangentChange i j p v)
      (A.tangentChange i j p w) = (A.atlas.chart i).inner (A.coord i p) v w := by
  unfold tangentChange
  rw [← A.change i j p hi hj]
  exact SplitAtlas.inner_mulVec_transition _ (A.overlap i j p hi hj) v w

/-- Compatibility on the local temporal columns implies compatibility for every
future-directed timelike tangent vector. -/
theorem tangentChange_future (h : A.ConsistentTimeOrientation) {i j : ι} {p : M}
    (hi : p ∈ (A.coord i).source) (hj : p ∈ (A.coord j).source) {v : V}
    (ht : (A.atlas.chart i).IsTimelike (A.coord i p) v)
    (hf : (A.coframe i).IsFutureDirected (A.coord i p) v) :
    (A.atlas.chart j).IsTimelike (A.coord j p) (A.tangentChange i j p v) ∧
      (A.coframe j).IsFutureDirected (A.coord j p) (A.tangentChange i j p v) := by
  let w := A.localTimelike i (A.coord i p)
  have hw := A.localTimelike_future i (A.coord_mem_domain hi)
  have ht' : (A.atlas.chart j).IsTimelike (A.coord j p) (A.tangentChange i j p v) := by
    simpa only [MetricField.IsTimelike, A.tangentChange_inner hi hj] using ht
  have hw' : (A.atlas.chart j).IsTimelike (A.coord j p) (A.tangentChange i j p w) := by
    simpa only [MetricField.IsTimelike, A.tangentChange_inner hi hj] using hw.1
  refine ⟨ht', (SplitAtlas.future_iff_inner_neg (A.coframe j) (A.coord_mem_domain hj)
    ht' hw' (h i j p hi hj)).mpr ?_⟩
  rw [A.tangentChange_inner hi hj]
  exact (SplitAtlas.future_iff_inner_neg (A.coframe i) (A.coord_mem_domain hi) ht hw.1 hw.2).mp hf

/-- The temporal column at a point extends to a constant future timelike
vector on a smaller coordinate neighbourhood. Continuity of the time row
suffices, since the metric is already continuous. -/
theorem localConstant_future (i : ι) {x : V} (hx : x ∈ (A.atlas.chart i).domain)
    (hc : ∀ μ : Fin 4, ContinuousOn (fun y => (A.coframe i).coframe y 0 μ)
      (A.atlas.chart i).domain) :
    ∃ U : Set V, IsOpen U ∧ x ∈ U ∧ U ⊆ (A.atlas.chart i).domain ∧
      ∀ y ∈ U, (A.atlas.chart i).IsTimelike y (A.localTimelike i x) ∧
        (A.coframe i).IsFutureDirected y (A.localTimelike i x) := by
  let g := A.atlas.chart i
  let v := A.localTimelike i x
  have hdom := g.isOpen_domain.mem_nhds hx
  have hmetric : ContinuousAt (fun y => g.inner y v v) x := by
    unfold MetricField.inner ContinuousAt
    refine tendsto_finsetSum _ fun μ _ => tendsto_finsetSum _ fun ν _ => ?_
    exact (((A.atlas.smooth_chart i μ ν).continuousOn.continuousAt hdom).mul
      continuousAt_const).mul continuousAt_const
  have htime : ContinuousAt (fun y => ∑ μ, (A.coframe i).coframe y 0 μ * v μ) x := by
    unfold ContinuousAt
    exact tendsto_finsetSum _ fun μ _ => ((hc μ).continuousAt hdom).mul continuousAt_const
  obtain ⟨ht, hf⟩ := A.localTimelike_future i hx
  have he : ∀ᶠ y in 𝓝 x, y ∈ g.domain ∧ g.IsTimelike y v ∧
      (A.coframe i).IsFutureDirected y v :=
    (show ∀ᶠ y in 𝓝 x, y ∈ g.domain from hdom).and ((hmetric.eventually_lt continuousAt_const ht).and
      (ContinuousAt.eventually_lt continuousAt_const htime hf))
  exact ⟨interior _, isOpen_interior, mem_interior_iff_mem_nhds.mpr he,
    fun _ hy => (interior_subset hy).1, fun _ hy => (interior_subset hy).2⟩

/-- A weighted combination of local vectors at the event remains future
timelike after transporting the vectors to the chart of evaluation. -/
theorem tangentChange_sum_future (h : A.ConsistentTimeOrientation)
    {κ : Type*} {j : ι} {p : M} (hj : p ∈ (A.coord j).source)
    (s : Finset κ) (i : κ → ι) (w : κ → ℝ) (v : κ → V)
    (hw : ∀ a ∈ s, 0 ≤ w a)
    (hv : ∀ a ∈ s, 0 < w a →
      p ∈ (A.coord (i a)).source ∧
        (A.atlas.chart (i a)).IsTimelike (A.coord (i a) p) (v a) ∧
        (A.coframe (i a)).IsFutureDirected (A.coord (i a) p) (v a))
    (hp : ∃ a ∈ s, 0 < w a) :
    let W := ∑ a ∈ s, w a • A.tangentChange (i a) j p (v a)
    (A.atlas.chart j).IsTimelike (A.coord j p) W ∧
      (A.coframe j).IsFutureDirected (A.coord j p) W :=
  (A.coframe j).futureTimelike_finset_sum (A.coord_mem_domain hj) s w _
    hw (fun a ha hpos => by
      obtain ⟨hi, ht, hf⟩ := hv a ha hpos
      exact A.tangentChange_future h hi hj ht hf) hp

/-- Chart representatives of a twice continuously differentiable future
timelike vector field. -/
structure TimelikeField where
  val : ι → V → V
  contDiffOn : ∀ i, ContDiffOn ℝ 2 (val i) (A.atlas.chart i).domain
  change : ∀ i j p, p ∈ (A.coord i).source → p ∈ (A.coord j).source →
    A.tangentChange i j p (val i (A.coord i p)) = val j (A.coord j p)
  future : ∀ i x, x ∈ (A.atlas.chart i).domain →
    (A.atlas.chart i).IsTimelike x (val i x) ∧ (A.coframe i).IsFutureDirected x (val i x)

end Penrose.SpacetimeAtlas

end PseudoRiemannian
