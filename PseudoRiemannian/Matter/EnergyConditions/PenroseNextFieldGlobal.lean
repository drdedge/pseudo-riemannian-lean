import PseudoRiemannian.Matter.EnergyConditions.PenroseNextField
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextTransport
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gluing local timelike fields

A smooth partition of unity on the event space combines locally constant
timelike chart vectors. The resulting coordinate representatives are C²
because atlas transitions are C³.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Function
open scoped BigOperators ContDiff Manifold Matrix Topology

local notation "V" => (Fin 4 → ℝ)
local notation "I" => 𝓘(ℝ, V)

variable {M : Type*} [TopologicalSpace M] {ι : Type*}
  (A : SpacetimeAtlas M ι) [ChartedSpace V M]

private theorem weightedChange_contDiffAt
    (hchart : ∀ i, A.coord i ∈ IsManifold.maximalAtlas I ∞ M)
    {j i : ι} {y : V} (hy : y ∈ (A.coord j).target)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hsub : tsupport φ ⊆ (A.coord i).source) (v : V) :
    ContDiffAt ℝ 2
      (fun z => φ ((A.coord j).symm z) • A.tangentChange i j ((A.coord j).symm z) v) y := by
  let e := A.coord j
  let p := e.symm y
  have hj : p ∈ e.source := e.map_target hy
  have hp : e p = y := e.right_inv hy
  have hsymm := contMDiffAt_symm_of_mem_maximalAtlas (hchart j) hy
  have hφ' : ContDiffAt ℝ 2 (φ ∘ e.symm) y :=
    (((hφ p).comp y hsymm).contDiffAt).of_le (by simp)
  by_cases hs : p ∈ tsupport φ
  · have hi : p ∈ (A.coord i).source := hsub hs
    let f := (A.atlas.transition j i).toFun
    let t := A.atlas.transition i j
    have hfy : f y = A.coord i p := by
      rw [← hp]
      exact A.change j i p hj hi
    have hf : ContDiffAt ℝ 2 f y := by
      have hov := A.overlap j i p hj hi
      rw [hp] at hov
      exact (((A.atlas.transition j i).smooth).contDiffAt
        ((A.atlas.transition j i).isOpen_overlap.mem_nhds hov)).of_le (by decide)
    have ht : ContDiffAt ℝ 2 (fun z => jacobian t.toFun (f z) *ᵥ v) y := by
      refine contDiffAt_pi.mpr fun μ => ?_
      change ContDiffAt ℝ 2 (fun z => ∑ ν, jacobian t.toFun (f z) μ ν * v ν) y
      refine ContDiffAt.sum fun ν _ => ?_
      apply ContDiffAt.mul _ contDiffAt_const
      apply ContDiffAt.comp y _ hf
      apply (contDiffOn_jacobian t.isOpen_overlap t.smooth μ ν).contDiffAt
      rw [hfy]
      exact t.isOpen_overlap.mem_nhds (A.overlap i j p hi hj)
    apply (hφ'.smul ht).congr_of_eventuallyEq
    have he : ContinuousAt e.symm y :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hy)
    filter_upwards [e.open_target.mem_nhds hy,
      he ((A.coord i).open_source.mem_nhds hi)] with z hz hiz
    symm
    change φ (e.symm z) • (jacobian t.toFun (f z) *ᵥ v) =
      φ (e.symm z) • (jacobian t.toFun (A.coord i (e.symm z)) *ᵥ v)
    rw [← A.change j i (e.symm z) (e.map_target hz) hiz, e.right_inv hz]
  · have he : ContinuousAt e.symm y :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hy)
    apply (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
    have hnear : (tsupport φ)ᶜ ∈ 𝓝 p := isClosed_closure.isOpen_compl.mem_nhds hs
    filter_upwards [he hnear] with z hz
    change e.symm z ∉ tsupport φ at hz
    have hzero : φ (e.symm z) = 0 := by
      contrapose! hz
      exact subset_tsupport φ hz
    change φ (e.symm z) • A.tangentChange i j (e.symm z) v = 0
    rw [hzero, zero_smul]

private noncomputable def partitionFieldVal {κ : Type*}
    (ρ : SmoothPartitionOfUnity κ I M univ) (i : κ → ι) (v : κ → V)
    (j : ι) (y : V) : V :=
  let p := (A.coord j).symm y
  ∑ a ∈ ρ.finsupport p, ρ a p • A.tangentChange (i a) j p (v a)

private theorem partitionFieldVal_contDiffOn {κ : Type*}
    (hchart : ∀ i, A.coord i ∈ IsManifold.maximalAtlas I ∞ M)
    (ρ : SmoothPartitionOfUnity κ I M univ) (i : κ → ι) (v : κ → V)
    (hρ : ∀ a, tsupport (ρ a) ⊆ (A.coord (i a)).source) (j : ι) :
    ContDiffOn ℝ 2 (A.partitionFieldVal ρ i v j) (A.atlas.chart j).domain := by
  classical
  intro y hy
  rw [← A.target] at hy
  let e := A.coord j
  let p := e.symm y
  let s := ρ.fintsupport p
  have he : ContinuousAt e.symm y :=
    e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hy)
  apply ContDiffAt.contDiffWithinAt
  apply (ContDiffAt.sum (s := s) fun a _ =>
    A.weightedChange_contDiffAt hchart hy (ρ a) (ρ a).contMDiff (hρ a) (v a)).congr_of_eventuallyEq
  filter_upwards [he (ρ.eventually_finsupport_subset p)] with z hz
  unfold partitionFieldVal
  apply Finset.sum_subset hz
  intro a _ hn
  have hz' : ρ a (e.symm z) = 0 := by
    simpa only [ρ.mem_finsupport, Function.mem_support, not_not] using hn
  rw [hz', zero_smul]

private theorem partitionFieldVal_future {κ : Type*}
    (h : A.ConsistentTimeOrientation)
    (ρ : SmoothPartitionOfUnity κ I M univ) (i : κ → ι) (v : κ → V)
    (hρ : ∀ a p, 0 < ρ a p → p ∈ (A.coord (i a)).source ∧
      (A.atlas.chart (i a)).IsTimelike (A.coord (i a) p) (v a) ∧
      (A.coframe (i a)).IsFutureDirected (A.coord (i a) p) (v a))
    (j : ι) (y : V) (hy : y ∈ (A.atlas.chart j).domain) :
    (A.atlas.chart j).IsTimelike y (A.partitionFieldVal ρ i v j y) ∧
      (A.coframe j).IsFutureDirected y (A.partitionFieldVal ρ i v j y) := by
  rw [← A.target] at hy
  have hj := (A.coord j).map_target hy
  have hr := A.tangentChange_sum_future h hj
    (ρ.finsupport ((A.coord j).symm y)) i (fun a => ρ a ((A.coord j).symm y)) v
    (fun a _ => ρ.nonneg a _) (fun a _ => hρ a _) (by
      obtain ⟨a, ha⟩ := ρ.exists_pos_of_mem (mem_univ ((A.coord j).symm y))
      exact ⟨a, (ρ.mem_finsupport _).mpr (ne_of_gt ha), ha⟩)
  change (A.atlas.chart j).IsTimelike (A.coord j ((A.coord j).symm y))
      (A.partitionFieldVal ρ i v j y) ∧
        (A.coframe j).IsFutureDirected (A.coord j ((A.coord j).symm y))
          (A.partitionFieldVal ρ i v j y) at hr
  rwa [(A.coord j).right_inv hy] at hr

private theorem partitionFieldVal_change {κ : Type*}
    (ρ : SmoothPartitionOfUnity κ I M univ) (i : κ → ι) (v : κ → V)
    (hρ : ∀ a, tsupport (ρ a) ⊆ (A.coord (i a)).source)
    (j k : ι) (p : M) (hj : p ∈ (A.coord j).source) (hk : p ∈ (A.coord k).source) :
    A.tangentChange j k p (A.partitionFieldVal ρ i v j (A.coord j p)) =
      A.partitionFieldVal ρ i v k (A.coord k p) := by
  unfold partitionFieldVal
  simp only [(A.coord j).left_inv hj, (A.coord k).left_inv hk]
  conv_lhs => unfold tangentChange
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hs : p ∈ (A.coord (i a)).source :=
    hρ a (subset_tsupport _ ((ρ.mem_finsupport _).mp ha))
  rw [Matrix.mulVec_smul]
  apply congrArg (ρ a p • ·)
  change A.tangentJacobian j k p *ᵥ (A.tangentJacobian (i a) j p *ᵥ v a) =
    A.tangentJacobian (i a) k p *ᵥ v a
  rw [Matrix.mulVec_mulVec, A.tangentJacobian_comp hs hj hk]

/-- Glue chartwise constant future timelike vectors using a subordinate
smooth partition of unity. -/
noncomputable def TimelikeField.ofPartition {κ : Type*}
    (hchart : ∀ i, A.coord i ∈ IsManifold.maximalAtlas I ∞ M)
    (h : A.ConsistentTimeOrientation)
    (ρ : SmoothPartitionOfUnity κ I M univ) (i : κ → ι) (v : κ → V)
    (hρ : ∀ a, tsupport (ρ a) ⊆ (A.coord (i a)).source)
    (hv : ∀ a p, 0 < ρ a p →
      (A.atlas.chart (i a)).IsTimelike (A.coord (i a) p) (v a) ∧
        (A.coframe (i a)).IsFutureDirected (A.coord (i a) p) (v a)) :
    A.TimelikeField where
  val := A.partitionFieldVal ρ i v
  contDiffOn := A.partitionFieldVal_contDiffOn hchart ρ i v hρ
  change := A.partitionFieldVal_change ρ i v hρ
  future := A.partitionFieldVal_future h ρ i v fun a p hp =>
    ⟨hρ a (subset_tsupport _ (ne_of_gt hp)), hv a p hp⟩

/-- Existence of a global C² future timelike vector field on a Hausdorff,
second-countable smooth spacetime with continuous, compatible time rows. -/
theorem exists_timelikeField [T2Space M] [SecondCountableTopology M] [IsManifold I ∞ M]
    (hchart : ∀ i, A.coord i ∈ IsManifold.maximalAtlas I ∞ M)
    (h : A.ConsistentTimeOrientation)
    (htime : ∀ i (μ : Fin 4), ContinuousOn (fun x => (A.coframe i).coframe x 0 μ)
      (A.atlas.chart i).domain) : Nonempty A.TimelikeField := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace V M
  choose i hi using A.cover
  choose U hUopen hUp hUsub hUfuture using fun p =>
    A.localConstant_future (i p) (A.coord_mem_domain (hi p)) (htime (i p))
  let W (p : M) := (A.coord (i p)).source ∩ (A.coord (i p)) ⁻¹' U p
  have hWopen (p : M) : IsOpen (W p) := (A.coord (i p)).isOpen_inter_preimage (hUopen p)
  have hWcover : (univ : Set M) ⊆ ⋃ p, W p :=
    fun p _ => mem_iUnion.mpr ⟨p, hi p, hUp p⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ W hWopen hWcover
  let v (p : M) := A.localTimelike (i p) (A.coord (i p) p)
  refine ⟨TimelikeField.ofPartition A hchart h ρ i v (fun a _ hs => (hρ a hs).1) ?_⟩
  exact fun a p hp => hUfuture a _ (hρ a (subset_tsupport _ (ne_of_gt hp))).2

end PseudoRiemannian.Penrose.SpacetimeAtlas
