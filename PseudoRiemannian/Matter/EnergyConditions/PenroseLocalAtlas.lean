import PseudoRiemannian.Matter.EnergyConditions.PenroseLocalData

/-! # Adjoining one regular coordinate chart to an event-space atlas -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart

open Set Filter Topology
open scoped ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A : SpacetimeAtlas M ι}
  (D : A.RegularChart) (H : D.ChartMetric) (K : D.ChartTime H)

private theorem jacobian_cancel {f q : V → V} {x : V}
    (hf : DifferentiableAt ℝ f (q x)) (hq : DifferentiableAt ℝ q x)
    (he : f ∘ q =ᶠ[𝓝 x] id) : jacobian f (q x) * jacobian q x = 1 := by
  ext a j
  have h : (fun y => f (q y) a) =ᶠ[𝓝 x] (fun y : V => y a) :=
    he.mono fun y hy => congrFun hy a
  have hd : partialDeriv j (fun y => f (q y) a) x = if a = j then 1 else 0 := by
    rw [← partialDeriv_coord j a x]
    unfold partialDeriv
    rw [h.fderiv_eq]
  rw [partialDeriv_comp j ((differentiableAt_pi.mp hf) a) hq] at hd
  rw [Matrix.mul_apply, Matrix.one_apply, ← hd]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

private theorem undo_pullback (J L G : Matrix (Fin 4) (Fin 4) ℝ) (h : J * L = 1) :
    G = Lᵀ * (Jᵀ * G * J) * L := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, h,
    Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one]

private theorem reverse_isometry (i : ι) (x : V) (hx : x ∈ (A.coord i).target)
    (hp : (A.coord i).symm x ∈ D.e.target) :
    let q := D.e.symm ∘ (A.coord i).symm
    (A.atlas.chart i).val x = (jacobian q x)ᵀ * H.g.val (q x) * jacobian q x := by
  intro q
  let f := A.coord i ∘ D.e
  have hy : q x ∈ D.e.source := D.e.map_target hp
  have hi : D.e (q x) ∈ (A.coord i).source := by
    rw [show D.e (q x) = _ from D.e.right_inv hp]
    exact (A.coord i).map_target hx
  have he : f ∘ q =ᶠ[𝓝 x] id := by
    have hc := (A.coord i).continuousOn_symm.continuousAt
      ((A.coord i).open_target.mem_nhds hx)
    filter_upwards [hc (D.e.open_target.mem_nhds hp), (A.coord i).open_target.mem_nhds hx]
      with z hz ht
    change A.coord i (D.e (D.e.symm ((A.coord i).symm z))) = z
    rw [D.e.right_inv hz, (A.coord i).right_inv ht]
  have hj := jacobian_cancel (f := f) (q := q)
    ((D.forward i _ hy hi).1.differentiableAt (by norm_num))
    ((D.backward i _ hx hp).1.differentiableAt (by norm_num)) he
  have hv : A.coord i (D.e (q x)) = x := he.eq_of_nhds
  rw [H.iso i _ hy hi, hv]
  exact undo_pullback _ _ _ hj

private def toOld (i : ι) : ChartTransition H.g (A.atlas.chart i) where
  toFun := A.coord i ∘ D.e
  overlap := D.e.source ∩ D.e ⁻¹' (A.coord i).source
  isOpen_overlap := D.e.continuousOn.isOpen_inter_preimage D.e.open_source
    (A.coord i).open_source
  subset_domain := by rw [H.domain]; exact inter_subset_left
  mapsTo := fun _ h => A.coord_mem_domain h.2
  smooth := fun _ h => (D.forward i _ h.1 h.2).1.contDiffWithinAt
  det_ne_zero := fun _ h => (D.forward i _ h.1 h.2).2
  isometry := fun _ h => H.iso i _ h.1 h.2

private def fromOld (i : ι) : ChartTransition (A.atlas.chart i) H.g where
  toFun := D.e.symm ∘ (A.coord i).symm
  overlap := (A.coord i).target ∩ (A.coord i).symm ⁻¹' D.e.target
  isOpen_overlap := (A.coord i).continuousOn_symm.isOpen_inter_preimage
    (A.coord i).open_target D.e.open_target
  subset_domain := by rw [← A.target]; exact inter_subset_left
  mapsTo := by
    rw [H.domain]
    exact fun _ h => D.e.map_target h.2
  smooth := fun _ h => (D.backward i _ h.1 h.2).1.contDiffWithinAt
  det_ne_zero := fun _ h => (D.backward i _ h.1 h.2).2
  isometry := fun x h => D.reverse_isometry H i x h.1 h.2

private def chart : Option ι → MetricField 4
  | none => H.g
  | some i => A.atlas.chart i

private def coord : Option ι → OpenPartialHomeomorph M V
  | none => D.e.symm
  | some i => A.coord i

private def transition : ∀ i j, ChartTransition (D.chart H i) (D.chart H j)
  | none, none => ChartTransition.refl H.g
  | none, some j => D.toOld H j
  | some i, none => D.fromOld H i
  | some i, some j => A.atlas.transition i j

private def charts : MetricAtlas (Option ι) 4 where
  chart := D.chart H
  smooth_chart
    | none => H.smooth
    | some i => A.atlas.smooth_chart i
  transition := D.transition H

/-- The added coordinate system has index `none`. All old chart data
and the transitions between old charts are retained at `some` indices. -/
def adjoin : SpacetimeAtlas M (Option ι) where
  atlas := D.charts H
  coord := D.coord
  cover p := by
    obtain ⟨i,hi⟩ := A.cover p
    exact ⟨some i,hi⟩
  target
    | none => H.domain.symm
    | some i => A.target i
  overlap := by
    intro i j p hi hj
    cases i <;> cases j
    · change D.e.symm p ∈ H.g.domain
      rw [H.domain]
      exact D.e.map_target hi
    · rename_i j
      refine ⟨D.e.map_target hi,?_⟩
      change D.e (D.e.symm p) ∈ (A.coord j).source
      rwa [D.e.right_inv hi]
    · rename_i i
      refine ⟨(A.coord i).map_source hi,?_⟩
      change (A.coord i).symm (A.coord i p) ∈ D.e.target
      rwa [(A.coord i).left_inv hi]
    · exact A.overlap _ _ p hi hj
  change := by
    intro i j p hi hj
    cases i <;> cases j
    · rfl
    · rename_i j
      exact congrArg (A.coord j) (D.e.right_inv hi)
    · rename_i i
      exact congrArg D.e.symm ((A.coord i).left_inv hi)
    · exact A.change _ _ p hi hj
  coframe
    | none => K.frame
    | some i => A.coframe i

/-- The original atlas embeds by the canonical option injection. -/
def inclusion : A.Inclusion (D.adjoin H K) where
  idx := ⟨some, fun _ _ h => Option.some.inj h⟩
  coord _ := rfl
  metric _ := rfl
  future _ _ _ := Iff.rfl

end PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart
