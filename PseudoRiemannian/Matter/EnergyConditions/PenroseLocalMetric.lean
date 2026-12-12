import PseudoRiemannian.Matter.EnergyConditions.PenroseLocalData

/-! # The metric in an additional regular chart -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart

open Set Filter Topology
open scoped ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A : SpacetimeAtlas M ι}
  (D : A.RegularChart)

/-- The forward Jacobians agree through the atlas transition on an actual overlap. -/
theorem change_jacobian {i j : ι} {y : V} (hy : y ∈ D.e.source)
    (hi : D.e y ∈ (A.coord i).source) (hj : D.e y ∈ (A.coord j).source) :
    jacobian (A.coord j ∘ D.e) y =
      A.tangentJacobian i j (D.e y) * jacobian (A.coord i ∘ D.e) y := by
  let f := A.coord i ∘ D.e
  let τ := A.atlas.transition i j
  have he : A.coord j ∘ D.e =ᶠ[𝓝 y] τ.toFun ∘ f := by
    have hc := D.e.continuousAt hy
    filter_upwards [hc ((A.coord i).open_source.mem_nhds hi),
      hc ((A.coord j).open_source.mem_nhds hj)] with z hzi hzj
    exact (A.change i j (D.e z) hzi hzj).symm
  have hf : DifferentiableAt ℝ f y :=
    (D.forward i y hy hi).1.differentiableAt (by norm_num)
  have hτ : DifferentiableAt ℝ τ.toFun (f y) :=
    (τ.smooth.contDiffAt (τ.isOpen_overlap.mem_nhds
      (A.overlap i j (D.e y) hi hj))).differentiableAt (by norm_num)
  ext a b
  have ha : (fun z => (A.coord j ∘ D.e) z a) =ᶠ[𝓝 y] fun z => τ.toFun (f z) a :=
    he.mono fun z hz => congrFun hz a
  change partialDeriv b (fun z => (A.coord j ∘ D.e) z a) y = _
  rw [show partialDeriv b (fun z => (A.coord j ∘ D.e) z a) y =
      partialDeriv b (fun z => τ.toFun (f z) a) y by
    unfold partialDeriv
    rw [ha.fderiv_eq]]
  rw [partialDeriv_comp b ((differentiableAt_pi.mp hτ) a) hf, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private def region (i : ι) : Set V := D.e.source ∩ D.e ⁻¹' (A.coord i).source

private theorem region_open (i : ι) : IsOpen (D.region i) :=
  D.e.continuousOn.isOpen_inter_preimage D.e.open_source (A.coord i).open_source

private noncomputable def piece (i : ι) : MetricField 4 :=
  (A.atlas.chart i).pullback (A.coord i ∘ D.e) (D.region i) (D.region_open i)
    (fun _ hz => A.coord_mem_domain hz.2)
    (fun z hz => (D.forward i z hz.1 hz.2).2)

private theorem piece_smooth (i : ι) : (D.piece i).IsSmooth 2 :=
  (A.atlas.chart i).pullback_isSmooth (A.coord i ∘ D.e) (D.region i) (D.region_open i)
    (fun _ hz => A.coord_mem_domain hz.2)
    (fun z hz => (D.forward i z hz.1 hz.2).2) (A.atlas.smooth_chart i)
    (fun z hz => (D.forward i z hz.1 hz.2).1.contDiffWithinAt)

private theorem piece_eq {i j : ι} {y : V} (hy : y ∈ D.e.source)
    (hi : D.e y ∈ (A.coord i).source) (hj : D.e y ∈ (A.coord j).source) :
    (D.piece i).val y = (D.piece j).val y := by
  simp only [piece, MetricField.pullback, Function.comp_apply]
  rw [D.change_jacobian hy hi hj, Matrix.transpose_mul,
    (A.atlas.transition i j).isometry _ (A.overlap i j _ hi hj),
    A.change i j _ hi hj]
  simp only [tangentJacobian, Matrix.mul_assoc]

/-- Choose an old chart at each point. The resulting coefficients agree
locally with the pullback in any fixed chart containing that point. -/
theorem exists_chartMetric : Nonempty D.ChartMetric := by
  choose I hI using fun y : V => A.cover (D.e y)
  let g : MetricField 4 :=
    { domain := D.e.source
      isOpen_domain := D.e.open_source
      val := fun y => (D.piece (I y)).val y
      symm := fun y hy => (D.piece (I y)).symm y ⟨hy,hI y⟩
      det_ne_zero := fun y hy => (D.piece (I y)).det_ne_zero y ⟨hy,hI y⟩ }
  refine ⟨g,rfl,?_,fun i y hy hi => D.piece_eq hy (hI y) hi⟩
  intro a b y hy
  have hU : D.region (I y) ∈ 𝓝 y := (D.region_open (I y)).mem_nhds ⟨hy,hI y⟩
  have he : (fun z => g.val z a b) =ᶠ[𝓝 y] fun z => (D.piece (I y)).val z a b := by
    filter_upwards [hU] with z hz
    exact congrFun (congrFun (D.piece_eq hz.1 (hI z) hz.2) a) b
  exact (((D.piece_smooth (I y) a b).contDiffAt hU).congr_of_eventuallyEq he).contDiffWithinAt

end PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart
