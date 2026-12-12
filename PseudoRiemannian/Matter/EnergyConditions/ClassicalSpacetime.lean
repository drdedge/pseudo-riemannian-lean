import PseudoRiemannian.Matter.EnergyConditions.ClassicalRegularity
import PseudoRiemannian.Matter.EnergyConditions.PenroseClassicalAtlas

/-! # The spacetime atlas of an intrinsic time-oriented Lorentz metric -/

namespace PseudoRiemannian.Penrose.C4Metric

open Set
open scoped ContDiff Manifold Matrix

local notation "V" => (Fin 4 → ℝ)
local notation "I" => 𝓘(ℝ, V)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I ∞ M]
  (g : C4Metric M)

/-- A continuous timelike section picks out the time orientation of the
metric by the sign of the metric pairing. -/
structure TimeOrientation where
  field (p : M) : TangentSpace I p
  continuous : Continuous (fun p => (⟨p, field p⟩ : TangentBundle I M))
  timelike (p : M) : g.form p (field p) (field p) < 0

variable {ι : Type*} (coord : ι → OpenPartialHomeomorph M V)
  (hchart : ∀ i, coord i ∈ IsManifold.maximalAtlas I ∞ M)

/-- The global observer has compatible continuous components in every
chart. Timelikeness is preserved by taking coordinate components. -/
noncomputable def TimeOrientation.toReference (W : g.TimeOrientation) :
    (g.metricAtlas coord hchart).TimelikeReference coord where
  val i := tangentSectionCoordinates (coord i) W.field
  continuousOn i := continuousOn_tangentSectionCoordinates (coord i) W.field (hchart i) W.continuous
  timelike i x hx := by
    change (g.chart (coord i) (hchart i)).inner x
      (tangentSectionCoordinates (coord i) W.field x)
      (tangentSectionCoordinates (coord i) W.field x) < 0
    rw [g.chart_inner]
    change g.form ((coord i).symm x)
      (mfderiv I I (coord i).symm x (tangentSectionCoordinates (coord i) W.field x))
      (mfderiv I I (coord i).symm x (tangentSectionCoordinates (coord i) W.field x)) < 0
    rw [lift_tangentSectionCoordinates (coord i) W.field (hchart i) hx]
    exact W.timelike ((coord i).symm x)
  change i j p hi hj := by
    let e := coord i
    let f := coord j
    let x := e p
    let y := f p
    have hx : x ∈ e.target := e.map_source hi
    have hy : y ∈ f.target := f.map_source hj
    have h := g.metricAtlas_overlap coord hchart i j p hi hj
    have hxy : (e.symm.trans f) x = y := g.metricAtlas_change coord hchart i j p hi
    apply (coordinateLiftEquiv f (hchart j) hy).injective
    simp only [coordinateLiftEquiv_apply]
    have hcomp := coordinateLift_transition e (hchart i) f (hchart j) h
      (tangentSectionCoordinates e W.field x)
    rw [hxy] at hcomp
    change coordinateLift f y (jacobian (e.symm.trans f : V → V) x *ᵥ
      tangentSectionCoordinates e W.field x) =
        coordinateLift f y (tangentSectionCoordinates f W.field y)
    rw [hcomp]
    change mfderiv I I e.symm x (tangentSectionCoordinates e W.field x) =
      mfderiv I I f.symm y (tangentSectionCoordinates f W.field y)
    rw [lift_tangentSectionCoordinates e W.field (hchart i) hx,
      lift_tangentSectionCoordinates f W.field (hchart j) hy]
    change W.field (e.symm (e p)) = W.field (f.symm (f p))
    rw [e.left_inv hi, f.left_inv hj]

variable (cover : ∀ p, ∃ i, p ∈ (coord i).source)
  (hg : LorentzSignature g.form) (W : g.TimeOrientation)

/-- Construct the atlas used in Penrose's theorem from an intrinsic
time-oriented Lorentz metric and a family of smooth coordinate charts. -/
noncomputable def toSpacetimeAtlas : SpacetimeAtlas M ι :=
  (g.metricAtlas coord hchart).withTimeOrientation coord cover (fun _ => rfl)
    (g.metricAtlas_overlap coord hchart)
    (fun i j p hi _ => g.metricAtlas_change coord hchart i j p hi)
    (fun i => g.chart_lorentzian (coord i) (hchart i) hg)
    (TimeOrientation.toReference g coord hchart W)

@[simp] theorem toSpacetimeAtlas_coord (i : ι) :
    (g.toSpacetimeAtlas coord hchart cover hg W).coord i = coord i := rfl

@[simp] theorem toSpacetimeAtlas_chart (i : ι) :
    (g.toSpacetimeAtlas coord hchart cover hg W).atlas.chart i = g.chart (coord i) (hchart i) := rfl

theorem toSpacetimeAtlas_smoothCover : (g.toSpacetimeAtlas coord hchart cover hg W).SmoothCover :=
  (g.toSpacetimeAtlas coord hchart cover hg W).smoothCover_of_all hchart

theorem toSpacetimeAtlas_metricCover : (g.toSpacetimeAtlas coord hchart cover hg W).MetricCover :=
  g.metricCover coord hchart rfl

theorem toSpacetimeAtlas_consistentTimeOrientation :
    (g.toSpacetimeAtlas coord hchart cover hg W).ConsistentTimeOrientation := by
  unfold toSpacetimeAtlas
  exact MetricAtlas.withTimeOrientation_consistent _ _ _ _ _ _ _ _

theorem toSpacetimeAtlas_continuousTimeCoframe :
    (g.toSpacetimeAtlas coord hchart cover hg W).ContinuousTimeCoframe := by
  unfold toSpacetimeAtlas
  exact MetricAtlas.withTimeOrientation_continuous _ _ _ _ _ _ _ _

/-- For any vector in a smooth chart, the constructed atlas's future
test is precisely the negative intrinsic pairing with the time orientation. -/
theorem toSpacetimeAtlas_future_iff (i : ι) {x : V} (hx : x ∈ (coord i).target) (v : V) :
    ((g.toSpacetimeAtlas coord hchart cover hg W).coframe i).IsFutureDirected x v ↔
      g.form ((coord i).symm x) (coordinateLift (coord i) x v) (W.field ((coord i).symm x)) < 0 := by
  unfold toSpacetimeAtlas
  refine Iff.trans (MetricAtlas.withTimeOrientation_future_iff (g.metricAtlas coord hchart)
    coord cover (fun _ => rfl) (g.metricAtlas_overlap coord hchart)
    (fun i j p hi _ => g.metricAtlas_change coord hchart i j p hi)
    (fun i => g.chart_lorentzian (coord i) (hchart i) hg)
    (TimeOrientation.toReference g coord hchart W) i hx v) ?_
  change (g.chart (coord i) (hchart i)).inner x v
    (tangentSectionCoordinates (coord i) W.field x) < 0 ↔ _
  rw [g.chart_inner]
  change g.form ((coord i).symm x) (coordinateLift (coord i) x v)
    (mfderiv I I (coord i).symm x (tangentSectionCoordinates (coord i) W.field x)) < 0 ↔ _
  rw [lift_tangentSectionCoordinates (coord i) W.field (hchart i) hx]

/-- Use the distinguished Mathlib chart at each event when no separate
family of comparison coordinates is specified. -/
noncomputable abbrev canonicalSpacetimeAtlas : SpacetimeAtlas M M :=
  g.toSpacetimeAtlas (chartAt V) (fun p => IsManifold.chart_mem_maximalAtlas p)
    (fun p => ⟨p, mem_chart_source V p⟩) hg W

end PseudoRiemannian.Penrose.C4Metric
