import PseudoRiemannian.Matter.EnergyConditions.PenroseNextSmoothCover

/-!
# A common observer on all comparison charts

Extend a C² timelike field from a smooth subcover to a C³ atlas. Although
the choice of source chart can jump, each local representative agrees on
a neighbourhood with the transform from a single fixed source chart.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Function
open scoped Topology ContDiff Manifold Matrix

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

variable (j : M → ι) (hj : ∀ p, p ∈ (A.coord (j p)).source)
  (W : (A.subatlas j (fun p => ⟨p,hj p⟩)).TimelikeField)

private noncomputable def extendVal (i : ι) (y : V) : V :=
  let p := (A.coord i).symm y
  A.tangentChange (j p) i p (W.val p (A.coord (j p) p))

private theorem extendVal_eq {i : ι} {p q : M} (hi : p ∈ (A.coord i).source)
    (hq : p ∈ (A.coord (j q)).source) :
    A.extendVal j hj W i (A.coord i p) =
      A.tangentChange (j q) i p (W.val q (A.coord (j q) p)) := by
  simp only [extendVal, (A.coord i).left_inv hi]
  have hc : A.tangentJacobian (j p) (j q) p *ᵥ W.val p (A.coord (j p) p) =
      W.val q (A.coord (j q) p) := W.change p q p (hj p) hq
  change A.tangentJacobian (j p) i p *ᵥ _ = A.tangentJacobian (j q) i p *ᵥ _
  rw [← hc, Matrix.mulVec_mulVec, A.tangentJacobian_comp (hj p) hq hi]

private theorem extendVal_contDiff (i : ι) :
    ContDiffOn ℝ 2 (A.extendVal j hj W i) (A.atlas.chart i).domain := by
  intro y hy
  rw [← A.target] at hy
  let e := A.coord i
  let p := e.symm y
  have hi : p ∈ e.source := e.map_target hy
  have hp : e p = y := e.right_inv hy
  let f := (A.atlas.transition i (j p)).toFun
  let t := A.atlas.transition (j p) i
  have hfy : f y = A.coord (j p) p := by
    rw [← hp]
    exact A.change i (j p) p hi (hj p)
  have hf : ContDiffAt ℝ 2 f y := by
    have hov := A.overlap i (j p) p hi (hj p)
    rw [hp] at hov
    exact (((A.atlas.transition i (j p)).smooth).contDiffAt
      ((A.atlas.transition i (j p)).isOpen_overlap.mem_nhds hov)).of_le (by decide)
  have hw : ContDiffAt ℝ 2 (W.val p) (f y) := by
    rw [hfy]
    exact (W.contDiffOn p).contDiffAt
      ((A.atlas.chart (j p)).isOpen_domain.mem_nhds (A.coord_mem_domain (hj p)))
  have ht : ContDiffAt ℝ 2 (fun z => jacobian t.toFun (f z) *ᵥ W.val p (f z)) y := by
    refine contDiffAt_pi.mpr fun μ => ?_
    change ContDiffAt ℝ 2 (fun z => ∑ ν, jacobian t.toFun (f z) μ ν * W.val p (f z) ν) y
    refine ContDiffAt.sum fun ν _ => ?_
    refine ContDiffAt.mul ?_ (contDiffAt_pi.mp (hw.comp y hf) ν)
    apply ContDiffAt.comp y _ hf
    apply (contDiffOn_jacobian t.isOpen_overlap t.smooth μ ν).contDiffAt
    rw [hfy]
    exact t.isOpen_overlap.mem_nhds (A.overlap (j p) i p (hj p) hi)
  apply ContDiffAt.contDiffWithinAt
  apply ht.congr_of_eventuallyEq
  have he := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hy)
  filter_upwards [e.open_target.mem_nhds hy,
    he ((A.coord (j p)).open_source.mem_nhds (hj p))] with z hz hzj
  have hh := A.extendVal_eq j hj W (e.map_target hz) hzj
  have hchange := A.change i (j p) (e.symm z) (e.map_target hz) hzj
  have hz' : A.coord i (e.symm z) = z := e.right_inv hz
  rw [hz'] at hh hchange
  have hzh : f z = A.coord (j p) (e.symm z) := hchange
  rw [hzh]
  exact hh

noncomputable def extendObserver (ho : A.ConsistentTimeOrientation) : A.TimelikeField where
  val := A.extendVal j hj W
  contDiffOn := A.extendVal_contDiff j hj W
  change i k p hi hk := by
    rw [A.extendVal_eq j hj W hi (hj p), A.extendVal_eq j hj W hk (hj p)]
    change A.tangentJacobian i k p *ᵥ (A.tangentJacobian (j p) i p *ᵥ _) =
      A.tangentJacobian (j p) k p *ᵥ _
    rw [Matrix.mulVec_mulVec, A.tangentJacobian_comp (hj p) hi hk]
  future i y hy := by
    rw [← A.target] at hy
    obtain ⟨p,hp,rfl⟩ := (A.coord i).surjOn hy
    rw [A.extendVal_eq j hj W hp (hj p)]
    have h := W.future p _ (A.coord_mem_domain (hj p))
    exact A.tangentChange_future ho (hj p) hp h.1 h.2

theorem exists_observer [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
    [T2Space M] [SecondCountableTopology M] (hs : A.SmoothCover)
    (ho : A.ConsistentTimeOrientation) (hc : A.ContinuousTimeCoframe) :
    Nonempty A.TimelikeField := by
  choose i hi hsmooth using hs
  let D := A.subatlas i (fun p => ⟨p,hi p⟩)
  have hd : D.ConsistentTimeOrientation := fun x y => ho (i x) (i y)
  have ht : D.ContinuousTimeCoframe := fun x => hc (i x)
  obtain ⟨W⟩ := D.exists_timelikeField hsmooth hd ht
  exact ⟨A.extendObserver i hi W ho⟩

end PseudoRiemannian.Penrose.SpacetimeAtlas
