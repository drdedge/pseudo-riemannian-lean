import PseudoRiemannian.Matter.EnergyConditions.PenroseLocalTheorem
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Coordinate regularity of a tangent-bundle metric

A `C4Metric` is a symmetric nondegenerate bilinear form on the tangent
bundle whose coefficients, as a section of the bundle of bilinear maps,
are C4. Its representation in every smooth coordinate chart is C4.
-/

noncomputable section

namespace PseudoRiemannian.Penrose

open Bundle Set
open scoped ContDiff Manifold Matrix

local notation "V" => (Fin 4 → ℝ)
local notation "I" => 𝓘(ℝ, V)
local notation "Bilin" => (V →L[ℝ] V →L[ℝ] ℝ)
local notation "T" => TangentSpace I

/-- A C4 pseudo-Riemannian metric on a four-dimensional smooth manifold. -/
structure C4Metric (M : Type*) [TopologicalSpace M] [ChartedSpace V M] [IsManifold I ∞ M] where
  form (p : M) : T p →L[ℝ] T p →L[ℝ] ℝ
  symm (p : M) (v w : T p) : form p v w = form p w v
  nondegenerate (p : M) : Function.Injective (form p)
  smooth : ContMDiff I (ModelWithCorners.prod I 𝓘(ℝ, Bilin)) 4
    (fun p => TotalSpace.mk' Bilin p (form p))

namespace C4Metric

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I ∞ M]
  (g : C4Metric M) (e : OpenPartialHomeomorph M V)
  (he : e ∈ IsManifold.maximalAtlas I ∞ M)

/-- The inverse coordinate map lifts model vectors to tangent vectors. -/
def coordinateLift (x : V) : V →L[ℝ] T (e.symm x) := mfderiv I I e.symm x

omit [IsManifold I ∞ M] in
include he in
private theorem chart_mdiff : e.MDifferentiable I I :=
  ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩

/-- On the chart target the coordinate lift is a fibrewise isomorphism. -/
def coordinateLiftEquiv {x : V} (hx : x ∈ e.target) : V ≃L[ℝ] T (e.symm x) :=
  (chart_mdiff e he).symm.mfderiv hx

omit [IsManifold I ∞ M] in
@[simp] theorem coordinateLiftEquiv_apply {x : V} (hx : x ∈ e.target) (v : V) :
    coordinateLiftEquiv e he hx v = coordinateLift e x v := rfl

omit [IsManifold I ∞ M] in
include he in
/-- The derivative of a chart and its inverse cancel on its source. -/
theorem coordinateLift_chart_mfderiv {p : M} (hp : p ∈ e.source) (v : T p) :
    coordinateLift e (e p) (mfderiv I I e p v) = v :=
  DFunLike.congr_fun ((chart_mdiff e he).symm_comp_deriv hp) v

private def basisVec (i : Fin 4) : V := Pi.single i 1

private theorem sum_basisVec (v : V) : (∑ i, v i • basisVec i) = v := by
  ext i
  simp [basisVec, Finset.sum_apply, Pi.single_apply]

private def entries (x : V) : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  g.form (e.symm x) (coordinateLift e x (basisVec i)) (coordinateLift e x (basisVec j))

private theorem pair_expand (x : V) (u v : V) :
    g.form (e.symm x) (coordinateLift e x u) (coordinateLift e x v) =
      ∑ i, ∑ j, g.entries e x i j * u i * v j := by
  conv_lhs => rw [← sum_basisVec u, ← sum_basisVec v]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, Finset.mul_sum, entries]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

include he in
private theorem entries_nondegenerate {x : V} (hx : x ∈ e.target) : (g.entries e x).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  let L := coordinateLiftEquiv e he hx
  apply L.injective
  apply g.nondegenerate (e.symm x)
  ext1 w
  obtain ⟨z, rfl⟩ := L.surjective w
  change g.form (e.symm x) (coordinateLift e x u) (coordinateLift e x z) =
    g.form (e.symm x) (coordinateLift e x v) (coordinateLift e x z)
  rw [g.symm _ (coordinateLift e x u), g.symm _ (coordinateLift e x v)]
  rw [g.pair_expand, g.pair_expand]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrow := congrFun huv i
  change (∑ j, g.entries e x i j * u j) = ∑ j, g.entries e x i j * v j at hrow
  have hsum (a : V) : (∑ j, g.entries e x i j * z i * a j) =
      (∑ j, g.entries e x i j * a j) * z i := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _
  rw [hsum u, hsum v, hrow]

/-- The metric field on the full target of a smooth coordinate chart. -/
def chart : MetricField 4 where
  domain := e.target
  isOpen_domain := e.open_target
  val := g.entries e
  symm x _ := by
    ext i j
    exact g.symm _ _ _
  det_ne_zero _ hx := g.entries_nondegenerate e he hx

@[simp] theorem chart_domain : (g.chart e he).domain = e.target := rfl

/-- The coordinate bilinear pairing is the original tangent-bundle pairing. -/
theorem chart_inner (x : V) (u v : V) :
    (g.chart e he).inner x u v =
      g.form (e.symm x) (coordinateLift e x u) (coordinateLift e x v) :=
  (g.pair_expand e x u v).symm

include he in
private theorem coordinateLift_contMDiffAt {x : V} (hx : x ∈ e.target) (v : V) :
    ContMDiffAt I (ModelWithCorners.tangent I) 4
      (fun y => (⟨e.symm y, coordinateLift e y v⟩ : TangentBundle I M)) x := by
  have hf : ContMDiffAt I (ModelWithCorners.tangent I) 4
      (fun y : V => (⟨y, v⟩ : TangentBundle I V)) x :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr (contDiffAt_const (c := v))
  have hg := contMDiffAt_symm_of_mem_maximalAtlas he hx
  exact (hg.contMDiffAt_tangentMap (by simp)).comp x hf

/-- An intrinsic C4 metric has C4 coefficients in every smooth chart. -/
theorem chart_smooth : (g.chart e he).IsSmooth 4 := by
  intro i j x hx
  have hψ := g.smooth.contMDiffAt.comp x
    ((contMDiffAt_symm_of_mem_maximalAtlas he hx).of_le (by simp : 4 ≤ ∞))
  have h : ContMDiffAt I (ModelWithCorners.prod I 𝓘(ℝ)) 4
      (fun y => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (e.symm y)
        (g.entries e y i j)) x :=
    hψ.clm_bundle_apply₂ (F₁ := V) (F₂ := V)
      (coordinateLift_contMDiffAt e he hx (basisVec i))
      (coordinateLift_contMDiffAt e he hx (basisVec j))
  rw [contMDiffAt_totalSpace_iff] at h
  exact h.2.contDiffAt.contDiffWithinAt

variable (f : OpenPartialHomeomorph M V) (hf : f ∈ IsManifold.maximalAtlas I ∞ M)

omit [IsManifold I ∞ M] in
include he hf in
private theorem transition_smooth :
    ContDiffOn ℝ 3 (e.symm.trans f : V → V) (e.symm.trans f).source := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact ((contMDiffOn_of_mem_maximalAtlas hf).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas he).mono
      fun _ hx => ((OpenPartialHomeomorph.trans_source e.symm f) ▸ hx).1)
    (fun _ hx => ((OpenPartialHomeomorph.trans_source e.symm f) ▸ hx).2)).of_le
    (by simp)

omit [IsManifold I ∞ M] in
include he hf in
private theorem transition_mfderiv {x : V} (hx : x ∈ (e.symm.trans f).source) :
    fderiv ℝ (e.symm.trans f : V → V) x =
      (mfderiv I I f (e.symm x)).comp (coordinateLift e x) := by
  rcases (OpenPartialHomeomorph.trans_source e.symm f ▸ hx) with ⟨hxe, hxf⟩
  have h := mfderiv_comp x ((chart_mdiff f hf).mdifferentiableAt hxf)
    ((chart_mdiff e he).mdifferentiableAt_symm hxe)
  have hmodel :
      mfderiv I I (e.symm.trans f : V → V) x = fderiv ℝ (e.symm.trans f : V → V) x := by
    rw [mfderiv_eq_fderiv]
    rfl
  exact hmodel.symm.trans h

omit [IsManifold I ∞ M] in
include he hf in
theorem transition_mulVec {x : V} (hx : x ∈ (e.symm.trans f).source) (v : V) :
    jacobian (e.symm.trans f : V → V) x *ᵥ v =
      mfderiv I I f (e.symm x) (coordinateLift e x v) := by
  have hs := transition_smooth e he f hf
  have hd := (hs.contDiffAt ((e.symm.trans f).open_source.mem_nhds hx)).differentiableAt
    (by decide)
  rw [tube_jacobian hd, LinearMap.toMatrix'_mulVec, ← ContinuousLinearMap.coe_coe,
    transition_mfderiv e he f hf hx]
  rfl

omit [IsManifold I ∞ M] in
include he hf in
/-- A chart transition transports coordinate vectors without changing their
intrinsic tangent vector. -/
theorem coordinateLift_transition {x : V} (hx : x ∈ (e.symm.trans f).source) (v : V) :
    coordinateLift f ((e.symm.trans f) x) (jacobian (e.symm.trans f : V → V) x *ᵥ v) =
      coordinateLift e x v := by
  have hxf : e.symm x ∈ f.source :=
    (show x ∈ e.target ∩ e.symm ⁻¹' f.source from
      OpenPartialHomeomorph.trans_source e.symm f ▸ hx).2
  change coordinateLift f (f (e.symm x)) _ = _
  rw [transition_mulVec e he f hf hx]
  exact DFunLike.congr_fun ((chart_mdiff f hf).symm_comp_deriv hxf) _

private theorem pullback_entry (m J : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (Jᵀ * m * J) i j = ∑ a, ∑ b, m a b * (J *ᵥ basisVec i) a * (J *ᵥ basisVec j) b := by
  have hcol (k l : Fin 4) : (J *ᵥ basisVec k) l = J l k := by
    simp [Matrix.mulVec, dotProduct, basisVec, Pi.single_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, hcol]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The coordinate change is an isometry on the actual chart overlap. -/
def transition : ChartTransition (g.chart e he) (g.chart f hf) where
  toFun := e.symm.trans f
  overlap := (e.symm.trans f).source
  isOpen_overlap := (e.symm.trans f).open_source
  subset_domain x hx := (OpenPartialHomeomorph.trans_source e.symm f ▸ hx).1
  mapsTo x hx := f.map_source ((OpenPartialHomeomorph.trans_source e.symm f ▸ hx).2)
  smooth := transition_smooth e he f hf
  det_ne_zero x hx := by
    rcases (OpenPartialHomeomorph.trans_source e.symm f ▸ hx) with ⟨hxe, hxf⟩
    apply isUnit_iff_ne_zero.mp
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro u v huv
    apply (coordinateLiftEquiv e he hxe).injective
    apply (chart_mdiff f hf).mfderiv_injective hxf
    exact (transition_mulVec e he f hf hx u).symm.trans
      (huv.trans (transition_mulVec e he f hf hx v))
  isometry x hx := by
    have hxf : e.symm x ∈ f.source :=
      (show x ∈ e.target ∩ e.symm ⁻¹' f.source from
        OpenPartialHomeomorph.trans_source e.symm f ▸ hx).2
    ext i j
    rw [pullback_entry]
    change (g.entries e x) i j = (g.chart f hf).inner ((e.symm.trans f) x) _ _
    rw [g.chart_inner, coordinateLift_transition e he f hf hx,
      coordinateLift_transition e he f hf hx]
    change _ = g.form (f.symm (f (e.symm x))) _ _
    exact congrArg (fun p => g.form p
      (coordinateLift e x (basisVec i)) (coordinateLift e x (basisVec j))) (f.left_inv hxf).symm

variable {ι : Type*} (coord : ι → OpenPartialHomeomorph M V)
  (hchart : ∀ i, coord i ∈ IsManifold.maximalAtlas I ∞ M)

/-- A family of smooth coordinates gives the corresponding metric atlas. -/
def metricAtlas : MetricAtlas ι 4 where
  chart i := g.chart (coord i) (hchart i)
  smooth_chart i := MetricField.IsSmooth.of_le (g.chart (coord i) (hchart i))
    (g.chart_smooth (coord i) (hchart i)) (by decide)
  transition i j := g.transition (coord i) (hchart i) (coord j) (hchart j)

theorem metricAtlas_overlap (i j : ι) (p : M)
    (hi : p ∈ (coord i).source) (hj : p ∈ (coord j).source) :
    coord i p ∈ ((g.metricAtlas coord hchart).transition i j).overlap := by
  change coord i p ∈ ((coord i).symm.trans (coord j)).source
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨(coord i).map_source hi, by simpa only [mem_preimage, (coord i).left_inv hi] using hj⟩

theorem metricAtlas_change (i j : ι) (p : M) (hi : p ∈ (coord i).source) :
    ((g.metricAtlas coord hchart).transition i j).toFun (coord i p) = coord j p := by
  change coord j ((coord i).symm (coord i p)) = coord j p
  rw [(coord i).left_inv hi]

/-- Any spacetime atlas made from these metric coefficients has a C4 metric
cover, by its existing topological chart cover. -/
theorem metricCover {A : SpacetimeAtlas M ι} (hA : A.atlas = g.metricAtlas coord hchart) :
    A.MetricCover := by
  intro p
  obtain ⟨i, hi⟩ := A.cover p
  refine ⟨i, ?_, hi⟩
  rw [hA]
  exact g.chart_smooth (coord i) (hchart i)

/-- Pointwise Lorentz signature, expressed by a linear isometry with the
diagonal form of signature `(-,+,+,+)` on each tangent fibre. -/
def LorentzSignature (q : ∀ p : M, T p →L[ℝ] T p →L[ℝ] ℝ) : Prop :=
  ∀ p, ∃ L : T p ≃L[ℝ] V, ∀ v w,
    q p v w = ∑ a, sigDiag 3 (-1) a * L v a * L w a

/-- A C4 tangent-bundle form of pointwise Lorentz signature is a C4 metric. -/
def ofLorentzSignature (q : ∀ p : M, T p →L[ℝ] T p →L[ℝ] ℝ)
    (hq : LorentzSignature q)
    (hs : ContMDiff I (ModelWithCorners.prod I 𝓘(ℝ, Bilin)) 4
      (fun p => TotalSpace.mk' Bilin p (q p))) : C4Metric M where
  form := q
  smooth := hs
  symm p v w := by
    obtain ⟨L, hL⟩ := hq p
    simp only [hL]
    exact Finset.sum_congr rfl fun a _ => mul_right_comm _ _ _
  nondegenerate p := by
    intro v w heq
    obtain ⟨L, hL⟩ := hq p
    apply L.injective
    ext a
    have he := DFunLike.congr_fun heq (L.symm (basisVec a))
    simp only [hL, L.apply_symm_apply, basisVec, Pi.single_apply, mul_ite, mul_zero, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at he
    exact mul_left_cancel₀ (sigDiag_ne_zero (by norm_num) a) he

/-- Every chart of an intrinsic Lorentz metric has the corresponding
pointwise coframe witness. -/
theorem chart_lorentzian (hg : LorentzSignature g.form) (x : V) (hx : x ∈ e.target) :
    ∃ C : Matrix (Fin 4) (Fin 4) ℝ, C.det ≠ 0 ∧
      ∀ i j, (g.chart e he).val x i j = ∑ a, sigDiag 3 (-1) a * C a i * C a j := by
  obtain ⟨L, hL⟩ := hg (e.symm x)
  let E := (coordinateLiftEquiv e he hx).trans L
  let C := E.toLinearEquiv.toLinearMap.toMatrix'
  refine ⟨C, ?_, ?_⟩
  · change E.toLinearEquiv.toLinearMap.toMatrix'.det ≠ 0
    rw [LinearMap.det_toMatrix']
    exact E.toLinearEquiv.isUnit_det'.ne_zero
  · intro i j
    exact hL (coordinateLift e x (basisVec i)) (coordinateLift e x (basisVec j))

end C4Metric

end PseudoRiemannian.Penrose
