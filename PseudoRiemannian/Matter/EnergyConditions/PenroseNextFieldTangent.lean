import PseudoRiemannian.Matter.EnergyConditions.PenroseNextField
import PseudoRiemannian.Matter.EnergyConditions.PenroseTubeSmooth
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # Tangent-bundle realization of a chartwise timelike vector field -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Function
open scoped ContDiff Manifold Matrix Topology

local notation "V" => (Fin 4 → ℝ)
local notation "I" => 𝓘(ℝ, V)

variable {M : Type*} [TopologicalSpace M] {ι : Type*}
  (A : SpacetimeAtlas M ι) [ChartedSpace V M]

/-- The coordinate Jacobian gives the tangent change, as a composition of
manifold derivatives of the destination chart and the source chart inverse. -/
theorem tangentChange_eq_mfderiv
    (hchart : ∀ i, A.coord i ∈ IsManifold.maximalAtlas I ∞ M)
    {i j : ι} {p : M} (hi : p ∈ (A.coord i).source) (hj : p ∈ (A.coord j).source)
    (v : V) :
    A.tangentChange i j p v =
      mfderiv I I (A.coord j) p (mfderiv I I (A.coord i).symm (A.coord i p) v) := by
  let x := A.coord i p
  let f := (A.atlas.transition i j).toFun
  let g : V → V := A.coord j ∘ (A.coord i).symm
  have htarget : x ∈ (A.coord i).target := (A.coord i).map_source hi
  have hsymm := contMDiffAt_symm_of_mem_maximalAtlas (hchart i) htarget
  have hj': (A.coord i).symm x ∈ (A.coord j).source := by
    simpa only [x, (A.coord i).left_inv hi] using hj
  have hcoord := contMDiffAt_of_mem_maximalAtlas (hchart j) hj'
  have he : f =ᶠ[𝓝 x] g := by
    have hcont := (A.coord i).continuousOn_symm.continuousAt
      ((A.coord i).open_target.mem_nhds htarget)
    filter_upwards [(A.coord i).open_target.mem_nhds htarget,
      hcont ((A.coord j).open_source.mem_nhds hj')] with y hy hyj
    calc
      f y = f (A.coord i ((A.coord i).symm y)) :=
        congrArg f ((A.coord i).right_inv hy).symm
      _ = g y := A.change i j _ ((A.coord i).map_target hy) hyj
  have hd : DifferentiableAt ℝ f x :=
    ((A.atlas.transition i j).smooth.contDiffAt
      ((A.atlas.transition i j).isOpen_overlap.mem_nhds (A.overlap i j p hi hj))).differentiableAt
      (by decide)
  change jacobian f x *ᵥ v = _
  rw [tube_jacobian hd, LinearMap.toMatrix'_mulVec]
  change fderiv ℝ f x v = _
  rw [he.fderiv_eq]
  have hm : mfderiv I I g x v = fderiv ℝ g x v := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [← hm,
    mfderiv_comp x (hcoord.mdifferentiableAt (by simp)) (hsymm.mdifferentiableAt (by simp))]
  let w : V := mfderiv I I (A.coord i).symm x v
  change mfderiv I I (A.coord j) ((A.coord i).symm x) w =
    mfderiv I I (A.coord j) p w
  exact congrArg (fun q : M => (mfderiv I I (A.coord j) q w : V)) ((A.coord i).left_inv hi)

private theorem chart_mDifferentiable
    (hchart : ∀ i, A.coord i ∈ IsManifold.maximalAtlas I ∞ M) (i : ι) :
    (A.coord i).MDifferentiable I I :=
  ⟨(contMDiffOn_of_mem_maximalAtlas (hchart i)).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas (hchart i)).mdifferentiableOn (by simp)⟩

namespace TimelikeField

variable {A} (W : A.TimelikeField)

private noncomputable def chartAtPoint (p : M) : ι := (A.cover p).choose

omit [ChartedSpace V M] in
private theorem chartAtPoint_mem (p : M) : p ∈ (A.coord (chartAtPoint (A := A) p)).source :=
  (A.cover p).choose_spec

/-- The intrinsic tangent vector associated with the coordinate field. -/
noncomputable def toTangentSection (p : M) : TangentSpace I p :=
  let i := chartAtPoint (A := A) p
  mfderiv I I (A.coord i).symm (A.coord i p) (W.val i (A.coord i p))

/-- Every atlas chart recovers the original chart representative. -/
theorem mfderiv_toTangentSection
    (hchart : ∀ i, A.coord i ∈ IsManifold.maximalAtlas I ∞ M)
    {j : ι} {p : M} (hj : p ∈ (A.coord j).source) :
    mfderiv I I (A.coord j) p (W.toTangentSection p) = W.val j (A.coord j p) := by
  unfold toTangentSection
  exact (A.tangentChange_eq_mfderiv hchart (chartAtPoint_mem (A := A) p) hj _).symm.trans
    (W.change _ j p (chartAtPoint_mem (A := A) p) hj)

private theorem toTangentSection_eq_symm
    (hchart : ∀ i, A.coord i ∈ IsManifold.maximalAtlas I ∞ M)
    {j : ι} {p : M} (hj : p ∈ (A.coord j).source) :
    W.toTangentSection p =
      mfderiv I I (A.coord j).symm (A.coord j p) (W.val j (A.coord j p)) := by
  rw [← W.mfderiv_toTangentSection hchart hj]
  have he := (chart_mDifferentiable A hchart j).symm_comp_deriv hj
  exact (DFunLike.congr_fun he (W.toTangentSection p)).symm

/-- The intrinsic field is a C² section of the tangent bundle. -/
theorem contMDiff_toTangentSection
    [IsManifold I ∞ M] (hchart : ∀ i, A.coord i ∈ IsManifold.maximalAtlas I ∞ M) :
    ContMDiff I (ModelWithCorners.tangent I) 2 (fun p => (⟨p, W.toTangentSection p⟩ : TangentBundle I M)) := by
  intro p
  obtain ⟨i, hi⟩ := A.cover p
  let e := A.coord i
  let f (z : V) : TangentBundle I V := ⟨z, W.val i z⟩
  have hf : ContMDiffAt I (ModelWithCorners.tangent I) 2 f (e p) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr
      ((W.contDiffOn i).contDiffAt ((A.atlas.chart i).isOpen_domain.mem_nhds
        (A.coord_mem_domain hi)))
  have he : ContMDiffAt I I 2 e p :=
    (contMDiffAt_of_mem_maximalAtlas (hchart i) hi).of_le (by simp)
  have hsymm := contMDiffAt_symm_of_mem_maximalAtlas (hchart i) (e.map_source hi)
  have ht : ContMDiffAt (ModelWithCorners.tangent I) (ModelWithCorners.tangent I) 2
      (tangentMap I I e.symm) (f (e p)) :=
    hsymm.contMDiffAt_tangentMap (by simp)
  apply (ht.comp p (hf.comp p he)).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hi] with q hq
  change (⟨q, W.toTangentSection q⟩ : TangentBundle I M) =
    ⟨e.symm (e q), mfderiv I I e.symm (e q) (W.val i (e q))⟩
  exact Bundle.TotalSpace.ext (e.left_inv hq).symm (by
    rw [W.toTangentSection_eq_symm hchart hq]
    rfl)

end TimelikeField

end PseudoRiemannian.Penrose.SpacetimeAtlas
