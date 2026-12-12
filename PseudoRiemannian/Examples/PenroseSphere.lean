import Mathlib.Geometry.Manifold.Instances.Sphere
import PseudoRiemannian.Examples.PenroseMinkowski

/-!
# A compact spacelike two-sphere in Minkowski space

Mathlib's sphere uses Euclidean two-space as its chart model. We transport
the charts to the coordinate space used by the Penrose interface and
prove that the identity between the two manifold structures is C³ in
both directions. The differential of the inclusion remains injective.

The unit sphere at time zero then instantiates every surface hypothesis
except negative null expansions. We also check the two explicit radial
null normals. Both comparison proofs rule out the negative-expansion
condition using null completeness of Minkowski space.
-/

noncomputable section

namespace PseudoRiemannian.Penrose.Minkowski

open scoped ContDiff Manifold RealInnerProductSpace
open Set Function Metric

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "A" => EuclideanSpace ℝ (Fin 3)
local notation "B" => (Fin 2 → ℝ)
local notation "V" => (Fin 4 → ℝ)
local notation "J" => 𝓘(ℝ, E)
local notation "Iₛ" => 𝓘(ℝ, B)
local notation "I₄" => 𝓘(ℝ, V)
local notation "K" => 𝓘(ℝ, A)

/-- The standard unit two-sphere in Euclidean three-space. -/
abbrev SphereTwo := ↥(sphere (0 : A) 1)
local notation "S" => SphereTwo

/-! ## Transport of the stereographic charts -/

private def changeModel : E ≃L[ℝ] B := EuclideanSpace.equiv (Fin 2) ℝ

private def roundChart (x : S) : OpenPartialHomeomorph S B :=
  (chartAt E x).trans changeModel.toHomeomorph.toOpenPartialHomeomorph

scoped instance : ChartedSpace B S where
  atlas := Set.range roundChart
  chartAt := roundChart
  mem_chart_source x := ⟨mem_chart_source E x, Set.mem_univ _⟩
  chart_mem_atlas x := ⟨x, rfl⟩

private theorem transition (x y : S) (z : B)
    (hz : z ∈ ((roundChart x).symm.trans (roundChart y)).source) :
    ContDiffAt ℝ 3 ((roundChart x).symm.trans (roundChart y)) z := by
  have h1 : changeModel.symm z ∈ (chartAt E x).target := hz.1.2
  have h2 : (chartAt E x).symm (changeModel.symm z) ∈ (chartAt E y).source := hz.2.1
  have hc := (contMDiffOn_chart_symm (I := J) (n := 3) (x := x)).contMDiffAt
    ((chartAt E x).open_target.mem_nhds h1)
  have hd := (contMDiffOn_chart (I := J) (n := 3) (x := y)).contMDiffAt
    ((chartAt E y).open_source.mem_nhds h2)
  have hcd := (hd.comp (changeModel.symm z) hc).contDiffAt
  exact changeModel.contDiff.contDiffAt.comp z
    (hcd.comp z changeModel.symm.contDiff.contDiffAt)

scoped instance : IsManifold Iₛ 3 S := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ z hz
  exact (transition x y z hz.1).contDiffWithinAt

private theorem toEuclidean : ContMDiff Iₛ J 3 (@id S) := by
  intro x
  apply contMDiffAt_iff_source.mpr
  have h1 : changeModel.symm (changeModel (chartAt E x x)) ∈ (chartAt E x).target := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (chartAt E x).map_source (mem_chart_source E x)
  have hc := (contMDiffOn_chart_symm (I := J) (n := 3) (x := x)).contMDiffAt
    ((chartAt E x).open_target.mem_nhds h1)
  exact (hc.comp (changeModel (chartAt E x x))
    changeModel.symm.contDiff.contMDiff.contMDiffAt).contMDiffWithinAt

private theorem fromEuclidean : ContMDiff J Iₛ 3 (@id S) := by
  intro x
  refine contMDiffAt_iff_target.mpr ⟨continuousAt_id, ?_⟩
  have hc := (contMDiffOn_chart (I := J) (n := 3) (x := x)).contMDiffAt
    ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))
  exact changeModel.contDiff.contMDiff.contMDiffAt.comp x hc

private theorem toEuclidean_injective (x : S) : Injective (mfderiv Iₛ J id x) := by
  have h := mfderiv_comp x (fromEuclidean.contMDiffAt.mdifferentiableAt (by norm_num))
    (toEuclidean.contMDiffAt.mdifferentiableAt (by norm_num))
  rw [id_comp, mfderiv_id] at h
  intro v w hv
  have he := congrArg (mfderiv J Iₛ id x) hv
  change ((mfderiv J Iₛ id (id x)).comp (mfderiv Iₛ J id x)) v =
    ((mfderiv J Iₛ id (id x)).comp (mfderiv Iₛ J id x)) w at he
  rw [← h] at he
  exact he

/-! ## The time-zero embedding -/

scoped instance : Nonempty S := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype

local instance : Fact (Module.finrank ℝ A = 2 + 1) := ⟨by simp⟩

private theorem inclusion_smooth : ContMDiff Iₛ K 3 ((↑) : S → A) :=
  (show ContMDiff J K 3 ((↑) : S → A) from contMDiff_coe_sphere).comp toEuclidean

private theorem inclusion_derivative (x : S) :
    mfderiv Iₛ K ((↑) : S → A) x =
      (mfderiv J K ((↑) : S → A) x).comp (mfderiv Iₛ J id x) := by
  have hc : ContMDiff J K 3 ((↑) : S → A) := contMDiff_coe_sphere
  exact mfderiv_comp x (hc.contMDiffAt.mdifferentiableAt (by norm_num))
    (toEuclidean.contMDiffAt.mdifferentiableAt (by norm_num))

private theorem inclusion_injective (x : S) :
    Injective (mfderiv Iₛ K ((↑) : S → A) x) := by
  rw [inclusion_derivative]
  exact (injective_mvfderiv_subtypeVal_sphere (n := 2) x).comp (toEuclidean_injective x)

private theorem inclusion_orthogonal (x : S) (w : TangentSpace Iₛ x) :
    ⟪(x : A), (mfderiv Iₛ K ((↑) : S → A) x w : A)⟫ = 0 := by
  rw [inclusion_derivative]
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
  rw [← range_mvfderiv_subtypeVal (n := 2) x]
  exact ⟨mfderiv Iₛ J id x w, rfl⟩

private def spatial : A →L[ℝ] V :=
  ContinuousLinearMap.pi (Fin.cons (α := fun _ => A →L[ℝ] ℝ) 0
    (fun i : Fin 3 => EuclideanSpace.proj i))

private theorem spatial_succ (p : A) (i : Fin 3) : spatial p i.succ = p i := by
  simp [spatial]

private theorem spatial_injective : Injective spatial := by
  intro v w h
  ext i
  rw [← spatial_succ, ← spatial_succ, h]

/-- The spatial inclusion with time coordinate zero. -/
def roundEmbedding : S → V := spatial ∘ Subtype.val

theorem roundEmbedding_contMDiff : ContMDiff Iₛ I₄ 3 roundEmbedding :=
  spatial.contDiff.contMDiff.comp inclusion_smooth

theorem roundEmbedding_isEmbedding : Topology.IsEmbedding roundEmbedding :=
  (roundEmbedding_contMDiff.continuous.isClosedEmbedding
    (spatial_injective.comp Subtype.val_injective)).isEmbedding

theorem roundEmbedding_time (p : S) : roundEmbedding p 0 = 0 := rfl

private theorem roundEmbedding_derivative (p : S) (w : TangentSpace Iₛ p) :
    (mfderiv Iₛ I₄ roundEmbedding p w : V) =
      spatial (mfderiv Iₛ K ((↑) : S → A) p w) := by
  unfold roundEmbedding
  rw [mfderiv_comp p (spatial.contDiff.contMDiff.contMDiffAt.mdifferentiableAt
    (show (3 : ℕ∞ω) ≠ 0 by norm_num)) (inclusion_smooth.contMDiffAt.mdifferentiableAt
      (by norm_num)), mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

private theorem spatial_inner (v w : A) : mink (spatial v) (spatial w) = ⟪v, w⟫ := by
  rw [mink_coordinates, PiLp.inner_apply, Fin.sum_univ_three]
  change -((0 : ℝ) * 0) + v 0 * w 0 + v 1 * w 1 + v 2 * w 2 = _
  simp [mul_comm]

private theorem spatial_norm (v : A) : mink (spatial v) (spatial v) = ‖v‖ ^ 2 := by
  rw [spatial_inner, real_inner_self_eq_norm_sq]

/-- At time zero the Minkowski norm squared is the squared spatial radius. -/
theorem roundEmbedding_range : range roundEmbedding = {p | p 0 = 0 ∧ mink p p = 1} := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨roundEmbedding_time x, ?_⟩
    have hx : ‖(x : A)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    change mink (spatial x) (spatial x) = 1
    rw [spatial_norm, hx, one_pow]
  · rintro ⟨ht, hm⟩
    let v : A := WithLp.toLp 2 (fun i : Fin 3 => p i.succ)
    have he : spatial v = p := by
      ext i
      cases i using Fin.cases with
      | zero => exact ht.symm
      | succ i => exact spatial_succ v i
    have hv : ‖v‖ ^ 2 = 1 := by rw [← spatial_norm, he, hm]
    exact ⟨⟨v, mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg v])⟩, he⟩

/-- The pullback metric is positive on every nonzero tangent vector. -/
theorem roundEmbedding_spacelike : metric.Spacelike roundEmbedding := by
  intro p w hw
  rw [metric_form, roundEmbedding_derivative]
  erw [spatial_norm]
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro h
  exact hw (inclusion_injective p (h.trans (map_zero _).symm))

/-! ## The two null normals and the failure of trapping -/

/-- For either sign the explicit radial null vector meets the normalization
and orthogonality tests of `NegativeNormalizedExpansions` at every point. -/
theorem round_normal (p : S) (a : ℝ) (ha : a ^ 2 = 1) :
    let u : TangentSpace I₄ (roundEmbedding p) := e0 + a • roundEmbedding p
    metric.form (roundEmbedding p) u u = 0 ∧
    metric.form (roundEmbedding p) u (W0.field (roundEmbedding p)) = -1 ∧
    ∀ w : TangentSpace Iₛ p, metric.form (roundEmbedding p) u
      (mfderiv Iₛ I₄ roundEmbedding p w) = 0 := by
  have he : mink e0 e0 = -1 := by simp [mink_coordinates, e0]
  have h₁ (v : A) : mink e0 (spatial v) = 0 := by
    have ht : spatial v 0 = 0 := rfl
    simp [mink_coordinates, e0, ht]
  have h₂ : mink (roundEmbedding p) e0 = 0 := by
    simp [mink_coordinates, e0, roundEmbedding_time]
  have h₃ : mink (roundEmbedding p) (roundEmbedding p) = 1 :=
    (show roundEmbedding p ∈ {q | q 0 = 0 ∧ mink q q = 1} from
      roundEmbedding_range ▸ mem_range_self p).2
  have h₄ : mink e0 (roundEmbedding p) = 0 := h₁ p
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · change mink (e0 + a • roundEmbedding p) (e0 + a • roundEmbedding p) = 0
    simp only [map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul, h₄, h₂, he, h₃]
    nlinarith
  · change mink (e0 + a • roundEmbedding p) e0 = -1
    simp [h₂, he]
  · intro w
    change mink (e0 + a • roundEmbedding p) (mfderiv Iₛ I₄ roundEmbedding p w) = 0
    rw [roundEmbedding_derivative]
    change mink (e0 + a • spatial p) (spatial (mfderiv Iₛ K ((↑) : S → A) p w)) = 0
    erw [map_add, map_smul, add_apply, smul_apply,
      h₁, spatial_inner, inclusion_orthogonal]
    simp

/-- The direct comparison applied to the concrete unit sphere. -/
theorem round_not_trapped_direct :
    ¬ metric.NegativeNormalizedExpansions minkowski_lorentz W0 roundEmbedding
      roundEmbedding_isEmbedding roundEmbedding_contMDiff roundEmbedding_spacelike :=
  minkowski_no_trapped_surface_direct roundEmbedding roundEmbedding_isEmbedding
    roundEmbedding_contMDiff roundEmbedding_spacelike

/-- The optical comparison applied to the same unit sphere. -/
theorem round_not_trapped_optical :
    ¬ metric.NegativeNormalizedExpansions minkowski_lorentz W0 roundEmbedding
      roundEmbedding_isEmbedding roundEmbedding_contMDiff roundEmbedding_spacelike :=
  minkowski_no_trapped_surface_optical roundEmbedding roundEmbedding_isEmbedding
    roundEmbedding_contMDiff roundEmbedding_spacelike

end PseudoRiemannian.Penrose.Minkowski
