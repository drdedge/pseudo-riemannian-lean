import PseudoRiemannian.Examples.PenroseSphere
import PseudoRiemannian.Matter.EnergyConditions.ClassicalMeanReparam

/-!
# Signed null expansions of the unit sphere in Minkowski space

The time-zero sphere satisfies two scalar constraints. Differentiating
them shows that the radial fields `e₀ + a • p` are normal along each
surface patch. In flat coordinates the derivative of this field in a
tangent direction is just `a` times that direction. Its trace against
the two orthonormal tangents is `2 * a`.

The normal-germ identity expresses this trace using the same embedded
mean curvature as the intrinsic Penrose hypothesis. With `a = ±1`, the
fields are the two normalized null normals verified in `round_normal`.
This sign check uses neither null completeness nor the Penrose theorem.
-/

noncomputable section

namespace PseudoRiemannian.Penrose.Minkowski

open Filter Set
open scoped Topology Manifold ContDiff

local notation "S" => SphereTwo
local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "I₄" => 𝓘(ℝ, V)
local notation "A" => metric.canonicalSpacetimeAtlas minkowski_lorentz W0
local notation "L" => SpacetimeAtlas.EmbeddedSpacelikeSurface.toEventSurface
  (metric.embeddedSurface minkowski_lorentz W0 roundEmbedding
    roundEmbedding_isEmbedding roundEmbedding_contMDiff roundEmbedding_spacelike)
local notation "F" => metric.embeddedVector minkowski_lorentz W0 roundEmbedding
  roundEmbedding_isEmbedding roundEmbedding_contMDiff roundEmbedding_spacelike
local notation "H" => metric.embeddedMeanCurvature minkowski_lorentz W0 roundEmbedding
  roundEmbedding_isEmbedding roundEmbedding_contMDiff roundEmbedding_spacelike

private theorem flat_chart (p : S) :
    (A).atlas.chart ((L).index p) = PseudoRiemannian.minkowski 3 := chart_refl refl_mem

private theorem flat_vector (p : S) (v : V) :
    ((F) p v : V) = v := by
  change mfderiv I₄ I₄ (@id V) (roundEmbedding p) v = _
  rw [mfderiv_id]
  rfl

private theorem param_round (s : S) (y : B) :
    (L).param s y = roundEmbedding (((L).patch s).symm y) := rfl

private theorem flat_inner (x v w : V) :
    (minkowski 3).inner x v w = mink v w := by
  rw [← chart_refl refl_mem, metric.chart_inner]
  change mink (mfderiv I₄ I₄ (@id V) x v) (mfderiv I₄ I₄ (@id V) x w) = _
  rw [mfderiv_id]
  rfl

/-- Differentiate both defining equations of the sphere in a surface patch. -/
private theorem param_normal {f : B → V}
    (hr : ∀ z, f z ∈ range roundEmbedding) {y : B}
    (hd : DifferentiableAt ℝ f y) (a : ℝ) (i : Fin 2) :
    mink (e0 + a • f y) (patchTangent f y i) = 0 := by
  rw [roundEmbedding_range] at hr
  have he : (mink e0 ∘ f) = fun _ => 0 := by
    ext z
    simp [mink_coordinates, e0, (hr z).1]
  have hs : (fun z => (mink ∘ f) z (f z)) = fun _ => 1 := funext fun z => (hr z).2
  have he' := ((mink e0).hasFDerivAt.comp y hd.hasFDerivAt).fderiv
  rw [he, fderiv_const_apply] at he'
  have h₁ : mink e0 (patchTangent f y i) = 0 :=
    congrArg (fun t : B →L[ℝ] ℝ => t (Pi.single i 1)) he'.symm
  have hs' := ((mink.hasFDerivAt.comp y hd.hasFDerivAt).clm_apply hd.hasFDerivAt).fderiv
  rw [hs, fderiv_const_apply] at hs'
  have h₂ : mink (f y) (patchTangent f y i) + mink (patchTangent f y i) (f y) = 0 :=
    congrArg (fun t : B →L[ℝ] ℝ => t (Pi.single i 1)) hs'.symm
  have hsym : mink (patchTangent f y i) (f y) = mink (f y) (patchTangent f y i) :=
    metric.symm (f y) _ _
  rw [hsym] at h₂
  have h₃ : mink (f y) (patchTangent f y i) = 0 := by linarith
  simp [h₁, h₃]

private theorem radial_derivative {f : B → V} {y : B} (hd : DifferentiableAt ℝ f y)
    (a : ℝ) (i : Fin 2) :
    patchDerivative (minkowski 3) f (fun z => e0 + a • f z) y i =
      a • patchTangent f y i := by
  have hk : HasFDerivAt (fun z => e0 + a • f z) (a • fderiv ℝ f y) y :=
    (hd.hasFDerivAt.const_smul a).const_add e0
  ext ρ
  simp [patchDerivative, patchTangent, hk.fderiv, minkowski_christoffel_zero]

private theorem radial_trace {f : B → V} {y : B} (hd : DifferentiableAt ℝ f y)
    (ho : ∀ i j, (minkowski 3).inner (f y) (patchTangent f y i) (patchTangent f y j) =
      if i = j then 1 else 0) (a : ℝ) :
    patchExpansion (minkowski 3) f (fun z => e0 + a • f z) y = 2 * a := by
  rw [patchExpansion_eq_trace _ _ _ ho]
  have ht (i : Fin 2) : (minkowski 3).inner (f y)
      (patchDerivative (minkowski 3) f (fun z => e0 + a • f z) y i)
      (patchTangent f y i) = a := by
    rw [radial_derivative hd]
    exact ((minkowski 3).inner_smul_left _ _ _ _).trans (by simp [ho])
  simp [ht, two_mul]

private theorem expansion_param (s : S) (a : ℝ) :
    -(minkowski 3).inner ((L).point s) ((L).meanCurvatureVector s)
      (e0 + a • roundEmbedding s) = 2 * a := by
  let f := (L).param s
  let y := (L).patch s s
  let k : B → V := fun z => e0 + a • f z
  have hc : ContDiffAt ℝ 2 f y := (L).param_smooth ((L).centre s)
  have hd := hc.differentiableAt (by norm_num)
  have hk : DifferentiableAt ℝ k y := ((hd.hasFDerivAt.const_smul a).const_add e0).differentiableAt
  have hn : ∀ᶠ z in 𝓝 y, ∀ i, ((A).atlas.chart ((L).index s)).inner (f z) (k z)
      (patchTangent f z i) = 0 := by
    filter_upwards [hc.eventually (by norm_num)] with z hz i
    rw [flat_chart, flat_inner]
    exact param_normal (f := f) (fun u => ⟨((L).patch s).symm u, rfl⟩)
      (hz.differentiableAt (by norm_num)) a i
  have he := (L).patchExpansion_eq_neg_inner_meanCurvatureVector s hk hn
  have ho := (L).param_ortho s
  have hv : k ((L).patch s s) = e0 + a • roundEmbedding s := by
    dsimp only [k, f]
    rw [param_round, ((L).patch s).left_inv ((L).centre s)]
  rw [flat_chart, hv] at he
  rw [flat_chart] at ho
  exact he.symm.trans (radial_trace hd ho a)

/-- For any real coefficient, the radial field pairs with the negative
mean curvature to give twice that coefficient. -/
theorem round_expansion (s : S) (a : ℝ) :
    -metric.form (roundEmbedding s) ((H) s) (e0 + a • roundEmbedding s) = 2 * a := by
  have ht := expansion_param s a
  rw [flat_inner] at ht
  change -mink ((F) s ((L).meanCurvatureVector s)) (e0 + a • roundEmbedding s) = _
  rw [flat_vector]
  exact ht

/-- The outward and inward normalized future null normals have opposite
expansion, +2 and −2 respectively. -/
theorem round_expansions (s : S) :
    -metric.form (roundEmbedding s) ((H) s) (e0 + roundEmbedding s) = 2 ∧
    -metric.form (roundEmbedding s) ((H) s) (e0 - roundEmbedding s) = -2 := by
  constructor
  · simpa only [one_smul, mul_one] using round_expansion s 1
  · simpa only [neg_one_smul, sub_eq_add_neg, mul_neg, mul_one] using round_expansion s (-1)

/-- A purely local check of the failure of trapping, without completeness
or a global singularity theorem. -/
theorem round_not_trapped_local :
    ¬ metric.NegativeNormalizedExpansions minkowski_lorentz W0 roundEmbedding
      roundEmbedding_isEmbedding roundEmbedding_contMDiff roundEmbedding_spacelike := by
  intro h
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  obtain ⟨hn, hf, hp⟩ := round_normal s 1 (by norm_num)
  have hneg := h s _ hn hf hp
  rw [round_expansion] at hneg
  norm_num at hneg

end PseudoRiemannian.Penrose.Minkowski
