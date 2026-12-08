import PseudoRiemannian.Basic.Atlas
import PseudoRiemannian.Integral.VolumeDivergence
import PseudoRiemannian.Integral.PalatiniVariation
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Determinant

/-!
# Coordinate-Chart Atlases, Partition-of-Unity Integration, and Closed-Atlas Variational Principles

This file closes the gap between single-chart coordinate integration and global manifold
integration on overlapping coordinate atlases (`MetricAtlas ι n`):

* **Volume-density Jacobian transformation** (`ChartTransition.jacobian_det_eq_fderiv_det`,
  `ChartTransition.volDensity_eq`): across any `C^3` `ChartTransition g₁ g₂`,
  `√|det g₁(x)| = |det (DΦ_x)| * √|det g₂(Φ x)|`.
* **Chart-invariant volume integrals** (`ChartTransition.integral_volDensity_eq`,
  `ChartTransition.integrableOn_volDensity_iff`) via Mathlib's change-of-variables formula
  `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`, specialized immediately to:
  - `ChartTransition.integral_einsteinHilbert_eq` (`∫ ρ √|g| R`),
  - `ChartTransition.integral_kretschmann_eq` (`∫ ρ √|g| K`),
  - `ChartTransition.integral_gaussBonnet_eq` (4D `∫ ρ √|g| 𝒢`).
* **Global atlas integration via partitions of unity** (`MetricAtlas.IsConsistent`,
  `AtlasPartitionOfUnity`, `atlasIntegral`):
  - `atlasIntegral_eq_of_partitionOfUnity`: independence of `atlasIntegral A ψ f` from the choice
    of compatible partition of unity `ψ`,
  - `atlasIntegral_einsteinHilbert_eq_of_partitionOfUnity`,
  - `atlasIntegral_kretschmann_eq_of_partitionOfUnity`,
  - `atlasIntegral_gaussBonnet_eq_of_partitionOfUnity` (4D).
* **Closed-atlas divergence theorem & boundary-vanishing Palatini first variation**:
  - `MetricField.integral_volDensity_divVector_eq_zero_of_vanish_boundary`,
  - `MetricField.integral_volDensity_divVector_domain_eq_zero_of_support_Ioo`,
  - `atlasIntegral_divVector_eq_zero`,
  - `MetricFamily.deltaChristoffel_eq_zero_of_vanish`, `MetricFamily.palatiniVec_eq_zero_of_vanish`,
  - `MetricFamily.firstVariation_ehBox_of_vanish_boundary`.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix
open MeasureTheory

/-! ### 1. Volume-density Jacobian transformation on a `ChartTransition` -/

namespace ChartTransition

variable {n : ℕ} {g₁ g₂ : MetricField n}

/-- On `τ.overlap`, the coordinate transition map `τ.toFun` is differentiable at every point. -/
theorem differentiableAt_toFun (τ : ChartTransition g₁ g₂) {x : Fin n → ℝ} (hx : x ∈ τ.overlap) :
    DifferentiableAt ℝ τ.toFun x :=
  (τ.smooth.differentiableOn (by norm_num) x hx).differentiableAt (τ.isOpen_overlap.mem_nhds hx)

/-- On `τ.overlap`, `jacobian τ.toFun x` equals the standard-basis matrix of `fderiv ℝ τ.toFun x`. -/
theorem jacobian_eq_toMatrix' (τ : ChartTransition g₁ g₂) {x : Fin n → ℝ} (hx : x ∈ τ.overlap) :
    jacobian τ.toFun x = LinearMap.toMatrix' (fderiv ℝ τ.toFun x).toLinearMap := by
  have hΦ : DifferentiableAt ℝ τ.toFun x := τ.differentiableAt_toFun hx
  ext α μ
  rw [LinearMap.toMatrix'_apply]
  unfold jacobian partialDeriv
  have hproj : HasFDerivAt (fun v : Fin n → ℝ => v α)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) α) (τ.toFun x) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) α).hasFDerivAt
  have hcomp := hproj.comp x hΦ.hasFDerivAt
  change (fderiv ℝ ((fun v : Fin n → ℝ => v α) ∘ τ.toFun) x) (Pi.single μ 1) = _
  rw [hcomp.fderiv]
  rfl

/-- On `τ.overlap`, the matrix Jacobian determinant equals the Fréchet derivative determinant
`(fderiv ℝ τ.toFun x).det`. -/
theorem jacobian_det_eq_fderiv_det (τ : ChartTransition g₁ g₂) {x : Fin n → ℝ}
    (hx : x ∈ τ.overlap) :
    (jacobian τ.toFun x).det = (fderiv ℝ τ.toFun x).det := by
  rw [τ.jacobian_eq_toMatrix' hx, LinearMap.det_toMatrix']

/-- **Volume-density Jacobian transformation law** across a `ChartTransition g₁ g₂`:
`√|det g₁(x)| = |det (DΦ_x)| * √|det g₂(Φ x)|` for all `x ∈ τ.overlap`. -/
theorem volDensity_eq (τ : ChartTransition g₁ g₂) {x : Fin n → ℝ} (hx : x ∈ τ.overlap) :
    g₁.volDensity x = |(fderiv ℝ τ.toFun x).det| * g₂.volDensity (τ.toFun x) := by
  unfold MetricField.volDensity
  have hdet : (g₁.val x).det = (jacobian τ.toFun x).det ^ 2 * (g₂.val (τ.toFun x)).det := by
    rw [τ.isometry x hx, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  rw [hdet, abs_mul, abs_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _),
    τ.jacobian_det_eq_fderiv_det hx]

/-! ### 2. Chart-invariant volume integrals across `C^3` transitions -/

/-- **Chart-invariance of integrability** for metric volume integrals across a `C^3` transition. -/
theorem integrableOn_volDensity_iff (τ : ChartTransition g₁ g₂) {S : Set (Fin n → ℝ)}
    (hS : MeasurableSet S) (hSsub : S ⊆ τ.overlap) (hinj : Set.InjOn τ.toFun S)
    (f₁ f₂ : (Fin n → ℝ) → ℝ) (hf : ∀ x ∈ S, f₁ x = f₂ (τ.toFun x)) :
    IntegrableOn (fun x => g₁.volDensity x * f₁ x) S ↔
      IntegrableOn (fun y => g₂.volDensity y * f₂ y) (τ.toFun '' S) := by
  have hf' : ∀ x ∈ S, HasFDerivWithinAt τ.toFun (fderiv ℝ τ.toFun x) S x :=
    fun x hx => (τ.differentiableAt_toFun (hSsub hx)).hasFDerivAt.hasFDerivWithinAt
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hf' hinj]
  refine integrableOn_congr_fun (fun x hx => ?_) hS
  rw [τ.volDensity_eq (hSsub hx), hf x hx, smul_eq_mul, mul_assoc]

/-- **Chart-invariant volume integral** across a `C^3` `ChartTransition g₁ g₂`:
for any measurable `S ⊆ τ.overlap` on which `τ.toFun` is injective and any scalar fields
satisfying `f₁ x = f₂ (τ.toFun x)` on `S`,
`∫ x in S, √|det g₁(x)| * f₁ x = ∫ y in τ.toFun '' S, √|det g₂(y)| * f₂ y`. -/
theorem integral_volDensity_eq (τ : ChartTransition g₁ g₂) {S : Set (Fin n → ℝ)}
    (hS : MeasurableSet S) (hSsub : S ⊆ τ.overlap) (hinj : Set.InjOn τ.toFun S)
    (f₁ f₂ : (Fin n → ℝ) → ℝ) (hf : ∀ x ∈ S, f₁ x = f₂ (τ.toFun x)) :
    (∫ x in S, g₁.volDensity x * f₁ x) =
      ∫ y in τ.toFun '' S, g₂.volDensity y * f₂ y := by
  have hf' : ∀ x ∈ S, HasFDerivWithinAt τ.toFun (fderiv ℝ τ.toFun x) S x :=
    fun x hx => (τ.differentiableAt_toFun (hSsub hx)).hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS hf' hinj]
  refine setIntegral_congr_fun hS fun x hx => ?_
  rw [τ.volDensity_eq (hSsub hx), hf x hx, smul_eq_mul, mul_assoc]

/-- **Chart-transition invariance of the weighted Einstein–Hilbert integral**:
`∫_S ρ₁ √|g₁| R₁ = ∫_{Φ(S)} ρ₂ √|g₂| R₂` across any `C^3` chart transition. -/
theorem integral_einsteinHilbert_eq (τ : ChartTransition g₁ g₂) {S : Set (Fin n → ℝ)}
    (hS : MeasurableSet S) (hSsub : S ⊆ τ.overlap) (hinj : Set.InjOn τ.toFun S)
    (hg₂ : g₂.IsSmooth 2)
    (ρ₁ ρ₂ : (Fin n → ℝ) → ℝ) (hρ : ∀ x ∈ S, ρ₁ x = ρ₂ (τ.toFun x)) :
    (∫ x in S, ρ₁ x * g₁.volDensity x * g₁.scalarCurvature x) =
      ∫ y in τ.toFun '' S, ρ₂ y * g₂.volDensity y * g₂.scalarCurvature y := by
  have h1 : (fun x => ρ₁ x * g₁.volDensity x * g₁.scalarCurvature x) =
      fun x => g₁.volDensity x * (ρ₁ x * g₁.scalarCurvature x) := by
    ext x; ring
  have h2 : (fun y => ρ₂ y * g₂.volDensity y * g₂.scalarCurvature y) =
      fun y => g₂.volDensity y * (ρ₂ y * g₂.scalarCurvature y) := by
    ext y; ring
  rw [h1, h2]
  exact τ.integral_volDensity_eq hS hSsub hinj _ _ fun x hx => by
    rw [hρ x hx, τ.scalarCurvature_eq (hSsub hx) hg₂]

/-- **Chart-transition invariance of the weighted Kretschmann integral**:
`∫_S ρ₁ √|g₁| K₁ = ∫_{Φ(S)} ρ₂ √|g₂| K₂` across any `C^3` chart transition. -/
theorem integral_kretschmann_eq (τ : ChartTransition g₁ g₂) {S : Set (Fin n → ℝ)}
    (hS : MeasurableSet S) (hSsub : S ⊆ τ.overlap) (hinj : Set.InjOn τ.toFun S)
    (hg₂ : g₂.IsSmooth 2)
    (ρ₁ ρ₂ : (Fin n → ℝ) → ℝ) (hρ : ∀ x ∈ S, ρ₁ x = ρ₂ (τ.toFun x)) :
    (∫ x in S, ρ₁ x * g₁.volDensity x * g₁.kretschmann x) =
      ∫ y in τ.toFun '' S, ρ₂ y * g₂.volDensity y * g₂.kretschmann y := by
  have h1 : (fun x => ρ₁ x * g₁.volDensity x * g₁.kretschmann x) =
      fun x => g₁.volDensity x * (ρ₁ x * g₁.kretschmann x) := by
    ext x; ring
  have h2 : (fun y => ρ₂ y * g₂.volDensity y * g₂.kretschmann y) =
      fun y => g₂.volDensity y * (ρ₂ y * g₂.kretschmann y) := by
    ext y; ring
  rw [h1, h2]
  exact τ.integral_volDensity_eq hS hSsub hinj _ _ fun x hx => by
    rw [hρ x hx, τ.kretschmann_eq (hSsub hx) hg₂]

/-- **4D chart-transition invariance of the weighted Gauss–Bonnet integral**:
`∫_S ρ₁ √|g₁| 𝒢₁ = ∫_{Φ(S)} ρ₂ √|g₂| 𝒢₂` across any `C^3` chart transition. -/
theorem integral_gaussBonnet_eq {g₁ g₂ : MetricField 4} (τ : ChartTransition g₁ g₂)
    {S : Set (Fin 4 → ℝ)} (hS : MeasurableSet S) (hSsub : S ⊆ τ.overlap)
    (hinj : Set.InjOn τ.toFun S) (hg₂ : g₂.IsSmooth 2)
    (ρ₁ ρ₂ : (Fin 4 → ℝ) → ℝ) (hρ : ∀ x ∈ S, ρ₁ x = ρ₂ (τ.toFun x)) :
    (∫ x in S, ρ₁ x * g₁.volDensity x * g₁.gaussBonnetDensity x) =
      ∫ y in τ.toFun '' S, ρ₂ y * g₂.volDensity y * g₂.gaussBonnetDensity y := by
  have h1 : (fun x => ρ₁ x * g₁.volDensity x * g₁.gaussBonnetDensity x) =
      fun x => g₁.volDensity x * (ρ₁ x * g₁.gaussBonnetDensity x) := by
    ext x; ring
  have h2 : (fun y => ρ₂ y * g₂.volDensity y * g₂.gaussBonnetDensity y) =
      fun y => g₂.volDensity y * (ρ₂ y * g₂.gaussBonnetDensity y) := by
    ext y; ring
  rw [h1, h2]
  exact τ.integral_volDensity_eq hS hSsub hinj _ _ fun x hx => by
    rw [hρ x hx, τ.gaussBonnetDensity_eq (hSsub hx) hg₂]

end ChartTransition

/-! ### 3. Partition-of-unity global atlas integral and independence of partition of unity -/

/-- Overlap consistency for a `MetricAtlas`: transition maps between overlapping charts are
mutually inverse bijections (`Φ_{ij}(U_{ij}) = U_{ji}` and `Φ_{ji} ∘ Φ_{ij} = id` on `U_{ij}`). -/
structure MetricAtlas.IsConsistent {ι : Type*} {n : ℕ} (A : MetricAtlas ι n) : Prop where
  /-- The image of the `(i, j)` overlap under `Φ_{ij}` equals the `(j, i)` overlap. -/
  image_overlap : ∀ i j : ι,
    (A.transition i j).toFun '' (A.transition i j).overlap = (A.transition j i).overlap
  /-- The transition map `Φ_{ji}` is a left inverse of `Φ_{ij}` on the `(i, j)` overlap. -/
  left_inv : ∀ i j : ι, ∀ x ∈ (A.transition i j).overlap,
    (A.transition j i).toFun ((A.transition i j).toFun x) = x

/-- In a consistent `MetricAtlas`, every transition map is injective on its overlap. -/
theorem MetricAtlas.IsConsistent.injOn_overlap {ι : Type*} {n : ℕ} {A : MetricAtlas ι n}
    (hA : A.IsConsistent) (i j : ι) :
    Set.InjOn (A.transition i j).toFun (A.transition i j).overlap := by
  intro x hx y hy hxy
  calc
    x = (A.transition j i).toFun ((A.transition i j).toFun x) := (hA.left_inv i j x hx).symm
    _ = (A.transition j i).toFun ((A.transition i j).toFun y) := congrArg _ hxy
    _ = y := hA.left_inv i j y hy

/-- A continuous partition of unity subordinate to a finite `MetricAtlas ι n`.
Each chart `i` carries a continuous weight `weight i : (Fin n → ℝ) → ℝ` valued in `[0, 1]` on
`(A.chart i).domain`, such that at every point `x ∈ (A.chart i).domain`, the pulled-back weights
from all overlapping charts sum to `1`. -/
structure AtlasPartitionOfUnity {ι : Type*} [Fintype ι] {n : ℕ} (A : MetricAtlas ι n) where
  /-- Partition-of-unity weight function on each chart. -/
  weight : ι → (Fin n → ℝ) → ℝ
  /-- Non-negativity of weights on each chart domain. -/
  nonneg : ∀ i : ι, ∀ x ∈ (A.chart i).domain, 0 ≤ weight i x
  /-- Upper bound `weight i x ≤ 1` on each chart domain. -/
  le_one : ∀ i : ι, ∀ x ∈ (A.chart i).domain, weight i x ≤ 1
  /-- Continuity of each weight on its chart domain. -/
  continuousOn : ∀ i : ι, ContinuousOn (weight i) (A.chart i).domain
  /-- Partition-of-unity sum condition at every point of every chart domain. -/
  sum_eq_one : ∀ i : ι, ∀ x ∈ (A.chart i).domain,
    ∑ j : ι, (A.transition i j).overlap.indicator
      (fun y => weight j ((A.transition i j).toFun y)) x = 1

instance {ι : Type*} [Fintype ι] {n : ℕ} {A : MetricAtlas ι n} :
    CoeFun (AtlasPartitionOfUnity A) (fun _ => ι → (Fin n → ℝ) → ℝ) where
  coe := AtlasPartitionOfUnity.weight

/-- Global atlas integral of a chart-indexed scalar field `f` weighted by a partition of unity `ψ`:
`atlasIntegral A ψ f = ∑ i, ∫ x in (A.chart i).domain, ψ i x * √|det g_i(x)| * f i x`. -/
noncomputable def atlasIntegral {ι : Type*} [Fintype ι] {n : ℕ}
    (A : MetricAtlas ι n) (ψ : ι → (Fin n → ℝ) → ℝ) (f : ι → (Fin n → ℝ) → ℝ) : ℝ :=
  ∑ i : ι, ∫ x in (A.chart i).domain, ψ i x * (A.chart i).volDensity x * f i x

/-- Helper: multiplying an integrable chart integrand by a bounded continuous pulled-back weight
from `φ` stays integrable on the overlap `(A.transition i j).overlap`. -/
private theorem integrableOn_overlap_mul_pullback {ι : Type*} [Fintype ι] {n : ℕ}
    {A : MetricAtlas ι n} (ψ φ : AtlasPartitionOfUnity A) {f : ι → (Fin n → ℝ) → ℝ}
    (hf_int : ∀ i : ι, IntegrableOn
      (fun x => ψ i x * (A.chart i).volDensity x * f i x) (A.chart i).domain)
    (i j : ι) :
    IntegrableOn
      (fun x => ψ i x * φ j ((A.transition i j).toFun x) * (A.chart i).volDensity x * f i x)
      (A.transition i j).overlap := by
  have hsub : (A.transition i j).overlap ⊆ (A.chart i).domain := (A.transition i j).subset_domain
  have hbase : IntegrableOn (fun x => ψ i x * (A.chart i).volDensity x * f i x)
      (A.transition i j).overlap := (hf_int i).mono_set hsub
  have hcont : ContinuousOn (fun x => φ j ((A.transition i j).toFun x))
      (A.transition i j).overlap :=
    (φ.continuousOn j).comp (A.transition i j).smooth.continuousOn (A.transition i j).mapsTo
  have haesm : AEStronglyMeasurable (fun x => φ j ((A.transition i j).toFun x))
      (volume.restrict (A.transition i j).overlap) :=
    hcont.aestronglyMeasurable (A.transition i j).isOpen_overlap.measurableSet
  have hbdd : ∀ᵐ x ∂(volume.restrict (A.transition i j).overlap),
      ‖φ j ((A.transition i j).toFun x)‖ ≤ (1 : ℝ) := by
    refine (ae_restrict_iff' (A.transition i j).isOpen_overlap.measurableSet).mpr ?_
    refine Filter.Eventually.of_forall fun x hx => ?_
    have hmem : (A.transition i j).toFun x ∈ (A.chart j).domain := (A.transition i j).mapsTo hx
    rw [Real.norm_eq_abs, abs_of_nonneg (φ.nonneg j _ hmem)]
    exact φ.le_one j _ hmem
  have hmul : IntegrableOn
      (fun x => φ j ((A.transition i j).toFun x) * (ψ i x * (A.chart i).volDensity x * f i x))
      (A.transition i j).overlap :=
    hbase.bdd_mul haesm hbdd
  refine hmul.congr_fun (fun x _ => by ring) (A.transition i j).isOpen_overlap.measurableSet

/-- **Independence of the global atlas integral from the choice of partition of unity**:
for any consistent `MetricAtlas ι n`, any two compatible partitions of unity `ψ, φ`, and any
atlas-invariant scalar field `f` integrable against `ψ`,
`atlasIntegral A ψ f = atlasIntegral A φ f`. -/
theorem atlasIntegral_eq_of_partitionOfUnity {ι : Type*} [Fintype ι] {n : ℕ}
    (A : MetricAtlas ι n) (hA : A.IsConsistent)
    (ψ φ : AtlasPartitionOfUnity A)
    (f : ι → (Fin n → ℝ) → ℝ)
    (hf_inv : ∀ i j : ι, ∀ x ∈ (A.transition i j).overlap,
      f i x = f j ((A.transition i j).toFun x))
    (hf_int : ∀ i : ι, IntegrableOn
      (fun x => ψ i x * (A.chart i).volDensity x * f i x) (A.chart i).domain) :
    atlasIntegral A ψ f = atlasIntegral A φ f := by
  classical
  -- Step 1: expand each chart integral of `ψ` into a sum over overlapping charts via `φ.sum_eq_one`
  have hψ_expand : ∀ i : ι,
      (∫ x in (A.chart i).domain, ψ i x * (A.chart i).volDensity x * f i x) =
      ∑ j : ι, ∫ x in (A.transition i j).overlap,
        ψ i x * φ j ((A.transition i j).toFun x) * (A.chart i).volDensity x * f i x := by
    intro i
    have hcongr :
        (∫ x in (A.chart i).domain, ψ i x * (A.chart i).volDensity x * f i x) =
        ∫ x in (A.chart i).domain,
          ∑ j : ι, (A.transition i j).overlap.indicator
            (fun y => ψ i y * φ j ((A.transition i j).toFun y) *
              (A.chart i).volDensity y * f i y) x := by
      refine setIntegral_congr_fun (A.chart i).isOpen_domain.measurableSet fun x hx => ?_
      have h1 : ψ i x * (A.chart i).volDensity x * f i x =
          (∑ j : ι, (A.transition i j).overlap.indicator
            (fun y => φ j ((A.transition i j).toFun y)) x) *
          (ψ i x * (A.chart i).volDensity x * f i x) := by
        rw [φ.sum_eq_one i x hx, one_mul]
      rw [h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hmem : x ∈ (A.transition i j).overlap
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]; ring
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, zero_mul]
    rw [hcongr, integral_finsetSum Finset.univ]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [setIntegral_indicator (A.transition i j).isOpen_overlap.measurableSet,
        Set.inter_eq_right.mpr (A.transition i j).subset_domain]
    · intro j _
      rw [integrable_indicator_iff (A.transition i j).isOpen_overlap.measurableSet,
        IntegrableOn, Measure.restrict_restrict (A.transition i j).isOpen_overlap.measurableSet,
        Set.inter_eq_left.mpr (A.transition i j).subset_domain]
      exact integrableOn_overlap_mul_pullback ψ φ hf_int i j
  -- Step 2: change variables on each `(i, j)` overlap from chart `i` to chart `j`
  have hchange : ∀ i j : ι,
      (∫ x in (A.transition i j).overlap,
        ψ i x * φ j ((A.transition i j).toFun x) * (A.chart i).volDensity x * f i x) =
      ∫ y in (A.transition j i).overlap,
        φ j y * ψ i ((A.transition j i).toFun y) * (A.chart j).volDensity y * f j y := by
    intro i j
    have hL : (fun x => ψ i x * φ j ((A.transition i j).toFun x) * (A.chart i).volDensity x * f i x) =
        fun x => (A.chart i).volDensity x *
          (ψ i x * φ j ((A.transition i j).toFun x) * f i x) := by ext x; ring
    have hR : (fun y => φ j y * ψ i ((A.transition j i).toFun y) * (A.chart j).volDensity y * f j y) =
        fun y => (A.chart j).volDensity y *
          (ψ i ((A.transition j i).toFun y) * φ j y * f j y) := by ext y; ring
    rw [hL, hR, ← hA.image_overlap i j]
    exact (A.transition i j).integral_volDensity_eq
      (A.transition i j).isOpen_overlap.measurableSet Set.Subset.rfl
      (hA.injOn_overlap i j) _ _ fun x hx => by
        rw [hA.left_inv i j x hx, hf_inv i j x hx]
  -- Step 3: integrability of the transformed `(j, i)` overlap integrands (for reversing the sum)
  have hint_ji : ∀ j i : ι,
      IntegrableOn
        (fun y => φ j y * ψ i ((A.transition j i).toFun y) * (A.chart j).volDensity y * f j y)
        (A.transition j i).overlap := by
    intro j i
    have hL : (fun x => ψ i x * φ j ((A.transition i j).toFun x) * (A.chart i).volDensity x * f i x) =
        fun x => (A.chart i).volDensity x *
          (ψ i x * φ j ((A.transition i j).toFun x) * f i x) := by ext x; ring
    have hR : (fun y => φ j y * ψ i ((A.transition j i).toFun y) * (A.chart j).volDensity y * f j y) =
        fun y => (A.chart j).volDensity y *
          (ψ i ((A.transition j i).toFun y) * φ j y * f j y) := by ext y; ring
    rw [hR, ← hA.image_overlap i j]
    have h1 := integrableOn_overlap_mul_pullback ψ φ hf_int i j
    rw [hL] at h1
    exact ((A.transition i j).integrableOn_volDensity_iff
      (A.transition i j).isOpen_overlap.measurableSet Set.Subset.rfl
      (hA.injOn_overlap i j) _ _ fun x hx => by
        rw [hA.left_inv i j x hx, hf_inv i j x hx]).mp h1
  -- Step 4: recombine each chart `j` integral of `φ` via `ψ.sum_eq_one`
  have hφ_recombine : ∀ j : ι,
      (∑ i : ι, ∫ y in (A.transition j i).overlap,
        φ j y * ψ i ((A.transition j i).toFun y) * (A.chart j).volDensity y * f j y) =
      ∫ y in (A.chart j).domain, φ j y * (A.chart j).volDensity y * f j y := by
    intro j
    have hsum :
        (∑ i : ι, ∫ y in (A.transition j i).overlap,
          φ j y * ψ i ((A.transition j i).toFun y) * (A.chart j).volDensity y * f j y) =
        ∫ y in (A.chart j).domain,
          ∑ i : ι, (A.transition j i).overlap.indicator
            (fun z => φ j z * ψ i ((A.transition j i).toFun z) *
              (A.chart j).volDensity z * f j z) y := by
      rw [integral_finsetSum Finset.univ]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [setIntegral_indicator (A.transition j i).isOpen_overlap.measurableSet,
          Set.inter_eq_right.mpr (A.transition j i).subset_domain]
      · intro i _
        rw [integrable_indicator_iff (A.transition j i).isOpen_overlap.measurableSet,
          IntegrableOn, Measure.restrict_restrict (A.transition j i).isOpen_overlap.measurableSet,
          Set.inter_eq_left.mpr (A.transition j i).subset_domain]
        exact hint_ji j i
    rw [hsum]
    refine setIntegral_congr_fun (A.chart j).isOpen_domain.measurableSet fun y hy => ?_
    have h1 : φ j y * (A.chart j).volDensity y * f j y =
        (∑ i : ι, (A.transition j i).overlap.indicator
          (fun z => ψ i ((A.transition j i).toFun z)) y) *
        (φ j y * (A.chart j).volDensity y * f j y) := by
      rw [ψ.sum_eq_one j y hy, one_mul]
    rw [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hmem : y ∈ (A.transition j i).overlap
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]; ring
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, zero_mul]
  -- Step 5: assemble via `Finset.sum_comm`
  unfold atlasIntegral
  simp_rw [hψ_expand, hchange]
  rw [Finset.sum_comm]
  simp_rw [hφ_recombine]

/-- **Partition-of-unity independence of the global Einstein–Hilbert action** on a consistent
`MetricAtlas ι n`. -/
theorem atlasIntegral_einsteinHilbert_eq_of_partitionOfUnity {ι : Type*} [Fintype ι] {n : ℕ}
    (A : MetricAtlas ι n) (hA : A.IsConsistent)
    (ψ φ : AtlasPartitionOfUnity A)
    (hint : ∀ i : ι, IntegrableOn
      (fun x => ψ i x * (A.chart i).volDensity x * (A.chart i).scalarCurvature x)
      (A.chart i).domain) :
    atlasIntegral A ψ (fun i => (A.chart i).scalarCurvature) =
      atlasIntegral A φ (fun i => (A.chart i).scalarCurvature) :=
  atlasIntegral_eq_of_partitionOfUnity A hA ψ φ (fun i => (A.chart i).scalarCurvature)
    (fun i j _ hx => A.scalarCurvature_wellDefined i j hx) hint

/-- **Partition-of-unity independence of the global Kretschmann action** on a consistent
`MetricAtlas ι n`. -/
theorem atlasIntegral_kretschmann_eq_of_partitionOfUnity {ι : Type*} [Fintype ι] {n : ℕ}
    (A : MetricAtlas ι n) (hA : A.IsConsistent)
    (ψ φ : AtlasPartitionOfUnity A)
    (hint : ∀ i : ι, IntegrableOn
      (fun x => ψ i x * (A.chart i).volDensity x * (A.chart i).kretschmann x)
      (A.chart i).domain) :
    atlasIntegral A ψ (fun i => (A.chart i).kretschmann) =
      atlasIntegral A φ (fun i => (A.chart i).kretschmann) :=
  atlasIntegral_eq_of_partitionOfUnity A hA ψ φ (fun i => (A.chart i).kretschmann)
    (fun i j _ hx => A.kretschmann_wellDefined i j hx) hint

/-- **Partition-of-unity independence of the global 4D Gauss–Bonnet integral** on a consistent
4D `MetricAtlas ι 4`. -/
theorem atlasIntegral_gaussBonnet_eq_of_partitionOfUnity {ι : Type*} [Fintype ι]
    (A : MetricAtlas ι 4) (hA : A.IsConsistent)
    (ψ φ : AtlasPartitionOfUnity A)
    (hint : ∀ i : ι, IntegrableOn
      (fun x => ψ i x * (A.chart i).volDensity x * (A.chart i).gaussBonnetDensity x)
      (A.chart i).domain) :
    atlasIntegral A ψ (fun i => (A.chart i).gaussBonnetDensity) =
      atlasIntegral A φ (fun i => (A.chart i).gaussBonnetDensity) :=
  atlasIntegral_eq_of_partitionOfUnity A hA ψ φ (fun i => (A.chart i).gaussBonnetDensity)
    (fun i j _ hx => A.gaussBonnetDensity_wellDefined i j hx) hint

/-! ### 4. Closed-atlas divergence theorem (Stokes without boundary) and Palatini stationarity -/

namespace MetricField

/-- **Divergence theorem on a box with vanishing boundary flux**: if a `C^1` vector field `V`
vanishes on all coordinate faces of `Set.Icc a b ⊆ g.domain`, then
`∫ x in Set.Icc a b, √|det g(x)| * ∇_μ V^μ(x) = 0`. -/
theorem integral_volDensity_divVector_eq_zero_of_vanish_boundary {n : ℕ}
    (g : MetricField (n + 1)) {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    (hbox : Set.Icc a b ⊆ g.domain) (hg : g.IsSmooth 1)
    {V : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hV : ∀ μ : Fin (n + 1), ContDiffOn ℝ 1 (fun y => V y μ) g.domain)
    (hvanish_hi : ∀ i : Fin (n + 1), ∀ y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      V (i.insertNth (b i) y) i = 0)
    (hvanish_lo : ∀ i : Fin (n + 1), ∀ y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      V (i.insertNth (a i) y) i = 0) :
    (∫ x in Set.Icc a b, g.volDensity x * g.divVector V x) = 0 := by
  unfold divVector
  rw [g.integral_volDensity_divVector_box hle hbox hg hV]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hhi : (∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      g.volDensity (i.insertNth (b i) y) * V (i.insertNth (b i) y) i) = 0 := by
    calc
      (∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          g.volDensity (i.insertNth (b i) y) * V (i.insertNth (b i) y) i)
        = ∫ _ in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), (0 : ℝ) :=
          setIntegral_congr_fun measurableSet_Icc fun y hy => by rw [hvanish_hi i y hy, mul_zero]
      _ = 0 := integral_zero _ _
  have hlo : (∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      g.volDensity (i.insertNth (a i) y) * V (i.insertNth (a i) y) i) = 0 := by
    calc
      (∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          g.volDensity (i.insertNth (a i) y) * V (i.insertNth (a i) y) i)
        = ∫ _ in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), (0 : ℝ) :=
          setIntegral_congr_fun measurableSet_Icc fun y hy => by rw [hvanish_lo i y hy, mul_zero]
      _ = 0 := integral_zero _ _
  rw [hhi, hlo, sub_self]

/-- Helper: inserting a coordinate `t ∈ [a i, b i]` into a face point `y ∈ [a ∘ i.succAbove, b ∘ i.succAbove]`
yields a point of the coordinate box `Set.Icc a b`. -/
private theorem insertNth_mem_Icc {n : ℕ} {a b : Fin (n + 1) → ℝ}
    {i : Fin (n + 1)} {t : ℝ} {y : Fin n → ℝ}
    (ht : t ∈ Set.Icc (a i) (b i))
    (hy : y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :
    i.insertNth t y ∈ Set.Icc a b := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · refine i.succAboveCases ?_ ?_ j
    · simpa using ht.1
    · intro k; simpa using hy.1 k
  · refine i.succAboveCases ?_ ?_ j
    · simpa using ht.2
    · intro k; simpa using hy.2 k

/-- **Chart-domain divergence theorem for a vector field supported in an interior coordinate box**:
if a `C^1` vector field `V` vanishes outside the open box `∏ j, (a j, b j)` (with
`Set.Icc a b ⊆ g.domain`), then `∫ x in g.domain, √|det g(x)| * ∇_μ V^μ(x) = 0`. -/
theorem integral_volDensity_divVector_domain_eq_zero_of_support_Ioo {n : ℕ}
    (g : MetricField (n + 1)) {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    (hbox : Set.Icc a b ⊆ g.domain) (hg : g.IsSmooth 1)
    {V : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hV : ∀ μ : Fin (n + 1), ContDiffOn ℝ 1 (fun y => V y μ) g.domain)
    (hsupp : ∀ x ∈ g.domain, x ∉ Set.pi Set.univ (fun j => Set.Ioo (a j) (b j)) → V x = 0) :
    (∫ x in g.domain, g.volDensity x * g.divVector V x) = 0 := by
  have hzero_out : ∀ x ∈ g.domain \ Set.Icc a b, g.volDensity x * g.divVector V x = 0 := by
    intro x hx
    have hopen : IsOpen (g.domain \ Set.Icc a b) := g.isOpen_domain.sdiff isClosed_Icc
    have hV_zero_on : ∀ y ∈ g.domain \ Set.Icc a b, ∀ μ : Fin (n + 1), V y μ = 0 := by
      intro y hy μ
      have hnot : y ∉ Set.pi Set.univ (fun j => Set.Ioo (a j) (b j)) := by
        intro hmem
        exact hy.2 ⟨fun j => (hmem j (Set.mem_univ j)).1.le,
          fun j => (hmem j (Set.mem_univ j)).2.le⟩
      exact congrFun (hsupp y hy.1 hnot) μ
    have hdiv_zero : g.divVector V x = 0 := by
      unfold divVector covDerivVector
      refine Finset.sum_eq_zero fun μ _ => ?_
      have hpd : partialDeriv μ (fun y => V y μ) x = 0 := by
        rw [partialDeriv_congr_on μ hopen hx (fun y hy => hV_zero_on y hy μ)]
        exact partialDeriv_const μ 0 x
      have hconn : ∑ σ : Fin (n + 1), g.christoffel μ μ σ x * V x σ = 0 :=
        Finset.sum_eq_zero fun σ _ => by rw [hV_zero_on x hx σ, mul_zero]
      rw [hpd, hconn, add_zero]
    rw [hdiv_zero, mul_zero]
  have hdom_eq :
      (∫ x in g.domain, g.volDensity x * g.divVector V x) =
      ∫ x in Set.Icc a b, g.volDensity x * g.divVector V x := by
    rw [← Set.inter_eq_right.mpr hbox, ← setIntegral_indicator measurableSet_Icc]
    refine setIntegral_congr_fun g.isOpen_domain.measurableSet fun x hx => ?_
    by_cases hmem : x ∈ Set.Icc a b
    · simp [Set.indicator_of_mem hmem]
    · simp [Set.indicator_of_notMem hmem, hzero_out x ⟨hx, hmem⟩]
  rw [hdom_eq]
  refine g.integral_volDensity_divVector_eq_zero_of_vanish_boundary hle hbox hg hV ?_ ?_
  · intro i y hy
    have hmem : i.insertNth (b i) y ∈ Set.Icc a b :=
      insertNth_mem_Icc ⟨hle i, le_rfl⟩ hy
    have hnot : i.insertNth (b i) y ∉ Set.pi Set.univ (fun j => Set.Ioo (a j) (b j)) := by
      intro hpi
      have hbi := (hpi i (Set.mem_univ i)).2
      rw [Fin.insertNth_apply_same] at hbi
      exact lt_irrefl _ hbi
    exact congrFun (hsupp _ (hbox hmem) hnot) i
  · intro i y hy
    have hmem : i.insertNth (a i) y ∈ Set.Icc a b :=
      insertNth_mem_Icc ⟨le_rfl, hle i⟩ hy
    have hnot : i.insertNth (a i) y ∉ Set.pi Set.univ (fun j => Set.Ioo (a j) (b j)) := by
      intro hpi
      have hai := (hpi i (Set.mem_univ i)).1
      rw [Fin.insertNth_apply_same] at hai
      exact lt_irrefl _ hai
    exact congrFun (hsupp _ (hbox hmem) hnot) i

end MetricField

/-- **Closed-atlas divergence theorem (Stokes' theorem without boundary)**:
for any finite `MetricAtlas ι (n + 1)` and any family of `C^1` chart vector fields `V i` each
vanishing on the faces of a coordinate box `Set.Icc (a i) (b i) ⊆ (A.chart i).domain` (and
outside it), the sum of covariant-divergence volume integrals over all charts vanishes
identically. -/
theorem atlasIntegral_divVector_eq_zero {ι : Type*} [Fintype ι] {n : ℕ}
    (A : MetricAtlas ι (n + 1))
    (a b : ι → Fin (n + 1) → ℝ)
    (hle : ∀ i : ι, a i ≤ b i)
    (hbox : ∀ i : ι, Set.Icc (a i) (b i) ⊆ (A.chart i).domain)
    (V : ι → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (hV : ∀ i : ι, ∀ μ : Fin (n + 1), ContDiffOn ℝ 1 (fun y => V i y μ) (A.chart i).domain)
    (hvanish_hi : ∀ i : ι, ∀ k : Fin (n + 1),
      ∀ y ∈ Set.Icc (a i ∘ k.succAbove) (b i ∘ k.succAbove),
        V i (k.insertNth (b i k) y) k = 0)
    (hvanish_lo : ∀ i : ι, ∀ k : Fin (n + 1),
      ∀ y ∈ Set.Icc (a i ∘ k.succAbove) (b i ∘ k.succAbove),
        V i (k.insertNth (a i k) y) k = 0) :
    (∑ i : ι, ∫ x in Set.Icc (a i) (b i),
      (A.chart i).volDensity x * (A.chart i).divVector (V i) x) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have hg1 : (A.chart i).IsSmooth 1 := fun α β => (A.smooth_chart i α β).of_le (by norm_num)
  exact (A.chart i).integral_volDensity_divVector_eq_zero_of_vanish_boundary
    (hle i) (hbox i) hg1 (hV i) (hvanish_hi i) (hvanish_lo i)

namespace MetricFamily

/-- If `δg_{αβ}(x) = 0` and `∂_γ δg_{αβ}(x) = 0` at a point `x ∈ fam.domain`, then the
Christoffel variation `δΓ^ρ_{μν}(x)` vanishes. -/
theorem deltaChristoffel_eq_zero_of_vanish {n : ℕ} (fam : MetricFamily n)
    {x : Fin n → ℝ} (hx : x ∈ fam.domain) (hfam : fam.IsSmooth 2)
    (hδg : ∀ α β : Fin n, fam.deltaVal α β x = 0)
    (hpd_δg : ∀ γ α β : Fin n, partialDeriv γ (fam.deltaVal α β) x = 0)
    (ρ μ ν : Fin n) :
    fam.deltaChristoffel ρ μ ν x = 0 := by
  have hfam1 : fam.IsSmooth 1 := fun a b => (hfam a b).of_le (by norm_num)
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  have hdiff_pd : ∀ γ α β : Fin n,
      DifferentiableAt ℝ (fun lam => partialDeriv γ (fun y => fam.val lam y α β) x) 0 :=
    fun γ α β =>
      differentiableAt_param_of_joint_contDiffOn
        (f := fun lam y => partialDeriv γ (fun z => fam.val lam z α β) y)
        fam.isOpen_domain hx
        (contDiffOn_joint_partialDeriv (f := fun lam y => fam.val lam y α β)
          fam.isOpen_domain (k := 1) (h11.symm ▸ hfam α β) γ)
  have hderiv_pd : ∀ γ α β : Fin n,
      deriv (fun lam => partialDeriv γ (fun y => fam.val lam y α β) x) 0 = 0 := by
    intro γ α β
    rw [deriv_partialDeriv_eq_partialDeriv_deriv (f := fun lam y => fam.val lam y α β)
      fam.isOpen_domain hx (hfam α β) γ]
    exact hpd_δg γ α β
  have hδinv : ∀ α β : Fin n, fam.deltaInv α β x = 0 := by
    intro α β
    rw [fam.deltaInv_eq hx hfam1 α β]
    simp [hδg]
  have hdiff_cl : ∀ σ : Fin n,
      DifferentiableAt ℝ (fun lam => (fam.atParam lam).christoffelLower σ μ ν x) 0 := by
    intro σ
    unfold MetricField.christoffelLower
    dsimp [atParam]
    exact (((hdiff_pd μ ν σ).fun_add (hdiff_pd ν μ σ)).fun_sub (hdiff_pd σ μ ν)).const_mul _
  have hderiv_cl : ∀ σ : Fin n,
      deriv (fun lam => (fam.atParam lam).christoffelLower σ μ ν x) 0 = 0 := by
    intro σ
    unfold MetricField.christoffelLower
    dsimp [atParam]
    rw [deriv_const_mul _ (((hdiff_pd μ ν σ).fun_add (hdiff_pd ν μ σ)).fun_sub (hdiff_pd σ μ ν)),
      deriv_fun_sub ((hdiff_pd μ ν σ).fun_add (hdiff_pd ν μ σ)) (hdiff_pd σ μ ν),
      deriv_fun_add (hdiff_pd μ ν σ) (hdiff_pd ν μ σ),
      hderiv_pd μ ν σ, hderiv_pd ν μ σ, hderiv_pd σ μ ν]
    ring
  unfold deltaChristoffel paramDeriv MetricField.christoffel
  rw [deriv_fun_sum fun σ _ =>
    (fam.differentiableAt_param_inv hx hfam1 ρ σ).fun_mul (hdiff_cl σ)]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [deriv_fun_mul (fam.differentiableAt_param_inv hx hfam1 ρ σ) (hdiff_cl σ)]
  have h1 : deriv (fun lam => (fam.atParam lam).inv x ρ σ) 0 = 0 := hδinv ρ σ
  rw [h1, hderiv_cl σ]
  ring

/-- If `δg_{αβ}(x) = 0` and `∂_γ δg_{αβ}(x) = 0` at a point `x ∈ fam.domain`, then the
Palatini boundary vector `fam.palatiniVec μ x` vanishes. -/
theorem palatiniVec_eq_zero_of_vanish {n : ℕ} (fam : MetricFamily n)
    {x : Fin n → ℝ} (hx : x ∈ fam.domain) (hfam : fam.IsSmooth 2)
    (hδg : ∀ α β : Fin n, fam.deltaVal α β x = 0)
    (hpd_δg : ∀ γ α β : Fin n, partialDeriv γ (fam.deltaVal α β) x = 0)
    (μ : Fin n) :
    fam.palatiniVec μ x = 0 := by
  unfold palatiniVec
  have hδΓ := fam.deltaChristoffel_eq_zero_of_vanish hx hfam hδg hpd_δg
  simp [hδΓ]

/-- **First variation of the Einstein–Hilbert action with vanishing boundary data**:
for a jointly `C^3` metric family on a coordinate box `Set.Icc a b ⊆ fam.domain`, if both
`δg_{αβ}` and `∂_γ δg_{αβ}` vanish on all coordinate faces of `Set.Icc a b`, then the Palatini
boundary flux vanishes identically and
`∫ x in Set.Icc a b, δ(√|det g| R) = -∫ x in Set.Icc a b, √|det g| ∑_{μ,ν} G^{μν} δg_{μν}`. -/
theorem firstVariation_ehBox_of_vanish_boundary {n : ℕ} (fam : MetricFamily (n + 1))
    {a b : Fin (n + 1) → ℝ} (hle : a ≤ b) (hbox : Set.Icc a b ⊆ fam.domain)
    (hfam : fam.IsSmooth 3)
    (hδg_hi : ∀ i : Fin (n + 1), ∀ y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      ∀ α β : Fin (n + 1), fam.deltaVal α β (i.insertNth (b i) y) = 0)
    (hδg_lo : ∀ i : Fin (n + 1), ∀ y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      ∀ α β : Fin (n + 1), fam.deltaVal α β (i.insertNth (a i) y) = 0)
    (hpd_δg_hi : ∀ i : Fin (n + 1), ∀ y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      ∀ γ α β : Fin (n + 1), partialDeriv γ (fam.deltaVal α β) (i.insertNth (b i) y) = 0)
    (hpd_δg_lo : ∀ i : Fin (n + 1), ∀ y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      ∀ γ α β : Fin (n + 1), partialDeriv γ (fam.deltaVal α β) (i.insertNth (a i) y) = 0) :
    (∫ x in Set.Icc a b,
      deriv (fun lam => (fam.atParam lam).volDensity x * (fam.atParam lam).scalarCurvature x) 0) =
    -(∫ x in Set.Icc a b,
      (fam.atParam 0).volDensity x *
        (∑ μ : Fin (n + 1), ∑ ν : Fin (n + 1),
          (fam.atParam 0).einsteinUpper μ ν x * fam.deltaVal μ ν x)) := by
  have hfam2 : fam.IsSmooth 2 := fun α β => (hfam α β).of_le (by norm_num)
  rw [fam.firstVariation_ehBox hle hbox hfam]
  have hbdry :
      (∑ i : Fin (n + 1),
        ((∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            (fam.atParam 0).volDensity (i.insertNth (b i) y) *
              fam.palatiniVec i (i.insertNth (b i) y)) -
         (∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            (fam.atParam 0).volDensity (i.insertNth (a i) y) *
              fam.palatiniVec i (i.insertNth (a i) y)))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hhi : (∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        (fam.atParam 0).volDensity (i.insertNth (b i) y) *
          fam.palatiniVec i (i.insertNth (b i) y)) = 0 := by
      calc
        (∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            (fam.atParam 0).volDensity (i.insertNth (b i) y) *
              fam.palatiniVec i (i.insertNth (b i) y))
          = ∫ _ in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), (0 : ℝ) :=
            setIntegral_congr_fun measurableSet_Icc fun y hy => by
              rw [fam.palatiniVec_eq_zero_of_vanish
                (hbox (MetricField.insertNth_mem_Icc ⟨hle i, le_rfl⟩ hy)) hfam2
                (hδg_hi i y hy) (hpd_δg_hi i y hy) i, mul_zero]
        _ = 0 := integral_zero _ _
    have hlo : (∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        (fam.atParam 0).volDensity (i.insertNth (a i) y) *
          fam.palatiniVec i (i.insertNth (a i) y)) = 0 := by
      calc
        (∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            (fam.atParam 0).volDensity (i.insertNth (a i) y) *
              fam.palatiniVec i (i.insertNth (a i) y))
          = ∫ _ in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), (0 : ℝ) :=
            setIntegral_congr_fun measurableSet_Icc fun y hy => by
              rw [fam.palatiniVec_eq_zero_of_vanish
                (hbox (MetricField.insertNth_mem_Icc ⟨le_rfl, hle i⟩ hy)) hfam2
                (hδg_lo i y hy) (hpd_δg_lo i y hy) i, mul_zero]
        _ = 0 := integral_zero _ _
    rw [hhi, hlo, sub_self]
  rw [hbdry, add_zero]
  have hneg :
      (fun x => -(fam.atParam 0).volDensity x *
        (∑ μ : Fin (n + 1), ∑ ν : Fin (n + 1),
          (fam.atParam 0).einsteinUpper μ ν x * fam.deltaVal μ ν x)) =
      fun x => -((fam.atParam 0).volDensity x *
        (∑ μ : Fin (n + 1), ∑ ν : Fin (n + 1),
          (fam.atParam 0).einsteinUpper μ ν x * fam.deltaVal μ ν x)) := by
    ext x; ring
  rw [hneg, integral_neg]

end MetricFamily

end PseudoRiemannian
