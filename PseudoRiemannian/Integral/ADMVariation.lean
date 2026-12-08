import PseudoRiemannian.Integral.FirstVariation
import PseudoRiemannian.Hypersurface.ADMCurvature

/-!
# First variation of the Einstein–Hilbert action with arbitrary non-zero ADM shift

This file generalizes `LapseFamily` from `FirstVariation.lean` to `ADMFamily m s`, a smooth
one-parameter family of `(m + 1)`-dimensional ADM metrics with lapse `N(λ, x) > 0`, arbitrary
non-zero shift vector `N^i(λ, x)`, and spatial metric `h_{ij}(λ, x)`.

We establish:
* **Exact ADM Palatini face variation** (`ADMFamily.adm_palatiniFace_eq`):
  `√|det g| w^0 = -2 s δ(√|det h| K) - s ∑_{i,j} π^{ij} δh_{ij} + ∑_i ∂_{i+1} (admShiftFlux^i)`,
  where `admShiftFlux^i = -s √|det h| δN^i / N` is a pure spatial boundary flux driven by
  the shift variation `δN^i`.
* **GHY cancellation with arbitrary shift** (`ADMFamily.eh_add_ghy_faceVariation`,
  `ADMFamily.eh_add_ghy_faceVariation_lorentzian`, `ADMFamily.eh_add_ghy_faceVariation_fixedShift`):
  adding the GHY boundary density `2 s √|det h| K` cancels `δ(√|det h| K)` identically, leaving
  `-s ∑_{i,j} π^{ij} δh_{ij} + ∑_i ∂_{i+1} (admShiftFlux^i)` (which reduces to the pure Dirichlet
  form `-s ∑_{i,j} π^{ij} δh_{ij}` whenever `δN^i = 0` or upon integration over a closed/periodic
  spatial slice).
* **York conformal–volume split and 4D `EH + (1/3) GHY` cancellation with arbitrary shift**
  (`ADMFamily.york_split`, `ADMFamily.york_split_4d`,
  `ADMFamily.eh_add_weightedGHY_faceVariation`, `ADMFamily.eh_add_yorkGHY_faceVariation`,
  `ADMFamily.eh_add_yorkGHY_faceVariation_4d`):
  `EH + (1/m) GHY` (in 4D, `EH + (1/3) GHY`) cancels the `δ√|det h|` volume variation identically
  even with arbitrary non-zero shift `N^i`.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-! ### Helper: partial derivative of `√|det h|` and trace of ADM extrinsic curvature -/

namespace ADMMetric

variable {m : ℕ} {s : ℝ} (adm : ADMMetric m s)

/-- Partial derivative of the slice volume density `√|det h(x)|` along any spacetime coordinate
`μ : Fin (m + 1)`:
`∂_μ (√|det h|) = (1 / 2) √|det h| ∑_{i,j} h^{ij} ∂_μ h_{ij}`. -/
theorem partialDeriv_sqrt_abs_det_h {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 1) (μ : Fin (m + 1)) :
    partialDeriv μ (fun y => Real.sqrt |(adm.h y).det|) x =
      (1 / 2 : ℝ) * Real.sqrt |(adm.h x).det| *
        ∑ i : Fin m, ∑ j : Fin m, adm.hInv x i j * partialDeriv μ (fun y => adm.h y i j) x := by
  let γ : ℝ → (Fin (m + 1) → ℝ) := fun t => x + t • Pi.single μ (1 : ℝ)
  have hγ_diff : HasDerivAt γ (Pi.single μ (1 : ℝ)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • (Pi.single μ (1 : ℝ) : Fin (m + 1) → ℝ))
        ((1 : ℝ) • (Pi.single μ (1 : ℝ) : Fin (m + 1) → ℝ)) 0 :=
      (hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single μ (1 : ℝ) : Fin (m + 1) → ℝ)
    simpa [γ, one_smul] using h1.const_add x
  have hγ0 : γ 0 = x := by simp [γ]
  have hpd_eq : ∀ {f : (Fin (m + 1) → ℝ) → ℝ}, DifferentiableAt ℝ f x →
      partialDeriv μ f x = deriv (fun t => f (γ t)) 0 := by
    intro f hf
    have hf0 : DifferentiableAt ℝ f (γ 0) := by rwa [hγ0]
    have hcomp : HasDerivAt (f ∘ γ) (fderiv ℝ f (γ 0) (Pi.single μ 1)) 0 :=
      hf0.hasFDerivAt.comp_hasDerivAt 0 hγ_diff
    rw [hγ0] at hcomp
    exact hcomp.deriv.symm
  have hh_d : ∀ i j : Fin m, DifferentiableAt ℝ (fun y => adm.h y i j) x :=
    fun i j => adm.differentiableAt_h hx le_rfl hg i j
  have hA_d : ∀ i j : Fin m, DifferentiableAt ℝ (fun t => adm.h (γ t) i j) 0 := fun i j => by
    have h1 : DifferentiableAt ℝ (fun y => adm.h y i j) (γ 0) := by rw [hγ0]; exact hh_d i j
    exact (h1.hasFDerivAt.comp_hasDerivAt 0 hγ_diff).differentiableAt
  have hvol_d : DifferentiableAt ℝ (fun y => Real.sqrt |(adm.h y).det|) x := by
    have hdet_d : DifferentiableAt ℝ (fun y => (adm.h y).det) x := by
      have hdet_smooth : ContDiffOn ℝ 1 (fun y => (adm.h y).det) adm.domain := by
        rw [show (fun y => (adm.h y).det) =
            fun y => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, adm.h y (σ i) i by
          ext y; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
        refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_
        have hprod : ∀ s : Finset (Fin m),
            ContDiffOn ℝ 1 (fun y => ∏ i ∈ s, adm.h y (σ i) i) adm.domain := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simpa using (contDiffOn_const (c := (1 : ℝ)))
          | cons a s ha ih =>
            simp_rw [Finset.prod_cons]
            exact (adm.contDiffOn_h hg (σ a) a).mul ih
        exact hprod Finset.univ
      exact differentiableAt_of_contDiffOn adm.isOpen_domain hx le_rfl hdet_smooth
    have hne : (adm.h x).det ≠ 0 := adm.h_det_ne_zero x hx
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hev : (fun y => Real.sqrt |(adm.h y).det|) =ᶠ[nhds x] fun y => Real.sqrt (-(adm.h y).det) := by
        filter_upwards [hdet_d.continuousAt.eventually (Iio_mem_nhds hneg)] with y hy
        simp [abs_of_neg hy]
      exact ((((Real.hasDerivAt_sqrt (by linarith)).comp_hasFDerivAt x
        hdet_d.fun_neg.hasFDerivAt).differentiableAt).congr_of_eventuallyEq hev)
    · have hev : (fun y => Real.sqrt |(adm.h y).det|) =ᶠ[nhds x] fun y => Real.sqrt (adm.h y).det := by
        filter_upwards [hdet_d.continuousAt.eventually (Ioi_mem_nhds hpos)] with y hy
        simp [abs_of_pos hy]
      exact ((((Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x
        hdet_d.hasFDerivAt).differentiableAt).congr_of_eventuallyEq hev)
  have hsym_d : ∀ i j : Fin m,
      deriv (fun t => adm.h (γ t) i j) 0 = deriv (fun t => adm.h (γ t) j i) 0 := fun i j => by
    rw [← hpd_eq (hh_d i j), ← hpd_eq (hh_d j i)]
    exact partialDeriv_congr_on μ adm.isOpen_domain hx (fun y hy => adm.h_symm_apply hy i j)
  rw [hpd_eq hvol_d]
  have hderiv := deriv_sqrt_abs_det_eq (A := fun t => adm.h (γ t)) hA_d
    (by simpa [hγ0] using adm.h_det_ne_zero x hx) hsym_d
  rw [hγ0] at hderiv
  rw [hderiv]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hpd_eq (hh_d i j)]
  rfl

/-- ADM mean curvature expressed via the normal derivative of `√|det h|` and the spatial
divergence of the shift vector:
`K = ∑ β, n^β (∂_β √|det h| / √|det h|) - (1 / N) ∑ k, ∂_{k+1} N^k`. -/
theorem meanCurv_eq_normal_div_sliceVolDensity {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 1) :
    adm.meanCurv x =
      (∑ β : Fin (m + 1),
        adm.unitNormal x β *
          (partialDeriv β (fun y => Real.sqrt |(adm.h y).det|) x / Real.sqrt |(adm.h x).det|)) -
      (1 / adm.N x) * ∑ k : Fin m, partialDeriv k.succ (fun y => adm.shift y k) x := by
  have hN : adm.N x ≠ 0 := adm.N_ne_zero hx
  have hrt_pos : 0 < Real.sqrt |(adm.h x).det| :=
    Real.sqrt_pos.mpr (abs_pos.mpr (adm.h_det_ne_zero x hx))
  have hrt_ne : Real.sqrt |(adm.h x).det| ≠ 0 := hrt_pos.ne'
  have hpd_ratio : ∀ β : Fin (m + 1),
      partialDeriv β (fun y => Real.sqrt |(adm.h y).det|) x / Real.sqrt |(adm.h x).det| =
        (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
          adm.hInv x i j * partialDeriv β (fun y => adm.h y i j) x := by
    intro β
    rw [adm.partialDeriv_sqrt_abs_det_h hx hg β]
    field_simp [hrt_ne]
  simp_rw [hpd_ratio]
  rw [Fin.sum_univ_succ, unitNormal_zero]
  simp_rw [unitNormal_succ]
  -- Expand `meanCurv` directly from `extCurv` and `lieDerivShift`
  unfold meanCurv extCurvMixed extCurv lieDerivShift
  have hsplit :
      ∑ i : Fin m, ∑ j : Fin m, adm.hInv x i j *
        ((1 / (2 * adm.N x)) *
          (partialDeriv 0 (fun y => adm.h y j i) x -
            ((∑ k : Fin m, adm.shift x k * partialDeriv k.succ (fun y => adm.h y j i) x) +
             (∑ k : Fin m, adm.h x k i * partialDeriv j.succ (fun y => adm.shift y k) x) +
             (∑ k : Fin m, adm.h x j k * partialDeriv i.succ (fun y => adm.shift y k) x)))) =
      (1 / (2 * adm.N x)) * (∑ i : Fin m, ∑ j : Fin m,
          adm.hInv x i j * partialDeriv 0 (fun y => adm.h y i j) x) -
      (1 / (2 * adm.N x)) * (∑ k : Fin m, adm.shift x k *
          ∑ i : Fin m, ∑ j : Fin m, adm.hInv x i j * partialDeriv k.succ (fun y => adm.h y i j) x) -
      (1 / adm.N x) * (∑ k : Fin m, partialDeriv k.succ (fun y => adm.shift y k) x) := by
    have h0 :
        ∑ i : Fin m, ∑ j : Fin m, adm.hInv x i j * partialDeriv 0 (fun y => adm.h y j i) x =
        ∑ i : Fin m, ∑ j : Fin m, adm.hInv x i j * partialDeriv 0 (fun y => adm.h y i j) x :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [partialDeriv_congr_on 0 adm.isOpen_domain hx (fun y hy => adm.h_symm_apply hy j i)]
    have h1 :
        ∑ i : Fin m, ∑ j : Fin m, adm.hInv x i j *
          ∑ k : Fin m, adm.shift x k * partialDeriv k.succ (fun y => adm.h y j i) x =
        ∑ k : Fin m, adm.shift x k *
          ∑ i : Fin m, ∑ j : Fin m, adm.hInv x i j * partialDeriv k.succ (fun y => adm.h y i j) x := by
      trans (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        adm.hInv x i j * adm.shift x k * partialDeriv k.succ (fun y => adm.h y i j) x)
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [partialDeriv_congr_on k.succ adm.isOpen_domain hx (fun y hy => adm.h_symm_apply hy j i)]
        ring
      · trans (∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m,
          adm.hInv x i j * adm.shift x k * partialDeriv k.succ (fun y => adm.h y i j) x)
        · trans (∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin m,
            adm.hInv x i j * adm.shift x k * partialDeriv k.succ (fun y => adm.h y i j) x)
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    have h2 :
        ∑ i : Fin m, ∑ j : Fin m, adm.hInv x i j *
          ∑ k : Fin m, adm.h x k i * partialDeriv j.succ (fun y => adm.shift y k) x =
        ∑ k : Fin m, partialDeriv k.succ (fun y => adm.shift y k) x := by
      trans (∑ j : Fin m, ∑ k : Fin m,
        (∑ i : Fin m, adm.h x k i * adm.hInv x i j) * partialDeriv j.succ (fun y => adm.shift y k) x)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      · simp_rw [adm.sum_h_mul_hInv hx]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h3 :
        ∑ i : Fin m, ∑ j : Fin m, adm.hInv x i j *
          ∑ k : Fin m, adm.h x j k * partialDeriv i.succ (fun y => adm.shift y k) x =
        ∑ k : Fin m, partialDeriv k.succ (fun y => adm.shift y k) x := by
      trans (∑ i : Fin m, ∑ k : Fin m,
        (∑ j : Fin m, adm.hInv x i j * adm.h x j k) * partialDeriv i.succ (fun y => adm.shift y k) x)
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      · simp_rw [adm.sum_hInv_mul_h hx]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hexpand :
        ∑ i : Fin m, ∑ j : Fin m, adm.hInv x i j *
          ((1 / (2 * adm.N x)) *
            (partialDeriv 0 (fun y => adm.h y j i) x -
              ((∑ k : Fin m, adm.shift x k * partialDeriv k.succ (fun y => adm.h y j i) x) +
               (∑ k : Fin m, adm.h x k i * partialDeriv j.succ (fun y => adm.shift y k) x) +
               (∑ k : Fin m, adm.h x j k * partialDeriv i.succ (fun y => adm.shift y k) x)))) =
        (1 / (2 * adm.N x)) *
          ((∑ i : Fin m, ∑ j : Fin m, adm.hInv x i j * partialDeriv 0 (fun y => adm.h y j i) x) -
           (∑ i : Fin m, ∑ j : Fin m, adm.hInv x i j *
             ∑ k : Fin m, adm.shift x k * partialDeriv k.succ (fun y => adm.h y j i) x) -
           (∑ i : Fin m, ∑ j : Fin m, adm.hInv x i j *
             ∑ k : Fin m, adm.h x k i * partialDeriv j.succ (fun y => adm.shift y k) x) -
           (∑ i : Fin m, ∑ j : Fin m, adm.hInv x i j *
             ∑ k : Fin m, adm.h x j k * partialDeriv i.succ (fun y => adm.shift y k) x)) := by
      simp_rw [← mul_assoc, mul_comm (adm.hInv x _ _) (1 / (2 * adm.N x)), mul_assoc,
        ← Finset.mul_sum, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    rw [hexpand, h0, h1, h2, h3]
    field_simp [hN]
    ring
  rw [hsplit]
  have hshift_sum :
      ∑ k : Fin m, -adm.shift x k / adm.N x *
        ((1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, adm.hInv x i j * partialDeriv k.succ (fun y => adm.h y i j) x) =
      -(1 / (2 * adm.N x)) * ∑ k : Fin m, adm.shift x k *
        ∑ i : Fin m, ∑ j : Fin m, adm.hInv x i j * partialDeriv k.succ (fun y => adm.h y i j) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hshift_sum]
  ring

end ADMMetric

/-! ### `ADMFamily m s`: smooth one-parameter families of full ADM metrics -/

/-- A one-parameter family `λ ↦ (N(λ), N^i(λ), h_{ij}(λ))` of full `(1 + m)` ADM metrics
with `s² = 1` on a common open coordinate domain. -/
structure ADMFamily (m : ℕ) (s : ℝ) where
  /-- Normalization `s² = 1` (`s = -1` Lorentzian, `s = +1` Riemannian). -/
  hs : s ^ 2 = 1
  /-- The common open coordinate domain in `ℝ^{m+1}`. -/
  domain : Set (Fin (m + 1) → ℝ)
  /-- Openness of the coordinate domain. -/
  isOpen_domain : IsOpen domain
  /-- Lapse function `N(λ, x) > 0`. -/
  N : ℝ → (Fin (m + 1) → ℝ) → ℝ
  /-- Positivity of the lapse on `domain` for all `λ`. -/
  N_pos : ∀ lam, ∀ x ∈ domain, 0 < N lam x
  /-- Shift vector `N^i(λ, x)`. -/
  shift : ℝ → (Fin (m + 1) → ℝ) → (Fin m → ℝ)
  /-- Induced spatial metric `h_{ij}(λ, x)`. -/
  h : ℝ → (Fin (m + 1) → ℝ) → Matrix (Fin m) (Fin m) ℝ
  /-- Symmetry of the spatial metric on `domain` for all `λ`. -/
  h_symm : ∀ lam, ∀ x ∈ domain, (h lam x).IsSymm
  /-- Non-degeneracy of the spatial metric on `domain` for all `λ`. -/
  h_det_ne_zero : ∀ lam, ∀ x ∈ domain, (h lam x).det ≠ 0

namespace ADMFamily

variable {m : ℕ} {s : ℝ} (af : ADMFamily m s)

/-- The `ADMMetric m s` at parameter value `lam : ℝ`. -/
def atParam (lam : ℝ) : ADMMetric m s where
  hs := af.hs
  domain := af.domain
  isOpen_domain := af.isOpen_domain
  N := af.N lam
  N_pos := af.N_pos lam
  shift := af.shift lam
  h := af.h lam
  h_symm := af.h_symm lam
  h_det_ne_zero := af.h_det_ne_zero lam

/-- The underlying ambient `MetricFamily (m + 1)`. -/
def toMetricFamily : MetricFamily (m + 1) where
  domain := af.domain
  isOpen_domain := af.isOpen_domain
  val := fun lam => (af.atParam lam).toMetricField.val
  symm := fun lam => (af.atParam lam).toMetricField.symm
  det_ne_zero := fun lam => (af.atParam lam).toMetricField.det_ne_zero

/-- The slice volume density `√|det h(λ, x)|` at parameter `lam`. -/
noncomputable def sliceVolDensity (lam : ℝ) (x : Fin (m + 1) → ℝ) : ℝ :=
  Real.sqrt |((af.atParam lam).h x).det|

/-- Contravariant extrinsic curvature `K^{ij} = ∑_{a,b} h^{ia} h^{jb} K_{ab}` at `λ = 0`. -/
noncomputable def extCurvUpper (i j : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  ∑ a : Fin m, ∑ b : Fin m,
    (af.atParam 0).hInv x i a * (af.atParam 0).hInv x j b * (af.atParam 0).extCurv a b x

/-- Canonical (ADM) boundary momentum density `π^{ij} = √|det h| (K^{ij} - K h^{ij})` at `λ = 0`. -/
noncomputable def canonicalMomentum (i j : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  af.sliceVolDensity 0 x *
    (af.extCurvUpper i j x - (af.atParam 0).meanCurv x * (af.atParam 0).hInv x i j)

/-- Trace-free extrinsic curvature `σ^{ij} = K^{ij} - (1 / m) K h^{ij}` at `λ = 0`. -/
noncomputable def traceFreeExtCurv (i j : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  af.extCurvUpper i j x - (1 / (m : ℝ)) * (af.atParam 0).meanCurv x * (af.atParam 0).hInv x i j

/-- Variation of the lapse `δN(x) = (d/dλ)|_{λ=0} N(λ, x)`. -/
noncomputable def deltaN (x : Fin (m + 1) → ℝ) : ℝ :=
  paramDeriv fun lam => af.N lam x

/-- Variation of the shift vector `δN^i(x) = (d/dλ)|_{λ=0} N^i(λ, x)`. -/
noncomputable def deltaShift (i : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  paramDeriv fun lam => af.shift lam x i

/-- Variation of the induced spatial metric `δh_{ij}(x) = (d/dλ)|_{λ=0} h_{ij}(λ, x)`. -/
noncomputable def deltaH (i j : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  paramDeriv fun lam => af.h lam x i j

/-- Variation of the inverse spatial metric `δh^{ij}(x) = (d/dλ)|_{λ=0} h^{ij}(λ, x)`. -/
noncomputable def deltaHInv (i j : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  paramDeriv fun lam => (af.atParam lam).hInv x i j

/-- Conformal (trace-free) metric variation:
`δ_conf h_{ij} = δh_{ij} - (1 / m) h_{ij} ∑_{k,l} h^{kl} δh_{kl}`. -/
noncomputable def deltaHConf (i j : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  af.deltaH i j x -
    (1 / (m : ℝ)) * af.h 0 x i j *
      (∑ k : Fin m, ∑ l : Fin m, (af.atParam 0).hInv x k l * af.deltaH k l x)

/-- Variation of the slice volume density `δ(√|det h|)(x)`. -/
noncomputable def deltaSliceVolDensity (x : Fin (m + 1) → ℝ) : ℝ :=
  paramDeriv fun lam => af.sliceVolDensity lam x

/-- Variation of the extrinsic curvature `δK_{ij}(x)`. -/
noncomputable def deltaExtCurv (i j : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  paramDeriv fun lam => (af.atParam lam).extCurv i j x

/-- Variation of the mean curvature `δK(x)`. -/
noncomputable def deltaMeanCurv (x : Fin (m + 1) → ℝ) : ℝ :=
  paramDeriv fun lam => (af.atParam lam).meanCurv x

/-- The Gibbons–Hawking–York boundary density `2 s √|det h| K` at parameter `lam`. -/
noncomputable def ghyDensity (lam : ℝ) (x : Fin (m + 1) → ℝ) : ℝ :=
  2 * s * Real.sqrt |((af.atParam lam).h x).det| * (af.atParam lam).meanCurv x

/-- The spatial shift-variation boundary flux vector on `x^0 = const` slices:
`admShiftFlux^i(x) = -s √|det h(0, x)| δN^i(x) / N(0, x)`. -/
noncomputable def admShiftFlux (i : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  -s * af.sliceVolDensity 0 x * af.deltaShift i x / af.N 0 x

/-! ### Joint smoothness and differentiability helpers for `ADMFamily` -/

@[simp]
theorem atParam_N (lam : ℝ) : (af.atParam lam).N = af.N lam := rfl

@[simp]
theorem atParam_shift (lam : ℝ) : (af.atParam lam).shift = af.shift lam := rfl

@[simp]
theorem atParam_h (lam : ℝ) : (af.atParam lam).h = af.h lam := rfl

@[simp]
theorem toMetricFamily_atParam (lam : ℝ) :
    af.toMetricFamily.atParam lam = (af.atParam lam).toMetricField := rfl

theorem s_ne_zero (af : ADMFamily m s) : s ≠ 0 :=
  (af.atParam 0).s_ne_zero

theorem s_mul_s (af : ADMFamily m s) : s * s = 1 :=
  (af.atParam 0).s_mul_s

/-- Joint `C^k` smoothness of `h_{ij}(λ, x)` on `ℝ × domain`. -/
theorem contDiffOn_joint_h {k : WithTop ℕ∞} (haf : af.toMetricFamily.IsSmooth k) (i j : Fin m) :
    ContDiffOn ℝ k (fun p : ℝ × (Fin (m + 1) → ℝ) => af.h p.1 p.2 i j)
      (Set.univ ×ˢ af.domain) :=
  haf i.succ j.succ

/-- Joint `C^k` smoothness of `N(λ, x)` on `ℝ × domain`. -/
theorem contDiffOn_joint_N {k : WithTop ℕ∞} (haf : af.toMetricFamily.IsSmooth k) :
    ContDiffOn ℝ k (fun p : ℝ × (Fin (m + 1) → ℝ) => af.N p.1 p.2)
      (Set.univ ×ˢ af.domain) := by
  have hopen : IsOpen (Set.univ ×ˢ af.domain : Set (ℝ × (Fin (m + 1) → ℝ))) :=
    isOpen_univ.prod af.isOpen_domain
  have hinv00 := af.toMetricFamily.contDiffOn_joint_inv haf 0 0
  have hNsq : ContDiffOn ℝ k (fun p : ℝ × (Fin (m + 1) → ℝ) => (af.N p.1 p.2) ^ 2)
      (Set.univ ×ˢ af.domain) := by
    have h1 : ContDiffOn ℝ k
        (fun p : ℝ × (Fin (m + 1) → ℝ) => s * ((af.toMetricFamily.atParam p.1).inv p.2 0 0)⁻¹)
        (Set.univ ×ˢ af.domain) :=
      contDiffOn_const.mul (hinv00.inv fun p hp => by
        rw [toMetricFamily_atParam, (af.atParam p.1).toMetricField_inv_00 hp.2, atParam_N]
        exact div_ne_zero af.s_ne_zero (pow_ne_zero 2 (af.N_pos p.1 p.2 hp.2).ne'))
    refine h1.congr fun p hp => ?_
    rw [toMetricFamily_atParam, (af.atParam p.1).toMetricField_inv_00 hp.2, atParam_N]
    have hN2 : (af.N p.1 p.2) ^ 2 ≠ 0 := pow_ne_zero 2 (af.N_pos p.1 p.2 hp.2).ne'
    field_simp [af.s_ne_zero, hN2]
  intro p hp
  have hNsq_at : ContDiffAt ℝ k (fun q : ℝ × (Fin (m + 1) → ℝ) => (af.N q.1 q.2) ^ 2) p :=
    hNsq.contDiffAt (hopen.mem_nhds hp)
  have hsqrt_at : ContDiffAt ℝ k (fun q : ℝ × (Fin (m + 1) → ℝ) => Real.sqrt ((af.N q.1 q.2) ^ 2)) p :=
    hNsq_at.sqrt (pow_ne_zero 2 (af.N_pos p.1 p.2 hp.2).ne')
  have hcongr : (fun q : ℝ × (Fin (m + 1) → ℝ) => af.N q.1 q.2) =ᶠ[nhds p]
      fun q => Real.sqrt ((af.N q.1 q.2) ^ 2) := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact (Real.sqrt_sq (af.N_pos q.1 q.2 hq.2).le).symm
  exact (hsqrt_at.congr_of_eventuallyEq hcongr).contDiffWithinAt

/-- Joint `C^k` smoothness of `N^i(λ, x)` on `ℝ × domain`. -/
theorem contDiffOn_joint_shift {k : WithTop ℕ∞} (haf : af.toMetricFamily.IsSmooth k) (i : Fin m) :
    ContDiffOn ℝ k (fun p : ℝ × (Fin (m + 1) → ℝ) => af.shift p.1 p.2 i)
      (Set.univ ×ˢ af.domain) := by
  have hN := af.contDiffOn_joint_N haf
  have hinv := af.toMetricFamily.contDiffOn_joint_inv haf 0 i.succ
  have hprod : ContDiffOn ℝ k
      (fun p : ℝ × (Fin (m + 1) → ℝ) =>
        -s * (af.N p.1 p.2) ^ 2 * (af.toMetricFamily.atParam p.1).inv p.2 0 i.succ)
      (Set.univ ×ˢ af.domain) :=
    (contDiffOn_const.mul (hN.pow 2)).mul hinv
  refine hprod.congr fun p hp => ?_
  rw [toMetricFamily_atParam, (af.atParam p.1).toMetricField_inv_0i hp.2 i, atParam_N, atParam_shift]
  have hN0 : af.N p.1 p.2 ≠ 0 := (af.N_pos p.1 p.2 hp.2).ne'
  have hss := af.s_mul_s
  field_simp [hN0]
  linear_combination af.shift p.1 p.2 i * hss.symm

/-- Joint `C^k` smoothness of `h^{ij}(λ, x)` on `ℝ × domain`. -/
theorem contDiffOn_joint_hInv {k : WithTop ℕ∞} (haf : af.toMetricFamily.IsSmooth k) (i j : Fin m) :
    ContDiffOn ℝ k (fun p : ℝ × (Fin (m + 1) → ℝ) => (af.atParam p.1).hInv p.2 i j)
      (Set.univ ×ˢ af.domain) := by
  have hN := af.contDiffOn_joint_N haf
  have hNi := af.contDiffOn_joint_shift haf i
  have hNj := af.contDiffOn_joint_shift haf j
  have hinv := af.toMetricFamily.contDiffOn_joint_inv haf i.succ j.succ
  have hsub : ContDiffOn ℝ k
      (fun p : ℝ × (Fin (m + 1) → ℝ) =>
        (af.toMetricFamily.atParam p.1).inv p.2 i.succ j.succ -
          s * af.shift p.1 p.2 i * af.shift p.1 p.2 j / (af.N p.1 p.2) ^ 2)
      (Set.univ ×ˢ af.domain) :=
    hinv.sub (((contDiffOn_const.mul hNi).mul hNj).div (hN.pow 2) fun p hp =>
      pow_ne_zero 2 (af.N_pos p.1 p.2 hp.2).ne')
  refine hsub.congr fun p hp => ?_
  rw [toMetricFamily_atParam, (af.atParam p.1).toMetricField_inv_ij hp.2 i j, atParam_N, atParam_shift]
  ring

/-- Joint `C^k` smoothness of `unitNormal(λ, x) μ` on `ℝ × domain`. -/
theorem contDiffOn_joint_unitNormal {k : WithTop ℕ∞} (haf : af.toMetricFamily.IsSmooth k)
    (μ : Fin (m + 1)) :
    ContDiffOn ℝ k (fun p : ℝ × (Fin (m + 1) → ℝ) => (af.atParam p.1).unitNormal p.2 μ)
      (Set.univ ×ˢ af.domain) := by
  have hN := af.contDiffOn_joint_N haf
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact contDiffOn_const.div hN fun p hp => (af.N_pos p.1 p.2 hp.2).ne'
  · exact (af.contDiffOn_joint_shift haf i).neg.div hN fun p hp => (af.N_pos p.1 p.2 hp.2).ne'

/-- Joint `C^k` smoothness of `sliceVolDensity(λ, x) = √|det h(λ, x)|` on `ℝ × domain`. -/
theorem contDiffOn_joint_sliceVolDensity {k : WithTop ℕ∞} (haf : af.toMetricFamily.IsSmooth k) :
    ContDiffOn ℝ k (fun p : ℝ × (Fin (m + 1) → ℝ) => af.sliceVolDensity p.1 p.2)
      (Set.univ ×ˢ af.domain) := by
  have hopen : IsOpen (Set.univ ×ˢ af.domain : Set (ℝ × (Fin (m + 1) → ℝ))) :=
    isOpen_univ.prod af.isOpen_domain
  have hdet : ContDiffOn ℝ k (fun p : ℝ × (Fin (m + 1) → ℝ) => (af.h p.1 p.2).det)
      (Set.univ ×ˢ af.domain) := by
    have heq : (fun p : ℝ × (Fin (m + 1) → ℝ) => (af.h p.1 p.2).det) =
        fun p => ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) *
          ∏ i : Fin m, af.h p.1 p.2 (σ i) i := by
      ext p; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_
    have hprod : ∀ t : Finset (Fin m),
        ContDiffOn ℝ k (fun p : ℝ × (Fin (m + 1) → ℝ) => ∏ i ∈ t, af.h p.1 p.2 (σ i) i)
          (Set.univ ×ˢ af.domain) := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simpa using (contDiffOn_const (c := (1 : ℝ)))
      | cons a t ha ih =>
        simp_rw [Finset.prod_cons]
        exact (af.contDiffOn_joint_h haf (σ a) a).mul ih
    exact hprod Finset.univ
  intro p hp
  have hdet_at := hdet.contDiffAt (hopen.mem_nhds hp)
  rcases lt_or_gt_of_ne (af.h_det_ne_zero p.1 p.2 hp.2) with hneg | hpos
  · have hev : (fun q : ℝ × (Fin (m + 1) → ℝ) => af.sliceVolDensity q.1 q.2) =ᶠ[nhds p]
        fun q => Real.sqrt (-(af.h q.1 q.2).det) := by
      filter_upwards [hdet_at.continuousAt.eventually (Iio_mem_nhds hneg)] with q hq
      simp [sliceVolDensity, atParam, abs_of_neg hq]
    exact ((hdet_at.neg.sqrt (by linarith)).congr_of_eventuallyEq hev).contDiffWithinAt
  · have hev : (fun q : ℝ × (Fin (m + 1) → ℝ) => af.sliceVolDensity q.1 q.2) =ᶠ[nhds p]
        fun q => Real.sqrt (af.h q.1 q.2).det := by
      filter_upwards [hdet_at.continuousAt.eventually (Ioi_mem_nhds hpos)] with q hq
      simp [sliceVolDensity, atParam, abs_of_pos hq]
    exact ((hdet_at.sqrt hpos.ne').congr_of_eventuallyEq hev).contDiffWithinAt

private theorem differentiableAt_param_N {x : Fin (m + 1) → ℝ} (hx : x ∈ af.domain)
    (haf : af.toMetricFamily.IsSmooth 1) :
    DifferentiableAt ℝ (fun lam => af.N lam x) 0 :=
  differentiableAt_param_of_joint_contDiffOn (f := fun lam y => af.N lam y)
    af.isOpen_domain hx (af.contDiffOn_joint_N haf)

private theorem differentiableAt_param_shift {x : Fin (m + 1) → ℝ} (hx : x ∈ af.domain)
    (haf : af.toMetricFamily.IsSmooth 1) (i : Fin m) :
    DifferentiableAt ℝ (fun lam => af.shift lam x i) 0 :=
  differentiableAt_param_of_joint_contDiffOn (f := fun lam y => af.shift lam y i)
    af.isOpen_domain hx (af.contDiffOn_joint_shift haf i)

private theorem differentiableAt_param_h {x : Fin (m + 1) → ℝ} (hx : x ∈ af.domain)
    (haf : af.toMetricFamily.IsSmooth 1) (i j : Fin m) :
    DifferentiableAt ℝ (fun lam => af.h lam x i j) 0 :=
  differentiableAt_param_of_joint_contDiffOn (f := fun lam y => af.h lam y i j)
    af.isOpen_domain hx (af.contDiffOn_joint_h haf i j)

private theorem differentiableAt_param_hInv {x : Fin (m + 1) → ℝ} (hx : x ∈ af.domain)
    (haf : af.toMetricFamily.IsSmooth 1) (i j : Fin m) :
    DifferentiableAt ℝ (fun lam => (af.atParam lam).hInv x i j) 0 :=
  differentiableAt_param_of_joint_contDiffOn (f := fun lam y => (af.atParam lam).hInv y i j)
    af.isOpen_domain hx (af.contDiffOn_joint_hInv haf i j)

private theorem differentiableAt_param_unitNormal {x : Fin (m + 1) → ℝ} (hx : x ∈ af.domain)
    (haf : af.toMetricFamily.IsSmooth 1) (μ : Fin (m + 1)) :
    DifferentiableAt ℝ (fun lam => (af.atParam lam).unitNormal x μ) 0 :=
  differentiableAt_param_of_joint_contDiffOn (f := fun lam y => (af.atParam lam).unitNormal y μ)
    af.isOpen_domain hx (af.contDiffOn_joint_unitNormal haf μ)

private theorem differentiableAt_param_sliceVolDensity {x : Fin (m + 1) → ℝ} (hx : x ∈ af.domain)
    (haf : af.toMetricFamily.IsSmooth 1) :
    DifferentiableAt ℝ (fun lam => af.sliceVolDensity lam x) 0 :=
  differentiableAt_param_of_joint_contDiffOn (f := fun lam y => af.sliceVolDensity lam y)
    af.isOpen_domain hx (af.contDiffOn_joint_sliceVolDensity haf)

private theorem differentiableAt_inv_real {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g 0) (h0 : g 0 ≠ 0) :
    DifferentiableAt ℝ (fun lam => (g lam)⁻¹) 0 :=
  (((contDiffAt_id (𝕜 := ℝ) (n := (1 : WithTop ℕ∞))).inv h0).differentiableAt one_ne_zero).comp 0 hg

private theorem deriv_div_real {f g : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0)
    (hg : DifferentiableAt ℝ g 0) (h0 : g 0 ≠ 0) :
    deriv (fun lam => f lam / g lam) 0 =
      (deriv f 0 * g 0 - f 0 * deriv g 0) / (g 0) ^ 2 := by
  have hinv := differentiableAt_inv_real hg h0
  have h1 : deriv (fun lam => g lam * (g lam)⁻¹) 0 = 0 := by
    have hev : (fun lam => g lam * (g lam)⁻¹) =ᶠ[nhds 0] fun _ => (1 : ℝ) := by
      filter_upwards [hg.continuousAt.eventually_ne h0] with lam hlam
      exact mul_inv_cancel₀ hlam
    rw [hev.deriv_eq, deriv_const]
  rw [deriv_fun_mul hg hinv] at h1
  have hdinv : deriv (fun lam => (g lam)⁻¹) 0 = -deriv g 0 / (g 0) ^ 2 := by
    have h2 : deriv g 0 * (g 0)⁻¹ + g 0 * deriv (fun lam => (g lam)⁻¹) 0 = 0 := h1
    field_simp [h0] at h2 ⊢
    linarith
  have hdiv : (fun lam => f lam / g lam) = fun lam => f lam * (g lam)⁻¹ := by
    ext lam; exact div_eq_mul_inv _ _
  rw [hdiv, deriv_fun_mul hf hinv, hdinv]
  field_simp [h0]; ring

private theorem differentiableAt_param_extCurv {x : Fin (m + 1) → ℝ} (hx : x ∈ af.domain)
    (haf : af.toMetricFamily.IsSmooth 2) (i j : Fin m) :
    DifferentiableAt ℝ (fun lam => (af.atParam lam).extCurv i j x) 0 := by
  have haf1 : af.toMetricFamily.IsSmooth 1 := fun a b => (haf a b).of_le (by norm_num)
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  have hpd_h : ∀ (μ : Fin (m + 1)) (a b : Fin m),
      DifferentiableAt ℝ (fun lam => partialDeriv μ (fun y => af.h lam y a b) x) 0 := fun μ a b =>
    differentiableAt_param_of_joint_contDiffOn
      (f := fun lam y => partialDeriv μ (fun z => af.h lam z a b) y) af.isOpen_domain hx
      (contDiffOn_joint_partialDeriv (f := fun lam y => af.h lam y a b) af.isOpen_domain (k := 1)
        (h11.symm ▸ af.contDiffOn_joint_h haf a b) μ)
  have hpd_shift : ∀ (μ : Fin (m + 1)) (a : Fin m),
      DifferentiableAt ℝ (fun lam => partialDeriv μ (fun y => af.shift lam y a) x) 0 := fun μ a =>
    differentiableAt_param_of_joint_contDiffOn
      (f := fun lam y => partialDeriv μ (fun z => af.shift lam z a) y) af.isOpen_domain hx
      (contDiffOn_joint_partialDeriv (f := fun lam y => af.shift lam y a) af.isOpen_domain (k := 1)
        (h11.symm ▸ af.contDiffOn_joint_shift haf a) μ)
  have hinv_diff : DifferentiableAt ℝ (fun lam => 1 / (2 * af.N lam x)) 0 := by
    have heq : (fun lam => 1 / (2 * af.N lam x)) = fun lam => (2 * af.N lam x)⁻¹ := by
      ext lam; exact one_div _
    rw [heq]
    exact differentiableAt_inv_real ((af.differentiableAt_param_N hx haf1).const_mul 2)
      (mul_ne_zero two_ne_zero (af.N_pos 0 x hx).ne')
  have hlie_diff : DifferentiableAt ℝ (fun lam => (af.atParam lam).lieDerivShift i j x) 0 := by
    unfold ADMMetric.lieDerivShift
    exact ((DifferentiableAt.fun_sum fun k _ =>
        (af.differentiableAt_param_shift hx haf1 k).fun_mul (hpd_h k.succ i j)).add
      (DifferentiableAt.fun_sum fun k _ =>
        (af.differentiableAt_param_h hx haf1 k j).fun_mul (hpd_shift i.succ k))).add
      (DifferentiableAt.fun_sum fun k _ =>
        (af.differentiableAt_param_h hx haf1 i k).fun_mul (hpd_shift j.succ k))
  unfold ADMMetric.extCurv
  exact hinv_diff.fun_mul ((hpd_h 0 i j).sub hlie_diff)

private theorem differentiableAt_param_meanCurv {x : Fin (m + 1) → ℝ} (hx : x ∈ af.domain)
    (haf : af.toMetricFamily.IsSmooth 2) :
    DifferentiableAt ℝ (fun lam => (af.atParam lam).meanCurv x) 0 := by
  have haf1 : af.toMetricFamily.IsSmooth 1 := fun a b => (haf a b).of_le (by norm_num)
  unfold ADMMetric.meanCurv ADMMetric.extCurvMixed
  exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
    (af.differentiableAt_param_hInv hx haf1 i j).fun_mul (af.differentiableAt_param_extCurv hx haf j i)

/-! ### Basic spatial metric and volume variations -/

/-- Symmetry `δh_{ij} = δh_{ji}` on `af.domain`. -/
theorem deltaH_symm {x : Fin (m + 1) → ℝ} (hx : x ∈ af.domain) (i j : Fin m) :
    af.deltaH i j x = af.deltaH j i x := by
  unfold deltaH paramDeriv
  have heq : (fun lam => af.h lam x i j) = fun lam => af.h lam x j i := by
    ext lam; exact (af.h_symm lam x hx).apply j i
  rw [heq]

/-- Variation of the inverse spatial metric: `δh^{ij} = -∑_{k,l} h^{ik} h^{jl} δh_{kl}`. -/
theorem deltaHInv_eq {x : Fin (m + 1) → ℝ} (hx : x ∈ af.domain)
    (haf : af.toMetricFamily.IsSmooth 1) (i j : Fin m) :
    af.deltaHInv i j x =
      -∑ k : Fin m, ∑ l : Fin m,
        (af.atParam 0).hInv x i k * (af.atParam 0).hInv x j l * af.deltaH k l x :=
  deriv_inv_eq (fun a b => af.differentiableAt_param_h hx haf a b)
    (fun a b => af.differentiableAt_param_hInv hx haf a b)
    (fun lam => af.h_det_ne_zero lam x hx) (af.h_symm 0 x hx) i j

/-- Variation of the slice volume density:
`δ(√|det h|) = (1 / 2) √|det h| ∑_{i,j} h^{ij} δh_{ij}`. -/
theorem deltaSliceVolDensity_eq {x : Fin (m + 1) → ℝ} (hx : x ∈ af.domain)
    (haf : af.toMetricFamily.IsSmooth 1) :
    af.deltaSliceVolDensity x =
      (1 / 2 : ℝ) * af.sliceVolDensity 0 x *
        ∑ i : Fin m, ∑ j : Fin m, (af.atParam 0).hInv x i j * af.deltaH i j x :=
  deriv_sqrt_abs_det_eq (fun a b => af.differentiableAt_param_h hx haf a b)
    (af.h_det_ne_zero 0 x hx) (fun a b => af.deltaH_symm hx a b)

/-! ### Exact ADM Palatini face variation with arbitrary non-zero shift -/

/-- **Exact ADM Palatini face variation on `x^0 = const` hypersurfaces** (arbitrary non-zero shift,
general signature `s² = 1`):
`√|det g| w^0 = -2 s δ(√|det h| K) - s ∑_{i,j} π^{ij} δh_{ij} + ∑_i ∂_{i+1} (admShiftFlux^i)`,
where `admShiftFlux^i = -s √|det h| δN^i / N`. -/
theorem adm_palatiniFace_eq {x : Fin (m + 1) → ℝ} (hx : x ∈ af.domain)
    (haf : af.toMetricFamily.IsSmooth 2) :
    (af.atParam 0).toMetricField.volDensity x * af.toMetricFamily.palatiniVec 0 x =
      -2 * s * deriv (fun lam => af.sliceVolDensity lam x * (af.atParam lam).meanCurv x) 0 -
      s * (∑ i : Fin m, ∑ j : Fin m, af.canonicalMomentum i j x * af.deltaH i j x) +
      ∑ k : Fin m, partialDeriv k.succ (af.admShiftFlux k) x := by
  have haf1 : af.toMetricFamily.IsSmooth 1 := fun a b => (haf a b).of_le (by norm_num)
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  have hN0 : af.N 0 x ≠ 0 := (af.N_pos 0 x hx).ne'
  have hrt0_pos : 0 < af.sliceVolDensity 0 x :=
    Real.sqrt_pos.mpr (abs_pos.mpr (af.h_det_ne_zero 0 x hx))
  have hrt0_ne : af.sliceVolDensity 0 x ≠ 0 := hrt0_pos.ne'
  have hN_d : DifferentiableAt ℝ (fun lam => af.N lam x) 0 := af.differentiableAt_param_N hx haf1
  have hrt_d : DifferentiableAt ℝ (fun lam => af.sliceVolDensity lam x) 0 :=
    af.differentiableAt_param_sliceVolDensity hx haf1
  have hpdN_d : ∀ β : Fin (m + 1),
      DifferentiableAt ℝ (fun lam => partialDeriv β (af.N lam) x) 0 := fun β =>
    differentiableAt_param_of_joint_contDiffOn af.isOpen_domain hx
      (contDiffOn_joint_partialDeriv af.isOpen_domain (k := 1) (h11.symm ▸ af.contDiffOn_joint_N haf) β)
  have hpdrt_d : ∀ β : Fin (m + 1),
      DifferentiableAt ℝ (fun lam => partialDeriv β (af.sliceVolDensity lam) x) 0 := fun β =>
    differentiableAt_param_of_joint_contDiffOn af.isOpen_domain hx
      (contDiffOn_joint_partialDeriv af.isOpen_domain (k := 1)
        (h11.symm ▸ af.contDiffOn_joint_sliceVolDensity haf) β)
  have hpdN_div_N_d : ∀ β : Fin (m + 1),
      DifferentiableAt ℝ (fun lam => partialDeriv β (af.N lam) x / af.N lam x) 0 := fun β => by
    have heq : (fun lam => partialDeriv β (af.N lam) x / af.N lam x) =
        fun lam => partialDeriv β (af.N lam) x * (af.N lam x)⁻¹ := by ext lam; exact div_eq_mul_inv _ _
    rw [heq]; exact (hpdN_d β).fun_mul (differentiableAt_inv_real hN_d hN0)
  have hpdN_div_N2_d : ∀ β : Fin (m + 1),
      DifferentiableAt ℝ (fun lam => partialDeriv β (af.N lam) x / (af.N lam x) ^ 2) 0 := fun β => by
    have heq : (fun lam => partialDeriv β (af.N lam) x / (af.N lam x) ^ 2) =
        fun lam => partialDeriv β (af.N lam) x * ((af.N lam x) ^ 2)⁻¹ := by ext lam; exact div_eq_mul_inv _ _
    rw [heq]
    exact (hpdN_d β).fun_mul (differentiableAt_inv_real (hN_d.pow 2) (pow_ne_zero 2 hN0))
  have hpdrt_div_rt_d : ∀ β : Fin (m + 1),
      DifferentiableAt ℝ (fun lam => partialDeriv β (af.sliceVolDensity lam) x / af.sliceVolDensity lam x) 0 :=
    fun β => by
      have heq : (fun lam => partialDeriv β (af.sliceVolDensity lam) x / af.sliceVolDensity lam x) =
          fun lam => partialDeriv β (af.sliceVolDensity lam) x * (af.sliceVolDensity lam x)⁻¹ := by
        ext lam; exact div_eq_mul_inv _ _
      rw [heq]; exact (hpdrt_d β).fun_mul (differentiableAt_inv_real hrt_d hrt0_ne)
  -- Step 1: Decompose `palatiniVec 0 x` via `g^{αβ} = h^{ij} + s n^α n^β` and `g^{0β} = (s / N) n^β`.
  have hw0_split :
      af.toMetricFamily.palatiniVec 0 x =
        (∑ i : Fin m, ∑ j : Fin m,
          (af.atParam 0).hInv x i j * af.toMetricFamily.deltaChristoffel 0 i.succ j.succ x) +
        s * (∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
          (af.atParam 0).unitNormal x α * (af.atParam 0).unitNormal x β *
            af.toMetricFamily.deltaChristoffel 0 α β x) -
        (s / af.N 0 x) * (∑ β : Fin (m + 1),
          (af.atParam 0).unitNormal x β *
            ∑ α : Fin (m + 1), af.toMetricFamily.deltaChristoffel α α β x) := by
    unfold MetricFamily.palatiniVec
    have h1 := (af.atParam 0).sum_inv_split hx (fun α β => af.toMetricFamily.deltaChristoffel 0 α β x)
    have h2 :
        (∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
          (af.toMetricFamily.atParam 0).inv x 0 β * af.toMetricFamily.deltaChristoffel α α β x) =
        (s / af.N 0 x) * ∑ β : Fin (m + 1),
          (af.atParam 0).unitNormal x β *
            ∑ α : Fin (m + 1), af.toMetricFamily.deltaChristoffel α α β x := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      have h0β : (af.toMetricFamily.atParam 0).inv x 0 β =
          (s / af.N 0 x) * (af.atParam 0).unitNormal x β :=
        (af.atParam 0).toMetricField_inv_0_eq hx β
      simp_rw [h0β, ← Finset.mul_sum]
      ring
    change (∑ α, ∑ β, (af.atParam 0).toMetricField.inv x α β *
        af.toMetricFamily.deltaChristoffel 0 α β x) - _ = _
    rw [h1, h2]
  -- Step 2a: Spatial part `∑ h^{ij} δΓ^0_{i+1,j+1} = -(s/N) ∑ h^{ij} δK_{ij} + (s/N²) K δN`.
  have hpart_spatial :
      (∑ i : Fin m, ∑ j : Fin m,
        (af.atParam 0).hInv x i j * af.toMetricFamily.deltaChristoffel 0 i.succ j.succ x) =
      -(s / af.N 0 x) * (∑ i : Fin m, ∑ j : Fin m, (af.atParam 0).hInv x i j * af.deltaExtCurv i j x) +
      (s / (af.N 0 x) ^ 2) * (af.atParam 0).meanCurv x * af.deltaN x := by
    have hδΓ0ij : ∀ i j : Fin m,
        af.toMetricFamily.deltaChristoffel 0 i.succ j.succ x =
          -(s / af.N 0 x) * af.deltaExtCurv i j x +
          (s / (af.N 0 x) ^ 2) * (af.atParam 0).extCurv i j x * af.deltaN x := by
      intro i j
      unfold MetricFamily.deltaChristoffel deltaExtCurv deltaN paramDeriv
      have heq : (fun lam => (af.toMetricFamily.atParam lam).christoffel 0 i.succ j.succ x) =
          fun lam => (-s) * ((af.atParam lam).extCurv i j x / af.N lam x) := by
        ext lam
        rw [toMetricFamily_atParam,
          (af.atParam lam).adm_christoffel_0_ij hx (af.toMetricFamily.atParam_isSmooth haf1 lam) i j,
          atParam_N]
        ring
      have hdiv_d : DifferentiableAt ℝ (fun lam => (af.atParam lam).extCurv i j x / af.N lam x) 0 := by
        have hmul : (fun lam => (af.atParam lam).extCurv i j x / af.N lam x) =
            fun lam => (af.atParam lam).extCurv i j x * (af.N lam x)⁻¹ := by ext lam; exact div_eq_mul_inv _ _
        rw [hmul]
        exact (af.differentiableAt_param_extCurv hx haf i j).fun_mul (differentiableAt_inv_real hN_d hN0)
      rw [heq, deriv_const_mul (-s) hdiv_d,
          deriv_div_real (af.differentiableAt_param_extCurv hx haf i j) hN_d hN0]
      field_simp [hN0]; ring
    simp_rw [hδΓ0ij, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    · unfold ADMMetric.meanCurv ADMMetric.extCurvMixed
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(af.atParam 0).extCurv_symm hx i j]; ring
  -- Step 2b: Variation of `unitNormal` components.
  have hδn0 : deriv (fun lam => (af.atParam lam).unitNormal x 0) 0 = -af.deltaN x / (af.N 0 x) ^ 2 := by
    have heq : (fun lam => (af.atParam lam).unitNormal x 0) = fun lam => (1 : ℝ) / af.N lam x := rfl
    rw [heq, deriv_div_real (differentiableAt_const (1 : ℝ)) hN_d hN0, deriv_const]
    unfold deltaN paramDeriv; ring
  have hδni : ∀ k : Fin m,
      deriv (fun lam => (af.atParam lam).unitNormal x k.succ) 0 =
        -af.deltaShift k x / af.N 0 x + af.shift 0 x k * af.deltaN x / (af.N 0 x) ^ 2 := by
    intro k
    have heq : (fun lam => (af.atParam lam).unitNormal x k.succ) =
        fun lam => (-af.shift lam x k) / af.N lam x := rfl
    rw [heq, deriv_div_real (af.differentiableAt_param_shift hx haf1 k).fun_neg hN_d hN0,
        deriv.fun_neg]
    unfold deltaShift deltaN paramDeriv
    field_simp [hN0]; ring
  -- Step 2c: Normal-normal part `∑ α β, n^α n^β δΓ^0_{αβ} = ∑ β, n^β δ(∂_β N / N²) - ∑ β, (δn^β) (∂_β N / N²)`.
  have hpart_nn :
      (∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
        (af.atParam 0).unitNormal x α * (af.atParam 0).unitNormal x β *
          af.toMetricFamily.deltaChristoffel 0 α β x) =
      (∑ β : Fin (m + 1), (af.atParam 0).unitNormal x β *
        deriv (fun lam => partialDeriv β (af.N lam) x / (af.N lam x) ^ 2) 0) -
      (∑ β : Fin (m + 1), deriv (fun lam => (af.atParam lam).unitNormal x β) 0 *
        (partialDeriv β (af.N 0) x / (af.N 0 x) ^ 2)) := by
    have hnn_eq :
        (fun lam => ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
          (af.atParam lam).unitNormal x α * (af.atParam lam).unitNormal x β *
            (af.toMetricFamily.atParam lam).christoffel 0 α β x) =
        fun lam => ∑ β : Fin (m + 1), (af.atParam lam).unitNormal x β *
          (partialDeriv β (af.N lam) x / (af.N lam x) ^ 2) := by
      ext lam
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hsum := (af.atParam lam).sum_unitNormal_mul_christoffel_0 hx
        (af.toMetricFamily.atParam_isSmooth haf1 lam) β
      simp only [atParam_N] at hsum
      rw [← hsum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => by rw [toMetricFamily_atParam]; ring
    have hd_lhs :
        deriv (fun lam => ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
          (af.atParam lam).unitNormal x α * (af.atParam lam).unitNormal x β *
            (af.toMetricFamily.atParam lam).christoffel 0 α β x) 0 =
        2 * (∑ β : Fin (m + 1), deriv (fun lam => (af.atParam lam).unitNormal x β) 0 *
          (partialDeriv β (af.N 0) x / (af.N 0 x) ^ 2)) +
        (∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
          (af.atParam 0).unitNormal x α * (af.atParam 0).unitNormal x β *
            af.toMetricFamily.deltaChristoffel 0 α β x) := by
      have hterm_d : ∀ α β : Fin (m + 1),
          DifferentiableAt ℝ (fun lam => (af.atParam lam).unitNormal x α *
            (af.atParam lam).unitNormal x β * (af.toMetricFamily.atParam lam).christoffel 0 α β x) 0 :=
        fun α β => ((af.differentiableAt_param_unitNormal hx haf1 α).fun_mul
          (af.differentiableAt_param_unitNormal hx haf1 β)).fun_mul
          (af.toMetricFamily.differentiableAt_param_christoffel hx haf 0 α β)
      rw [deriv_fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ => hterm_d α β]
      have hinner : ∀ α : Fin (m + 1),
          deriv (fun lam => ∑ β : Fin (m + 1), (af.atParam lam).unitNormal x α *
            (af.atParam lam).unitNormal x β * (af.toMetricFamily.atParam lam).christoffel 0 α β x) 0 =
          ∑ β : Fin (m + 1),
            (deriv (fun lam => (af.atParam lam).unitNormal x α) 0 * (af.atParam 0).unitNormal x β *
              (af.toMetricFamily.atParam 0).christoffel 0 α β x +
             (af.atParam 0).unitNormal x α * deriv (fun lam => (af.atParam lam).unitNormal x β) 0 *
              (af.toMetricFamily.atParam 0).christoffel 0 α β x +
             (af.atParam 0).unitNormal x α * (af.atParam 0).unitNormal x β *
              af.toMetricFamily.deltaChristoffel 0 α β x) := by
        intro α
        rw [deriv_fun_sum fun β _ => hterm_d α β]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [deriv_fun_mul ((af.differentiableAt_param_unitNormal hx haf1 α).fun_mul
              (af.differentiableAt_param_unitNormal hx haf1 β))
              (af.toMetricFamily.differentiableAt_param_christoffel hx haf 0 α β),
            deriv_fun_mul (af.differentiableAt_param_unitNormal hx haf1 α)
              (af.differentiableAt_param_unitNormal hx haf1 β)]
        unfold MetricFamily.deltaChristoffel paramDeriv
        ring
      simp_rw [hinner, Finset.sum_add_distrib]
      have hsym1 :
          ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
            deriv (fun lam => (af.atParam lam).unitNormal x α) 0 * (af.atParam 0).unitNormal x β *
              (af.toMetricFamily.atParam 0).christoffel 0 α β x =
          ∑ β : Fin (m + 1), deriv (fun lam => (af.atParam lam).unitNormal x β) 0 *
            (partialDeriv β (af.N 0) x / (af.N 0 x) ^ 2) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        have hsum := (af.atParam 0).sum_unitNormal_mul_christoffel_0 hx
          (af.toMetricFamily.atParam_isSmooth haf1 0) α
        simp only [atParam_N] at hsum
        rw [← hsum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [toMetricFamily_atParam, (af.atParam 0).toMetricField.christoffel_symm hx 0 α β]; ring
      have hsym2 :
          ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
            (af.atParam 0).unitNormal x α * deriv (fun lam => (af.atParam lam).unitNormal x β) 0 *
              (af.toMetricFamily.atParam 0).christoffel 0 α β x =
          ∑ β : Fin (m + 1), deriv (fun lam => (af.atParam lam).unitNormal x β) 0 *
            (partialDeriv β (af.N 0) x / (af.N 0 x) ^ 2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        have hsum := (af.atParam 0).sum_unitNormal_mul_christoffel_0 hx
          (af.toMetricFamily.atParam_isSmooth haf1 0) β
        simp only [atParam_N] at hsum
        rw [← hsum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by rw [toMetricFamily_atParam]; ring
      rw [hsym1, hsym2]; ring
    have hd_rhs :
        deriv (fun lam => ∑ β : Fin (m + 1), (af.atParam lam).unitNormal x β *
          (partialDeriv β (af.N lam) x / (af.N lam x) ^ 2)) 0 =
        (∑ β : Fin (m + 1), deriv (fun lam => (af.atParam lam).unitNormal x β) 0 *
          (partialDeriv β (af.N 0) x / (af.N 0 x) ^ 2)) +
        (∑ β : Fin (m + 1), (af.atParam 0).unitNormal x β *
          deriv (fun lam => partialDeriv β (af.N lam) x / (af.N lam x) ^ 2) 0) := by
      rw [deriv_fun_sum fun β _ => (af.differentiableAt_param_unitNormal hx haf1 β).fun_mul (hpdN_div_N2_d β),
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ =>
        deriv_fun_mul (af.differentiableAt_param_unitNormal hx haf1 β) (hpdN_div_N2_d β)
    have heq_deriv :
        deriv (fun lam => ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
          (af.atParam lam).unitNormal x α * (af.atParam lam).unitNormal x β *
            (af.toMetricFamily.atParam lam).christoffel 0 α β x) 0 =
        deriv (fun lam => ∑ β : Fin (m + 1), (af.atParam lam).unitNormal x β *
          (partialDeriv β (af.N lam) x / (af.N lam x) ^ 2)) 0 := by
      rw [hnn_eq]
    rw [hd_lhs, hd_rhs] at heq_deriv
    linarith
  -- Step 2d: Contracted Christoffel variation via Voss–Weyl:
  -- `∑ α, δΓ^α_{αβ} = δ(∂_β N / N) + δ(∂_β √|h| / √|h|)`.
  have hδΓ_tr : ∀ β : Fin (m + 1),
      (∑ α : Fin (m + 1), af.toMetricFamily.deltaChristoffel α α β x) =
        deriv (fun lam => partialDeriv β (af.N lam) x / af.N lam x) 0 +
        deriv (fun lam => partialDeriv β (af.sliceVolDensity lam) x / af.sliceVolDensity lam x) 0 := by
    intro β
    have hsum_eq :
        (∑ α : Fin (m + 1), af.toMetricFamily.deltaChristoffel α α β x) =
        deriv (fun lam => ∑ α : Fin (m + 1), (af.toMetricFamily.atParam lam).christoffel α β α x) 0 := by
      unfold MetricFamily.deltaChristoffel paramDeriv
      rw [← deriv_fun_sum fun α _ =>
        af.toMetricFamily.differentiableAt_param_christoffel hx haf α α β]
      congr 1; ext lam
      refine Finset.sum_congr rfl fun α _ => (af.atParam lam).toMetricField.christoffel_symm hx α α β
    have hvw :
        (fun lam => ∑ α : Fin (m + 1), (af.toMetricFamily.atParam lam).christoffel α β α x) =
        fun lam => partialDeriv β (af.N lam) x / af.N lam x +
          partialDeriv β (af.sliceVolDensity lam) x / af.sliceVolDensity lam x := by
      ext lam
      have hg1 := af.toMetricFamily.atParam_isSmooth haf1 lam
      rw [toMetricFamily_atParam, (af.atParam lam).toMetricField.sum_christoffel_eq_div_volDensity hx hg1 β]
      have hvol_eq : (af.atParam lam).toMetricField.volDensity x = af.N lam x * af.sliceVolDensity lam x :=
        (af.atParam lam).adm_volDensity hx
      have hpd_vol : partialDeriv β (af.atParam lam).toMetricField.volDensity x =
          partialDeriv β (af.N lam) x * af.sliceVolDensity lam x +
          af.N lam x * partialDeriv β (af.sliceVolDensity lam) x := by
        rw [partialDeriv_congr_on β af.isOpen_domain hx (fun y hy => (af.atParam lam).adm_volDensity hy)]
        have hN_x : DifferentiableAt ℝ (af.N lam) x := (af.atParam lam).differentiableAt_N hx le_rfl hg1
        have hrt_x : DifferentiableAt ℝ (af.sliceVolDensity lam) x := by
          have hcongr : af.sliceVolDensity lam =ᶠ[nhds x]
              fun y => (af.atParam lam).toMetricField.volDensity y * (af.N lam y)⁻¹ := by
            filter_upwards [af.isOpen_domain.mem_nhds hx] with y hy
            have h1 := (af.atParam lam).adm_volDensity hy
            have hN_y : af.N lam y ≠ 0 := (af.N_pos lam y hy).ne'
            change af.sliceVolDensity lam y = _
            rw [h1, atParam_N]; field_simp [hN_y]; rfl
          have hvol_d := (af.atParam lam).toMetricField.differentiableAt_volDensity hx le_rfl hg1
          have hinv_d : DifferentiableAt ℝ (fun y => (af.N lam y)⁻¹) x :=
            (((contDiffAt_id (𝕜 := ℝ) (n := (1 : WithTop ℕ∞))).inv
              (af.N_pos lam x hx).ne').differentiableAt one_ne_zero).comp x hN_x
          exact (hvol_d.fun_mul hinv_d).congr_of_eventuallyEq hcongr
        exact partialDeriv_mul β hN_x hrt_x
      rw [hpd_vol, hvol_eq]
      have hNl : af.N lam x ≠ 0 := (af.N_pos lam x hx).ne'
      have hrtl : af.sliceVolDensity lam x ≠ 0 :=
        (Real.sqrt_pos.mpr (abs_pos.mpr (af.h_det_ne_zero lam x hx))).ne'
      field_simp [hNl, hrtl]
    rw [hsum_eq, hvw, deriv_fun_add (hpdN_div_N_d β) (hpdrt_div_rt_d β)]
  -- Step 3: Cancel all `N`-derivative terms, leaving `+s ∑ k, (δN^k ∂_{k+1} N) / N³`.
  have hN_terms :
      s * ((∑ β : Fin (m + 1), (af.atParam 0).unitNormal x β *
            deriv (fun lam => partialDeriv β (af.N lam) x / (af.N lam x) ^ 2) 0) -
           (∑ β : Fin (m + 1), deriv (fun lam => (af.atParam lam).unitNormal x β) 0 *
            (partialDeriv β (af.N 0) x / (af.N 0 x) ^ 2))) -
      (s / af.N 0 x) * (∑ β : Fin (m + 1), (af.atParam 0).unitNormal x β *
        deriv (fun lam => partialDeriv β (af.N lam) x / af.N lam x) 0) =
      s * ∑ k : Fin m, af.deltaShift k x * partialDeriv k.succ (af.N 0) x / (af.N 0 x) ^ 3 := by
    have hdiff_ratio : ∀ β : Fin (m + 1),
        deriv (fun lam => partialDeriv β (af.N lam) x / (af.N lam x) ^ 2) 0 -
        (1 / af.N 0 x) * deriv (fun lam => partialDeriv β (af.N lam) x / af.N lam x) 0 =
        -(partialDeriv β (af.N 0) x * af.deltaN x / (af.N 0 x) ^ 3) := by
      intro β
      rw [deriv_div_real (hpdN_d β) (hN_d.fun_pow 2) (pow_ne_zero 2 hN0),
          deriv_div_real (hpdN_d β) hN_d hN0]
      have hpow : deriv (fun lam => (af.N lam x) ^ 2) 0 = 2 * af.N 0 x * af.deltaN x := by
        have h : deriv (fun lam => af.N lam x * af.N lam x) 0 =
            deriv (fun lam => af.N lam x) 0 * af.N 0 x + af.N 0 x * deriv (fun lam => af.N lam x) 0 :=
          deriv_fun_mul hN_d hN_d
        simp_rw [sq]
        rw [h]
        unfold deltaN paramDeriv
        ring
      rw [hpow]
      unfold deltaN paramDeriv
      field_simp [hN0]; ring
    have hcomb :
        s * ((∑ β : Fin (m + 1), (af.atParam 0).unitNormal x β *
              deriv (fun lam => partialDeriv β (af.N lam) x / (af.N lam x) ^ 2) 0) -
             (∑ β : Fin (m + 1), deriv (fun lam => (af.atParam lam).unitNormal x β) 0 *
              (partialDeriv β (af.N 0) x / (af.N 0 x) ^ 2))) -
        (s / af.N 0 x) * (∑ β : Fin (m + 1), (af.atParam 0).unitNormal x β *
          deriv (fun lam => partialDeriv β (af.N lam) x / af.N lam x) 0) =
        s * ∑ β : Fin (m + 1),
          ((af.atParam 0).unitNormal x β *
            (deriv (fun lam => partialDeriv β (af.N lam) x / (af.N lam x) ^ 2) 0 -
             (1 / af.N 0 x) * deriv (fun lam => partialDeriv β (af.N lam) x / af.N lam x) 0) -
           deriv (fun lam => (af.atParam lam).unitNormal x β) 0 *
            (partialDeriv β (af.N 0) x / (af.N 0 x) ^ 2)) := by
      have hpull :
          (s / af.N 0 x) * (∑ β : Fin (m + 1), (af.atParam 0).unitNormal x β *
            deriv (fun lam => partialDeriv β (af.N lam) x / af.N lam x) 0) =
          s * ∑ β : Fin (m + 1), (af.atParam 0).unitNormal x β *
            ((1 / af.N 0 x) * deriv (fun lam => partialDeriv β (af.N lam) x / af.N lam x) 0) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by ring
      rw [hpull, ← mul_sub]
      congr 1
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hcomb]
    congr 1
    simp_rw [hdiff_ratio]
    rw [Fin.sum_univ_succ, ADMMetric.unitNormal_zero, atParam_N, hδn0]
    have h0_cancel :
        (1 / af.N 0 x) * -(partialDeriv 0 (af.N 0) x * af.deltaN x / (af.N 0 x) ^ 3) -
        (-af.deltaN x / (af.N 0 x) ^ 2) * (partialDeriv 0 (af.N 0) x / (af.N 0 x) ^ 2) = 0 := by
      field_simp [hN0]; ring
    rw [h0_cancel, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ADMMetric.unitNormal_succ, atParam_N, atParam_shift, hδni k]
    field_simp [hN0]; ring
  -- Step 4: Differentiate `meanCurv_eq_normal_div_sliceVolDensity` to evaluate
  -- `∑ β, n^β δ(∂_β √|h| / √|h|)`.
  have hrt_terms :
      (∑ β : Fin (m + 1), (af.atParam 0).unitNormal x β *
        deriv (fun lam => partialDeriv β (af.sliceVolDensity lam) x / af.sliceVolDensity lam x) 0) =
      af.deltaMeanCurv x + (af.deltaN x / af.N 0 x) * (af.atParam 0).meanCurv x +
      (1 / af.N 0 x) * ∑ k : Fin m, partialDeriv k.succ (af.deltaShift k) x +
      (1 / af.N 0 x) * ∑ k : Fin m, af.deltaShift k x *
        (partialDeriv k.succ (af.sliceVolDensity 0) x / af.sliceVolDensity 0 x) := by
    have hpd_shift_d : ∀ k : Fin m,
        DifferentiableAt ℝ (fun lam => partialDeriv k.succ (fun y => af.shift lam y k) x) 0 := fun k =>
      differentiableAt_param_of_joint_contDiffOn
        (f := fun lam y => partialDeriv k.succ (fun z => af.shift lam z k) y) af.isOpen_domain hx
        (contDiffOn_joint_partialDeriv (f := fun lam y => af.shift lam y k) af.isOpen_domain (k := 1)
          (h11.symm ▸ af.contDiffOn_joint_shift haf k) k.succ)
    have hsum_eq :
        (fun lam => ∑ β : Fin (m + 1), (af.atParam lam).unitNormal x β *
          (partialDeriv β (af.sliceVolDensity lam) x / af.sliceVolDensity lam x)) =
        fun lam => (af.atParam lam).meanCurv x +
          (1 / af.N lam x) * ∑ k : Fin m, partialDeriv k.succ (fun y => af.shift lam y k) x := by
      ext lam
      have h : (af.atParam lam).meanCurv x =
          (∑ β : Fin (m + 1), (af.atParam lam).unitNormal x β *
            (partialDeriv β (af.sliceVolDensity lam) x / af.sliceVolDensity lam x)) -
          (1 / af.N lam x) * ∑ k : Fin m, partialDeriv k.succ (fun y => af.shift lam y k) x :=
        (af.atParam lam).meanCurv_eq_normal_div_sliceVolDensity hx
          (af.toMetricFamily.atParam_isSmooth haf1 lam)
      linarith
    have hd_lhs :
        deriv (fun lam => ∑ β : Fin (m + 1), (af.atParam lam).unitNormal x β *
          (partialDeriv β (af.sliceVolDensity lam) x / af.sliceVolDensity lam x)) 0 =
        (∑ β : Fin (m + 1), deriv (fun lam => (af.atParam lam).unitNormal x β) 0 *
          (partialDeriv β (af.sliceVolDensity 0) x / af.sliceVolDensity 0 x)) +
        (∑ β : Fin (m + 1), (af.atParam 0).unitNormal x β *
          deriv (fun lam => partialDeriv β (af.sliceVolDensity lam) x / af.sliceVolDensity lam x) 0) := by
      rw [deriv_fun_sum fun β _ =>
            (af.differentiableAt_param_unitNormal hx haf1 β).fun_mul (hpdrt_div_rt_d β),
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ =>
        deriv_fun_mul (af.differentiableAt_param_unitNormal hx haf1 β) (hpdrt_div_rt_d β)
    have hdiv_shift_d : DifferentiableAt ℝ
        (fun lam => (1 / af.N lam x) * ∑ k : Fin m, partialDeriv k.succ (fun y => af.shift lam y k) x) 0 := by
      have hinvN : DifferentiableAt ℝ (fun lam => 1 / af.N lam x) 0 := by
        simpa [one_div] using differentiableAt_inv_real hN_d hN0
      exact hinvN.fun_mul (DifferentiableAt.fun_sum fun k _ => hpd_shift_d k)
    have hd_rhs :
        deriv (fun lam => (af.atParam lam).meanCurv x +
          (1 / af.N lam x) * ∑ k : Fin m, partialDeriv k.succ (fun y => af.shift lam y k) x) 0 =
        af.deltaMeanCurv x -
        (af.deltaN x / (af.N 0 x) ^ 2) * (∑ k : Fin m, partialDeriv k.succ (fun y => af.shift 0 y k) x) +
        (1 / af.N 0 x) * ∑ k : Fin m, partialDeriv k.succ (af.deltaShift k) x := by
      rw [deriv_fun_add (af.differentiableAt_param_meanCurv hx haf) hdiv_shift_d]
      have hinvN : DifferentiableAt ℝ (fun lam => 1 / af.N lam x) 0 := by
        simpa [one_div] using differentiableAt_inv_real hN_d hN0
      rw [deriv_fun_mul hinvN (DifferentiableAt.fun_sum fun k _ => hpd_shift_d k)]
      have hderiv_invN : deriv (fun lam => 1 / af.N lam x) 0 = -af.deltaN x / (af.N 0 x) ^ 2 := hδn0
      have hderiv_sum :
          deriv (fun lam => ∑ k : Fin m, partialDeriv k.succ (fun y => af.shift lam y k) x) 0 =
          ∑ k : Fin m, partialDeriv k.succ (af.deltaShift k) x := by
        rw [deriv_fun_sum fun k _ => hpd_shift_d k]
        refine Finset.sum_congr rfl fun k _ =>
          deriv_partialDeriv_eq_partialDeriv_deriv (f := fun lam y => af.shift lam y k)
            af.isOpen_domain hx (af.contDiffOn_joint_shift haf k) k.succ
      rw [hderiv_invN, hderiv_sum]
      unfold deltaMeanCurv paramDeriv
      ring
    have heq_deriv :
        deriv (fun lam => ∑ β : Fin (m + 1), (af.atParam lam).unitNormal x β *
          (partialDeriv β (af.sliceVolDensity lam) x / af.sliceVolDensity lam x)) 0 =
        deriv (fun lam => (af.atParam lam).meanCurv x +
          (1 / af.N lam x) * ∑ k : Fin m, partialDeriv k.succ (fun y => af.shift lam y k) x) 0 := by
      rw [hsum_eq]
    rw [hd_lhs, hd_rhs] at heq_deriv
    -- Simplify `∑ β, (δn^β) (∂_β √|h| / √|h|)` using `hδn0`, `hδni`, and `meanCurv_eq_normal_div_sliceVolDensity`.
    have hδn_rt :
        (∑ β : Fin (m + 1), deriv (fun lam => (af.atParam lam).unitNormal x β) 0 *
          (partialDeriv β (af.sliceVolDensity 0) x / af.sliceVolDensity 0 x)) =
        -(af.deltaN x / af.N 0 x) *
          ((af.atParam 0).meanCurv x +
            (1 / af.N 0 x) * ∑ k : Fin m, partialDeriv k.succ (fun y => af.shift 0 y k) x) -
        (1 / af.N 0 x) * ∑ k : Fin m, af.deltaShift k x *
          (partialDeriv k.succ (af.sliceVolDensity 0) x / af.sliceVolDensity 0 x) := by
      have hnr :
          (∑ β : Fin (m + 1), (af.atParam 0).unitNormal x β *
            (partialDeriv β (af.sliceVolDensity 0) x / af.sliceVolDensity 0 x)) =
          (af.atParam 0).meanCurv x +
            (1 / af.N 0 x) * ∑ k : Fin m, partialDeriv k.succ (fun y => af.shift 0 y k) x :=
        congrFun hsum_eq 0
      rw [← hnr, Fin.sum_univ_succ, Fin.sum_univ_succ, hδn0, ADMMetric.unitNormal_zero, atParam_N]
      simp_rw [hδni, ADMMetric.unitNormal_succ, atParam_N, atParam_shift, add_mul,
        Finset.sum_add_distrib]
      have h1 :
          ∑ k : Fin m, (-af.deltaShift k x / af.N 0 x) *
            (partialDeriv k.succ (af.sliceVolDensity 0) x / af.sliceVolDensity 0 x) =
          -(1 / af.N 0 x) * ∑ k : Fin m, af.deltaShift k x *
            (partialDeriv k.succ (af.sliceVolDensity 0) x / af.sliceVolDensity 0 x) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      have h2 :
          ∑ k : Fin m, (af.shift 0 x k * af.deltaN x / (af.N 0 x) ^ 2) *
            (partialDeriv k.succ (af.sliceVolDensity 0) x / af.sliceVolDensity 0 x) =
          -(af.deltaN x / af.N 0 x) * ∑ k : Fin m, (-af.shift 0 x k / af.N 0 x) *
            (partialDeriv k.succ (af.sliceVolDensity 0) x / af.sliceVolDensity 0 x) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, h2]
      field_simp [hN0]; ring
    rw [hδn_rt] at heq_deriv
    have hcancel_div :
        (af.deltaN x / af.N 0 x) * ((1 / af.N 0 x) * ∑ k : Fin m, partialDeriv k.succ (fun y => af.shift 0 y k) x) =
        (af.deltaN x / (af.N 0 x) ^ 2) * ∑ k : Fin m, partialDeriv k.succ (fun y => af.shift 0 y k) x := by
      field_simp [hN0]
    linarith [heq_deriv, hcancel_div]
  -- Step 5: Compute the spatial divergence `∑ k, ∂_{k+1} (admShiftFlux k) x`.
  have hflux_div :
      (∑ k : Fin m, partialDeriv k.succ (af.admShiftFlux k) x) =
      -s * (af.sliceVolDensity 0 x / af.N 0 x) *
          (∑ k : Fin m, partialDeriv k.succ (af.deltaShift k) x) -
      s * (1 / af.N 0 x) *
          (∑ k : Fin m, af.deltaShift k x * partialDeriv k.succ (af.sliceVolDensity 0) x) +
      s * (af.sliceVolDensity 0 x / (af.N 0 x) ^ 2) *
          (∑ k : Fin m, af.deltaShift k x * partialDeriv k.succ (af.N 0) x) := by
    have hg0_1 := af.toMetricFamily.atParam_isSmooth haf1 0
    have hN_x : DifferentiableAt ℝ (af.N 0) x := (af.atParam 0).differentiableAt_N hx le_rfl hg0_1
    have hinvN_x : DifferentiableAt ℝ (fun y => (af.N 0 y)⁻¹) x :=
      (((contDiffAt_id (𝕜 := ℝ) (n := (1 : WithTop ℕ∞))).inv hN0).differentiableAt one_ne_zero).comp x hN_x
    have hrt_x : DifferentiableAt ℝ (af.sliceVolDensity 0) x :=
      differentiableAt_of_contDiffOn af.isOpen_domain hx le_rfl
        ((af.contDiffOn_joint_sliceVolDensity haf1).comp
          (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨Set.mem_univ 0, hy⟩))
    have hδshift_x : ∀ k : Fin m, DifferentiableAt ℝ (af.deltaShift k) x := fun k =>
      differentiableAt_of_contDiffOn af.isOpen_domain hx le_rfl
        (contDiffOn_paramDeriv af.isOpen_domain (k := 1) (h11.symm ▸ af.contDiffOn_joint_shift haf k))
    have hpd_invN : ∀ k : Fin m,
        partialDeriv k.succ (fun y => (af.N 0 y)⁻¹) x =
          -partialDeriv k.succ (af.N 0) x / (af.N 0 x) ^ 2 := fun k => by
      have h1 : partialDeriv k.succ (fun y => af.N 0 y * (af.N 0 y)⁻¹) x = 0 := by
        rw [partialDeriv_congr_on k.succ af.isOpen_domain hx
              (fun y hy => mul_inv_cancel₀ (af.N_pos 0 y hy).ne'), partialDeriv_const]
      rw [partialDeriv_mul k.succ hN_x hinvN_x] at h1
      field_simp [hN0] at h1 ⊢; linarith
    have hterm : ∀ k : Fin m,
        partialDeriv k.succ (af.admShiftFlux k) x =
          -s * (af.sliceVolDensity 0 x / af.N 0 x) * partialDeriv k.succ (af.deltaShift k) x -
          s * (1 / af.N 0 x) * (af.deltaShift k x * partialDeriv k.succ (af.sliceVolDensity 0) x) +
          s * (af.sliceVolDensity 0 x / (af.N 0 x) ^ 2) *
            (af.deltaShift k x * partialDeriv k.succ (af.N 0) x) := by
      intro k
      have heq : af.admShiftFlux k =
          fun y => (-s) * ((af.sliceVolDensity 0 y * af.deltaShift k y) * (af.N 0 y)⁻¹) := by
        ext y; unfold admShiftFlux; ring
      rw [heq, partialDeriv_const_mul k.succ (-s) ((hrt_x.fun_mul (hδshift_x k)).fun_mul hinvN_x),
          partialDeriv_mul k.succ (hrt_x.fun_mul (hδshift_x k)) hinvN_x,
          partialDeriv_mul k.succ hrt_x (hδshift_x k), hpd_invN k]
      field_simp [hN0]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  -- Step 6: Express `δK` via `K^{ij} δh_{ij}` and `h^{ij} δK_{ij}`, and assemble!
  have hδK :
      af.deltaMeanCurv x =
        -(∑ i : Fin m, ∑ j : Fin m, af.extCurvUpper i j x * af.deltaH i j x) +
        (∑ i : Fin m, ∑ j : Fin m, (af.atParam 0).hInv x i j * af.deltaExtCurv i j x) := by
    have h1 :
        af.deltaMeanCurv x =
          (∑ i : Fin m, ∑ j : Fin m, af.deltaHInv i j x * (af.atParam 0).extCurv j i x) +
          (∑ i : Fin m, ∑ j : Fin m, (af.atParam 0).hInv x i j * af.deltaExtCurv j i x) := by
      unfold deltaMeanCurv paramDeriv ADMMetric.meanCurv ADMMetric.extCurvMixed
      rw [deriv_fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
        (af.differentiableAt_param_hInv hx haf1 i j).fun_mul (af.differentiableAt_param_extCurv hx haf j i),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [deriv_fun_sum fun j _ =>
        (af.differentiableAt_param_hInv hx haf1 i j).fun_mul (af.differentiableAt_param_extCurv hx haf j i),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ =>
        deriv_fun_mul (af.differentiableAt_param_hInv hx haf1 i j)
          (af.differentiableAt_param_extCurv hx haf j i)
    have h2 :
        (∑ i : Fin m, ∑ j : Fin m, af.deltaHInv i j x * (af.atParam 0).extCurv j i x) =
        -(∑ k : Fin m, ∑ l : Fin m, af.extCurvUpper k l x * af.deltaH k l x) := by
      simp_rw [af.deltaHInv_eq hx haf1, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
      congr 1
      unfold extCurvUpper
      calc
        ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
            (af.atParam 0).hInv x i k * (af.atParam 0).hInv x j l * af.deltaH k l x *
              (af.atParam 0).extCurv j i x
          = ∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin m, ∑ l : Fin m,
            (af.atParam 0).hInv x i k * (af.atParam 0).hInv x j l * af.deltaH k l x *
              (af.atParam 0).extCurv j i x := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
            (af.atParam 0).hInv x i k * (af.atParam 0).hInv x j l * af.deltaH k l x *
              (af.atParam 0).extCurv j i x := Finset.sum_comm
        _ = ∑ k : Fin m, ∑ i : Fin m, ∑ l : Fin m, ∑ j : Fin m,
            (af.atParam 0).hInv x i k * (af.atParam 0).hInv x j l * af.deltaH k l x *
              (af.atParam 0).extCurv j i x :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : Fin m, ∑ l : Fin m, ∑ i : Fin m, ∑ j : Fin m,
            (af.atParam 0).hInv x i k * (af.atParam 0).hInv x j l * af.deltaH k l x *
              (af.atParam 0).extCurv j i x := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : Fin m, ∑ l : Fin m,
            (∑ a : Fin m, ∑ b : Fin m,
              (af.atParam 0).hInv x k a * (af.atParam 0).hInv x l b *
                (af.atParam 0).extCurv a b x) * af.deltaH k l x := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [(af.atParam 0).hInv_symm_apply hx a k, (af.atParam 0).hInv_symm_apply hx b l,
              (af.atParam 0).extCurv_symm hx b a]; ring
    have h3 :
        (∑ i : Fin m, ∑ j : Fin m, (af.atParam 0).hInv x i j * af.deltaExtCurv j i x) =
        ∑ i : Fin m, ∑ j : Fin m, (af.atParam 0).hInv x i j * af.deltaExtCurv i j x := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hsym : af.deltaExtCurv j i x = af.deltaExtCurv i j x := by
        unfold deltaExtCurv paramDeriv
        have heq : (fun lam => (af.atParam lam).extCurv j i x) =
            fun lam => (af.atParam lam).extCurv i j x := by
          ext lam; exact (af.atParam lam).extCurv_symm hx j i
        rw [heq]
      rw [hsym]
    rw [h1, h2, h3]
  have hδvK :
      deriv (fun lam => af.sliceVolDensity lam x * (af.atParam lam).meanCurv x) 0 =
        af.deltaSliceVolDensity x * (af.atParam 0).meanCurv x +
        af.sliceVolDensity 0 x * af.deltaMeanCurv x :=
    deriv_fun_mul hrt_d (af.differentiableAt_param_meanCurv hx haf)
  have hπ :
      (∑ i : Fin m, ∑ j : Fin m, af.canonicalMomentum i j x * af.deltaH i j x) =
        af.sliceVolDensity 0 x * (∑ i : Fin m, ∑ j : Fin m, af.extCurvUpper i j x * af.deltaH i j x) -
        2 * (af.atParam 0).meanCurv x * af.deltaSliceVolDensity x := by
    unfold canonicalMomentum
    rw [af.deltaSliceVolDensity_eq hx haf1]
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    have hA : (∑ i : Fin m, ∑ j : Fin m, af.sliceVolDensity 0 x * af.extCurvUpper i j x * af.deltaH i j x) =
        af.sliceVolDensity 0 x * ∑ i : Fin m, ∑ j : Fin m, af.extCurvUpper i j x * af.deltaH i j x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hB : (∑ i : Fin m, ∑ j : Fin m,
        af.sliceVolDensity 0 x * ((af.atParam 0).meanCurv x * (af.atParam 0).hInv x i j) * af.deltaH i j x) =
        af.sliceVolDensity 0 x * (af.atParam 0).meanCurv x *
          ∑ i : Fin m, ∑ j : Fin m, (af.atParam 0).hInv x i j * af.deltaH i j x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hA, hB]; ring
  -- Combine all pieces in `w^0`!
  have hw0_total :
      af.toMetricFamily.palatiniVec 0 x =
        -(s / af.N 0 x) *
          ((∑ i : Fin m, ∑ j : Fin m, (af.atParam 0).hInv x i j * af.deltaExtCurv i j x) +
            af.deltaMeanCurv x) +
        (s / (af.N 0 x) ^ 3) * (∑ k : Fin m, af.deltaShift k x * partialDeriv k.succ (af.N 0) x) -
        (s / (af.N 0 x) ^ 2) * (∑ k : Fin m, partialDeriv k.succ (af.deltaShift k) x) -
        (s / ((af.N 0 x) ^ 2 * af.sliceVolDensity 0 x)) *
          (∑ k : Fin m, af.deltaShift k x * partialDeriv k.succ (af.sliceVolDensity 0) x) := by
    rw [hw0_split, hpart_spatial, hpart_nn]
    simp_rw [hδΓ_tr, mul_add, Finset.sum_add_distrib]
    have hN_pull :
        ∑ k : Fin m, af.deltaShift k x * partialDeriv k.succ (af.N 0) x / (af.N 0 x) ^ 3 =
        (1 / (af.N 0 x) ^ 3) * ∑ k : Fin m, af.deltaShift k x * partialDeriv k.succ (af.N 0) x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have hrt_pull :
        ∑ k : Fin m, af.deltaShift k x * (partialDeriv k.succ (af.sliceVolDensity 0) x / af.sliceVolDensity 0 x) =
        (1 / af.sliceVolDensity 0 x) *
          ∑ k : Fin m, af.deltaShift k x * partialDeriv k.succ (af.sliceVolDensity 0) x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hN_pull] at hN_terms
    rw [hrt_terms, hrt_pull]
    linear_combination hN_terms +
      (by field_simp [hN0, hrt0_ne]; ring :
        -(s / af.N 0 x) * (∑ i : Fin m, ∑ j : Fin m, (af.atParam 0).hInv x i j * af.deltaExtCurv i j x) +
          s / (af.N 0 x) ^ 2 * (af.atParam 0).meanCurv x * af.deltaN x +
          s * (1 / (af.N 0 x) ^ 3 * ∑ k : Fin m, af.deltaShift k x * partialDeriv k.succ (af.N 0) x) -
          s / af.N 0 x *
            (af.deltaMeanCurv x + af.deltaN x / af.N 0 x * (af.atParam 0).meanCurv x +
              1 / af.N 0 x * ∑ k : Fin m, partialDeriv k.succ (af.deltaShift k) x +
              1 / af.N 0 x *
                (1 / af.sliceVolDensity 0 x *
                  ∑ k : Fin m, af.deltaShift k x * partialDeriv k.succ (af.sliceVolDensity 0) x)) -
        (-(s / af.N 0 x) *
            ((∑ i : Fin m, ∑ j : Fin m, (af.atParam 0).hInv x i j * af.deltaExtCurv i j x) +
              af.deltaMeanCurv x) +
          s / (af.N 0 x) ^ 3 * ∑ k : Fin m, af.deltaShift k x * partialDeriv k.succ (af.N 0) x -
          s / (af.N 0 x) ^ 2 * ∑ k : Fin m, partialDeriv k.succ (af.deltaShift k) x -
          s / ((af.N 0 x) ^ 2 * af.sliceVolDensity 0 x) *
            ∑ k : Fin m, af.deltaShift k x * partialDeriv k.succ (af.sliceVolDensity 0) x) = 0)
  have hvol : (af.atParam 0).toMetricField.volDensity x = af.N 0 x * af.sliceVolDensity 0 x :=
    (af.atParam 0).adm_volDensity hx
  rw [hvol, hw0_total, hδvK, hπ, hflux_div, hδK]
  field_simp [hN0, hrt0_ne]
  ring

/-- Lorentzian (`s = -1`) specialization of `adm_palatiniFace_eq`:
`√|det g| w^0 = 2 δ(√|det h| K) + ∑_{i,j} π^{ij} δh_{ij} + ∑_i ∂_{i+1} (admShiftFlux^i)`. -/
theorem adm_palatiniFace_lorentzian (af : ADMFamily m (-1))
    {x : Fin (m + 1) → ℝ} (hx : x ∈ af.domain) (haf : af.toMetricFamily.IsSmooth 2) :
    (af.atParam 0).toMetricField.volDensity x * af.toMetricFamily.palatiniVec 0 x =
      2 * deriv (fun lam => af.sliceVolDensity lam x * (af.atParam lam).meanCurv x) 0 +
      (∑ i : Fin m, ∑ j : Fin m, af.canonicalMomentum i j x * af.deltaH i j x) +
      ∑ k : Fin m, partialDeriv k.succ (af.admShiftFlux k) x := by
  rw [af.adm_palatiniFace_eq hx haf]; ring

/-! ### GHY cancellation with arbitrary non-zero shift -/

/-- **Gibbons–Hawking–York cancellation with arbitrary non-zero shift** (general `s² = 1`):
adding the GHY term `2 s √|det h| K` cancels `δ(√|det h| K)` identically, leaving only
`-s ∑ π^{ij} δh_{ij} + ∑_k ∂_{k+1} (admShiftFlux^k)`. -/
theorem eh_add_ghy_faceVariation {x : Fin (m + 1) → ℝ} (hx : x ∈ af.domain)
    (haf : af.toMetricFamily.IsSmooth 2) :
    (af.atParam 0).toMetricField.volDensity x * af.toMetricFamily.palatiniVec 0 x +
      deriv (fun lam => af.ghyDensity lam x) 0 =
      -s * (∑ i : Fin m, ∑ j : Fin m, af.canonicalMomentum i j x * af.deltaH i j x) +
      ∑ k : Fin m, partialDeriv k.succ (af.admShiftFlux k) x := by
  have haf1 : af.toMetricFamily.IsSmooth 1 := fun a b => (haf a b).of_le (by norm_num)
  have hghy :
      deriv (fun lam => af.ghyDensity lam x) 0 =
        2 * s * deriv (fun lam => af.sliceVolDensity lam x * (af.atParam lam).meanCurv x) 0 := by
    have heq : (fun lam => af.ghyDensity lam x) =
        fun lam => (2 * s) * (af.sliceVolDensity lam x * (af.atParam lam).meanCurv x) := by
      ext lam; unfold ghyDensity sliceVolDensity; ring
    rw [heq, deriv_const_mul (2 * s) ((af.differentiableAt_param_sliceVolDensity hx haf1).fun_mul
      (af.differentiableAt_param_meanCurv hx haf))]
  rw [af.adm_palatiniFace_eq hx haf, hghy]; ring

/-- Lorentzian (`s = -1`) GHY cancellation with arbitrary non-zero shift:
`√|det g| w^0 + δ(-2 √|det h| K) = ∑_{i,j} π^{ij} δh_{ij} + ∑_k ∂_{k+1} (admShiftFlux^k)`. -/
theorem eh_add_ghy_faceVariation_lorentzian (af : ADMFamily m (-1))
    {x : Fin (m + 1) → ℝ} (hx : x ∈ af.domain) (haf : af.toMetricFamily.IsSmooth 2) :
    (af.atParam 0).toMetricField.volDensity x * af.toMetricFamily.palatiniVec 0 x +
      deriv (fun lam => -2 * af.sliceVolDensity lam x * (af.atParam lam).meanCurv x) 0 =
      (∑ i : Fin m, ∑ j : Fin m, af.canonicalMomentum i j x * af.deltaH i j x) +
      ∑ k : Fin m, partialDeriv k.succ (af.admShiftFlux k) x := by
  have h := af.eh_add_ghy_faceVariation hx haf
  have hghy : (fun lam => af.ghyDensity lam x) =
      fun lam => -2 * af.sliceVolDensity lam x * (af.atParam lam).meanCurv x := by
    ext lam; unfold ghyDensity sliceVolDensity; ring
  rw [hghy] at h
  linarith

/-- When the shift is held fixed (`δN^i = 0` on `domain`), the spatial divergence vanishes and
`EH + GHY` reduces to the pure Dirichlet face variation `-s ∑_{i,j} π^{ij} δh_{ij}` even for
arbitrary non-zero background shift `N^i(0, x) ≠ 0`. -/
theorem eh_add_ghy_faceVariation_fixedShift {x : Fin (m + 1) → ℝ} (hx : x ∈ af.domain)
    (haf : af.toMetricFamily.IsSmooth 2)
    (hfixed : ∀ k : Fin m, ∀ y ∈ af.domain, af.deltaShift k y = 0) :
    (af.atParam 0).toMetricField.volDensity x * af.toMetricFamily.palatiniVec 0 x +
      deriv (fun lam => af.ghyDensity lam x) 0 =
      -s * ∑ i : Fin m, ∑ j : Fin m, af.canonicalMomentum i j x * af.deltaH i j x := by
  rw [af.eh_add_ghy_faceVariation hx haf]
  have hzero : ∑ k : Fin m, partialDeriv k.succ (af.admShiftFlux k) x = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [partialDeriv_congr_on k.succ af.isOpen_domain hx (fun y hy =>
      show af.admShiftFlux k y = 0 by unfold admShiftFlux; rw [hfixed k y hy]; ring),
      partialDeriv_const]
  rw [hzero, add_zero]

/-! ### York conformal–volume split and 4D `EH + (1/3) GHY` cancellation with arbitrary shift -/

/-- Trace-freeness of `σ^{ij}`: `∑_{i,j} h_{ij} σ^{ij} = 0` when `m ≠ 0`. -/
theorem traceFreeExtCurv_trace_zero {x : Fin (m + 1) → ℝ} (hx : x ∈ af.domain) (hm : m ≠ 0) :
    ∑ i : Fin m, ∑ j : Fin m, af.h 0 x i j * af.traceFreeExtCurv i j x = 0 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  unfold traceFreeExtCurv
  simp only [mul_sub, Finset.sum_sub_distrib]
  have h1 :
      (∑ i : Fin m, ∑ j : Fin m, af.h 0 x i j * af.extCurvUpper i j x) =
      (af.atParam 0).meanCurv x := by
    unfold extCurvUpper ADMMetric.meanCurv ADMMetric.extCurvMixed
    calc
      ∑ i : Fin m, ∑ j : Fin m, af.h 0 x i j *
          ∑ a : Fin m, ∑ b : Fin m,
            (af.atParam 0).hInv x i a * (af.atParam 0).hInv x j b * (af.atParam 0).extCurv a b x
        = ∑ j : Fin m, ∑ a : Fin m, ∑ b : Fin m,
            (∑ i : Fin m, af.h 0 x j i * (af.atParam 0).hInv x i a) *
              ((af.atParam 0).hInv x j b * (af.atParam 0).extCurv a b x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsym : af.h 0 x i j = af.h 0 x j i := (af.atParam 0).h_symm_apply hx i j
          rw [hsym]; ring
      _ = ∑ j : Fin m, ∑ a : Fin m, ∑ b : Fin m,
            (if j = a then (1 : ℝ) else 0) *
              ((af.atParam 0).hInv x j b * (af.atParam 0).extCurv a b x) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun b _ => by
              have hinv : ∑ i : Fin m, af.h 0 x j i * (af.atParam 0).hInv x i a =
                  if j = a then 1 else 0 := (af.atParam 0).sum_h_mul_hInv hx j a
              rw [hinv]
      _ = ∑ j : Fin m, ∑ b : Fin m, (af.atParam 0).hInv x j b * (af.atParam 0).extCurv b j x := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [(af.atParam 0).extCurv_symm hx j b]
  have h2 :
      (∑ i : Fin m, ∑ j : Fin m,
        af.h 0 x i j * ((1 / (m : ℝ)) * (af.atParam 0).meanCurv x * (af.atParam 0).hInv x i j)) =
      (af.atParam 0).meanCurv x := by
    have htr : ∑ i : Fin m, ∑ j : Fin m, af.h 0 x i j * (af.atParam 0).hInv x j i = (m : ℝ) := by
      have : ∀ i : Fin m, ∑ j : Fin m, af.h 0 x i j * (af.atParam 0).hInv x j i = 1 := fun i => by
        have h := (af.atParam 0).sum_h_mul_hInv hx i i
        simpa [atParam] using h
      simp [this]
    calc
      ∑ i : Fin m, ∑ j : Fin m,
          af.h 0 x i j * ((1 / (m : ℝ)) * (af.atParam 0).meanCurv x * (af.atParam 0).hInv x i j)
        = (1 / (m : ℝ)) * (af.atParam 0).meanCurv x *
            ∑ i : Fin m, ∑ j : Fin m, af.h 0 x i j * (af.atParam 0).hInv x j i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by
            rw [(af.atParam 0).hInv_symm_apply hx i j]; ring
      _ = (1 / (m : ℝ)) * (af.atParam 0).meanCurv x * (m : ℝ) := by rw [htr]
      _ = (af.atParam 0).meanCurv x := by field_simp [hmR]
  rw [h1, h2, sub_self]

/-- Contraction of `σ^{ij}` with `δh_{ij}` equals its contraction with `δ_conf h_{ij}`. -/
theorem sum_traceFreeExtCurv_mul_deltaHConf {x : Fin (m + 1) → ℝ} (hx : x ∈ af.domain) (hm : m ≠ 0) :
    (∑ i : Fin m, ∑ j : Fin m, af.traceFreeExtCurv i j x * af.deltaHConf i j x) =
      ∑ i : Fin m, ∑ j : Fin m, af.traceFreeExtCurv i j x * af.deltaH i j x := by
  unfold deltaHConf
  simp only [mul_sub, Finset.sum_sub_distrib]
  have hzero :
      (∑ i : Fin m, ∑ j : Fin m,
        af.traceFreeExtCurv i j x *
          ((1 / (m : ℝ)) * af.h 0 x i j *
            ∑ k : Fin m, ∑ l : Fin m, (af.atParam 0).hInv x k l * af.deltaH k l x)) = 0 := by
    have hfactor :
        (∑ i : Fin m, ∑ j : Fin m,
          af.traceFreeExtCurv i j x *
            ((1 / (m : ℝ)) * af.h 0 x i j *
              ∑ k : Fin m, ∑ l : Fin m, (af.atParam 0).hInv x k l * af.deltaH k l x)) =
        ((1 / (m : ℝ)) * ∑ k : Fin m, ∑ l : Fin m, (af.atParam 0).hInv x k l * af.deltaH k l x) *
          (∑ i : Fin m, ∑ j : Fin m, af.h 0 x i j * af.traceFreeExtCurv i j x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfactor, af.traceFreeExtCurv_trace_zero hx hm, mul_zero]
  rw [hzero, sub_zero]

/-- **ADM York conformal–volume split** in general slice dimension `m ≠ 0` (arbitrary shift):
`∑_{i,j} π^{ij} δh_{ij} = √|det h| ∑_{i,j} σ^{ij} δ_conf h_{ij} - (2 (m - 1) / m) K δ√|det h|`. -/
theorem york_split {x : Fin (m + 1) → ℝ} (hx : x ∈ af.domain)
    (haf : af.toMetricFamily.IsSmooth 1) (hm : m ≠ 0) :
    (∑ i : Fin m, ∑ j : Fin m, af.canonicalMomentum i j x * af.deltaH i j x) =
      af.sliceVolDensity 0 x *
        (∑ i : Fin m, ∑ j : Fin m, af.traceFreeExtCurv i j x * af.deltaHConf i j x) -
      (2 * ((m : ℝ) - 1) / (m : ℝ)) * (af.atParam 0).meanCurv x * af.deltaSliceVolDensity x := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [af.sum_traceFreeExtCurv_mul_deltaHConf hx hm, af.deltaSliceVolDensity_eq hx haf]
  unfold canonicalMomentum traceFreeExtCurv
  have hexp : ∀ i j : Fin m,
      af.sliceVolDensity 0 x *
          (af.extCurvUpper i j x - (af.atParam 0).meanCurv x * (af.atParam 0).hInv x i j) *
          af.deltaH i j x =
        af.sliceVolDensity 0 x *
          ((af.extCurvUpper i j x -
            (1 / (m : ℝ)) * (af.atParam 0).meanCurv x * (af.atParam 0).hInv x i j) *
            af.deltaH i j x) -
        (((m : ℝ) - 1) / (m : ℝ)) * (af.atParam 0).meanCurv x * af.sliceVolDensity 0 x *
          ((af.atParam 0).hInv x i j * af.deltaH i j x) := by
    intro i j; field_simp [hmR]; ring
  simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- **4D ADM York split** (`m = 3`, ambient dimension `4`, arbitrary shift):
`∑_{i,j} π^{ij} δh_{ij} = √|det h| ∑_{i,j} σ^{ij} δ_conf h_{ij} - (4 / 3) K δ√|det h|`. -/
theorem york_split_4d (af : ADMFamily 3 s) {x : Fin 4 → ℝ} (hx : x ∈ af.domain)
    (haf : af.toMetricFamily.IsSmooth 1) :
    (∑ i : Fin 3, ∑ j : Fin 3, af.canonicalMomentum i j x * af.deltaH i j x) =
      af.sliceVolDensity 0 x *
        (∑ i : Fin 3, ∑ j : Fin 3, af.traceFreeExtCurv i j x * af.deltaHConf i j x) -
      (4 / 3 : ℝ) * (af.atParam 0).meanCurv x * af.deltaSliceVolDensity x := by
  have h := af.york_split hx haf (by decide : (3 : ℕ) ≠ 0)
  norm_num at h
  exact h

/-- **One-parameter family EH + `g_wt` · GHY face variation with arbitrary shift**:
`√|det g| w^0 + g_wt δ(2 s √|det h| K) =
  -s (2 (1 - g_wt) √|det h| δK + 2 (1/m - g_wt) K δ√|det h| + √|det h| ∑ σ^{ij} δ_conf h_{ij})
  + ∑_k ∂_{k+1} (admShiftFlux^k)`. -/
theorem eh_add_weightedGHY_faceVariation {x : Fin (m + 1) → ℝ} (hx : x ∈ af.domain)
    (haf : af.toMetricFamily.IsSmooth 2) (hm : m ≠ 0) (g_wt : ℝ) :
    (af.atParam 0).toMetricField.volDensity x * af.toMetricFamily.palatiniVec 0 x +
      g_wt * deriv (fun lam => af.ghyDensity lam x) 0 =
      -s * (2 * (1 - g_wt) * af.sliceVolDensity 0 x * af.deltaMeanCurv x +
        2 * (1 / (m : ℝ) - g_wt) * (af.atParam 0).meanCurv x * af.deltaSliceVolDensity x +
        af.sliceVolDensity 0 x *
          ∑ i : Fin m, ∑ j : Fin m, af.traceFreeExtCurv i j x * af.deltaHConf i j x) +
      ∑ k : Fin m, partialDeriv k.succ (af.admShiftFlux k) x := by
  have haf1 : af.toMetricFamily.IsSmooth 1 := fun a b => (haf a b).of_le (by norm_num)
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hghy :
      deriv (fun lam => af.ghyDensity lam x) 0 =
        2 * s * deriv (fun lam => af.sliceVolDensity lam x * (af.atParam lam).meanCurv x) 0 := by
    have heq : (fun lam => af.ghyDensity lam x) =
        fun lam => (2 * s) * (af.sliceVolDensity lam x * (af.atParam lam).meanCurv x) := by
      ext lam; unfold ghyDensity sliceVolDensity; ring
    rw [heq, deriv_const_mul (2 * s) ((af.differentiableAt_param_sliceVolDensity hx haf1).fun_mul
      (af.differentiableAt_param_meanCurv hx haf))]
  have hδvK :
      deriv (fun lam => af.sliceVolDensity lam x * (af.atParam lam).meanCurv x) 0 =
        af.deltaSliceVolDensity x * (af.atParam 0).meanCurv x +
        af.sliceVolDensity 0 x * af.deltaMeanCurv x :=
    deriv_fun_mul (af.differentiableAt_param_sliceVolDensity hx haf1)
      (af.differentiableAt_param_meanCurv hx haf)
  rw [af.adm_palatiniFace_eq hx haf, hghy, hδvK, af.york_split hx haf1 hm]
  field_simp [hmR]; ring

/-- **York boundary action (`g_wt = 1 / m`) with arbitrary shift**:
`EH + (1 / m) GHY` cancels the `δ√|det h|` volume variation identically even with arbitrary
non-zero shift `N^i`. -/
theorem eh_add_yorkGHY_faceVariation {x : Fin (m + 1) → ℝ} (hx : x ∈ af.domain)
    (haf : af.toMetricFamily.IsSmooth 2) (hm : m ≠ 0) :
    (af.atParam 0).toMetricField.volDensity x * af.toMetricFamily.palatiniVec 0 x +
      (1 / (m : ℝ)) * deriv (fun lam => af.ghyDensity lam x) 0 =
      -s * (2 * (1 - 1 / (m : ℝ)) * af.sliceVolDensity 0 x * af.deltaMeanCurv x +
        af.sliceVolDensity 0 x *
          ∑ i : Fin m, ∑ j : Fin m, af.traceFreeExtCurv i j x * af.deltaHConf i j x) +
      ∑ k : Fin m, partialDeriv k.succ (af.admShiftFlux k) x := by
  rw [af.eh_add_weightedGHY_faceVariation hx haf hm (1 / (m : ℝ))]
  ring

/-- **4D Lorentzian York boundary action (`m = 3`, `s = -1`, `g_wt = 1 / 3`) with arbitrary shift**:
`EH + (1 / 3) GHY` cancels `δ√|det h|` identically, leaving
`(4 / 3) √|det h| δK + √|det h| ∑ σ^{ij} δ_conf h_{ij} + ∑_k ∂_{k+1} (admShiftFlux^k)`. -/
theorem eh_add_yorkGHY_faceVariation_4d (af : ADMFamily 3 (-1))
    {x : Fin 4 → ℝ} (hx : x ∈ af.domain) (haf : af.toMetricFamily.IsSmooth 2) :
    (af.atParam 0).toMetricField.volDensity x * af.toMetricFamily.palatiniVec 0 x +
      (1 / 3 : ℝ) * deriv (fun lam => -2 * af.sliceVolDensity lam x * (af.atParam lam).meanCurv x) 0 =
      (4 / 3 : ℝ) * af.sliceVolDensity 0 x * af.deltaMeanCurv x +
      af.sliceVolDensity 0 x *
        (∑ i : Fin 3, ∑ j : Fin 3, af.traceFreeExtCurv i j x * af.deltaHConf i j x) +
      ∑ k : Fin 3, partialDeriv k.succ (af.admShiftFlux k) x := by
  have h := af.eh_add_yorkGHY_faceVariation hx haf (by decide : (3 : ℕ) ≠ 0)
  have hghy : (fun lam => af.ghyDensity lam x) =
      fun lam => -2 * af.sliceVolDensity lam x * (af.atParam lam).meanCurv x := by
    ext lam; unfold ghyDensity sliceVolDensity; ring
  rw [hghy] at h
  push_cast at h
  rw [h]
  ring

end ADMFamily

end PseudoRiemannian
