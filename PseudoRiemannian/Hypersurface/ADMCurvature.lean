import PseudoRiemannian.Hypersurface.ADM
import PseudoRiemannian.Hypersurface.LevelSet.GaussCodazzi

/-!
# Full ADM curvature: Christoffel identity, level-set embedding, Gauss–Codazzi, and constraints

This file develops the full extrinsic and intrinsic curvature geometry of an `(m + 1)`-dimensional
ADM metric `adm : ADMMetric m s` (`s² = 1`) with arbitrary lapse `N(t, x) > 0` and arbitrary
non-zero shift vector `N^i(t, x)`:

* **Smoothness transfer** from `adm.toMetricField.IsSmooth k` to `N`, `shift`, `h`, `hInv`,
  `unitNormal`, `sliceMetric`, `extCurv`, and `meanCurv`.
* **Unit normal vector field** `unitNormal` (`n^0 = 1 / N`, `n^{i+1} = -N^i / N`), with lowered
  covector `n_μ = s N δ^0_μ`, normalization `g_{μν} n^μ n^ν = s`, orthogonality `g_{μ, i+1} n^μ = 0`,
  and inverse metric decomposition `g^{αβ} = \bar{h}^{αβ} + s n^α n^β`.
* **Exact ADM Christoffel identities**:
  * `adm_christoffel_0_ij`: `Γ^0_{i+1, j+1} = -(s / N) K_{ij}`.
  * `sum_unitNormal_mul_christoffel_0`: `∑ α, n^α Γ^0_{αβ} = ∂_β N / N²`.
* **Level-set hypersurface embedding** `toLevelSetHypersurface t : LevelSetHypersurface m s`
  whose induced metric is `adm.sliceMetric t` and whose extrinsic curvature equals `adm.extCurv`.
* **Full ADM Gauss, Codazzi, Hamiltonian, and Momentum constraints** (arbitrary non-zero shift):
  * `gauss_equation`: `R_{i+1, j+1, k+1, l+1} = \hat{R}_{ijkl} + s (K_{il} K_{jk} - K_{ik} K_{jl})`.
  * `codazzi_equation`: `∑ μ, R_{μ, i+1, j+1, k+1} n^μ = \hat{∇}_k K_{ij} - \hat{∇}_j K_{ik}`.
  * `hamiltonian_constraint`: `2 ∑ μ ν, G_{μν} n^μ n^ν = -s \hat{R} + K² - K_{ij} K^{ij}`
    (and `hamiltonian_constraint_lorentzian` for `s = -1`: `2 G_{μν} n^μ n^ν = \hat{R} + K² - K_{ij} K^{ij}`).
  * `momentum_constraint`: `∑ μ, G_{μ, i+1} n^μ = (\hat{∇} · K)_i - ∂_{i+1} K`.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

namespace ADMMetric

variable {m : ℕ} {s : ℝ} (adm : ADMMetric m s)

/-! ### Smoothness transfer from `adm.toMetricField.IsSmooth k` -/

/-- If `adm.toMetricField` is `C^k`, then each spatial metric component `h_{ij}` is `C^k`. -/
theorem contDiffOn_h {k : WithTop ℕ∞} (hg : adm.toMetricField.IsSmooth k) (i j : Fin m) :
    ContDiffOn ℝ k (fun x => adm.h x i j) adm.domain :=
  hg i.succ j.succ

/-- If `adm.toMetricField` is `C^k`, then the lapse `adm.N` is `C^k` on `adm.domain`. -/
theorem contDiffOn_N {k : WithTop ℕ∞} (hg : adm.toMetricField.IsSmooth k) :
    ContDiffOn ℝ k adm.N adm.domain := by
  have hinv00 : ContDiffOn ℝ k (fun x => adm.toMetricField.inv x 0 0) adm.domain :=
    adm.toMetricField.contDiffOn_inv hg 0 0
  have hNsq : ContDiffOn ℝ k (fun x => (adm.N x) ^ 2) adm.domain := by
    have h1 : ContDiffOn ℝ k (fun x => s * (adm.toMetricField.inv x 0 0)⁻¹) adm.domain :=
      contDiffOn_const.mul (hinv00.inv fun x hx => by
        rw [adm.toMetricField_inv_00 hx]
        exact div_ne_zero adm.s_ne_zero (pow_ne_zero 2 (adm.N_ne_zero hx)))
    refine h1.congr fun x hx => ?_
    rw [adm.toMetricField_inv_00 hx]
    have hN2 : (adm.N x) ^ 2 ≠ 0 := pow_ne_zero 2 (adm.N_ne_zero hx)
    have hss := adm.s_mul_s
    field_simp [adm.s_ne_zero, hN2]
  intro x hx
  have hNsq_at : ContDiffAt ℝ k (fun y => (adm.N y) ^ 2) x :=
    hNsq.contDiffAt (adm.isOpen_domain.mem_nhds hx)
  have hsqrt_at : ContDiffAt ℝ k (fun y => Real.sqrt ((adm.N y) ^ 2)) x :=
    hNsq_at.sqrt (pow_ne_zero 2 (adm.N_ne_zero hx))
  have hcongr : adm.N =ᶠ[nhds x] fun y => Real.sqrt ((adm.N y) ^ 2) := by
    filter_upwards [adm.isOpen_domain.mem_nhds hx] with y hy
    exact (Real.sqrt_sq (adm.N_pos y hy).le).symm
  exact (hsqrt_at.congr_of_eventuallyEq hcongr).contDiffWithinAt

/-- If `adm.toMetricField` is `C^k`, then each shift component `N^i` is `C^k` on `adm.domain`. -/
theorem contDiffOn_shift {k : WithTop ℕ∞} (hg : adm.toMetricField.IsSmooth k) (i : Fin m) :
    ContDiffOn ℝ k (fun x => adm.shift x i) adm.domain := by
  have hN := adm.contDiffOn_N hg
  have hinv := adm.toMetricField.contDiffOn_inv hg 0 i.succ
  have hprod : ContDiffOn ℝ k
      (fun x => -s * (adm.N x) ^ 2 * adm.toMetricField.inv x 0 i.succ) adm.domain :=
    (contDiffOn_const.mul (hN.pow 2)).mul hinv
  refine hprod.congr fun x hx => ?_
  rw [adm.toMetricField_inv_0i hx i]
  have hN0 : adm.N x ≠ 0 := adm.N_ne_zero hx
  have hss := adm.s_mul_s
  field_simp [hN0]
  linear_combination adm.shift x i * hss.symm

/-- If `adm.toMetricField` is `C^k`, then each inverse spatial metric component `h^{ij}` is `C^k`. -/
theorem contDiffOn_hInv {k : WithTop ℕ∞} (hg : adm.toMetricField.IsSmooth k) (i j : Fin m) :
    ContDiffOn ℝ k (fun x => adm.hInv x i j) adm.domain := by
  have hN := adm.contDiffOn_N hg
  have hNi := adm.contDiffOn_shift hg i
  have hNj := adm.contDiffOn_shift hg j
  have hinv := adm.toMetricField.contDiffOn_inv hg i.succ j.succ
  have hsub : ContDiffOn ℝ k
      (fun x => adm.toMetricField.inv x i.succ j.succ -
        s * adm.shift x i * adm.shift x j / (adm.N x) ^ 2) adm.domain :=
    hinv.sub (((contDiffOn_const.mul hNi).mul hNj).div (hN.pow 2) fun x hx =>
      pow_ne_zero 2 (adm.N_ne_zero hx))
  refine hsub.congr fun x hx => ?_
  rw [adm.toMetricField_inv_ij hx i j]
  ring

/-- If `adm.toMetricField` is `C^k`, then `adm.sliceMetric t` is `C^k`. -/
theorem sliceMetric_isSmooth {k : WithTop ℕ∞} (hg : adm.toMetricField.IsSmooth k) (t : ℝ) :
    (adm.sliceMetric t).IsSmooth k := by
  intro i j
  exact (adm.contDiffOn_h hg i j).comp
    (GaussianNormalMetric.contDiff_cons t).contDiffOn (fun _ hy => hy)

theorem differentiableAt_N {k : WithTop ℕ∞} {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain)
    (hk : 1 ≤ k) (hg : adm.toMetricField.IsSmooth k) :
    DifferentiableAt ℝ adm.N x :=
  differentiableAt_of_contDiffOn adm.isOpen_domain hx hk (adm.contDiffOn_N hg)

theorem differentiableAt_shift {k : WithTop ℕ∞} {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain)
    (hk : 1 ≤ k) (hg : adm.toMetricField.IsSmooth k) (i : Fin m) :
    DifferentiableAt ℝ (fun y => adm.shift y i) x :=
  differentiableAt_of_contDiffOn adm.isOpen_domain hx hk (adm.contDiffOn_shift hg i)

theorem differentiableAt_h {k : WithTop ℕ∞} {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain)
    (hk : 1 ≤ k) (hg : adm.toMetricField.IsSmooth k) (i j : Fin m) :
    DifferentiableAt ℝ (fun y => adm.h y i j) x :=
  differentiableAt_of_contDiffOn adm.isOpen_domain hx hk (adm.contDiffOn_h hg i j)

theorem differentiableAt_hInv {k : WithTop ℕ∞} {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain)
    (hk : 1 ≤ k) (hg : adm.toMetricField.IsSmooth k) (i j : Fin m) :
    DifferentiableAt ℝ (fun y => adm.hInv y i j) x :=
  differentiableAt_of_contDiffOn adm.isOpen_domain hx hk (adm.contDiffOn_hInv hg i j)

/-- If `adm.toMetricField` is `C^{k+1}`, then `adm.lieDerivShift i j` is `C^k`. -/
theorem contDiffOn_lieDerivShift {k : WithTop ℕ∞} (hg : adm.toMetricField.IsSmooth (k + 1))
    (i j : Fin m) :
    ContDiffOn ℝ k (adm.lieDerivShift i j) adm.domain := by
  have hg_k : adm.toMetricField.IsSmooth k := fun a b => (hg a b).of_le le_self_add
  unfold lieDerivShift
  refine ((ContDiffOn.sum fun l _ =>
    (adm.contDiffOn_shift hg_k l).mul
      (contDiffOn_partialDeriv l.succ adm.isOpen_domain (adm.contDiffOn_h hg i j))).add
    (ContDiffOn.sum fun l _ =>
      (adm.contDiffOn_h hg_k l j).mul
        (contDiffOn_partialDeriv i.succ adm.isOpen_domain (adm.contDiffOn_shift hg l)))).add
    (ContDiffOn.sum fun l _ =>
      (adm.contDiffOn_h hg_k i l).mul
        (contDiffOn_partialDeriv j.succ adm.isOpen_domain (adm.contDiffOn_shift hg l)))

/-- If `adm.toMetricField` is `C^{k+1}`, then `adm.extCurv i j` is `C^k`. -/
theorem contDiffOn_extCurv {k : WithTop ℕ∞} (hg : adm.toMetricField.IsSmooth (k + 1))
    (i j : Fin m) :
    ContDiffOn ℝ k (adm.extCurv i j) adm.domain := by
  have hg_k : adm.toMetricField.IsSmooth k := fun a b => (hg a b).of_le le_self_add
  unfold extCurv
  refine (contDiffOn_const.div (contDiffOn_const.mul (adm.contDiffOn_N hg_k)) fun x hx =>
    mul_ne_zero two_ne_zero (adm.N_ne_zero hx)).mul ?_
  exact (contDiffOn_partialDeriv 0 adm.isOpen_domain (adm.contDiffOn_h hg i j)).sub
    (adm.contDiffOn_lieDerivShift hg i j)

/-- If `adm.toMetricField` is `C^{k+1}`, then `adm.meanCurv` is `C^k`. -/
theorem contDiffOn_meanCurv {k : WithTop ℕ∞} (hg : adm.toMetricField.IsSmooth (k + 1)) :
    ContDiffOn ℝ k adm.meanCurv adm.domain := by
  have hg_k : adm.toMetricField.IsSmooth k := fun a b => (hg a b).of_le le_self_add
  unfold meanCurv extCurvMixed
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (adm.contDiffOn_hInv hg_k i j).mul (adm.contDiffOn_extCurv hg j i)

theorem differentiableAt_extCurv {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 2) (i j : Fin m) :
    DifferentiableAt ℝ (adm.extCurv i j) x := by
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  exact differentiableAt_of_contDiffOn adm.isOpen_domain hx le_rfl
    (adm.contDiffOn_extCurv (k := 1) (h11.symm ▸ hg) i j)

theorem differentiableAt_meanCurv {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 2) :
    DifferentiableAt ℝ adm.meanCurv x := by
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  exact differentiableAt_of_contDiffOn adm.isOpen_domain hx le_rfl
    (adm.contDiffOn_meanCurv (k := 1) (h11.symm ▸ hg))

/-! ### Unit normal vector field and ADM inverse metric decomposition -/

/-- The unit normal vector field `n^μ` to the constant-`t` hypersurfaces:
`n^0 = 1 / N`, `n^{i+1} = -N^i / N`. -/
noncomputable def unitNormal (x : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cases (1 / adm.N x) (fun i => -adm.shift x i / adm.N x)

@[simp]
theorem unitNormal_zero (x : Fin (m + 1) → ℝ) :
    adm.unitNormal x 0 = 1 / adm.N x := rfl

@[simp]
theorem unitNormal_succ (x : Fin (m + 1) → ℝ) (i : Fin m) :
    adm.unitNormal x i.succ = -adm.shift x i / adm.N x := rfl

/-- If `adm.toMetricField` is `C^k`, then each component of `adm.unitNormal` is `C^k`. -/
theorem contDiffOn_unitNormal {k : WithTop ℕ∞} (hg : adm.toMetricField.IsSmooth k)
    (μ : Fin (m + 1)) :
    ContDiffOn ℝ k (fun x => adm.unitNormal x μ) adm.domain := by
  have hN := adm.contDiffOn_N hg
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact contDiffOn_const.div hN fun x hx => adm.N_ne_zero hx
  · exact (adm.contDiffOn_shift hg i).neg.div hN fun x hx => adm.N_ne_zero hx

/-- Lowered unit normal covector: `∑ ν, g_{μν} n^ν = s N δ^0_μ` on `adm.domain`. -/
theorem sum_val_mul_unitNormal {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) (μ : Fin (m + 1)) :
    ∑ ν : Fin (m + 1), adm.toMetricField.val x μ ν * adm.unitNormal x ν =
      if μ = 0 then s * adm.N x else 0 := by
  have hN : adm.N x ≠ 0 := adm.N_ne_zero hx
  rw [Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp only [↓reduceIte, toMetricField, admMatrix_00, admMatrix_0i, unitNormal_zero,
      unitNormal_succ]
    have hsum :
        ∑ k : Fin m, adm.shiftLower x k * (-adm.shift x k / adm.N x) =
          -adm.shiftNormSq x / adm.N x := by
      unfold shiftNormSq
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]
    field_simp [hN]
    ring
  · simp only [Fin.succ_ne_zero, ↓reduceIte, toMetricField, admMatrix_i0, admMatrix_ij,
      unitNormal_zero, unitNormal_succ]
    have hsum :
        ∑ k : Fin m, adm.h x i k * (-adm.shift x k / adm.N x) =
          -adm.shiftLower x i / adm.N x := by
      unfold shiftLower
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]
    ring

/-- Unit normalization of the ADM normal vector: `∑ μ ν, g_{μν} n^μ n^ν = s`. -/
theorem unitNormal_norm {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) :
    ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
      adm.toMetricField.val x μ ν * adm.unitNormal x μ * adm.unitNormal x ν = s := by
  have hN : adm.N x ≠ 0 := adm.N_ne_zero hx
  calc
    ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
        adm.toMetricField.val x μ ν * adm.unitNormal x μ * adm.unitNormal x ν
      = ∑ μ : Fin (m + 1),
          (∑ ν : Fin (m + 1), adm.toMetricField.val x μ ν * adm.unitNormal x ν) *
            adm.unitNormal x μ := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ν _ => by ring
    _ = ∑ μ : Fin (m + 1), (if μ = 0 then s * adm.N x else 0) * adm.unitNormal x μ := by
        refine Finset.sum_congr rfl fun μ _ => by rw [adm.sum_val_mul_unitNormal hx μ]
    _ = s * adm.N x * (1 / adm.N x) := by simp
    _ = s := by field_simp [hN]

/-- Orthogonality of `unitNormal` to spatial coordinate vectors `∂_{i+1}`:
`∑ μ, g_{μ, i+1} n^μ = 0`. -/
theorem unitNormal_orth {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) (i : Fin m) :
    ∑ μ : Fin (m + 1), adm.toMetricField.val x μ i.succ * adm.unitNormal x μ = 0 := by
  have h := adm.sum_val_mul_unitNormal hx i.succ
  simp only [Fin.succ_ne_zero, ↓reduceIte] at h
  rw [← h]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [adm.toMetricField.symm_apply hx μ i.succ]

/-- `g^{0 β} = (s / N) n^β` on `adm.domain`. -/
theorem toMetricField_inv_0_eq {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain) (β : Fin (m + 1)) :
    adm.toMetricField.inv x 0 β = (s / adm.N x) * adm.unitNormal x β := by
  refine Fin.cases ?_ (fun j => ?_) β
  · rw [adm.toMetricField_inv_00 hx, unitNormal_zero]; ring
  · rw [adm.toMetricField_inv_0i hx j, unitNormal_succ]; ring

/-- Decomposition of the ambient inverse metric:
`∑ α β, g^{αβ} T_{αβ} = ∑ i j, h^{ij} T_{i+1, j+1} + s ∑ α β, n^α n^β T_{αβ}`. -/
theorem sum_inv_split {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain)
    (T : Fin (m + 1) → Fin (m + 1) → ℝ) :
    (∑ α : Fin (m + 1), ∑ β : Fin (m + 1), adm.toMetricField.inv x α β * T α β) =
      (∑ i : Fin m, ∑ j : Fin m, adm.hInv x i j * T i.succ j.succ) +
      s * (∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
        adm.unitNormal x α * adm.unitNormal x β * T α β) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ]
  rw [adm.toMetricField_inv_00 hx]
  simp_rw [adm.toMetricField_inv_0i hx, adm.toMetricField_inv_i0 hx, adm.toMetricField_inv_ij hx,
    unitNormal_zero, unitNormal_succ, add_mul, Finset.sum_add_distrib]
  have h1 :
      ∑ i : Fin m, (-s * adm.shift x i / (adm.N x) ^ 2) * T 0 i.succ =
        s * ∑ i : Fin m, (1 / adm.N x) * (-adm.shift x i / adm.N x) * T 0 i.succ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have h2 :
      ∑ i : Fin m, (-s * adm.shift x i / (adm.N x) ^ 2) * T i.succ 0 =
        s * ∑ i : Fin m, (-adm.shift x i / adm.N x) * (1 / adm.N x) * T i.succ 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have h3 :
      ∑ i : Fin m, ∑ j : Fin m, (s * adm.shift x i * adm.shift x j / (adm.N x) ^ 2) * T i.succ j.succ =
        s * ∑ i : Fin m, ∑ j : Fin m,
          (-adm.shift x i / adm.N x) * (-adm.shift x j / adm.N x) * T i.succ j.succ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, h3]
  ring

/-! ### Exact ADM Christoffel identities -/

/-- Helper: spatial partial derivative of the lowered shift `N_b = ∑ l, h_{bl} N^l`. -/
private theorem partialDeriv_shiftLower {x : Fin (m + 1) → ℝ}
    (hh : ∀ a b : Fin m, DifferentiableAt ℝ (fun y => adm.h y a b) x)
    (hN : ∀ a : Fin m, DifferentiableAt ℝ (fun y => adm.shift y a) x)
    (μ : Fin (m + 1)) (b : Fin m) :
    partialDeriv μ (fun y => adm.shiftLower y b) x =
      ∑ l : Fin m,
        (partialDeriv μ (fun y => adm.h y b l) x * adm.shift x l +
          adm.h x b l * partialDeriv μ (fun y => adm.shift y l) x) := by
  unfold shiftLower
  rw [partialDeriv_sum Finset.univ μ (fun l _ => (hh b l).fun_mul (hN l))]
  refine Finset.sum_congr rfl fun l _ => partialDeriv_mul μ (hh b l) (hN l)

/-- **Exact ADM Christoffel `Γ^0_{i+1, j+1}` identity** with arbitrary shift `N^i`:
`adm.toMetricField.christoffel 0 i.succ j.succ x = -(s / adm.N x) * adm.extCurv i j x`. -/
theorem adm_christoffel_0_ij {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 1) (i j : Fin m) :
    adm.toMetricField.christoffel 0 i.succ j.succ x =
      -(s / adm.N x) * adm.extCurv i j x := by
  have hN : adm.N x ≠ 0 := adm.N_ne_zero hx
  have hh : ∀ a b : Fin m, DifferentiableAt ℝ (fun y => adm.h y a b) x :=
    fun a b => adm.differentiableAt_h hx le_rfl hg a b
  have hshift : ∀ a : Fin m, DifferentiableAt ℝ (fun y => adm.shift y a) x :=
    fun a => adm.differentiableAt_shift hx le_rfl hg a
  unfold MetricField.christoffel
  rw [Fin.sum_univ_succ, adm.toMetricField_inv_00 hx]
  simp_rw [adm.toMetricField_inv_0i hx]
  have h0 : adm.toMetricField.christoffelLower 0 i.succ j.succ x =
      (1 / 2 : ℝ) * (partialDeriv i.succ (fun y => adm.shiftLower y j) x +
        partialDeriv j.succ (fun y => adm.shiftLower y i) x -
        partialDeriv 0 (fun y => adm.h y i j) x) := rfl
  have hk : ∀ k : Fin m, adm.toMetricField.christoffelLower k.succ i.succ j.succ x =
      (1 / 2 : ℝ) * (partialDeriv i.succ (fun y => adm.h y j k) x +
        partialDeriv j.succ (fun y => adm.h y i k) x -
        partialDeriv k.succ (fun y => adm.h y i j) x) := fun _ => rfl
  rw [h0]
  simp_rw [hk, adm.partialDeriv_shiftLower hh hshift]
  have hcomb :
      (s / (adm.N x) ^ 2) *
          ((1 / 2 : ℝ) *
            ((∑ l : Fin m, (partialDeriv i.succ (fun y => adm.h y j l) x * adm.shift x l +
                adm.h x j l * partialDeriv i.succ (fun y => adm.shift y l) x)) +
             (∑ l : Fin m, (partialDeriv j.succ (fun y => adm.h y i l) x * adm.shift x l +
                adm.h x i l * partialDeriv j.succ (fun y => adm.shift y l) x)) -
             partialDeriv 0 (fun y => adm.h y i j) x)) +
        ∑ k : Fin m, (-s * adm.shift x k / (adm.N x) ^ 2) *
          ((1 / 2 : ℝ) * (partialDeriv i.succ (fun y => adm.h y j k) x +
            partialDeriv j.succ (fun y => adm.h y i k) x -
            partialDeriv k.succ (fun y => adm.h y i j) x)) =
      (s / (2 * (adm.N x) ^ 2)) *
        (adm.lieDerivShift i j x - partialDeriv 0 (fun y => adm.h y i j) x) := by
    unfold lieDerivShift
    have hsym_j :
        ∑ k : Fin m, adm.h x k j * partialDeriv i.succ (fun y => adm.shift y k) x =
          ∑ k : Fin m, adm.h x j k * partialDeriv i.succ (fun y => adm.shift y k) x :=
      Finset.sum_congr rfl fun k _ => by rw [adm.h_symm_apply hx k j]
    rw [hsym_j]
    have hsum_cancel :
        (∑ l : Fin m, (partialDeriv i.succ (fun y => adm.h y j l) x * adm.shift x l +
            adm.h x j l * partialDeriv i.succ (fun y => adm.shift y l) x)) +
        (∑ l : Fin m, (partialDeriv j.succ (fun y => adm.h y i l) x * adm.shift x l +
            adm.h x i l * partialDeriv j.succ (fun y => adm.shift y l) x)) -
        (∑ k : Fin m, adm.shift x k *
          (partialDeriv i.succ (fun y => adm.h y j k) x +
            partialDeriv j.succ (fun y => adm.h y i k) x -
            partialDeriv k.succ (fun y => adm.h y i j) x)) =
        (∑ k : Fin m, adm.shift x k * partialDeriv k.succ (fun y => adm.h y i j) x) +
        (∑ k : Fin m, adm.h x j k * partialDeriv i.succ (fun y => adm.shift y k) x) +
        (∑ k : Fin m, adm.h x i k * partialDeriv j.succ (fun y => adm.shift y k) x) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hpull :
        ∑ k : Fin m, (-s * adm.shift x k / (adm.N x) ^ 2) *
          ((1 / 2 : ℝ) * (partialDeriv i.succ (fun y => adm.h y j k) x +
            partialDeriv j.succ (fun y => adm.h y i k) x -
            partialDeriv k.succ (fun y => adm.h y i j) x)) =
        -(s / (2 * (adm.N x) ^ 2)) *
          ∑ k : Fin m, adm.shift x k *
            (partialDeriv i.succ (fun y => adm.h y j k) x +
              partialDeriv j.succ (fun y => adm.h y i k) x -
              partialDeriv k.succ (fun y => adm.h y i j) x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hpull]
    linear_combination (s / (2 * (adm.N x) ^ 2)) * hsum_cancel
  rw [hcomb]
  unfold extCurv
  field_simp [hN]
  ring

/-- Normal contraction of the `0`-th Christoffel symbol:
`∑ α, n^α Γ^0_{αβ} = ∂_β N / N²` on `adm.domain`. -/
theorem sum_unitNormal_mul_christoffel_0 {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 1) (β : Fin (m + 1)) :
    ∑ α : Fin (m + 1), adm.unitNormal x α * adm.toMetricField.christoffel 0 α β x =
      partialDeriv β adm.N x / (adm.N x) ^ 2 := by
  have hN : adm.N x ≠ 0 := adm.N_ne_zero hx
  have hg_d : ∀ μ ν, DifferentiableAt ℝ (fun y => adm.toMetricField.val y μ ν) x :=
    fun μ ν => differentiableAt_of_contDiffOn adm.isOpen_domain hx le_rfl (hg μ ν)
  have hn_d : ∀ μ, DifferentiableAt ℝ (fun y => adm.unitNormal y μ) x :=
    fun μ => differentiableAt_of_contDiffOn adm.isOpen_domain hx le_rfl (adm.contDiffOn_unitNormal hg μ)
  -- Differentiate `∑ μ ν, g_{μν} n^μ n^ν = s` in direction `β`.
  have hzero :
      partialDeriv β (fun y => ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
        adm.toMetricField.val y μ ν * adm.unitNormal y μ * adm.unitNormal y ν) x = 0 := by
    rw [partialDeriv_congr_on β adm.isOpen_domain hx (fun y hy => adm.unitNormal_norm hy),
        partialDeriv_const]
  rw [partialDeriv_sum Finset.univ β fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
    ((hg_d μ ν).fun_mul (hn_d μ)).fun_mul (hn_d ν)] at hzero
  have hterm : ∀ μ : Fin (m + 1),
      partialDeriv β (fun y => ∑ ν : Fin (m + 1),
        adm.toMetricField.val y μ ν * adm.unitNormal y μ * adm.unitNormal y ν) x =
      ∑ ν : Fin (m + 1),
        (partialDeriv β (fun y => adm.toMetricField.val y μ ν) x * adm.unitNormal x μ * adm.unitNormal x ν +
         adm.toMetricField.val x μ ν * partialDeriv β (fun y => adm.unitNormal y μ) x * adm.unitNormal x ν +
         adm.toMetricField.val x μ ν * adm.unitNormal x μ * partialDeriv β (fun y => adm.unitNormal y ν) x) := by
    intro μ
    rw [partialDeriv_sum Finset.univ β fun ν _ => ((hg_d μ ν).fun_mul (hn_d μ)).fun_mul (hn_d ν)]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [partialDeriv_mul β ((hg_d μ ν).fun_mul (hn_d μ)) (hn_d ν),
        partialDeriv_mul β (hg_d μ ν) (hn_d μ)]
    ring
  simp_rw [hterm, Finset.sum_add_distrib] at hzero
  -- Term 1: `∑ μ ν, (∂_β g_{μν}) n^μ n^ν = 2 s N ∑ α, n^α Γ^0_{αβ}`
  have h1 :
      ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
        partialDeriv β (fun y => adm.toMetricField.val y μ ν) x * adm.unitNormal x μ * adm.unitNormal x ν =
      2 * (s * adm.N x) * ∑ α : Fin (m + 1), adm.unitNormal x α * adm.toMetricField.christoffel 0 α β x := by
    have hpdg : ∀ μ ν : Fin (m + 1),
        partialDeriv β (fun y => adm.toMetricField.val y μ ν) x =
          adm.toMetricField.christoffelLower ν β μ x + adm.toMetricField.christoffelLower μ β ν x := by
      intro μ ν
      unfold MetricField.christoffelLower
      rw [partialDeriv_congr_on β adm.isOpen_domain hx (fun y hy => adm.toMetricField.symm_apply hy ν μ)]
      ring
    simp_rw [hpdg, add_mul, Finset.sum_add_distrib]
    have hsym :
        (∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
          adm.toMetricField.christoffelLower ν β μ x * adm.unitNormal x μ * adm.unitNormal x ν) =
        ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
          adm.toMetricField.christoffelLower μ β ν x * adm.unitNormal x μ * adm.unitNormal x ν := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    rw [hsym, ← two_mul]
    have hlow :
        ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
          adm.toMetricField.christoffelLower μ β ν x * adm.unitNormal x μ * adm.unitNormal x ν =
        (s * adm.N x) * ∑ α : Fin (m + 1), adm.unitNormal x α * adm.toMetricField.christoffel 0 α β x := by
      simp_rw [← adm.toMetricField.sum_val_mul_christoffel hx, Finset.sum_mul]
      calc
        ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1), ∑ lam : Fin (m + 1),
            adm.toMetricField.val x μ lam * adm.toMetricField.christoffel lam β ν x *
              adm.unitNormal x μ * adm.unitNormal x ν
          = ∑ ν : Fin (m + 1), ∑ lam : Fin (m + 1),
              (∑ μ : Fin (m + 1), adm.toMetricField.val x lam μ * adm.unitNormal x μ) *
                (adm.unitNormal x ν * adm.toMetricField.christoffel lam β ν x) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun lam _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [adm.toMetricField.symm_apply hx μ lam]
            ring
        _ = ∑ ν : Fin (m + 1), ∑ lam : Fin (m + 1),
              (if lam = 0 then s * adm.N x else 0) *
                (adm.unitNormal x ν * adm.toMetricField.christoffel lam β ν x) := by
            refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun lam _ => by
              rw [adm.sum_val_mul_unitNormal hx lam]
        _ = (s * adm.N x) * ∑ α : Fin (m + 1),
              adm.unitNormal x α * adm.toMetricField.christoffel 0 α β x := by
            simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              ← Finset.mul_sum]
            refine congrArg _ (Finset.sum_congr rfl fun α _ => ?_)
            rw [adm.toMetricField.christoffel_symm hx 0 β α]
    rw [hlow]; ring
  -- Terms 2 & 3: each equals `(s N) * ∂_β (1 / N) = -s (∂_β N) / N`
  have hpd_invN : partialDeriv β (fun y => (adm.N y)⁻¹) x = -partialDeriv β adm.N x / (adm.N x) ^ 2 := by
    have hinv_d : DifferentiableAt ℝ (fun y => (adm.N y)⁻¹) x := by
      simpa [unitNormal_zero, one_div] using hn_d 0
    have h1 : partialDeriv β (fun y => adm.N y * (adm.N y)⁻¹) x = 0 := by
      rw [partialDeriv_congr_on β adm.isOpen_domain hx (fun y hy => mul_inv_cancel₀ (adm.N_ne_zero hy)),
          partialDeriv_const]
    rw [partialDeriv_mul β (adm.differentiableAt_N hx le_rfl hg) hinv_d] at h1
    field_simp [hN] at h1 ⊢
    linarith
  have h2 :
      ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
        adm.toMetricField.val x μ ν * partialDeriv β (fun y => adm.unitNormal y μ) x * adm.unitNormal x ν =
      -(s * partialDeriv β adm.N x / adm.N x) := by
    calc
      ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
          adm.toMetricField.val x μ ν * partialDeriv β (fun y => adm.unitNormal y μ) x * adm.unitNormal x ν
        = ∑ μ : Fin (m + 1),
            (∑ ν : Fin (m + 1), adm.toMetricField.val x μ ν * adm.unitNormal x ν) *
              partialDeriv β (fun y => adm.unitNormal y μ) x := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ν _ => by ring
      _ = (s * adm.N x) * partialDeriv β (fun y => (adm.N y)⁻¹) x := by
          simp_rw [adm.sum_val_mul_unitNormal hx]
          simp [unitNormal_zero, one_div]
      _ = -(s * partialDeriv β adm.N x / adm.N x) := by
          rw [hpd_invN]
          field_simp [hN]
  have h3 :
      ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
        adm.toMetricField.val x μ ν * adm.unitNormal x μ * partialDeriv β (fun y => adm.unitNormal y ν) x =
      -(s * partialDeriv β adm.N x / adm.N x) := by
    rw [Finset.sum_comm]
    have heq :
        ∑ ν : Fin (m + 1), ∑ μ : Fin (m + 1),
          adm.toMetricField.val x μ ν * adm.unitNormal x μ * partialDeriv β (fun y => adm.unitNormal y ν) x =
        ∑ ν : Fin (m + 1), ∑ μ : Fin (m + 1),
          adm.toMetricField.val x ν μ * partialDeriv β (fun y => adm.unitNormal y ν) x * adm.unitNormal x μ := by
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
      rw [adm.toMetricField.symm_apply hx μ ν]; ring
    rw [heq, h2]
  rw [h1, h2, h3] at hzero
  have hs_ne : s ≠ 0 := adm.s_ne_zero
  have hfact : s * (2 * adm.N x * (∑ α : Fin (m + 1), adm.unitNormal x α *
      adm.toMetricField.christoffel 0 α β x) - 2 * partialDeriv β adm.N x / adm.N x) = 0 := by
    linear_combination hzero
  have hinner : 2 * adm.N x * (∑ α : Fin (m + 1), adm.unitNormal x α *
      adm.toMetricField.christoffel 0 α β x) - 2 * partialDeriv β adm.N x / adm.N x = 0 :=
    (mul_eq_zero.mp hfact).resolve_left hs_ne
  field_simp [hN] at hinner ⊢
  linarith

/-! ### Embedding into `LevelSetHypersurface` -/

/-- Helper: partial derivative of the slice embedding `z ↦ Fin.cons t z` in direction `i` is `δ^μ_{i+1}`. -/
private theorem partialDeriv_cons_eq (t : ℝ) (i : Fin m) (μ : Fin (m + 1)) (y : Fin m → ℝ) :
    partialDeriv i (fun z : Fin m → ℝ => (Fin.cons t z : Fin (m + 1) → ℝ) μ) y =
      if μ = i.succ then 1 else 0 := by
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp [partialDeriv_const, Ne.symm (Fin.succ_ne_zero i)]
  · simp only [Fin.cons_succ, Fin.succ_inj]
    unfold partialDeriv
    have hproj : HasFDerivAt (fun z : Fin m → ℝ => z j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).hasFDerivAt
    rw [hproj.fderiv]
    simp [Pi.single_apply]

/-- View the constant-`t` slice of an `ADMMetric m s` as a `LevelSetHypersurface m s`
with embedding `y ↦ Fin.cons t y` and unit normal `adm.unitNormal`. -/
noncomputable def toLevelSetHypersurface (t : ℝ) : LevelSetHypersurface m s where
  hs := adm.hs
  ambient := adm.toMetricField
  sliceDomain := (adm.sliceMetric t).domain
  isOpen_sliceDomain := (adm.sliceMetric t).isOpen_domain
  emb := fun y => Fin.cons t y
  emb_maps := fun _ hy => hy
  normal := adm.unitNormal
  normal_unit := fun _ hy => adm.unitNormal_norm hy
  normal_orth := fun y hy i => by
    simp_rw [partialDeriv_cons_eq]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact adm.unitNormal_orth hy i
  h_det_ne_zero := fun y hy => by
    have hmat :
        (Matrix.of fun i j : Fin m =>
          ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
            adm.toMetricField.val (Fin.cons t y) μ ν *
              partialDeriv i (fun z => (Fin.cons t z : Fin (m + 1) → ℝ) μ) y *
              partialDeriv j (fun z => (Fin.cons t z : Fin (m + 1) → ℝ) ν) y) =
        adm.h (Fin.cons t y) := by
      ext i j
      simp only [Matrix.of_apply, partialDeriv_cons_eq, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    rw [hmat]
    exact adm.h_det_ne_zero (Fin.cons t y) hy

/-- The tangent frame of `adm.toLevelSetHypersurface t` is the coordinate basis `δ^μ_{i+1}`. -/
theorem toLevelSetHypersurface_tangent (t : ℝ) (i : Fin m) (μ : Fin (m + 1)) (y : Fin m → ℝ) :
    (adm.toLevelSetHypersurface t).tangent i μ y = if μ = i.succ then 1 else 0 :=
  partialDeriv_cons_eq t i μ y

/-- The induced metric of `adm.toLevelSetHypersurface t` equals `adm.sliceMetric t`. -/
theorem toLevelSetHypersurface_inducedMetric (t : ℝ) :
    (adm.toLevelSetHypersurface t).inducedMetric = adm.sliceMetric t := by
  cases adm
  simp only [LevelSetHypersurface.inducedMetric, toLevelSetHypersurface, sliceMetric]
  congr 1
  funext y
  ext i j
  simp only [Matrix.of_apply, LevelSetHypersurface.tangent, partialDeriv_cons_eq,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

/-- The slice embedding `y ↦ Fin.cons t y` is `C^k` for any `k`. -/
theorem toLevelSetHypersurface_isSmoothEmb (t : ℝ) (k : WithTop ℕ∞) :
    (adm.toLevelSetHypersurface t).IsSmoothEmb k := by
  intro μ
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact contDiffOn_const
  · exact (contDiff_apply ℝ (fun _ : Fin m => ℝ) i).contDiffOn

/-- Smoothness of the unit normal on `adm.toLevelSetHypersurface t`. -/
theorem toLevelSetHypersurface_isSmoothNormal (t : ℝ) {k : WithTop ℕ∞}
    (hg : adm.toMetricField.IsSmooth k) :
    (adm.toLevelSetHypersurface t).IsSmoothNormal k :=
  fun μ => adm.contDiffOn_unitNormal hg μ

/-- The level-set extrinsic curvature of `adm.toLevelSetHypersurface t` equals `adm.extCurv`. -/
theorem toLevelSetHypersurface_extCurv (t : ℝ) {y : Fin m → ℝ}
    (hy : y ∈ (adm.sliceMetric t).domain)
    (hg : adm.toMetricField.IsSmooth 1) (i j : Fin m) :
    (adm.toLevelSetHypersurface t).extCurv i j y = adm.extCurv i j (Fin.cons t y) := by
  have hx : Fin.cons t y ∈ adm.domain := hy
  have hN : adm.N (Fin.cons t y) ≠ 0 := adm.N_ne_zero hx
  have hss := adm.s_mul_s
  unfold LevelSetHypersurface.extCurv
  simp_rw [adm.toLevelSetHypersurface_tangent]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change ∑ α : Fin (m + 1),
      adm.toMetricField.val (Fin.cons t y) j.succ α *
        adm.toMetricField.covDerivVector adm.unitNormal i.succ α (Fin.cons t y) =
    adm.extCurv i j (Fin.cons t y)
  unfold MetricField.covDerivVector
  simp_rw [mul_add, Finset.sum_add_distrib]
  -- Differentiate `∑ α, g_{j+1, α} n^α = 0` in direction `i+1` to eliminate `∂_{i+1} n^α`.
  have hg_d : ∀ α, DifferentiableAt ℝ (fun z => adm.toMetricField.val z j.succ α) (Fin.cons t y) :=
    fun α => differentiableAt_of_contDiffOn adm.isOpen_domain hx le_rfl (hg j.succ α)
  have hn_d : ∀ α, DifferentiableAt ℝ (fun z => adm.unitNormal z α) (Fin.cons t y) :=
    fun α => differentiableAt_of_contDiffOn adm.isOpen_domain hx le_rfl (adm.contDiffOn_unitNormal hg α)
  have hpd0 :
      partialDeriv i.succ (fun z => ∑ α : Fin (m + 1),
        adm.toMetricField.val z j.succ α * adm.unitNormal z α) (Fin.cons t y) = 0 := by
    rw [partialDeriv_congr_on i.succ adm.isOpen_domain hx
        (fun z hz => by simpa [Fin.succ_ne_zero] using adm.sum_val_mul_unitNormal hz j.succ),
        partialDeriv_const]
  rw [partialDeriv_sum Finset.univ i.succ fun α _ => (hg_d α).fun_mul (hn_d α)] at hpd0
  have hpd_mul : ∀ α,
      partialDeriv i.succ (fun z => adm.toMetricField.val z j.succ α * adm.unitNormal z α) (Fin.cons t y) =
      partialDeriv i.succ (fun z => adm.toMetricField.val z j.succ α) (Fin.cons t y) *
        adm.unitNormal (Fin.cons t y) α +
      adm.toMetricField.val (Fin.cons t y) j.succ α *
        partialDeriv i.succ (fun z => adm.unitNormal z α) (Fin.cons t y) :=
    fun α => partialDeriv_mul i.succ (hg_d α) (hn_d α)
  simp_rw [hpd_mul, Finset.sum_add_distrib] at hpd0
  have hpart1 :
      ∑ α : Fin (m + 1),
        adm.toMetricField.val (Fin.cons t y) j.succ α *
          partialDeriv i.succ (fun z => adm.unitNormal z α) (Fin.cons t y) =
      -∑ α : Fin (m + 1),
        partialDeriv i.succ (fun z => adm.toMetricField.val z j.succ α) (Fin.cons t y) *
          adm.unitNormal (Fin.cons t y) α := by linarith
  have hpart2 :
      ∑ α : Fin (m + 1),
        adm.toMetricField.val (Fin.cons t y) j.succ α *
          ∑ σ : Fin (m + 1),
            adm.toMetricField.christoffel α i.succ σ (Fin.cons t y) *
              adm.unitNormal (Fin.cons t y) σ =
      ∑ σ : Fin (m + 1),
        adm.toMetricField.christoffelLower j.succ i.succ σ (Fin.cons t y) *
          adm.unitNormal (Fin.cons t y) σ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← adm.toMetricField.sum_val_mul_christoffel hx j.succ i.succ σ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => by ring
  rw [hpart1, hpart2]
  -- Combine `-∂_{i+1} g_{j+1, σ} + Γ_{j+1, i+1, σ} = -Γ_{σ, i+1, j+1}`!
  have hcomb :
      (-∑ σ : Fin (m + 1),
        partialDeriv i.succ (fun z => adm.toMetricField.val z j.succ σ) (Fin.cons t y) *
          adm.unitNormal (Fin.cons t y) σ) +
      (∑ σ : Fin (m + 1),
        adm.toMetricField.christoffelLower j.succ i.succ σ (Fin.cons t y) *
          adm.unitNormal (Fin.cons t y) σ) =
      -∑ σ : Fin (m + 1),
        adm.toMetricField.christoffelLower σ i.succ j.succ (Fin.cons t y) *
          adm.unitNormal (Fin.cons t y) σ := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    unfold MetricField.christoffelLower
    rw [partialDeriv_congr_on i.succ adm.isOpen_domain hx
        (fun z hz => adm.toMetricField.symm_apply hz σ j.succ)]
    ring
  rw [hcomb]
  -- Contract `Γ_{σ, i+1, j+1} n^σ = ∑ α, (g_{σα} n^σ) Γ^α_{i+1, j+1} = (s N) Γ^0_{i+1, j+1}`!
  have hlow :
      ∑ σ : Fin (m + 1),
        adm.toMetricField.christoffelLower σ i.succ j.succ (Fin.cons t y) *
          adm.unitNormal (Fin.cons t y) σ =
      (s * adm.N (Fin.cons t y)) *
        adm.toMetricField.christoffel 0 i.succ j.succ (Fin.cons t y) := by
    simp_rw [← adm.toMetricField.sum_val_mul_christoffel hx, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      ∑ α : Fin (m + 1), ∑ σ : Fin (m + 1),
          adm.toMetricField.val (Fin.cons t y) σ α *
            adm.toMetricField.christoffel α i.succ j.succ (Fin.cons t y) *
            adm.unitNormal (Fin.cons t y) σ
        = ∑ α : Fin (m + 1),
            (∑ σ : Fin (m + 1), adm.toMetricField.val (Fin.cons t y) α σ *
              adm.unitNormal (Fin.cons t y) σ) *
              adm.toMetricField.christoffel α i.succ j.succ (Fin.cons t y) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [adm.toMetricField.symm_apply hx σ α]; ring
      _ = ∑ α : Fin (m + 1),
            (if α = 0 then s * adm.N (Fin.cons t y) else 0) *
              adm.toMetricField.christoffel α i.succ j.succ (Fin.cons t y) := by
          refine Finset.sum_congr rfl fun α _ => by rw [adm.sum_val_mul_unitNormal hx α]
      _ = (s * adm.N (Fin.cons t y)) *
            adm.toMetricField.christoffel 0 i.succ j.succ (Fin.cons t y) := by simp
  rw [hlow, adm.adm_christoffel_0_ij hx hg i j]
  field_simp [hN]
  linear_combination adm.extCurv i j (Fin.cons t y) * hss

/-! ### Full ADM Gauss, Codazzi, Hamiltonian, and Momentum Constraints -/

/-- **Full ADM Gauss equation** (arbitrary lapse and shift):
`R_{i+1, j+1, k+1, l+1} = \hat{R}_{ijkl} + s (K_{il} K_{jk} - K_{ik} K_{jl})`. -/
theorem gauss_equation {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 2) (i j k l : Fin m) :
    adm.toMetricField.riemannLower i.succ j.succ k.succ l.succ x =
      (adm.sliceMetric (x 0)).riemannLower i j k l (Fin.tail x) +
        s * (adm.extCurv i l x * adm.extCurv j k x -
             adm.extCurv i k x * adm.extCurv j l x) := by
  have hg1 : adm.toMetricField.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have hy : Fin.tail x ∈ (adm.sliceMetric (x 0)).domain := adm.mem_sliceMetric_domain hx
  have hG := (adm.toLevelSetHypersurface (x 0)).gauss_equation hy hg
    (adm.toLevelSetHypersurface_isSmoothEmb (x 0) 3)
    (adm.toLevelSetHypersurface_isSmoothNormal (x 0) hg) i j k l
  simp_rw [adm.toLevelSetHypersurface_tangent, adm.toLevelSetHypersurface_inducedMetric,
    adm.toLevelSetHypersurface_extCurv (x 0) hy hg1] at hG
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hG
  simpa [toLevelSetHypersurface, Fin.cons_self_tail] using hG

/-- **Full ADM Codazzi equation** (arbitrary lapse and shift):
`∑ μ, R_{μ, i+1, j+1, k+1} n^μ = \hat{∇}_k K_{ij} - \hat{∇}_j K_{ik}`. -/
theorem codazzi_equation {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 2) (i j k : Fin m) :
    ∑ μ : Fin (m + 1),
        adm.toMetricField.riemannLower μ i.succ j.succ k.succ x * adm.unitNormal x μ =
      (adm.sliceMetric (x 0)).covDerivTensor02
          (fun z a b => adm.extCurv a b (Fin.cons (x 0) z)) k i j (Fin.tail x) -
        (adm.sliceMetric (x 0)).covDerivTensor02
          (fun z a b => adm.extCurv a b (Fin.cons (x 0) z)) j i k (Fin.tail x) := by
  have hg1 : adm.toMetricField.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have hy : Fin.tail x ∈ (adm.sliceMetric (x 0)).domain := adm.mem_sliceMetric_domain hx
  have hC := (adm.toLevelSetHypersurface (x 0)).codazzi_equation hy hg
    (adm.toLevelSetHypersurface_isSmoothEmb (x 0) 3)
    (adm.toLevelSetHypersurface_isSmoothNormal (x 0) hg) i j k
  simp_rw [adm.toLevelSetHypersurface_tangent, adm.toLevelSetHypersurface_inducedMetric] at hC
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hC
  have hcov : ∀ c a b : Fin m,
      (adm.sliceMetric (x 0)).covDerivTensor02
          (fun z p q => (adm.toLevelSetHypersurface (x 0)).extCurv p q z) c a b (Fin.tail x) =
      (adm.sliceMetric (x 0)).covDerivTensor02
          (fun z p q => adm.extCurv p q (Fin.cons (x 0) z)) c a b (Fin.tail x) := by
    intro c a b
    unfold MetricField.covDerivTensor02
    rw [partialDeriv_congr_on c (adm.sliceMetric (x 0)).isOpen_domain hy
          (fun z hz => adm.toLevelSetHypersurface_extCurv (x 0) hz hg1 a b)]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only
      rw [adm.toLevelSetHypersurface_extCurv (x 0) hy hg1 l b]
    · refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only
      rw [adm.toLevelSetHypersurface_extCurv (x 0) hy hg1 a l]
  rw [hcov k i j, hcov j i k] at hC
  simpa [toLevelSetHypersurface, Fin.cons_self_tail] using hC

/-- Helper: contracting `h^{ik} h^{jl}` with the spatial ambient Riemann tensor. -/
private theorem sum_hInv_gauss_contraction {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 2) :
    ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
        adm.hInv x i k * adm.hInv x j l *
          adm.toMetricField.riemannLower i.succ j.succ k.succ l.succ x =
      (adm.sliceMetric (x 0)).scalarCurvature (Fin.tail x) +
        s * (adm.extCurvNormSq x - (adm.meanCurv x) ^ 2) := by
  have hy : Fin.tail x ∈ (adm.sliceMetric (x 0)).domain := adm.mem_sliceMetric_domain hx
  simp_rw [adm.gauss_equation hx hg, mul_add, Finset.sum_add_distrib]
  congr 1
  · -- Intrinsic scalar curvature: `∑ i j k l, h^{ik} h^{jl} \hat{R}_{ijkl} = \hat{R}`
    unfold MetricField.scalarCurvature MetricField.ricci
    have hstep : ∀ j l : Fin m,
        ∑ i : Fin m, ∑ k : Fin m,
            adm.hInv x i k * adm.hInv x j l *
              (adm.sliceMetric (x 0)).riemannLower i j k l (Fin.tail x) =
          (adm.sliceMetric (x 0)).inv (Fin.tail x) j l *
            ∑ k : Fin m, (adm.sliceMetric (x 0)).riemann k j k l (Fin.tail x) := by
      intro j l
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← (adm.sliceMetric (x 0)).sum_inv_mul_riemannLower hy k j k l, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hinv_eq : (adm.sliceMetric (x 0)).inv (Fin.tail x) = adm.hInv x := by
        rw [adm.sliceMetric_inv_eq, Fin.cons_self_tail]
      rw [hinv_eq, adm.hInv_symm_apply hx i k]
      ring
    calc
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
          adm.hInv x i k * adm.hInv x j l *
            (adm.sliceMetric (x 0)).riemannLower i j k l (Fin.tail x)
        = ∑ j : Fin m, ∑ l : Fin m, ∑ i : Fin m, ∑ k : Fin m,
            adm.hInv x i k * adm.hInv x j l *
              (adm.sliceMetric (x 0)).riemannLower i j k l (Fin.tail x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          trans (∑ i : Fin m, ∑ l : Fin m, ∑ k : Fin m,
            adm.hInv x i k * adm.hInv x j l *
              (adm.sliceMetric (x 0)).riemannLower i j k l (Fin.tail x))
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          · exact Finset.sum_comm
      _ = ∑ j : Fin m, ∑ l : Fin m,
            (adm.sliceMetric (x 0)).inv (Fin.tail x) j l *
              ∑ k : Fin m, (adm.sliceMetric (x 0)).riemann k j k l (Fin.tail x) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => hstep j l
  · -- Extrinsic curvature quadratic terms: `s (K_{ij} K^{ij} - K²)`
    have hKsq :
        ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
          adm.hInv x i k * adm.hInv x j l * (adm.extCurv i l x * adm.extCurv j k x) =
        adm.extCurvNormSq x := by
      unfold extCurvNormSq extCurvMixed
      trans (∑ k : Fin m, ∑ l : Fin m, ∑ i : Fin m, ∑ j : Fin m,
        adm.hInv x i k * adm.hInv x j l * (adm.extCurv i l x * adm.extCurv j k x))
      · trans (∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin m, ∑ l : Fin m,
          adm.hInv x i k * adm.hInv x j l * (adm.extCurv i l x * adm.extCurv j k x))
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          trans (∑ i : Fin m, ∑ l : Fin m, ∑ j : Fin m,
            adm.hInv x i k * adm.hInv x j l * (adm.extCurv i l x * adm.extCurv j k x))
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [adm.hInv_symm_apply hx i k, adm.hInv_symm_apply hx j l]; ring
    have hKtr :
        ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
          adm.hInv x i k * adm.hInv x j l * (adm.extCurv i k x * adm.extCurv j l x) =
        (adm.meanCurv x) ^ 2 := by
      unfold meanCurv extCurvMixed
      rw [sq, Finset.sum_mul]
      have hstep1 :
          ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
            adm.hInv x i k * adm.hInv x j l * (adm.extCurv i k x * adm.extCurv j l x) =
          ∑ i : Fin m, ∑ k : Fin m,
            (adm.hInv x i k * adm.extCurv k i x) *
            (∑ j : Fin m, ∑ l : Fin m, adm.hInv x j l * adm.extCurv l j x) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [adm.extCurv_symm hx i k, adm.extCurv_symm hx j l]; ring
      rw [hstep1]
      refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    have hpull :
        ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
          adm.hInv x i k * adm.hInv x j l *
            (s * (adm.extCurv i l x * adm.extCurv j k x - adm.extCurv i k x * adm.extCurv j l x)) =
        s * ((∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
              adm.hInv x i k * adm.hInv x j l * (adm.extCurv i l x * adm.extCurv j k x)) -
             (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
              adm.hInv x i k * adm.hInv x j l * (adm.extCurv i k x * adm.extCurv j l x))) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      refine congrArg₂ (· - ·) ?_ ?_
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    exact hpull.trans (by rw [hKsq, hKtr])

/-- Helper: ambient Ricci expressed via `h^{ik}` and `n^μ n^α`. -/
private theorem ricci_eq_hInv_add_normal {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain)
    (ν σ : Fin (m + 1)) :
    adm.toMetricField.ricci ν σ x =
      (∑ i : Fin m, ∑ k : Fin m,
        adm.hInv x i k * adm.toMetricField.riemannLower i.succ ν k.succ σ x) +
      s * (∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
        adm.unitNormal x α * adm.unitNormal x β * adm.toMetricField.riemannLower α ν β σ x) := by
  unfold MetricField.ricci
  have h1 : ∀ β : Fin (m + 1),
      adm.toMetricField.riemann β ν β σ x =
        ∑ α : Fin (m + 1), adm.toMetricField.inv x β α *
          adm.toMetricField.riemannLower α ν β σ x :=
    fun β => (adm.toMetricField.sum_inv_mul_riemannLower hx β ν β σ).symm
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hsym :
      ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
          adm.toMetricField.inv x β α * adm.toMetricField.riemannLower α ν β σ x =
        ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
          adm.toMetricField.inv x α β * adm.toMetricField.riemannLower α ν β σ x :=
    Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
      rw [adm.toMetricField.inv_symm_apply hx β α]
  rw [hsym]
  exact adm.sum_inv_split hx (fun α β => adm.toMetricField.riemannLower α ν β σ x)

/-- Helper: a double sum over an antisymmetric function vanishes. -/
private theorem sum_antisymm_eq_zero {ι : Type*} [Fintype ι] (f : ι → ι → ℝ)
    (hf : ∀ a b, f a b = -f b a) :
    ∑ a : ι, ∑ b : ι, f a b = 0 := by
  have h : ∑ a : ι, ∑ b : ι, f a b = -∑ a : ι, ∑ b : ι, f a b := by
    calc
      ∑ a : ι, ∑ b : ι, f a b = ∑ a : ι, ∑ b : ι, (-f b a) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hf a b
      _ = -(∑ a : ι, ∑ b : ι, f b a) := by simp [Finset.sum_neg_distrib]
      _ = -(∑ b : ι, ∑ a : ι, f b a) := by rw [Finset.sum_comm]
  linarith

/-- **Full ADM Hamiltonian constraint** (arbitrary lapse and shift, general signature `s² = 1`):
`2 ∑ μ ν, G_{μν} n^μ n^ν = -s \hat{R} + K² - K_{ij} K^{ij}`. -/
theorem hamiltonian_constraint {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 2) :
    2 * ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
        adm.toMetricField.einstein μ ν x * adm.unitNormal x μ * adm.unitNormal x ν =
      -s * (adm.sliceMetric (x 0)).scalarCurvature (Fin.tail x) +
        (adm.meanCurv x) ^ 2 - adm.extCurvNormSq x := by
  have hss := adm.s_mul_s
  -- Step 1: `∑ ν σ, R_{νσ} n^ν n^σ = ∑ i k, h^{ik} ∑ ν σ, R_{i+1, ν, k+1, σ} n^ν n^σ`
  have hRnn :
      ∑ ν : Fin (m + 1), ∑ σ : Fin (m + 1),
          adm.toMetricField.ricci ν σ x * adm.unitNormal x ν * adm.unitNormal x σ =
        ∑ i : Fin m, ∑ k : Fin m, adm.hInv x i k *
          ∑ ν : Fin (m + 1), ∑ σ : Fin (m + 1),
            adm.toMetricField.riemannLower i.succ ν k.succ σ x *
              adm.unitNormal x ν * adm.unitNormal x σ := by
    simp_rw [adm.ricci_eq_hInv_add_normal hx, add_mul, Finset.sum_add_distrib]
    have h4n :
        ∑ ν : Fin (m + 1), ∑ σ : Fin (m + 1),
          s * (∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
            adm.unitNormal x α * adm.unitNormal x β * adm.toMetricField.riemannLower α ν β σ x) *
            adm.unitNormal x ν * adm.unitNormal x σ = 0 := by
      have hpull :
          ∑ ν : Fin (m + 1), ∑ σ : Fin (m + 1),
            s * (∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
              adm.unitNormal x α * adm.unitNormal x β * adm.toMetricField.riemannLower α ν β σ x) *
              adm.unitNormal x ν * adm.unitNormal x σ =
          s * ∑ σ : Fin (m + 1), ∑ β : Fin (m + 1),
            ∑ α : Fin (m + 1), ∑ ν : Fin (m + 1),
              adm.unitNormal x α * adm.unitNormal x β * adm.unitNormal x ν * adm.unitNormal x σ *
                adm.toMetricField.riemannLower α ν β σ x := by
        rw [Finset.mul_sum]
        trans (∑ ν : Fin (m + 1), ∑ σ : Fin (m + 1), ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
          s * (adm.unitNormal x α * adm.unitNormal x β * adm.unitNormal x ν * adm.unitNormal x σ *
            adm.toMetricField.riemannLower α ν β σ x))
        · refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun β _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum]
          trans (∑ ν : Fin (m + 1), ∑ β : Fin (m + 1), ∑ α : Fin (m + 1),
            s * (adm.unitNormal x α * adm.unitNormal x β * adm.unitNormal x ν * adm.unitNormal x σ *
              adm.toMetricField.riemannLower α ν β σ x))
          · refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => (Finset.mul_sum ..).symm
      rw [hpull]
      refine mul_eq_zero_of_right s (Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun β _ => ?_)
      exact sum_antisymm_eq_zero
        (fun α ν => adm.unitNormal x α * adm.unitNormal x β * adm.unitNormal x ν * adm.unitNormal x σ *
          adm.toMetricField.riemannLower α ν β σ x)
        (fun α ν => by rw [adm.toMetricField.riemannLower_antisymm_first hx hg α ν β σ]; ring)
    rw [h4n, add_zero]
    trans (∑ ν : Fin (m + 1), ∑ σ : Fin (m + 1), ∑ i : Fin m, ∑ k : Fin m,
      adm.hInv x i k * adm.toMetricField.riemannLower i.succ ν k.succ σ x *
        adm.unitNormal x ν * adm.unitNormal x σ)
    · refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
    · trans (∑ i : Fin m, ∑ k : Fin m, ∑ ν : Fin (m + 1), ∑ σ : Fin (m + 1),
        adm.hInv x i k * adm.toMetricField.riemannLower i.succ ν k.succ σ x *
          adm.unitNormal x ν * adm.unitNormal x σ)
      · trans (∑ ν : Fin (m + 1), ∑ i : Fin m, ∑ σ : Fin (m + 1), ∑ k : Fin m,
          adm.hInv x i k * adm.toMetricField.riemannLower i.succ ν k.succ σ x *
            adm.unitNormal x ν * adm.unitNormal x σ)
        · refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          trans (∑ ν : Fin (m + 1), ∑ k : Fin m, ∑ σ : Fin (m + 1),
            adm.hInv x i k * adm.toMetricField.riemannLower i.succ ν k.succ σ x *
              adm.unitNormal x ν * adm.unitNormal x σ)
          · refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
          · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => by ring
  -- Step 2: `R = ∑ i j k l, h^{ik} h^{jl} R_{i+1,j+1,k+1,l+1} + 2 s ∑ ν σ, R_{νσ} n^ν n^σ`
  have hR :
      adm.toMetricField.scalarCurvature x =
        (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
          adm.hInv x i k * adm.hInv x j l *
            adm.toMetricField.riemannLower i.succ j.succ k.succ l.succ x) +
        2 * s * ∑ ν : Fin (m + 1), ∑ σ : Fin (m + 1),
          adm.toMetricField.ricci ν σ x * adm.unitNormal x ν * adm.unitNormal x σ := by
    unfold MetricField.scalarCurvature
    rw [adm.sum_inv_split hx (fun α β => adm.toMetricField.ricci α β x)]
    have hRnn_comm :
        (∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
          adm.unitNormal x α * adm.unitNormal x β * adm.toMetricField.ricci α β x) =
        ∑ ν : Fin (m + 1), ∑ σ : Fin (m + 1),
          adm.toMetricField.ricci ν σ x * adm.unitNormal x ν * adm.unitNormal x σ :=
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    rw [hRnn_comm]
    have hspatial :
        ∑ j : Fin m, ∑ l : Fin m, adm.hInv x j l * adm.toMetricField.ricci j.succ l.succ x =
          (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
            adm.hInv x i k * adm.hInv x j l *
              adm.toMetricField.riemannLower i.succ j.succ k.succ l.succ x) +
          s * ∑ ν : Fin (m + 1), ∑ σ : Fin (m + 1),
            adm.toMetricField.ricci ν σ x * adm.unitNormal x ν * adm.unitNormal x σ := by
      conv_lhs =>
        arg 2; ext j; arg 2; ext l
        rw [adm.ricci_eq_hInv_add_normal hx, mul_add]
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · trans (∑ j : Fin m, ∑ l : Fin m, ∑ i : Fin m, ∑ k : Fin m,
          adm.hInv x i k * adm.hInv x j l *
            adm.toMetricField.riemannLower i.succ j.succ k.succ l.succ x)
        · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        · rw [Finset.sum_comm]
          trans (∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m, ∑ k : Fin m,
            adm.hInv x i k * adm.hInv x j l *
              adm.toMetricField.riemannLower i.succ j.succ k.succ l.succ x)
          · trans (∑ l : Fin m, ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
              adm.hInv x i k * adm.hInv x j l *
                adm.toMetricField.riemannLower i.succ j.succ k.succ l.succ x)
            · refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
      · rw [hRnn, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hpair : ∀ α β : Fin (m + 1),
            adm.toMetricField.riemannLower α j.succ β l.succ x =
              adm.toMetricField.riemannLower j.succ α l.succ β x := by
          intro α β
          rw [adm.toMetricField.riemannLower_antisymm_first hx hg α j.succ β l.succ,
              adm.toMetricField.riemannLower_antisymm_last j.succ α β l.succ x]
          ring
        have hcomm :
            ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
              adm.unitNormal x α * adm.unitNormal x β *
                adm.toMetricField.riemannLower α j.succ β l.succ x =
            ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
              adm.toMetricField.riemannLower j.succ α l.succ β x *
                adm.unitNormal x α * adm.unitNormal x β :=
          Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by rw [hpair α β]; ring
        rw [hcomm]; ring
    rw [hspatial]; ring
  -- Step 3: `2 G_{μν} n^μ n^ν = 2 R_{μν} n^μ n^ν - s R = -s (∑ h^{ik} h^{jl} R_{i+1,j+1,k+1,l+1})`
  have hGnn :
      2 * ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
          adm.toMetricField.einstein μ ν x * adm.unitNormal x μ * adm.unitNormal x ν =
        2 * (∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
          adm.toMetricField.ricci μ ν x * adm.unitNormal x μ * adm.unitNormal x ν) -
        s * adm.toMetricField.scalarCurvature x := by
    unfold MetricField.einstein
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have hnorm :
        ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
          (1 / 2 : ℝ) * adm.toMetricField.scalarCurvature x * adm.toMetricField.val x μ ν *
            adm.unitNormal x μ * adm.unitNormal x ν =
        (1 / 2 : ℝ) * s * adm.toMetricField.scalarCurvature x := by
      have hfac :
          ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
            (1 / 2 : ℝ) * adm.toMetricField.scalarCurvature x * adm.toMetricField.val x μ ν *
              adm.unitNormal x μ * adm.unitNormal x ν =
          ((1 / 2 : ℝ) * adm.toMetricField.scalarCurvature x) *
            ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
              adm.toMetricField.val x μ ν * adm.unitNormal x μ * adm.unitNormal x ν := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => by ring
      rw [hfac, adm.unitNormal_norm hx]; ring
    rw [hnorm]; ring
  rw [hGnn, hR, adm.sum_hInv_gauss_contraction hx hg]
  linear_combination
    -(2 * ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
        adm.toMetricField.ricci μ ν x * adm.unitNormal x μ * adm.unitNormal x ν) * hss -
      (adm.extCurvNormSq x - (adm.meanCurv x) ^ 2) * hss

/-- **Lorentzian (`s = -1`) ADM Hamiltonian constraint** with arbitrary lapse and shift:
`2 ∑ μ ν, G_{μν} n^μ n^ν = \hat{R} + K² - K_{ij} K^{ij}`. -/
theorem hamiltonian_constraint_lorentzian (adm : ADMMetric m (-1)) {x : Fin (m + 1) → ℝ}
    (hx : x ∈ adm.domain) (hg : adm.toMetricField.IsSmooth 2) :
    2 * ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
        adm.toMetricField.einstein μ ν x * adm.unitNormal x μ * adm.unitNormal x ν =
      (adm.sliceMetric (x 0)).scalarCurvature (Fin.tail x) +
        (adm.meanCurv x) ^ 2 - adm.extCurvNormSq x := by
  rw [adm.hamiltonian_constraint hx hg]; ring

/-- Helper: contracting `h^{jk}` with `\hat{∇}_i K_{jk}` gives `∂_{i+1} K` (`C^2` ADM metric). -/
theorem sum_hInv_covDeriv_extCurv {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 2) (i : Fin m) :
    ∑ j : Fin m, ∑ k : Fin m,
        adm.hInv x j k *
          (adm.sliceMetric (x 0)).covDerivTensor02
            (fun z a b => adm.extCurv a b (Fin.cons (x 0) z)) i j k (Fin.tail x) =
      partialDeriv i.succ adm.meanCurv x := by
  have hg1 : adm.toMetricField.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have hs1 : (adm.sliceMetric (x 0)).IsSmooth 1 := adm.sliceMetric_isSmooth hg1 (x 0)
  have hx_slice : Fin.tail x ∈ (adm.sliceMetric (x 0)).domain := adm.mem_sliceMetric_domain hx
  have hdiffK : ∀ a b : Fin m,
      DifferentiableAt ℝ (fun z => adm.extCurv a b (Fin.cons (x 0) z)) (Fin.tail x) := by
    intro a b
    have h1 : DifferentiableAt ℝ (adm.extCurv a b) (Fin.cons (x 0) (Fin.tail x)) := by
      simpa [Fin.cons_self_tail] using adm.differentiableAt_extCurv hx hg a b
    exact h1.comp (Fin.tail x)
      (GaussianNormalMetric.hasFDerivAt_cons (x 0) (Fin.tail x)).differentiableAt
  have hpdK :
      partialDeriv i.succ adm.meanCurv x =
        ∑ j : Fin m, ∑ k : Fin m,
          (partialDeriv i (fun z => (adm.sliceMetric (x 0)).inv z j k) (Fin.tail x) *
              adm.extCurv k j x +
           adm.hInv x j k *
              partialDeriv i (fun z => adm.extCurv j k (Fin.cons (x 0) z)) (Fin.tail x)) := by
    rw [← GaussianNormalMetric.partialDeriv_comp_cons_tail i (adm.differentiableAt_meanCurv hx hg)]
    have hmean_eq : (fun z => adm.meanCurv (Fin.cons (x 0) z)) =
        fun z => ∑ j : Fin m, ∑ k : Fin m,
          (adm.sliceMetric (x 0)).inv z j k * adm.extCurv k j (Fin.cons (x 0) z) := rfl
    rw [hmean_eq]
    rw [partialDeriv_sum Finset.univ i (fun j _ => DifferentiableAt.fun_sum fun k _ =>
      ((adm.sliceMetric (x 0)).differentiableAt_inv hx_slice le_rfl hs1 j k).fun_mul (hdiffK k j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [partialDeriv_sum Finset.univ i (fun k _ =>
      ((adm.sliceMetric (x 0)).differentiableAt_inv hx_slice le_rfl hs1 j k).fun_mul (hdiffK k j))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [partialDeriv_mul i ((adm.sliceMetric (x 0)).differentiableAt_inv hx_slice le_rfl hs1 j k)
          (hdiffK k j),
        adm.sliceMetric_inv_eq (x 0) (Fin.tail x), Fin.cons_self_tail]
    congr 2
    exact partialDeriv_congr_on i (adm.sliceMetric (x 0)).isOpen_domain hx_slice fun z hz =>
      adm.extCurv_symm hz k j
  rw [hpdK]
  simp_rw [Finset.sum_add_distrib]
  have hdinv :
      ∑ j : Fin m, ∑ k : Fin m,
          partialDeriv i (fun z => (adm.sliceMetric (x 0)).inv z j k) (Fin.tail x) *
            adm.extCurv k j x =
        - (∑ j : Fin m, ∑ k : Fin m, adm.hInv x j k *
            ∑ p : Fin m, (adm.sliceMetric (x 0)).christoffel p i j (Fin.tail x) *
              adm.extCurv p k x) -
        (∑ j : Fin m, ∑ k : Fin m, adm.hInv x j k *
            ∑ p : Fin m, (adm.sliceMetric (x 0)).christoffel p i k (Fin.tail x) *
              adm.extCurv j p x) := by
    have hsplit : ∀ j k : Fin m,
        partialDeriv i (fun z => (adm.sliceMetric (x 0)).inv z j k) (Fin.tail x) *
            adm.extCurv k j x =
          - (∑ p : Fin m, (adm.sliceMetric (x 0)).christoffel j i p (Fin.tail x) *
              adm.hInv x p k * adm.extCurv k j x) -
            (∑ p : Fin m, (adm.sliceMetric (x 0)).christoffel k i p (Fin.tail x) *
              adm.hInv x j p * adm.extCurv k j x) := by
      intro j k
      rw [(adm.sliceMetric (x 0)).partialDeriv_inv_eq_christoffel hx_slice hs1 i j k]
      simp_rw [adm.sliceMetric_inv_eq (x 0) (Fin.tail x), Fin.cons_self_tail,
        sub_mul, neg_mul, Finset.sum_mul]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    congr 1
    · congr 1
      calc
        ∑ j : Fin m, ∑ k : Fin m, ∑ p : Fin m,
            (adm.sliceMetric (x 0)).christoffel j i p (Fin.tail x) *
              adm.hInv x p k * adm.extCurv k j x
          = ∑ j : Fin m, ∑ p : Fin m, ∑ k : Fin m,
              (adm.sliceMetric (x 0)).christoffel j i p (Fin.tail x) *
                adm.hInv x p k * adm.extCurv k j x :=
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ p : Fin m, ∑ j : Fin m, ∑ k : Fin m,
              (adm.sliceMetric (x 0)).christoffel j i p (Fin.tail x) *
                adm.hInv x p k * adm.extCurv k j x := Finset.sum_comm
        _ = ∑ p : Fin m, ∑ k : Fin m, ∑ j : Fin m,
              adm.hInv x p k * ((adm.sliceMetric (x 0)).christoffel j i p (Fin.tail x) *
                adm.extCurv j k x) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
            rw [adm.extCurv_symm hx k j]; ring
        _ = ∑ j : Fin m, ∑ k : Fin m, adm.hInv x j k *
              ∑ p : Fin m, (adm.sliceMetric (x 0)).christoffel p i j (Fin.tail x) *
                adm.extCurv p k x :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
              (Finset.mul_sum ..).symm
    · calc
        ∑ j : Fin m, ∑ k : Fin m, ∑ p : Fin m,
            (adm.sliceMetric (x 0)).christoffel k i p (Fin.tail x) *
              adm.hInv x j p * adm.extCurv k j x
          = ∑ j : Fin m, ∑ p : Fin m, ∑ k : Fin m,
              adm.hInv x j p * ((adm.sliceMetric (x 0)).christoffel k i p (Fin.tail x) *
                adm.extCurv j k x) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
            rw [adm.extCurv_symm hx k j]; ring
        _ = ∑ j : Fin m, ∑ k : Fin m, adm.hInv x j k *
              ∑ p : Fin m, (adm.sliceMetric (x 0)).christoffel p i k (Fin.tail x) *
                adm.extCurv j p x :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
              (Finset.mul_sum ..).symm
  rw [hdinv]
  unfold MetricField.covDerivTensor02
  simp_rw [Fin.cons_self_tail, mul_sub, Finset.sum_sub_distrib]
  ring

/-- **Full ADM Momentum constraint** (arbitrary lapse and shift, general signature `s² = 1`):
`∑ μ, G_{μ, i+1} n^μ = (\hat{∇} · K)_i - ∂_{i+1} K`. -/
theorem momentum_constraint {x : Fin (m + 1) → ℝ} (hx : x ∈ adm.domain)
    (hg : adm.toMetricField.IsSmooth 2) (i : Fin m) :
    ∑ μ : Fin (m + 1), adm.toMetricField.einstein μ i.succ x * adm.unitNormal x μ =
      (adm.sliceMetric (x 0)).divTensor02
          (fun y a b => adm.extCurv a b (Fin.cons (x 0) y)) i (Fin.tail x) -
        partialDeriv i.succ adm.meanCurv x := by
  -- Since `g_{μ, i+1} n^μ = 0`, `∑ μ, G_{μ, i+1} n^μ = ∑ μ, R_{μ, i+1} n^μ`.
  have hG_eq_R :
      ∑ μ : Fin (m + 1), adm.toMetricField.einstein μ i.succ x * adm.unitNormal x μ =
        ∑ μ : Fin (m + 1), adm.toMetricField.ricci μ i.succ x * adm.unitNormal x μ := by
    unfold MetricField.einstein
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have hzero :
        ∑ μ : Fin (m + 1),
          (1 / 2 : ℝ) * adm.toMetricField.scalarCurvature x * adm.toMetricField.val x μ i.succ *
            adm.unitNormal x μ = 0 := by
      have hfac :
          ∑ μ : Fin (m + 1),
            (1 / 2 : ℝ) * adm.toMetricField.scalarCurvature x * adm.toMetricField.val x μ i.succ *
              adm.unitNormal x μ =
          ((1 / 2 : ℝ) * adm.toMetricField.scalarCurvature x) *
            ∑ μ : Fin (m + 1), adm.toMetricField.val x μ i.succ * adm.unitNormal x μ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => by ring
      rw [hfac, adm.unitNormal_orth hx i, mul_zero]
    rw [hzero, sub_zero]
  rw [hG_eq_R]
  simp_rw [adm.ricci_eq_hInv_add_normal hx, add_mul, Finset.sum_add_distrib]
  -- The normal-normal-normal contraction vanishes by antisymmetry in the first two slots.
  have h3n :
      ∑ μ : Fin (m + 1),
        s * (∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
          adm.unitNormal x α * adm.unitNormal x β *
            adm.toMetricField.riemannLower α μ β i.succ x) * adm.unitNormal x μ = 0 := by
    have hpull :
        ∑ μ : Fin (m + 1),
          s * (∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
            adm.unitNormal x α * adm.unitNormal x β *
              adm.toMetricField.riemannLower α μ β i.succ x) * adm.unitNormal x μ =
        s * ∑ β : Fin (m + 1), ∑ α : Fin (m + 1), ∑ μ : Fin (m + 1),
          adm.unitNormal x α * adm.unitNormal x μ * adm.unitNormal x β *
            adm.toMetricField.riemannLower α μ β i.succ x := by
      rw [Finset.mul_sum]
      trans (∑ μ : Fin (m + 1), ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
        s * (adm.unitNormal x α * adm.unitNormal x μ * adm.unitNormal x β *
          adm.toMetricField.riemannLower α μ β i.succ x))
      · refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ => by ring
      · trans (∑ μ : Fin (m + 1), ∑ β : Fin (m + 1), ∑ α : Fin (m + 1),
          s * (adm.unitNormal x α * adm.unitNormal x μ * adm.unitNormal x β *
            adm.toMetricField.riemannLower α μ β i.succ x))
        · refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => (Finset.mul_sum ..).symm
    rw [hpull]
    refine mul_eq_zero_of_right s (Finset.sum_eq_zero fun β _ => ?_)
    exact sum_antisymm_eq_zero
      (fun α μ => adm.unitNormal x α * adm.unitNormal x μ * adm.unitNormal x β *
        adm.toMetricField.riemannLower α μ β i.succ x)
      (fun α μ => by rw [adm.toMetricField.riemannLower_antisymm_first hx hg α μ β i.succ]; ring)
  rw [h3n, add_zero]
  -- Apply Codazzi to the spatial contraction `∑ j k, h^{jk} ∑ μ, R_{j+1, μ, k+1, i+1} n^μ`.
  have hcod :
      ∑ μ : Fin (m + 1),
        (∑ j : Fin m, ∑ k : Fin m,
          adm.hInv x j k * adm.toMetricField.riemannLower j.succ μ k.succ i.succ x) *
          adm.unitNormal x μ =
      ∑ j : Fin m, ∑ k : Fin m, adm.hInv x j k *
        ((adm.sliceMetric (x 0)).covDerivTensor02
            (fun z a b => adm.extCurv a b (Fin.cons (x 0) z)) k j i (Fin.tail x) -
         (adm.sliceMetric (x 0)).covDerivTensor02
            (fun z a b => adm.extCurv a b (Fin.cons (x 0) z)) i j k (Fin.tail x)) := by
    calc
      ∑ μ : Fin (m + 1),
          (∑ j : Fin m, ∑ k : Fin m,
            adm.hInv x j k * adm.toMetricField.riemannLower j.succ μ k.succ i.succ x) *
            adm.unitNormal x μ
        = ∑ j : Fin m, ∑ k : Fin m, adm.hInv x j k *
            (-∑ μ : Fin (m + 1),
              adm.toMetricField.riemannLower μ j.succ k.succ i.succ x * adm.unitNormal x μ) := by
          trans (∑ μ : Fin (m + 1), ∑ j : Fin m, ∑ k : Fin m,
            adm.hInv x j k * adm.toMetricField.riemannLower j.succ μ k.succ i.succ x *
              adm.unitNormal x μ)
          · refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_mul ..
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [adm.toMetricField.riemannLower_antisymm_first hx hg j.succ μ k.succ i.succ]; ring
      _ = ∑ j : Fin m, ∑ k : Fin m, adm.hInv x j k *
            ((adm.sliceMetric (x 0)).covDerivTensor02
                (fun z a b => adm.extCurv a b (Fin.cons (x 0) z)) k j i (Fin.tail x) -
             (adm.sliceMetric (x 0)).covDerivTensor02
                (fun z a b => adm.extCurv a b (Fin.cons (x 0) z)) i j k (Fin.tail x)) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [adm.codazzi_equation hx hg j k i]; ring
  rw [hcod]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [adm.sum_hInv_covDeriv_extCurv hx hg i]
  congr 1
  unfold MetricField.divTensor02
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [adm.sliceMetric_inv_eq (x 0) (Fin.tail x), Fin.cons_self_tail]

end ADMMetric

end PseudoRiemannian
