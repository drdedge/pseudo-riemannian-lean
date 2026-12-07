import PseudoRiemannian.Integral.ChernGaussBonnet.MyersBoundary
import PseudoRiemannian.Integral.ChernGaussBonnet.BoxIdentity
import PseudoRiemannian.Hypersurface.Raychaudhuri
import PseudoRiemannian.Solutions.FLRW

/-!
# Myers boundary density on FLRW, expansion–shear split, and periodic box cancellation

This file proves three results building on the 4D Chern–Gauss–Bonnet and Myers–Chern boundary
formalization:

1. **General 3D Gaussian-normal expansion–shear split** (`GaussianNormalMetric`):
   decomposing `K^i_j = H δ^i_j + σ^i_j` (`H = K / 3`, `tr σ = 0`) and `R̂_{ij} = Ŝ_{ij} + (1/3) R̂ h_{ij}`:
   * `det_extCurvMixed_eq_expansion_shear`: `det K = H³ - (1/2) H σ² + det σ`,
   * `sliceEinstein_contract_extCurvUpper`: `Ĝ_{ij} K^{ij} = -(1/2) H R̂ + Ŝ_{ij} σ^{ij}`,
   * `myers_expansion_shear_split`:
     `det K - Ĝ_{ij} K^{ij} = H ((1/2) R̂ + H² - (1/2) σ²) + det σ - Ŝ_{ij} σ^{ij}`,
   * `myers_expansion_shear_split_hamiltonian` (Lorentzian `s = -1`, `C^2` metric):
     `det K - Ĝ_{ij} K^{ij} = H (G_{00} - 2 H²) + det σ - Ŝ_{ij} σ^{ij}`.

2. **Myers boundary density on an FLRW spatial slice**:
   * `flrwGaussianNormal`: packages `flrw a k ha` as a `GaussianNormalMetric 3 (-1)`,
   * `flrw_myers_density`: evaluates `8 √|det h| (det K - Ĝ_{ij} K^{ij})` on an FLRW slice to
     `8 a' (a'² + 3 k) (r² |sin θ| / √(1 - k r²))`,
   * `flrw_deriv_myers_eq_gaussBonnet`: `d/dt [8 a' (a'² + 3 k)] = a³ · (24 a'' (a'² + k) / a³)`.

3. **Periodic spatial side-flux cancellation on a coordinate box** (`OrthonormalCoframe`):
   * `integral_volDensity_gaussBonnet_box_periodic`: when the spatial face fluxes of
     `e.chernTransgression` are periodic, the box integral of `√|g| 𝒢` reduces to the temporal
     face difference alone,
   * `chernTransgression_eq_of_coframe_periodic`: local shift-periodicity of the coframe
     `e.coframe (y + v) = e.coframe y` implies equality of `e.chernTransgression` at `x + v` and `x`.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-! ### 1. General 3D Gaussian-normal expansion–shear split -/

namespace GaussianNormalMetric

variable {s : ℝ} (gn : GaussianNormalMetric 3 s)

/-- Hubble / isotropic expansion parameter `H = K / 3` of a 3D hypersurface slice. -/
noncomputable def hubbleParam (x : Fin 4 → ℝ) : ℝ :=
  gn.meanCurv x / 3

/-- Trace-free slice Ricci tensor `Ŝ_{ij} = R̂_{ij} - (1 / 3) R̂ h_{ij}` on the 3D slice. -/
noncomputable def traceFreeSliceRicci (i j : Fin 3) (x : Fin 4 → ℝ) : ℝ :=
  (gn.sliceMetric (x 0)).ricci i j (Fin.tail x) -
    (1 / 3 : ℝ) * (gn.sliceMetric (x 0)).scalarCurvature (Fin.tail x) * gn.h x i j

/-- Contravariant shear tensor `σ^{ij} = ∑ k, σ^i_k h^{kj}`. -/
noncomputable def shearUpper (i j : Fin 3) (x : Fin 4 → ℝ) : ℝ :=
  ∑ k : Fin 3, gn.shearMixed i k x * gn.hInv x k j

/-- On `gn.domain`, `K^i_j = H δ^i_j + σ^i_j`. -/
theorem extCurvMixed_eq_hubble_add_shear {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (i j : Fin 3) :
    gn.extCurvMixed i j x =
      (if i = j then gn.hubbleParam x else 0) + gn.shearMixed i j x := by
  have h := gn.shearMixed_eq hx i j
  unfold hubbleParam
  split_ifs at h ⊢ <;> norm_num at h ⊢ <;> linarith

/-- Contravariant shear symmetry identity `∑ k, h^{ik} σ^j_k = σ^{ij}` on `gn.domain`. -/
theorem sum_hInv_mul_shearMixed_eq_shearUpper {x : Fin 4 → ℝ} (hx : x ∈ gn.domain)
    (i j : Fin 3) :
    ∑ k : Fin 3, gn.hInv x i k * gn.shearMixed j k x = gn.shearUpper i j x := by
  unfold shearUpper shearMixed
  calc
    ∑ k : Fin 3, gn.hInv x i k * ∑ l : Fin 3, gn.hInv x j l * gn.shear l k x
      = ∑ k : Fin 3, ∑ l : Fin 3, gn.hInv x i k * (gn.hInv x j l * gn.shear l k x) := by
          refine Finset.sum_congr rfl fun k _ => Finset.mul_sum ..
    _ = ∑ l : Fin 3, ∑ k : Fin 3, gn.hInv x i k * (gn.hInv x j l * gn.shear l k x) :=
          Finset.sum_comm
    _ = ∑ l : Fin 3, (∑ k : Fin 3, gn.hInv x i k * gn.shear k l x) * gn.hInv x l j := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [gn.hInv_symm_apply hx j l, gn.shear_symm hx l k]
          ring

/-- Exact 3×3 determinant expansion–shear identity for `K^i_j = H δ^i_j + σ^i_j` (`tr σ = 0`):
`det K = H³ - (1 / 2) H σ² + det σ`. -/
theorem det_extCurvMixed_eq_expansion_shear {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) :
    (Matrix.of fun i j : Fin 3 => gn.extCurvMixed i j x).det =
      (gn.hubbleParam x) ^ 3 - (1 / 2 : ℝ) * gn.hubbleParam x * gn.shearNormSq x +
        (Matrix.of fun i j : Fin 3 => gn.shearMixed i j x).det := by
  have htr : gn.shearMixed 0 0 x + gn.shearMixed 1 1 x + gn.shearMixed 2 2 x = 0 := by
    have h0 := gn.shear_trace_eq_zero (by norm_num : 1 ≤ 3) hx
    simpa [Fin.sum_univ_three] using h0
  simp only [Matrix.det_fin_three, Matrix.of_apply, shearNormSq, Fin.sum_univ_three]
  simp_rw [gn.extCurvMixed_eq_hubble_add_shear hx]
  simp only [↓reduceIte,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    zero_add]
  linear_combination
    (gn.hubbleParam x ^ 2 +
      (1 / 2 : ℝ) * gn.hubbleParam x *
        (gn.shearMixed 0 0 x + gn.shearMixed 1 1 x + gn.shearMixed 2 2 x)) * htr

/-- Contraction of the 3D slice Einstein tensor `Ĝ_{ij}` with `K^{ij}`:
`∑ i j, Ĝ_{ij} K^{ij} = -(1 / 2) H R̂ + ∑ i j, Ŝ_{ij} σ^{ij}`. -/
theorem sliceEinstein_contract_extCurvUpper {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) :
    ∑ i : Fin 3, ∑ j : Fin 3,
      (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
        (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x) =
    -(1 / 2 : ℝ) * gn.hubbleParam x * (gn.sliceMetric (x 0)).scalarCurvature (Fin.tail x) +
      ∑ i : Fin 3, ∑ j : Fin 3, gn.traceFreeSliceRicci i j x * gn.shearUpper i j x := by
  let Rhat := (gn.sliceMetric (x 0)).scalarCurvature (Fin.tail x)
  let H := gn.hubbleParam x
  -- Decompose `K^{ij} = H h^{ij} + σ^{ij}`
  have hKupper : ∀ i j : Fin 3,
      ∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x =
        H * gn.hInv x i j + gn.shearUpper i j x := by
    intro i j
    simp_rw [gn.extCurvMixed_eq_hubble_add_shear hx, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single j]
      · simp [H, mul_comm]
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · exact gn.sum_hInv_mul_shearMixed_eq_shearUpper hx i j
  -- Decompose `Ĝ_{ij} = Ŝ_{ij} - (1 / 6) R̂ h_{ij}`
  have hEin : ∀ i j : Fin 3,
      (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) =
        gn.traceFreeSliceRicci i j x - (1 / 6 : ℝ) * Rhat * gn.h x i j := by
    intro i j
    unfold MetricField.einstein traceFreeSliceRicci
    have hval : (gn.sliceMetric (x 0)).val (Fin.tail x) i j = gn.h x i j := by
      change gn.h (Fin.cons (x 0) (Fin.tail x)) i j = gn.h x i j
      rw [Fin.cons_self_tail]
    rw [hval]
    dsimp only [Rhat]
    ring
  -- `∑ i j, h_{ij} h^{ij} = 3`
  have hhh : ∑ i : Fin 3, ∑ j : Fin 3, gn.h x i j * gn.hInv x i j = 3 := by
    have h1 : ∀ i : Fin 3, ∑ j : Fin 3, gn.h x i j * gn.hInv x i j = 1 := by
      intro i
      have hsum := gn.sum_h_mul_hInv hx i i
      simp only [↓reduceIte] at hsum
      rw [← hsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [gn.hInv_symm_apply hx i j]
    simp_rw [h1]
    norm_num
  -- `∑ i j, Ŝ_{ij} h^{ij} = 0`
  have hS_tr : ∑ i : Fin 3, ∑ j : Fin 3, gn.traceFreeSliceRicci i j x * gn.hInv x i j = 0 := by
    unfold traceFreeSliceRicci
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have hric : ∑ i : Fin 3, ∑ j : Fin 3,
        (gn.sliceMetric (x 0)).ricci i j (Fin.tail x) * gn.hInv x i j = Rhat := by
      dsimp only [Rhat]
      unfold MetricField.scalarCurvature
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [gn.sliceMetric_inv_eq (x 0) (Fin.tail x), Fin.cons_self_tail, mul_comm]
    have h2 : ∑ i : Fin 3, ∑ j : Fin 3,
        (1 / 3 : ℝ) * Rhat * gn.h x i j * gn.hInv x i j =
        (1 / 3 : ℝ) * Rhat * ∑ i : Fin 3, ∑ j : Fin 3, gn.h x i j * gn.hInv x i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hric, h2, hhh]
    ring
  -- `∑ i j, h_{ij} σ^{ij} = 0`
  have hsig_tr : ∑ i : Fin 3, ∑ j : Fin 3, gn.h x i j * gn.shearUpper i j x = 0 := by
    unfold shearUpper
    calc
      ∑ i : Fin 3, ∑ j : Fin 3, gn.h x i j * ∑ k : Fin 3, gn.shearMixed i k x * gn.hInv x k j
        = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            gn.h x i j * (gn.shearMixed i k x * gn.hInv x k j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.mul_sum ..
      _ = ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
            gn.shearMixed i k x * (gn.h x i j * gn.hInv x j k) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
            rw [gn.hInv_symm_apply hx k j]
            ring
      _ = ∑ i : Fin 3, ∑ k : Fin 3,
            gn.shearMixed i k x * (if i = k then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.mul_sum, gn.sum_h_mul_hInv hx i k]
      _ = ∑ i : Fin 3, gn.shearMixed i i x := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hki; simp [Ne.symm hki]
            · intro hi; exact absurd (Finset.mem_univ i) hi
      _ = 0 := gn.shear_trace_eq_zero (by norm_num : 1 ≤ 3) hx
  -- Combine all four terms
  have hexpand : ∀ i j : Fin 3,
      (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
        (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x) =
      gn.traceFreeSliceRicci i j x * gn.shearUpper i j x +
      H * (gn.traceFreeSliceRicci i j x * gn.hInv x i j) -
      (1 / 6 : ℝ) * Rhat * (gn.h x i j * gn.shearUpper i j x) -
      (1 / 6 : ℝ) * Rhat * H * (gn.h x i j * gn.hInv x i j) := by
    intro i j
    rw [hEin i j, hKupper i j]
    ring
  simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hS_tr, hsig_tr, hhh]
  dsimp only [Rhat, H]
  ring

/-- **General 3D Gaussian-normal expansion–shear split** of the Lorentzian Myers integrand
`det K - Ĝ_{ij} K^{ij}`:
`det K - Ĝ_{ij} K^{ij} = H ((1 / 2) R̂ + H² - (1 / 2) σ²) + det σ - Ŝ_{ij} σ^{ij}`. -/
theorem myers_expansion_shear_split {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) :
    (Matrix.of fun i j : Fin 3 => gn.extCurvMixed i j x).det -
      ∑ i : Fin 3, ∑ j : Fin 3,
        (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
          (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x) =
    gn.hubbleParam x *
      ((1 / 2 : ℝ) * (gn.sliceMetric (x 0)).scalarCurvature (Fin.tail x) +
        (gn.hubbleParam x) ^ 2 - (1 / 2 : ℝ) * gn.shearNormSq x) +
      (Matrix.of fun i j : Fin 3 => gn.shearMixed i j x).det -
      ∑ i : Fin 3, ∑ j : Fin 3, gn.traceFreeSliceRicci i j x * gn.shearUpper i j x := by
  rw [gn.det_extCurvMixed_eq_expansion_shear hx, gn.sliceEinstein_contract_extCurvUpper hx]
  ring

/-- **Hamiltonian-constraint form of the 3D Lorentzian Myers expansion–shear split**:
for a `C^2` Lorentzian Gaussian-normal metric (`s = -1`), eliminating `R̂` and `σ²` via the
Hamiltonian constraint `G_{00} = (1 / 2) (R̂ + K² - K_{ij} K^{ij}) = (1 / 2) R̂ + 3 H² - (1 / 2) σ²`
yields `det K - Ĝ_{ij} K^{ij} = H (G_{00} - 2 H²) + det σ - Ŝ_{ij} σ^{ij}`. -/
theorem myers_expansion_shear_split_hamiltonian (gn : GaussianNormalMetric 3 (-1))
    {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (hg : gn.toMetricField.IsSmooth 2) :
    (Matrix.of fun i j : Fin 3 => gn.extCurvMixed i j x).det -
      ∑ i : Fin 3, ∑ j : Fin 3,
        (gn.sliceMetric (x 0)).einstein i j (Fin.tail x) *
          (∑ k : Fin 3, gn.hInv x i k * gn.extCurvMixed j k x) =
    gn.hubbleParam x * (gn.toMetricField.einstein 0 0 x - 2 * (gn.hubbleParam x) ^ 2) +
      (Matrix.of fun i j : Fin 3 => gn.shearMixed i j x).det -
      ∑ i : Fin 3, ∑ j : Fin 3, gn.traceFreeSliceRicci i j x * gn.shearUpper i j x := by
  rw [gn.myers_expansion_shear_split hx]
  have hHam := gn.hamiltonian_constraint hx hg
  have hNorm := gn.extCurvNormSq_eq_shear_add_expansion (by norm_num : 1 ≤ 3) hx
  have hExp : gn.expansion x = 3 * gn.hubbleParam x := by
    unfold expansion hubbleParam; ring
  have hMean : gn.meanCurv x = 3 * gn.hubbleParam x := by
    unfold hubbleParam; ring
  have hinner :
      (1 / 2 : ℝ) * (gn.sliceMetric (x 0)).scalarCurvature (Fin.tail x) +
        (gn.hubbleParam x) ^ 2 - (1 / 2 : ℝ) * gn.shearNormSq x =
      gn.toMetricField.einstein 0 0 x - 2 * (gn.hubbleParam x) ^ 2 := by
    rw [hHam, hNorm, hExp, hMean]
    norm_num
    ring
  rw [hinner]

end GaussianNormalMetric

/-! ### 2. Myers boundary density on an FLRW spatial slice -/

section FLRWMyers

private lemma metricField_eq_of_domain_val {n : ℕ} {g₁ g₂ : MetricField n}
    (hdom : g₁.domain = g₂.domain) (hval : g₁.val = g₂.val) : g₁ = g₂ := by
  cases g₁; cases g₂; cases hdom; cases hval; rfl

/-- The 4D FLRW metric packaged as a Lorentzian `GaussianNormalMetric 3 (-1)`. -/
noncomputable def flrwGaussianNormal (a : ℝ → ℝ) (k : ℝ) (ha : ContDiff ℝ 2 a) :
    GaussianNormalMetric 3 (-1) where
  hs := by norm_num
  domain := flrwDomain a k
  isOpen_domain := isOpen_flrwDomain ha.continuous k
  h := fun x => Matrix.diagonal fun i : Fin 3 => (flrwDiag a k ha).diag i.succ x
  h_symm := fun _ _ => Matrix.isSymm_diagonal _
  h_det_ne_zero := fun x hx => by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (flrwDiag a k ha).diag_ne_zero x hx i.succ

/-- The ambient `MetricField 4` of `flrwGaussianNormal a k ha` coincides with `flrw a k ha`. -/
theorem flrwGaussianNormal_toMetricField (a : ℝ → ℝ) (k : ℝ) (ha : ContDiff ℝ 2 a) :
    (flrwGaussianNormal a k ha).toMetricField = flrw a k ha := by
  refine metricField_eq_of_domain_val rfl ?_
  funext x μ ν
  change GaussianNormalMetric.blockMatrix (-1 : ℝ)
      (Matrix.diagonal fun i : Fin 3 => (flrwDiag a k ha).diag i.succ x) μ ν =
    Matrix.diagonal (fun i : Fin 4 => (flrwDiag a k ha).diag i x) μ ν
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · simp [GaussianNormalMetric.blockMatrix, flrwDiag_diag_0]
  · simp [GaussianNormalMetric.blockMatrix, Matrix.diagonal_apply, (Fin.succ_ne_zero j).symm]
  · simp [GaussianNormalMetric.blockMatrix, Matrix.diagonal_apply, Fin.succ_ne_zero i]
  · simp [GaussianNormalMetric.blockMatrix, Matrix.diagonal_apply]

/-- Mixed extrinsic curvature of an FLRW slice: `K^i_j = (a' / a) δ^i_j`. -/
theorem flrwGaussianNormal_extCurvMixed {a : ℝ → ℝ} {k : ℝ} {ha : ContDiff ℝ 2 a}
    {x : Fin 4 → ℝ} (hx : x ∈ (flrwGaussianNormal a k ha).domain) (i j : Fin 3) :
    (flrwGaussianNormal a k ha).extCurvMixed i j x =
      if i = j then deriv a (x 0) / a (x 0) else 0 := by
  rw [← (flrwGaussianNormal a k ha).christoffel_i0j hx i j, flrwGaussianNormal_toMetricField]
  have hx' : x ∈ flrwDomain a k := hx
  fin_cases i <;> fin_cases j <;> simp only [↓reduceIte]
  · exact flrw_christoffel_101 hx'
  · exact flrw_christoffel_all_ne hx' (by decide) (by decide) (by decide)
  · exact flrw_christoffel_all_ne hx' (by decide) (by decide) (by decide)
  · exact flrw_christoffel_all_ne hx' (by decide) (by decide) (by decide)
  · exact flrw_christoffel_202 hx'
  · exact flrw_christoffel_all_ne hx' (by decide) (by decide) (by decide)
  · exact flrw_christoffel_all_ne hx' (by decide) (by decide) (by decide)
  · exact flrw_christoffel_all_ne hx' (by decide) (by decide) (by decide)
  · exact flrw_christoffel_303 hx'

/-- Hubble parameter of an FLRW slice: `H = a' / a`. -/
theorem flrwGaussianNormal_hubbleParam {a : ℝ → ℝ} {k : ℝ} {ha : ContDiff ℝ 2 a}
    {x : Fin 4 → ℝ} (hx : x ∈ (flrwGaussianNormal a k ha).domain) :
    (flrwGaussianNormal a k ha).hubbleParam x = deriv a (x 0) / a (x 0) := by
  unfold GaussianNormalMetric.hubbleParam GaussianNormalMetric.meanCurv
  simp_rw [flrwGaussianNormal_extCurvMixed hx]
  simp only [↓reduceIte, Fin.sum_univ_three]
  ring

/-- The FLRW slice is shear-free: `σ^i_j = 0`. -/
theorem flrwGaussianNormal_shearMixed {a : ℝ → ℝ} {k : ℝ} {ha : ContDiff ℝ 2 a}
    {x : Fin 4 → ℝ} (hx : x ∈ (flrwGaussianNormal a k ha).domain) (i j : Fin 3) :
    (flrwGaussianNormal a k ha).shearMixed i j x = 0 := by
  have h := (flrwGaussianNormal a k ha).extCurvMixed_eq_hubble_add_shear hx i j
  rw [flrwGaussianNormal_extCurvMixed hx i j, flrwGaussianNormal_hubbleParam hx] at h
  linarith

/-- Spatial volume density of an FLRW slice with `0 < a (x 0)`:
`√|det h| = a(t)³ r² |sin θ| / √(1 - k r²)`. -/
theorem flrwGaussianNormal_slice_volDensity {a : ℝ → ℝ} {k : ℝ} {ha : ContDiff ℝ 2 a}
    {x : Fin 4 → ℝ} (hx : x ∈ (flrwGaussianNormal a k ha).domain) (ha_pos : 0 < a (x 0)) :
    ((flrwGaussianNormal a k ha).sliceMetric (x 0)).volDensity (Fin.tail x) =
      a (x 0) ^ 3 * ((x 1) ^ 2 * |Real.sin (x 2)| / Real.sqrt (1 - k * (x 1) ^ 2)) := by
  rcases hx with ⟨_, hkr, hr, _⟩
  unfold MetricField.volDensity
  have hval : ((flrwGaussianNormal a k ha).sliceMetric (x 0)).val (Fin.tail x) =
      (flrwGaussianNormal a k ha).h x := by
    change (flrwGaussianNormal a k ha).h (Fin.cons (x 0) (Fin.tail x)) =
      (flrwGaussianNormal a k ha).h x
    rw [Fin.cons_self_tail]
  rw [hval]
  change Real.sqrt |(Matrix.diagonal fun i : Fin 3 => (flrwDiag a k ha).diag i.succ x).det| = _
  rw [Matrix.det_diagonal, Fin.prod_univ_three]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = 3 by decide,
    flrwDiag_diag_1, flrwDiag_diag_2, flrwDiag_diag_3]
  have hsq_pos : 0 < Real.sqrt (1 - k * (x 1) ^ 2) := Real.sqrt_pos.mpr hkr
  have hnonneg :
      0 ≤ a (x 0) ^ 3 * ((x 1) ^ 2 * |Real.sin (x 2)| / Real.sqrt (1 - k * (x 1) ^ 2)) :=
    mul_nonneg (pow_nonneg ha_pos.le 3)
      (div_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _)) hsq_pos.le)
  have hdet_eq :
      (a (x 0) ^ 2 / (1 - k * (x 1) ^ 2)) * (a (x 0) ^ 2 * (x 1) ^ 2) *
        (a (x 0) ^ 2 * (x 1) ^ 2 * Real.sin (x 2) ^ 2) =
      (a (x 0) ^ 3 * ((x 1) ^ 2 * |Real.sin (x 2)| / Real.sqrt (1 - k * (x 1) ^ 2))) ^ 2 := by
    rw [mul_pow, div_pow, mul_pow, sq_abs, Real.sq_sqrt hkr.le]
    ring
  rw [hdet_eq, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq hnonneg]

/-- **Myers boundary density on an FLRW spatial cut**:
for `x ∈ (flrwGaussianNormal a k ha).domain` with `0 < a (x 0)`,
`8 √|det h| (det K - Ĝ_{ij} K^{ij}) = 8 a' (a'² + 3 k) (r² |sin θ| / √(1 - k r²))`. -/
theorem flrw_myers_density {a : ℝ → ℝ} {k : ℝ} {ha : ContDiff ℝ 2 a}
    {x : Fin 4 → ℝ} (hx : x ∈ (flrwGaussianNormal a k ha).domain) (ha_pos : 0 < a (x 0)) :
    8 * ((flrwGaussianNormal a k ha).sliceMetric (x 0)).volDensity (Fin.tail x) *
      ((Matrix.of fun i j : Fin 3 => (flrwGaussianNormal a k ha).extCurvMixed i j x).det -
        ∑ i : Fin 3, ∑ j : Fin 3,
          ((flrwGaussianNormal a k ha).sliceMetric (x 0)).einstein i j (Fin.tail x) *
            (∑ l : Fin 3, (flrwGaussianNormal a k ha).hInv x i l *
              (flrwGaussianNormal a k ha).extCurvMixed j l x)) =
    8 * deriv a (x 0) * (deriv a (x 0) ^ 2 + 3 * k) *
      ((x 1) ^ 2 * |Real.sin (x 2)| / Real.sqrt (1 - k * (x 1) ^ 2)) := by
  have hg2 : (flrwGaussianNormal a k ha).toMetricField.IsSmooth 2 := by
    rw [flrwGaussianNormal_toMetricField]
    exact flrw_isSmooth ha
  rw [(flrwGaussianNormal a k ha).myers_expansion_shear_split_hamiltonian hx hg2,
      flrwGaussianNormal_slice_volDensity hx ha_pos,
      flrwGaussianNormal_hubbleParam hx,
      flrwGaussianNormal_toMetricField,
      flrw_einstein_00 hx]
  have hdet0 : (Matrix.of fun i j : Fin 3 => (flrwGaussianNormal a k ha).shearMixed i j x).det = 0 := by
    have hmat : (Matrix.of fun i j : Fin 3 => (flrwGaussianNormal a k ha).shearMixed i j x) = 0 := by
      ext i j; exact flrwGaussianNormal_shearMixed hx i j
    rw [hmat, Matrix.det_zero]
  have hsig0 : ∑ i : Fin 3, ∑ j : Fin 3,
      (flrwGaussianNormal a k ha).traceFreeSliceRicci i j x *
        (flrwGaussianNormal a k ha).shearUpper i j x = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have hsu : (flrwGaussianNormal a k ha).shearUpper i j x = 0 := by
      unfold GaussianNormalMetric.shearUpper
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [flrwGaussianNormal_shearMixed hx i l, zero_mul]
    rw [hsu, mul_zero]
  rw [hdet0, hsig0, add_zero, sub_zero]
  have ha0 : a (x 0) ≠ 0 := ne_of_gt ha_pos
  field_simp [ha0]
  ring

/-- **Time derivative of the FLRW Myers boundary density equals the FLRW Gauss–Bonnet density
times `a(t)³`**:
`d/dt [8 a'(t) (a'(t)² + 3 k)] = a(t)³ · (24 a''(t) (a'(t)² + k) / a(t)³)`. -/
theorem flrw_deriv_myers_eq_gaussBonnet {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (k t : ℝ)
    (hat : a t ≠ 0) :
    deriv (fun s => 8 * deriv a s * (deriv a s ^ 2 + 3 * k)) t =
      a t ^ 3 * (24 * iteratedDeriv 2 a t * (deriv a t ^ 2 + k) / a t ^ 3) := by
  have hda : DifferentiableAt ℝ (deriv a) t := by
    have h1 : ContDiff ℝ 1 (deriv a) := (contDiff_succ_iff_deriv.mp ha).2.2
    exact (h1.differentiable one_ne_zero).differentiableAt
  have hd : HasDerivAt (fun s => 8 * deriv a s * (deriv a s ^ 2 + 3 * k))
      (8 * deriv (deriv a) t * (deriv a t ^ 2 + 3 * k) +
        8 * deriv a t * (2 * deriv a t ^ (2 - 1) * deriv (deriv a) t + 0)) t := by
    exact (hda.hasDerivAt.const_mul 8).mul ((hda.hasDerivAt.pow 2).add (hasDerivAt_const t (3 * k)))
  rw [hd.deriv, iteratedDeriv_succ, iteratedDeriv_one]
  field_simp [hat]
  ring

end FLRWMyers

/-! ### 3. Periodic spatial side-flux cancellation on a coordinate box -/

namespace OrthonormalCoframe

/-- **Periodic spatial side-flux cancellation on a coordinate box**:
for a `C^3` orthonormal coframe `e` with positive determinant on `Set.Icc a b ⊆ g.domain`,
if the spatial face components `e.chernTransgression · i.succ` agree on opposite spatial faces
(`x_{i+1} = b_{i+1}` and `x_{i+1} = a_{i+1}`), then the box integral of `√|g| 𝒢` reduces to
the temporal face difference alone. -/
theorem integral_volDensity_gaussBonnet_box_periodic {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {a b : Fin 4 → ℝ} (hab : ∀ μ : Fin 4, a μ ≤ b μ)
    (hbox : Set.Icc a b ⊆ g.domain) (he : e.IsSmooth 3)
    (hdet : ∀ x ∈ Set.Icc a b, 0 < (e.coframe x).det)
    (hper : ∀ (i : Fin 3) (y : Fin 3 → ℝ),
      y ∈ Set.Icc (a ∘ i.succ.succAbove) (b ∘ i.succ.succAbove) →
      e.chernTransgression (i.succ.insertNth (b i.succ) y) i.succ =
        e.chernTransgression (i.succ.insertNth (a i.succ) y) i.succ) :
    (∫ x in Set.Icc a b, g.volDensity x * g.gaussBonnetDensity x) =
      (∫ y in Set.Icc (a ∘ (0 : Fin 4).succAbove) (b ∘ (0 : Fin 4).succAbove),
          e.chernTransgression ((0 : Fin 4).insertNth (b 0) y) 0) -
      (∫ y in Set.Icc (a ∘ (0 : Fin 4).succAbove) (b ∘ (0 : Fin 4).succAbove),
          e.chernTransgression ((0 : Fin 4).insertNth (a 0) y) 0) := by
  rw [e.integral_volDensity_gaussBonnet_box hab hbox he hdet, Fin.sum_univ_succ]
  have hzero : ∑ i : Fin 3,
      ((∫ y in Set.Icc (a ∘ i.succ.succAbove) (b ∘ i.succ.succAbove),
          e.chernTransgression (i.succ.insertNth (b i.succ) y) i.succ) -
       (∫ y in Set.Icc (a ∘ i.succ.succAbove) (b ∘ i.succ.succAbove),
          e.chernTransgression (i.succ.insertNth (a i.succ) y) i.succ)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have heq :
        (∫ y in Set.Icc (a ∘ i.succ.succAbove) (b ∘ i.succ.succAbove),
            e.chernTransgression (i.succ.insertNth (b i.succ) y) i.succ) =
        (∫ y in Set.Icc (a ∘ i.succ.succAbove) (b ∘ i.succ.succAbove),
            e.chernTransgression (i.succ.insertNth (a i.succ) y) i.succ) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y hy => hper i y hy
    rw [heq, sub_self]
  rw [hzero, add_zero]

private lemma partialDeriv_comp_add_right {n : ℕ} (μ : Fin n) (f : (Fin n → ℝ) → ℝ)
    (x v : Fin n → ℝ) :
    partialDeriv μ (fun y => f (y + v)) x = partialDeriv μ f (x + v) := by
  unfold partialDeriv
  rw [fderiv_comp_add_right]

private lemma partialDeriv_eq_of_eventuallyEq_shift {n : ℕ} (μ : Fin n)
    {f : (Fin n → ℝ) → ℝ} {x v : Fin n → ℝ}
    (h : ∀ᶠ y in nhds x, f (y + v) = f y) :
    partialDeriv μ f (x + v) = partialDeriv μ f x := by
  rw [← partialDeriv_comp_add_right μ f x v]
  unfold partialDeriv
  rw [Filter.EventuallyEq.fderiv_eq h]

/-- **Sufficient condition for face periodicity of the Chern transgression**:
if `x, x + v ∈ g.domain` and the coframe is locally shift-periodic by `v` near `x`
(`∀ᶠ y in nhds x, e.coframe (y + v) = e.coframe y`), then `e.chernTransgression (x + v) μ =
e.chernTransgression x μ`. -/
theorem chernTransgression_eq_of_coframe_periodic {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {x v : Fin 4 → ℝ}
    (hx : x ∈ g.domain) (hxv : x + v ∈ g.domain)
    (hper : ∀ᶠ y in nhds x, e.coframe (y + v) = e.coframe y) (μ : Fin 4) :
    e.chernTransgression (x + v) μ = e.chernTransgression x μ := by
  have hdom1 : ∀ᶠ y in nhds x, y ∈ g.domain := g.isOpen_domain.mem_nhds hx
  have hdom2 : ∀ᶠ y in nhds x, y + v ∈ g.domain :=
    (continuousAt_id.add continuousAt_const).preimage_mem_nhds (g.isOpen_domain.mem_nhds hxv)
  have hbase : ∀ᶠ y in nhds x, y ∈ g.domain ∧ y + v ∈ g.domain ∧ e.coframe (y + v) = e.coframe y :=
    hdom1.and (hdom2.and hper)
  have hframe : ∀ᶠ y in nhds x, e.frame (y + v) = e.frame y := by
    filter_upwards [hper] with y hy
    unfold frame
    rw [hy]
  have hval : ∀ᶠ y in nhds x, g.val (y + v) = g.val y := by
    filter_upwards [hbase] with y ⟨hy1, hy2, hyc⟩
    rw [e.metric_matrix_eq hy2, e.metric_matrix_eq hy1, hyc]
  have hinv : ∀ᶠ y in nhds x, g.inv (y + v) = g.inv y := by
    filter_upwards [hval] with y hy
    unfold MetricField.inv
    rw [hy]
  have hchr : ∀ ρ α β : Fin 4, ∀ᶠ y in nhds x,
      g.christoffel ρ α β (y + v) = g.christoffel ρ α β y := by
    intro ρ α β
    filter_upwards [hinv, hval.eventually_nhds] with y hyinv hyval
    unfold MetricField.christoffel MetricField.christoffelLower
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h1 : partialDeriv α (fun z => g.val z β σ) (y + v) =
        partialDeriv α (fun z => g.val z β σ) y :=
      partialDeriv_eq_of_eventuallyEq_shift α (hyval.mono fun z hz => by rw [hz])
    have h2 : partialDeriv β (fun z => g.val z α σ) (y + v) =
        partialDeriv β (fun z => g.val z α σ) y :=
      partialDeriv_eq_of_eventuallyEq_shift β (hyval.mono fun z hz => by rw [hz])
    have h3 : partialDeriv σ (fun z => g.val z α β) (y + v) =
        partialDeriv σ (fun z => g.val z α β) y :=
      partialDeriv_eq_of_eventuallyEq_shift σ (hyval.mono fun z hz => by rw [hz])
    rw [hyinv, h1, h2, h3]
  have hconn : ∀ a b ν : Fin 4, ∀ᶠ y in nhds x,
      e.connForm a b ν (y + v) = e.connForm a b ν y := by
    intro a b ν
    have hchr_all : ∀ᶠ y in nhds x, ∀ ρ σ : Fin 4,
        g.christoffel ρ ν σ (y + v) = g.christoffel ρ ν σ y := by
      rw [Filter.eventually_all]
      intro ρ
      rw [Filter.eventually_all]
      intro σ
      exact hchr ρ ν σ
    filter_upwards [hper, hframe, hframe.eventually_nhds, hchr_all] with y hyc hyf hyf_nhds hychr
    unfold connForm
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hdf : partialDeriv ν (fun z => e.frame z ρ b) (y + v) =
        partialDeriv ν (fun z => e.frame z ρ b) y :=
      partialDeriv_eq_of_eventuallyEq_shift ν (hyf_nhds.mono fun z hz => by rw [hz])
    have hsum : ∑ σ : Fin 4, g.christoffel ρ ν σ (y + v) * e.frame (y + v) σ b =
        ∑ σ : Fin 4, g.christoffel ρ ν σ y * e.frame y σ b :=
      Finset.sum_congr rfl fun σ _ => by rw [hychr ρ σ, hyf]
    rw [hyc, hdf, hsum]
  have hconn_at : ∀ a b ν : Fin 4, e.connForm a b ν (x + v) = e.connForm a b ν x :=
    fun a b ν => (hconn a b ν).self_of_nhds
  have hcurv_at : ∀ c d ρ σ : Fin 4, e.curvForm c d ρ σ (x + v) = e.curvForm c d ρ σ x := by
    intro c d ρ σ
    unfold curvForm
    rw [partialDeriv_eq_of_eventuallyEq_shift ρ (hconn c d σ),
        partialDeriv_eq_of_eventuallyEq_shift σ (hconn c d ρ)]
    simp_rw [hconn_at]
  unfold chernTransgression
  simp_rw [hconn_at, hcurv_at]

end OrthonormalCoframe

end PseudoRiemannian
