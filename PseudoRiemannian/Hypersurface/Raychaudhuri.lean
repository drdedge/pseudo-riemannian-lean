import PseudoRiemannian.Hypersurface.Constraints

/-!
# Raychaudhuri equation for hypersurface-orthogonal geodesic congruences

In Gaussian normal coordinates `gn : GaussianNormalMetric m s` (`s² = 1`), the integral curves
of `∂_0` form a hypersurface-orthogonal (irrotational / twist-free) geodesic congruence whose
extrinsic curvature `K_{ij}` decomposes into expansion `θ = K` and trace-free shear `σ_{ij}`:

* `expansion x := gn.meanCurv x` (`θ = h^{ij} K_{ij}`)
* `shear i j x := gn.extCurv i j x - (1 / m) * gn.meanCurv x * gn.h x i j` (`σ_{ij}`)
* `shearMixed i j x := ∑ k, gn.hInv x i k * gn.shear k j x` (`σ^i_j`)
* `shearNormSq x := ∑ i j, gn.shearMixed i j x * gn.shearMixed j i x` (`σ_{ij} σ^{ij}`)

We prove (for `1 ≤ m`):
* `shear_trace_eq_zero`: `∑ i, σ^i_i = 0`,
* `extCurvNormSq_eq_shear_add_expansion`: `K_{ij} K^{ij} = σ_{ij} σ^{ij} + (1 / m) θ²`,
* **Raychaudhuri equation** (`raychaudhuri_equation`):
  `∂_0 θ = -R_{00} - (1 / m) θ² - σ_{ij} σ^{ij}`.
-/

namespace PseudoRiemannian

namespace GaussianNormalMetric

variable {m : ℕ} {s : ℝ} (gn : GaussianNormalMetric m s)

/-- Expansion scalar `θ(x) = K(x) = h^{ij} K_{ij}` of the hypersurface-orthogonal congruence. -/
noncomputable def expansion (x : Fin (m + 1) → ℝ) : ℝ :=
  gn.meanCurv x

/-- Trace-free shear tensor `σ_{ij}(x) = K_{ij}(x) - (1 / m) K(x) h_{ij}(x)` (for `1 ≤ m`). -/
noncomputable def shear (i j : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  gn.extCurv i j x - (1 / (m : ℝ)) * gn.meanCurv x * gn.h x i j

/-- Mixed shear tensor `σ^i_j(x) = ∑ k, h^{ik}(x) σ_{kj}(x)`. -/
noncomputable def shearMixed (i j : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  ∑ k : Fin m, gn.hInv x i k * gn.shear k j x

/-- Squared norm of the shear tensor `σ_{ij} σ^{ij} = ∑ i j, σ^i_j σ^j_i`. -/
noncomputable def shearNormSq (x : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, gn.shearMixed i j x * gn.shearMixed j i x

/-- Symmetry of the shear tensor `σ_{ij}(x) = σ_{ji}(x)` on `gn.domain`. -/
theorem shear_symm {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (i j : Fin m) :
    gn.shear i j x = gn.shear j i x := by
  unfold shear
  rw [gn.extCurv_symm hx i j, gn.h_symm_apply hx i j]

/-- Explicit expression for the mixed shear tensor:
`σ^i_j = K^i_j - (1 / m) K δ^i_j` on `gn.domain`. -/
theorem shearMixed_eq {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) (i j : Fin m) :
    gn.shearMixed i j x =
      gn.extCurvMixed i j x - (1 / (m : ℝ)) * gn.meanCurv x * (if i = j then 1 else 0) := by
  unfold shearMixed shear extCurvMixed
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  have h1 :
      ∑ k : Fin m, gn.hInv x i k * ((1 / (m : ℝ)) * gn.meanCurv x * gn.h x k j) =
        (1 / (m : ℝ)) * gn.meanCurv x * ∑ k : Fin m, gn.hInv x i k * gn.h x k j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1, gn.sum_hInv_mul_h hx i j]

/-- The shear tensor is trace-free: `∑ i, σ^i_i = 0` for `1 ≤ m` on `gn.domain`. -/
theorem shear_trace_eq_zero (hm : 1 ≤ m) {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) :
    ∑ i : Fin m, gn.shearMixed i i x = 0 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
  simp_rw [gn.shearMixed_eq hx, ite_true, mul_one, Finset.sum_sub_distrib]
  change gn.meanCurv x - ∑ _i : Fin m, (1 / (m : ℝ)) * gn.meanCurv x = 0
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm0]
  ring

/-- Orthogonal decomposition of the squared extrinsic curvature into shear and expansion:
`K_{ij} K^{ij} = σ_{ij} σ^{ij} + (1 / m) θ²` for `1 ≤ m` on `gn.domain`. -/
theorem extCurvNormSq_eq_shear_add_expansion (hm : 1 ≤ m)
    {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain) :
    gn.extCurvNormSq x =
      gn.shearNormSq x + (1 / (m : ℝ)) * (gn.expansion x) ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
  unfold shearNormSq expansion
  have hterm : ∀ i j : Fin m,
      gn.shearMixed i j x * gn.shearMixed j i x =
        gn.extCurvMixed i j x * gn.extCurvMixed j i x -
        (1 / (m : ℝ)) * gn.meanCurv x * (if j = i then 1 else 0) * gn.extCurvMixed i j x -
        (1 / (m : ℝ)) * gn.meanCurv x * (if i = j then 1 else 0) * gn.extCurvMixed j i x +
        ((1 / (m : ℝ)) * gn.meanCurv x) ^ 2 *
          ((if i = j then (1 : ℝ) else 0) * (if j = i then (1 : ℝ) else 0)) := by
    intro i j
    rw [gn.shearMixed_eq hx i j, gn.shearMixed_eq hx j i]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hcross1 :
      ∑ i : Fin m, ∑ j : Fin m,
          (1 / (m : ℝ)) * gn.meanCurv x * (if j = i then (1 : ℝ) else 0) * gn.extCurvMixed i j x =
        (1 / (m : ℝ)) * (gn.meanCurv x) ^ 2 := by
    have hinner : ∀ i : Fin m,
        ∑ j : Fin m,
            (1 / (m : ℝ)) * gn.meanCurv x * (if j = i then (1 : ℝ) else 0) * gn.extCurvMixed i j x =
          (1 / (m : ℝ)) * gn.meanCurv x * gn.extCurvMixed i i x := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner, ← Finset.mul_sum]
    change (1 / (m : ℝ)) * gn.meanCurv x * gn.meanCurv x = _
    ring
  have hcross2 :
      ∑ i : Fin m, ∑ j : Fin m,
          (1 / (m : ℝ)) * gn.meanCurv x * (if i = j then (1 : ℝ) else 0) * gn.extCurvMixed j i x =
        (1 / (m : ℝ)) * (gn.meanCurv x) ^ 2 := by
    have hinner : ∀ i : Fin m,
        ∑ j : Fin m,
            (1 / (m : ℝ)) * gn.meanCurv x * (if i = j then (1 : ℝ) else 0) * gn.extCurvMixed j i x =
          (1 / (m : ℝ)) * gn.meanCurv x * gn.extCurvMixed i i x := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner, ← Finset.mul_sum]
    change (1 / (m : ℝ)) * gn.meanCurv x * gn.meanCurv x = _
    ring
  have hdiag :
      ∑ i : Fin m, ∑ j : Fin m,
          ((1 / (m : ℝ)) * gn.meanCurv x) ^ 2 *
            ((if i = j then (1 : ℝ) else 0) * (if j = i then (1 : ℝ) else 0)) =
        (1 / (m : ℝ)) * (gn.meanCurv x) ^ 2 := by
    have hinner : ∀ i : Fin m,
        ∑ j : Fin m,
            ((1 / (m : ℝ)) * gn.meanCurv x) ^ 2 *
              ((if i = j then (1 : ℝ) else 0) * (if j = i then (1 : ℝ) else 0)) =
          ((1 / (m : ℝ)) * gn.meanCurv x) ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm0]
  rw [hcross1, hcross2, hdiag]
  change gn.extCurvNormSq x =
    gn.extCurvNormSq x - (1 / (m : ℝ)) * gn.meanCurv x ^ 2 -
      (1 / (m : ℝ)) * gn.meanCurv x ^ 2 + (1 / (m : ℝ)) * gn.meanCurv x ^ 2 +
      (1 / (m : ℝ)) * gn.meanCurv x ^ 2
  ring

/-- **Raychaudhuri equation** for a hypersurface-orthogonal (twist-free) geodesic congruence:
`∂_0 θ = -R_{00} - (1 / m) θ² - σ_{ij} σ^{ij}` (valid for `1 ≤ m` and arbitrary `s` with
`s² = 1`). -/
theorem raychaudhuri_equation (hm : 1 ≤ m) {x : Fin (m + 1) → ℝ} (hx : x ∈ gn.domain)
    (hg : gn.toMetricField.IsSmooth 2) :
    partialDeriv 0 gn.expansion x =
      -gn.toMetricField.ricci 0 0 x -
        (1 / (m : ℝ)) * (gn.expansion x) ^ 2 - gn.shearNormSq x := by
  have hric := gn.ricci_00_eq hx hg
  have hdecomp := gn.extCurvNormSq_eq_shear_add_expansion hm hx
  change partialDeriv 0 gn.meanCurv x = _
  linarith

end GaussianNormalMetric

end PseudoRiemannian
