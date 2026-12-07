import PseudoRiemannian.Matter.StressEnergy
import PseudoRiemannian.Hypersurface.LapseCurvature
import PseudoRiemannian.Hypersurface.LapseCosmology
import PseudoRiemannian.Solutions.FLRW
import PseudoRiemannian.Solutions.KantowskiSachs
import PseudoRiemannian.Solutions.BianchiKasner

/-!
# Cosmological Matter Equations: Continuity, Klein–Gordon, and Multi-Component Friedmann

This file develops matter dynamics on Lorentzian `LapseMetric m (-1)` spacetimes and specializes
to FLRW, Kantowski–Sachs, and Bianchi I cosmologies (both with general lapse `N(t)` and unit lapse):

1. **General Lorentzian `LapseMetric m (-1)` helpers**:
   * `LapseMetric.divTensor02_comovingFluid_zero` and `LapseMetric.divTensor02_comovingFluid_zero_iff`:
     `(∇ · T)_0 = -(ρ' + N K (ρ + p))` for a comoving perfect fluid with `ρ(t), p(t)`.
   * `LapseMetric.dAlembertian_homogeneous`:
     `□φ = -(1 / N²) (f'' + (N K - ∂_0 N / N) f')` for a homogeneous scalar field `φ(x) = f(x 0)`.
2. **Continuity equations** (`flrwLapse_continuity_iff`, `flrw_continuity_iff`,
   `ksLapse_continuity_iff`, `ks_continuity_iff`, `bianchiILapse_continuity_iff`,
   `bianchiI_continuity_iff`).
3. **Klein–Gordon operator & equations** (`flrwLapse_dAlembertian`, `flrwLapse_kleinGordon_iff`,
   `flrw_dAlembertian`, `flrw_kleinGordon_iff`, `ksLapse_dAlembertian`, `ks_dAlembertian`,
   `ks_kleinGordon_iff`, `bianchiILapse_dAlembertian`, `bianchiI_dAlembertian`,
   `bianchiI_kleinGordon_iff`).
4. **Multi-component perfect fluids & Friedmann equations with lapse `N(t)`**:
   * `FluidComponent`, `MetricField.multiFluidStress`, `MetricField.multiFluidStress_eq_perfectFluidStress`.
   * `flrwLapse_einstein_spatial`, `flrwLapse_einstein_offdiag`.
   * `flrwLapse_friedmann_iff`, `flrwLapse_friedmann_list_iff`, `flrw_friedmann_list_iff`.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-! ### 1. General Lorentzian `LapseMetric m (-1)` continuity & Klein–Gordon helpers -/

namespace LapseMetric

variable {m : ℕ} (lm : LapseMetric m (-1))

/-- The `00` component of a comoving perfect fluid stress-energy tensor on a Lorentzian
`LapseMetric m (-1)` is `T_{00} = ρ N²`. -/
theorem perfectFluidStress_comovingUnit_00 {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (ρ p : (Fin (m + 1) → ℝ) → ℝ) :
    lm.toMetricField.perfectFluidStress ρ p lm.comovingUnit 0 0 x = ρ x * lm.N x ^ 2 := by
  unfold MetricField.perfectFluidStress
  rw [lm.lowerVec_comovingUnit_zero hx, toMetricField_val_00]
  ring

/-- The `0, i+1` component of a comoving perfect fluid stress-energy tensor vanishes. -/
theorem perfectFluidStress_comovingUnit_0i (x : Fin (m + 1) → ℝ)
    (ρ p : (Fin (m + 1) → ℝ) → ℝ) (i : Fin m) :
    lm.toMetricField.perfectFluidStress ρ p lm.comovingUnit 0 i.succ x = 0 := by
  unfold MetricField.perfectFluidStress
  rw [lm.lowerVec_comovingUnit_succ x i, toMetricField_val_0i]
  ring

/-- The `i+1, 0` component of a comoving perfect fluid stress-energy tensor vanishes. -/
theorem perfectFluidStress_comovingUnit_i0 (x : Fin (m + 1) → ℝ)
    (ρ p : (Fin (m + 1) → ℝ) → ℝ) (i : Fin m) :
    lm.toMetricField.perfectFluidStress ρ p lm.comovingUnit i.succ 0 x = 0 := by
  unfold MetricField.perfectFluidStress
  rw [lm.lowerVec_comovingUnit_succ x i, toMetricField_val_i0]
  ring

/-- The spatial `i+1, j+1` component of a comoving perfect fluid stress-energy tensor is
`T_{i+1, j+1} = p h_{ij}`. -/
theorem perfectFluidStress_comovingUnit_ij (x : Fin (m + 1) → ℝ)
    (ρ p : (Fin (m + 1) → ℝ) → ℝ) (i j : Fin m) :
    lm.toMetricField.perfectFluidStress ρ p lm.comovingUnit i.succ j.succ x =
      p x * lm.h x i j := by
  unfold MetricField.perfectFluidStress
  rw [lm.lowerVec_comovingUnit_succ x i, lm.lowerVec_comovingUnit_succ x j, toMetricField_val_ij]
  ring

/-- Time component of the covariant divergence of a comoving perfect fluid stress-energy tensor
on any `C^1` Lorentzian `LapseMetric m (-1)` with `ρ, p` depending only on `t = x 0`:
`(∇ · T)_0 = -(ρ'(x 0) + N(x) K(x) (ρ(x 0) + p(x 0)))`. -/
theorem divTensor02_comovingFluid_zero {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 1) {ρ p : ℝ → ℝ} (hρ : DifferentiableAt ℝ ρ (x 0)) :
    lm.toMetricField.divTensor02
        (fun y a b => lm.toMetricField.perfectFluidStress
          (fun z => ρ (z 0)) (fun z => p (z 0)) lm.comovingUnit a b y) 0 x =
      -(deriv ρ (x 0) + lm.N x * lm.meanCurv x * (ρ (x 0) + p (x 0))) := by
  have hN : lm.N x ≠ 0 := lm.N_ne_zero hx
  have hN_diff : DifferentiableAt ℝ lm.N x := lm.differentiableAt_N hx le_rfl hg
  have hρ_comp : DifferentiableAt ℝ (fun y : Fin (m + 1) → ℝ => ρ (y 0)) x :=
    hρ.comp x (differentiableAt_apply 0 x)
  have hNsq_diff : DifferentiableAt ℝ (fun y : Fin (m + 1) → ℝ => lm.N y ^ 2) x := hN_diff.pow 2
  -- Compute `∇_0 T_{00} = ρ'(x 0) N(x)^2`
  have hcov00 :
      lm.toMetricField.covDerivTensor02
        (fun y a b => lm.toMetricField.perfectFluidStress
          (fun z => ρ (z 0)) (fun z => p (z 0)) lm.comovingUnit a b y) 0 0 0 x =
      deriv ρ (x 0) * lm.N x ^ 2 := by
    unfold MetricField.covDerivTensor02
    have hpd00 :
        partialDeriv 0 (fun y => lm.toMetricField.perfectFluidStress
          (fun z => ρ (z 0)) (fun z => p (z 0)) lm.comovingUnit 0 0 y) x =
        deriv ρ (x 0) * lm.N x ^ 2 + 2 * ρ (x 0) * lm.N x * partialDeriv 0 lm.N x := by
      rw [partialDeriv_congr_on 0 lm.isOpen_domain hx
        (fun y hy => lm.perfectFluidStress_comovingUnit_00 hy _ _)]
      rw [partialDeriv_mul 0 hρ_comp hNsq_diff]
      have hpdρ : partialDeriv 0 (fun y : Fin (m + 1) → ℝ => ρ (y 0)) x = deriv ρ (x 0) := by
        simpa using partialDeriv_comp_coord (n := m + 1) 0 0 hρ
      have hpdNsq : partialDeriv 0 (fun y => lm.N y ^ 2) x = 2 * lm.N x * partialDeriv 0 lm.N x := by
        have hsq : (fun y => lm.N y ^ 2) = fun y => lm.N y * lm.N y := by ext y; ring
        rw [hsq, partialDeriv_mul 0 hN_diff hN_diff]
        ring
      rw [hpdρ, hpdNsq]
      ring
    have hsum1 :
        ∑ σ : Fin (m + 1), lm.toMetricField.christoffel σ 0 0 x *
          lm.toMetricField.perfectFluidStress (fun z => ρ (z 0)) (fun z => p (z 0))
            lm.comovingUnit σ 0 x =
        partialDeriv 0 lm.N x * lm.N x * ρ (x 0) := by
      rw [Fin.sum_univ_succ]
      simp only [lm.perfectFluidStress_comovingUnit_i0, mul_zero, Finset.sum_const_zero, add_zero,
        lm.christoffel_000 hx hg, lm.perfectFluidStress_comovingUnit_00 hx]
      field_simp [hN]
    have hsum2 :
        ∑ σ : Fin (m + 1), lm.toMetricField.christoffel σ 0 0 x *
          lm.toMetricField.perfectFluidStress (fun z => ρ (z 0)) (fun z => p (z 0))
            lm.comovingUnit 0 σ x =
        partialDeriv 0 lm.N x * lm.N x * ρ (x 0) := by
      rw [Fin.sum_univ_succ]
      simp only [lm.perfectFluidStress_comovingUnit_0i, mul_zero, Finset.sum_const_zero, add_zero,
        lm.christoffel_000 hx hg, lm.perfectFluidStress_comovingUnit_00 hx]
      field_simp [hN]
    rw [hpd00, hsum1, hsum2]
    ring
  -- Compute `∇_{j+1} T_{i+1, 0} = -(ρ(x 0) + p(x 0)) N(x) K_{ij}(x)`
  have hcov_ij : ∀ i j : Fin m,
      lm.toMetricField.covDerivTensor02
        (fun y a b => lm.toMetricField.perfectFluidStress
          (fun z => ρ (z 0)) (fun z => p (z 0)) lm.comovingUnit a b y) j.succ i.succ 0 x =
      -(ρ (x 0) + p (x 0)) * lm.N x * lm.extCurv i j x := by
    intro i j
    unfold MetricField.covDerivTensor02
    have hpd0 :
        partialDeriv j.succ (fun y => lm.toMetricField.perfectFluidStress
          (fun z => ρ (z 0)) (fun z => p (z 0)) lm.comovingUnit i.succ 0 y) x = 0 := by
      have hconst : (fun y => lm.toMetricField.perfectFluidStress
          (fun z => ρ (z 0)) (fun z => p (z 0)) lm.comovingUnit i.succ 0 y) = fun _ => 0 := by
        ext y; exact lm.perfectFluidStress_comovingUnit_i0 y _ _ i
      rw [hconst]
      exact partialDeriv_const j.succ 0 x
    have hsum1 :
        ∑ σ : Fin (m + 1), lm.toMetricField.christoffel σ j.succ i.succ x *
          lm.toMetricField.perfectFluidStress (fun z => ρ (z 0)) (fun z => p (z 0))
            lm.comovingUnit σ 0 x =
        ρ (x 0) * lm.N x * lm.extCurv i j x := by
      rw [Fin.sum_univ_succ]
      simp only [lm.perfectFluidStress_comovingUnit_i0, mul_zero, Finset.sum_const_zero, add_zero,
        lm.christoffel_0ij hx j i, lm.perfectFluidStress_comovingUnit_00 hx,
        lm.extCurv_symm hx j i]
      field_simp [hN]
    have hsum2 :
        ∑ σ : Fin (m + 1), lm.toMetricField.christoffel σ j.succ 0 x *
          lm.toMetricField.perfectFluidStress (fun z => ρ (z 0)) (fun z => p (z 0))
            lm.comovingUnit i.succ σ x =
        p (x 0) * lm.N x * lm.extCurv i j x := by
      rw [Fin.sum_univ_succ, lm.perfectFluidStress_comovingUnit_i0, mul_zero, zero_add]
      calc
        ∑ k : Fin m, lm.toMetricField.christoffel k.succ j.succ 0 x *
            lm.toMetricField.perfectFluidStress (fun z => ρ (z 0)) (fun z => p (z 0))
              lm.comovingUnit i.succ k.succ x
          = p (x 0) * lm.N x * ∑ k : Fin m, lm.h x i k * lm.extCurvMixed k j x := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [lm.christoffel_ij0 hx k j, lm.perfectFluidStress_comovingUnit_ij x _ _ i k]
            ring
        _ = p (x 0) * lm.N x * lm.extCurv i j x := by rw [lm.sum_h_mul_extCurvMixed hx i j]
    rw [hpd0, hsum1, hsum2]
    ring
  -- Assemble `divTensor02`
  unfold MetricField.divTensor02
  rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_succ]
  simp only [lm.toMetricField_inv_00 hx, lm.toMetricField_inv_0i hx, zero_mul,
    Finset.sum_const_zero, add_zero, hcov00]
  have hspatial :
      ∑ i : Fin m, ∑ α : Fin (m + 1), lm.toMetricField.inv x i.succ α *
        lm.toMetricField.covDerivTensor02
          (fun y a b => lm.toMetricField.perfectFluidStress
            (fun z => ρ (z 0)) (fun z => p (z 0)) lm.comovingUnit a b y) α i.succ 0 x =
      -(lm.N x * lm.meanCurv x * (ρ (x 0) + p (x 0))) := by
    have hinner : ∀ i : Fin m,
        ∑ α : Fin (m + 1), lm.toMetricField.inv x i.succ α *
          lm.toMetricField.covDerivTensor02
            (fun y a b => lm.toMetricField.perfectFluidStress
              (fun z => ρ (z 0)) (fun z => p (z 0)) lm.comovingUnit a b y) α i.succ 0 x =
        -(ρ (x 0) + p (x 0)) * lm.N x * ∑ j : Fin m, lm.hInv x i j * lm.extCurv j i x := by
      intro i
      rw [Fin.sum_univ_succ, lm.toMetricField_inv_i0 hx i, zero_mul, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [lm.toMetricField_inv_ij hx i j, hcov_ij i j, lm.extCurv_symm hx i j]
      ring
    simp_rw [hinner, ← Finset.mul_sum, ← lm.meanCurv_eq_sum_hInv_extCurv x]
    ring
  rw [hspatial]
  field_simp [hN]
  ring

/-- Continuity equation equivalence for a comoving perfect fluid on any `C^1` Lorentzian
`LapseMetric m (-1)`:
`(∇ · T)_0 = 0 ↔ ρ'(x 0) + N(x) K(x) (ρ(x 0) + p(x 0)) = 0`. -/
theorem divTensor02_comovingFluid_zero_iff {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 1) {ρ p : ℝ → ℝ} (hρ : DifferentiableAt ℝ ρ (x 0)) :
    lm.toMetricField.divTensor02
        (fun y a b => lm.toMetricField.perfectFluidStress
          (fun z => ρ (z 0)) (fun z => p (z 0)) lm.comovingUnit a b y) 0 x = 0 ↔
      deriv ρ (x 0) + lm.N x * lm.meanCurv x * (ρ (x 0) + p (x 0)) = 0 := by
  rw [lm.divTensor02_comovingFluid_zero hx hg hρ, neg_eq_zero]

/-- The d'Alembertian of a homogeneous scalar field `φ(x) = f(x 0)` on any `C^1` Lorentzian
`LapseMetric m (-1)`:
`□φ = -(1 / N²) (f'' + (N K - ∂_0 N / N) f')`. -/
theorem dAlembertian_homogeneous {x : Fin (m + 1) → ℝ} (hx : x ∈ lm.domain)
    (hg : lm.toMetricField.IsSmooth 1) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    lm.toMetricField.dAlembertian (fun y => f (y 0)) x =
      -(1 / lm.N x ^ 2) *
        (iteratedDeriv 2 f (x 0) +
          (lm.N x * lm.meanCurv x - partialDeriv 0 lm.N x / lm.N x) * deriv f (x 0)) := by
  have hN : lm.N x ≠ 0 := lm.N_ne_zero hx
  have hf_diff : ∀ t : ℝ, DifferentiableAt ℝ f t :=
    fun t => (hf.differentiable (by norm_num)).differentiableAt
  have hf'_diff : DifferentiableAt ℝ (deriv f) (x 0) := by
    have h1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    exact (h1.differentiable one_ne_zero).differentiableAt
  have hpd0_fun : partialDeriv (0 : Fin (m + 1)) (fun y : Fin (m + 1) → ℝ => f (y 0)) =
      fun y => deriv f (y 0) := by
    ext y
    simpa using partialDeriv_comp_coord (n := m + 1) 0 0 (hf_diff (y 0))
  have hpdi_fun : ∀ i : Fin m,
      partialDeriv i.succ (fun y : Fin (m + 1) → ℝ => f (y 0)) = fun _ => 0 := by
    intro i
    ext y
    have hne : (0 : Fin (m + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    simpa [hne] using partialDeriv_comp_coord (n := m + 1) i.succ 0 (hf_diff (y 0))
  have hpd00 :
      partialDeriv (0 : Fin (m + 1))
        (partialDeriv (0 : Fin (m + 1)) (fun y : Fin (m + 1) → ℝ => f (y 0))) x =
      iteratedDeriv 2 f (x 0) := by
    rw [hpd0_fun]
    have h := partialDeriv_comp_coord (n := m + 1) 0 0 hf'_diff
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    simpa using h
  have hchr_sum : ∀ μ ν : Fin (m + 1),
      ∑ lam : Fin (m + 1), lm.toMetricField.christoffel lam μ ν x *
          partialDeriv lam (fun y => f (y 0)) x =
        lm.toMetricField.christoffel 0 μ ν x * deriv f (x 0) := by
    intro μ ν
    rw [Fin.sum_univ_succ]
    simp only [hpdi_fun, mul_zero, Finset.sum_const_zero, add_zero, hpd0_fun]
  unfold MetricField.dAlembertian
  simp_rw [hchr_sum]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [lm.toMetricField_inv_00 hx, lm.toMetricField_inv_0i hx, zero_mul,
    Finset.sum_const_zero, add_zero, hpd00, lm.christoffel_000 hx hg]
  have hspatial :
      ∑ i : Fin m, ∑ ν : Fin (m + 1), lm.toMetricField.inv x i.succ ν *
        (partialDeriv i.succ (partialDeriv ν (fun y => f (y 0))) x -
          lm.toMetricField.christoffel 0 i.succ ν x * deriv f (x 0)) =
      -(1 / lm.N x) * lm.meanCurv x * deriv f (x 0) := by
    have hinner : ∀ i : Fin m,
        ∑ ν : Fin (m + 1), lm.toMetricField.inv x i.succ ν *
          (partialDeriv i.succ (partialDeriv ν (fun y => f (y 0))) x -
            lm.toMetricField.christoffel 0 i.succ ν x * deriv f (x 0)) =
        -(1 / lm.N x) * deriv f (x 0) * ∑ j : Fin m, lm.hInv x i j * lm.extCurv j i x := by
      intro i
      rw [Fin.sum_univ_succ, lm.toMetricField_inv_i0 hx i, zero_mul, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [lm.toMetricField_inv_ij hx i j, hpdi_fun j, partialDeriv_const,
          lm.christoffel_0ij hx i j, lm.extCurv_symm hx i j]
      ring
    simp_rw [hinner, ← Finset.mul_sum, ← lm.meanCurv_eq_sum_hInv_extCurv x]
    ring
  rw [hspatial]
  field_simp [hN]
  ring

end LapseMetric

/-! ### 2. Mean curvature and unit-lapse identifications for FLRW, Kantowski–Sachs, Bianchi I -/

section MeanCurvatureAndUnitLapse

private lemma metricField_eq_of_fields {n : ℕ} {g₁ g₂ : MetricField n}
    (hdom : g₁.domain = g₂.domain) (hval : g₁.val = g₂.val) : g₁ = g₂ := by
  cases g₁; cases g₂; cases hdom; cases hval; rfl

private lemma diffAt_of_cd2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    DifferentiableAt ℝ f t :=
  (hf.differentiable (by norm_num)).differentiableAt

private lemma diffAt_deriv_of_cd2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    DifferentiableAt ℝ (deriv f) t := by
  have h1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  exact (h1.differentiable one_ne_zero).differentiableAt

private lemma partialDeriv_zero_fn_sq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : Fin 4 → ℝ) :
    partialDeriv 0 (fun y : Fin 4 → ℝ => f (y 0) ^ 2) x = 2 * f (x 0) * deriv f (x 0) := by
  have hφ : HasDerivAt (fun t : ℝ => f t ^ 2) (2 * f (x 0) * deriv f (x 0)) (x 0) := by
    have h := ((diffAt_of_cd2 hf (x 0)).hasDerivAt).pow 2
    convert h using 1
    ring
  simpa using (partialDeriv_comp_coord (n := 4) (φ := fun t => f t ^ 2) 0 0 hφ.differentiableAt).trans
    (by simp [hφ.deriv])

private lemma partialDeriv_zero_fn_sq_mul_const {f : ℝ → ℝ} {c : (Fin 4 → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) {x : Fin 4 → ℝ}
    (hc_diff : DifferentiableAt ℝ c x) (hc_p0 : partialDeriv 0 c x = 0) :
    partialDeriv 0 (fun y : Fin 4 → ℝ => f (y 0) ^ 2 * c y) x =
      2 * f (x 0) * deriv f (x 0) * c x := by
  have hfsq : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => f (y 0) ^ 2) x :=
    ((diffAt_of_cd2 hf (x 0)).comp x (differentiableAt_apply 0 x)).pow 2
  rw [partialDeriv_mul 0 hfsq hc_diff, partialDeriv_zero_fn_sq hf x, hc_p0]
  ring

private lemma diagonal_hInv_apply {m : ℕ} (d : Fin m → ℝ) (hd : ∀ i, d i ≠ 0) (i j : Fin m) :
    (Matrix.diagonal d)⁻¹ i j = if i = j then (d i)⁻¹ else 0 := by
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun k => (d k)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    ext a b
    by_cases h : a = b
    · subst h; simp [Matrix.mul_diagonal, hd]
    · simp [Matrix.mul_diagonal, h]
  rw [hinv, Matrix.diagonal_apply]

/-! #### FLRW with lapse `N(t)` -/

section FLRWHelpers

variable {a N : ℝ → ℝ} {k : ℝ} {ha : ContDiff ℝ 2 a} {hN : ContDiff ℝ 2 N}

/-- Smoothness of `flrwLapseMetric`. -/
theorem flrwLapseMetric_isSmooth :
    (flrwLapseMetric a N k ha hN).toMetricField.IsSmooth 2 := by
  rw [flrwLapseMetric_toMetricField]
  exact flrwLapse_isSmooth ha hN

private lemma flrwLapseMetric_h_apply (x : Fin 4 → ℝ) (i j : Fin 3) :
    (flrwLapseMetric a N k ha hN).h x i j =
      if i = j then (flrwLapseDiag a N k ha hN).diag i.succ x else 0 := by
  rw [← LapseMetric.toMetricField_val_ij, flrwLapseMetric_toMetricField]
  change Matrix.diagonal (fun l : Fin 4 => (flrwLapseDiag a N k ha hN).diag l x) i.succ j.succ = _
  simp [Matrix.diagonal_apply, Fin.succ_inj]

/-- `flrwLapseMetric` with unit lapse `N = 1` agrees with `flrw`. -/
theorem flrwLapseMetric_unit_toMetricField :
    (flrwLapseMetric a (fun _ => 1) k ha contDiff_const).toMetricField = flrw a k ha := by
  rw [flrwLapseMetric_toMetricField]
  refine metricField_eq_of_fields ?_ ?_
  · ext x
    simp only [DiagonalMetric.toMetricField, flrwLapseDiag, flrw, flrwDiag, flrwLapseDomain,
      flrwDomain, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ha0, hr, hkr, hsin⟩; exact ⟨ha0, hkr, hr, hsin⟩
    · rintro ⟨ha0, hkr, hr, hsin⟩; exact ⟨zero_lt_one, ha0, hr, hkr, hsin⟩
  · funext x μ ν
    simp only [DiagonalMetric.toMetricField, flrwLapseDiag, flrw, flrwDiag, Matrix.diagonal_apply]
    fin_cases μ <;> fin_cases ν <;> simp

/-- Extrinsic curvature of `flrwLapseMetric`:
`K_{ij} = (a' / (N a)) h_{ij}`. -/
theorem flrwLapseMetric_extCurv {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) (i j : Fin 3) :
    (flrwLapseMetric a N k ha hN).extCurv i j x =
      (deriv a (x 0) / (N (x 0) * a (x 0))) * (flrwLapseMetric a N k ha hN).h x i j := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hkr : 1 - k * (x 1) ^ 2 ≠ 0 := ne_of_gt hx.2.2.2.1
  unfold LapseMetric.extCurv
  by_cases hij : i = j
  · subst hij
    match i with
    | ⟨0, _⟩ =>
      have hfn : (fun y : Fin 4 → ℝ => (flrwLapseMetric a N k ha hN).h y 0 0) =
          fun y => a (y 0) ^ 2 * (1 - k * (y 1) ^ 2)⁻¹ := by
        ext y; rw [flrwLapseMetric_h_apply]; simp [flrwLapseDiag, div_eq_mul_inv]
      have hc_diff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (1 - k * (y 1) ^ 2)⁻¹) x :=
        ((differentiableAt_const (1 : ℝ)).fun_sub
          ((differentiableAt_const k).fun_mul ((differentiableAt_apply 1 x).pow 2))).inv hkr
      have hc_p0 : partialDeriv 0 (fun y : Fin 4 → ℝ => (1 - k * (y 1) ^ 2)⁻¹) x = 0 := by
        have h1 : DifferentiableAt ℝ (fun r : ℝ => (1 - k * r ^ 2)⁻¹) (x 1) :=
          ((differentiableAt_const (1 : ℝ)).fun_sub
            ((differentiableAt_const k).fun_mul ((differentiableAt_id).pow 2))).inv hkr
        simpa using partialDeriv_comp_coord (n := 4) (φ := fun r => (1 - k * r ^ 2)⁻¹) 0 1 h1
      change (1 / (2 * (flrwLapseMetric a N k ha hN).N x)) *
          partialDeriv 0 (fun y => (flrwLapseMetric a N k ha hN).h y 0 0) x =
        deriv a (x 0) / (N (x 0) * a (x 0)) * (flrwLapseMetric a N k ha hN).h x 0 0
      rw [hfn, partialDeriv_zero_fn_sq_mul_const ha hc_diff hc_p0, flrwLapseMetric_h_apply]
      change (1 / (2 * N (x 0))) * (2 * a (x 0) * deriv a (x 0) * (1 - k * (x 1) ^ 2)⁻¹) =
        deriv a (x 0) / (N (x 0) * a (x 0)) * (if (0 : Fin 3) = 0 then a (x 0) ^ 2 / (1 - k * (x 1) ^ 2) else 0)
      simp only [↓reduceIte]
      field_simp [hN0, ha0, hkr]
    | ⟨1, _⟩ =>
      have hfn : (fun y : Fin 4 → ℝ => (flrwLapseMetric a N k ha hN).h y 1 1) =
          fun y => a (y 0) ^ 2 * (y 1) ^ 2 := by
        ext y; rw [flrwLapseMetric_h_apply]; simp [flrwLapseDiag]
      have hc_diff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (y 1) ^ 2) x :=
        (differentiableAt_apply 1 x).pow 2
      have hc_p0 : partialDeriv 0 (fun y : Fin 4 → ℝ => (y 1) ^ 2) x = 0 := by
        have h1 : DifferentiableAt ℝ (fun r : ℝ => r ^ 2) (x 1) := differentiableAt_id.pow 2
        simpa using partialDeriv_comp_coord (n := 4) (φ := fun r => r ^ 2) 0 1 h1
      change (1 / (2 * (flrwLapseMetric a N k ha hN).N x)) *
          partialDeriv 0 (fun y => (flrwLapseMetric a N k ha hN).h y 1 1) x =
        deriv a (x 0) / (N (x 0) * a (x 0)) * (flrwLapseMetric a N k ha hN).h x 1 1
      rw [hfn, partialDeriv_zero_fn_sq_mul_const ha hc_diff hc_p0, flrwLapseMetric_h_apply]
      change (1 / (2 * N (x 0))) * (2 * a (x 0) * deriv a (x 0) * (x 1) ^ 2) =
        deriv a (x 0) / (N (x 0) * a (x 0)) * (if (1 : Fin 3) = 1 then a (x 0) ^ 2 * (x 1) ^ 2 else 0)
      simp only [↓reduceIte]
      field_simp [hN0, ha0]
    | ⟨2, _⟩ =>
      have hfn : (fun y : Fin 4 → ℝ => (flrwLapseMetric a N k ha hN).h y 2 2) =
          fun y => a (y 0) ^ 2 * ((y 1) ^ 2 * Real.sin (y 2) ^ 2) := by
        ext y; rw [flrwLapseMetric_h_apply]; simp [flrwLapseDiag, mul_assoc]
      have hr2_diff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => (y 1) ^ 2) x :=
        (differentiableAt_apply 1 x).pow 2
      have hsin2_diff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x :=
        (Real.differentiableAt_sin.comp x (differentiableAt_apply 2 x)).pow 2
      have hr2_p0 : partialDeriv 0 (fun y : Fin 4 → ℝ => (y 1) ^ 2) x = 0 := by
        simpa using partialDeriv_comp_coord (n := 4) (φ := fun r : ℝ => r ^ 2) 0 1
          (differentiableAt_id.pow 2)
      have hsin2_p0 : partialDeriv 0 (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x = 0 := by
        simpa using partialDeriv_comp_coord (n := 4) (φ := fun θ : ℝ => Real.sin θ ^ 2) 0 2
          (Real.differentiableAt_sin.pow 2)
      have hc_p0 : partialDeriv 0 (fun y : Fin 4 → ℝ => (y 1) ^ 2 * Real.sin (y 2) ^ 2) x = 0 := by
        rw [partialDeriv_mul 0 hr2_diff hsin2_diff, hr2_p0, hsin2_p0]; ring
      change (1 / (2 * (flrwLapseMetric a N k ha hN).N x)) *
          partialDeriv 0 (fun y => (flrwLapseMetric a N k ha hN).h y 2 2) x =
        deriv a (x 0) / (N (x 0) * a (x 0)) * (flrwLapseMetric a N k ha hN).h x 2 2
      rw [hfn, partialDeriv_zero_fn_sq_mul_const ha (hr2_diff.fun_mul hsin2_diff) hc_p0,
          flrwLapseMetric_h_apply]
      change (1 / (2 * N (x 0))) * (2 * a (x 0) * deriv a (x 0) * ((x 1) ^ 2 * Real.sin (x 2) ^ 2)) =
        deriv a (x 0) / (N (x 0) * a (x 0)) *
          (if (2 : Fin 3) = 2 then a (x 0) ^ 2 * (x 1) ^ 2 * Real.sin (x 2) ^ 2 else 0)
      simp only [↓reduceIte]
      field_simp [hN0, ha0]
  · have hzero : (fun y : Fin 4 → ℝ => (flrwLapseMetric a N k ha hN).h y i j) = fun _ => 0 := by
      ext y; rw [flrwLapseMetric_h_apply]; simp [hij]
    rw [hzero, partialDeriv_const, flrwLapseMetric_h_apply]
    simp [hij]

/-- Mixed extrinsic curvature of `flrwLapseMetric`:
`K^i_j = (a' / (N a)) δ^i_j`. -/
theorem flrwLapseMetric_extCurvMixed {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) (i j : Fin 3) :
    (flrwLapseMetric a N k ha hN).extCurvMixed i j x =
      if i = j then deriv a (x 0) / (N (x 0) * a (x 0)) else 0 := by
  unfold LapseMetric.extCurvMixed
  calc
    ∑ l : Fin 3, (flrwLapseMetric a N k ha hN).hInv x i l *
        (flrwLapseMetric a N k ha hN).extCurv l j x
      = (deriv a (x 0) / (N (x 0) * a (x 0))) *
          ∑ l : Fin 3, (flrwLapseMetric a N k ha hN).hInv x i l *
            (flrwLapseMetric a N k ha hN).h x l j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [flrwLapseMetric_extCurv hx l j]
        ring
    _ = (deriv a (x 0) / (N (x 0) * a (x 0))) * (if i = j then 1 else 0) := by
        rw [(flrwLapseMetric a N k ha hN).sum_hInv_mul_h hx i j]
    _ = if i = j then deriv a (x 0) / (N (x 0) * a (x 0)) else 0 := by
        split_ifs <;> ring

/-- Mean curvature of `flrwLapseMetric`: `K = 3 a' / (N a)`. -/
theorem flrwLapseMetric_meanCurv {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) :
    (flrwLapseMetric a N k ha hN).meanCurv x = 3 * deriv a (x 0) / (N (x 0) * a (x 0)) := by
  unfold LapseMetric.meanCurv
  simp only [flrwLapseMetric_extCurvMixed hx, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

end FLRWHelpers

/-! #### Kantowski–Sachs with lapse `N(t)` -/

section KSHelpers

variable {a b N : ℝ → ℝ} {ha : ContDiff ℝ 2 a} {hb : ContDiff ℝ 2 b} {hN : ContDiff ℝ 2 N}

/-- Smoothness of `ksLapseMetric`. -/
theorem ksLapseMetric_isSmooth :
    (ksLapseMetric a b N ha hb hN).toMetricField.IsSmooth 2 := by
  rw [ksLapseMetric_toMetricField]
  exact ksLapse_isSmooth ha hb hN

/-- `ksLapseMetric` with unit lapse `N = 1` agrees with `kantowskiSachs`. -/
theorem ksLapseMetric_unit_toMetricField :
    (ksLapseMetric a b (fun _ => 1) ha hb contDiff_const).toMetricField =
      kantowskiSachs a b ha hb := by
  rw [ksLapseMetric_toMetricField]
  refine metricField_eq_of_fields ?_ ?_
  · ext x
    simp only [DiagonalMetric.toMetricField, ksLapseDiag, kantowskiSachs, ksDiag, ksLapseDomain,
      ksDomain, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ha0, hb0, hsin⟩; exact ⟨ha0, hb0, hsin⟩
    · rintro ⟨ha0, hb0, hsin⟩; exact ⟨zero_lt_one, ha0, hb0, hsin⟩
  · funext x μ ν
    simp only [DiagonalMetric.toMetricField, ksLapseDiag, kantowskiSachs, ksDiag,
      Matrix.diagonal_apply]
    fin_cases μ <;> fin_cases ν <;> simp

/-- Mean curvature of `ksLapseMetric`: `K = (a' / a + 2 b' / b) / N`. -/
theorem ksLapseMetric_meanCurv {x : Fin 4 → ℝ}
    (hx : x ∈ (ksLapseMetric a b N ha hb hN).domain) :
    (ksLapseMetric a b N ha hb hN).meanCurv x =
      (deriv a (x 0) / a (x 0) + 2 * deriv b (x 0) / b (x 0)) / N (x 0) := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hb0 : b (x 0) ≠ 0 := hx.2.2.1
  have hsin : Real.sin (x 2) ≠ 0 := hx.2.2.2
  have hd_ne : ∀ i : Fin 3, (ksLapseDiag a b N ha hb hN).diag i.succ x ≠ 0 :=
    fun i => (ksLapseDiag a b N ha hb hN).diag_ne_zero x hx i.succ
  have hhInv : ∀ i j : Fin 3, (ksLapseMetric a b N ha hb hN).hInv x i j =
      if i = j then ((ksLapseDiag a b N ha hb hN).diag i.succ x)⁻¹ else 0 :=
    fun i j => diagonal_hInv_apply (fun k : Fin 3 => (ksLapseDiag a b N ha hb hN).diag k.succ x)
      hd_ne i j
  have hK00 : (ksLapseMetric a b N ha hb hN).extCurv 0 0 x =
      a (x 0) * deriv a (x 0) / N (x 0) := by
    unfold LapseMetric.extCurv
    have hfn : (fun y : Fin 4 → ℝ => (ksLapseMetric a b N ha hb hN).h y 0 0) =
        fun y => a (y 0) ^ 2 := by ext y; rfl
    rw [hfn, partialDeriv_zero_fn_sq ha x]
    change (1 / (2 * N (x 0))) * (2 * a (x 0) * deriv a (x 0)) = _
    field_simp [hN0]
  have hK11 : (ksLapseMetric a b N ha hb hN).extCurv 1 1 x =
      b (x 0) * deriv b (x 0) / N (x 0) := by
    unfold LapseMetric.extCurv
    have hfn : (fun y : Fin 4 → ℝ => (ksLapseMetric a b N ha hb hN).h y 1 1) =
        fun y => b (y 0) ^ 2 := by ext y; rfl
    rw [hfn, partialDeriv_zero_fn_sq hb x]
    change (1 / (2 * N (x 0))) * (2 * b (x 0) * deriv b (x 0)) = _
    field_simp [hN0]
  have hK22 : (ksLapseMetric a b N ha hb hN).extCurv 2 2 x =
      b (x 0) * deriv b (x 0) * Real.sin (x 2) ^ 2 / N (x 0) := by
    unfold LapseMetric.extCurv
    have hfn : (fun y : Fin 4 → ℝ => (ksLapseMetric a b N ha hb hN).h y 2 2) =
        fun y => b (y 0) ^ 2 * Real.sin (y 2) ^ 2 := by ext y; rfl
    have hsin2_diff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x :=
      (Real.differentiableAt_sin.comp x (differentiableAt_apply 2 x)).pow 2
    have hsin2_p0 : partialDeriv 0 (fun y : Fin 4 → ℝ => Real.sin (y 2) ^ 2) x = 0 := by
      simpa using partialDeriv_comp_coord (n := 4) (φ := fun θ : ℝ => Real.sin θ ^ 2) 0 2
        (Real.differentiableAt_sin.pow 2)
    rw [hfn, partialDeriv_zero_fn_sq_mul_const hb hsin2_diff hsin2_p0]
    change (1 / (2 * N (x 0))) * (2 * b (x 0) * deriv b (x 0) * Real.sin (x 2) ^ 2) = _
    field_simp [hN0]
  unfold LapseMetric.meanCurv LapseMetric.extCurvMixed
  simp_rw [hhInv]
  simp only [Fin.sum_univ_three, ↓reduceIte, zero_mul, add_zero, zero_add,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    hK00, hK11, hK22]
  simp only [ksLapseDiag, show (0 : Fin 3).succ = 1 from rfl,
    show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl]
  field_simp [hN0, ha0, hb0, hsin]
  ring

end KSHelpers

/-! #### Bianchi I with lapse `N(t)` -/

section BianchiIHelpers

variable {a₁ a₂ a₃ N : ℝ → ℝ}
  {ha₁ : ContDiff ℝ 2 a₁} {ha₂ : ContDiff ℝ 2 a₂} {ha₃ : ContDiff ℝ 2 a₃} {hN : ContDiff ℝ 2 N}

/-- Smoothness of `bianchiILapseMetric`. -/
theorem bianchiILapseMetric_isSmooth :
    (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.IsSmooth 2 := by
  rw [bianchiILapseMetric_toMetricField]
  exact bianchiILapse_isSmooth ha₁ ha₂ ha₃ hN

/-- `bianchiILapseMetric` with unit lapse `N = 1` agrees with `bianchiI`. -/
theorem bianchiILapseMetric_unit_toMetricField :
    (bianchiILapseMetric a₁ a₂ a₃ (fun _ => 1) ha₁ ha₂ ha₃ contDiff_const).toMetricField =
      bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃ := by
  rw [bianchiILapseMetric_toMetricField]
  refine metricField_eq_of_fields ?_ ?_
  · ext x
    simp only [DiagonalMetric.toMetricField, bianchiILapseDiag, bianchiI, bianchiIDiag,
      bianchiILapseDomain, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨zero_lt_one, h1, h2, h3⟩
  · funext x μ ν
    simp only [DiagonalMetric.toMetricField, bianchiILapseDiag, bianchiI, bianchiIDiag,
      Matrix.diagonal_apply]
    fin_cases μ <;> fin_cases ν <;> simp <;> rfl

/-- Mean curvature of `bianchiILapseMetric`: `K = (a₁'/a₁ + a₂'/a₂ + a₃'/a₃) / N`. -/
theorem bianchiILapseMetric_meanCurv {x : Fin 4 → ℝ}
    (hx : x ∈ (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).domain) :
    (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).meanCurv x =
      (deriv a₁ (x 0) / a₁ (x 0) + deriv a₂ (x 0) / a₂ (x 0) + deriv a₃ (x 0) / a₃ (x 0)) /
        N (x 0) := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have h1 : a₁ (x 0) ≠ 0 := hx.2.1
  have h2 : a₂ (x 0) ≠ 0 := hx.2.2.1
  have h3 : a₃ (x 0) ≠ 0 := hx.2.2.2
  have hd_ne : ∀ i : Fin 3, (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).diag i.succ x ≠ 0 :=
    fun i => (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).diag_ne_zero x hx i.succ
  have hhInv : ∀ i j : Fin 3,
      (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).hInv x i j =
        if i = j then ((bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).diag i.succ x)⁻¹ else 0 :=
    fun i j => diagonal_hInv_apply
      (fun k : Fin 3 => (bianchiILapseDiag a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).diag k.succ x) hd_ne i j
  have hK00 : (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).extCurv 0 0 x =
      a₁ (x 0) * deriv a₁ (x 0) / N (x 0) := by
    unfold LapseMetric.extCurv
    have hfn : (fun y : Fin 4 → ℝ =>
        (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).h y 0 0) = fun y => a₁ (y 0) ^ 2 := by
      ext y; rfl
    rw [hfn, partialDeriv_zero_fn_sq ha₁ x]
    change (1 / (2 * N (x 0))) * (2 * a₁ (x 0) * deriv a₁ (x 0)) = _
    field_simp [hN0]
  have hK11 : (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).extCurv 1 1 x =
      a₂ (x 0) * deriv a₂ (x 0) / N (x 0) := by
    unfold LapseMetric.extCurv
    have hfn : (fun y : Fin 4 → ℝ =>
        (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).h y 1 1) = fun y => a₂ (y 0) ^ 2 := by
      ext y; rfl
    rw [hfn, partialDeriv_zero_fn_sq ha₂ x]
    change (1 / (2 * N (x 0))) * (2 * a₂ (x 0) * deriv a₂ (x 0)) = _
    field_simp [hN0]
  have hK22 : (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).extCurv 2 2 x =
      a₃ (x 0) * deriv a₃ (x 0) / N (x 0) := by
    unfold LapseMetric.extCurv
    have hfn : (fun y : Fin 4 → ℝ =>
        (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).h y 2 2) = fun y => a₃ (y 0) ^ 2 := by
      ext y; rfl
    rw [hfn, partialDeriv_zero_fn_sq ha₃ x]
    change (1 / (2 * N (x 0))) * (2 * a₃ (x 0) * deriv a₃ (x 0)) = _
    field_simp [hN0]
  unfold LapseMetric.meanCurv LapseMetric.extCurvMixed
  simp_rw [hhInv]
  simp only [Fin.sum_univ_three, ↓reduceIte, zero_mul, add_zero, zero_add,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    hK00, hK11, hK22]
  simp only [bianchiILapseDiag, show (0 : Fin 3).succ = 1 from rfl,
    show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl]
  field_simp [hN0, h1, h2, h3]

end BianchiIHelpers

end MeanCurvatureAndUnitLapse

/-! ### 3. Continuity equations on FLRW, Kantowski–Sachs, and Bianchi I -/

section ContinuityEquations

private lemma comovingUnit_unit_eq (lm : LapseMetric 3 (-1)) (hN : lm.N = fun _ => 1) :
    lm.comovingUnit = fun _ => Pi.single (0 : Fin 4) (1 : ℝ) := by
  funext x i
  unfold LapseMetric.comovingUnit
  rw [hN]
  cases i using Fin.cases with
  | zero => simp
  | succ j => simp

/-- Continuity equation for a comoving perfect fluid on 4D FLRW spacetime with lapse `N(t)`:
`(∇ · T)_0 = 0 ↔ ρ'(t) + 3 (a'(t) / a(t)) (ρ(t) + p(t)) = 0` (independent of `N(t)`). -/
theorem flrwLapse_continuity_iff {a N : ℝ → ℝ} {k : ℝ}
    {ha : ContDiff ℝ 2 a} {hN : ContDiff ℝ 2 N}
    {x : Fin 4 → ℝ} (hx : x ∈ (flrwLapseMetric a N k ha hN).domain)
    {ρ p : ℝ → ℝ} (hρ : DifferentiableAt ℝ ρ (x 0)) :
    (flrwLapseMetric a N k ha hN).toMetricField.divTensor02
        (fun y μ ν => (flrwLapseMetric a N k ha hN).toMetricField.perfectFluidStress
          (fun z => ρ (z 0)) (fun z => p (z 0)) (flrwLapseMetric a N k ha hN).comovingUnit μ ν y)
        0 x = 0 ↔
      deriv ρ (x 0) + 3 * (deriv a (x 0) / a (x 0)) * (ρ (x 0) + p (x 0)) = 0 := by
  have hg1 : (flrwLapseMetric a N k ha hN).toMetricField.IsSmooth 1 :=
    fun μ ν => (flrwLapseMetric_isSmooth (ha := ha) (hN := hN) μ ν).of_le (by norm_num)
  rw [(flrwLapseMetric a N k ha hN).divTensor02_comovingFluid_zero_iff hx hg1 hρ,
      flrwLapseMetric_meanCurv hx]
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hNK : (flrwLapseMetric a N k ha hN).N x * (3 * deriv a (x 0) / (N (x 0) * a (x 0))) =
      3 * (deriv a (x 0) / a (x 0)) := by
    change N (x 0) * (3 * deriv a (x 0) / (N (x 0) * a (x 0))) = _
    field_simp [hN0, ha0]
  rw [hNK]

/-- Continuity equation for a comoving perfect fluid on unit-lapse 4D FLRW spacetime:
`(∇ · T)_0 = 0 ↔ ρ'(t) + 3 (a'(t) / a(t)) (ρ(t) + p(t)) = 0`. -/
theorem flrw_continuity_iff {a : ℝ → ℝ} {k : ℝ} {ha : ContDiff ℝ 2 a}
    {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k)
    {ρ p : ℝ → ℝ} (hρ : DifferentiableAt ℝ ρ (x 0)) :
    (flrw a k ha).divTensor02
        (fun y μ ν => (flrw a k ha).perfectFluidStress
          (fun z => ρ (z 0)) (fun z => p (z 0)) (fun _ => Pi.single 0 1) μ ν y)
        0 x = 0 ↔
      deriv ρ (x 0) + 3 * (deriv a (x 0) / a (x 0)) * (ρ (x 0) + p (x 0)) = 0 := by
  have hx' : x ∈ (flrwLapseMetric a (fun _ => 1) k ha contDiff_const).domain :=
    ⟨zero_lt_one, hx.1, hx.2.2.1, hx.2.1, hx.2.2.2⟩
  have h := flrwLapse_continuity_iff (ha := ha) (hN := contDiff_const) (p := p) hx' hρ
  rw [flrwLapseMetric_unit_toMetricField,
      comovingUnit_unit_eq (flrwLapseMetric a (fun _ => 1) k ha contDiff_const) rfl] at h
  exact h

/-- Continuity equation for a comoving perfect fluid on 4D Kantowski–Sachs spacetime with lapse `N(t)`:
`(∇ · T)_0 = 0 ↔ ρ'(t) + (a'(t) / a(t) + 2 b'(t) / b(t)) (ρ(t) + p(t)) = 0`. -/
theorem ksLapse_continuity_iff {a b N : ℝ → ℝ}
    {ha : ContDiff ℝ 2 a} {hb : ContDiff ℝ 2 b} {hN : ContDiff ℝ 2 N}
    {x : Fin 4 → ℝ} (hx : x ∈ (ksLapseMetric a b N ha hb hN).domain)
    {ρ p : ℝ → ℝ} (hρ : DifferentiableAt ℝ ρ (x 0)) :
    (ksLapseMetric a b N ha hb hN).toMetricField.divTensor02
        (fun y μ ν => (ksLapseMetric a b N ha hb hN).toMetricField.perfectFluidStress
          (fun z => ρ (z 0)) (fun z => p (z 0)) (ksLapseMetric a b N ha hb hN).comovingUnit μ ν y)
        0 x = 0 ↔
      deriv ρ (x 0) + (deriv a (x 0) / a (x 0) + 2 * deriv b (x 0) / b (x 0)) *
        (ρ (x 0) + p (x 0)) = 0 := by
  have hg1 : (ksLapseMetric a b N ha hb hN).toMetricField.IsSmooth 1 :=
    fun μ ν => (ksLapseMetric_isSmooth (ha := ha) (hb := hb) (hN := hN) μ ν).of_le (by norm_num)
  rw [(ksLapseMetric a b N ha hb hN).divTensor02_comovingFluid_zero_iff hx hg1 hρ,
      ksLapseMetric_meanCurv hx]
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have hNK : (ksLapseMetric a b N ha hb hN).N x *
      ((deriv a (x 0) / a (x 0) + 2 * deriv b (x 0) / b (x 0)) / N (x 0)) =
      deriv a (x 0) / a (x 0) + 2 * deriv b (x 0) / b (x 0) := by
    change N (x 0) * ((deriv a (x 0) / a (x 0) + 2 * deriv b (x 0) / b (x 0)) / N (x 0)) = _
    field_simp [hN0]
  rw [hNK]

/-- Continuity equation for a comoving perfect fluid on unit-lapse 4D Kantowski–Sachs spacetime:
`(∇ · T)_0 = 0 ↔ ρ'(t) + (a'(t) / a(t) + 2 b'(t) / b(t)) (ρ(t) + p(t)) = 0`. -/
theorem ks_continuity_iff {a b : ℝ → ℝ} {ha : ContDiff ℝ 2 a} {hb : ContDiff ℝ 2 b}
    {x : Fin 4 → ℝ} (hx : x ∈ ksDomain a b)
    {ρ p : ℝ → ℝ} (hρ : DifferentiableAt ℝ ρ (x 0)) :
    (kantowskiSachs a b ha hb).divTensor02
        (fun y μ ν => (kantowskiSachs a b ha hb).perfectFluidStress
          (fun z => ρ (z 0)) (fun z => p (z 0)) (fun _ => Pi.single 0 1) μ ν y)
        0 x = 0 ↔
      deriv ρ (x 0) + (deriv a (x 0) / a (x 0) + 2 * deriv b (x 0) / b (x 0)) *
        (ρ (x 0) + p (x 0)) = 0 := by
  have hx' : x ∈ (ksLapseMetric a b (fun _ => 1) ha hb contDiff_const).domain :=
    ⟨zero_lt_one, hx.1, hx.2.1, hx.2.2⟩
  have h := ksLapse_continuity_iff (ha := ha) (hb := hb) (hN := contDiff_const) (p := p) hx' hρ
  rw [ksLapseMetric_unit_toMetricField,
      comovingUnit_unit_eq (ksLapseMetric a b (fun _ => 1) ha hb contDiff_const) rfl] at h
  exact h

/-- Continuity equation for a comoving perfect fluid on 4D Bianchi I spacetime with lapse `N(t)`:
`(∇ · T)_0 = 0 ↔ ρ'(t) + (a₁'/a₁ + a₂'/a₂ + a₃'/a₃) (ρ(t) + p(t)) = 0`. -/
theorem bianchiILapse_continuity_iff {a₁ a₂ a₃ N : ℝ → ℝ}
    {ha₁ : ContDiff ℝ 2 a₁} {ha₂ : ContDiff ℝ 2 a₂} {ha₃ : ContDiff ℝ 2 a₃} {hN : ContDiff ℝ 2 N}
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).domain)
    {ρ p : ℝ → ℝ} (hρ : DifferentiableAt ℝ ρ (x 0)) :
    (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.divTensor02
        (fun y μ ν => (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.perfectFluidStress
          (fun z => ρ (z 0)) (fun z => p (z 0))
          (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).comovingUnit μ ν y)
        0 x = 0 ↔
      deriv ρ (x 0) +
        (deriv a₁ (x 0) / a₁ (x 0) + deriv a₂ (x 0) / a₂ (x 0) + deriv a₃ (x 0) / a₃ (x 0)) *
        (ρ (x 0) + p (x 0)) = 0 := by
  have hg1 : (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.IsSmooth 1 :=
    fun μ ν => (bianchiILapseMetric_isSmooth (ha₁ := ha₁) (ha₂ := ha₂) (ha₃ := ha₃) (hN := hN)
      μ ν).of_le (by norm_num)
  rw [(bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).divTensor02_comovingFluid_zero_iff hx hg1 hρ,
      bianchiILapseMetric_meanCurv hx]
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have hNK : (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).N x *
      ((deriv a₁ (x 0) / a₁ (x 0) + deriv a₂ (x 0) / a₂ (x 0) + deriv a₃ (x 0) / a₃ (x 0)) /
        N (x 0)) =
      deriv a₁ (x 0) / a₁ (x 0) + deriv a₂ (x 0) / a₂ (x 0) + deriv a₃ (x 0) / a₃ (x 0) := by
    change N (x 0) * ((deriv a₁ (x 0) / a₁ (x 0) + deriv a₂ (x 0) / a₂ (x 0) +
      deriv a₃ (x 0) / a₃ (x 0)) / N (x 0)) = _
    field_simp [hN0]
  rw [hNK]

/-- Continuity equation for a comoving perfect fluid on unit-lapse 4D Bianchi I spacetime:
`(∇ · T)_0 = 0 ↔ ρ'(t) + (a₁'/a₁ + a₂'/a₂ + a₃'/a₃) (ρ(t) + p(t)) = 0`. -/
theorem bianchiI_continuity_iff {a₁ a₂ a₃ : ℝ → ℝ}
    {ha₁ : ContDiff ℝ 2 a₁} {ha₂ : ContDiff ℝ 2 a₂} {ha₃ : ContDiff ℝ 2 a₃}
    {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃)
    {ρ p : ℝ → ℝ} (hρ : DifferentiableAt ℝ ρ (x 0)) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).divTensor02
        (fun y μ ν => (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).perfectFluidStress
          (fun z => ρ (z 0)) (fun z => p (z 0)) (fun _ => Pi.single 0 1) μ ν y)
        0 x = 0 ↔
      deriv ρ (x 0) +
        (deriv a₁ (x 0) / a₁ (x 0) + deriv a₂ (x 0) / a₂ (x 0) + deriv a₃ (x 0) / a₃ (x 0)) *
        (ρ (x 0) + p (x 0)) = 0 := by
  have hx' : x ∈ (bianchiILapseMetric a₁ a₂ a₃ (fun _ => 1) ha₁ ha₂ ha₃ contDiff_const).domain :=
    ⟨zero_lt_one, hx.1, hx.2.1, hx.2.2⟩
  have h := bianchiILapse_continuity_iff (ha₁ := ha₁) (ha₂ := ha₂) (ha₃ := ha₃)
    (hN := contDiff_const) (p := p) hx' hρ
  rw [bianchiILapseMetric_unit_toMetricField,
      comovingUnit_unit_eq (bianchiILapseMetric a₁ a₂ a₃ (fun _ => 1) ha₁ ha₂ ha₃ contDiff_const)
        rfl] at h
  exact h

end ContinuityEquations

/-! ### 4. Klein–Gordon operator on FLRW, Kantowski–Sachs, and Bianchi I -/

section KleinGordon

/-- Homogeneous d'Alembertian on 4D FLRW spacetime with lapse `N(t)`:
`□φ = -(a³ φ' / N)' / (N a³)`. -/
theorem flrwLapse_dAlembertian {a N : ℝ → ℝ} {k : ℝ}
    {ha : ContDiff ℝ 2 a} {hN : ContDiff ℝ 2 N}
    {x : Fin 4 → ℝ} (hx : x ∈ (flrwLapseMetric a N k ha hN).domain)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    (flrwLapseMetric a N k ha hN).toMetricField.dAlembertian (fun y => φ (y 0)) x =
      -deriv (fun t => a t ^ 3 * deriv φ t / N t) (x 0) / (N (x 0) * a (x 0) ^ 3) := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hg1 : (flrwLapseMetric a N k ha hN).toMetricField.IsSmooth 1 :=
    fun μ ν => (flrwLapseMetric_isSmooth (ha := ha) (hN := hN) μ ν).of_le (by norm_num)
  rw [(flrwLapseMetric a N k ha hN).dAlembertian_homogeneous hx hg1 hφ,
      flrwLapseMetric_meanCurv hx]
  have hpdN : partialDeriv 0 (flrwLapseMetric a N k ha hN).N x = deriv N (x 0) := by
    change partialDeriv 0 (fun y : Fin 4 → ℝ => N (y 0)) x = deriv N (x 0)
    simpa using partialDeriv_comp_coord (n := 4) 0 0 (diffAt_of_cd2 hN (x 0))
  have hda := (diffAt_of_cd2 ha (x 0)).hasDerivAt
  have hdN := (diffAt_of_cd2 hN (x 0)).hasDerivAt
  have hdφ' := (diffAt_deriv_of_cd2 hφ (x 0)).hasDerivAt
  have hnum : HasDerivAt (fun t => a t ^ 3 * deriv φ t)
      (3 * a (x 0) ^ 2 * deriv a (x 0) * deriv φ (x 0) +
        a (x 0) ^ 3 * deriv (deriv φ) (x 0)) (x 0) := by
    convert (hda.pow 3).mul hdφ' using 1
  have hdiv : HasDerivAt (fun t => a t ^ 3 * deriv φ t / N t)
      (((3 * a (x 0) ^ 2 * deriv a (x 0) * deriv φ (x 0) +
          a (x 0) ^ 3 * deriv (deriv φ) (x 0)) * N (x 0) -
        a (x 0) ^ 3 * deriv φ (x 0) * deriv N (x 0)) / N (x 0) ^ 2) (x 0) :=
    hnum.div hdN hN0
  rw [hpdN, hdiv.deriv, iteratedDeriv_succ, iteratedDeriv_one]
  change -(1 / N (x 0) ^ 2) *
      (deriv (deriv φ) (x 0) +
        (N (x 0) * (3 * deriv a (x 0) / (N (x 0) * a (x 0))) - deriv N (x 0) / N (x 0)) *
          deriv φ (x 0)) = _
  field_simp [hN0, ha0]
  ring

/-- Homogeneous Klein–Gordon equation on 4D FLRW spacetime with lapse `N(t)`:
`□φ = V'(φ) ↔ (a³ φ' / N)' = -N a³ V'(φ)`. -/
theorem flrwLapse_kleinGordon_iff {a N : ℝ → ℝ} {k : ℝ}
    {ha : ContDiff ℝ 2 a} {hN : ContDiff ℝ 2 N}
    {x : Fin 4 → ℝ} (hx : x ∈ (flrwLapseMetric a N k ha hN).domain)
    {φ V : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    (flrwLapseMetric a N k ha hN).toMetricField.dAlembertian (fun y => φ (y 0)) x =
        deriv V (φ (x 0)) ↔
      deriv (fun t => a t ^ 3 * deriv φ t / N t) (x 0) =
        -N (x 0) * a (x 0) ^ 3 * deriv V (φ (x 0)) := by
  have hden : N (x 0) * a (x 0) ^ 3 ≠ 0 := mul_ne_zero (ne_of_gt hx.1) (pow_ne_zero 3 hx.2.1)
  rw [flrwLapse_dAlembertian hx hφ, div_eq_iff hden]
  constructor <;> intro h <;> linarith

/-- Homogeneous d'Alembertian on unit-lapse 4D FLRW spacetime:
`□φ = -(a³ φ')' / a³`. -/
theorem flrw_dAlembertian {a : ℝ → ℝ} {k : ℝ} {ha : ContDiff ℝ 2 a}
    {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    (flrw a k ha).dAlembertian (fun y => φ (y 0)) x =
      -deriv (fun t => a t ^ 3 * deriv φ t) (x 0) / a (x 0) ^ 3 := by
  have hx' : x ∈ (flrwLapseMetric a (fun _ => 1) k ha contDiff_const).domain :=
    ⟨zero_lt_one, hx.1, hx.2.2.1, hx.2.1, hx.2.2.2⟩
  have h := flrwLapse_dAlembertian (ha := ha) (hN := contDiff_const) hx' hφ
  rw [flrwLapseMetric_unit_toMetricField] at h
  simpa using h

/-- Homogeneous Klein–Gordon equation on unit-lapse 4D FLRW spacetime:
`□φ = V'(φ) ↔ (a³ φ')' = -a³ V'(φ)`. -/
theorem flrw_kleinGordon_iff {a : ℝ → ℝ} {k : ℝ} {ha : ContDiff ℝ 2 a}
    {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k)
    {φ V : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    (flrw a k ha).dAlembertian (fun y => φ (y 0)) x = deriv V (φ (x 0)) ↔
      deriv (fun t => a t ^ 3 * deriv φ t) (x 0) = -a (x 0) ^ 3 * deriv V (φ (x 0)) := by
  have hden : a (x 0) ^ 3 ≠ 0 := pow_ne_zero 3 hx.1
  rw [flrw_dAlembertian hx hφ, div_eq_iff hden]
  constructor <;> intro h <;> linarith

/-- Homogeneous d'Alembertian on 4D Kantowski–Sachs spacetime with lapse `N(t)`:
`□φ = -(a b² φ' / N)' / (N a b²)`. -/
theorem ksLapse_dAlembertian {a b N : ℝ → ℝ}
    {ha : ContDiff ℝ 2 a} {hb : ContDiff ℝ 2 b} {hN : ContDiff ℝ 2 N}
    {x : Fin 4 → ℝ} (hx : x ∈ (ksLapseMetric a b N ha hb hN).domain)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    (ksLapseMetric a b N ha hb hN).toMetricField.dAlembertian (fun y => φ (y 0)) x =
      -deriv (fun t => a t * b t ^ 2 * deriv φ t / N t) (x 0) /
        (N (x 0) * a (x 0) * b (x 0) ^ 2) := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hb0 : b (x 0) ≠ 0 := hx.2.2.1
  have hg1 : (ksLapseMetric a b N ha hb hN).toMetricField.IsSmooth 1 :=
    fun μ ν => (ksLapseMetric_isSmooth (ha := ha) (hb := hb) (hN := hN) μ ν).of_le (by norm_num)
  rw [(ksLapseMetric a b N ha hb hN).dAlembertian_homogeneous hx hg1 hφ,
      ksLapseMetric_meanCurv hx]
  have hpdN : partialDeriv 0 (ksLapseMetric a b N ha hb hN).N x = deriv N (x 0) := by
    change partialDeriv 0 (fun y : Fin 4 → ℝ => N (y 0)) x = deriv N (x 0)
    simpa using partialDeriv_comp_coord (n := 4) 0 0 (diffAt_of_cd2 hN (x 0))
  have hda := (diffAt_of_cd2 ha (x 0)).hasDerivAt
  have hdb := (diffAt_of_cd2 hb (x 0)).hasDerivAt
  have hdN := (diffAt_of_cd2 hN (x 0)).hasDerivAt
  have hdφ' := (diffAt_deriv_of_cd2 hφ (x 0)).hasDerivAt
  have hnum : HasDerivAt (fun t => a t * b t ^ 2 * deriv φ t)
      ((deriv a (x 0) * b (x 0) ^ 2 + 2 * a (x 0) * b (x 0) * deriv b (x 0)) * deriv φ (x 0) +
        a (x 0) * b (x 0) ^ 2 * deriv (deriv φ) (x 0)) (x 0) := by
    convert (hda.mul (hdb.pow 2)).mul hdφ' using 1
    simp only [Pi.mul_apply, Pi.pow_apply]
    ring
  have hdiv : HasDerivAt (fun t => a t * b t ^ 2 * deriv φ t / N t)
      ((((deriv a (x 0) * b (x 0) ^ 2 + 2 * a (x 0) * b (x 0) * deriv b (x 0)) * deriv φ (x 0) +
          a (x 0) * b (x 0) ^ 2 * deriv (deriv φ) (x 0)) * N (x 0) -
        a (x 0) * b (x 0) ^ 2 * deriv φ (x 0) * deriv N (x 0)) / N (x 0) ^ 2) (x 0) :=
    hnum.div hdN hN0
  rw [hpdN, hdiv.deriv, iteratedDeriv_succ, iteratedDeriv_one]
  change -(1 / N (x 0) ^ 2) *
      (deriv (deriv φ) (x 0) +
        (N (x 0) * ((deriv a (x 0) / a (x 0) + 2 * deriv b (x 0) / b (x 0)) / N (x 0)) -
          deriv N (x 0) / N (x 0)) * deriv φ (x 0)) = _
  field_simp [hN0, ha0, hb0]
  ring

/-- Homogeneous d'Alembertian on unit-lapse 4D Kantowski–Sachs spacetime:
`□φ = -(a b² φ')' / (a b²)`. -/
theorem ks_dAlembertian {a b : ℝ → ℝ} {ha : ContDiff ℝ 2 a} {hb : ContDiff ℝ 2 b}
    {x : Fin 4 → ℝ} (hx : x ∈ ksDomain a b)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    (kantowskiSachs a b ha hb).dAlembertian (fun y => φ (y 0)) x =
      -deriv (fun t => a t * b t ^ 2 * deriv φ t) (x 0) / (a (x 0) * b (x 0) ^ 2) := by
  have hx' : x ∈ (ksLapseMetric a b (fun _ => 1) ha hb contDiff_const).domain :=
    ⟨zero_lt_one, hx.1, hx.2.1, hx.2.2⟩
  have h := ksLapse_dAlembertian (ha := ha) (hb := hb) (hN := contDiff_const) hx' hφ
  rw [ksLapseMetric_unit_toMetricField] at h
  simpa using h

/-- Homogeneous Klein–Gordon equation on unit-lapse 4D Kantowski–Sachs spacetime:
`□φ = V'(φ) ↔ (a b² φ')' = -a b² V'(φ)`. -/
theorem ks_kleinGordon_iff {a b : ℝ → ℝ} {ha : ContDiff ℝ 2 a} {hb : ContDiff ℝ 2 b}
    {x : Fin 4 → ℝ} (hx : x ∈ ksDomain a b)
    {φ V : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    (kantowskiSachs a b ha hb).dAlembertian (fun y => φ (y 0)) x = deriv V (φ (x 0)) ↔
      deriv (fun t => a t * b t ^ 2 * deriv φ t) (x 0) =
        -a (x 0) * b (x 0) ^ 2 * deriv V (φ (x 0)) := by
  have hden : a (x 0) * b (x 0) ^ 2 ≠ 0 := mul_ne_zero hx.1 (pow_ne_zero 2 hx.2.1)
  rw [ks_dAlembertian hx hφ, div_eq_iff hden]
  constructor <;> intro h <;> linarith

/-- Homogeneous d'Alembertian on 4D Bianchi I spacetime with lapse `N(t)`:
`□φ = -(a₁ a₂ a₃ φ' / N)' / (N a₁ a₂ a₃)`. -/
theorem bianchiILapse_dAlembertian {a₁ a₂ a₃ N : ℝ → ℝ}
    {ha₁ : ContDiff ℝ 2 a₁} {ha₂ : ContDiff ℝ 2 a₂} {ha₃ : ContDiff ℝ 2 a₃} {hN : ContDiff ℝ 2 N}
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).domain)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.dAlembertian
        (fun y => φ (y 0)) x =
      -deriv (fun t => a₁ t * a₂ t * a₃ t * deriv φ t / N t) (x 0) /
        (N (x 0) * (a₁ (x 0) * a₂ (x 0) * a₃ (x 0))) := by
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have h1 : a₁ (x 0) ≠ 0 := hx.2.1
  have h2 : a₂ (x 0) ≠ 0 := hx.2.2.1
  have h3 : a₃ (x 0) ≠ 0 := hx.2.2.2
  have hg1 : (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).toMetricField.IsSmooth 1 :=
    fun μ ν => (bianchiILapseMetric_isSmooth (ha₁ := ha₁) (ha₂ := ha₂) (ha₃ := ha₃) (hN := hN)
      μ ν).of_le (by norm_num)
  rw [(bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).dAlembertian_homogeneous hx hg1 hφ,
      bianchiILapseMetric_meanCurv hx]
  have hpdN : partialDeriv 0 (bianchiILapseMetric a₁ a₂ a₃ N ha₁ ha₂ ha₃ hN).N x =
      deriv N (x 0) := by
    change partialDeriv 0 (fun y : Fin 4 → ℝ => N (y 0)) x = deriv N (x 0)
    simpa using partialDeriv_comp_coord (n := 4) 0 0 (diffAt_of_cd2 hN (x 0))
  have hd1 := (diffAt_of_cd2 ha₁ (x 0)).hasDerivAt
  have hd2 := (diffAt_of_cd2 ha₂ (x 0)).hasDerivAt
  have hd3 := (diffAt_of_cd2 ha₃ (x 0)).hasDerivAt
  have hdN := (diffAt_of_cd2 hN (x 0)).hasDerivAt
  have hdφ' := (diffAt_deriv_of_cd2 hφ (x 0)).hasDerivAt
  have hnum : HasDerivAt (fun t => a₁ t * a₂ t * a₃ t * deriv φ t)
      ((deriv a₁ (x 0) * a₂ (x 0) * a₃ (x 0) +
        a₁ (x 0) * deriv a₂ (x 0) * a₃ (x 0) +
        a₁ (x 0) * a₂ (x 0) * deriv a₃ (x 0)) * deriv φ (x 0) +
        a₁ (x 0) * a₂ (x 0) * a₃ (x 0) * deriv (deriv φ) (x 0)) (x 0) := by
    convert ((hd1.mul hd2).mul hd3).mul hdφ' using 1
    simp only [Pi.mul_apply]
    ring
  have hdiv : HasDerivAt (fun t => a₁ t * a₂ t * a₃ t * deriv φ t / N t)
      ((((deriv a₁ (x 0) * a₂ (x 0) * a₃ (x 0) +
          a₁ (x 0) * deriv a₂ (x 0) * a₃ (x 0) +
          a₁ (x 0) * a₂ (x 0) * deriv a₃ (x 0)) * deriv φ (x 0) +
          a₁ (x 0) * a₂ (x 0) * a₃ (x 0) * deriv (deriv φ) (x 0)) * N (x 0) -
        a₁ (x 0) * a₂ (x 0) * a₃ (x 0) * deriv φ (x 0) * deriv N (x 0)) / N (x 0) ^ 2) (x 0) :=
    hnum.div hdN hN0
  rw [hpdN, hdiv.deriv, iteratedDeriv_succ, iteratedDeriv_one]
  change -(1 / N (x 0) ^ 2) *
      (deriv (deriv φ) (x 0) +
        (N (x 0) * ((deriv a₁ (x 0) / a₁ (x 0) + deriv a₂ (x 0) / a₂ (x 0) +
          deriv a₃ (x 0) / a₃ (x 0)) / N (x 0)) - deriv N (x 0) / N (x 0)) *
          deriv φ (x 0)) = _
  field_simp [hN0, h1, h2, h3]
  ring

/-- Homogeneous d'Alembertian on unit-lapse 4D Bianchi I spacetime:
`□φ = -(a₁ a₂ a₃ φ')' / (a₁ a₂ a₃)`. -/
theorem bianchiI_dAlembertian {a₁ a₂ a₃ : ℝ → ℝ}
    {ha₁ : ContDiff ℝ 2 a₁} {ha₂ : ContDiff ℝ 2 a₂} {ha₃ : ContDiff ℝ 2 a₃}
    {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).dAlembertian (fun y => φ (y 0)) x =
      -deriv (fun t => a₁ t * a₂ t * a₃ t * deriv φ t) (x 0) /
        (a₁ (x 0) * a₂ (x 0) * a₃ (x 0)) := by
  have hx' : x ∈ (bianchiILapseMetric a₁ a₂ a₃ (fun _ => 1) ha₁ ha₂ ha₃ contDiff_const).domain :=
    ⟨zero_lt_one, hx.1, hx.2.1, hx.2.2⟩
  have h := bianchiILapse_dAlembertian (ha₁ := ha₁) (ha₂ := ha₂) (ha₃ := ha₃)
    (hN := contDiff_const) hx' hφ
  rw [bianchiILapseMetric_unit_toMetricField] at h
  simpa using h

/-- Homogeneous Klein–Gordon equation on unit-lapse 4D Bianchi I spacetime:
`□φ = V'(φ) ↔ (a₁ a₂ a₃ φ')' = -a₁ a₂ a₃ V'(φ)`. -/
theorem bianchiI_kleinGordon_iff {a₁ a₂ a₃ : ℝ → ℝ}
    {ha₁ : ContDiff ℝ 2 a₁} {ha₂ : ContDiff ℝ 2 a₂} {ha₃ : ContDiff ℝ 2 a₃}
    {x : Fin 4 → ℝ} (hx : x ∈ bianchiIDomain a₁ a₂ a₃)
    {φ V : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).dAlembertian (fun y => φ (y 0)) x = deriv V (φ (x 0)) ↔
      deriv (fun t => a₁ t * a₂ t * a₃ t * deriv φ t) (x 0) =
        -a₁ (x 0) * a₂ (x 0) * a₃ (x 0) * deriv V (φ (x 0)) := by
  have hden : a₁ (x 0) * a₂ (x 0) * a₃ (x 0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hx.1 hx.2.1) hx.2.2
  rw [bianchiI_dAlembertian hx hφ, div_eq_iff hden]
  constructor <;> intro h <;> linarith

end KleinGordon

/-! ### 5. Multi-component perfect fluids and Friedmann equations with lapse `N(t)` -/

/-- A homogeneous perfect fluid component specified by its time-dependent energy density `ρ`
and pressure `p`. -/
structure FluidComponent where
  /-- Energy density `ρ(t)`. -/
  ρ : ℝ → ℝ
  /-- Pressure `p(t)`. -/
  p : ℝ → ℝ

namespace MetricField

/-- Total stress-energy tensor of a list of non-interacting comoving perfect fluid components. -/
noncomputable def multiFluidStress {n : ℕ} [NeZero n] (g : MetricField n)
    (comps : List FluidComponent) (u : (Fin n → ℝ) → (Fin n → ℝ))
    (μ ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  (comps.map (fun c => g.perfectFluidStress (fun y => c.ρ (y 0)) (fun y => c.p (y 0)) u μ ν x)).sum

/-- The sum of stress-energy tensors of comoving perfect fluid components equals the stress-energy
tensor of a single perfect fluid with total energy density `∑ ρ_i` and total pressure `∑ p_i`. -/
theorem multiFluidStress_eq_perfectFluidStress {n : ℕ} [NeZero n] (g : MetricField n)
    (comps : List FluidComponent) (u : (Fin n → ℝ) → (Fin n → ℝ))
    (μ ν : Fin n) (x : Fin n → ℝ) :
    g.multiFluidStress comps u μ ν x =
      g.perfectFluidStress
        (fun y => (comps.map (fun c => c.ρ (y 0))).sum)
        (fun y => (comps.map (fun c => c.p (y 0))).sum) u μ ν x := by
  induction comps with
  | nil =>
    simp [multiFluidStress, perfectFluidStress]
  | cons c cs ih =>
    simp only [multiFluidStress, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    unfold perfectFluidStress
    ring

end MetricField

section FLRWLapseFriedmann

variable {a N : ℝ → ℝ} {k : ℝ} {ha : ContDiff ℝ 2 a} {hN : ContDiff ℝ 2 N}

private lemma flrwLapseMetric_N_apply (x : Fin 4 → ℝ) :
    (flrwLapseMetric a N k ha hN).N x = N (x 0) := rfl

private lemma flrwLapseMetric_h_eq (M₁ M₂ : ℝ → ℝ) (hM₁ : ContDiff ℝ 2 M₁) (hM₂ : ContDiff ℝ 2 M₂)
    (x : Fin 4 → ℝ) (i j : Fin 3) :
    (flrwLapseMetric a M₁ k ha hM₁).h x i j = (flrwLapseMetric a M₂ k ha hM₂).h x i j := by
  rw [← LapseMetric.toMetricField_val_ij, ← LapseMetric.toMetricField_val_ij,
      flrwLapseMetric_toMetricField, flrwLapseMetric_toMetricField]
  simp only [DiagonalMetric.toMetricField, flrwLapseDiag, Matrix.diagonal_apply]
  split_ifs with hij
  · fin_cases i <;> rfl
  · rfl

private lemma flrwLapseMetric_h_offDiag (x : Fin 4 → ℝ) {i j : Fin 3} (hij : i ≠ j) :
    (flrwLapseMetric a N k ha hN).h x i j = 0 := by
  rw [← LapseMetric.toMetricField_val_ij, flrwLapseMetric_toMetricField]
  exact (flrwLapseDiag a N k ha hN).toMetricField_val_offDiag x
    (fun h => hij (Fin.succ_injective _ h))

/-- Helper: `R^0_{i+1, 0, j+1} = (a'' / (a N²) - a' N' / (a N³)) h_{ij}` on `flrwLapseMetric`. -/
private theorem flrwLapse_riemann_0i0j {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) (i j : Fin 3) :
    (flrwLapseMetric a N k ha hN).toMetricField.riemann 0 i.succ 0 j.succ x =
      (iteratedDeriv 2 a (x 0) / (a (x 0) * N (x 0) ^ 2) -
        deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3)) *
        (flrwLapseMetric a N k ha hN).h x i j := by
  let lm := flrwLapseMetric a N k ha hN
  have hg1 : lm.toMetricField.IsSmooth 1 :=
    fun μ ν => (flrwLapseMetric_isSmooth (ha := ha) (hN := hN) μ ν).of_le (by norm_num)
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hpdN_spatial : ∀ y ∈ lm.domain, ∀ p : Fin 3, partialDeriv p.succ lm.N y = 0 := by
    intro y _ p
    change partialDeriv p.succ (fun z : Fin 4 → ℝ => N (z 0)) y = 0
    have hne : (0 : Fin 4) ≠ p.succ := (Fin.succ_ne_zero p).symm
    simpa [hne] using partialDeriv_comp_coord (n := 4) p.succ 0 (diffAt_of_cd2 hN (y 0))
  have hpdN0 : partialDeriv 0 lm.N x = deriv N (x 0) := by
    change partialDeriv 0 (fun z : Fin 4 → ℝ => N (z 0)) x = deriv N (x 0)
    simpa using partialDeriv_comp_coord (n := 4) 0 0 (diffAt_of_cd2 hN (x 0))
  have hchr00i : ∀ y ∈ lm.domain, ∀ p : Fin 3, lm.toMetricField.christoffel 0 0 p.succ y = 0 := by
    intro y hy p
    rw [lm.christoffel_00i hy hg1 p, hpdN_spatial y hy p, zero_div]
  have hchr0i0 : ∀ y ∈ lm.domain, ∀ p : Fin 3, lm.toMetricField.christoffel 0 p.succ 0 y = 0 := by
    intro y hy p
    rw [lm.christoffel_0i0 hy hg1 p, hpdN_spatial y hy p, zero_div]
  have hpd2 : partialDeriv j.succ (lm.toMetricField.christoffel 0 0 i.succ) x = 0 := by
    rw [partialDeriv_congr_on j.succ lm.isOpen_domain hx (fun y hy => hchr00i y hy i)]
    exact partialDeriv_const j.succ 0 x
  have hchr0ji : ∀ y ∈ lm.domain, ∀ p q : Fin 3,
      lm.toMetricField.christoffel 0 q.succ p.succ y =
        (deriv a (y 0) / (N (y 0) ^ 2 * a (y 0))) * lm.h y p q := by
    intro y hy p q
    rw [lm.christoffel_0ij hy q p, flrwLapseMetric_extCurv hy q p, lm.h_symm_apply hy q p,
        flrwLapseMetric_N_apply]
    have hNy : N (y 0) ≠ 0 := ne_of_gt hy.1
    field_simp [hNy]
  have hpd1 : partialDeriv 0 (lm.toMetricField.christoffel 0 j.succ i.succ) x =
      ((deriv a (x 0) ^ 2 + a (x 0) * deriv (deriv a) (x 0)) / (a (x 0) ^ 2 * N (x 0) ^ 2) -
        2 * deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3)) * lm.h x i j := by
    rw [partialDeriv_congr_on 0 lm.isOpen_domain hx (fun y hy => hchr0ji y hy i j)]
    have hratio : HasDerivAt (fun t => deriv a t / (N t ^ 2 * a t))
        ((deriv (deriv a) (x 0) * (N (x 0) ^ 2 * a (x 0)) -
          deriv a (x 0) * (2 * N (x 0) * deriv N (x 0) * a (x 0) + N (x 0) ^ 2 * deriv a (x 0))) /
          (N (x 0) ^ 2 * a (x 0)) ^ 2) (x 0) := by
      have hden : HasDerivAt (fun t => N t ^ 2 * a t)
          (2 * N (x 0) * deriv N (x 0) * a (x 0) + N (x 0) ^ 2 * deriv a (x 0)) (x 0) := by
        convert ((diffAt_of_cd2 hN (x 0)).hasDerivAt.pow 2).mul
          (diffAt_of_cd2 ha (x 0)).hasDerivAt using 1
        simp only [Pi.pow_apply]
        ring
      exact (diffAt_deriv_of_cd2 ha (x 0)).hasDerivAt.div hden
        (mul_ne_zero (pow_ne_zero 2 hN0) ha0)
    have hdiff_ratio : DifferentiableAt ℝ (fun y : Fin 4 → ℝ =>
        deriv a (y 0) / (N (y 0) ^ 2 * a (y 0))) x := by
      have h := DifferentiableAt.comp
        (g := fun t : ℝ => deriv a t / (N t ^ 2 * a t))
        (f := fun y : Fin 4 → ℝ => y 0) x hratio.differentiableAt (differentiableAt_apply 0 x)
      exact h
    have hdiff_h : DifferentiableAt ℝ (fun y => lm.h y i j) x :=
      differentiableAt_of_contDiffOn lm.isOpen_domain hx le_rfl (lm.contDiffOn_h hg1 i j)
    have hpd_h : partialDeriv 0 (fun y => lm.h y i j) x =
        2 * (deriv a (x 0) / a (x 0)) * lm.h x i j := by
      have hK := flrwLapseMetric_extCurv hx i j
      unfold LapseMetric.extCurv at hK
      rw [flrwLapseMetric_N_apply] at hK
      have hK' := congrArg (fun z => 2 * N (x 0) * z) hK
      have hl : 2 * N (x 0) * (1 / (2 * N (x 0)) * partialDeriv 0 (fun y => lm.h y i j) x) =
          partialDeriv 0 (fun y => lm.h y i j) x := by field_simp [hN0]
      rw [hl] at hK'
      rw [hK']
      field_simp [hN0, ha0]
      rfl
    rw [partialDeriv_mul 0 hdiff_ratio hdiff_h,
        partialDeriv_comp_coord (n := 4) (φ := fun t => deriv a t / (N t ^ 2 * a t)) 0 0
          hratio.differentiableAt,
        hratio.deriv, hpd_h]
    simp only [↓reduceIte]
    field_simp [hN0, ha0]
    ring
  unfold MetricField.riemann
  rw [Fin.sum_univ_succ (n := 3), Fin.sum_univ_succ (n := 3), hpd1, hpd2,
      lm.christoffel_000 hx hg1, hpdN0, hchr0ji x hx i j, hchr0i0 x hx j, flrwLapseMetric_N_apply]
  have hsum1 : ∑ p : Fin 3, lm.toMetricField.christoffel 0 0 p.succ x *
      lm.toMetricField.christoffel p.succ j.succ i.succ x = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [hchr00i x hx p, zero_mul]
  have hsum2 : ∑ p : Fin 3, lm.toMetricField.christoffel 0 j.succ p.succ x *
      lm.toMetricField.christoffel p.succ 0 i.succ x =
      (deriv a (x 0) ^ 2 / (a (x 0) ^ 2 * N (x 0) ^ 2)) * lm.h x i j := by
    calc
      ∑ p : Fin 3, lm.toMetricField.christoffel 0 j.succ p.succ x *
          lm.toMetricField.christoffel p.succ 0 i.succ x
        = ∑ p : Fin 3, ((deriv a (x 0) / (N (x 0) ^ 2 * a (x 0))) * lm.h x p j) *
            (N (x 0) * (if p = i then deriv a (x 0) / (N (x 0) * a (x 0)) else 0)) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hchr0ji x hx p j, lm.christoffel_i0j hx p i, flrwLapseMetric_extCurvMixed hx p i,
              flrwLapseMetric_N_apply]
      _ = (deriv a (x 0) / (N (x 0) ^ 2 * a (x 0))) * lm.h x i j *
            (N (x 0) * (deriv a (x 0) / (N (x 0) * a (x 0)))) := by
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      _ = (deriv a (x 0) ^ 2 / (a (x 0) ^ 2 * N (x 0) ^ 2)) * lm.h x i j := by
          field_simp [hN0, ha0]
  rw [hsum1, hsum2, iter_eq]
  field_simp [hN0, ha0]
  ring
  where
    iter_eq : deriv (deriv a) (x 0) = iteratedDeriv 2 a (x 0) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]

/-- Helper: spatial Ricci tensor components of `flrwLapseMetric` expressed via comparison with
unit-lapse `flrw`. -/
private theorem flrwLapse_ricci_ij {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) (i j : Fin 3) :
    (flrwLapseMetric a N k ha hN).toMetricField.ricci i.succ j.succ x =
      (if i = j then
        (iteratedDeriv 2 a (x 0) / (a (x 0) * N (x 0) ^ 2) -
          deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3) +
          2 * deriv a (x 0) ^ 2 / (a (x 0) ^ 2 * N (x 0) ^ 2) +
          2 * k / a (x 0) ^ 2) * (flrwLapseMetric a N k ha hN).h x i j
       else 0) := by
  let lm := flrwLapseMetric a N k ha hN
  let lm1 := flrwLapseMetric a (fun _ => 1) k ha contDiff_const
  have hx1 : x ∈ lm1.domain := ⟨zero_lt_one, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩
  have hx_flrw : x ∈ flrwDomain a k := ⟨hx.2.1, hx.2.2.2.1, hx.2.2.1, hx.2.2.2.2⟩
  have hslice_eq : lm.sliceMetric (x 0) = lm1.sliceMetric (x 0) := by
    refine metricField_eq_of_fields ?_ ?_
    · ext z
      simp only [LapseMetric.sliceMetric, lm, lm1, flrwLapseMetric, flrwLapseDiag, flrwLapseDomain,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, h2⟩ => ⟨zero_lt_one, h2⟩, fun ⟨_, h2⟩ => ⟨hx.1, h2⟩⟩
    · funext z p q
      exact flrwLapseMetric_h_eq N (fun _ => 1) hN contDiff_const (Fin.cons (x 0) z) p q
  have hspatial_ricci : ∀ (M : ℝ → ℝ) (hM : ContDiff ℝ 2 M)
      (hMx : x ∈ (flrwLapseMetric a M k ha hM).domain),
      (flrwLapseMetric a M k ha hM).toMetricField.ricci i.succ j.succ x =
        (flrwLapseMetric a M k ha hM).toMetricField.riemann 0 i.succ 0 j.succ x +
        ((flrwLapseMetric a M k ha hM).sliceMetric (x 0)).ricci i j (Fin.tail x) +
        2 * (deriv a (x 0) / (M (x 0) * a (x 0))) ^ 2 *
          (flrwLapseMetric a M k ha hM).h x i j := by
    intro M hM hMx
    unfold MetricField.ricci
    rw [Fin.sum_univ_succ]
    have hsum :
        ∑ p : Fin 3, (flrwLapseMetric a M k ha hM).toMetricField.riemann
            p.succ i.succ p.succ j.succ x =
          (∑ p : Fin 3, ((flrwLapseMetric a M k ha hM).sliceMetric (x 0)).riemann
            p i p j (Fin.tail x)) +
          2 * (deriv a (x 0) / (M (x 0) * a (x 0))) ^ 2 *
            (flrwLapseMetric a M k ha hM).h x i j := by
      have hterm : ∀ p : Fin 3,
          (flrwLapseMetric a M k ha hM).toMetricField.riemann p.succ i.succ p.succ j.succ x =
            ((flrwLapseMetric a M k ha hM).sliceMetric (x 0)).riemann p i p j (Fin.tail x) +
            (-1) * ((if p = j then deriv a (x 0) / (M (x 0) * a (x 0)) else 0) *
                (deriv a (x 0) / (M (x 0) * a (x 0)) * (flrwLapseMetric a M k ha hM).h x i p) -
              (deriv a (x 0) / (M (x 0) * a (x 0))) *
                (deriv a (x 0) / (M (x 0) * a (x 0)) * (flrwLapseMetric a M k ha hM).h x i j)) := by
        intro p
        rw [(flrwLapseMetric a M k ha hM).gauss_equation_riemann hMx
              (flrwLapseMetric_isSmooth (ha := ha) (hN := hM)) p i p j,
            flrwLapseMetric_extCurvMixed hMx p j, flrwLapseMetric_extCurv hMx i p,
            flrwLapseMetric_extCurvMixed hMx p p, flrwLapseMetric_extCurv hMx i j]
        simp only [↓reduceIte]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      simp only [mul_sub, neg_one_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ite_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsum]
    ring
  have hR_lm := hspatial_ricci N hN hx
  have hR_lm1 := hspatial_ricci (fun _ => 1) contDiff_const hx1
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hR_diff : lm.toMetricField.ricci i.succ j.succ x -
      lm1.toMetricField.ricci i.succ j.succ x =
      (lm.toMetricField.riemann 0 i.succ 0 j.succ x -
        lm1.toMetricField.riemann 0 i.succ 0 j.succ x) +
      2 * ((deriv a (x 0) / (N (x 0) * a (x 0))) ^ 2 - (deriv a (x 0) / a (x 0)) ^ 2) *
        lm.h x i j := by
    have hh_eq : lm1.h x i j = lm.h x i j :=
      flrwLapseMetric_h_eq (fun _ => 1) N contDiff_const hN x i j
    rw [hR_lm, hR_lm1, hslice_eq, hh_eq]
    simp only [one_mul]
    ring
  rw [flrwLapse_riemann_0i0j hx i j, flrwLapse_riemann_0i0j hx1 i j] at hR_diff
  have hlm1_ricci : lm1.toMetricField.ricci i.succ j.succ x =
      if i = j then
        (iteratedDeriv 2 a (x 0) / a (x 0) + 2 * deriv a (x 0) ^ 2 / a (x 0) ^ 2 +
          2 * k / a (x 0) ^ 2) * lm.h x i j
      else 0 := by
    rw [show lm1.toMetricField = flrw a k ha from flrwLapseMetric_unit_toMetricField]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [flrw_ricci_spatial hx_flrw (Fin.succ_ne_zero i), iteratedDeriv_succ, iteratedDeriv_one]
      have hval : (flrw a k ha).val x i.succ i.succ = lm.h x i i := by
        rw [← flrwLapseMetric_unit_toMetricField (a := a) (k := k) (ha := ha),
            LapseMetric.toMetricField_val_ij]
        exact flrwLapseMetric_h_eq (fun _ => 1) N contDiff_const hN x i i
      rw [hval]
    · simp only [hij, ↓reduceIte]
      exact flrw_ricci_offDiag hx_flrw (by intro h; exact hij (Fin.succ_injective _ h))
  rw [hlm1_ricci] at hR_diff
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, deriv_const', one_pow, mul_one, mul_zero, zero_div, sub_zero] at hR_diff ⊢
    have hh_eq : lm1.h x i i = lm.h x i i :=
      flrwLapseMetric_h_eq (fun _ => 1) N contDiff_const hN x i i
    rw [hh_eq] at hR_diff
    have hgoal : lm.toMetricField.ricci i.succ i.succ x =
        (iteratedDeriv 2 a (x 0) / (a (x 0) * N (x 0) ^ 2) -
          deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3) +
          2 * deriv a (x 0) ^ 2 / (a (x 0) ^ 2 * N (x 0) ^ 2) +
          2 * k / a (x 0) ^ 2) * lm.h x i i := by
      have halg :
          (iteratedDeriv 2 a (x 0) / (a (x 0) * N (x 0) ^ 2) -
            deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3)) * lm.h x i i -
          iteratedDeriv 2 a (x 0) / a (x 0) * lm.h x i i +
          2 * ((deriv a (x 0) / (N (x 0) * a (x 0))) ^ 2 - (deriv a (x 0) / a (x 0)) ^ 2) *
            lm.h x i i +
          (iteratedDeriv 2 a (x 0) / a (x 0) + 2 * deriv a (x 0) ^ 2 / a (x 0) ^ 2 +
            2 * k / a (x 0) ^ 2) * lm.h x i i =
          (iteratedDeriv 2 a (x 0) / (a (x 0) * N (x 0) ^ 2) -
            deriv a (x 0) * deriv N (x 0) / (a (x 0) * N (x 0) ^ 3) +
            2 * deriv a (x 0) ^ 2 / (a (x 0) ^ 2 * N (x 0) ^ 2) +
            2 * k / a (x 0) ^ 2) * lm.h x i i := by
        field_simp [hN0, ha0]
        ring
      linarith
    exact hgoal
  · simp only [hij, ↓reduceIte] at hR_diff ⊢
    have hh0 : lm.h x i j = 0 := flrwLapseMetric_h_offDiag x hij
    have hh10 : lm1.h x i j = 0 := flrwLapseMetric_h_offDiag x hij
    rw [hh0, hh10] at hR_diff
    linarith

/-- Spatial diagonal Einstein tensor components of 4D FLRW spacetime with lapse `N(t)`:
for `i ≠ 0`, `G_{ii} = -(2 a'' / (N² a) - 2 a' N' / (N³ a) + (a')² / (N² a²) + k / a²) g_{ii}`. -/
theorem flrwLapse_einstein_spatial {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) {i : Fin 4} (hi : i ≠ 0) :
    (flrwLapseMetric a N k ha hN).toMetricField.einstein i i x =
      -(2 * iteratedDeriv 2 a (x 0) / (N (x 0) ^ 2 * a (x 0)) -
        2 * deriv a (x 0) * deriv N (x 0) / (N (x 0) ^ 3 * a (x 0)) +
        deriv a (x 0) ^ 2 / (N (x 0) ^ 2 * a (x 0) ^ 2) +
        k / a (x 0) ^ 2) * (flrwLapseMetric a N k ha hN).toMetricField.val x i i := by
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  unfold MetricField.einstein
  rw [flrwLapse_ricci_ij hx j j, flrwLapse_scalarCurvature hx,
      LapseMetric.toMetricField_val_ij, iteratedDeriv_succ, iteratedDeriv_one]
  simp only [↓reduceIte]
  field_simp [hN0, ha0]
  ring

/-- Off-diagonal Einstein tensor components of 4D FLRW spacetime with lapse `N(t)` vanish:
`G_{μν} = 0` for `μ ≠ ν`. -/
theorem flrwLapse_einstein_offdiag {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (flrwLapseMetric a N k ha hN).toMetricField.einstein μ ν x = 0 := by
  let lm := flrwLapseMetric a N k ha hN
  have hg2 : lm.toMetricField.IsSmooth 2 := flrwLapseMetric_isSmooth (ha := ha) (hN := hN)
  have h0i : ∀ i : Fin 3, lm.toMetricField.einstein 0 i.succ x = 0 := by
    intro i
    rw [lm.momentum_constraint hx hg2 i]
    have hpdK : partialDeriv i.succ lm.meanCurv x = 0 := by
      rw [partialDeriv_congr_on i.succ lm.isOpen_domain hx
        (fun y hy => flrwLapseMetric_meanCurv hy)]
      have hdiff : DifferentiableAt ℝ (fun t => 3 * deriv a t / (N t * a t)) (x 0) :=
        ((diffAt_deriv_of_cd2 ha (x 0)).const_mul 3).div
          ((diffAt_of_cd2 hN (x 0)).mul (diffAt_of_cd2 ha (x 0)))
          (mul_ne_zero (ne_of_gt hx.1) hx.2.1)
      have hne : (0 : Fin 4) ≠ i.succ := (Fin.succ_ne_zero i).symm
      simpa [hne] using partialDeriv_comp_coord (n := 4)
        (φ := fun t => 3 * deriv a t / (N t * a t)) i.succ 0 hdiff
    have hdivK : (lm.sliceMetric (x 0)).divTensor02
        (fun y a b => lm.extCurv a b (Fin.cons (x 0) y)) i (Fin.tail x) = 0 := by
      have hx_slice : Fin.tail x ∈ (lm.sliceMetric (x 0)).domain := lm.mem_sliceMetric_domain hx
      have hslice_sm : (lm.sliceMetric (x 0)).IsSmooth 1 :=
        lm.sliceMetric_isSmooth (fun a b => (hg2 a b).of_le (by norm_num)) (x 0)
      unfold MetricField.divTensor02
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
      have hcov : (lm.sliceMetric (x 0)).covDerivTensor02
          (fun y a b => lm.extCurv a b (Fin.cons (x 0) y)) q p i (Fin.tail x) = 0 := by
        let c : ℝ := deriv a (x 0) / (N (x 0) * a (x 0))
        have hcongr : ∀ y ∈ (lm.sliceMetric (x 0)).domain, ∀ a b : Fin 3,
            lm.extCurv a b (Fin.cons (x 0) y) = c * (lm.sliceMetric (x 0)).val y a b := by
          intro y hy a b
          have hy' : Fin.cons (x 0) y ∈ lm.domain := hy
          simpa [c, LapseMetric.sliceMetric] using flrwLapseMetric_extCurv hy' a b
        have hsmul := (lm.sliceMetric (x 0)).covDerivTensor02_smul_metric hx_slice hslice_sm
          (differentiableAt_const c) q p i
        rw [partialDeriv_const, zero_mul] at hsmul
        unfold MetricField.covDerivTensor02 at hsmul ⊢
        rw [partialDeriv_congr_on q (lm.sliceMetric (x 0)).isOpen_domain hx_slice
          (fun y hy => hcongr y hy p i)]
        simp_rw [hcongr (Fin.tail x) hx_slice]
        exact hsmul
      rw [hcov, mul_zero]
    rw [hdivK, hpdK, sub_self, mul_zero]
  cases μ using Fin.cases with
  | zero =>
    cases ν using Fin.cases with
    | zero => exact absurd rfl hμν
    | succ j => exact h0i j
  | succ i =>
    cases ν using Fin.cases with
    | zero =>
      rw [lm.toMetricField.einstein_symm hx hg2 i.succ 0]
      exact h0i i
    | succ j =>
      have hij : i ≠ j := fun h => hμν (congrArg Fin.succ h)
      unfold MetricField.einstein
      rw [flrwLapse_ricci_ij hx i j]
      simp only [hij, ↓reduceIte, LapseMetric.toMetricField_val_ij]
      rw [flrwLapseMetric_h_offDiag x hij]
      ring

/-- Friedmann equations for 4D FLRW spacetime with lapse `N(t)`, cosmological constant `Λ`,
coupling `κ²`, and a comoving perfect fluid `(ρ(t), p(t))`. -/
theorem flrwLapse_friedmann_iff {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain)
    (ρ p : ℝ → ℝ) (Λ κ : ℝ) :
    (∀ μ ν : Fin 4,
      (flrwLapseMetric a N k ha hN).toMetricField.einstein μ ν x +
        Λ * (flrwLapseMetric a N k ha hN).toMetricField.val x μ ν =
      κ ^ 2 * (flrwLapseMetric a N k ha hN).toMetricField.perfectFluidStress
        (fun y => ρ (y 0)) (fun y => p (y 0))
        (flrwLapseMetric a N k ha hN).comovingUnit μ ν x) ↔
    (3 * (deriv a (x 0) ^ 2 / (N (x 0) ^ 2 * a (x 0) ^ 2) + k / a (x 0) ^ 2) =
        κ ^ 2 * ρ (x 0) + Λ) ∧
    (-(2 * iteratedDeriv 2 a (x 0) / (N (x 0) ^ 2 * a (x 0)) -
        2 * deriv a (x 0) * deriv N (x 0) / (N (x 0) ^ 3 * a (x 0)) +
        deriv a (x 0) ^ 2 / (N (x 0) ^ 2 * a (x 0) ^ 2) + k / a (x 0) ^ 2) =
        κ ^ 2 * p (x 0) - Λ) := by
  let lm := flrwLapseMetric a N k ha hN
  have hN0 : N (x 0) ≠ 0 := ne_of_gt hx.1
  have hN2 : N (x 0) ^ 2 ≠ 0 := pow_ne_zero 2 hN0
  have ha0 : a (x 0) ≠ 0 := hx.2.1
  have hkr : 1 - k * (x 1) ^ 2 ≠ 0 := ne_of_gt hx.2.2.2.1
  constructor
  · intro hEFE
    constructor
    · have h0 := hEFE 0 0
      rw [flrwLapse_einstein_00 hx, LapseMetric.toMetricField_val_00,
          lm.perfectFluidStress_comovingUnit_00 hx] at h0
      change 3 * (deriv a (x 0) ^ 2 / a (x 0) ^ 2 + k * N (x 0) ^ 2 / a (x 0) ^ 2) +
          Λ * (-1 * N (x 0) ^ 2) = κ ^ 2 * (ρ (x 0) * N (x 0) ^ 2) at h0
      have hmul :
          (3 * (deriv a (x 0) ^ 2 / (N (x 0) ^ 2 * a (x 0) ^ 2) + k / a (x 0) ^ 2)) *
            N (x 0) ^ 2 = (κ ^ 2 * ρ (x 0) + Λ) * N (x 0) ^ 2 := by
        have hstep :
            (3 * (deriv a (x 0) ^ 2 / (N (x 0) ^ 2 * a (x 0) ^ 2) + k / a (x 0) ^ 2)) *
              N (x 0) ^ 2 =
            3 * (deriv a (x 0) ^ 2 / a (x 0) ^ 2 + k * N (x 0) ^ 2 / a (x 0) ^ 2) := by
          field_simp [hN0, ha0]
        linarith
      exact mul_right_cancel₀ hN2 hmul
    · have h1 := hEFE 1 1
      have h10 : (1 : Fin 4) ≠ 0 := by decide
      rw [flrwLapse_einstein_spatial hx h10] at h1
      have hT11 : lm.toMetricField.perfectFluidStress (fun y => ρ (y 0)) (fun y => p (y 0))
          lm.comovingUnit 1 1 x = p (x 0) * lm.toMetricField.val x 1 1 :=
        lm.perfectFluidStress_comovingUnit_ij x _ _ 0 0
      rw [hT11] at h1
      have hg11 : lm.toMetricField.val x 1 1 ≠ 0 := by
        change a (x 0) ^ 2 / (1 - k * (x 1) ^ 2) ≠ 0
        exact div_ne_zero (pow_ne_zero 2 ha0) hkr
      have hmul :
          (-(2 * iteratedDeriv 2 a (x 0) / (N (x 0) ^ 2 * a (x 0)) -
              2 * deriv a (x 0) * deriv N (x 0) / (N (x 0) ^ 3 * a (x 0)) +
              deriv a (x 0) ^ 2 / (N (x 0) ^ 2 * a (x 0) ^ 2) + k / a (x 0) ^ 2)) *
            lm.toMetricField.val x 1 1 =
          (κ ^ 2 * p (x 0) - Λ) * lm.toMetricField.val x 1 1 := by
        linarith
      exact mul_right_cancel₀ hg11 hmul
  · rintro ⟨hF1, hF2⟩ μ ν
    by_cases hμν : μ = ν
    · subst hμν
      by_cases hμ0 : μ = 0
      · subst hμ0
        rw [flrwLapse_einstein_00 hx, LapseMetric.toMetricField_val_00,
            lm.perfectFluidStress_comovingUnit_00 hx]
        change 3 * (deriv a (x 0) ^ 2 / a (x 0) ^ 2 + k * N (x 0) ^ 2 / a (x 0) ^ 2) +
            Λ * (-1 * N (x 0) ^ 2) = κ ^ 2 * (ρ (x 0) * N (x 0) ^ 2)
        have h1 := congrArg (fun z => z * N (x 0) ^ 2) hF1
        have hstep :
            3 * (deriv a (x 0) ^ 2 / (N (x 0) ^ 2 * a (x 0) ^ 2) + k / a (x 0) ^ 2) *
              N (x 0) ^ 2 =
            3 * (deriv a (x 0) ^ 2 / a (x 0) ^ 2 + k * N (x 0) ^ 2 / a (x 0) ^ 2) := by
          field_simp [hN0, ha0]
        linarith
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hμ0
        rw [flrwLapse_einstein_spatial hx (Fin.succ_ne_zero j)]
        have hTjj : lm.toMetricField.perfectFluidStress (fun y => ρ (y 0)) (fun y => p (y 0))
            lm.comovingUnit j.succ j.succ x = p (x 0) * lm.toMetricField.val x j.succ j.succ :=
          lm.perfectFluidStress_comovingUnit_ij x _ _ j j
        rw [hTjj]
        have h2 := congrArg (fun z => z * lm.toMetricField.val x j.succ j.succ) hF2
        linarith
    · rw [flrwLapse_einstein_offdiag hx hμν]
      have hg0 : lm.toMetricField.val x μ ν = 0 := by
        rw [flrwLapseMetric_toMetricField]
        exact (flrwLapseDiag a N k ha hN).toMetricField_val_offDiag x hμν
      have hT0 : lm.toMetricField.perfectFluidStress (fun y => ρ (y 0)) (fun y => p (y 0))
          lm.comovingUnit μ ν x = 0 := by
        cases μ using Fin.cases with
        | zero =>
          cases ν using Fin.cases with
          | zero => exact absurd rfl hμν
          | succ j => exact lm.perfectFluidStress_comovingUnit_0i x _ _ j
        | succ i =>
          cases ν using Fin.cases with
          | zero => exact lm.perfectFluidStress_comovingUnit_i0 x _ _ i
          | succ j =>
            have hij : i ≠ j := fun h => hμν (congrArg Fin.succ h)
            rw [lm.perfectFluidStress_comovingUnit_ij x _ _ i j,
                flrwLapseMetric_h_offDiag x hij, mul_zero]
      rw [hg0, hT0]
      ring

/-- Friedmann equations for 4D FLRW spacetime with lapse `N(t)` and a list of non-interacting
comoving perfect fluid components. -/
theorem flrwLapse_friedmann_list_iff {x : Fin 4 → ℝ}
    (hx : x ∈ (flrwLapseMetric a N k ha hN).domain)
    (comps : List FluidComponent) (Λ κ : ℝ) :
    (∀ μ ν : Fin 4,
      (flrwLapseMetric a N k ha hN).toMetricField.einstein μ ν x +
        Λ * (flrwLapseMetric a N k ha hN).toMetricField.val x μ ν =
      κ ^ 2 * (flrwLapseMetric a N k ha hN).toMetricField.multiFluidStress
        comps (flrwLapseMetric a N k ha hN).comovingUnit μ ν x) ↔
    (3 * (deriv a (x 0) ^ 2 / (N (x 0) ^ 2 * a (x 0) ^ 2) + k / a (x 0) ^ 2) =
        κ ^ 2 * (comps.map (fun c => c.ρ (x 0))).sum + Λ) ∧
    (-(2 * iteratedDeriv 2 a (x 0) / (N (x 0) ^ 2 * a (x 0)) -
        2 * deriv a (x 0) * deriv N (x 0) / (N (x 0) ^ 3 * a (x 0)) +
        deriv a (x 0) ^ 2 / (N (x 0) ^ 2 * a (x 0) ^ 2) + k / a (x 0) ^ 2) =
        κ ^ 2 * (comps.map (fun c => c.p (x 0))).sum - Λ) := by
  have h := flrwLapse_friedmann_iff (ha := ha) (hN := hN) hx
    (fun t => (comps.map (fun c => c.ρ t)).sum)
    (fun t => (comps.map (fun c => c.p t)).sum) Λ κ
  refine Iff.trans ?_ h
  constructor <;> intro hEFE μ ν <;>
    simpa only [MetricField.multiFluidStress_eq_perfectFluidStress] using hEFE μ ν

/-- Friedmann equations for unit-lapse 4D FLRW spacetime with a list of non-interacting
comoving perfect fluid components. -/
theorem flrw_friedmann_list_iff {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain a k)
    (comps : List FluidComponent) (Λ κ : ℝ) :
    (∀ μ ν : Fin 4,
      (flrw a k ha).einstein μ ν x + Λ * (flrw a k ha).val x μ ν =
      κ ^ 2 * (flrw a k ha).multiFluidStress comps (fun _ => Pi.single 0 1) μ ν x) ↔
    (3 * (deriv a (x 0) ^ 2 / a (x 0) ^ 2 + k / a (x 0) ^ 2) =
        κ ^ 2 * (comps.map (fun c => c.ρ (x 0))).sum + Λ) ∧
    (-(2 * iteratedDeriv 2 a (x 0) / a (x 0) +
        deriv a (x 0) ^ 2 / a (x 0) ^ 2 + k / a (x 0) ^ 2) =
        κ ^ 2 * (comps.map (fun c => c.p (x 0))).sum - Λ) := by
  have hx' : x ∈ (flrwLapseMetric a (fun _ => 1) k ha contDiff_const).domain :=
    ⟨zero_lt_one, hx.1, hx.2.2.1, hx.2.1, hx.2.2.2⟩
  have h := flrwLapse_friedmann_list_iff (ha := ha) (hN := contDiff_const) hx' comps Λ κ
  rw [flrwLapseMetric_unit_toMetricField,
      comovingUnit_unit_eq (flrwLapseMetric a (fun _ => 1) k ha contDiff_const) rfl] at h
  simpa [deriv_const'] using h

end FLRWLapseFriedmann

end PseudoRiemannian
