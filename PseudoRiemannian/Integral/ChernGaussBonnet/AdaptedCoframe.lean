import PseudoRiemannian.Hypersurface.GaussCodazzi
import PseudoRiemannian.Integral.ChernGaussBonnet.TransgressionDef
import PseudoRiemannian.Integral.ChernGaussBonnet.LeviCivita3

/-!
# Adapted orthonormal coframes and Myers–Chern transgression definitions

Part of the 4D Chern–Gauss–Bonnet formalization (`PseudoRiemannian.Integral.ChernGaussBonnet`).
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

namespace GaussianNormalMetric

variable {s : ℝ} (gn : GaussianNormalMetric 3 s)

/-- An orthonormal coframe `e` for a 4D Gaussian-normal metric `gn : GaussianNormalMetric 3 s`
is *adapted* to the hypersurface foliation `{x 0 = const}` if on `gn.domain`:
`e^0_0 = 1`, `e^0_{i+1} = 0`, and `e^{i+1}_0 = 0` for all `i : Fin 3`. -/
def IsAdaptedCoframe (e : OrthonormalCoframe 3 gn.toMetricField s) : Prop :=
  ∀ x ∈ gn.domain,
    e.coframe x 0 0 = 1 ∧
    (∀ i : Fin 3, e.coframe x 0 i.succ = 0) ∧
    (∀ i : Fin 3, e.coframe x i.succ 0 = 0)

/-- The spatial `3 × 3` block of an adapted orthonormal coframe. -/
def spatialCoframe (e : OrthonormalCoframe 3 gn.toMetricField s) (x : Fin 4 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun p i => e.coframe x p.succ i.succ

private theorem adapted_coframe_eq_block {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) :
    e.coframe x = GaussianNormalMetric.blockMatrix 1 (gn.spatialCoframe e x) := by
  obtain ⟨h00, h0i, hi0⟩ := had x hx
  ext μ ν
  refine Fin.cases ?_ (fun p => ?_) μ <;> refine Fin.cases ?_ (fun i => ?_) ν
  · simp [h00]
  · simp [h0i i]
  · simp [hi0 p]
  · rfl

theorem adapted_det_eq_spatial_det {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) :
    (e.coframe x).det = (gn.spatialCoframe e x).det := by
  rw [gn.adapted_coframe_eq_block had hx, det_blockMatrix, one_mul]

private theorem adapted_frame_eq_block {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) :
    e.frame x = GaussianNormalMetric.blockMatrix 1 (gn.spatialCoframe e x)⁻¹ := by
  have hdet : IsUnit (gn.spatialCoframe e x).det := by
    rw [← gn.adapted_det_eq_spatial_det had hx]
    exact e.isUnit_det hx
  unfold OrthonormalCoframe.frame
  rw [gn.adapted_coframe_eq_block had hx]
  refine Matrix.inv_eq_right_inv ?_
  rw [blockMatrix_mul, one_mul, Matrix.mul_nonsing_inv _ hdet, blockMatrix_one]

private theorem adapted_frame_00 {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) :
    e.frame x 0 0 = 1 := by
  rw [gn.adapted_frame_eq_block had hx]; rfl

private theorem adapted_frame_0i {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (p : Fin 3) :
    e.frame x 0 p.succ = 0 := by
  rw [gn.adapted_frame_eq_block had hx]; rfl

private theorem adapted_frame_i0 {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (i : Fin 3) :
    e.frame x i.succ 0 = 0 := by
  rw [gn.adapted_frame_eq_block had hx]; rfl

theorem adapted_det_eq_sqrt_h {e : OrthonormalCoframe 3 gn.toMetricField s}
    {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (hpos : 0 < (e.coframe x).det) :
    (e.coframe x).det = Real.sqrt |(gn.h x).det| := by
  rw [e.det_eq_volDensity hx hpos]
  unfold MetricField.volDensity
  change Real.sqrt |(blockMatrix s (gn.h x)).det| = Real.sqrt |(gn.h x).det|
  rw [det_blockMatrix, abs_mul]
  have habs : |s| = 1 := by
    have h1 : |s| ^ 2 = 1 := by rw [sq_abs]; exact gn.hs
    nlinarith [abs_nonneg s]
  rw [habs, one_mul]

private theorem adapted_sum_coframe_frame {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (p q : Fin 3) :
    ∑ i : Fin 3, e.coframe x p.succ i.succ * e.frame x i.succ q.succ =
      if p = q then 1 else 0 := by
  have h := e.sum_coframe_mul_frame hx p.succ q.succ
  rw [Fin.sum_univ_succ, (had x hx).2.2 p, zero_mul, zero_add] at h
  simpa [Fin.succ_inj] using h

private theorem adapted_sum_frame_coframe {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (i j : Fin 3) :
    ∑ p : Fin 3, e.frame x i.succ p.succ * e.coframe x p.succ j.succ =
      if i = j then 1 else 0 := by
  have h := e.sum_frame_mul_coframe hx i.succ j.succ
  rw [Fin.sum_univ_succ, gn.adapted_frame_i0 had hx i, zero_mul, zero_add] at h
  simpa [Fin.succ_inj] using h

private theorem adapted_inv_metric_eq {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (i j : Fin 3) :
    ∑ p : Fin 3, e.frame x i.succ p.succ * e.frame x j.succ p.succ = gn.hInv x i j := by
  have h := e.inv_metric_eq hx i.succ j.succ
  rw [gn.toMetricField_inv_ij hx i j, Fin.sum_univ_succ, gn.adapted_frame_i0 had hx i,
      mul_zero, zero_mul, zero_add] at h
  have hsig : ∀ p : Fin 3, sigDiag 3 s p.succ * e.frame x i.succ p.succ * e.frame x j.succ p.succ =
      e.frame x i.succ p.succ * e.frame x j.succ p.succ := fun p => by
    simp [sigDiag]
  simpa [hsig] using h.symm

private theorem adapted_frame_eq_sum_coframe_hInv {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (c r : Fin 3) :
    e.frame x c.succ r.succ = ∑ d : Fin 3, e.coframe x r.succ d.succ * gn.hInv x d c := by
  calc
    e.frame x c.succ r.succ
      = ∑ u : Fin 3, (if r = u then (1 : ℝ) else 0) * e.frame x c.succ u.succ := by simp
    _ = ∑ u : Fin 3, (∑ d : Fin 3, e.coframe x r.succ d.succ * e.frame x d.succ u.succ) *
          e.frame x c.succ u.succ := by
        refine Finset.sum_congr rfl fun u _ => by rw [gn.adapted_sum_coframe_frame had hx r u]
    _ = ∑ d : Fin 3, e.coframe x r.succ d.succ *
          (∑ u : Fin 3, e.frame x d.succ u.succ * e.frame x c.succ u.succ) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
    _ = ∑ d : Fin 3, e.coframe x r.succ d.succ * gn.hInv x d c := by
        refine Finset.sum_congr rfl fun d _ => by rw [gn.adapted_inv_metric_eq had hx d c]

/-- For an adapted coframe, `ω^0_{p+1, i+1} = -s * ∑ m, e^{p+1}_{m+1} K^m_i`. -/
private theorem adapted_connForm_0_succ_succ {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (p i : Fin 3) :
    e.connForm 0 p.succ i.succ x =
      -s * ∑ m : Fin 3, e.coframe x p.succ m.succ * gn.extCurvMixed m i x := by
  unfold OrthonormalCoframe.connForm
  rw [Fin.sum_univ_succ, (had x hx).1, one_mul]
  have htail : ∑ l : Fin 3, e.coframe x 0 l.succ *
      (partialDeriv i.succ (fun y => e.frame y l.succ p.succ) x +
        ∑ ρ : Fin 4, gn.toMetricField.christoffel l.succ i.succ ρ x * e.frame x ρ p.succ) = 0 :=
    Finset.sum_eq_zero fun l _ => by rw [(had x hx).2.1 l, zero_mul]
  rw [htail, add_zero]
  have hderiv : partialDeriv i.succ (fun y => e.frame y 0 p.succ) x = 0 := by
    rw [partialDeriv_congr_on i.succ gn.isOpen_domain hx (fun y hy => gn.adapted_frame_0i had hy p)]
    exact partialDeriv_const i.succ 0 x
  rw [hderiv, zero_add, Fin.sum_univ_succ, gn.christoffel_0i0 hx i, zero_mul, zero_add]
  have h1 :
      ∑ l : Fin 3, gn.toMetricField.christoffel 0 i.succ l.succ x * e.frame x l.succ p.succ =
      -s * ∑ l : Fin 3, gn.extCurv i l x * e.frame x l.succ p.succ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by rw [gn.christoffel_0ij hx i l]; ring
  rw [h1]
  refine congrArg (-s * ·) ?_
  calc
    ∑ l : Fin 3, gn.extCurv i l x * e.frame x l.succ p.succ
      = ∑ l : Fin 3, gn.extCurv i l x *
          ∑ m : Fin 3, e.coframe x p.succ m.succ * gn.hInv x m l := by
        refine Finset.sum_congr rfl fun l _ => by rw [gn.adapted_frame_eq_sum_coframe_hInv had hx l p]
    _ = ∑ m : Fin 3, e.coframe x p.succ m.succ *
          ∑ l : Fin 3, gn.hInv x m l * gn.extCurv l i x := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        refine Finset.sum_congr rfl fun l _ => by rw [gn.extCurv_symm hx i l]; ring
    _ = ∑ m : Fin 3, e.coframe x p.succ m.succ * gn.extCurvMixed m i x := rfl

/-- For an adapted coframe, `ω^{0, p+1}_{i+1} = -s * ∑ m, e^{p+1}_{m+1} K^m_i`. -/
theorem adapted_connUp_0_succ_succ {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (p i : Fin 3) :
    e.connUp 0 p.succ i.succ x =
      -s * ∑ m : Fin 3, e.coframe x p.succ m.succ * gn.extCurvMixed m i x := by
  unfold OrthonormalCoframe.connUp
  simp only [sigDiag, Fin.cases_succ, one_mul]
  exact gn.adapted_connForm_0_succ_succ had hx p i

/-- For an adapted coframe, `ω^{q+1, 0}_{j+1} = s * ∑ m, e^{q+1}_{m+1} K^m_j`. -/
theorem adapted_connUp_succ_0_succ {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (he : e.IsSmooth 1)
    (q j : Fin 3) :
    e.connUp q.succ 0 j.succ x =
      s * ∑ m : Fin 3, e.coframe x q.succ m.succ * gn.extCurvMixed m j x := by
  rw [e.connUp_antisymm hx he q.succ 0 j.succ, gn.adapted_connUp_0_succ_succ had hx q j]
  ring

/-- Spatial curvature 2-form decomposition for an adapted coframe via the Gauss equation:
`Ω^{q+1, r+1}_{j+1, k+1} = \hat{Ω}^{qr}_{jk} + s * (K^q_k K^r_j - K^q_j K^r_k)`. -/
theorem adapted_curvForm_succ_succ {e : OrthonormalCoframe 3 gn.toMetricField s}
    (had : gn.IsAdaptedCoframe e) {x : Fin 4 → ℝ} (hx : x ∈ gn.domain) (he : e.IsSmooth 2)
    (q r j k : Fin 3) :
    sigDiag 3 s r.succ * e.curvForm q.succ r.succ j.succ k.succ x =
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3,
        e.coframe x q.succ a.succ * e.coframe x r.succ d.succ *
          gn.hInv x d b * (gn.sliceMetric (x 0)).riemann a b j k (Fin.tail x)) +
      s * ((∑ m : Fin 3, e.coframe x q.succ m.succ * gn.extCurvMixed m k x) *
           (∑ m : Fin 3, e.coframe x r.succ m.succ * gn.extCurvMixed m j x) -
           (∑ m : Fin 3, e.coframe x q.succ m.succ * gn.extCurvMixed m j x) *
           (∑ m : Fin 3, e.coframe x r.succ m.succ * gn.extCurvMixed m k x)) := by
  simp only [sigDiag, Fin.cases_succ, one_mul]
  rw [e.curvForm_eq_riemann hx he q.succ r.succ j.succ k.succ, Fin.sum_univ_succ]
  have h0 : ∑ σ : Fin 4, e.coframe x q.succ 0 * gn.toMetricField.riemann 0 σ j.succ k.succ x *
      e.frame x σ r.succ = 0 :=
    Finset.sum_eq_zero fun σ _ => by rw [(had x hx).2.2 q, zero_mul, zero_mul]
  rw [h0, zero_add]
  have hinner : ∀ a : Fin 3,
      ∑ σ : Fin 4, e.coframe x q.succ a.succ * gn.toMetricField.riemann a.succ σ j.succ k.succ x *
        e.frame x σ r.succ =
      ∑ b : Fin 3, e.coframe x q.succ a.succ * e.frame x b.succ r.succ *
        ((gn.sliceMetric (x 0)).riemann a b j k (Fin.tail x) +
          s * (gn.extCurvMixed a k x * gn.extCurv b j x -
               gn.extCurvMixed a j x * gn.extCurv b k x)) := by
    intro a
    rw [Fin.sum_univ_succ, gn.adapted_frame_0i had hx r, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [gn.gauss_equation_riemann hx (e.metric_isSmooth he) a b j k]; ring
  simp_rw [hinner, mul_add, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [gn.adapted_frame_eq_sum_coframe_hInv had hx b r, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => by ring
  · have hK : ∀ u : Fin 3,
        ∑ b : Fin 3, e.frame x b.succ r.succ * gn.extCurv b u x =
        ∑ m : Fin 3, e.coframe x r.succ m.succ * gn.extCurvMixed m u x := by
      intro u
      calc
        ∑ b : Fin 3, e.frame x b.succ r.succ * gn.extCurv b u x
          = ∑ b : Fin 3, (∑ m : Fin 3, e.coframe x r.succ m.succ * gn.hInv x m b) *
              gn.extCurv b u x := by
            refine Finset.sum_congr rfl fun b _ => by rw [gn.adapted_frame_eq_sum_coframe_hInv had hx b r]
        _ = ∑ m : Fin 3, e.coframe x r.succ m.succ *
              ∑ b : Fin 3, gn.hInv x m b * gn.extCurv b u x := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ m : Fin 3, e.coframe x r.succ m.succ * gn.extCurvMixed m u x := rfl
    have hsplit :
        ∑ a : Fin 3, ∑ b : Fin 3,
          e.coframe x q.succ a.succ * e.frame x b.succ r.succ *
            (s * (gn.extCurvMixed a k x * gn.extCurv b j x -
                  gn.extCurvMixed a j x * gn.extCurv b k x)) =
        s * ((∑ a : Fin 3, e.coframe x q.succ a.succ * gn.extCurvMixed a k x) *
             (∑ b : Fin 3, e.frame x b.succ r.succ * gn.extCurv b j x) -
             (∑ a : Fin 3, e.coframe x q.succ a.succ * gn.extCurvMixed a j x) *
             (∑ b : Fin 3, e.frame x b.succ r.succ * gn.extCurv b k x)) := by
      have hterm : ∀ a b : Fin 3,
          e.coframe x q.succ a.succ * e.frame x b.succ r.succ *
            (s * (gn.extCurvMixed a k x * gn.extCurv b j x -
                  gn.extCurvMixed a j x * gn.extCurv b k x)) =
          s * ((e.coframe x q.succ a.succ * gn.extCurvMixed a k x) *
               (e.frame x b.succ r.succ * gn.extCurv b j x) -
               (e.coframe x q.succ a.succ * gn.extCurvMixed a j x) *
               (e.frame x b.succ r.succ * gn.extCurv b k x)) := fun _ _ => by ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsplit, hK j, hK k]

/-- The Myers–Chern relative transgression normal density `Q^0(ω, \hat{ω})` on a hypersurface
slice `{x 0 = const}` for an adapted orthonormal coframe `e` of `gn : GaussianNormalMetric 3 s`:
`Q^0 = 2 ∑ ε_{pqr} ε_{ijk} ω^{0, p+1}_{i+1} (Ω^{q+1, r+1}_{j+1, k+1} - (4/3) s ω^{q+1, 0}_{j+1} ω^{0, r+1}_{k+1})`. -/
noncomputable def myersTransgression (e : OrthonormalCoframe 3 gn.toMetricField s)
    (x : Fin 4 → ℝ) : ℝ :=
  2 * ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3,
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      leviCivita3 p q r * leviCivita3 i j k *
        (sigDiag 3 s p.succ * e.connForm 0 p.succ i.succ x) *
        ((sigDiag 3 s r.succ * e.curvForm q.succ r.succ j.succ k.succ x) -
         (4 / 3 : ℝ) * sigDiag 3 s 0 *
           (sigDiag 3 s 0 * e.connForm q.succ 0 j.succ x) *
           (sigDiag 3 s r.succ * e.connForm 0 r.succ k.succ x))

/-- The spatial boundary 3-vector density whose spatial divergence accounts for the difference
between `e.chernTransgression x 0` and `gn.myersTransgression e x`:
`F^j = 2 ∑ ε_{pqr} ε_{ijk} ω^{q+1, r+1}_{i+1} ω^{0, p+1}_{k+1}`. -/
noncomputable def myersSpatialFlux (e : OrthonormalCoframe 3 gn.toMetricField s)
    (x : Fin 4 → ℝ) (j : Fin 3) : ℝ :=
  2 * ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
    leviCivita3 p q r * leviCivita3 i j k *
      (sigDiag 3 s r.succ * e.connForm q.succ r.succ i.succ x) *
      (sigDiag 3 s p.succ * e.connForm 0 p.succ k.succ x)

/-- Splitting a 4D sum weighted by `leviCivita4 a b c d` into the 4 cases where one index is `0`. -/
theorem sum_leviCivita4_split0 (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, leviCivita4 a b c d * F a b c d =
      (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r * F 0 p.succ q.succ r.succ) -
      (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r * F p.succ 0 q.succ r.succ) +
      (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r * F p.succ q.succ 0 r.succ) -
      (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r * F p.succ q.succ r.succ 0) := by
  have hzero_all : ∀ p q r t : Fin 3, leviCivita4 p.succ q.succ r.succ t.succ = 0 := by
    intro p q r t
    have hnot : ¬Function.Bijective ![p.succ, q.succ, r.succ, t.succ] := fun hb => by
      obtain ⟨i, hi⟩ := hb.2 0
      fin_cases i <;> exact Fin.succ_ne_zero _ hi
    unfold leviCivita4; rw [dite_eq_right hnot]
  have h10 : ∀ p q r : Fin 3, leviCivita4 p.succ 0 q.succ r.succ = -leviCivita3 p q r := fun p q r => by
    rw [leviCivita4_swap01 0 p.succ q.succ r.succ, leviCivita4_zero_succ]
  have h20 : ∀ p q r : Fin 3, leviCivita4 p.succ q.succ 0 r.succ = leviCivita3 p q r := fun p q r => by
    rw [leviCivita4_swap12 p.succ 0 q.succ r.succ, h10]; ring
  have h30 : ∀ p q r : Fin 3, leviCivita4 p.succ q.succ r.succ 0 = -leviCivita3 p q r := fun p q r => by
    rw [leviCivita4_swap23 p.succ q.succ 0 r.succ, h20]
  have h00_b : ∀ c d : Fin 4, leviCivita4 0 0 c d = 0 := fun c d => by
    have := leviCivita4_swap01 0 0 c d; linarith
  have h00_c : ∀ b d : Fin 4, leviCivita4 0 b 0 d = 0 := fun b d => by
    have := leviCivita4_swap02 0 b 0 d; linarith
  have h00_d : ∀ b c : Fin 4, leviCivita4 0 b c 0 = 0 := fun b c => by
    have h1 := leviCivita4_swap02 0 b c 0
    have h2 := leviCivita4_swap23 c b 0 0
    linarith
  have h01_c : ∀ a d : Fin 4, leviCivita4 a 0 0 d = 0 := fun a d => by
    have := leviCivita4_swap12 a 0 0 d; linarith
  have h01_d : ∀ a c : Fin 4, leviCivita4 a 0 c 0 = 0 := fun a c => by
    have h1 := leviCivita4_swap12 a 0 c 0
    have h2 := leviCivita4_swap23 a c 0 0
    linarith
  have h02_d : ∀ a b : Fin 4, leviCivita4 a b 0 0 = 0 := fun a b => by
    have := leviCivita4_swap23 a b 0 0; linarith
  rw [Fin.sum_univ_succ]
  -- `a = 0` term
  have hA0 :
      ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, leviCivita4 0 b c d * F 0 b c d =
      ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r * F 0 p.succ q.succ r.succ := by
    rw [Fin.sum_univ_succ]
    simp only [h00_b, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fin.sum_univ_succ]
    simp only [h00_c, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fin.sum_univ_succ, h00_d, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun r _ => by rw [leviCivita4_zero_succ]
  -- `a = p.succ` term
  have hAs : ∀ p : Fin 3,
      ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, leviCivita4 p.succ b c d * F p.succ b c d =
      -(∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r * F p.succ 0 q.succ r.succ) +
       (∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r * F p.succ q.succ 0 r.succ) -
       (∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r * F p.succ q.succ r.succ 0) := by
    intro p
    rw [Fin.sum_univ_succ]
    have hB0 :
        ∑ c : Fin 4, ∑ d : Fin 4, leviCivita4 p.succ 0 c d * F p.succ 0 c d =
        - ∑ q : Fin 3, ∑ r : Fin 3, leviCivita3 p q r * F p.succ 0 q.succ r.succ := by
      rw [Fin.sum_univ_succ]
      simp only [h01_c, zero_mul, Finset.sum_const_zero, zero_add, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Fin.sum_univ_succ, h01_d, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun r _ => by rw [h10]; ring
    have hBs : ∀ q : Fin 3,
        ∑ c : Fin 4, ∑ d : Fin 4, leviCivita4 p.succ q.succ c d * F p.succ q.succ c d =
        (∑ r : Fin 3, leviCivita3 p q r * F p.succ q.succ 0 r.succ) -
        (∑ r : Fin 3, leviCivita3 p q r * F p.succ q.succ r.succ 0) := by
      intro q
      rw [Fin.sum_univ_succ]
      have hC0 : ∑ d : Fin 4, leviCivita4 p.succ q.succ 0 d * F p.succ q.succ 0 d =
          ∑ r : Fin 3, leviCivita3 p q r * F p.succ q.succ 0 r.succ := by
        rw [Fin.sum_univ_succ, h02_d, zero_mul, zero_add]
        exact Finset.sum_congr rfl fun r _ => by rw [h20]
      have hCs : ∑ r : Fin 3, ∑ d : Fin 4,
            leviCivita4 p.succ q.succ r.succ d * F p.succ q.succ r.succ d =
          - ∑ r : Fin 3, leviCivita3 p q r * F p.succ q.succ r.succ 0 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Fin.sum_univ_succ]
        simp only [hzero_all, zero_mul, Finset.sum_const_zero, add_zero, h30]; ring
      rw [hC0, hCs]; ring
    rw [hB0]; simp_rw [hBs, Finset.sum_sub_distrib]; ring
  rw [hA0]
  simp_rw [hAs, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

/-- Splitting a 3-fold sum weighted by `leviCivita4 0 ν ρ σ` into a 3D sum weighted by `leviCivita3`. -/
theorem sum_leviCivita4_zero_spatial (F : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 0 ν ρ σ * F ν ρ σ =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * F i.succ j.succ k.succ := by
  have h00_b : ∀ c d : Fin 4, leviCivita4 0 0 c d = 0 := fun c d => by
    have := leviCivita4_swap01 0 0 c d; linarith
  have h00_c : ∀ b d : Fin 4, leviCivita4 0 b 0 d = 0 := fun b d => by
    have := leviCivita4_swap02 0 b 0 d; linarith
  have h00_d : ∀ b c : Fin 4, leviCivita4 0 b c 0 = 0 := fun b c => by
    have h1 := leviCivita4_swap02 0 b c 0
    have h2 := leviCivita4_swap23 c b 0 0
    linarith
  rw [Fin.sum_univ_succ]
  simp only [h00_b, zero_mul, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ]
  simp only [h00_c, zero_mul, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_succ, h00_d, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun k _ => by rw [leviCivita4_zero_succ]

end GaussianNormalMetric

end PseudoRiemannian
