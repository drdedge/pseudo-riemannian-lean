import PseudoRiemannian.Matter.EnergyConditions.PenroseApprox

/-! # Recovering the vector index from the two energy integrals -/

namespace PseudoRiemannian.Penrose

open Set
open scoped Matrix ContDiff

local notation "V₂" => (Fin 2 → ℝ)
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

variable {R : ℝ → M₂} {T s : ℝ}

theorem TidalOn.density_continuous (h : TidalOn R T) {W : ℝ → V₂}
    (hw : ContDiff ℝ ∞ W) :
    ContinuousOn (fun t => screenDensity (R t) (W t) (deriv W t)) (Icc 0 T) := by
  have hd : Continuous (deriv W) := hw.continuous_deriv (by simp)
  have hv (i : Fin 2) : ContinuousOn (fun t => W t i) (Icc 0 T) :=
    ((continuous_apply i).comp hw.continuous).continuousOn
  have hp (i : Fin 2) : ContinuousOn (fun t => deriv W t i) (Icc 0 T) :=
    ((continuous_apply i).comp hd).continuousOn
  simp only [screenDensity, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact (((hp 0).mul (hp 0)).add ((hp 1).mul (hp 1))).sub
    (((((h.continuous 0 0).mul (hv 0)).add ((h.continuous 0 1).mul (hv 1))).mul (hv 0)).add
     ((((h.continuous 1 0).mul (hv 0)).add ((h.continuous 1 1).mul (hv 1))).mul (hv 1)))

private theorem piece_integral {a b : ℝ} (hab : a ≤ b) (h : TidalOn R T)
    (hu : Icc a b ⊆ Icc 0 T) {W v : ℝ → V₂} (hw : ContDiff ℝ ∞ W)
    (hd : ∀ t ∈ Icc a b, HasDerivAt W (v t) t) (c : ℝ) :
    (∫ t in a..b, screenDensity (R t) (W t) (deriv W t) + c) =
      (∫ t in a..b, screenDensity (R t) (W t) (v t)) + (b-a)*c := by
  rw [intervalIntegral.integral_add
    (((h.density_continuous hw).mono hu).intervalIntegrable_of_Icc hab)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro t ht
  exact congrArg (screenDensity (R t) (W t)) (hd t ht).deriv

theorem ScreenTrial.index_eq_integrals (W : ScreenTrial s T) (M : M₂)
    (hs : s ∈ Ioo 0 T) (h : TidalOn R T)
    (hl : ContDiff ℝ ∞ W.left) (hr : ContDiff ℝ ∞ W.right)
    {c : ℝ} (hc : c = -((M *ᵥ W.left 0) ⬝ᵥ W.left 0)) :
    W.index M R =
      (∫ t in (0 : ℝ)..s, screenDensity (R t) (W.left t) (deriv W.left t) + -c / T) +
      (∫ t in s..T, screenDensity (R t) (W.right t) (deriv W.right t) + -c / T) := by
  have hT := hs.1.trans hs.2
  rw [ScreenTrial.index, piece_integral hs.1.le h (Icc_subset_Icc le_rfl hs.2.le) hl W.dleft,
    piece_integral hs.2.le h (Icc_subset_Icc hs.1.le le_rfl) hr W.dright, hc]
  field_simp
  ring

end PseudoRiemannian.Penrose
