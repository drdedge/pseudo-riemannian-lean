import PseudoRiemannian.Solutions.KerrNewmanMaxwell
import PseudoRiemannian.Solutions.KerrNewmanThreshold

/-!
# An exact exterior test for the mixed Maxwell invariant on Kerr–Newman

The Carter-frame Faraday tensor is identified in `faraday_knPotential_frame`.
Use lower ε₀₁₂₃ = +1. Reversing orientation amounts to replacing β by −β.
The criterion below includes the uncharged and static cases and excludes the
axis and horizon from the witnessing points. All signs are strict.
-/

namespace PseudoRiemannian
open Real Filter
open scoped Topology Matrix

/-- Lorentzian contraction with the Hodge dual. -/
noncomputable def frameFieldDualPair (F : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ c : Fin 4, ∑ d : Fin 4, sigDiag 3 (-1) d * sigDiag 3 (-1) c * F d c * frameHodge F d c

theorem frameMaxwellMixed_radial (β X Y : ℝ) :
    let F := antisymm6 X 0 0 0 0 Y
    frameFieldSq etaL F + β * frameFieldDualPair F = 2 * (Y^2 - X^2) - 4 * β * X * Y := by
  dsimp only
  rw [frameFieldSq_etaL, frameFieldDualPair, frameHodge_antisymm6]
  have h0 : sigDiag 3 (-1) 0 = -1 := rfl
  have h1 : sigDiag 3 (-1) 1 = 1 := rfl
  have h2 : sigDiag 3 (-1) 2 = 1 := rfl
  have h3 : sigDiag 3 (-1) 3 = 1 := rfl
  simp only [Fin.sum_univ_four, h0, h1, h2, h3, antisymm6, Matrix.of_apply]
  ring

/-- F² + β F⋆F for the Kerr–Newman Carter-frame field. -/
noncomputable def knMaxwellMixed (β a Q r θ : ℝ) : ℝ :=
  let F := antisymm6 (knFieldX a Q r θ) 0 0 0 0 (knFieldY a Q r θ)
  frameFieldSq etaL F + β * frameFieldDualPair F

/-- Positive-scaled numerator with y = a cos θ. -/
def knMaxwellPoly (β r y : ℝ) : ℝ :=
  (2*r*y)^2 + 2*β*(r^2-y^2)*(2*r*y) - (r^2-y^2)^2

theorem knMaxwellMixed_eq_poly (β a Q r θ : ℝ) (h : 0 < kerrSigma a r θ) :
    knMaxwellMixed β a Q r θ =
      2 * Q^2 * knMaxwellPoly β r (a * cos θ) / kerrSigma a r θ ^ 4 := by
  unfold knMaxwellMixed
  rw [frameMaxwellMixed_radial]
  unfold knFieldX knFieldY knMaxwellPoly
  have hS := h.ne'
  field_simp
  ring

/-- Ratio test with no division by spin or charge. -/
noncomputable def knMaxwellSlope (β : ℝ) : ℝ := |β| + √(1 + β^2)

private theorem maxwell_sign {β r y : ℝ} (hr : 0 < r) (hy : |y| ≤ r) :
    0 < knMaxwellPoly β r y ↔ r^2-y^2 < 2*r*(β*y + √(1 + β^2)*|y|) := by
  have hs : |β| < √(1 + β^2) := by
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
    linarith
  have he : 0 ≤ r^2-y^2 := by nlinarith [sq_abs y, abs_nonneg y]
  have hd := Real.sq_sqrt (show (0:ℝ) ≤ 1+β^2 by positivity)
  have hf : knMaxwellPoly β r y =
      (2*r*(β*y + √(1+β^2)*|y|) - (r^2-y^2)) *
      ((r^2-y^2) + 2*r*(√(1+β^2)*|y| - β*y)) := by
    unfold knMaxwellPoly
    linear_combination -4*r^2*|y|^2 * hd - 4*r^2*(1+β^2) * sq_abs y
  have hh : 0 < (r^2-y^2) + 2*r*(√(1+β^2)*|y| - β*y) := by
    by_cases hz : y = 0
    · subst y
      simpa using pow_pos hr 2
    have hlt : β*y < √(1+β^2)*|y| :=
      (le_abs_self _).trans_lt (by rw [abs_mul]; exact mul_lt_mul_of_pos_right hs (abs_pos.mpr hz))
    exact add_pos_of_nonneg_of_pos he (mul_pos (by positivity) (sub_pos.mpr hlt))
  rw [hf, mul_pos_iff_of_pos_right hh, sub_pos]

private theorem maxwell_lift {r R y a K : ℝ} (hR : 0 < R) (hr : R < r)
    (hy : 0 ≤ y) (ha : y ≤ a) (h : r^2-y^2 < 2*r*(K*y)) :
    R^2-a^2 < 2*R*(K*a) := by
  have hA := hy.trans ha
  by_cases hz : a = 0
  · have : y = 0 := by linarith
    rw [this] at h
    nlinarith
  have h1 : 0 ≤ (r*a-R*y)*(R*r+a*y) := by
    have h2 : R*y ≤ r*a := mul_le_mul hr.le ha hy (by linarith)
    exact mul_nonneg (sub_nonneg.mpr h2) (by have := hR.trans hr; positivity)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ r*y from mul_nonneg (hR.trans hr).le hy)
  nlinarith only [h1, mul_lt_mul_of_pos_left h (mul_pos hR (lt_of_le_of_ne hA (Ne.symm hz)))]


private theorem maxwell_near_pole {β M a Q t : ℝ} (hM : 0 < M) (hQ : Q ≠ 0)
    (ht : sin t = 0) (hp : 0 < knMaxwellPoly β (knOuterHorizon M a Q) (a * cos t)) :
    ∃ x ∈ knDomain M a Q, knOuterHorizon M a Q < x 1 ∧ 0 < knMaxwellMixed β a Q (x 1) (x 2) := by
  set R := knOuterHorizon M a Q
  have hR : 0 < R := knOuterHorizon_pos hM a Q
  have hc : Continuous fun u : ℝ => knMaxwellPoly β (R+u) (a * cos (t+u)) := by
    unfold knMaxwellPoly
    fun_prop
  have h0 : 0 < knMaxwellPoly β (R+0) (a * cos (t+0)) := by simpa using hp
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      (0 < knMaxwellPoly β (R+u) (a * cos (t+u)) ∧ u < π) ∧ u ∈ Set.Ioi (0:ℝ) :=
    ((((hc.tendsto 0).eventually (lt_mem_nhds h0)).and
      (gt_mem_nhds pi_pos)).filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin
  obtain ⟨u, ⟨hu, huπ⟩, hu0⟩ := hev.exists
  change 0 < u at hu0
  have hsin : sin (t+u) ≠ 0 := by
    rw [sin_add, ht, zero_mul, zero_add]
    have he : cos t ≠ 0 := by
      intro hz
      have := sin_sq_add_cos_sq t
      rw [ht, hz] at this
      norm_num at this
    exact mul_ne_zero he (sin_pos_of_pos_of_lt_pi hu0 huπ).ne'
  have hr : R < R+u := by linarith
  have hS : 0 < kerrSigma a (R+u) (t+u) := by unfold kerrSigma; positivity
  refine ⟨![0,R+u,t+u,0], ⟨hS, knDelta_pos_of_outerHorizon_lt hr, hsin⟩, hr, ?_⟩
  change 0 < knMaxwellMixed β a Q (R+u) (t+u)
  rw [knMaxwellMixed_eq_poly _ _ _ _ _ hS]
  exact div_pos (mul_pos (by positivity) hu) (pow_pos hS 4)

/-- Positivity somewhere strictly outside the horizon iff charge is nonzero and
`r₊² − a² < 2 r₊ |a| (|β| + √(1+β²))`. Equality gives no exterior witness. -/
theorem knMaxwellMixed_exterior_pos_iff {β M a Q : ℝ} (hM : 0 < M)
    (h : a^2 + Q^2 ≤ M^2) :
    (∃ x ∈ knDomain M a Q, knOuterHorizon M a Q < x 1 ∧
      0 < knMaxwellMixed β a Q (x 1) (x 2)) ↔
    Q ≠ 0 ∧ knOuterHorizon M a Q ^ 2 - a^2 <
      2 * knOuterHorizon M a Q * (knMaxwellSlope β * |a|) := by
  set R := knOuterHorizon M a Q
  have hR : 0 < R := knOuterHorizon_pos hM a Q
  have ha : |a| ≤ R := by
    apply le_trans _ (le_knOuterHorizon M a Q)
    nlinarith [sq_abs a, sq_nonneg Q]
  constructor
  · rintro ⟨x, hx, hr, hp⟩
    rw [knMaxwellMixed_eq_poly _ _ _ _ _ hx.1] at hp
    have hQ : Q ≠ 0 := by
      intro hz
      simp [hz] at hp
    let y := a * cos (x 2)
    have hy : |y| ≤ |a| := by
      rw [show y = a * cos (x 2) from rfl, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg a) (abs_cos_le_one _)
    have hn : 0 < knMaxwellPoly β (x 1) y := by
      have hm := (lt_div_iff₀ (pow_pos hx.1 4)).mp hp
      rw [zero_mul] at hm
      exact (mul_pos_iff_of_pos_left (by positivity : 0 < 2 * Q^2)).mp hm
    have hs := (maxwell_sign (hR.trans hr) (hy.trans (ha.trans hr.le))).mp hn
    have hb : β*y ≤ |β| * |y| := by rw [← abs_mul]; exact le_abs_self _
    refine ⟨hQ, ?_⟩
    rw [← sq_abs a]
    apply maxwell_lift hR hr (abs_nonneg y) hy
    rw [sq_abs]
    apply hs.trans_le
    apply mul_le_mul_of_nonneg_left _ (by have := hR.trans hr; positivity)
    unfold knMaxwellSlope
    rw [add_mul]
    exact add_le_add_left hb _
  · rintro ⟨hQ, hcond⟩
    obtain ⟨t, ht, he, hb⟩ : ∃ t : ℝ, sin t = 0 ∧ |a*cos t| = |a| ∧
        β*(a*cos t) = |β| * |a| := by
      rcases le_total 0 (β*a) with hl | hl
      · exact ⟨0, sin_zero, by simp, by rw [cos_zero, mul_one, ← abs_mul, abs_of_nonneg hl]⟩
      · exact ⟨π, sin_pi, by simp, by rw [cos_pi, mul_neg_one, mul_neg, ← abs_mul, abs_of_nonpos hl]⟩
    apply maxwell_near_pole hM hQ ht
    rw [maxwell_sign hR (he.trans_le ha), ← sq_abs (a*cos t), he, sq_abs, hb]
    unfold knMaxwellSlope at hcond
    rwa [add_mul] at hcond

end PseudoRiemannian
