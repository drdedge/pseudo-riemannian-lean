import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneTrapRay

/-! # Straightness of Milne normal segments within the initial chart

The two scalar integrations use only the geodesic equation. The resulting
line fixes the angular pair throughout any prefix in the initial chart.
No upper bound on the affine parameter is used.
-/

namespace PseudoRiemannian.Penrose.Milne

open Set Filter
open scoped Topology ContDiff
noncomputable section

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "S" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
local notation "X" => (ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

variable {A : SplitAtlas X S} {C : TrapChart A}

namespace TrapChart.RayCharts

private theorem integrate_constant {f : ℝ → ℝ} {k r : ℝ} (hr : 0 ≤ r)
    (hd : ∀ t ∈ Icc 0 r, HasDerivAt f k t) : f r = f 0 + r * k := by
  rcases hr.eq_or_lt with h | h
  · subst r
    simp
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => k) h
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  rw [eq_div_iff (sub_pos.mpr h).ne'] at he
  linarith

private theorem integrate_zero_acc {f : ℝ → ℝ} {k r : ℝ} (hr : 0 ≤ r)
    (h0 : HasDerivAt f k 0)
    (hf : ∀ t ∈ Icc 0 r, ContDiffAt ℝ 2 f t)
    (ha : ∀ t ∈ Icc 0 r, deriv (deriv f) t = 0) :
    f r = f 0 + r * k := by
  have hd (t) (ht : t ∈ Icc 0 r) : HasDerivAt (deriv f) 0 t := by
    have hh := (hf t ht).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hc : ContDiffAt ℝ 1 (deriv f) t := hh.clm_apply contDiffAt_const
    exact (ha t ht) ▸ (hc.differentiableAt one_ne_zero).hasDerivAt
  apply integrate_constant hr
  intro t ht
  have he : deriv f t = k := by
    simpa [h0.deriv] using integrate_constant ht.1
      (fun u hu => hd u (Icc_subset_Icc_right ht.2 hu))
  exact he ▸ ((hf t ht).differentiableAt (by norm_num)).hasDerivAt

variable {a : S × Bool} {γ : ℝ → ℝ × X} {T r : ℝ}

theorem straight_prefix (h : C.normals.data.Segment a γ T)
    (hr : r ∈ Icc 0 T)
    (hi : ∀ u ∈ Icc 0 r, γ u ∈ (A.coord (C.index a.1)).source) :
    A.coord (C.index a.1) (γ r) =
      torusLift (C.patch a.1 a.1) + r • normal a.2 (C.patch a.1 a.1 0) := by
  let i := C.index a.1
  let c := A.coord i ∘ γ
  have hc (t) (ht : t ∈ Icc 0 r) := (h.2.2 t (Icc_subset_Icc_right hr.2 ht)).2 i (hi t ht)
  have hx (t) (ht : t ∈ Icc 0 r) : c t ∈ (A.atlas.chart i).domain := by
    rw [← A.target]
    exact (A.coord i).map_source (hi t ht)
  have hz : c 0 = torusLift (C.patch a.1 a.1) := by
    rw [show c 0 = A.coord (C.index a.1) (γ 0) from rfl, h.1]
    exact C.lift a.1 _ (C.centre _)
  have hv : HasDerivAt c (normal a.2 (C.patch a.1 a.1 0)) 0 := h.2.1
  rw [← hz]
  funext j
  refine integrate_zero_acc hr.1 (hasDerivAt_pi.mp hv j)
    (fun t ht => contDiffAt_pi.mp (hc t ht).1 j) ?_
  intro t ht
  have hg := (hc t ht).2.1 j
  have hΓ : ∀ μ ν, (A.atlas.chart i).christoffel j μ ν (c t) = 0 :=
    C.gamma a.1 _ (hx t ht) j
  change curveAcc c j t + ∑ μ, ∑ ν,
    (A.atlas.chart i).christoffel j μ ν (c t) * curveVel c μ t * curveVel c ν t = 0 at hg
  simpa only [curveAcc, iteratedDeriv_succ, iteratedDeriv_zero, hΓ, zero_mul,
    Finset.sum_const_zero, add_zero] using hg

private theorem rapidity_unique {p x y r : ℝ} (hp : p ≠ 0)
    (h₀ : -p * Real.cosh x = -Real.cosh y + r * Real.cosh y)
    (h₂ : p * Real.sinh x = Real.sinh y + r * -Real.sinh y) : x = y := by
  apply sub_eq_zero.mp
  apply Real.sinh_eq_zero.mp
  apply mul_left_cancel₀ hp
  rw [mul_zero, Real.sinh_sub]
  linear_combination Real.cosh y * h₂ + Real.sinh y * h₀

variable (D : C.RayCharts)
include D

theorem fixed_angles_on_prefix (h : C.normals.data.Segment a γ T) (hr : r ∈ Icc 0 T)
    (hi : ∀ u ∈ Icc 0 r, γ u ∈ (A.coord (C.index a.1)).source) :
    (γ r).2.2 = a.1 := by
  have he := straight_prefix h hr hi
  have hs := (D.source _ _).mp (hi r (right_mem_Icc.mpr hr.1))
  rw [D.idx,id_eq] at he hs
  rw [D.formula] at he
  apply (C.patch a.1).injOn hs (C.centre _)
  funext j
  fin_cases j
  · exact rapidity_unique (r := r) (Real.exp_pos (-(γ r).1)).ne'
      (congrFun he 0) (congrFun he 2)
  · simpa [torusLift, normal] using congrFun he 3

end TrapChart.RayCharts
end
end PseudoRiemannian.Penrose.Milne
