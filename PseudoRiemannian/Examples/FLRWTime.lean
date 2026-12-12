import PseudoRiemannian.Examples.FLRWRicci

/-!
# An independent affine time calculation in contracting dust

The time component of the geodesic equation and the null condition
give conservation of `a(t) t'`. In observer normalization at `t = −1`,
integration prevents a solution from reaching affine parameter `3/5`.
This calculation does not use the Cauchy slice or either Penrose comparison.
-/

noncomputable section

namespace PseudoRiemannian.Penrose.FLRWWitness
open Set Filter Topology
open scoped ContDiff Manifold
local notation "V" => (Fin 4 → ℝ)
local notation "I" => 𝓘(ℝ, V)

def cosmicTime (γ : ℝ → FM) (s : ℝ) : ℝ := (γ s).1 0

theorem time_velocity (γ : ℝ → FM) (s : ℝ) (h : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ s) :
    mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) = fun i => curveVel (fun r => (γ r).1) i s := by
  have hc : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun r => (γ r).1) s :=
    contMDiff_subtype_val.contMDiffAt.comp _ h
  have hd := (contMDiffAt_iff_contDiffAt.mp hc).differentiableAt (by norm_num)
  have hv : mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) = deriv (fun r => (γ r).1) s := by
    have hh := h.mdifferentiableAt (by norm_num)
    simp only [mfderiv, hh, ite_true, writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    simp
    rfl
  rw [hv]
  exact funext fun i => (hasDerivAt_pi.mp hd.hasDerivAt i).deriv.symm

private theorem time_equation {γ : ℝ → FM} {s : ℝ} (h : flrw.FutureNullGeodesicAt W0 γ s) :
    sad (cosmicTime γ s) * deriv (cosmicTime γ) s ^ 2 +
      sa (cosmicTime γ s) * iteratedDeriv 2 (cosmicTime γ) s = 0 := by
  let c : ℝ → V := fun r => (γ r).1
  let v : V := fun i => curveVel c i s
  have hn := h.2.1
  erw [time_velocity γ s h.1] at hn
  change fG (c s) v v = 0 at hn
  rw [fG_apply] at hn
  have hgeo := h.2.2.2 (chartAt V (γ s)) (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source V _) 0
  change curveAcc c 0 s + ∑ i, ∑ j, (chartG (γ s)).christoffel 0 i j (c s) * v i * v j = 0 at hgeo
  have hx : c s ∈ dom := mem_dom (γ s)
  have hΓ (i j : Fin 4) : (chartG (γ s)).christoffel 0 i j (c s) =
      Γa (sa (c s 0)) (sad (c s 0)) 0 i j :=
    (MetricField.christoffel_eq_of_eqOn (g₁ := chartG (γ s)) (g₂ := FG) isOpen_dom hx
      (fun _ hy => (chartG_val _ hy).trans (FG_val _).symm) 0 i j).trans (chr hx 0 i j)
  simp [hΓ, Γa, cA, cB, Fin.sum_univ_four] at hgeo
  change sad (c s 0) * v 0 ^ 2 + sa (c s 0) * curveAcc c 0 s = 0
  linear_combination sa (c s 0) * hgeo - sad (c s 0) * hn

private theorem cosmicTime_regular {γ : ℝ → FM} {s : ℝ} (h : flrw.FutureNullGeodesicAt W0 γ s) :
    ContDiffAt ℝ 2 (cosmicTime γ) s := by
  have hc : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun r => (γ r).1) s :=
    contMDiff_subtype_val.contMDiffAt.comp _ h.1
  exact (coord_contDiff 0).contDiffAt.comp s (contMDiffAt_iff_contDiffAt.mp hc)

private theorem conserved_deriv {γ : ℝ → FM} {s : ℝ} (h : flrw.FutureNullGeodesicAt W0 γ s) :
    HasDerivAt (fun r => sa (cosmicTime γ r) * deriv (cosmicTime γ) r) 0 s := by
  have hc := cosmicTime_regular h
  have hd := (hc.differentiableAt (by norm_num)).hasDerivAt
  have hd' := ((hc.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hx : cosmicTime γ s < 0 := (γ s).2
  have heq := time_equation h
  rw [iteratedDeriv_succ, iteratedDeriv_one] at heq
  have hh := ((hasDerivAt_sa hx).comp s hd).mul hd'
  change HasDerivAt (fun r => sa (cosmicTime γ r) * deriv (cosmicTime γ) r)
    (sad (cosmicTime γ s) * deriv (cosmicTime γ) s * deriv (cosmicTime γ) s +
      sa (cosmicTime γ s) * deriv (deriv (cosmicTime γ)) s) s at hh
  rw [mul_assoc (sad _), ← sq, heq] at hh
  exact hh

/-- Exact cosmic time law on every closed segment starting at the normalized initial data. -/
theorem cosmicTime_law {γ : ℝ → FM} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ s ∈ Icc 0 L, flrw.FutureNullGeodesicAt W0 γ s)
    (ht : cosmicTime γ 0 = -1) (hv : deriv (cosmicTime γ) 0 = 1) :
    (-cosmicTime γ L) ^ ((5 : ℝ) / 3) = 1 - 5 * L / 3 := by
  have hcons (s : ℝ) (hs : s ∈ Icc 0 L) : sa (cosmicTime γ s) * deriv (cosmicTime γ) s = 1 := by
    have heq := constant_of_has_deriv_right_zero
      (f := fun r => sa (cosmicTime γ r) * deriv (cosmicTime γ) r)
      (fun r hr => (conserved_deriv (h r hr)).continuousAt.continuousWithinAt)
      (fun r hr => (conserved_deriv (h r (mem_Icc_of_Ico hr))).hasDerivWithinAt) s hs
    simpa only [ht, hv, sa_neg_one, one_mul] using heq
  have hpow (s : ℝ) (hs : s ∈ Icc 0 L) :
      HasDerivAt (fun r => (-cosmicTime γ r) ^ ((5 : ℝ) / 3)) (-(5 / 3)) s := by
    have hx : cosmicTime γ s < 0 := (γ s).2
    have hd := ((cosmicTime_regular (h s hs)).differentiableAt (by norm_num)).hasDerivAt
    have hp := hd.neg.rpow_const (p := (5 : ℝ) / 3) (Or.inl (neg_ne_zero.mpr hx.ne))
    rw [show (5 : ℝ) / 3 - 1 = 2 / 3 by norm_num] at hp
    convert hp using 1
    have h1 := hcons s hs
    unfold sa at h1
    linear_combination (5 / 3) * h1
  have hline (s : ℝ) : HasDerivAt (fun r : ℝ => 1 - 5 * r / 3) (-(5 / 3)) s := by
    convert (((hasDerivAt_id s).const_mul (5 : ℝ)).div_const 3).const_sub 1 using 1
    all_goals first | rfl | ring
  exact eq_of_has_deriv_right_eq (f' := fun _ => -(5 / 3 : ℝ))
    (fun s hs => (hpow s (mem_Icc_of_Ico hs)).hasDerivWithinAt)
    (fun s _ => (hline s).hasDerivWithinAt)
    (fun s hs => (hpow s hs).continuousAt.continuousWithinAt)
    (fun s _ => (hline s).continuousAt.continuousWithinAt)
    (by simp [ht]) L ⟨hL, le_rfl⟩

theorem affine_parameter_lt {γ : ℝ → FM} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ s ∈ Icc 0 L, flrw.FutureNullGeodesicAt W0 γ s)
    (ht : cosmicTime γ 0 = -1) (hv : deriv (cosmicTime γ) 0 = 1) :
    L < 3 / 5 := by
  have hx : cosmicTime γ L < 0 := (γ L).2
  have hp := Real.rpow_pos_of_pos (neg_pos.mpr hx) ((5 : ℝ) / 3)
  linarith [cosmicTime_law hL h ht hv]

/-- A direct obstruction, using a single null initial tangent and the time equation. -/
theorem flrw_not_futureNullComplete_time : ¬ flrw.FutureNullComplete W0 := by
  intro hc
  let p : FM := ⟨![-1, 0, 0, 0], by show (-1 : ℝ) < 0; norm_num⟩
  let v : V := ![1, 1, 0, 0]
  have hn : flrw.form p v v = 0 := by
    change fG p.1 v v = 0
    rw [fG_apply]
    norm_num [p, v, sa_neg_one]
  have hf : flrw.form p v (W0.field p) < 0 := by
    change fG p.1 v e0 < 0
    rw [fG_apply]
    norm_num [e0, v]
  obtain ⟨γ, hp, hv, hγ⟩ := hc p v hn hf
  have ht : cosmicTime γ 0 = -1 := by rw [cosmicTime, hp]; rfl
  have hd : deriv (cosmicTime γ) 0 = 1 := by
    have hvel := time_velocity γ 0 (hγ 0 le_rfl).1
    erw [hvel] at hv
    exact congrFun hv 0
  exact (lt_irrefl (3 / 5 : ℝ)) (affine_parameter_lt (by norm_num)
    (fun s hs => hγ s hs.1) ht hd)

end PseudoRiemannian.Penrose.FLRWWitness
