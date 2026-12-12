import PseudoRiemannian.Solutions.KerrSchild
import PseudoRiemannian.Solutions.KerrSpecification
import PseudoRiemannian.Solutions.Kerr
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# A transition from ingoing Kerr–Schild to Boyer–Lindquist coordinates

Time and azimuth are shifted by primitives of 2Mr/Δ and a/Δ, respectively.
Choosing one base point per connected component of {Δ > 0} avoids crossing poles
and treats subextremal, extremal and superextremal parameters uniformly. The
overlap is the entire domain of the real Carter coframe. No transition is
asserted at a zero of Δ.
-/

namespace PseudoRiemannian

open Filter
open scoped ContDiff Matrix Topology

noncomputable section

/-- A choice of primitive on each component of an open subset of the line.
Off the set, no property of the primitive is needed. -/
private def componentPrimitive (U : Set ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ u in Classical.epsilon (fun y => y ∈ connectedComponentIn U r)..r, f u

private theorem componentPrimitive_hasDerivAt {U : Set ℝ} (hU : IsOpen U)
    {f : ℝ → ℝ} (hf : ContinuousOn f U) {r : ℝ} (hr : r ∈ U) :
    HasDerivAt (componentPrimitive U f) (f r) r := by
  let b := Classical.epsilon (fun y => y ∈ connectedComponentIn U r)
  have hb : b ∈ connectedComponentIn U r :=
    Classical.epsilon_spec ⟨r, mem_connectedComponentIn hr⟩
  have hsub : Set.uIcc b r ⊆ U :=
    (isPreconnected_connectedComponentIn.ordConnected.uIcc_subset hb
       (mem_connectedComponentIn hr)).trans (connectedComponentIn_subset U r)
  have ht : HasDerivAt (fun s => ∫ u in b..s, f u) (f r) r :=
    intervalIntegral.integral_hasDerivAt_right (hf.mono hsub).intervalIntegrable
      (hf.stronglyMeasurableAtFilter hU r hr) (hf.continuousAt (hU.mem_nhds hr))
  apply ht.congr_of_eventuallyEq
  filter_upwards [connectedComponentIn_mem_nhds (hU.mem_nhds hr)] with s hs
  unfold componentPrimitive
  rw [← connectedComponentIn_eq hs]

private theorem componentPrimitive_smooth {U : Set ℝ} (hU : IsOpen U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) :
    ContDiffOn ℝ 3 (componentPrimitive U f) U := by
  have h {r : ℝ} (hr : r ∈ U) := componentPrimitive_hasDerivAt hU hf.continuousOn hr
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 2) hU).mpr
  exact ⟨fun _ hr => (h hr).differentiableAt.differentiableWithinAt,
    by simp, hf.congr fun _ hr => (h hr).deriv⟩

private def radialDomain (M a : ℝ) := {r | 0 < kerrDelta M a r}

private theorem radialDomain_open (M a : ℝ) : IsOpen (radialDomain M a) :=
  isOpen_lt continuous_const (by unfold kerrDelta; fun_prop)

private def timeRate (M a r : ℝ) := 2 * M * r / kerrDelta M a r

private def angleRate (M a r : ℝ) := a / kerrDelta M a r

private theorem timeRate_smooth (M a : ℝ) :
    ContDiffOn ℝ 2 (timeRate M a) (radialDomain M a) := by
  unfold timeRate
  exact (contDiffOn_const.mul contDiffOn_id).div (by unfold kerrDelta; fun_prop)
    fun _ hr => ne_of_gt hr

private theorem angleRate_smooth (M a : ℝ) :
    ContDiffOn ℝ 2 (angleRate M a) (radialDomain M a) := by
  unfold angleRate
  exact contDiffOn_const.div (by unfold kerrDelta; fun_prop) fun _ hr => ne_of_gt hr

/-- The time and azimuth shifts from the ingoing chart to Boyer–Lindquist. -/
def kerrSchildToBL (M a : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0 - componentPrimitive (radialDomain M a) (timeRate M a) (x 1),
    x 1, x 2, x 3 - componentPrimitive (radialDomain M a) (angleRate M a) (x 1)]

/-- Inverse shifts, using the same constants of integration on each component. -/
def blToKerrSchild (M a : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0 + componentPrimitive (radialDomain M a) (timeRate M a) (x 1),
    x 1, x 2, x 3 + componentPrimitive (radialDomain M a) (angleRate M a) (x 1)]

theorem kerrSchildToBL_inverse (M a : ℝ) :
    Function.LeftInverse (blToKerrSchild M a) (kerrSchildToBL M a) ∧
    Function.RightInverse (blToKerrSchild M a) (kerrSchildToBL M a) := by
  constructor <;> intro x <;> funext i <;> fin_cases i <;>
    simp [kerrSchildToBL, blToKerrSchild]

private theorem proj_smooth (i : Fin 4) :
    ContDiff ℝ 3 (fun y : Fin 4 → ℝ => y i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff

/-- Both maps preserve the overlap and are smooth there to the order needed by
the curvature transport theorems. -/
theorem kerrSchild_smooth_inverse (M a : ℝ) :
    ContDiffOn ℝ 3 (kerrSchildToBL M a) (kerrDomain M a) ∧
    ContDiffOn ℝ 3 (blToKerrSchild M a) (kerrDomain M a) ∧
    Set.MapsTo (kerrSchildToBL M a) (kerrDomain M a) (kerrDomain M a) ∧
    Set.MapsTo (blToKerrSchild M a) (kerrDomain M a) (kerrDomain M a) := by
  have hmap : Set.MapsTo (fun x : Fin 4 → ℝ => x 1) (kerrDomain M a) (radialDomain M a) :=
    fun _ hx => hx.2.1
  have hT := (componentPrimitive_smooth (radialDomain_open M a) (timeRate_smooth M a)).comp
    (proj_smooth 1).contDiffOn hmap
  have hA := (componentPrimitive_smooth (radialDomain_open M a) (angleRate_smooth M a)).comp
    (proj_smooth 1).contDiffOn hmap
  refine ⟨contDiffOn_pi.mpr fun i => ?_, contDiffOn_pi.mpr fun i => ?_,
    fun _ hx => ⟨hx.1, hx.2.1, hx.2.2⟩, fun _ hx => ⟨hx.1, hx.2.1, hx.2.2⟩⟩
  all_goals fin_cases i
  · exact (proj_smooth 0).contDiffOn.sub hT
  · exact (proj_smooth 1).contDiffOn
  · exact (proj_smooth 2).contDiffOn
  · exact (proj_smooth 3).contDiffOn.sub hA
  · exact (proj_smooth 0).contDiffOn.add hT
  · exact (proj_smooth 1).contDiffOn
  · exact (proj_smooth 2).contDiffOn
  · exact (proj_smooth 3).contDiffOn.add hA

private theorem partial_shift {M a : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    {f : ℝ → ℝ} (hf : ContinuousOn f (radialDomain M a)) (i j : Fin 4) :
    partialDeriv j (fun y : Fin 4 → ℝ =>
      y i - componentPrimitive (radialDomain M a) f (y 1)) x =
      (if i = j then 1 else 0) - (if (1 : Fin 4) = j then f (x 1) else 0) := by
  have hd := componentPrimitive_hasDerivAt (radialDomain_open M a) hf (r := x 1) hx.2.1
  have hp (k : Fin 4) : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y k) x :=
    (proj_smooth k).differentiable (by norm_num) x
  have hc : DifferentiableAt ℝ
      (fun y : Fin 4 → ℝ => componentPrimitive (radialDomain M a) f (y 1)) x :=
    DifferentiableAt.comp (g := componentPrimitive (radialDomain M a) f) x hd.differentiableAt (hp 1)
  rw [partialDeriv_sub j (hp i) hc, partialDeriv_coord, partialDeriv_comp_coord_of_hasDerivAt j 1 hd]

/-- Jacobian of the transition, in the order (time, radius, polar angle, azimuth). -/
theorem jacobian_kerrSchildToBL {M a : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    jacobian (kerrSchildToBL M a) x =
      !![1, -(2 * M * x 1 / kerrDelta M a (x 1)), 0, 0;
         0, 1, 0, 0;
         0, 0, 1, 0;
         0, -(a / kerrDelta M a (x 1)), 0, 1] := by
  ext i j
  have ht := partial_shift hx (timeRate_smooth M a).continuousOn 0 j
  have ha := partial_shift hx (angleRate_smooth M a).continuousOn 3 j
  fin_cases i
  · refine ht.trans ?_
    fin_cases j <;> simp [timeRate]
  · exact (partialDeriv_coord j 1 x).trans (by fin_cases j <;> simp)
  · exact (partialDeriv_coord j 2 x).trans (by fin_cases j <;> simp)
  · refine ha.trans ?_
    fin_cases j <;> simp [angleRate]

private theorem shift_isometry (R T D S a s : ℝ) (hD : D ≠ 0) (hS : S ≠ 0)
    (hR : R = S + a ^ 2 * s) (hT : T = S + a ^ 2 * s - D) :
    let H := T / S
    let J : Matrix (Fin 4) (Fin 4) ℝ := !![1, -(T / D), 0, 0;
       0, 1, 0, 0; 0, 0, 1, 0; 0, -(a / D), 0, 1]
    !![H-1, H, 0, -a*s*H;
       H, 1+H, 0, -a*s*(1+H);
       0, 0, S, 0;
       -a*s*H, -a*s*(1+H), 0, R*s + a^2*s^2*H] =
      Jᵀ * !![-(1 - T/S), 0, 0, -T*a*s/S;
              0, S/D, 0, 0;
              0, 0, S, 0;
              -T*a*s/S, 0, 0, (R^2 - D*a^2*s)*s/S] * J := by
  subst R T
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp <;> ring

private theorem kerrSchildToBL_mem {M a : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) : kerrSchildToBL M a x ∈ kerrDomain M a :=
  ⟨hx.1, hx.2.1, hx.2.2⟩

/-- This shift has unit determinant, including on the inner component of the overlap. -/
theorem det_jacobian_kerrSchildToBL {M a : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    (jacobian (kerrSchildToBL M a) x).det = 1 := by
  rw [jacobian_kerrSchildToBL hx, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]

/-- The pullback of the Boyer–Lindquist metric on the full Carter domain. -/
theorem kerrSchild_isometry {M a : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    (kerrSchildMetric M a).val x =
      (jacobian (kerrSchildToBL M a) x)ᵀ * (kerrMetric M a).val (kerrSchildToBL M a x) *
        jacobian (kerrSchildToBL M a) x := by
  have hR : x 1 ^ 2 + a ^ 2 = kerrSigma a (x 1) (x 2) + a ^ 2 * Real.sin (x 2) ^ 2 := by
    unfold kerrSigma
    linear_combination -a ^ 2 * Real.sin_sq_add_cos_sq (x 2)
  have hT : 2 * M * x 1 =
      kerrSigma a (x 1) (x 2) + a ^ 2 * Real.sin (x 2) ^ 2 - kerrDelta M a (x 1) := by
    rw [← hR]
    unfold kerrDelta
    ring
  rw [jacobian_kerrSchildToBL hx, kerrMetric_eq_boyerLindquist M a (kerrSchildToBL_mem hx)]
  change kerrSchildMatrix M a x = _ * kerrBoyerLindquistMatrix M a x * _
  unfold kerrBoyerLindquistMatrix
  dsimp only
  rw [show -2 * M * a * x 1 = -(2 * M * x 1) * a by ring]
  exact shift_isometry _ _ _ _ _ _ hx.2.1.ne' hx.1.ne' hR hT

/-- Ingoing Kerr–Schild to Boyer–Lindquist, on all of the real Carter domain.
Both shifts are well-defined componentwise even for coincident roots of Δ. -/
def kerrSchildTransition (M a : ℝ) : ChartTransition (kerrSchildMetric M a) (kerrMetric M a) where
  toFun := kerrSchildToBL M a
  overlap := kerrDomain M a
  isOpen_overlap := isOpen_kerrDomain M a
  subset_domain := fun _ hx => ⟨hx.1, hx.2.2⟩
  mapsTo := fun _ hx => kerrSchildToBL_mem hx
  smooth := (kerrSchild_smooth_inverse M a).1
  det_ne_zero := fun _ hx => (det_jacobian_kerrSchildToBL hx).trans_ne one_ne_zero
  isometry := fun _ hx => kerrSchild_isometry hx

@[simp]
theorem kerrSchildTransition_toFun (M a : ℝ) :
    (kerrSchildTransition M a).toFun = kerrSchildToBL M a := rfl

@[simp]
theorem kerrSchildTransition_overlap (M a : ℝ) :
    (kerrSchildTransition M a).overlap = kerrDomain M a := rfl

private theorem bl_smooth (M a : ℝ) : (kerrMetric M a).IsSmooth 2 :=
  (kerrCoframe M a).metric_isSmooth (kerrCoframe_isSmooth M a)

/-- Ricci flatness by chart transport, restricted to Δ > 0. -/
theorem kerrSchild_ricci_zero_of_delta_pos (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (μ ν : Fin 4) : (kerrSchildMetric M a).ricci μ ν x = 0 := by
  rw [(kerrSchildTransition M a).ricci_eq hx (bl_smooth M a) μ ν]
  simp [kerr_ricci_zero M a (kerrSchildToBL_mem hx)]

/-- Vacuum field equations by chart transport, restricted to Δ > 0. -/
theorem kerrSchild_einstein_zero_of_delta_pos (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a)
    (μ ν : Fin 4) : (kerrSchildMetric M a).einstein μ ν x = 0 := by
  rw [(kerrSchildTransition M a).einstein_eq hx (bl_smooth M a) μ ν]
  simp [kerr_einstein_zero M a (kerrSchildToBL_mem hx)]

/-- Kretschmann formula by chart transport, restricted to Δ > 0. -/
theorem kerrSchild_kretschmann_of_delta_pos (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    (kerrSchildMetric M a).kretschmann x =
      48 * M ^ 2 *
        ((x 1) ^ 6 - 15 * (x 1) ^ 4 * a ^ 2 * Real.cos (x 2) ^ 2 +
          15 * (x 1) ^ 2 * a ^ 4 * Real.cos (x 2) ^ 4 - a ^ 6 * Real.cos (x 2) ^ 6) /
        (kerrSigma a (x 1) (x 2)) ^ 6 := by
  rw [(kerrSchildTransition M a).kretschmann_eq hx (bl_smooth M a)]
  exact kerr_kretschmann M a (kerrSchildToBL_mem hx)

end

end PseudoRiemannian
