import BridgePhyslib
import PseudoRiemannian.Solutions.DeSitter

/-!
# PhysLib Bridge Audit

End-to-end concrete output-agreement witnesses and `#print axioms` cleanliness audit for
`BridgePhyslib`:

1. **Concrete `CoordinateMetric` output-agreement witnesses**:
   * Flat 4D Minkowski (`CoordinateMetric.minkowski 3`): both
     `(toMetricField (CoordinateMetric.minkowski 3)).scalarCurvature x` and
     `(CoordinateMetric.minkowski 3).ricciScalar (chartEquiv 3 x)` equal `0`
     (including concrete point evaluation at `x = 0`).
   * Curved 4D de Sitter (`deSitterCoordinateMetric H`): both
     `(toMetricField (deSitterCoordinateMetric H)).scalarCurvature x` and
     `(deSitterCoordinateMetric H).ricciScalar (chartEquiv 3 x)` equal `12 * H ^ 2`
     (and `12` at `H = 1`, `x = 0`).
2. **Concrete `Friedmann` output-agreement witness**:
   * Instantiates `flrw_einstein_iff_physlib_friedmann_geometrized` on the flat de Sitter FLRW
     solution `a(t) = exp(H * t)`, `k = 0`, `ρ = 0`, `p = 0`, `Λ = 3 * H ^ 2` at the concrete
     chart point `x = ![0, 1, Real.pi / 2, 0]`, proving BOTH that `PseudoRiemannian`'s FLRW
     Einstein equations hold AND that PhysLib's `FirstOrderFriedmann ∧ SecondOrderFriedmann` hold
     via the bridge.
3. **`#print axioms` audit**:
   * Verifies that all 10 headline bridge theorems depend only on standard Lean axioms
     `[propext, Classical.choice, Quot.sound]` (or no axioms at all).
-/

namespace BridgePhyslib.Audit

open GeneralRelativity PseudoRiemannian TensorSpecies Tensor realLorentzTensor
open Cosmology Cosmology.FLRW.FriedmannEquation
open scoped Time ContDiff

/-! ## 1. Concrete `CoordinateMetric` output-agreement witnesses -/

/-- Flat 4D Minkowski scalar curvature output agreement: both `PseudoRiemannian`'s
`MetricField.scalarCurvature` and PhysLib's `CoordinateMetric.ricciScalar` equal `0`. -/
theorem minkowski_scalarCurvature_agreement (x : Fin 4 → ℝ) :
    (toMetricField (CoordinateMetric.minkowski 3)).scalarCurvature x = 0 ∧
    (CoordinateMetric.minkowski 3).ricciScalar (chartEquiv 3 x) = 0 := by
  have hdom : (CoordinateMetric.minkowski 3).domain ∈ nhds (chartEquiv 3 x) := by
    simp [CoordinateMetric.minkowski, CoordinateMetric.const, CoordinateMetric.ofInvLeft]
  have hphys : (CoordinateMetric.minkowski 3).ricciScalar (chartEquiv 3 x) = 0 :=
    CoordinateMetric.ricciScalar_const (CoordinateMetric.minkowski 3) (chartEquiv 3 x)
      (Filter.Eventually.of_forall fun _ => rfl)
  exact ⟨(toMetricField_scalarCurvature (CoordinateMetric.minkowski 3) hdom).trans hphys, hphys⟩

/-- Concrete point evaluation of Minkowski scalar curvature at the origin `x = 0`. -/
theorem minkowski_scalarCurvature_zero_point :
    (toMetricField (CoordinateMetric.minkowski 3)).scalarCurvature (0 : Fin 4 → ℝ) = 0 ∧
    (CoordinateMetric.minkowski 3).ricciScalar (chartEquiv 3 (0 : Fin 4 → ℝ)) = 0 :=
  minkowski_scalarCurvature_agreement 0

private lemma equivFunOnFinite_symm_apply {α M : Type*} [Finite α] [Zero M]
    (f : α → M) (a : α) : Finsupp.equivFunOnFinite.symm f a = f a :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply f) a

/-- 4D de Sitter spacetime in flat slicing `ds² = -dt² + e^{2Ht}(dx² + dy² + dz²)` as a PhysLib
`CoordinateMetric 3` on `Set.univ`. -/
noncomputable def deSitterCoordinateMetric (H : ℝ) : CoordinateMetric 3 :=
  CoordinateMetric.ofInvLeft
    (fun y => (Tensor.basis _).repr.symm (Finsupp.equivFunOnFinite.symm fun b =>
      if b 0 = b 1 then
        if b 0 = Sum.inl 0 then -1 else Real.exp (2 * H * y (Sum.inl 0))
      else 0))
    (fun y => (Tensor.basis _).repr.symm (Finsupp.equivFunOnFinite.symm fun b =>
      if b 0 = b 1 then
        if b 0 = Sum.inl 0 then -1 else Real.exp (-(2 * H * y (Sum.inl 0)))
      else 0))
    Set.univ
    (by
      intro y
      apply (Tensor.basis _).repr.injective
      ext b
      simp only [permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply]
      have hswap : ∀ (h : IsReindexing ![Color.down, Color.down] ![Color.down, Color.down] ![1, 0]),
          (fun i : Fin 2 => b (IsReindexing.inv ![1, 0] h i)) = ![b 1, b 0] := by
        intro h
        ext i
        rw [IsReindexing.inv_eq_of_rightInverse ![1, 0] ![1, 0] (by decide) (by decide)]
        fin_cases i <;> rfl
      rw [hswap]
      simp only [LinearEquiv.apply_symm_apply, equivFunOnFinite_symm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases h01 : b 0 = b 1
      · by_cases h1 : b 1 = Sum.inl 0 <;> simp [h01, h1]
      · simp [h01, Ne.symm h01])
    (by
      intro y _
      apply (Tensor.basis _).repr.injective
      ext b
      rw [CoordinateMetric.contr_g_ginv_basis_repr, realLorentzTensor.unitTensor_repr_apply]
      simp only [LinearEquiv.apply_symm_apply, equivFunOnFinite_symm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Finset.sum_eq_single (b 0)]
      · by_cases h01 : b 0 = b 1
        · rw [← h01]
          by_cases h0 : b 0 = Sum.inl 0
          · simp [h0]
          · simp [h0, ← Real.exp_add]
        · simp [h01]
      · intro ρ _ hρ
        simp [Ne.symm hρ]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem)

/-- `toMetricField (deSitterCoordinateMetric H)` coincides identically with `PseudoRiemannian.deSitter H`. -/
theorem toMetricField_deSitterCoordinateMetric (H : ℝ) :
    toMetricField (deSitterCoordinateMetric H) = deSitter H := by
  ext : 1
  · simp [toMetricField, deSitterCoordinateMetric, CoordinateMetric.ofInvLeft, deSitter_domain]
  · funext x
    ext μ ν
    simp only [toMetricField_val, CoordinateMetric.gComp, deSitterCoordinateMetric,
      CoordinateMetric.ofInvLeft, LinearEquiv.apply_symm_apply, equivFunOnFinite_symm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      chartEquiv_apply_coord, idxEquiv_symm_inl,
      deSitter, DiagonalMetric.toMetricField_val_apply, deSitterDiag]
    by_cases hμν : μ = ν
    · subst hμν
      by_cases hμ0 : μ = 0
      · subst hμ0
        simp
      · have hidx : idxEquiv 3 μ ≠ Sum.inl 0 := by
          intro h
          exact hμ0 ((idxEquiv 3).injective (h.trans (idxEquiv_zero 3).symm))
        simp [hμ0, hidx]
    · have hidx : idxEquiv 3 μ ≠ idxEquiv 3 ν := fun h => hμν ((idxEquiv 3).injective h)
      simp [hμν, hidx]

/-- Curved 4D de Sitter scalar curvature output agreement: both `PseudoRiemannian`'s
`MetricField.scalarCurvature` and PhysLib's `CoordinateMetric.ricciScalar` equal `12 * H ^ 2`. -/
theorem deSitter_scalarCurvature_agreement (H : ℝ) (x : Fin 4 → ℝ) :
    (toMetricField (deSitterCoordinateMetric H)).scalarCurvature x = 12 * H ^ 2 ∧
    (deSitterCoordinateMetric H).ricciScalar (chartEquiv 3 x) = 12 * H ^ 2 := by
  have hdom : (deSitterCoordinateMetric H).domain ∈ nhds (chartEquiv 3 x) := by
    simp [deSitterCoordinateMetric, CoordinateMetric.ofInvLeft]
  have hpr : (toMetricField (deSitterCoordinateMetric H)).scalarCurvature x = 12 * H ^ 2 := by
    rw [toMetricField_deSitterCoordinateMetric, deSitter_scalarCurvature]
  have hphys : (deSitterCoordinateMetric H).ricciScalar (chartEquiv 3 x) = 12 * H ^ 2 := by
    rw [← toMetricField_scalarCurvature (deSitterCoordinateMetric H) hdom, hpr]
  exact ⟨hpr, hphys⟩

/-- Concrete point evaluation of curved 4D de Sitter scalar curvature at `H = 1`, `x = 0`:
both sides equal `12`. -/
theorem deSitter_scalarCurvature_unit_zero :
    (toMetricField (deSitterCoordinateMetric 1)).scalarCurvature (0 : Fin 4 → ℝ) = 12 ∧
    (deSitterCoordinateMetric 1).ricciScalar (chartEquiv 3 (0 : Fin 4 → ℝ)) = 12 := by
  simpa using deSitter_scalarCurvature_agreement 1 0

/-! ## 2. Concrete `Friedmann` output-agreement witness -/

/-- Exponential de Sitter scale factor `a(t) = exp(H * t)` on PhysLib's `Time`. -/
noncomputable def deSitterScaleFactor (H : ℝ) (t : Time) : ℝ :=
  Real.exp (H * t.val)

/-- Smoothness (`C²`) of the de Sitter scale factor on `Time`. -/
theorem deSitterScaleFactor_contDiff (H : ℝ) : ContDiff ℝ 2 (deSitterScaleFactor H) :=
  contDiff_time_of_toReal ((contDiff_const.mul contDiff_id).exp)

private theorem deSitterScaleFactor_timeDeriv (H : ℝ) (t : Time) :
    ∂ₜ (deSitterScaleFactor H) t = H * Real.exp (H * t.val) := by
  rw [timeDeriv_eq_deriv]
  have h : HasDerivAt (fun τ : ℝ => Real.exp (H * τ)) (Real.exp (H * t.val) * H) t.val := by
    simpa using ((hasDerivAt_id t.val).const_mul H).exp
  rw [show (fun τ : ℝ => deSitterScaleFactor H ⟨τ⟩) = fun τ : ℝ => Real.exp (H * τ) from rfl,
      h.deriv]
  ring

private theorem deSitterScaleFactor_timeDeriv_two (H : ℝ) (t : Time) :
    ∂ₜ (∂ₜ (deSitterScaleFactor H)) t = H ^ 2 * Real.exp (H * t.val) := by
  rw [timeDeriv_eq_deriv]
  have hfun : (fun τ : ℝ => ∂ₜ (deSitterScaleFactor H) ⟨τ⟩) =
      fun τ : ℝ => H * Real.exp (H * τ) := by
    funext τ
    exact deSitterScaleFactor_timeDeriv H ⟨τ⟩
  rw [hfun]
  have h : HasDerivAt (fun τ : ℝ => H * Real.exp (H * τ))
      (H * (Real.exp (H * t.val) * H)) t.val := by
    simpa using (((hasDerivAt_id t.val).const_mul H).exp).const_mul H
  rw [h.deriv]
  ring

/-- Concrete chart point `x = (0, 1, π/2, 0)` in `flrwDomain (fun τ => exp(H * τ)) 0`. -/
noncomputable def deSitterFlrwPoint : Fin 4 → ℝ :=
  ![0, 1, Real.pi / 2, 0]

theorem deSitterFlrwPoint_mem (H : ℝ) :
    deSitterFlrwPoint ∈ flrwDomain (fun τ : ℝ => deSitterScaleFactor H ⟨τ⟩) 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [deSitterFlrwPoint, deSitterScaleFactor]
  · norm_num [deSitterFlrwPoint]
  · norm_num [deSitterFlrwPoint]
  · simp [deSitterFlrwPoint, Real.sin_pi_div_two]

/-- Concrete Friedmann bridge output-agreement witness on the flat de Sitter FLRW solution
`a(t) = exp(H * t)`, `k = 0`, `ρ = 0`, `p = 0`, `Λ = 3 * H ^ 2` at `x = (0, 1, π/2, 0)` (`t = 0`):
proves BOTH `PseudoRiemannian`'s FLRW Einstein equations AND PhysLib's
`FirstOrderFriedmann ∧ SecondOrderFriedmann` via `flrw_einstein_iff_physlib_friedmann_geometrized`. -/
theorem deSitter_flrw_einstein_and_physlib_friedmann (H : ℝ) :
    (∀ μ ν : Fin 4,
      (flrw (fun τ : ℝ => deSitterScaleFactor H ⟨τ⟩) 0
        (contDiff_toReal_of_time (deSitterScaleFactor_contDiff H))).einstein μ ν
          deSitterFlrwPoint +
      (3 * H ^ 2) * (flrw (fun τ : ℝ => deSitterScaleFactor H ⟨τ⟩) 0
        (contDiff_toReal_of_time (deSitterScaleFactor_contDiff H))).val
          deSitterFlrwPoint μ ν =
      8 * Real.pi * (0 : ℝ)) ∧
    (FirstOrderFriedmann (deSitterScaleFactor H) (fun _ => 0) 0 (3 * H ^ 2) 1 1 ⟨0⟩ ∧
     SecondOrderFriedmann (deSitterScaleFactor H) (fun _ => 0) (fun _ => 0) (3 * H ^ 2) 1 1 ⟨0⟩) := by
  have hphys :
      FirstOrderFriedmann (deSitterScaleFactor H) (fun _ => 0) 0 (3 * H ^ 2) 1 1 ⟨0⟩ ∧
      SecondOrderFriedmann (deSitterScaleFactor H) (fun _ => 0) (fun _ => 0) (3 * H ^ 2) 1 1 ⟨0⟩ := by
    constructor
    · rw [FirstOrderFriedmann, deSitterScaleFactor_timeDeriv]
      simp [deSitterScaleFactor, SpeedOfLight.val_one]
    · rw [SecondOrderFriedmann, deSitterScaleFactor_timeDeriv_two]
      simp [deSitterScaleFactor, SpeedOfLight.val_one]
  have hiff := flrw_einstein_iff_physlib_friedmann_geometrized
    (a := deSitterScaleFactor H) (ρ := fun _ => 0) (p := fun _ => 0)
    (k := 0) (Λ := 3 * H ^ 2) (t := ⟨0⟩)
    (deSitterScaleFactor_contDiff H)
    (deSitterFlrwPoint_mem H)
    (by simp [deSitterFlrwPoint])
    (fun _ _ => 0)
    rfl
    (by intro i _; simp)
    (by intro _ _ _; rfl)
  exact ⟨hiff.mpr hphys, hphys⟩

end BridgePhyslib.Audit

/-! ## 3. `#print axioms` audit for all 10 headline bridge theorems -/

#print axioms BridgePhyslib.toMetricField_val
#print axioms BridgePhyslib.toMetricField_inv
#print axioms BridgePhyslib.toMetricField_christoffel
#print axioms BridgePhyslib.toMetricField_riemann
#print axioms BridgePhyslib.toMetricField_riemannLower
#print axioms BridgePhyslib.toMetricField_ricci
#print axioms BridgePhyslib.toMetricField_scalarCurvature
#print axioms BridgePhyslib.flrw_einstein_iff_physlib_friedmann_kappa
#print axioms BridgePhyslib.flrw_einstein_iff_physlib_friedmann
#print axioms BridgePhyslib.flrw_friedmannSolution_iff_einstein
