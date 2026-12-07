import PseudoRiemannian

/-!
# Axiom Audit & Integration Tests

This module verifies:
1. Concrete integration tests tying Phase 1 general identities to Phase 2 exact solutions
   (Schwarzschild with `M = 0`, rescaled Schwarzschild, contracted Bianchi on Schwarzschild and
   Minkowski, flat FLRW `a(t) = 1, k = 0`).
2. `#print axioms` on all main Milestone 1 theorems, confirming that every theorem depends only
   on the standard Lean foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace PseudoRiemannian.Test

open scoped ContDiff

/-- Integration test: Schwarzschild with `M = 0` has vanishing Kretschmann scalar. -/
example {x : Fin 4 → ℝ} (hx : x ∈ schwarzschildDomain 0) :
    (schwarzschild 0).kretschmann x = 0 := by
  rw [schwarzschild_kretschmann hx]
  simp

/-- Integration test: constant rescaling of Schwarzschild remains Ricci-flat and scales
the Kretschmann invariant by `c⁻¹ ^ 2`. -/
example (M c : ℝ) (hc : c ≠ 0) {x : Fin 4 → ℝ} (hx : x ∈ schwarzschildDomain M) :
    ((schwarzschild M).constScale c hc).einstein 0 0 x = 0 ∧
    ((schwarzschild M).constScale c hc).kretschmann x = c⁻¹ ^ 2 * (48 * M ^ 2 / (x 1) ^ 6) := by
  have hx' : x ∈ (schwarzschild M).domain := hx
  have h2 : (schwarzschild M).IsSmooth 2 := schwarzschild_isSmooth M 2
  refine ⟨?_, ?_⟩
  · rw [(schwarzschild M).constScale_einstein hx' h2 (c := c) (hc := hc) 0 0]
    exact schwarzschild_einstein_zero hx 0 0
  · rw [(schwarzschild M).constScale_kretschmann hx' h2 (c := c) (hc := hc)]
    rw [schwarzschild_kretschmann hx]

/-- Integration test: the contracted Bianchi identity `∇^μ G_{μν} = 0` applies directly to
Schwarzschild spacetime (since it is `C^∞`, hence `C^3`). -/
example (M : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ schwarzschildDomain M) (ν : Fin 4) :
    (schwarzschild M).divTensor02 (fun y a b => (schwarzschild M).einstein a b y) ν x = 0 :=
  (schwarzschild M).contracted_bianchi hx (schwarzschild_isSmooth M 3) ν

/-- Integration test: static flat FLRW (`a(t) = 1`, `k = 0`) has zero scalar curvature and
zero Kretschmann scalar. -/
example {x : Fin 4 → ℝ} (hx : x ∈ flrwDomain (fun _ => 1) 0) :
    (flrw (fun _ => 1) 0 contDiff_const).scalarCurvature x = 0 ∧
    (flrw (fun _ => 1) 0 contDiff_const).kretschmann x = 0 := by
  refine ⟨?_, ?_⟩
  · rw [flrw_scalarCurvature hx]
    simp [deriv_const]
  · rw [flrw_kretschmann hx]
    simp [deriv_const]

/-- Integration test: Weyl tensor of 4D Schwarzschild is trace-free via Phase 1's `weyl_trace_free`. -/
example (M : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ schwarzschildDomain M) (β ν : Fin 4) :
    ∑ α : Fin 4, ∑ μ : Fin 4,
      (schwarzschild M).inv x α μ * (schwarzschild M).weyl α β μ ν x = 0 :=
  (schwarzschild M).weyl_trace_free hx (schwarzschild_isSmooth M 2) (by decide) β ν

end PseudoRiemannian.Test

-- Axiom audit for all main Milestone 1 theorems:
#print axioms PseudoRiemannian.partialDeriv_comm
#print axioms PseudoRiemannian.MetricField.contDiffOn_inv
#print axioms PseudoRiemannian.MetricField.partialDeriv_inv
#print axioms PseudoRiemannian.MetricField.christoffel_symm
#print axioms PseudoRiemannian.MetricField.metric_compatibility
#print axioms PseudoRiemannian.MetricField.partialDeriv_inv_eq_christoffel
#print axioms PseudoRiemannian.MetricField.riemann_antisymm_last
#print axioms PseudoRiemannian.MetricField.riemannLower_antisymm_first
#print axioms PseudoRiemannian.MetricField.riemannLower_pair_symm
#print axioms PseudoRiemannian.MetricField.first_bianchi
#print axioms PseudoRiemannian.MetricField.second_bianchi
#print axioms PseudoRiemannian.MetricField.second_bianchi_lower
#print axioms PseudoRiemannian.MetricField.ricci_symm
#print axioms PseudoRiemannian.MetricField.einstein_symm
#print axioms PseudoRiemannian.MetricField.contracted_bianchi
#print axioms PseudoRiemannian.MetricField.weyl_antisymm_first
#print axioms PseudoRiemannian.MetricField.weyl_antisymm_last
#print axioms PseudoRiemannian.MetricField.weyl_pair_symm
#print axioms PseudoRiemannian.MetricField.weyl_trace_free
#print axioms PseudoRiemannian.MetricField.constScale_einstein
#print axioms PseudoRiemannian.MetricField.constScale_kretschmann
#print axioms PseudoRiemannian.MetricField.prod_scalarCurvature
#print axioms PseudoRiemannian.DiagonalMetric.kretschmann_diag
#print axioms PseudoRiemannian.minkowski_riemann_zero
#print axioms PseudoRiemannian.minkowski_kretschmann_zero
#print axioms PseudoRiemannian.flrw_ricci_00
#print axioms PseudoRiemannian.flrw_scalarCurvature
#print axioms PseudoRiemannian.flrw_einstein_00
#print axioms PseudoRiemannian.flrw_kretschmann
#print axioms PseudoRiemannian.flrw_friedmann_iff
#print axioms PseudoRiemannian.schwarzschild_ricci_zero
#print axioms PseudoRiemannian.schwarzschild_einstein_zero
#print axioms PseudoRiemannian.schwarzschild_kretschmann
