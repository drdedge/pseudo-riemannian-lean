import PseudoRiemannian
import PseudoRiemannian.Test.Instantiation
-- The tutorial example is not part of the root umbrella; importing it here makes CI build it,
-- audit its theorems below, and include it in `Test/FullAudit.lean` and the kernel replay.
import PseudoRiemannian.Examples.AddYourOwnMetric
-- Programme D: inextendibility sanity examples (imports the tutorial example, so audit-only).
import PseudoRiemannian.Analysis.InextendibilityExamples

/-!
# Axiom Audit & Integration Tests

This module verifies:
1. Concrete integration tests tying general differential-geometry identities to exact solutions
   and infrastructure across the library.
2. `#print axioms` on all headline theorems across Phases 1–5, WP0–WP10, Issue #17, and Issue #18,
   confirming that every theorem depends only on the standard Lean foundational axioms (`propext`,
   `Classical.choice`, `Quot.sound`).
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

/-- Integration test: Reissner–Nordström with `Q = 0` reproduces the Schwarzschild Kretschmann
invariant `48 M^2 / r^6`. -/
example (M : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ rnDomain M 0) :
    (reissnerNordstrom M 0).kretschmann x = 48 * M ^ 2 / (x 1) ^ 6 := by
  rw [rn_kretschmann hx]
  ring

/-- Integration test: Kasner with `(p₁, p₂, p₃) = (-1/3, 2/3, 2/3)` is vacuum and has
Kretschmann scalar `64 / (27 * t^4)`. -/
example {x : Fin 4 → ℝ} (hx : x ∈ kasnerDomain) :
    (kasner (-1/3) (2/3) (2/3)).kretschmann x = 64 / (27 * (x 0) ^ 4) := by
  have h1 : (-1/3 : ℝ) + 2/3 + 2/3 = 1 := by norm_num
  have h2 : (-1/3 : ℝ) ^ 2 + (2/3) ^ 2 + (2/3) ^ 2 = 1 := by norm_num
  rw [kasner_kretschmann h1 h2 hx]
  ring

end PseudoRiemannian.Test

-- Phase 1 Axiom Audit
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

-- Phase 2 Axiom Audit (Diagonal + All Exact Solutions)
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
#print axioms PseudoRiemannian.deSitter_riemannLower
#print axioms PseudoRiemannian.deSitter_einstein
#print axioms PseudoRiemannian.deSitter_kretschmann
#print axioms PseudoRiemannian.antiDeSitter_riemannLower
#print axioms PseudoRiemannian.antiDeSitter_einstein
#print axioms PseudoRiemannian.antiDeSitter_kretschmann
#print axioms PseudoRiemannian.bianchiI_kretschmann
#print axioms PseudoRiemannian.kasner_einstein_zero
#print axioms PseudoRiemannian.kasner_kretschmann
#print axioms PseudoRiemannian.rn_scalarCurvature_zero
#print axioms PseudoRiemannian.rn_electrovacuum
#print axioms PseudoRiemannian.rn_kretschmann
#print axioms PseudoRiemannian.ks_kretschmann
#print axioms PseudoRiemannian.ks_vacuum_iff

-- Phase 3 Axiom Audit (Orthonormal Frames & Cartan)
#print axioms PseudoRiemannian.OrthonormalCoframe.cartan_first_structure
#print axioms PseudoRiemannian.OrthonormalCoframe.connForm_metric_compat
#print axioms PseudoRiemannian.OrthonormalCoframe.connForm_unique
#print axioms PseudoRiemannian.OrthonormalCoframe.curvForm_eq_riemann
#print axioms PseudoRiemannian.OrthonormalCoframe.riemann_eq_curvForm
#print axioms PseudoRiemannian.OrthonormalCoframe.curvFormLower_eq_riemannLower

-- Phase 4 Axiom Audit (Hypersurfaces in Gaussian Normal Coordinates)
#print axioms PseudoRiemannian.GaussianNormalMetric.gauss_equation
#print axioms PseudoRiemannian.GaussianNormalMetric.codazzi_equation
#print axioms PseudoRiemannian.GaussianNormalMetric.hamiltonian_constraint
#print axioms PseudoRiemannian.GaussianNormalMetric.momentum_constraint
#print axioms PseudoRiemannian.GaussianNormalMetric.raychaudhuri_equation

-- Phase 5 Axiom Audit (Box Integral Identities)
#print axioms PseudoRiemannian.MetricField.partialDeriv_det
#print axioms PseudoRiemannian.MetricField.sum_christoffel_eq_div_volDensity
#print axioms PseudoRiemannian.MetricField.integral_volDensity_divVector_box
#print axioms PseudoRiemannian.MetricField.scalarCurvature_eq_diracLagrangian_add_div
#print axioms PseudoRiemannian.MetricField.integral_einsteinHilbert_box
#print axioms PseudoRiemannian.MetricField.ehBoundaryVec_zero_of_gaussianNormal
#print axioms PseudoRiemannian.OrthonormalCoframe.pfaffianDensity_eq_det_mul_gaussBonnet
#print axioms PseudoRiemannian.OrthonormalCoframe.sum_partialDeriv_chernTransgression
#print axioms PseudoRiemannian.OrthonormalCoframe.integral_chernGaussBonnet_box
#print axioms PseudoRiemannian.OrthonormalCoframe.integral_volDensity_gaussBonnet_box
#print axioms PseudoRiemannian.GaussianNormalMetric.myersTransgression_eq_myers
#print axioms PseudoRiemannian.GaussianNormalMetric.chernTransgression_zero_eq_myers_riemannian
#print axioms PseudoRiemannian.GaussianNormalMetric.chernTransgression_zero_eq_myers_lorentzian

-- WP0 Axiom Audit (Cosmological Time-Function Bridges)
#print axioms PseudoRiemannian.flrw_exists_point_of_ne_zero
#print axioms PseudoRiemannian.flrw_scalarCurvature_eq_timeFn
#print axioms PseudoRiemannian.flrw_einstein_00_eq_timeFn
#print axioms PseudoRiemannian.flrw_einstein_spatial_eq_timeFn
#print axioms PseudoRiemannian.flrw_kretschmann_eq_timeFn
#print axioms PseudoRiemannian.deSitter_exists_point
#print axioms PseudoRiemannian.deSitter_scalarCurvature_eq_timeFn
#print axioms PseudoRiemannian.deSitter_kretschmann_eq_timeFn
#print axioms PseudoRiemannian.antiDeSitter_exists_point
#print axioms PseudoRiemannian.antiDeSitter_scalarCurvature_eq_timeFn
#print axioms PseudoRiemannian.antiDeSitter_kretschmann_eq_timeFn
#print axioms PseudoRiemannian.bianchiI_exists_point_of_ne_zero
#print axioms PseudoRiemannian.bianchiI_scalarCurvature_eq_timeFn
#print axioms PseudoRiemannian.bianchiI_einstein_00_eq_timeFn
#print axioms PseudoRiemannian.bianchiI_kretschmann_eq_timeFn
#print axioms PseudoRiemannian.kasner_exists_point_of_pos
#print axioms PseudoRiemannian.kasner_scalarCurvature_eq_timeFn
#print axioms PseudoRiemannian.kasner_kretschmann_eq_timeFn
#print axioms PseudoRiemannian.ks_exists_point_of_ne_zero
#print axioms PseudoRiemannian.ks_scalarCurvature_eq_timeFn
#print axioms PseudoRiemannian.ks_einstein_00_eq_timeFn
#print axioms PseudoRiemannian.ks_einstein_11_eq_timeFn
#print axioms PseudoRiemannian.ks_einstein_22_eq_timeFn
#print axioms PseudoRiemannian.ks_kretschmann_eq_timeFn

-- WP1 Axiom Audit (LapseMetric, Curvature, Constraints, Density Identity, Lapse Cosmologies)
#print axioms PseudoRiemannian.LapseMetric.volDensity_eq
#print axioms PseudoRiemannian.LapseMetric.christoffel_000
#print axioms PseudoRiemannian.LapseMetric.christoffel_i00
#print axioms PseudoRiemannian.LapseMetric.christoffel_0ij
#print axioms PseudoRiemannian.LapseMetric.christoffel_i0j
#print axioms PseudoRiemannian.LapseMetric.gauss_equation
#print axioms PseudoRiemannian.LapseMetric.codazzi_equation
#print axioms PseudoRiemannian.LapseMetric.ricci_00
#print axioms PseudoRiemannian.LapseMetric.ricci_00_lorentzian
#print axioms PseudoRiemannian.LapseMetric.hamiltonian_constraint
#print axioms PseudoRiemannian.LapseMetric.hamiltonian_constraint_lorentzian
#print axioms PseudoRiemannian.LapseMetric.momentum_constraint
#print axioms PseudoRiemannian.LapseMetric.scalarCurvature_eq
#print axioms PseudoRiemannian.LapseMetric.volDensity_mul_scalarCurvature_eq
#print axioms PseudoRiemannian.LapseMetric.volDensity_mul_scalarCurvature_lorentzian
#print axioms PseudoRiemannian.GaussianNormalMetric.toLapseMetric_hamiltonian_constraint
#print axioms PseudoRiemannian.GaussianNormalMetric.toLapseMetric_momentum_constraint
#print axioms PseudoRiemannian.flrwLapse_scalarCurvature
#print axioms PseudoRiemannian.flrwLapse_density_identity
#print axioms PseudoRiemannian.flrwLapse_einstein_00
#print axioms PseudoRiemannian.ksLapse_scalarCurvature
#print axioms PseudoRiemannian.ksLapse_density_identity
#print axioms PseudoRiemannian.ksLapse_einstein_00
#print axioms PseudoRiemannian.bianchiILapse_scalarCurvature
#print axioms PseudoRiemannian.bianchiILapse_density_identity
#print axioms PseudoRiemannian.bianchiILapse_einstein_00

-- WP2 Axiom Audit (First Variations, Palatini, GHY, York Split, Minisuperspace)
#print axioms PseudoRiemannian.MetricFamily.deltaInv_eq
#print axioms PseudoRiemannian.MetricFamily.deltaVolDensity_eq
#print axioms PseudoRiemannian.MetricFamily.palatini_identity
#print axioms PseudoRiemannian.MetricFamily.sum_inv_mul_deltaRicci_eq_div_palatiniVec
#print axioms PseudoRiemannian.MetricFamily.firstVariation_ehDensity
#print axioms PseudoRiemannian.MetricFamily.firstVariation_ehBox
#print axioms PseudoRiemannian.LapseFamily.lapse_palatiniFace_eq
#print axioms PseudoRiemannian.LapseFamily.lapse_palatiniFace_lorentzian
#print axioms PseudoRiemannian.LapseFamily.eh_add_ghy_faceVariation_lorentzian
#print axioms PseudoRiemannian.LapseFamily.york_split
#print axioms PseudoRiemannian.LapseFamily.york_split_4d
#print axioms PseudoRiemannian.LapseFamily.eh_add_yorkGHY_faceVariation
#print axioms PseudoRiemannian.LapseFamily.eh_add_yorkGHY_faceVariation_4d
#print axioms PseudoRiemannian.LapseFamily.eh_add_weightedGHY_faceVariation_lorentzian
#print axioms PseudoRiemannian.flrw_ghy_eq_boundaryTerm
#print axioms PseudoRiemannian.flrw_ghy_unitLapse_half
#print axioms PseudoRiemannian.flrw_eh_plus_ghy_interval
#print axioms PseudoRiemannian.ks_ghy_eq_boundaryTerm
#print axioms PseudoRiemannian.ks_ghy_unitLapse_diff
#print axioms PseudoRiemannian.ks_eh_plus_ghy_interval
#print axioms PseudoRiemannian.deriv_flrwReducedLagrangian_N_eq_hamiltonian
#print axioms PseudoRiemannian.deriv_ksReducedLagrangian_N_eq_hamiltonian
#print axioms PseudoRiemannian.deriv_bianchiIReducedLagrangian_N_eq_hamiltonian

-- WP3 Axiom Audit (Standard Matter: Perfect Fluid, Scalar Field, Continuity, Klein-Gordon, Friedmann)
#print axioms PseudoRiemannian.MetricField.einstein_trace_identity
#print axioms PseudoRiemannian.MetricField.einstein_trace_identity_4d
#print axioms PseudoRiemannian.MetricField.trace_perfectFluidStress
#print axioms PseudoRiemannian.MetricField.trace_perfectFluidStress_4d
#print axioms PseudoRiemannian.MetricField.trace_scalarFieldStress
#print axioms PseudoRiemannian.MetricField.trace_scalarFieldStress_4d
#print axioms PseudoRiemannian.MetricField.volDensity_mul_dAlembertian
#print axioms PseudoRiemannian.MetricField.divTensor02_scalarFieldStress
#print axioms PseudoRiemannian.LapseMetric.homogeneousScalar_lagrangian_eq_pressure
#print axioms PseudoRiemannian.LapseMetric.homogeneousScalar_stress_eq_perfectFluid
#print axioms PseudoRiemannian.flrw_continuity_iff
#print axioms PseudoRiemannian.flrwLapse_continuity_iff
#print axioms PseudoRiemannian.ks_continuity_iff
#print axioms PseudoRiemannian.bianchiI_continuity_iff
#print axioms PseudoRiemannian.flrw_dAlembertian
#print axioms PseudoRiemannian.flrw_kleinGordon_iff
#print axioms PseudoRiemannian.flrwLapse_dAlembertian
#print axioms PseudoRiemannian.ks_kleinGordon_iff
#print axioms PseudoRiemannian.bianchiI_kleinGordon_iff
#print axioms PseudoRiemannian.flrwLapse_friedmann_iff
#print axioms PseudoRiemannian.flrwLapse_friedmann_list_iff
#print axioms PseudoRiemannian.flrw_friedmann_list_iff

-- WP4 Axiom Audit (Kantowski-Sachs with Matter, Volume-Curvature Identities, First Integral)
#print axioms PseudoRiemannian.ksLapse_scalarCurvature_eq_timeFn
#print axioms PseudoRiemannian.ksLapse_einstein_11
#print axioms PseudoRiemannian.ksLapse_einstein_22
#print axioms PseudoRiemannian.ksLapse_einstein_33
#print axioms PseudoRiemannian.ksLapse_einstein_offdiag
#print axioms PseudoRiemannian.ksLapse_fluid_iff
#print axioms PseudoRiemannian.ksLapse_dust_iff
#print axioms PseudoRiemannian.ks_fluid_iff
#print axioms PseudoRiemannian.ks_dust_iff
#print axioms PseudoRiemannian.ks_volume_ricci_identity
#print axioms PseudoRiemannian.ks_volume_scalarCurvature_identity
#print axioms PseudoRiemannian.bianchiI_volume_ricci_identity
#print axioms PseudoRiemannian.bianchiI_volume_scalarCurvature_identity
#print axioms PseudoRiemannian.deriv_ksFirstIntegral
#print axioms PseudoRiemannian.deriv_ksFirstIntegral_eq_zero
#print axioms PseudoRiemannian.ksFirstIntegral_const_on_interval
#print axioms PseudoRiemannian.ks_volume_secondDeriv_sub_three_deriv
#print axioms PseudoRiemannian.ks_volume_secondDeriv_sub_three_deriv_of_fluid

-- WP5 Axiom Audit (General Raychaudhuri Equation, Divergence Form, Box Integral, GN Recovery)
#print axioms PseudoRiemannian.MetricField.sum_u_mul_velGradLower_eq_zero
#print axioms PseudoRiemannian.MetricField.congruenceShear_symm
#print axioms PseudoRiemannian.MetricField.congruenceShear_trace_zero
#print axioms PseudoRiemannian.MetricField.congruenceVorticity_antisymm
#print axioms PseudoRiemannian.MetricField.velGrad_sq_eq_decomposition
#print axioms PseudoRiemannian.MetricField.ricci_identity_vector
#print axioms PseudoRiemannian.MetricField.general_raychaudhuri
#print axioms PseudoRiemannian.MetricField.general_raychaudhuri_divergence
#print axioms PseudoRiemannian.MetricField.general_raychaudhuri_box
#print axioms PseudoRiemannian.GaussianNormalMetric.gaussianNormal_raychaudhuri_from_general

-- WP6 Axiom Audit (Gauss-Bonnet on Standard Solutions, FLRW Myers, Expansion-Shear Split, Periodic Side-Flux)
#print axioms PseudoRiemannian.flrw_gaussBonnetDensity
#print axioms PseudoRiemannian.flrw_gaussBonnetDensity_eq_timeFn
#print axioms PseudoRiemannian.bianchiI_gaussBonnetDensity
#print axioms PseudoRiemannian.bianchiI_gaussBonnetDensity_eq_timeFn
#print axioms PseudoRiemannian.ks_gaussBonnetDensity
#print axioms PseudoRiemannian.ks_gaussBonnetDensity_eq_timeFn
#print axioms PseudoRiemannian.schwarzschild_gaussBonnetDensity
#print axioms PseudoRiemannian.schwarzschild_gaussBonnetDensity_eq_kretschmann
#print axioms PseudoRiemannian.rn_gaussBonnetDensity
#print axioms PseudoRiemannian.deSitter_gaussBonnetDensity_eq
#print axioms PseudoRiemannian.antiDeSitter_gaussBonnetDensity_eq
#print axioms PseudoRiemannian.GaussianNormalMetric.det_extCurvMixed_eq_expansion_shear
#print axioms PseudoRiemannian.GaussianNormalMetric.myers_expansion_shear_split
#print axioms PseudoRiemannian.GaussianNormalMetric.myers_expansion_shear_split_hamiltonian
#print axioms PseudoRiemannian.flrw_myers_density
#print axioms PseudoRiemannian.flrw_deriv_myers_eq_gaussBonnet
#print axioms PseudoRiemannian.OrthonormalCoframe.integral_volDensity_gaussBonnet_box_periodic
#print axioms PseudoRiemannian.OrthonormalCoframe.chernTransgression_eq_of_coframe_periodic

-- WP7 Axiom Audit (Double-Dual Riemann, FLRW Scalar-Tensor Contractions & Variational Expressions)
#print axioms PseudoRiemannian.MetricField.doubleDualRiemann_antisymm_first
#print axioms PseudoRiemannian.MetricField.doubleDualRiemann_antisymm_last
#print axioms PseudoRiemannian.MetricField.doubleDualRiemann_pair_symm
#print axioms PseudoRiemannian.MetricField.div_doubleDualRiemann_zero
#print axioms PseudoRiemannian.flrwLapse_einstein_gradPhi_sq
#print axioms PseudoRiemannian.flrwLapse_doubleDual_gradPhi_hessPhi
#print axioms PseudoRiemannian.flrwLapse_gaussBonnetDensity
#print axioms PseudoRiemannian.flrwLapse_vol_gaussBonnetDensity
#print axioms PseudoRiemannian.st_R_totalDeriv_reduction
#print axioms PseudoRiemannian.st_GB_totalDeriv_reduction
#print axioms PseudoRiemannian.deriv_stLagrangianR_N
#print axioms PseudoRiemannian.deriv_stLagrangianGB_N
#print axioms PseudoRiemannian.deriv_stLagrangianG_N
#print axioms PseudoRiemannian.deriv_stLagrangianP_N
#print axioms PseudoRiemannian.stLagrangianR_EL_a
#print axioms PseudoRiemannian.stLagrangianR_EL_phi
#print axioms PseudoRiemannian.stLagrangianGB_EL_a
#print axioms PseudoRiemannian.stLagrangianGB_EL_phi
#print axioms PseudoRiemannian.stLagrangianG_EL_a
#print axioms PseudoRiemannian.stLagrangianG_EL_phi
#print axioms PseudoRiemannian.stLagrangianP_EL_a
#print axioms PseudoRiemannian.stLagrangianP_EL_phi

-- WP8 Axiom Audit (Diffeomorphism Invariance, Level-Set Gauss-Codazzi, Chart Transport)
#print axioms PseudoRiemannian.MetricField.pullback_inv
#print axioms PseudoRiemannian.MetricField.pullback_christoffel
#print axioms PseudoRiemannian.MetricField.pullback_riemann
#print axioms PseudoRiemannian.MetricField.pullback_riemannLower
#print axioms PseudoRiemannian.MetricField.pullback_ricci
#print axioms PseudoRiemannian.MetricField.pullback_scalarCurvature
#print axioms PseudoRiemannian.MetricField.pullback_einstein
#print axioms PseudoRiemannian.LevelSetHypersurface.extCurv_symm
#print axioms PseudoRiemannian.LevelSetHypersurface.gauss_formula
#print axioms PseudoRiemannian.LevelSetHypersurface.weingarten_formula
#print axioms PseudoRiemannian.LevelSetHypersurface.gauss_equation
#print axioms PseudoRiemannian.LevelSetHypersurface.codazzi_equation
#print axioms PseudoRiemannian.GaussianNormalMetric.transport_scalarCurvature
#print axioms PseudoRiemannian.GaussianNormalMetric.transport_hamiltonian_constraint
#print axioms PseudoRiemannian.GaussianNormalMetric.transport_momentum_constraint
#print axioms PseudoRiemannian.GaussianNormalMetric.transport_gauss_equation
#print axioms PseudoRiemannian.GaussianNormalMetric.transport_codazzi_equation
#print axioms PseudoRiemannian.GaussianNormalMetric.transport_raychaudhuri

-- WP9 Axiom Audit (Bianchi Class A via Cartan Equations & Bianchi IX SU(2))
#print axioms PseudoRiemannian.bianchiClassA_connForm_eq
#print axioms PseudoRiemannian.bianchiClassA_scalarCurvature
#print axioms PseudoRiemannian.bianchiClassA_einstein_00
#print axioms PseudoRiemannian.bianchiClassA_volume_ricci_identity
#print axioms PseudoRiemannian.bianchiIX_spatialRicciScalar
#print axioms PseudoRiemannian.bianchiIX_scalarCurvature
#print axioms PseudoRiemannian.bianchiIX_einstein_00
#print axioms PseudoRiemannian.bianchiIX_hamiltonian_constraint
#print axioms PseudoRiemannian.bianchiIX_volume_ricci_identity
#print axioms PseudoRiemannian.bianchiIX_closed_flrw_spatialRicciScalar
#print axioms PseudoRiemannian.bianchiIX_closed_flrw_scalarCurvature
#print axioms PseudoRiemannian.bianchiIX_closed_flrw_einstein_00
#print axioms PseudoRiemannian.bianchiIX_exists_point

-- WP10 Axiom Audit (Whole Histories: Bang-to-Crunch ODE, Change of Variables, Endpoint Limits)
#print axioms PseudoRiemannian.Analysis.intervalIntegrable_div_sqrt_of_simple_zeros
#print axioms PseudoRiemannian.Analysis.exists_bang_to_crunch_solution
#print axioms PseudoRiemannian.Analysis.exists_bang_to_crunch_solution_of_simple_zeros
#print axioms PseudoRiemannian.Analysis.bang_to_crunch_integral_change_of_vars
#print axioms PseudoRiemannian.Analysis.flrw_a2adot_sq_eq
#print axioms PseudoRiemannian.Analysis.dust_radiation_a2adot_tendsto_zero
#print axioms PseudoRiemannian.Analysis.freeScalar_momentum_const
#print axioms PseudoRiemannian.Analysis.kinetic_scalar_a2adot_sq_tendsto
#print axioms PseudoRiemannian.Analysis.kinetic_scalar_abs_a2adot_tendsto
#print axioms PseudoRiemannian.Analysis.kinetic_scalar_a2adot_tendsto_pos
#print axioms PseudoRiemannian.Analysis.kinetic_scalar_a2adot_tendsto_neg
#print axioms PseudoRiemannian.flrw_scalarCurvature'
#print axioms PseudoRiemannian.flrw_friedmann_kappa_iff
#print axioms PseudoRiemannian.flrwDomain_exists_point

-- Issue #17 Axiom Audit (Geodesics, Energy Conditions & Focusing, Schwarzschild-de Sitter, Kerr)
#print axioms PseudoRiemannian.MetricField.hasDerivAt_curveNormSq_zero
#print axioms PseudoRiemannian.MetricField.geodesic_normSq_const
#print axioms PseudoRiemannian.MetricField.hasDerivAt_killingInner_zero
#print axioms PseudoRiemannian.MetricField.killingInner_const
#print axioms PseudoRiemannian.MetricField.coordBasis_isKillingAt
#print axioms PseudoRiemannian.flrw_comoving_isGeodesic
#print axioms PseudoRiemannian.schwarzschild_time_isKillingAt
#print axioms PseudoRiemannian.schwarzschild_phi_isKillingAt
#print axioms PseudoRiemannian.schwarzschild_radial_geodesic_energy
#print axioms PseudoRiemannian.schwarzschild_circular_geodesic_iff
#print axioms PseudoRiemannian.MetricField.SatisfiesWEC.toNEC
#print axioms PseudoRiemannian.MetricField.SatisfiesDEC.toWEC
#print axioms PseudoRiemannian.OrthonormalCoframe.reverseCauchySchwarz
#print axioms PseudoRiemannian.LapseMetric.reverseCauchySchwarz
#print axioms PseudoRiemannian.MetricField.perfectFluid_nec_iff
#print axioms PseudoRiemannian.MetricField.perfectFluid_wec_iff
#print axioms PseudoRiemannian.MetricField.perfectFluid_sec_4d_iff
#print axioms PseudoRiemannian.MetricField.perfectFluid_dec_iff
#print axioms PseudoRiemannian.MetricField.scalarField_nec
#print axioms PseudoRiemannian.MetricField.scalarField_wec_of_nonneg_potential
#print axioms PseudoRiemannian.MetricField.scalarField_dec_of_nonneg_potential
#print axioms PseudoRiemannian.MetricField.ricci_u_u_nonneg_of_sec
#print axioms PseudoRiemannian.MetricField.raychaudhuri_focusing_of_sec
#print axioms PseudoRiemannian.MetricField.raychaudhuri_focusing_of_sec_orthonormal
#print axioms PseudoRiemannian.sds_ricci
#print axioms PseudoRiemannian.sds_scalarCurvature
#print axioms PseudoRiemannian.sds_einstein
#print axioms PseudoRiemannian.sds_kretschmann
#print axioms PseudoRiemannian.sds_gaussBonnetDensity
#print axioms PseudoRiemannian.sds_zero_lambda_eq_schwarzschild
#print axioms PseudoRiemannian.kerr_connForm_eq
#print axioms PseudoRiemannian.kerr_curvFormLower_eq
#print axioms PseudoRiemannian.kerr_ricci_zero
#print axioms PseudoRiemannian.kerr_scalarCurvature_zero
#print axioms PseudoRiemannian.kerr_einstein_zero
#print axioms PseudoRiemannian.kerr_kretschmann
#print axioms PseudoRiemannian.kerr_exists_point

-- Issue #18 Axiom Audit (Primed FLRW Curvature Formulas)
#print axioms PseudoRiemannian.flrw_ricci_00'
#print axioms PseudoRiemannian.flrw_einstein_00'
#print axioms PseudoRiemannian.flrw_einstein_spatial'
#print axioms PseudoRiemannian.flrw_kretschmann'

-- v0.2.0 Axiom Audit (Null Raychaudhuri Focusing under NEC & 4D pp-Wave / Plane Wave)
#print axioms PseudoRiemannian.MetricField.null_raychaudhuri_trace
#print axioms PseudoRiemannian.MetricField.null_optical_cauchy_schwarz
#print axioms PseudoRiemannian.MetricField.ricci_null_nonneg_of_nec
#print axioms PseudoRiemannian.MetricField.null_raychaudhuri_focusing_of_nec
#print axioms PseudoRiemannian.MetricField.null_raychaudhuri_focusing_of_nec_4d
#print axioms PseudoRiemannian.ppWave_ricci
#print axioms PseudoRiemannian.ppWave_scalarCurvature_zero
#print axioms PseudoRiemannian.ppWave_vacuum_iff
#print axioms PseudoRiemannian.ppWave_kretschmann_zero
#print axioms PseudoRiemannian.ppWave_gaussBonnetDensity_zero
#print axioms PseudoRiemannian.planeWave_einstein_zero
#print axioms PseudoRiemannian.planeWave_riemann_nonzero

-- v0.3.0 Axiom Audit (Riccati Caustic Blow-Up, Full ADM Shift, Multi-Chart Atlas)
#print axioms PseudoRiemannian.riccati_no_extension_past_caustic
#print axioms PseudoRiemannian.MetricField.timelike_caustic_bound_of_sec
#print axioms PseudoRiemannian.MetricField.timelike_caustic_bound_of_sec_4d
#print axioms PseudoRiemannian.MetricField.null_caustic_bound_of_nec
#print axioms PseudoRiemannian.MetricField.null_caustic_bound_of_nec_4d
#print axioms PseudoRiemannian.ADMMetric.admMatrix_det
#print axioms PseudoRiemannian.ADMMetric.toMetricField_inv
#print axioms PseudoRiemannian.ADMMetric.adm_volDensity
#print axioms PseudoRiemannian.ADMMetric.lieDerivShift_eq_covDeriv_sum
#print axioms PseudoRiemannian.LapseMetric.toADMMetric_extCurv
#print axioms PseudoRiemannian.ChartTransition.kretschmann_eq
#print axioms PseudoRiemannian.ChartTransition.gaussBonnetDensity_eq
#print axioms PseudoRiemannian.ChartTransition.einstein_field_eq_iff
#print axioms PseudoRiemannian.MetricAtlas.gaussBonnetDensity_wellDefined

-- v0.4.0 Axiom Audit (Atlas Integration, Full ADM Dynamics & Variations, Trapped Null Pairs & Chart-Level Congruence Breakdown)
#print axioms PseudoRiemannian.ChartTransition.volDensity_eq
#print axioms PseudoRiemannian.ChartTransition.integral_volDensity_eq
#print axioms PseudoRiemannian.ChartTransition.integral_einsteinHilbert_eq
#print axioms PseudoRiemannian.ChartTransition.integral_gaussBonnet_eq
#print axioms PseudoRiemannian.atlasIntegral_eq_of_partitionOfUnity
#print axioms PseudoRiemannian.atlasIntegral_einsteinHilbert_eq_of_partitionOfUnity
#print axioms PseudoRiemannian.atlasIntegral_gaussBonnet_eq_of_partitionOfUnity
#print axioms PseudoRiemannian.atlasIntegral_divVector_eq_zero
#print axioms PseudoRiemannian.MetricFamily.firstVariation_ehBox_of_vanish_boundary
#print axioms PseudoRiemannian.ADMMetric.adm_christoffel_0_ij
#print axioms PseudoRiemannian.ADMMetric.gauss_equation
#print axioms PseudoRiemannian.ADMMetric.codazzi_equation
#print axioms PseudoRiemannian.ADMMetric.hamiltonian_constraint
#print axioms PseudoRiemannian.ADMMetric.momentum_constraint
#print axioms PseudoRiemannian.ADMFamily.adm_palatiniFace_eq
#print axioms PseudoRiemannian.ADMFamily.eh_add_ghy_faceVariation
#print axioms PseudoRiemannian.ADMFamily.york_split_4d
#print axioms PseudoRiemannian.ADMFamily.eh_add_yorkGHY_faceVariation_4d
#print axioms PseudoRiemannian.OrthonormalCoframe.futureCausal_add_isCausal
#print axioms PseudoRiemannian.MetricField.timelike_congruence_breakdown_of_sec_4d
#print axioms PseudoRiemannian.MetricField.null_pair_congruence_breakdown_of_nec_4d
#print axioms PseudoRiemannian.schwarzschild_interior_trapped_null_pair
#print axioms PseudoRiemannian.schwarzschildNull_integral_curve_bound
#print axioms PseudoRiemannian.flrw_caustic_bound_of_sec
#print axioms PseudoRiemannian.kerrMetric_val_03
#print axioms PseudoRiemannian.MetricField.IsTrappedNullPair.ne

-- Concrete instances of the focusing theorems (Matter/EnergyConditions/FocusingInstances.lean)
#print axioms PseudoRiemannian.MetricField.congruenceVorticity_eq_zero_of_closed
#print axioms PseudoRiemannian.MetricField.timelike_congruence_breakdown_of_sec_4d_onDomain
#print axioms PseudoRiemannian.MetricField.null_pair_congruence_breakdown_of_nec_onDomain
#print axioms PseudoRiemannian.MetricField.null_pair_congruence_breakdown_of_nec_4d_onDomain
#print axioms PseudoRiemannian.DiagonalMetric.permCoframe
#print axioms PseudoRiemannian.flrwComoving_vorticity_zero
#print axioms PseudoRiemannian.flrw_timelike_congruence_breakdown
#print axioms PseudoRiemannian.coastingFLRW_timelike_congruence_breakdown
#print axioms PseudoRiemannian.coastingFLRW_comoving_worldline
#print axioms PseudoRiemannian.schwarzschildCoframe
#print axioms PseudoRiemannian.schwarzschildCoframe_interior_e0
#print axioms PseudoRiemannian.schwarzschild_interior_null_pair_breakdown
#print axioms PseudoRiemannian.schwarzschildRadialNullCurve_zero
#print axioms PseudoRiemannian.schwarzschildRadialNullCurve_integral
#print axioms PseudoRiemannian.schwarzschild_interior_null_pair_nonvacuous

-- Reviewer's index (PseudoRiemannian/MainResults.lean)
#print axioms PseudoRiemannian.main_partialDeriv_comm
#print axioms PseudoRiemannian.main_contracted_bianchi
#print axioms PseudoRiemannian.main_connForm_unique
#print axioms PseudoRiemannian.main_curvForm_eq_riemann
#print axioms PseudoRiemannian.main_einstein_field_eq_iff
#print axioms PseudoRiemannian.main_kretschmann_wellDefined
#print axioms PseudoRiemannian.main_integral_volDensity_eq
#print axioms PseudoRiemannian.main_schwarzschild_vacuum
#print axioms PseudoRiemannian.main_schwarzschild_kretschmann
#print axioms PseudoRiemannian.main_kerr_vacuum
#print axioms PseudoRiemannian.main_kerr_kretschmann
#print axioms PseudoRiemannian.main_reissnerNordstrom_einstein
#print axioms PseudoRiemannian.main_deSitter_einstein
#print axioms PseudoRiemannian.main_kasner_vacuum
#print axioms PseudoRiemannian.main_planeWave_riemann_nonzero
#print axioms PseudoRiemannian.main_flrw_friedmann
#print axioms PseudoRiemannian.main_gauss_equation
#print axioms PseudoRiemannian.main_codazzi_equation
#print axioms PseudoRiemannian.main_adm_hamiltonian_constraint
#print axioms PseudoRiemannian.main_adm_momentum_constraint
#print axioms PseudoRiemannian.main_atlasIntegral_divVector_eq_zero
#print axioms PseudoRiemannian.main_pfaffianDensity_eq_det_mul_gaussBonnet
#print axioms PseudoRiemannian.main_chernGaussBonnet_box
#print axioms PseudoRiemannian.main_raychaudhuri_focusing_of_sec
#print axioms PseudoRiemannian.main_timelike_congruence_breakdown_of_sec_4d
#print axioms PseudoRiemannian.main_null_pair_congruence_breakdown_of_nec_4d
#print axioms PseudoRiemannian.main_flrw_caustic_bound_of_sec
#print axioms PseudoRiemannian.main_schwarzschild_interior_trapped_null_pair
#print axioms PseudoRiemannian.main_schwarzschild_interior_null_pair_breakdown
#print axioms PseudoRiemannian.main_coastingFLRW_timelike_congruence_breakdown

-- Worked example: Schwarzschild in ingoing Eddington-Finkelstein coordinates (Examples/AddYourOwnMetric.lean)
#print axioms PseudoRiemannian.IngoingEF.efMatrix_det
#print axioms PseudoRiemannian.IngoingEF.efMetric_isSmooth
#print axioms PseudoRiemannian.IngoingEF.jacobian_efToSchwarzschild
#print axioms PseudoRiemannian.IngoingEF.efTransition
#print axioms PseudoRiemannian.IngoingEF.schwarzschildExterior_subset_overlap
#print axioms PseudoRiemannian.IngoingEF.efMetric_einstein_zero
#print axioms PseudoRiemannian.IngoingEF.efMetric_ricci_zero
#print axioms PseudoRiemannian.IngoingEF.efMetric_scalarCurvature_zero
#print axioms PseudoRiemannian.IngoingEF.efMetric_kretschmann
#print axioms PseudoRiemannian.IngoingEF.horizon_mem_efDomain
#print axioms PseudoRiemannian.IngoingEF.efMetric_horizon

-- KerrSpecification
#print axioms PseudoRiemannian.kerrMetric_eq_boyerLindquist
#print axioms PseudoRiemannian.kerrMetric_det
#print axioms PseudoRiemannian.kerrDomain_zero_inter_schwarzschildDomain
#print axioms PseudoRiemannian.isOpen_schwarzschildExterior
#print axioms PseudoRiemannian.kerrMetric_zero_eq_schwarzschild
#print axioms PseudoRiemannian.kerr_christoffel_zero_spin
#print axioms PseudoRiemannian.kerr_riemann_zero_spin
#print axioms PseudoRiemannian.kerr_kretschmann_zero_spin

-- KerrInvariants
#print axioms PseudoRiemannian.OrthonormalCoframe.frameRiemannLower_eq_of_curvFormLower
#print axioms PseudoRiemannian.kerr_frameRiemannLower_eq
#print axioms PseudoRiemannian.kerr_pontryagin
#print axioms PseudoRiemannian.kerr_curv_modulus_sq
#print axioms PseudoRiemannian.kerr_kretschmann_eq_curv
#print axioms PseudoRiemannian.kerr_kretschmann_sq_add_pontryagin_sq
#print axioms PseudoRiemannian.kerr_curvature_tendsto_atTop
#print axioms PseudoRiemannian.kerr_invariants_on_cancellation_locus
#print axioms PseudoRiemannian.kerr_riemannLower_nonzero
#print axioms PseudoRiemannian.kerr_zero_kretschmann_nonflat

-- KerrDual
#print axioms PseudoRiemannian.lorentzLeftDual_eq_leviCivita4
#print axioms PseudoRiemannian.lorentzLeftDual_twice
#print axioms PseudoRiemannian.kerr_cancellation_path

-- KerrMixedInvariant
#print axioms PseudoRiemannian.MetricField.gaussBonnetDensity_eq_kretschmann_of_ricci_zero
#print axioms PseudoRiemannian.kerr_gaussBonnetDensity_eq_kretschmann
#print axioms PseudoRiemannian.kerrMixedInvariant_def
#print axioms PseudoRiemannian.kerrMixedInvariant_eq
#print axioms PseudoRiemannian.mixedSextic_mul
#print axioms PseudoRiemannian.mixedSextic_mul_tan
#print axioms PseudoRiemannian.mixedSextic_one_eq
#print axioms PseudoRiemannian.exists_cos_sub_mul_sin_neg
#print axioms PseudoRiemannian.cos_sub_mul_sin_pos
#print axioms PseudoRiemannian.exists_mixedSextic_one_neg
#print axioms PseudoRiemannian.mixedSextic_one_pos
#print axioms PseudoRiemannian.mixedCriterion_iff_phase
#print axioms PseudoRiemannian.mixedCriterion_iff_sin_lt
#print axioms PseudoRiemannian.le_kerrOuterHorizon
#print axioms PseudoRiemannian.kerrDelta_outerHorizon
#print axioms PseudoRiemannian.kerrDelta_pos_of_outerHorizon_lt
#print axioms PseudoRiemannian.kerrOuterHorizon_lt_of_mem
#print axioms PseudoRiemannian.sin_two_mul_arctan_outerHorizon
#print axioms PseudoRiemannian.kerr_mixedInvariant_exterior_neg_iff
#print axioms PseudoRiemannian.kerrMixedInvariant_pos_of_not_criterion
#print axioms PseudoRiemannian.kerr_mixedInvariant_exterior_neg_iff_threshold
#print axioms PseudoRiemannian.kerrMixedInvariant_pos_of_le_threshold
#print axioms PseudoRiemannian.kerrMixedInvariant_pos_at_threshold
#print axioms PseudoRiemannian.kerrMixedThreshold_zero
#print axioms PseudoRiemannian.kerrMixedThreshold_one
#print axioms PseudoRiemannian.kerr_kretschmann_exterior_neg_iff
#print axioms PseudoRiemannian.mixedSextic_neg
#print axioms PseudoRiemannian.exists_cos_sub_mul_sin_neg_of_nonneg
#print axioms PseudoRiemannian.exists_cos_sub_mul_sin_neg_of_nonpos
#print axioms PseudoRiemannian.cos_sub_mul_sin_nonneg
#print axioms PseudoRiemannian.cos_sub_mul_sin_eq_zero_iff
#print axioms PseudoRiemannian.cos_sub_mul_sin_pos_of_mul_nonpos
#print axioms PseudoRiemannian.exists_mixedSextic_one_neg_of_nonneg
#print axioms PseudoRiemannian.mixedSextic_one_nonneg
#print axioms PseudoRiemannian.mixedSextic_one_eq_zero_iff
#print axioms PseudoRiemannian.mixedSextic_one_pos_of_mul_nonpos
#print axioms PseudoRiemannian.mixedCriterion_iff'
#print axioms PseudoRiemannian.mixedThreshold_phase_eq_iff
#print axioms PseudoRiemannian.mixedSecondThreshold_phase_le_iff
#print axioms PseudoRiemannian.kerrMixedThreshold_pos
#print axioms PseudoRiemannian.kerrMixedThreshold_le_half
#print axioms PseudoRiemannian.kerrMixedThreshold_lt_of_abs_lt
#print axioms PseudoRiemannian.kerrMixedThreshold_strictAntiOn
#print axioms PseudoRiemannian.kerrMixedThreshold_cubic
#print axioms PseudoRiemannian.tendsto_kerrMixedThreshold_atTop
#print axioms PseudoRiemannian.kerrMixedThreshold_le_secondThreshold
#print axioms PseudoRiemannian.kerrOuterHorizon_pos
#print axioms PseudoRiemannian.kerrMixedInvariant_pos_of_spin_zero
#print axioms PseudoRiemannian.kerr_mixedInvariant_exterior_neg_iff'
#print axioms PseudoRiemannian.kerr_gaussBonnet_add_pontryagin_eq
#print axioms PseudoRiemannian.kerr_gaussBonnet_add_pontryagin_exterior_neg_iff
#print axioms PseudoRiemannian.kerr_gaussBonnet_add_pontryagin_exterior_neg_iff_threshold
#print axioms PseudoRiemannian.kerr_gaussBonnet_add_pontryagin_pos_of_le_threshold
#print axioms PseudoRiemannian.mixedSextic_nonneg_of_le_threshold
#print axioms PseudoRiemannian.mixedSextic_nonneg_of_not_criterion
#print axioms PseudoRiemannian.mixedSextic_eq_zero_iff_of_le_threshold
#print axioms PseudoRiemannian.mixedSextic_pos_of_lt_threshold
#print axioms PseudoRiemannian.mixedSextic_pos_of_le_threshold_of_not_pole
#print axioms PseudoRiemannian.mixedSextic_outerHorizon_eq_zero_of_nonneg
#print axioms PseudoRiemannian.mixedSextic_outerHorizon_eq_zero_of_nonpos
#print axioms PseudoRiemannian.exists_kerrMixedInvariant_neg_of_nonneg
#print axioms PseudoRiemannian.exists_kerrMixedInvariant_neg_of_nonpos
#print axioms PseudoRiemannian.exists_kerrMixedInvariant_neg_cos_pos
#print axioms PseudoRiemannian.kerrMixedInvariant_pos_of_mul_nonpos
#print axioms PseudoRiemannian.kerrMixedInvariant_pos_of_cos_nonpos
#print axioms PseudoRiemannian.isOpen_kerrMixedInvariant_neg

-- MathlibBridge
#print axioms PseudoRiemannian.MetricField.leviCivitaConnection_inner_eq_christoffelLower
#print axioms PseudoRiemannian.MetricField.leviCivitaConnection_eq_christoffel
#print axioms PseudoRiemannian.MetricField.leviCivitaConnection_eq_covDerivVector

-- MathlibBridgeMetric
#print axioms PseudoRiemannian.MetricField.isContMDiffRiemannianBundle
#print axioms PseudoRiemannian.MetricField.inner_coord_eq_val
#print axioms PseudoRiemannian.MetricField.induced_leviCivitaConnection_eq_christoffel
#print axioms PseudoRiemannian.MetricField.induced_leviCivitaConnection_eq_covDerivVector

-- MathlibBridgeLocal
#print axioms PseudoRiemannian.MetricField.exists_positive_extension
#print axioms PseudoRiemannian.MetricField.exists_local_leviCivitaConnection

-- Programme B: hidden symmetries (Killing tensors, principal tensor tower, Carter constant)
#print axioms PseudoRiemannian.hasDerivAt_comp_curve'
#print axioms PseudoRiemannian.hasDerivAt_curveVel'
#print axioms PseudoRiemannian.const_on_convex_of_hasDerivAt_zero'
#print axioms PseudoRiemannian.MetricField.hasDerivAt_killingTensorInner_eq_cubic
#print axioms PseudoRiemannian.MetricField.cubic_covDeriv_eq_zero_of_isKillingTensorAt
#print axioms PseudoRiemannian.MetricField.hasDerivAt_killingTensorInner_zero
#print axioms PseudoRiemannian.MetricField.killingTensorInner_const
#print axioms PseudoRiemannian.MetricField.isKillingTensorAt_metric
#print axioms PseudoRiemannian.MetricField.IsKillingTensorAt.add_smul
#print axioms PseudoRiemannian.MetricField.sum_christoffel_mul_of_lower
#print axioms PseudoRiemannian.MetricField.covDerivTensor02_eq_lower
#print axioms PseudoRiemannian.MetricField.covDerivTensor02_kySquare
#print axioms PseudoRiemannian.MetricField.IsKillingYanoAt.isKillingTensorAt_kySquare
#print axioms PseudoRiemannian.MetricField.IsClosedCKYAt.sum_inv_covDeriv
#print axioms PseudoRiemannian.MetricField.twoFormSq_eq_trace
#print axioms PseudoRiemannian.MetricField.differentiableAt_kySquare
#print axioms PseudoRiemannian.MetricField.partialDeriv_trace_eq_covDeriv
#print axioms PseudoRiemannian.MetricField.covDerivTensor02_sub
#print axioms PseudoRiemannian.MetricField.IsClosedCKYAt.isKillingTensorAt_cckyKillingTensor
#print axioms PseudoRiemannian.MetricField.covDerivTensor02_antisymm_of_isAntisymmOn
#print axioms PseudoRiemannian.MetricField.IsKillingYanoAt.covDerivTensor02_swap13
#print axioms PseudoRiemannian.MetricField.IsKillingYanoAt.hasDerivAt_contract_curveVel
#print axioms PseudoRiemannian.MetricField.covDerivCovector_lowerVecField
#print axioms PseudoRiemannian.MetricField.covDerivTensor02_mul_covector
#print axioms PseudoRiemannian.MetricField.covDerivTensor02_add
#print axioms PseudoRiemannian.MetricField.IsKillingAt.isKillingTensorAt_symmProd
#print axioms PseudoRiemannian.carterG_isSymm
#print axioms PseudoRiemannian.carterG_mul_inv
#print axioms PseudoRiemannian.carterG_det
#print axioms PseudoRiemannian.isOpen_carterDomain
#print axioms PseudoRiemannian.carterMetric_val
#print axioms PseudoRiemannian.carterMetric_domain
#print axioms PseudoRiemannian.carterMetric_val_00
#print axioms PseudoRiemannian.carterMetric_val_03
#print axioms PseudoRiemannian.carterMetric_val_33
#print axioms PseudoRiemannian.carterMetric_val_11
#print axioms PseudoRiemannian.carterMetric_val_22
#print axioms PseudoRiemannian.carterMetric_det
#print axioms PseudoRiemannian.carterMetric_inv
#print axioms PseudoRiemannian.carterMetric_isSmooth
#print axioms PseudoRiemannian.partialDeriv_fun_ry
#print axioms PseudoRiemannian.carterG_hasDerivAt_r
#print axioms PseudoRiemannian.carterG_hasDerivAt_y
#print axioms PseudoRiemannian.carterMetric_partialDeriv
#print axioms PseudoRiemannian.carterMetric_christoffelLower
#print axioms PseudoRiemannian.carterMetric_isKillingAt_tau
#print axioms PseudoRiemannian.carterMetric_isKillingAt_psi
#print axioms PseudoRiemannian.contDiff_carterKerrX
#print axioms PseudoRiemannian.contDiff_carterKerrY
#print axioms PseudoRiemannian.contDiff_carterKerrNewmanX
#print axioms PseudoRiemannian.contDiff_carterKerrNUTAdSX
#print axioms PseudoRiemannian.contDiff_carterKerrNUTAdSY
#print axioms PseudoRiemannian.carterH_antisymm
#print axioms PseudoRiemannian.carterF_antisymm
#print axioms PseudoRiemannian.carterK_symm
#print axioms PseudoRiemannian.carterG_mul_HMix
#print axioms PseudoRiemannian.carterG_mul_FMix
#print axioms PseudoRiemannian.carterG_mul_KMix
#print axioms PseudoRiemannian.carter_ccky_alg
#print axioms PseudoRiemannian.carter_ky_alg
#print axioms PseudoRiemannian.carter_killing_alg
#print axioms PseudoRiemannian.carter_kySquare_alg
#print axioms PseudoRiemannian.carter_kySquare_principal_alg
#print axioms PseudoRiemannian.carter_principal_sq_alg
#print axioms PseudoRiemannian.carterHMix_mul_self
#print axioms PseudoRiemannian.carterH2_quadratic
#print axioms PseudoRiemannian.partialDeriv_fun_ry_of_deriv
#print axioms PseudoRiemannian.carterPrincipal_partialDeriv
#print axioms PseudoRiemannian.carterKY_partialDeriv
#print axioms PseudoRiemannian.carterPrincipal_eq_exteriorDeriv
#print axioms PseudoRiemannian.carterK_hasDerivAt_r
#print axioms PseudoRiemannian.carterK_hasDerivAt_y
#print axioms PseudoRiemannian.differentiableAt_carterKilling
#print axioms PseudoRiemannian.carterKilling_partialDeriv
#print axioms PseudoRiemannian.carterMetric_covDerivTensor02
#print axioms PseudoRiemannian.carterMetric_isClosedCKYAt_principal
#print axioms PseudoRiemannian.carterMetric_isKillingYanoAt
#print axioms PseudoRiemannian.carterMetric_isKillingTensorAt
#print axioms PseudoRiemannian.carterKilling_eq_kySquare
#print axioms PseudoRiemannian.carterMetric_principal_sq
#print axioms PseudoRiemannian.carterKilling_eq_kySquare_principal
#print axioms PseudoRiemannian.carterMetric_inv_mul_principal
#print axioms PseudoRiemannian.carterMetric_principal_quartic
#print axioms PseudoRiemannian.carterMetric_isSmooth_one
#print axioms PseudoRiemannian.carterMetric_carterConstant_const
#print axioms PseudoRiemannian.carterMetric_energy_const
#print axioms PseudoRiemannian.carterMetric_angularMomentum_const
#print axioms PseudoRiemannian.carterKerrMetric_isClosedCKYAt_principal
#print axioms PseudoRiemannian.carterKerrMetric_isKillingYanoAt
#print axioms PseudoRiemannian.carterKerrMetric_isKillingTensorAt
#print axioms PseudoRiemannian.carterKerrMetric_carterConstant_const
#print axioms PseudoRiemannian.CarterKerr.rcD_mul
#print axioms PseudoRiemannian.CarterKerr.covGen_mul
#print axioms PseudoRiemannian.CarterKerr.cyc_poly
#print axioms PseudoRiemannian.CarterKerr.sum_gT_mul_lT
#print axioms PseudoRiemannian.CarterKerr.kT_symm
#print axioms PseudoRiemannian.CarterKerr.hasDerivAt_gT_r
#print axioms PseudoRiemannian.CarterKerr.hasDerivAt_gT_c
#print axioms PseudoRiemannian.CarterKerr.hasDerivAt_kT_r
#print axioms PseudoRiemannian.CarterKerr.hasDerivAt_kT_c
#print axioms PseudoRiemannian.CarterKerr.sigma_ne
#print axioms PseudoRiemannian.CarterKerr.delta_ne
#print axioms PseudoRiemannian.CarterKerr.val_eq
#print axioms PseudoRiemannian.CarterKerr.partialDeriv_rc
#print axioms PseudoRiemannian.CarterKerr.differentiableAt_gT
#print axioms PseudoRiemannian.CarterKerr.differentiableAt_kT
#print axioms PseudoRiemannian.CarterKerr.partialDeriv_val
#print axioms PseudoRiemannian.CarterKerr.partialDeriv_carter
#print axioms PseudoRiemannian.kerrCarterTensor_symm
#print axioms PseudoRiemannian.kerrCarterTensor_eq
#print axioms PseudoRiemannian.kerr_sum_val_mul_carterMixed
#print axioms PseudoRiemannian.kerr_isKillingTensorAt_carter
#print axioms PseudoRiemannian.differentiableAt_kerrCarterTensor
#print axioms PseudoRiemannian.kerr_carterConstant_const
#print axioms PseudoRiemannian.kerrMetric_isSmooth_one
#print axioms PseudoRiemannian.kerr_time_isKillingAt
#print axioms PseudoRiemannian.kerr_phi_isKillingAt
#print axioms PseudoRiemannian.kerr_energy_const
#print axioms PseudoRiemannian.kerr_angularMomentum_const
#print axioms PseudoRiemannian.kerrCarterTensor_quadratic_eq
#print axioms PseudoRiemannian.kerr_carterConstant_momentum_const
#print axioms PseudoRiemannian.kerr_carterConstant_zero_spin
#print axioms PseudoRiemannian.kerr_radial_separation
#print axioms PseudoRiemannian.kerr_polar_separation
#print axioms PseudoRiemannian.kerrCarterQuad_nonneg
#print axioms PseudoRiemannian.kerr_phi_separation
#print axioms PseudoRiemannian.kerr_t_separation
#print axioms PseudoRiemannian.kerrCarterQuad_zero_spin
#print axioms PseudoRiemannian.partialDeriv_quadForm4
#print axioms PseudoRiemannian.partialDeriv_linForm4
#print axioms PseudoRiemannian.kerrIntegralJacobian_det
#print axioms PseudoRiemannian.hasDerivAt_kerrRadialPotential
#print axioms PseudoRiemannian.bardeen_critical
#print axioms PseudoRiemannian.kerrCarterMatrix_eq_kerrCarterTensor
#print axioms PseudoRiemannian.kerrCarterQuad_eq_killingTensorInner
#print axioms PseudoRiemannian.kerrEnergy_eq_killingInner
#print axioms PseudoRiemannian.kerrAngMom_eq_killingInner
#print axioms PseudoRiemannian.kerrMassSq_eq_curveNormSq
#print axioms PseudoRiemannian.kerr_constants_of_motion
#print axioms PseudoRiemannian.kerr_radial_equation
#print axioms PseudoRiemannian.kerr_polar_equation
-- KerrGradientInvariants (Programme C)
#print axioms PseudoRiemannian.MetricField.gradInner_self
#print axioms PseudoRiemannian.MetricField.gradInner_comm
#print axioms PseudoRiemannian.MetricField.inv_apply_of_col
#print axioms PseudoRiemannian.kerrMetric_val_col_one
#print axioms PseudoRiemannian.kerrMetric_val_col_two
#print axioms PseudoRiemannian.kerrMetric_inv_row_one
#print axioms PseudoRiemannian.kerrMetric_inv_row_two
#print axioms PseudoRiemannian.kerr_gradInner_of_stationary_axisymmetric
#print axioms PseudoRiemannian.kerrZeta_re
#print axioms PseudoRiemannian.kerrZeta_im
#print axioms PseudoRiemannian.kerrZeta_normSq
#print axioms PseudoRiemannian.kerrZeta_ne_zero
#print axioms PseudoRiemannian.kerr_curv_complex
#print axioms PseudoRiemannian.kerrF_eq_sq
#print axioms PseudoRiemannian.kerr_kretschmann_eq_re
#print axioms PseudoRiemannian.kerr_pontryagin_eq_im
#print axioms PseudoRiemannian.kerrFDeriv_normSq
#print axioms PseudoRiemannian.kerrFDeriv_re
#print axioms PseudoRiemannian.kerrFDeriv_im
#print axioms PseudoRiemannian.hasDerivAt_kerrF_r
#print axioms PseudoRiemannian.hasDerivAt_kerrF_th
#print axioms PseudoRiemannian.partialDeriv_zero_kretschmann
#print axioms PseudoRiemannian.partialDeriv_three_kretschmann
#print axioms PseudoRiemannian.partialDeriv_zero_pontryagin
#print axioms PseudoRiemannian.partialDeriv_three_pontryagin
#print axioms PseudoRiemannian.partialDeriv_one_kretschmann
#print axioms PseudoRiemannian.partialDeriv_one_pontryagin
#print axioms PseudoRiemannian.partialDeriv_two_kretschmann
#print axioms PseudoRiemannian.partialDeriv_two_pontryagin
#print axioms PseudoRiemannian.kerrFDeriv_re_sq_add_im_sq
#print axioms PseudoRiemannian.kerr_gradInner_kretschmann_self
#print axioms PseudoRiemannian.kerr_gradInner_pontryagin_self
#print axioms PseudoRiemannian.kerr_gradInner_kretschmann_pontryagin
#print axioms PseudoRiemannian.kerr_gradInner_sum
#print axioms PseudoRiemannian.kerrDelta_sub_eq
#print axioms PseudoRiemannian.kerr_gradInner_diff
#print axioms PseudoRiemannian.kerr_gradInner_cross
#print axioms PseudoRiemannian.kerr_gradInner_complex
#print axioms PseudoRiemannian.kerrGram_def
#print axioms PseudoRiemannian.kerr_gradGram
#print axioms PseudoRiemannian.kerr_gradGram_eq_numerator
#print axioms PseudoRiemannian.kerr_gradGram_pos
#print axioms PseudoRiemannian.kerr_gradGram_eq_zero_iff
#print axioms PseudoRiemannian.kerr_gradGram_spin_zero
#print axioms PseudoRiemannian.kerr_gradInner_kretschmann_self_spin_zero
#print axioms PseudoRiemannian.kerr_gradNull_iff_ergosurface
#print axioms PseudoRiemannian.kerrGramNumerator_eq_zero_iff
#print axioms PseudoRiemannian.kerrDelta_eq_zero_iff
#print axioms PseudoRiemannian.kerrDelta_pos_of_superextremal
#print axioms PseudoRiemannian.kerrGramNumerator_extremal
#print axioms PseudoRiemannian.kerrGramNumerator_extremal_nonneg
#print axioms PseudoRiemannian.kerrGramNumerator_neg_between
#print axioms PseudoRiemannian.MetricField.gradInner_eq_dotProduct
#print axioms PseudoRiemannian.ChartTransition.gradInner_eq
#print axioms PseudoRiemannian.ChartTransition.gradGram_eq
#print axioms PseudoRiemannian.kerr_gradGram_eq_closed
#print axioms PseudoRiemannian.continuous_kerrSigma_coord
#print axioms PseudoRiemannian.continuous_kerrDelta_coord
#print axioms PseudoRiemannian.continuousAt_kerrGramClosed
#print axioms PseudoRiemannian.kerr_gradGram_tendsto_closed
#print axioms PseudoRiemannian.kerrDelta_nonneg_of_mem_closure
#print axioms PseudoRiemannian.mem_closure_kerrDomain
#print axioms PseudoRiemannian.kerr_gradGram_detects_horizon
#print axioms PseudoRiemannian.continuousAt_kerrGramRT
#print axioms PseudoRiemannian.kerrGramRT_eq_zero_iff
#print axioms PseudoRiemannian.kerrGramRT_eq_mul
#print axioms PseudoRiemannian.kerrGramRT_pos_iff
#print axioms PseudoRiemannian.kerrGramRT_neg_iff
#print axioms PseudoRiemannian.kerr_gradGram_tendsto_of_coords
#print axioms PseudoRiemannian.kerr_gradGram_div_delta_tendsto
#print axioms PseudoRiemannian.kerr_gradGram_div_sub_rPlus_tendsto
#print axioms PseudoRiemannian.kerr_gradGram_div_sq_extremal_tendsto
#print axioms PseudoRiemannian.closure_kerrDomain
#print axioms PseudoRiemannian.kerr_gradGram_detects_horizon_closure
#print axioms PseudoRiemannian.kerr_gradGram_order_coeff_pos
#print axioms PseudoRiemannian.kerrDelta_root_ne_M
#print axioms PseudoRiemannian.kerr_gradGram_div_sub_root_tendsto
#print axioms PseudoRiemannian.hasDerivAt_kerrGramRT_of_root
#print axioms PseudoRiemannian.kerrGramRT_simple_zero
#print axioms PseudoRiemannian.kerr_gradGram_tendsto_zero_iff
#print axioms PseudoRiemannian.kerr_gradGram_tendsto_zero_iff_of_coords
#print axioms PseudoRiemannian.kerr_gradGram_of_stationary_axisymmetric
#print axioms PseudoRiemannian.kerr_gradGram_le
#print axioms PseudoRiemannian.kerr_gradGram_tendsto_zero
#print axioms PseudoRiemannian.kerr_ergosurface_witness
-- Programme D: Inextendibility (C^2 endpoint extensions vs curvature-invariant blow-up)
#print axioms PseudoRiemannian.MetricField.continuousOn_riemannLower
#print axioms PseudoRiemannian.MetricField.continuousOn_riemann
#print axioms PseudoRiemannian.MetricField.continuousOn_inv
#print axioms PseudoRiemannian.MetricField.continuousOn_riemannUpper
#print axioms PseudoRiemannian.MetricField.continuousOn_kretschmann
#print axioms PseudoRiemannian.MetricField.continuousOn_ricci
#print axioms PseudoRiemannian.MetricField.continuousOn_scalarCurvature
#print axioms PseudoRiemannian.ScalarInvariant.tendsto_of_extension
#print axioms PseudoRiemannian.ScalarInvariant.isBoundedUnder_of_extension
#print axioms PseudoRiemannian.ScalarInvariant.isEmpty_extension_of_not_isBoundedUnder
#print axioms PseudoRiemannian.ScalarInvariant.isEmpty_extension_of_tendsto_abs_atTop
#print axioms PseudoRiemannian.ScalarInvariant.isEmpty_extension_of_tendsto_atTop
#print axioms PseudoRiemannian.isEmpty_C2EndpointExtension_of_kretschmann_tendsto_atTop

-- Programme D: KerrGeodesics (explicit principal null geodesics, ring at finite affine parameter)
#print axioms PseudoRiemannian.MetricField.isGeodesicAt_of_lowered
#print axioms PseudoRiemannian.kerrMetric_isSmooth
#print axioms PseudoRiemannian.kerr_partialDeriv_val
#print axioms PseudoRiemannian.kerr_principalNull_isGeodesicAt
#print axioms PseudoRiemannian.kerr_principalNull_curveNormSq
#print axioms PseudoRiemannian.kerrDelta_pos_of_lt
#print axioms PseudoRiemannian.kerrEquatorialPN_mem
#print axioms PseudoRiemannian.kerr_equatorial_principal_null_geodesic
#print axioms PseudoRiemannian.kerrEquatorialPN_sigma_tendsto_zero
#print axioms PseudoRiemannian.kerrEquatorialPN_kretschmann
#print axioms PseudoRiemannian.kerrEquatorialPN_pontryagin
#print axioms PseudoRiemannian.kerrEquatorialPN_kretschmann_tendsto_atTop
#print axioms PseudoRiemannian.kerrEquatorialPN_KP_tendsto_atTop
#print axioms PseudoRiemannian.kerr_no_C2_extension_of_sigma_tendsto_zero
#print axioms PseudoRiemannian.kerr_equatorial_principal_null_no_C2_extension
#print axioms PseudoRiemannian.kerr_equatorial_principal_null_no_C2_extension_of_K
#print axioms PseudoRiemannian.kerr_ring_reached_at_finite_affine_parameter
#print axioms PseudoRiemannian.kerrFrameR_principal_tidal
#print axioms PseudoRiemannian.kerrFrameR_principal_lnln
#print axioms PseudoRiemannian.kerr_frameRiemannLower_principal_tidal
-- Programme E: Maxwell/Basic
#print axioms PseudoRiemannian.faraday_antisymm
#print axioms PseudoRiemannian.faraday_self
#print axioms PseudoRiemannian.faraday_bianchi
#print axioms PseudoRiemannian.faraday_gauge
#print axioms PseudoRiemannian.MetricField.covDerivTensor02_cyclic
#print axioms PseudoRiemannian.MetricField.covDerivTensor02_faraday_cyclic
#print axioms PseudoRiemannian.MetricField.faradayUp_antisymm
#print axioms PseudoRiemannian.MetricField.emStress_congr
#print axioms PseudoRiemannian.MetricField.emStress_symm
#print axioms PseudoRiemannian.MetricField.emStress_gauge
#print axioms PseudoRiemannian.MetricField.volDensity_mul_maxwellDiv
#print axioms PseudoRiemannian.MetricField.sum_inv_mul_quad
#print axioms PseudoRiemannian.MetricField.trace_emStress

-- Programme E: Maxwell/Conservation
#print axioms PseudoRiemannian.MetricField.covDerivTensor20_faradayUp
#print axioms PseudoRiemannian.MetricField.maxwellDiv_eq
#print axioms PseudoRiemannian.MetricField.maxwellDiv_eq_zero_iff
#print axioms PseudoRiemannian.MetricField.covDerivTensor02_quad
#print axioms PseudoRiemannian.MetricField.partialDeriv_sum_inv_mul
#print axioms PseudoRiemannian.MetricField.partialDeriv_fieldSq
#print axioms PseudoRiemannian.MetricField.differentiableAt_fieldSq
#print axioms PseudoRiemannian.MetricField.covDerivTensor02_emStress
#print axioms PseudoRiemannian.MetricField.divTensor02_emStress
#print axioms PseudoRiemannian.MetricField.divTensor02_emStress_eq_zero
#print axioms PseudoRiemannian.MetricField.divTensor02_emStress_faraday
#print axioms PseudoRiemannian.MetricField.IsEinsteinMaxwell.divTensor02_emStress

-- Programme E: Solutions/ReissnerNordstromMaxwell
#print axioms PseudoRiemannian.partialDeriv_comp_coord_of_ne
#print axioms PseudoRiemannian.contDiffOn_rnPotential
#print axioms PseudoRiemannian.contDiffOn_rnPotential_domain
#print axioms PseudoRiemannian.faraday_rnPotential
#print axioms PseudoRiemannian.rn_emStress_eq
#print axioms PseudoRiemannian.rn_einstein_eq_emStress
#print axioms PseudoRiemannian.rn_volDensity
#print axioms PseudoRiemannian.rn_maxwellDiv_eq_zero
#print axioms PseudoRiemannian.rn_faraday_bianchi
#print axioms PseudoRiemannian.rn_isEinsteinMaxwell
#print axioms PseudoRiemannian.rn_divTensor02_emStress

-- Programme E: Maxwell/Frame
#print axioms PseudoRiemannian.OrthonormalCoframe.emStress_eq_frame
#print axioms PseudoRiemannian.leviCivita4Poly_perm
#print axioms PseudoRiemannian.leviCivita4_eq_poly
#print axioms PseudoRiemannian.eq_antisymm6
#print axioms PseudoRiemannian.frameHodge_antisymm6
#print axioms PseudoRiemannian.frameHodge_frameHodge
#print axioms PseudoRiemannian.frameFieldSq_etaL
#print axioms PseudoRiemannian.frameStress_etaL_apply
#print axioms PseudoRiemannian.frameStress_combination
#print axioms PseudoRiemannian.frameStress_electrovac
#print axioms PseudoRiemannian.frameStress_duality_rotation
#print axioms PseudoRiemannian.frameStress_frameHodge
#print axioms PseudoRiemannian.OrthonormalCoframe.emStress_duality_rotation

-- Programme E: Solutions/KerrNewmanMetric
#print axioms PseudoRiemannian.isOpen_knDomain
#print axioms PseudoRiemannian.knCoframeMatrix_det
#print axioms PseudoRiemannian.knCoframeMatrix_det_ne_zero
#print axioms PseudoRiemannian.knMetric_val_03
#print axioms PseudoRiemannian.knMetric_val_00
#print axioms PseudoRiemannian.knMetric_val_11
#print axioms PseudoRiemannian.knMetric_val_22
#print axioms PseudoRiemannian.knMetric_val_33
#print axioms PseudoRiemannian.contDiffOn_sqrt_knSigma
#print axioms PseudoRiemannian.contDiffOn_sqrt_knDelta
#print axioms PseudoRiemannian.knCoframe_isSmooth
#print axioms PseudoRiemannian.knDelta_charge_zero
#print axioms PseudoRiemannian.knDomain_charge_zero
#print axioms PseudoRiemannian.knCoframeMatrix_charge_zero
#print axioms PseudoRiemannian.knMetric_charge_zero

-- Programme E: Solutions/KerrNewmanTetrad
#print axioms PseudoRiemannian.knSpinConn_metric_compat
#print axioms PseudoRiemannian.hasDerivAt_knDelta_r
#print axioms PseudoRiemannian.hasDerivAt_sqrt_knDelta_r
#print axioms PseudoRiemannian.knSpinConn_cartan_first_structure
#print axioms PseudoRiemannian.kn_connForm_eq

-- Programme E: Solutions/KerrNewman
#print axioms PseudoRiemannian.knFrameR_antisymm_first
#print axioms PseudoRiemannian.knFrameR_antisymm_last
#print axioms PseudoRiemannian.kn_curvFormLower_eq
#print axioms PseudoRiemannian.knFrameR_ricci
#print axioms PseudoRiemannian.kn_ricci_eq
#print axioms PseudoRiemannian.kn_scalarCurvature_zero
#print axioms PseudoRiemannian.kn_einstein_eq_ricci
#print axioms PseudoRiemannian.kn_kretschmann

-- Programme E: Solutions/KerrNewmanLimits
#print axioms PseudoRiemannian.knDelta_zero_spin
#print axioms PseudoRiemannian.knDomain_zero_inter_rnDomain
#print axioms PseudoRiemannian.isOpen_knRNRegion
#print axioms PseudoRiemannian.knMetric_zero_spin_eq_rn
#print axioms PseudoRiemannian.kn_christoffel_zero_spin
#print axioms PseudoRiemannian.kn_riemann_zero_spin
#print axioms PseudoRiemannian.kn_einstein_zero_spin
#print axioms PseudoRiemannian.rnF_charge_zero
#print axioms PseudoRiemannian.rnDomain_charge_zero
#print axioms PseudoRiemannian.reissnerNordstrom_charge_zero
#print axioms PseudoRiemannian.rnPotential_charge_zero
#print axioms PseudoRiemannian.schwarzschild_zero_mass_riemann
#print axioms PseudoRiemannian.kn_trivial_riemann

-- Programme E: Solutions/KerrNewmanMaxwell
#print axioms PseudoRiemannian.contDiffOn_knPotential_of_sigma
#print axioms PseudoRiemannian.contDiffOn_knPotential
#print axioms PseudoRiemannian.partialDeriv_r_th_of_ne
#print axioms PseudoRiemannian.faraday_knPotential
#print axioms PseudoRiemannian.knFieldX_sq_add_knFieldY_sq
#print axioms PseudoRiemannian.frameMaxwellMixed_radial
#print axioms PseudoRiemannian.knMaxwellMixed_eq_poly
#print axioms PseudoRiemannian.knMaxwellMixed_exterior_pos_iff
#print axioms PseudoRiemannian.knFaraday_eq
#print axioms PseudoRiemannian.transpose_mul_antisymm6_mul_apply
#print axioms PseudoRiemannian.faraday_knPotential_frame
#print axioms PseudoRiemannian.kn_emStress_eq
#print axioms PseudoRiemannian.kn_einstein_eq_emStress
#print axioms PseudoRiemannian.knCoframeMatrix_mul_knFrameMatrix
#print axioms PseudoRiemannian.knCoframe_frame
#print axioms PseudoRiemannian.kn_volDensity
#print axioms PseudoRiemannian.OrthonormalCoframe.faradayUp_eq_frame
#print axioms PseudoRiemannian.etaL_mul_antisymm6_mul_etaL
#print axioms PseudoRiemannian.kn_volDensity_mul_faradayUp
#print axioms PseudoRiemannian.kn_maxwellDiv_eq_zero
#print axioms PseudoRiemannian.kn_faraday_bianchi
#print axioms PseudoRiemannian.kn_isEinsteinMaxwell
#print axioms PseudoRiemannian.kn_divTensor02_emStress
#print axioms PseudoRiemannian.knPotential_charge_zero
#print axioms PseudoRiemannian.knPotential_zero_spin
-- Programme F: Fab Four on FLRW (Matter/Horndeski/FabFourFLRW)
#print axioms PseudoRiemannian.Horndeski.fabFour_john_reduction
#print axioms PseudoRiemannian.Horndeski.fabFour_paul_reduction
#print axioms PseudoRiemannian.Horndeski.fabFour_george_reduction
#print axioms PseudoRiemannian.Horndeski.fabFour_ringo_reduction
#print axioms PseudoRiemannian.Horndeski.hasDerivAt_fabFourLagrangian_N
#print axioms PseudoRiemannian.Horndeski.fabFourHamiltonian_vacuum
#print axioms PseudoRiemannian.Horndeski.ringo_hamiltonian_vacuum
#print axioms PseudoRiemannian.Horndeski.fabFourHamiltonian_minkowski
#print axioms PseudoRiemannian.Horndeski.fabFour_no_minkowski_selftuning
#print axioms PseudoRiemannian.Horndeski.fabFourHamiltonian_vacuum_eq_neg_screening
#print axioms PseudoRiemannian.Horndeski.hasDerivAt_vacuumScreening
#print axioms PseudoRiemannian.Horndeski.vacuumScreening_le_of_noPaul
#print axioms PseudoRiemannian.Horndeski.le_vacuumScreening_of_noPaul
#print axioms PseudoRiemannian.Horndeski.hasDerivAt_fabFourLagrangian_adot
#print axioms PseudoRiemannian.Horndeski.fabFour_vacuum_jump_identity
#print axioms PseudoRiemannian.Horndeski.fabFour_vacuum_momentum_jump
#print axioms PseudoRiemannian.Horndeski.john_scalarEL_vacuum
#print axioms PseudoRiemannian.Horndeski.paul_scalarEL_vacuum
#print axioms PseudoRiemannian.Horndeski.george_scalarEL_vacuum
#print axioms PseudoRiemannian.Horndeski.ringo_scalarEL_vacuum
#print axioms PseudoRiemannian.Horndeski.stealth_effective_coupling
#print axioms PseudoRiemannian.Horndeski.stealth_degenerate
#print axioms PseudoRiemannian.Horndeski.stealth_requires_ringo_critical
-- Programme G: Newman–Penrose scalars and Petrov types (NP/)
#print axioms PseudoRiemannian.NP.NullTetrad.invJ_eq_det
#print axioms PseudoRiemannian.NP.NullTetrad.psi2_def
#print axioms PseudoRiemannian.NP.NullTetrad.invI_of_typeD
#print axioms PseudoRiemannian.NP.NullTetrad.invJ_of_typeD
#print axioms PseudoRiemannian.NP.NullTetrad.invI_cube_of_typeD
#print axioms PseudoRiemannian.NP.NullTetrad.invI_cube_of_algSpecial
#print axioms PseudoRiemannian.NP.NullTetrad.invI_invJ_of_typeN
#print axioms PseudoRiemannian.NP.NullTetrad.invI_invJ_of_typeIII
#print axioms PseudoRiemannian.NP.eval4_zero
#print axioms PseudoRiemannian.NP.IsTypeD.algSpecial
#print axioms PseudoRiemannian.NP.IsTypeN.algSpecial
#print axioms PseudoRiemannian.NP.IsTypeIII.algSpecial
#print axioms PseudoRiemannian.NP.IsTypeD.exists_speciality
#print axioms PseudoRiemannian.NP.IsTypeN.exists_speciality
#print axioms PseudoRiemannian.NP.IsTypeO.psi_eq_zero
#print axioms PseudoRiemannian.NP.IsTypeD.not_typeO
#print axioms PseudoRiemannian.NP.IsTypeN.not_typeO
#print axioms PseudoRiemannian.NP.push_toC
#print axioms PseudoRiemannian.NP.push_cconj
#print axioms PseudoRiemannian.NP.bilin_push
#print axioms PseudoRiemannian.NP.eval4_nested
#print axioms PseudoRiemannian.NP.eval4_push
#print axioms PseudoRiemannian.NP.NullTetrad.map_psi0
#print axioms PseudoRiemannian.NP.NullTetrad.map_psi1
#print axioms PseudoRiemannian.NP.NullTetrad.map_psi2
#print axioms PseudoRiemannian.NP.NullTetrad.map_psi3
#print axioms PseudoRiemannian.NP.NullTetrad.map_psi4
#print axioms PseudoRiemannian.NP.NullTetrad.map_invI
#print axioms PseudoRiemannian.NP.NullTetrad.map_invJ
#print axioms PseudoRiemannian.NP.isqrt2_sq
#print axioms PseudoRiemannian.NP.isqrt2_sq_C
#print axioms PseudoRiemannian.NP.std_psi0
#print axioms PseudoRiemannian.NP.std_psi1
#print axioms PseudoRiemannian.NP.std_psi2
#print axioms PseudoRiemannian.NP.std_psi3
#print axioms PseudoRiemannian.NP.std_psi4
#print axioms PseudoRiemannian.MetricField.weyl_eq_riemannLower_of_ricci_zero
#print axioms PseudoRiemannian.MetricField.weylT_eq_riemannT_of_ricci_zero
#print axioms PseudoRiemannian.OrthonormalCoframe.pullForm_frame
#print axioms PseudoRiemannian.OrthonormalCoframe.pull_frame_riemannT
#print axioms PseudoRiemannian.OrthonormalCoframe.frameTetrad_psi0
#print axioms PseudoRiemannian.OrthonormalCoframe.frameTetrad_psi1
#print axioms PseudoRiemannian.OrthonormalCoframe.frameTetrad_psi2
#print axioms PseudoRiemannian.OrthonormalCoframe.frameTetrad_psi3
#print axioms PseudoRiemannian.OrthonormalCoframe.frameTetrad_psi4
#print axioms PseudoRiemannian.kerr_weylT_eq
#print axioms PseudoRiemannian.kerr_pull_weylT
#print axioms PseudoRiemannian.kerr_psi0
#print axioms PseudoRiemannian.kerr_psi1
#print axioms PseudoRiemannian.kerr_psi2
#print axioms PseudoRiemannian.kerr_psi3
#print axioms PseudoRiemannian.kerr_psi4
#print axioms PseudoRiemannian.kerrCurv_mul_cube
#print axioms PseudoRiemannian.kerr_zeta_ne_zero
#print axioms PseudoRiemannian.kerr_psi2_closed
#print axioms PseudoRiemannian.kerr_psi2_normSq
#print axioms PseudoRiemannian.kerr_psi2_ne_zero
#print axioms PseudoRiemannian.kerr_isPetrovD
#print axioms PseudoRiemannian.kerr_kretschmann_sub_I_pontryagin
#print axioms PseudoRiemannian.kerr_invI
#print axioms PseudoRiemannian.kerr_invI_eq
#print axioms PseudoRiemannian.kerr_invJ
#print axioms PseudoRiemannian.kerr_invI_cube
#print axioms PseudoRiemannian.kerr_invI_closed
#print axioms PseudoRiemannian.schwarzschild_weylT_eq_kerr
#print axioms PseudoRiemannian.schwarzschild_isPetrovD
#print axioms PseudoRiemannian.kerr_psi2_zero_spin
#print axioms PseudoRiemannian.ppWave_riemannLower_one
#print axioms PseudoRiemannian.ppWave_riemannLower_third_one
#print axioms PseudoRiemannian.ppWave_riemannLower_0b0d
#print axioms PseudoRiemannian.ppWave_ricci_zero_of_vac
#print axioms PseudoRiemannian.ppWave_weylT_eq
#print axioms PseudoRiemannian.ppWave_psi0
#print axioms PseudoRiemannian.ppWave_psi1
#print axioms PseudoRiemannian.ppWave_psi2
#print axioms PseudoRiemannian.ppWave_psi3
#print axioms PseudoRiemannian.ppWave_psi4
#print axioms PseudoRiemannian.ppWave_isPetrovN
#print axioms PseudoRiemannian.ppWave_isPetrovO
#print axioms PseudoRiemannian.ppWave_isPetrovN_iff
#print axioms PseudoRiemannian.planeWave_psi
#print axioms PseudoRiemannian.planeWave_isPetrovN
#print axioms PseudoRiemannian.planeWave_isPetrovO
#print axioms PseudoRiemannian.flrw_weyl_eq_zero
#print axioms PseudoRiemannian.flrw_isPetrovO
#print axioms PseudoRiemannian.flrw_psi_eq_zero
-- Programme G: cross-programme links (NP/KerrLinks.lean)
#print axioms PseudoRiemannian.kerrZeta_conj
#print axioms PseudoRiemannian.mixedSextic_eq_re
#print axioms PseudoRiemannian.kerr_psi2_eq_neg_conj_zeta
#print axioms PseudoRiemannian.kerrF_eq_conj_psi2_sq
#print axioms PseudoRiemannian.kerr_kretschmann_sub_I_pontryagin_eq_conj_kerrF
#print axioms PseudoRiemannian.kerrMixedInvariant_eq_re_psi2
#print axioms PseudoRiemannian.kerrMixedInvariant_eq_re_kerrF
#print axioms PseudoRiemannian.kerrMixedInvariant_eq_re_invI
-- Programme G: frame identities for I and J; tetrad independence of I (oriented and up to
-- conjugation); D excludes N and III (NP/Invariance.lean)
#print axioms PseudoRiemannian.NP.IsWeylLike.trace_expand
#print axioms PseudoRiemannian.NP.IsWeylLike.eq_weylOfParams
#print axioms PseudoRiemannian.NP.stdTetrad_invI_eq
#print axioms PseudoRiemannian.NP.stdTetrad_invJ_eq
#print axioms PseudoRiemannian.NP.stdTetrad_invI_eq_trace
#print axioms PseudoRiemannian.NP.pullForm_eq_mul
#print axioms PseudoRiemannian.NP.conjK_eq_mul
#print axioms PseudoRiemannian.NP.eta_mul_eta
#print axioms PseudoRiemannian.NP.det_eta
#print axioms PseudoRiemannian.NP.det_sq_mul_det_of_pullForm
#print axioms PseudoRiemannian.NP.conjK_eta_eq_inv
#print axioms PseudoRiemannian.NP.frameKretschmann_pull_eq
#print axioms PseudoRiemannian.NP.framePontryagin_pull_eq_or_neg
#print axioms PseudoRiemannian.NP.NullTetrad.pullForm_frame
#print axioms PseudoRiemannian.NP.NullTetrad.invI_eq_of_legs
#print axioms PseudoRiemannian.NP.NullTetrad.map_frame_legs
#print axioms PseudoRiemannian.NP.NullTetrad.invI_eq_std_pull
#print axioms PseudoRiemannian.NP.NullTetrad.sixteen_invI
#print axioms PseudoRiemannian.NP.NullTetrad.invI_eq_or_eq_conj
#print axioms PseudoRiemannian.NP.NullTetrad.invI_eq_or_eq_conj_of_weylLikeFor
#print axioms PseudoRiemannian.NP.IsTypeD.not_typeN
#print axioms PseudoRiemannian.NP.det_ne_zero_of_pullForm
#print axioms PseudoRiemannian.NP.framePontryagin_pull_mul_det
#print axioms PseudoRiemannian.NP.framePontryagin_pull_eq_of_det_eq
#print axioms PseudoRiemannian.NP.framePontryagin_pull_eq_neg_of_det_eq_neg
#print axioms PseudoRiemannian.NP.NullTetrad.invI_eq_of_frame_det_eq
#print axioms PseudoRiemannian.NP.NullTetrad.invI_eq_conj_of_frame_det_eq_neg
#print axioms PseudoRiemannian.NP.NullTetrad.swap_psi
#print axioms PseudoRiemannian.NP.NullTetrad.swap_invI
#print axioms PseudoRiemannian.NP.NullTetrad.swap_invJ
#print axioms PseudoRiemannian.NP.NullTetrad.normSq_invI_eq
#print axioms PseudoRiemannian.NP.NullTetrad.re_invI_eq
#print axioms PseudoRiemannian.NP.NullTetrad.invI_eq_zero_iff
#print axioms PseudoRiemannian.NP.NullTetrad.invJ_eq_std_pull
#print axioms PseudoRiemannian.NP.NullTetrad.two_invJ
#print axioms PseudoRiemannian.NP.IsTypeD.not_typeIII
-- Programme G: Weyl tensor of a metric is Weyl-like in every frame (NP/WeylBridge.lean)
#print axioms PseudoRiemannian.NP.isWeylLikeFor_of_symm
#print axioms PseudoRiemannian.MetricField.weyl_first_bianchi
#print axioms PseudoRiemannian.MetricField.weylT_isWeylLikeFor
#print axioms PseudoRiemannian.MetricField.invI_eq_or_eq_conj
#print axioms PseudoRiemannian.MetricField.IsPetrovD.not_petrovN
#print axioms PseudoRiemannian.kerr_invI_any_tetrad
#print axioms PseudoRiemannian.kerr_not_isPetrovN
#print axioms PseudoRiemannian.MetricField.IsPetrovD.not_typeIII
#print axioms PseudoRiemannian.kerr_not_isTypeIII
#print axioms PseudoRiemannian.ppWave_isPetrovN_or_isPetrovO
#print axioms PseudoRiemannian.ppWave_not_isPetrovD
-- Programme G: tetrad independence of J, frame-free I^3 = 27 J^2 for type D, N vs III (NP/InvariantJ.lean)
#print axioms PseudoRiemannian.NP.framePairOp_apply
#print axioms PseudoRiemannian.NP.stdTetrad_invJ_eq_cubic
#print axioms PseudoRiemannian.NP.pairMat_pull
#print axioms PseudoRiemannian.NP.eta_eq_inv_conj
#print axioms PseudoRiemannian.NP.framePairOp_pull
#print axioms PseudoRiemannian.NP.frameCubic_pull
#print axioms PseudoRiemannian.NP.frameCubic_pull_eq
#print axioms PseudoRiemannian.NP.pull_leviCivita4
#print axioms PseudoRiemannian.NP.framePairOp_levi
#print axioms PseudoRiemannian.NP.lorentzLeftDual_eq_sum
#print axioms PseudoRiemannian.NP.framePairOp_dual
#print axioms PseudoRiemannian.NP.frameCubicDual_pull
#print axioms PseudoRiemannian.NP.det_sq_eq_of_pullForm
#print axioms PseudoRiemannian.NP.frameCubicDual_pull_mul_det
#print axioms PseudoRiemannian.NP.frameCubicDual_pull_eq_of_det_eq
#print axioms PseudoRiemannian.NP.frameCubicDual_pull_eq_neg_of_det_eq_neg
#print axioms PseudoRiemannian.NP.framePairOp_pull_sq
#print axioms PseudoRiemannian.NP.framePairOp_pull_sq_eq_zero_iff
#print axioms PseudoRiemannian.NP.NullTetrad.ninetySix_invJ
#print axioms PseudoRiemannian.NP.NullTetrad.invJ_eq_of_frame_det_eq
#print axioms PseudoRiemannian.NP.NullTetrad.invJ_eq_conj_of_frame_det_eq_neg
#print axioms PseudoRiemannian.NP.NullTetrad.frame_det_eq_or_eq_neg
#print axioms PseudoRiemannian.NP.NullTetrad.invJ_eq_or_eq_conj
#print axioms PseudoRiemannian.NP.NullTetrad.invJ_eq_or_eq_conj_of_weylLikeFor
#print axioms PseudoRiemannian.NP.NullTetrad.invI_invJ_eq_or_eq_conj
#print axioms PseudoRiemannian.NP.IsTypeD.invI_cube_eq
#print axioms PseudoRiemannian.NP.NullTetrad.psi0_eq_std_pull
#print axioms PseudoRiemannian.NP.NullTetrad.psi1_eq_std_pull
#print axioms PseudoRiemannian.NP.NullTetrad.psi2_eq_std_pull
#print axioms PseudoRiemannian.NP.NullTetrad.psi3_eq_std_pull
#print axioms PseudoRiemannian.NP.NullTetrad.psi4_eq_std_pull
#print axioms PseudoRiemannian.NP.framePairOp_sq_eq_zero_of_typeN
#print axioms PseudoRiemannian.NP.framePairOp_sq_ne_zero_of_typeIII
#print axioms PseudoRiemannian.NP.IsTypeN.not_typeIII
#print axioms PseudoRiemannian.MetricField.invJ_eq_or_eq_conj
#print axioms PseudoRiemannian.MetricField.IsPetrovD.invI_cube_eq
#print axioms PseudoRiemannian.MetricField.IsPetrovN.not_typeIII
#print axioms PseudoRiemannian.kerr_invI_cube_any_tetrad
#print axioms PseudoRiemannian.NP.leviCivita4_det
-- ===== Programmes H, I, J (session prog-hij) =====

-- Thermo.KerrHorizon (Programme H)
#print axioms PseudoRiemannian.kerrDelta_rPlus
#print axioms PseudoRiemannian.kerr_rPlus_sq_add_sq
#print axioms PseudoRiemannian.kerrRPlus_pos
#print axioms PseudoRiemannian.kerr_rPlus_sq_add_sq_pos
#print axioms PseudoRiemannian.kerrDelta_pos_of_rPlus_lt
#print axioms PseudoRiemannian.kerrSurfaceGravity_eq
#print axioms PseudoRiemannian.kerrSurfaceGravity_eq_deriv
#print axioms PseudoRiemannian.kerrHorizonAngularVelocity_eq
#print axioms PseudoRiemannian.kerrEntropy_eq
#print axioms PseudoRiemannian.kerrHawkingTemperature_nonneg
#print axioms PseudoRiemannian.kerrHawkingTemperature_eq_zero_iff
#print axioms PseudoRiemannian.kerr_smarr
#print axioms PseudoRiemannian.kerr_first_law
#print axioms PseudoRiemannian.kerr_horizonArea_integral
#print axioms PseudoRiemannian.kerr_horizon_section_det
#print axioms PseudoRiemannian.kerr_frameDragging_ratio
#print axioms PseudoRiemannian.kerr_frameDragging_ratio_tendsto

-- Thermo.KerrHorizonCurvature (Programme H)
#print axioms PseudoRiemannian.integral_kerrCurvI_sin
#print axioms PseudoRiemannian.integral_kerrCurvJ_sin
#print axioms PseudoRiemannian.kerr_horizon_integral_curvI
#print axioms PseudoRiemannian.kerr_horizon_integral_curvJ
#print axioms PseudoRiemannian.hasDerivAt_kerrHorizon_G
#print axioms PseudoRiemannian.hasDerivAt_kerrHorizonProfile
#print axioms PseudoRiemannian.kerr_horizon_gaussCurvature_eq
#print axioms PseudoRiemannian.kerr_horizon_gaussBonnet

-- Waves.InvariantBlindness (Programme J)
#print axioms PseudoRiemannian.curvatureInvariant_eq_of_scaling
#print axioms PseudoRiemannian.ppWave_riemannLower
#print axioms PseudoRiemannian.ppWave_riemannLower_eq_zero_of_one
#print axioms PseudoRiemannian.ppWave_boost_isometry
#print axioms PseudoRiemannian.ppWave_boost_det
#print axioms PseudoRiemannian.ppWave_boost_pullback_riemann
#print axioms PseudoRiemannian.ppWave_curvatureInvariant_eq_zero_tensor
#print axioms PseudoRiemannian.ppWaveObserver_norm
#print axioms PseudoRiemannian.ppWave_tidal
#print axioms PseudoRiemannian.planeWave_tidal_22
#print axioms PseudoRiemannian.planeWave_invariants_blind_tidal_not

-- Waves.PlaneWaveGeodesics (Programme J)
#print axioms PseudoRiemannian.ppWave_isGeodesicAt_iff
#print axioms PseudoRiemannian.planeWave_transverse_geodesic_iff
#print axioms PseudoRiemannian.planeWave_isGeodesicAt_iff

-- Thermo.KerrHorizon, referee follow-up (Programme H)
#print axioms PseudoRiemannian.kerr_sqrt_sq
#print axioms PseudoRiemannian.kerrMetric_val_22_of_sigma_pos
#print axioms PseudoRiemannian.kerrMetric_val_23
#print axioms PseudoRiemannian.kerrMetric_val_33_of_nonneg
#print axioms PseudoRiemannian.kerrMetric_val_03_of_nonneg
#print axioms PseudoRiemannian.kerr_horizon_section_det_rPlus
#print axioms PseudoRiemannian.kerr_horizonAngularVelocity_eq_metric

-- Thermo.KerrHorizonCurvature, referee follow-up (Programme H)
#print axioms PseudoRiemannian.kerrHorizonProfile_zero
#print axioms PseudoRiemannian.kerrHorizonProfile_pi
#print axioms PseudoRiemannian.kerrHorizonGaussCurvature_mul_area

-- Waves.InvariantBlindness, referee follow-up (Programme J)
#print axioms PseudoRiemannian.curvatureInvariant_eq_of_mem_orbitClosure

-- DoubleCopy.KerrSchildSingleCopy (Programme I)
#print axioms PseudoRiemannian.ksMatrix_apply
#print axioms PseudoRiemannian.ksMatrix_eq_entrywise
#print axioms PseudoRiemannian.ksInvMatrix_apply
#print axioms PseudoRiemannian.kerrSigma_eq_sub_sin_sq
#print axioms PseudoRiemannian.ksFlatMatrix_mul_inv
#print axioms PseudoRiemannian.ksFlatMatrix_det
#print axioms PseudoRiemannian.ksFlatMatrix_sqrt_neg_det
#print axioms PseudoRiemannian.ksFlatInv_mulVec_null
#print axioms PseudoRiemannian.ksNullCovector_flat_null
#print axioms PseudoRiemannian.ksRaisedNull_flat_null
#print axioms PseudoRiemannian.ksMatrix_mul_inv
#print axioms PseudoRiemannian.ksNullCovector_kerr_null
#print axioms PseudoRiemannian.isOpen_ksSingleCopyDomain
#print axioms PseudoRiemannian.ksSingleCopyPotential_eq_profile
#print axioms PseudoRiemannian.ksFieldStrength_antisymm
#print axioms PseudoRiemannian.partialDeriv_r_th_eq_vec
#print axioms PseudoRiemannian.hasDerivAt_ksScalar_r
#print axioms PseudoRiemannian.hasDerivAt_ksScalar_th
#print axioms PseudoRiemannian.hasDerivAt_ksScalarSinSq_th
#print axioms PseudoRiemannian.differentiableAt_ksScalar
#print axioms PseudoRiemannian.partialDeriv_ksSingleCopyPotential
#print axioms PseudoRiemannian.ksFieldStrength_eq
#print axioms PseudoRiemannian.ksFieldStrength_tr
#print axioms PseudoRiemannian.ksFieldStrength_tθ
#print axioms PseudoRiemannian.ksFieldStrength_tψ
#print axioms PseudoRiemannian.ksFieldStrength_rθ
#print axioms PseudoRiemannian.ksFieldStrength_rψ
#print axioms PseudoRiemannian.ksFieldStrength_θψ
#print axioms PseudoRiemannian.ksMaxwellDensity_eq
#print axioms PseudoRiemannian.hasDerivAt_ksSingleCopyU_r
#print axioms PseudoRiemannian.hasDerivAt_ksSingleCopyV_th
#print axioms PseudoRiemannian.differentiableAt_ksDensityMatrix
#print axioms PseudoRiemannian.ksDensityMatrix_divergence_free
#print axioms PseudoRiemannian.ksSingleCopy_maxwell
#print axioms PseudoRiemannian.ksFlatMatrix_zero
#print axioms PseudoRiemannian.coulomb_potential
#print axioms PseudoRiemannian.coulomb_fieldStrength
#print axioms PseudoRiemannian.coulomb_singleCopy_maxwell
#print axioms PseudoRiemannian.partialDeriv_ksZerothCopy
#print axioms PseudoRiemannian.ksZerothCopyDensity_eq
#print axioms PseudoRiemannian.ksZerothCopy_wave

-- DoubleCopy.KerrSchildFlat (Programme I, referee M1)
#print axioms PseudoRiemannian.ksFlatMetric_val
#print axioms PseudoRiemannian.ksFlatMatrix_eq_minkowski_pullback
#print axioms PseudoRiemannian.ksFlatMetric_riemann_zero
#print axioms PseudoRiemannian.ksCartesian_jacobian_det_ne_zero

-- Programme B (continued): canonical-to-Boyer-Lindquist pullback, the principal-tensor tower on kerrMetric, non-vacuity witness, referee items
#print axioms PseudoRiemannian.partialDeriv_pullbackTensor02
#print axioms PseudoRiemannian.pullbackTensor02_antisymm
#print axioms PseudoRiemannian.MetricField.pullback_val_eq_pullbackTensor02
#print axioms PseudoRiemannian.MetricField.IsAntisymmOn.pullback
#print axioms PseudoRiemannian.MetricField.sum_pullback_christoffel_mul_jacobian
#print axioms PseudoRiemannian.MetricField.covDerivTensor02_pullback
#print axioms PseudoRiemannian.MetricField.IsKillingTensorAt.pullback
#print axioms PseudoRiemannian.MetricField.IsKillingYanoAt.pullback
#print axioms PseudoRiemannian.MetricField.IsClosedCKYAt.pullback
#print axioms PseudoRiemannian.MetricField.covDerivTensor02_eq_of_eqOn
#print axioms PseudoRiemannian.MetricField.IsKillingTensorAt.of_eqOn
#print axioms PseudoRiemannian.MetricField.IsKillingYanoAt.of_eqOn
#print axioms PseudoRiemannian.MetricField.IsClosedCKYAt.of_eqOn
#print axioms PseudoRiemannian.kerrToCarter_one
#print axioms PseudoRiemannian.kerrToCarter_two
#print axioms PseudoRiemannian.jacobian_kerrToCarter
#print axioms PseudoRiemannian.det_kerrToCarterJ
#print axioms PseudoRiemannian.contDiff_kerrToCarter
#print axioms PseudoRiemannian.carterKerrY_cos
#print axioms PseudoRiemannian.kerrToCarter_mem
#print axioms PseudoRiemannian.mapsTo_kerrToCarter
#print axioms PseudoRiemannian.jacobian_kerrToCarter_det_ne_zero
#print axioms PseudoRiemannian.pbAlg_carterG
#print axioms PseudoRiemannian.pbAlg_carterK
#print axioms PseudoRiemannian.pbAlg_carterH
#print axioms PseudoRiemannian.pbAlg_carterF
#print axioms PseudoRiemannian.pbAlg_xi
#print axioms PseudoRiemannian.carterKerrPullback_val
#print axioms PseudoRiemannian.carterKerrPullback_eqOn
#print axioms PseudoRiemannian.pullback_carterKilling_eq
#print axioms PseudoRiemannian.pullback_carterPrincipal_eq
#print axioms PseudoRiemannian.pullback_carterKY_eq
#print axioms PseudoRiemannian.pullback_carterXi_eq
#print axioms PseudoRiemannian.MetricField.pullbackTensor02_eq_mul
#print axioms PseudoRiemannian.MetricField.kySquare_pullback
#print axioms PseudoRiemannian.MetricField.covDerivTensor02_congr_of_eqOn
#print axioms PseudoRiemannian.kerrPrincipalBL_eq_pullback
#print axioms PseudoRiemannian.kerrKYBL_eq_pullback
#print axioms PseudoRiemannian.kerr_isClosedCKYAt_principal
#print axioms PseudoRiemannian.kerr_isKillingYanoAt
#print axioms PseudoRiemannian.kerrKYBL_antisymm
#print axioms PseudoRiemannian.kerrPrincipalBL_antisymm
#print axioms PseudoRiemannian.kerrCarterTensor_eq_kySquare
#print axioms PseudoRiemannian.kerr_isKillingTensorAt_carter_of_pullback
#print axioms PseudoRiemannian.kerr_isKillingTensorAt_carter_of_killingYano
#print axioms PseudoRiemannian.kerr_carterConstant_equatorialPN_of_lt
#print axioms PseudoRiemannian.carterKerrNUTAdSX_zero
#print axioms PseudoRiemannian.carterKerrNUTAdSY_zero
#print axioms PseudoRiemannian.kerrEquatorialPN_contDiffAt
#print axioms PseudoRiemannian.kerr_carterConstant_equatorialPN
#print axioms PseudoRiemannian.carterH_det
#print axioms PseudoRiemannian.carterMetric_principal_det
#print axioms PseudoRiemannian.kerr_photon_radial_potential

-- Programme B (round 3): Kerr-Newman pullback, tower on knMetric, Carter constant for geodesics and charged particles
#print axioms PseudoRiemannian.MetricField.hasDerivAt_killingTensorInner_eq_cubic_add_force
#print axioms PseudoRiemannian.MetricField.isGeodesicAt_of_isLorentzForceAt_zero
#print axioms PseudoRiemannian.MetricField.killingTensorInner_const_lorentz
#print axioms PseudoRiemannian.MetricField.lorentz_alignment_of_mixed
#print axioms PseudoRiemannian.CarterKN.knGT_charge_zero
#print axioms PseudoRiemannian.knCarterTensor_charge_zero
#print axioms PseudoRiemannian.CarterKN.knMetric_val_eq_knGT
#print axioms PseudoRiemannian.kerrToCarter_mem_kn
#print axioms PseudoRiemannian.mapsTo_kerrToCarter_kn
#print axioms PseudoRiemannian.jacobian_kerrToCarter_det_ne_zero_kn
#print axioms PseudoRiemannian.pbAlg_carterG_kn
#print axioms PseudoRiemannian.pbAlg_carterK_kn
#print axioms PseudoRiemannian.carterKerrNewmanPullback_val
#print axioms PseudoRiemannian.pullback_carterKilling_kn_eq
#print axioms PseudoRiemannian.pullback_carterXi_kn_eq
#print axioms PseudoRiemannian.CarterKN.knMetric_isSmooth_one
#print axioms PseudoRiemannian.differentiableAt_knCarterTensor
#print axioms PseudoRiemannian.kn_isKillingTensorAt_carter
#print axioms PseudoRiemannian.kn_carterConstant_const
#print axioms PseudoRiemannian.kn_isClosedCKYAt_principal
#print axioms PseudoRiemannian.kn_isKillingYanoAt
#print axioms PseudoRiemannian.knCarterTensor_eq_kySquare
#print axioms PseudoRiemannian.kn_isKillingTensorAt_carter_of_killingYano
#print axioms PseudoRiemannian.kerr_carterConstant_const_of_kn
#print axioms PseudoRiemannian.CarterKN.sum_knGT_mul_lT
#print axioms PseudoRiemannian.CarterKN.knKT_symm
#print axioms PseudoRiemannian.lT_knFaraday_symm
#print axioms PseudoRiemannian.kn_lorentz_alignment
#print axioms PseudoRiemannian.kn_carterConstant_const_charged
-- Programme D (round 2): curvature-operator invariants, full ring approach, cluster points, examples
#print axioms PseudoRiemannian.trace_pow_mul_mul_of_mul_eq_one
#print axioms PseudoRiemannian.kronecker_pairOp_conj
#print axioms PseudoRiemannian.MetricField.curvatureOperator_apply
#print axioms PseudoRiemannian.MetricField.continuousOn_curvatureOperator
#print axioms PseudoRiemannian.MetricField.continuousOn_riemannTracePow
#print axioms PseudoRiemannian.ChartTransition.curvatureOperator_eq
#print axioms PseudoRiemannian.ChartTransition.riemannTracePow_eq
#print axioms PseudoRiemannian.riemannTracePowInvariant
#print axioms PseudoRiemannian.OrthonormalCoframe.curvatureOperator_eq_frame
#print axioms PseudoRiemannian.OrthonormalCoframe.riemannTracePow_eq_frame
#print axioms PseudoRiemannian.ScalarInvariant.isEmpty_extension_of_tendsto_abs_add_abs
#print axioms PseudoRiemannian.C2EndpointExtension.toClusterExtension
#print axioms PseudoRiemannian.ScalarInvariant.isEmpty_clusterExtension_of_tendsto_abs_add_abs
#print axioms PseudoRiemannian.ScalarInvariant.isEmpty_clusterExtension_of_tendsto_abs_atTop
#print axioms PseudoRiemannian.kerr_frame_trace_sq
#print axioms PseudoRiemannian.kerr_frame_trace_cube
#print axioms PseudoRiemannian.kerr_riemannTracePow_two
#print axioms PseudoRiemannian.kerr_riemannTracePow_three
#print axioms PseudoRiemannian.kerr_riemannTracePow_two_eq_kretschmann
#print axioms PseudoRiemannian.kerr_invariants_on_cancellation_locus'
#print axioms PseudoRiemannian.ring_invariants_lower_bound
#print axioms PseudoRiemannian.kerr_traceInvariants_tendsto_atTop
#print axioms PseudoRiemannian.kerr_ring_no_C2_extension
#print axioms PseudoRiemannian.kerr_ring_no_C2_cluster_extension
#print axioms PseudoRiemannian.kerr_eventually_mem_domain_of_ring_approach
#print axioms PseudoRiemannian.kerr_ring_no_C2_cluster_extension_of_ring_approach
-- Programme D (round 3): whole-curve convergence to the ring, K = 0 witness
#print axioms PseudoRiemannian.kerrEquatorialPNEndpoint_sigma
#print axioms PseudoRiemannian.kerrEquatorialPN_tendsto_endpoint
#print axioms PseudoRiemannian.kerrEquatorialPN_tendsto_ring_point
#print axioms PseudoRiemannian.kerrCancellationCurve_witness
#print axioms PseudoRiemannian.C2EndpointExtension.ofTendstoInterior
#print axioms PseudoRiemannian.InextendibilityExamples.schwarzschildToEF_apply
#print axioms PseudoRiemannian.InextendibilityExamples.jacobian_schwarzschildToEF
#print axioms PseudoRiemannian.InextendibilityExamples.schwarzschildToEFTransition
#print axioms PseudoRiemannian.InextendibilityExamples.schwarzschild_horizon_C2EndpointExtension
#print axioms PseudoRiemannian.InextendibilityExamples.schwarzschild_horizon_kretschmann_converges
-- Programme E: Solutions/KerrNewmanInvariants (E-07)
#print axioms PseudoRiemannian.kn_ricci_contract
#print axioms PseudoRiemannian.kn_gaussBonnetDensity
#print axioms PseudoRiemannian.kn_frameRiemannLower_eq
#print axioms PseudoRiemannian.kn_pontryagin
#print axioms PseudoRiemannian.kn_gaussBonnet_add_pontryagin_eq
#print axioms PseudoRiemannian.knCurv_complex
#print axioms PseudoRiemannian.kn_gaussBonnet_add_pontryagin_eq_re
#print axioms PseudoRiemannian.knMixedPoly_eq
#print axioms PseudoRiemannian.kn_gaussBonnet_add_pontryagin_eq_poly
#print axioms PseudoRiemannian.knMixedPoly_charge_zero
#print axioms PseudoRiemannian.kn_gaussBonnet_add_pontryagin_zero_spin
-- Programme E: Solutions/KerrNewmanThreshold (E-08)
#print axioms PseudoRiemannian.knOuterHorizon
#print axioms PseudoRiemannian.le_knOuterHorizon
#print axioms PseudoRiemannian.knOuterHorizon_pos
#print axioms PseudoRiemannian.knOuterHorizon_charge_zero
#print axioms PseudoRiemannian.knOuterHorizon_spin_zero
#print axioms PseudoRiemannian.knDelta_outerHorizon
#print axioms PseudoRiemannian.knDelta_pos_of_outerHorizon_lt
#print axioms PseudoRiemannian.knOuterHorizon_lt_of_mem
#print axioms PseudoRiemannian.sq_add_sq_of_knDelta_eq_zero
#print axioms PseudoRiemannian.knOuterHorizon_sq_add_sq
#print axioms PseudoRiemannian.knHorizonPoleH_neg_spin
#print axioms PseudoRiemannian.min_knHorizonPoleH
#print axioms PseudoRiemannian.knMixedPoly_horizon_pole
#print axioms PseudoRiemannian.knMixedPoly_outerHorizon_north
#print axioms PseudoRiemannian.knMixedPoly_outerHorizon_south
#print axioms PseudoRiemannian.knMixedInvariant_def
#print axioms PseudoRiemannian.knMixedInvariant_eq_poly
#print axioms PseudoRiemannian.knMixedInvariant_spin_zero
#print axioms PseudoRiemannian.continuous_knMixedPoly
#print axioms PseudoRiemannian.exists_knMixedInvariant_neg_near_pole
#print axioms PseudoRiemannian.exists_knMixedInvariant_neg_of_north
#print axioms PseudoRiemannian.exists_knMixedInvariant_neg_of_south
#print axioms PseudoRiemannian.exists_knMixedInvariant_neg_of_horizon_criterion
#print axioms PseudoRiemannian.knMixedInvariant_spin_zero_neg_iff
#print axioms PseudoRiemannian.knMixedInvariant_spin_zero_exterior_neg_iff'
#print axioms PseudoRiemannian.knMixedInvariant_spin_zero_exterior_neg_iff
#print axioms PseudoRiemannian.exists_kn_gaussBonnet_add_pontryagin_neg_near_pole
#print axioms PseudoRiemannian.exists_kn_gaussBonnet_add_pontryagin_neg_of_north
#print axioms PseudoRiemannian.exists_kn_gaussBonnet_add_pontryagin_neg_of_south
#print axioms PseudoRiemannian.exists_kn_gaussBonnet_add_pontryagin_neg_of_horizon_criterion
#print axioms PseudoRiemannian.rn_gaussBonnet_add_pontryagin_neg_iff
#print axioms PseudoRiemannian.rn_gaussBonnet_add_pontryagin_exterior_neg_iff'
#print axioms PseudoRiemannian.rn_gaussBonnet_add_pontryagin_exterior_neg_iff
-- Thermo.KerrWaldEntropy (Programme H, H-02 Wald entropy)
#print axioms PseudoRiemannian.sigDiag_lorentz_apply
#print axioms PseudoRiemannian.frameScalar_waldBinormalSq
#print axioms PseudoRiemannian.frameRicci_add_smul
#print axioms PseudoRiemannian.frameScalar_add_smul
#print axioms PseudoRiemannian.frameKretschmann_add_smul
#print axioms PseudoRiemannian.lorentzLeftDual_add_smul
#print axioms PseudoRiemannian.framePontryagin_add_smul
#print axioms PseudoRiemannian.frameGaussBonnet_add_smul_of_ricci
#print axioms PseudoRiemannian.frameKretschmannPair_waldBinormalSq
#print axioms PseudoRiemannian.framePontryaginPair_waldBinormalSq
#print axioms PseudoRiemannian.waldContraction_frameScalar
#print axioms PseudoRiemannian.waldContraction_framePontryagin
#print axioms PseudoRiemannian.waldContraction_frameGaussBonnet
#print axioms PseudoRiemannian.waldContraction_waldLagrangian
#print axioms PseudoRiemannian.kerrFrameR_frameRicci
#print axioms PseudoRiemannian.waldContraction_gaussBonnet_kerrFrameR
#print axioms PseudoRiemannian.waldContraction_pontryagin_kerrFrameR
#print axioms PseudoRiemannian.waldContraction_waldLagrangian_kerrFrameR
#print axioms PseudoRiemannian.kerr_waldContraction_gaussBonnet
#print axioms PseudoRiemannian.kerr_waldContraction_pontryagin
#print axioms PseudoRiemannian.kerr_waldContraction_pontryagin_eq_psi2
#print axioms PseudoRiemannian.kerr_waldContraction
#print axioms PseudoRiemannian.kerr_waldEntropy_pontryagin_eq_zero
#print axioms PseudoRiemannian.kerr_waldEntropy_gaussBonnet
#print axioms PseudoRiemannian.kerr_waldEntropy
#print axioms PseudoRiemannian.kerr_waldContraction_tendsto_horizon

-- Referee follow-ups (Programmes H, I, J), second round
#print axioms PseudoRiemannian.kerrSurfaceGravity_eq_deriv_delta
#print axioms PseudoRiemannian.kerr_first_law_exists
#print axioms PseudoRiemannian.ppWave_tidal_eq_zero_of_not_transverse
#print axioms PseudoRiemannian.pairMatrix_tensorPullback4
#print axioms PseudoRiemannian.mul_inv_mul_transpose_of_isometry
#print axioms PseudoRiemannian.isProperCurvatureInvariant_kretschmannContraction
#print axioms PseudoRiemannian.continuous_kretschmannContraction
#print axioms PseudoRiemannian.kretschmannContraction_zero
#print axioms PseudoRiemannian.ppWave_kretschmannContraction_eq_zero
#print axioms PseudoRiemannian.coulomb_radial_pureGauge

-- DoubleCopy.KerrWeylDoubleCopy (Programme I, I-02 gravity side)
#print axioms PseudoRiemannian.kerrZerothCopyS_re
#print axioms PseudoRiemannian.kerrZerothCopyS_im
#print axioms PseudoRiemannian.kerr_weylDoubleCopy

-- Thermo.KerrWaldEntropy, second referee follow-up
#print axioms PseudoRiemannian.waldContraction_pontryagin_kerrHorizonFrameR_ne_zero

-- Thermo.KerrWaldCrossSection (Programme H, H-02 any cross-section; bare horizon limits)
#print axioms PseudoRiemannian.twoFormSq
#print axioms PseudoRiemannian.waldContractionAlong
#print axioms PseudoRiemannian.waldContractionAlong_waldBinormal
#print axioms PseudoRiemannian.waldContractionAlong_neg
#print axioms PseudoRiemannian.waldContractionAlong_framePontryagin
#print axioms PseudoRiemannian.waldContractionAlong_frameGaussBonnet
#print axioms PseudoRiemannian.waldContractionAlong_waldLagrangian
#print axioms PseudoRiemannian.wedge
#print axioms PseudoRiemannian.pndCovector
#print axioms PseudoRiemannian.nullRotatedBinormal
#print axioms PseudoRiemannian.nullRotatedBinormal_zero
#print axioms PseudoRiemannian.frameScalar_twoFormSq_wedge
#print axioms PseudoRiemannian.frameScalar_twoFormSq_nullRotatedBinormal
#print axioms PseudoRiemannian.kerrFrameR_frameKretschmannPair_wedge
#print axioms PseudoRiemannian.kerrFrameR_framePontryaginPair_wedge
#print axioms PseudoRiemannian.kerr_waldContractionAlong_wedge_gaussBonnet
#print axioms PseudoRiemannian.kerr_waldContractionAlong_wedge_pontryagin
#print axioms PseudoRiemannian.kerr_waldContractionAlong_wedge
#print axioms PseudoRiemannian.kerrWaldEntropyAlong
#print axioms PseudoRiemannian.kerr_waldEntropyAlong
#print axioms PseudoRiemannian.kerr_waldEntropyAlong_pontryagin_eq_zero
#print axioms PseudoRiemannian.kerr_waldEntropyAlong_gaussBonnet
#print axioms PseudoRiemannian.kerr_waldContraction_gaussBonnet_tendsto_horizon
#print axioms PseudoRiemannian.kerr_waldContraction_pontryagin_tendsto_horizon

-- Waves.KretschmannBridge (Programme J, library Kretschmann as a proper invariant)
#print axioms PseudoRiemannian.pairMatrix_raise
#print axioms PseudoRiemannian.kretschmannContraction_eq_sum
#print axioms PseudoRiemannian.MetricField.kretschmann_eq_kretschmannContraction
#print axioms PseudoRiemannian.MetricField.isProperCurvatureInvariant_kretschmann
#print axioms PseudoRiemannian.ppWave_kretschmann_eq_zero
#print axioms PseudoRiemannian.planeWave_kretschmann_blind_tidal_not

-- Programme E: Solutions/KerrNewmanThresholdConverse (E-08, converse)
#print axioms PseudoRiemannian.knMixedPoly_nonneg_of_horizon_poles
#print axioms PseudoRiemannian.knMixedInvariant_nonneg_of_horizon_poles
#print axioms PseudoRiemannian.knMixedInvariant_nonneg_of_horizon_criterion
#print axioms PseudoRiemannian.knMixedInvariant_exterior_neg_iff
#print axioms PseudoRiemannian.kn_gaussBonnet_add_pontryagin_nonneg_of_horizon_poles
#print axioms PseudoRiemannian.kn_gaussBonnet_add_pontryagin_exterior_neg_iff

-- Programme E: KerrNewmanThresholdConverse, onset location (E-08)
#print axioms PseudoRiemannian.knMixedPoly_eq_zero_imp_horizon_pole
#print axioms PseudoRiemannian.knMixedPoly_pos_of_horizon_poles
#print axioms PseudoRiemannian.knMixedInvariant_pos_of_horizon_poles
#print axioms PseudoRiemannian.knMixedInvariant_pos_of_horizon_poles_of_lt
#print axioms PseudoRiemannian.kn_gaussBonnet_add_pontryagin_pos_of_horizon_poles
#print axioms PseudoRiemannian.kn_gaussBonnet_add_pontryagin_pos_of_horizon_poles_of_lt

-- Programme F: Laguerre inequality for real-rooted quartics (Matter/Horndeski/LaguerreQuartic)
#print axioms PseudoRiemannian.Horndeski.laguerre_rootedQuartic_eq
#print axioms PseudoRiemannian.Horndeski.laguerre_rootedQuartic
#print axioms PseudoRiemannian.Horndeski.not_rootedQuartic_of_neg_local_max

-- Timelike stealth SdS angular determinant and crossing line
#print axioms PseudoRiemannian.Horndeski.stealthCut_mem
#print axioms PseudoRiemannian.Horndeski.stealthAngularDet_neg_iff
#print axioms PseudoRiemannian.Horndeski.stealthAngularDet_radius
#print axioms PseudoRiemannian.Horndeski.stealth_crossing_not_rooted

-- Programme E: KerrNewmanThresholdConverse, exact zero set (E-08)
#print axioms PseudoRiemannian.knMixedPoly_eq_zero_iff_of_horizon_poles

-- Programme E: Solutions/KerrNewmanThresholdMonotone (E-08, charge monotonicity and critical spin)
#print axioms PseudoRiemannian.knHorizonPoleH_pos_of_charge_lt
#print axioms PseudoRiemannian.kn_exterior_neg_mono_charge
#print axioms PseudoRiemannian.kn_gaussBonnet_add_pontryagin_exterior_neg_mono_charge
#print axioms PseudoRiemannian.knHorizonPoleH_nonneg_of_spin_le
#print axioms PseudoRiemannian.knNonnegSpinSet_bddAbove
#print axioms PseudoRiemannian.zero_mem_knNonnegSpinSet
#print axioms PseudoRiemannian.knCriticalSpin_nonneg
#print axioms PseudoRiemannian.knCriticalSpin_mem
#print axioms PseudoRiemannian.knCriticalSpin_strictAntiOn
#print axioms PseudoRiemannian.knCriticalSpin_charge_zero
#print axioms PseudoRiemannian.kn_exterior_neg_iff_criticalSpin_lt
#print axioms PseudoRiemannian.kn_gaussBonnet_add_pontryagin_exterior_neg_iff_criticalSpin_lt
#print axioms PseudoRiemannian.knCriticalSpin_sq_lt
#print axioms PseudoRiemannian.knNonnegSpinSet_neg_charge
#print axioms PseudoRiemannian.knCriticalSpin_neg_charge
#print axioms PseudoRiemannian.knCriticalSpin_abs_charge
#print axioms PseudoRiemannian.knCriticalSpin_lt_of_abs_lt
#print axioms PseudoRiemannian.tendsto_knCriticalSpin_rnThreshold

-- Programme E: KerrNewmanThresholdMonotone, threshold vanishing, d chi_c/dQ at 0, |a| form
#print axioms PseudoRiemannian.knCriticalSpin_poleH_min_eq_zero
#print axioms PseudoRiemannian.exists_knMixedPoly_eq_zero_at_criticalSpin
#print axioms PseudoRiemannian.knCriticalSpin_charge_zero_sub_le
#print axioms PseudoRiemannian.hasDerivAt_knCriticalSpin_zero
#print axioms PseudoRiemannian.knCriticalSpin_pos
#print axioms PseudoRiemannian.kn_exterior_neg_neg_spin
#print axioms PseudoRiemannian.kn_exterior_neg_iff_criticalSpin_lt_abs
#print axioms PseudoRiemannian.kn_gaussBonnet_add_pontryagin_exterior_neg_iff_criticalSpin_lt_abs

-- Programme E: KerrNewmanCriticalSpinRegularity (E-08, chi_c analytic in the charge)
#print axioms PseudoRiemannian.hasDerivAt_knPole_spin
#print axioms PseudoRiemannian.hasDerivAt_knPole_charge
#print axioms PseudoRiemannian.knPoleChargeDeriv_charge_zero
#print axioms PseudoRiemannian.knPoleSpinDeriv_neg
#print axioms PseudoRiemannian.knHorizonPoleH_abs_criticalSpin
#print axioms PseudoRiemannian.knPoleSpinDeriv_criticalSpin_neg
#print axioms PseudoRiemannian.continuousAt_knCriticalSpin
#print axioms PseudoRiemannian.contDiffAt_omega_knCriticalSpin
#print axioms PseudoRiemannian.analyticAt_knCriticalSpin
#print axioms PseudoRiemannian.contDiffAt_knCriticalSpin
#print axioms PseudoRiemannian.hasDerivAt_knCriticalSpin
#print axioms PseudoRiemannian.deriv_knCriticalSpin
#print axioms PseudoRiemannian.contDiffOn_knCriticalSpin
#print axioms PseudoRiemannian.analyticOnNhd_knCriticalSpin
#print axioms PseudoRiemannian.contDiffOn_one_knCriticalSpin
#print axioms PseudoRiemannian.continuousOn_deriv_knCriticalSpin_Ioo
#print axioms PseudoRiemannian.continuousOn_deriv_knCriticalSpin
