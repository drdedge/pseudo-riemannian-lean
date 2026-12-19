import PseudoRiemannian
import PseudoRiemannian.Test.Instantiation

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
#print axioms PseudoRiemannian.main_kerrSchild_ricci_zero
#print axioms PseudoRiemannian.main_einstein_iff_adm
#print axioms PseudoRiemannian.main_penrose_not_complete_direct
#print axioms PseudoRiemannian.main_penrose_not_complete_optical
#print axioms PseudoRiemannian.main_penrose_normalized_direct
#print axioms PseudoRiemannian.main_penrose_normalized_optical
#print axioms PseudoRiemannian.main_kruskal_not_futureNullComplete
#print axioms PseudoRiemannian.main_kruskal_affine_bound_direct
#print axioms PseudoRiemannian.main_flrw_not_futureNullComplete
#print axioms PseudoRiemannian.main_flrw_sphere_solution_iff
#print axioms PseudoRiemannian.main_flrw_comoving_ricci_tendsto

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

-- AnalyticFamily
#print axioms PseudoRiemannian.analyticAt_partialDeriv_family
#print axioms PseudoRiemannian.MetricField.analyticAt_inv_family
#print axioms PseudoRiemannian.MetricField.analyticAt_christoffel_family
#print axioms PseudoRiemannian.MetricField.analyticAt_riemann_family
#print axioms PseudoRiemannian.MetricField.analyticAt_ricci_family
#print axioms PseudoRiemannian.MetricField.analyticAt_kretschmann_family

-- ADMEvolution
#print axioms PseudoRiemannian.ADMMetric.ricci_spatial_evolution
#print axioms PseudoRiemannian.ADMMetric.extCurv_evolution
#print axioms PseudoRiemannian.ADMMetric.ricci_spatial_eq_iff_evolution
#print axioms PseudoRiemannian.ADMMetric.vacuum_extCurv_evolution

-- ADMEvolutionConnection
#print axioms PseudoRiemannian.ADMMetric.raise_spatial
#print axioms PseudoRiemannian.ADMMetric.christoffel_spatial_adm
#print axioms PseudoRiemannian.ADMMetric.christoffel_shift_adm

-- ADMEvolutionEinstein
#print axioms PseudoRiemannian.ADMMetric.einstein_iff_adm

-- ADMEvolutionGauss
#print axioms PseudoRiemannian.ADMMetric.contracted_gauss_spatial
#print axioms PseudoRiemannian.ADMMetric.ricci_spatial_normal

-- ADMEvolutionProjection
#print axioms PseudoRiemannian.ADMMetric.zero_iff_adm_projections
#print axioms PseudoRiemannian.ADMMetric.normalNormal_equationResidual
#print axioms PseudoRiemannian.ADMMetric.normalSpatial_equationResidual
#print axioms PseudoRiemannian.ADMMetric.trace_equationResidual
#print axioms PseudoRiemannian.ADMMetric.reversedSpatial_equationResidual

-- ADMNormal
#print axioms PseudoRiemannian.ADMMetric.riemann_normal

-- ADMNormalBasic
#print axioms PseudoRiemannian.ADMMetric.metric_evolution
#print axioms PseudoRiemannian.ADMMetric.christoffel_shift_zero_adm

-- ADMNormalDifferential
#print axioms PseudoRiemannian.ADMMetric.riemann_normal_expand
#print axioms PseudoRiemannian.ADMMetric.normal_deriv_christoffel_spatial
#print axioms PseudoRiemannian.ADMMetric.spatial_deriv_christoffel_normal

-- PenroseFuture
#print axioms PseudoRiemannian.Penrose.SplitAtlas.step_time_lt
#print axioms PseudoRiemannian.Penrose.SplitAtlas.time_lt
#print axioms PseudoRiemannian.Penrose.SplitAtlas.vertical_step
#print axioms PseudoRiemannian.Penrose.SplitAtlas.future_vertical
#print axioms PseudoRiemannian.Penrose.SplitAtlas.future_nonempty
#print axioms PseudoRiemannian.Penrose.SplitAtlas.future_proper
#print axioms PseudoRiemannian.Penrose.SplitAtlas.future_frontier_not_compact

-- PenroseGlobal
#print axioms PseudoRiemannian.Penrose.frontier_not_compact
#print axioms PseudoRiemannian.Penrose.terminal_time_le
#print axioms PseudoRiemannian.Penrose.isCompact_timeSlab
#print axioms PseudoRiemannian.Penrose.exists_missing_time
#print axioms PseudoRiemannian.Penrose.NullData.Segment.restrict
#print axioms PseudoRiemannian.Penrose.SplitAtlas.RegularOpticsAt.riccati
#print axioms PseudoRiemannian.Penrose.generator_bound
#print axioms PseudoRiemannian.Penrose.null_geodesic_incompleteness

-- PenroseGlobalExistence
#print axioms PseudoRiemannian.Penrose.exists_short_null_segment
#print axioms PseudoRiemannian.Penrose.null_geodesic_incompleteness_one_chart

-- PenroseGlobalFlow
#print axioms PseudoRiemannian.Penrose.Trajectory.continuousOn
#print axioms PseudoRiemannian.Penrose.trajectory_endpoint_stability
#print axioms PseudoRiemannian.Penrose.trajectory_endpoint_unique
#print axioms PseudoRiemannian.Penrose.continuous_trajectory_endpoint
#print axioms PseudoRiemannian.Penrose.SprayLift.exists_continuous_flow

-- PenroseGlobalSpray
#print axioms PseudoRiemannian.Penrose.chartSpray_smooth
#print axioms PseudoRiemannian.Penrose.phaseCurve_hasDerivAt
#print axioms PseudoRiemannian.Penrose.exists_continuous_chart_flow

-- PenroseIndex
#print axioms PseudoRiemannian.Penrose.NullData.Segment.ricciAlong_eq
#print axioms PseudoRiemannian.Penrose.NullData.Segment.continuousOn_ricciAlong
#print axioms PseudoRiemannian.Penrose.NullData.Segment.ricciAlong_nonneg
#print axioms PseudoRiemannian.Penrose.tracedIndexForm_zero_linear
#print axioms PseudoRiemannian.Penrose.tracedIndexForm_linear_le
#print axioms PseudoRiemannian.Penrose.generator_bound_of_index
#print axioms PseudoRiemannian.Penrose.incomplete_from_index
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.incomplete_of_trapped_index

-- PenroseInitial
#print axioms PseudoRiemannian.Penrose.Surface.Normals.initial_data
#print axioms PseudoRiemannian.Penrose.Surface.Normals.initial_along
#print axioms PseudoRiemannian.Penrose.Surface.Normals.initial_expansion

-- PenroseSurface
#print axioms PseudoRiemannian.Penrose.Surface.point_mem
#print axioms PseudoRiemannian.Penrose.Surface.Normals.expansion_eq
#print axioms PseudoRiemannian.Penrose.Surface.Normals.GeneratesBoundary.optical_data
#print axioms PseudoRiemannian.Penrose.Surface.Normals.incomplete_from_spray
#print axioms PseudoRiemannian.Penrose.Surface.Normals.incomplete_of_trapped

-- PenroseTransport
#print axioms PseudoRiemannian.ChartTransition.jacobian_christoffel
#print axioms PseudoRiemannian.ChartTransition.geodesicAt
#print axioms PseudoRiemannian.ChartTransition.null_tangent
#print axioms PseudoRiemannian.Penrose.SplitAtlas.transport

-- ScreenExpansion
#print axioms PseudoRiemannian.MetricField.trace_eq_null_screen
#print axioms PseudoRiemannian.MetricField.nullExpansion_eq_screenTrace

-- TrappedSurface
#print axioms PseudoRiemannian.RoundSphere.fibre_smooth
#print axioms PseudoRiemannian.RoundSphere.fibre_embedding
#print axioms PseudoRiemannian.RoundSphere.fibre_compact
#print axioms PseudoRiemannian.RoundSphere.sphere_nonempty
#print axioms PseudoRiemannian.RoundSphere.fibre_deriv
#print axioms PseudoRiemannian.RoundSphere.fibre_injective_deriv
#print axioms PseudoRiemannian.RoundSphere.tangent_rank
#print axioms PseudoRiemannian.RoundSphere.ambient_rank
#print axioms PseudoRiemannian.RoundSphere.unitMetric_pos
#print axioms PseudoRiemannian.RoundSphere.metric_fibre
#print axioms PseudoRiemannian.RoundSphere.induced_pos
#print axioms PseudoRiemannian.RoundSphere.lapse_neg
#print axioms PseudoRiemannian.RoundSphere.metric_radial
#print axioms PseudoRiemannian.RoundSphere.future_timelike
#print axioms PseudoRiemannian.RoundSphere.normal_future
#print axioms PseudoRiemannian.RoundSphere.normal_null
#print axioms PseudoRiemannian.RoundSphere.normal_orthogonal
#print axioms PseudoRiemannian.RoundSphere.normals_transverse
#print axioms PseudoRiemannian.RoundSphere.secondForm_eq
#print axioms PseudoRiemannian.RoundSphere.shape_spec
#print axioms PseudoRiemannian.RoundSphere.expansion_normal
#print axioms PseudoRiemannian.RoundSphere.expansion_eq_chart
#print axioms PseudoRiemannian.RoundSphere.future_radius_neg
#print axioms PseudoRiemannian.RoundSphere.normal_exhaustion
#print axioms PseudoRiemannian.RoundSphere.future_expansion_neg
#print axioms PseudoRiemannian.RoundSphere.compact_negative_initial_data
#print axioms PseudoRiemannian.RoundSphere.metric_pos_perp
#print axioms PseudoRiemannian.RoundSphere.schwarzschild_trapped_sphere

-- TrappedSurfaceChart
#print axioms PseudoRiemannian.RoundSphere.polarVec_mem
#print axioms PseudoRiemannian.RoundSphere.polarVec_contDiff
#print axioms PseudoRiemannian.RoundSphere.polar_smooth
#print axioms PseudoRiemannian.RoundSphere.angular_coe
#print axioms PseudoRiemannian.RoundSphere.polar_deriv
#print axioms PseudoRiemannian.RoundSphere.unitMetric_angular
#print axioms PseudoRiemannian.RoundSphere.metric_eq_schwarzschild
#print axioms PseudoRiemannian.RoundSphere.normal_eq_schwarzschild

-- TrappedSurfaceIndex
#print axioms PseudoRiemannian.RoundSphere.null_ray_ricci
#print axioms PseudoRiemannian.RoundSphere.index_nonnegative_iff
#print axioms PseudoRiemannian.RoundSphere.index_linear_at_radius

-- TrappedSurfaceRays
#print axioms PseudoRiemannian.MetricField.IsTwistFreeAffineNullCongruence.integral_geodesic
#print axioms PseudoRiemannian.RoundSphere.normal_secondForm_along_ray
#print axioms PseudoRiemannian.RoundSphere.null_ray_initial_data
#print axioms PseudoRiemannian.RoundSphere.null_ray_geodesic
#print axioms PseudoRiemannian.RoundSphere.null_ray_curvature
#print axioms PseudoRiemannian.RoundSphere.null_ray_no_endpoint

-- KerrSchild
#print axioms PseudoRiemannian.isOpen_kerrSchildDomain
#print axioms PseudoRiemannian.kerrSchildMatrix_det
#print axioms PseudoRiemannian.kerrSchildMetric_analyticAt
#print axioms PseudoRiemannian.kerrSchildMetric_isSmooth

-- KerrSchildBackground
#print axioms PseudoRiemannian.kerrSchild_minkowski_pullback
#print axioms PseudoRiemannian.kerrSchild_zero_mass_flat

-- KerrSchildFrame
#print axioms PseudoRiemannian.kerrSchild_rank_one
#print axioms PseudoRiemannian.kerrSchild_ell_null
#print axioms PseudoRiemannian.kerrSchildCoframeMatrix_det
#print axioms PseudoRiemannian.kerrSchildCoframe_isSmooth
#print axioms PseudoRiemannian.kerrSchild_lower_radialNormal
#print axioms PseudoRiemannian.kerrSchild_inv_rr
#print axioms PseudoRiemannian.kerrSchild_horizon_null
#print axioms PseudoRiemannian.kerrSchild_horizon_mem
#print axioms PseudoRiemannian.kerrSchild_both_horizons

-- KerrSchildTransition
#print axioms PseudoRiemannian.kerrSchildToBL_inverse
#print axioms PseudoRiemannian.kerrSchild_smooth_inverse
#print axioms PseudoRiemannian.jacobian_kerrSchildToBL
#print axioms PseudoRiemannian.det_jacobian_kerrSchildToBL
#print axioms PseudoRiemannian.kerrSchild_isometry
#print axioms PseudoRiemannian.kerrSchildTransition_toFun
#print axioms PseudoRiemannian.kerrSchildTransition_overlap
#print axioms PseudoRiemannian.kerrSchild_ricci_zero_of_delta_pos
#print axioms PseudoRiemannian.kerrSchild_einstein_zero_of_delta_pos
#print axioms PseudoRiemannian.kerrSchild_kretschmann_of_delta_pos

-- KerrSchildVacuum
#print axioms PseudoRiemannian.kerrSchild_eventually_overlap
#print axioms PseudoRiemannian.kerrSchild_ricci_zero
#print axioms PseudoRiemannian.kerrSchild_scalarCurvature_zero
#print axioms PseudoRiemannian.kerrSchild_einstein_zero
#print axioms PseudoRiemannian.kerrSchild_kretschmann

-- Penrose theorem and causal geometry

-- PenroseAdapted
#print axioms PseudoRiemannian.Penrose.extend_curve_germ
#print axioms PseudoRiemannian.Penrose.Surface.chart_edges

-- PenroseAdaptedSurface
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.initial_velocity_chart
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.fermi_edges_of_adapted
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.fermi_of_adapted

-- PenroseApprox
#print axioms PseudoRiemannian.Penrose.smooth_jet_approx
#print axioms PseudoRiemannian.Penrose.ScreenTrial.smooth_approx
#print axioms PseudoRiemannian.Penrose.nonnegativeScreenIndex_of_smooth

-- PenroseAtlasFlow
#print axioms PseudoRiemannian.Penrose.stability_before_exit
#print axioms PseudoRiemannian.Penrose.NullData.Ray.tendsto_endpoint
#print axioms PseudoRiemannian.Penrose.NullData.Ray.endpoint_unique
#print axioms PseudoRiemannian.Penrose.exists_continuous_atlas_flow

-- PenroseAtlasFlowExtend
#print axioms PseudoRiemannian.Penrose.SplitAtlas.RegularNullAt.congr
#print axioms PseudoRiemannian.Penrose.NullData.Segment.extend

-- PenroseAtlasFlowMaximal
#print axioms PseudoRiemannian.Penrose.NullData.Segment.same_endpoint
#print axioms PseudoRiemannian.Penrose.NullData.maximal_ray

-- PenroseCornerDeform
#print axioms PseudoRiemannian.Penrose.EnergyJetOn.uniform_neg
#print axioms PseudoRiemannian.Penrose.SplitAtlas.future_of_negative_corner_jet

-- PenroseCornerDeformIntegral
#print axioms PseudoRiemannian.Penrose.exists_smooth_longitudinal_correction_on
#print axioms PseudoRiemannian.Penrose.exists_smooth_corner_correction
#print axioms PseudoRiemannian.Penrose.SplitAtlas.integral_nonneg_of_corner_competitors

-- PenroseCorners
#print axioms PseudoRiemannian.Penrose.Surface.orthogonal_departure
#print axioms PseudoRiemannian.Penrose.SplitAtlas.no_null_corner

-- PenroseDeform
#print axioms PseudoRiemannian.Penrose.exists_longitudinal_correction
#print axioms PseudoRiemannian.Penrose.uniform_variation_parameter
#print axioms PseudoRiemannian.Penrose.EnergyJet.uniform_neg
#print axioms PseudoRiemannian.Penrose.SplitAtlas.future_of_negative_jet
#print axioms PseudoRiemannian.Penrose.SplitAtlas.future_of_integral_neg
#print axioms PseudoRiemannian.Penrose.SplitAtlas.integral_nonneg_of_competitors

-- PenroseDeformGlue
#print axioms PseudoRiemannian.Penrose.SplitAtlas.profileFamily_of_local

-- PenroseDeformSmooth
#print axioms PseudoRiemannian.Penrose.exists_smooth_longitudinal_correction
#print axioms PseudoRiemannian.Penrose.SplitAtlas.integral_nonneg_of_smooth_competitors

-- PenroseDeformStrip
#print axioms PseudoRiemannian.Penrose.SplitAtlas.profileFamily_of_strip
#print axioms PseudoRiemannian.Penrose.SplitAtlas.hasStrip_of_chart

-- PenroseDiamonds
#print axioms PseudoRiemannian.Penrose.SplitAtlas.closed_reaches_of_diamonds
#print axioms PseudoRiemannian.Penrose.SplitAtlas.causalLaws_of_diamonds

-- PenroseDirections
#print axioms PseudoRiemannian.Penrose.parallel_null
#print axioms PseudoRiemannian.Penrose.screen_dichotomy
#print axioms PseudoRiemannian.Penrose.timelike_tilt

-- PenroseFermiFormula
#print axioms PseudoRiemannian.Penrose.fermiMap_smooth
#print axioms PseudoRiemannian.Penrose.fermiMap_central
#print axioms PseudoRiemannian.Penrose.fermiMap_0
#print axioms PseudoRiemannian.Penrose.fermiMap_1
#print axioms PseudoRiemannian.Penrose.fermiMap_2
#print axioms PseudoRiemannian.Penrose.fermiMap_00
#print axioms PseudoRiemannian.Penrose.fermiMap_01
#print axioms PseudoRiemannian.Penrose.fermiMap_11

-- PenroseFocal
#print axioms PseudoRiemannian.Penrose.FocalField.index_trial
#print axioms PseudoRiemannian.Penrose.FocalField.exists_negative_trial

-- PenroseFocalComparison
#print axioms PseudoRiemannian.Penrose.NullData.Segment.jacobiSystem
#print axioms PseudoRiemannian.Penrose.NullData.Segment.negative_index_of_focal
#print axioms PseudoRiemannian.Penrose.NullData.Segment.jacobi_of_screenIndex
#print axioms PseudoRiemannian.Penrose.NullData.Segment.nonnegativeIndex_of_screenIndex

-- PenroseFocalMatrix
#print axioms PseudoRiemannian.Penrose.JacobiSystem.focalField
#print axioms PseudoRiemannian.Penrose.JacobiSystem.negative_index_of_focal
#print axioms PseudoRiemannian.Penrose.JacobiSystem.det_ne_zero_of_nonnegative

-- PenroseGenerator
#print axioms PseudoRiemannian.Penrose.NullData.Segment.nullArc
#print axioms PseudoRiemannian.Penrose.SplitAtlas.hit_or_reach_end
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.initial_parallel
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.cover_of_survival
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.missing_segment

-- PenroseGlobalExistence
#print axioms PseudoRiemannian.Penrose.exists_local_null_geodesic

-- PenroseJacobi
#print axioms PseudoRiemannian.Penrose.ScreenJacobi.wronskian_zero
#print axioms PseudoRiemannian.Penrose.ScreenJacobi.det_deriv
#print axioms PseudoRiemannian.Penrose.ScreenJacobi.rate_deriv
#print axioms PseudoRiemannian.Penrose.ScreenJacobi.expansion_zero
#print axioms PseudoRiemannian.Penrose.ScreenJacobi.rate_sq_ge
#print axioms PseudoRiemannian.Penrose.ScreenJacobi.riccati
#print axioms PseudoRiemannian.Penrose.ScreenJacobi.time_le
#print axioms PseudoRiemannian.Penrose.ScreenJacobi.nonneg_index

-- PenroseJacobiIndex
#print axioms PseudoRiemannian.Penrose.tracedIndexForm_nonneg_of_riccati

-- PenroseJacobiIVP
#print axioms PseudoRiemannian.Penrose.TidalOn.exists_jacobiSystem
#print axioms PseudoRiemannian.Penrose.TidalOn.exists_screenJacobi
#print axioms PseudoRiemannian.Penrose.time_le_of_screenIndex

-- PenroseJacobiIVPCompact
#print axioms PseudoRiemannian.Penrose.exists_solution_of_uniform_lipschitz

-- PenroseJacobiVariation
#print axioms PseudoRiemannian.MetricField.screenTidal_project
#print axioms PseudoRiemannian.Penrose.Variation.jacobi_equation
#print axioms PseudoRiemannian.Penrose.JacobiPatch.symmetric
#print axioms PseudoRiemannian.Penrose.JacobiPatch.trace
#print axioms PseudoRiemannian.Penrose.JacobiPatch.velocity
#print axioms PseudoRiemannian.Penrose.JacobiPatch.acceleration
#print axioms PseudoRiemannian.Penrose.NullData.Segment.screenJacobi
#print axioms PseudoRiemannian.Penrose.NullData.Segment.nonnegativeIndex_of_jacobi

-- PenroseOpen
#print axioms PseudoRiemannian.Penrose.SplitAtlas.future_cone_nhds
#print axioms PseudoRiemannian.Penrose.SplitAtlas.timelike_chord_nhds
#print axioms PseudoRiemannian.Penrose.SplitAtlas.timelike_chord
#print axioms PseudoRiemannian.Penrose.SplitAtlas.isOpen_future
#print axioms PseudoRiemannian.Penrose.SplitAtlas.notMem_future_of_mem_frontier
#print axioms PseudoRiemannian.Penrose.SplitAtlas.isOpen_past
#print axioms PseudoRiemannian.Penrose.SplitAtlas.future_of_closure_step
#print axioms PseudoRiemannian.Penrose.SplitAtlas.frontier_achronal

-- PenroseOpenTransport
#print axioms PseudoRiemannian.Penrose.SplitAtlas.future_iff_inner_neg
#print axioms PseudoRiemannian.Penrose.SplitAtlas.inner_mulVec_transition
#print axioms PseudoRiemannian.Penrose.SplitAtlas.change_velocity
#print axioms PseudoRiemannian.Penrose.SplitAtlas.futureTimelikeAt_of_chart

-- PenroseOptical
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.penrose_optical_of_null_fermi_charts

-- PenroseOrder
#print axioms PseudoRiemannian.Penrose.SplitAtlas.NullArc.reaches
#print axioms PseudoRiemannian.Penrose.SplitAtlas.reaches_of_timelike
#print axioms PseudoRiemannian.Penrose.SplitAtlas.CausalLaws.past_closed
#print axioms PseudoRiemannian.Penrose.SplitAtlas.CausalLaws.from_closure
#print axioms PseudoRiemannian.Penrose.SplitAtlas.CausalLaws.first_null
#print axioms PseudoRiemannian.Penrose.SplitAtlas.CausalLaws.last_time

-- PenroseOrientation
#print axioms PseudoRiemannian.Penrose.SplitAtlas.null_time_ne_zero
#print axioms PseudoRiemannian.Penrose.SplitAtlas.null_future_iff_inner_neg
#print axioms PseudoRiemannian.Penrose.SplitAtlas.segment_future

-- PenrosePushUp
#print axioms PseudoRiemannian.Penrose.SplitAtlas.push_right_arc
#print axioms PseudoRiemannian.Penrose.SplitAtlas.push_left_arc
#print axioms PseudoRiemannian.Penrose.SplitAtlas.push_right
#print axioms PseudoRiemannian.Penrose.SplitAtlas.push_left
#print axioms PseudoRiemannian.Penrose.SplitAtlas.causalLaws_of_closed

-- PenrosePushUpLocal
#print axioms PseudoRiemannian.Penrose.SplitAtlas.local_push

-- PenroseRayUnique
#print axioms PseudoRiemannian.Penrose.local_ray_match

-- PenroseScreen
#print axioms PseudoRiemannian.MetricField.curvatureOp_inner
#print axioms PseudoRiemannian.MetricField.curvatureOp_skew
#print axioms PseudoRiemannian.MetricField.curvatureOp_self_tidal
#print axioms PseudoRiemannian.MetricField.jacobiVector_self
#print axioms PseudoRiemannian.MetricField.screenTidal_symm
#print axioms PseudoRiemannian.MetricField.screenTidal_smul
#print axioms PseudoRiemannian.MetricField.ricci_eq_screenTidal

-- PenroseScreenBoundary
#print axioms PseudoRiemannian.Penrose.Surface.parametrization_regular
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.boundary_acceleration
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.boundary_trace

-- PenroseScreenEdge
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.trace_eq_of_chart

-- PenroseScreenFermi
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi.tidal_continuous
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi.screenWitness

-- PenroseScreenIndex
#print axioms PseudoRiemannian.Penrose.NullData.Segment.tidal_trace
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.integrated_screen_trace
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.bound_of_screen

-- PenroseScreenTransport
#print axioms PseudoRiemannian.ChartTransition.acceleration_in_normal_coordinates
#print axioms PseudoRiemannian.ChartTransition.inner_pushforward

-- PenroseTheorem
#print axioms PseudoRiemannian.Penrose.SplitAtlas.achronal_of_outside
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.finite_lifetime_of_bound
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.penrose_of_null_fermi_charts
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.penrose_of_screen_index

-- PenroseTransport
#print axioms PseudoRiemannian.ChartTransition.chartQuadratic
#print axioms PseudoRiemannian.ChartTransition.chartVelocity
#print axioms PseudoRiemannian.ChartTransition.chartAccel

-- PenroseVariation
#print axioms PseudoRiemannian.Penrose.Variation.pair_diff
#print axioms PseudoRiemannian.Penrose.Variation.pair_deriv
#print axioms PseudoRiemannian.Penrose.Variation.vel_reg
#print axioms PseudoRiemannian.Penrose.Variation.dvel_diff
#print axioms PseudoRiemannian.Penrose.Variation.first_variation
#print axioms PseudoRiemannian.Penrose.Variation.second_variation
#print axioms PseudoRiemannian.Penrose.Variation.row
#print axioms PseudoRiemannian.Penrose.Variation.col
#print axioms PseudoRiemannian.Penrose.Variation.energy_slice
#print axioms PseudoRiemannian.Penrose.Variation.longitudinal_deriv
#print axioms PseudoRiemannian.Penrose.Variation.energy_second

-- PenroseVariationBound
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.generator_bound_of_variations

-- PenroseVariationFermi
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi.hasStrip
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi.variations
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.generator_bound_of_fermi

-- PenroseVariationFermiStrip
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi.strip_central
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi.strip_edge
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi.strip_profile

-- PenroseVariationJet
#print axioms PseudoRiemannian.Penrose.Variation.LinearProfile.first
#print axioms PseudoRiemannian.Penrose.Variation.LinearProfile.second
#print axioms PseudoRiemannian.Penrose.energyJet_of_linear_profiles

-- PenroseVariationProfiles
#print axioms PseudoRiemannian.Penrose.SplitAtlas.integral_nonneg_of_profiles

-- PenroseVariationPullback
#print axioms PseudoRiemannian.Penrose.Variation.Regular.of_le
#print axioms PseudoRiemannian.Penrose.Variation.contDiffOn_point
#print axioms PseudoRiemannian.Penrose.Variation.differentiableAt_point
#print axioms PseudoRiemannian.Penrose.Variation.differentiableAt_tangent
#print axioms PseudoRiemannian.Penrose.Variation.metric_compatibility
#print axioms PseudoRiemannian.Penrose.Variation.torsion
#print axioms PseudoRiemannian.Penrose.Variation.commutator

-- PenroseVariationStrip
#print axioms PseudoRiemannian.Penrose.Variation.bend_zero
#print axioms PseudoRiemannian.Penrose.Variation.corrected_regular
#print axioms PseudoRiemannian.Penrose.Variation.corrected_mem
#print axioms PseudoRiemannian.Penrose.Variation.corrected_vel
#print axioms PseudoRiemannian.Penrose.Variation.corrected_time
#print axioms PseudoRiemannian.Penrose.Variation.corrected_acceleration
#print axioms PseudoRiemannian.Penrose.Variation.corrected_longitudinal
#print axioms PseudoRiemannian.Penrose.Variation.StripProfile.realize

-- PenroseVectorBoundaryAdapted
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.vectorBoundary_of_adapted

-- PenroseVectorBoundaryHessian
#print axioms PseudoRiemannian.Penrose.surface_line_jet
#print axioms PseudoRiemannian.Penrose.surface_line_velocity
#print axioms PseudoRiemannian.Penrose.surfaceShape_symmetric
#print axioms PseudoRiemannian.Penrose.surfaceShape_acceleration

-- PenroseVectorDensity
#print axioms PseudoRiemannian.Penrose.screenLift_smooth
#print axioms PseudoRiemannian.Penrose.screenLift_deriv
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi.lift_perp
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi.lift_inner
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi.lift_tidal

-- PenroseVectorFormula
#print axioms PseudoRiemannian.Penrose.vectorMap_smooth
#print axioms PseudoRiemannian.Penrose.vectorMap_central
#print axioms PseudoRiemannian.Penrose.vectorMap_start
#print axioms PseudoRiemannian.Penrose.vectorMap_end
#print axioms PseudoRiemannian.Penrose.vectorMap_0
#print axioms PseudoRiemannian.Penrose.vectorMap_1
#print axioms PseudoRiemannian.Penrose.vectorMap_00
#print axioms PseudoRiemannian.Penrose.vectorMap_01
#print axioms PseudoRiemannian.Penrose.vectorMap_11

-- PenroseVectorFormulaStrip
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi.vectorStrip_regular
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi.vectorStrip_central
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi.vectorStrip_mem
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi.vectorStrip_vel
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi.vectorStrip_acceleration
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi.vectorStrip_longitudinal

-- PenroseVectorIntegral
#print axioms PseudoRiemannian.Penrose.TidalOn.density_continuous
#print axioms PseudoRiemannian.Penrose.ScreenTrial.index_eq_integrals

-- PenroseVectorJet
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi.cornerCompetitor_of_screen

-- PenroseVectorJetEnergy
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi.screenStrip_energy
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi.screenStrip_piece

-- PenroseVectorJetLocal
#print axioms PseudoRiemannian.Penrose.Variation.halfSpeed_cont
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi.worldCurve_piece

-- PenroseVectorShift
#print axioms PseudoRiemannian.Penrose.edgeShift_zero
#print axioms PseudoRiemannian.Penrose.edgeShift_smooth
#print axioms PseudoRiemannian.Penrose.edgeShift_first
#print axioms PseudoRiemannian.Penrose.edgeShift_second
#print axioms PseudoRiemannian.Penrose.vectorMap_joint

-- PenroseVectorSign
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi.nonnegative_screen_index

-- PenroseVectorTidal
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi.tidal_on
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi.trace_nonneg

-- Causal geometry, Fermi charts and Milne example

-- PenroseCausalCurve
#print axioms PseudoRiemannian.Penrose.SplitAtlas.curveReaches_of_reaches
#print axioms PseudoRiemannian.Penrose.SplitAtlas.relation_of_curveReaches
#print axioms PseudoRiemannian.Penrose.SplitAtlas.relation_of_reaches
#print axioms PseudoRiemannian.Penrose.SplitAtlas.curveReaches_iff_of_replacement
#print axioms PseudoRiemannian.Penrose.SplitAtlas.compact_diamonds_of_curveReaches

-- PenroseCausalCurveCompact
#print axioms PseudoRiemannian.Penrose.SplitAtlas.compact_diamond_of_enclosure
#print axioms PseudoRiemannian.Penrose.SplitAtlas.compact_diamonds_of_larger

-- PenroseCausalCurveFinite
#print axioms PseudoRiemannian.Penrose.compact_saturation
#print axioms PseudoRiemannian.Penrose.along_open_cover

-- PenroseCausalCurveMilne
#print axioms PseudoRiemannian.Penrose.Milne.reaches_of_causal

-- PenroseCausalCurveMilneGeo
#print axioms PseudoRiemannian.Penrose.Milne.projected_leg

-- PenroseCausalCurveMilneLine
#print axioms PseudoRiemannian.Penrose.Milne.translate_future
#print axioms PseudoRiemannian.Penrose.Milne.project_develop
#print axioms PseudoRiemannian.Penrose.Milne.project_continuous
#print axioms PseudoRiemannian.Penrose.Milne.line_in_chart

-- PenroseChronology
#print axioms PseudoRiemannian.Penrose.SplitAtlas.chronology_of_antisymm
#print axioms PseudoRiemannian.Penrose.SplitAtlas.proper_of_chronology
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.normalCharts_of_fermi
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.penrose_of_chronology
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.penrose_optical_of_chronology

-- PenroseClockDiamonds
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.reaches_before
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.before_flow
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.before_irrefl
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.closed_of_diamonds
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.clockData

-- PenroseFermiJet
#print axioms PseudoRiemannian.Penrose.FermiJet.axis_zero
#print axioms PseudoRiemannian.Penrose.FermiJet.axis_succ
#print axioms PseudoRiemannian.Penrose.FermiJet.open_strip
#print axioms PseudoRiemannian.Penrose.FermiJet.tube_axis
#print axioms PseudoRiemannian.Penrose.FermiJet.H_symm
#print axioms PseudoRiemannian.Penrose.FermiJet.regular_tube
#print axioms PseudoRiemannian.Penrose.FermiJet.transverse_jacobian
#print axioms PseudoRiemannian.Penrose.FermiJet.axis_mem
#print axioms PseudoRiemannian.Penrose.FermiJet.axis_hasDerivAt
#print axioms PseudoRiemannian.Penrose.FermiJet.axis_partial
#print axioms PseudoRiemannian.Penrose.FermiJet.jacobian_axis
#print axioms PseudoRiemannian.Penrose.FermiJet.time_hessian
#print axioms PseudoRiemannian.Penrose.FermiJet.hessian_axis
#print axioms PseudoRiemannian.Penrose.FermiJet.pullback_zero

-- PenroseFermiJetAdapted
#print axioms PseudoRiemannian.Penrose.SplitAtlas.adapted_of_tube

-- PenroseFermiJetExistence
#print axioms PseudoRiemannian.Penrose.FermiJet.exists_of_geodesic
#print axioms PseudoRiemannian.Penrose.SplitAtlas.adapted_of_regular_chart

-- PenroseFermiJetExtend
#print axioms PseudoRiemannian.Penrose.FermiJet.extend_coordinates

-- PenroseFermiJetFrame
#print axioms PseudoRiemannian.Penrose.FermiJet.complete_velocity
#print axioms PseudoRiemannian.Penrose.FermiJet.velocity_eq
#print axioms PseudoRiemannian.Penrose.FermiJet.transport_velocity
#print axioms PseudoRiemannian.Penrose.FermiJet.transport_regular
#print axioms PseudoRiemannian.Penrose.FermiJet.transport_C3
#print axioms PseudoRiemannian.Penrose.FermiJet.of_transport

-- PenroseFermiJetTube
#print axioms PseudoRiemannian.Penrose.FermiJet.continuous_axis
#print axioms PseudoRiemannian.Penrose.FermiJet.tube_neighbourhood
#print axioms PseudoRiemannian.Penrose.FermiJet.exists_tube
#print axioms PseudoRiemannian.Penrose.FermiJet.Tube.smooth_metric
#print axioms PseudoRiemannian.Penrose.FermiJet.Tube.straight
#print axioms PseudoRiemannian.Penrose.FermiJet.Tube.gamma_zero
#print axioms PseudoRiemannian.Penrose.FermiJet.Tube.flat

-- PenroseGenerator
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.missing_segment_of_proper

-- PenroseInjective
#print axioms PseudoRiemannian.Penrose.SplitAtlas.NullArc.injOn_of_antisymm

-- PenroseMilneAtlas
#print axioms PseudoRiemannian.Penrose.Milne.rayCharts
#print axioms PseudoRiemannian.Penrose.Milne.convergence
#print axioms PseudoRiemannian.Penrose.Milne.continuous_clock

-- PenroseMilneCausal
#print axioms PseudoRiemannian.Penrose.Milne.tau_pos
#print axioms PseudoRiemannian.Penrose.Milne.tau_continuous
#print axioms PseudoRiemannian.Penrose.Milne.tau_le_iff
#print axioms PseudoRiemannian.Penrose.Milne.Causal.refl
#print axioms PseudoRiemannian.Penrose.Milne.causal_closed
#print axioms PseudoRiemannian.Penrose.Milne.Causal.time_le
#print axioms PseudoRiemannian.Penrose.Milne.Causal.space_bound
#print axioms PseudoRiemannian.Penrose.Milne.compact_diamonds

-- PenroseMilneCausalChord
#print axioms PseudoRiemannian.Penrose.Milne.cone_chord

-- PenroseMilneCausalComparison
#print axioms PseudoRiemannian.Penrose.Milne.causal_of_curveReaches
#print axioms PseudoRiemannian.Penrose.Milne.causal_of_reaches

-- PenroseMilneCausalLift
#print axioms PseudoRiemannian.Penrose.Milne.lifted_iff
#print axioms PseudoRiemannian.Penrose.Milne.shortest_lift
#print axioms PseudoRiemannian.Penrose.Milne.norm_le_lift
#print axioms PseudoRiemannian.Penrose.Milne.causal_iff_lifted

-- PenroseMilneCausalOrder
#print axioms PseudoRiemannian.Penrose.Milne.Cone.add
#print axioms PseudoRiemannian.Penrose.Milne.Cone.boost
#print axioms PseudoRiemannian.Penrose.Milne.Lifted.trans
#print axioms PseudoRiemannian.Penrose.Milne.Causal.trans
#print axioms PseudoRiemannian.Penrose.Milne.Causal.eq_of_time_eq
#print axioms PseudoRiemannian.Penrose.Milne.Causal.antisymm

-- PenroseMilneCausalTemporal
#print axioms PseudoRiemannian.Penrose.Milne.recover_time_deriv_pos
#print axioms PseudoRiemannian.Penrose.Milne.milne_temporal

-- PenroseMilneCoord
#print axioms PseudoRiemannian.Penrose.Milne.coord_source
#print axioms PseudoRiemannian.Penrose.Milne.coord_apply
#print axioms PseudoRiemannian.Penrose.Milne.coord_embed
#print axioms PseudoRiemannian.Penrose.Milne.coord_inverse
#print axioms PseudoRiemannian.Penrose.Milne.boost_inner
#print axioms PseudoRiemannian.Penrose.Milne.deck_develop
#print axioms PseudoRiemannian.Penrose.Milne.local_deck

-- PenroseMilneMetric
#print axioms PseudoRiemannian.Penrose.Milne.flat_smooth
#print axioms PseudoRiemannian.Penrose.Milne.flat_metric
#print axioms PseudoRiemannian.Penrose.Milne.flat_clock
#print axioms PseudoRiemannian.Penrose.Milne.flat_gamma
#print axioms PseudoRiemannian.Penrose.Milne.flat_null_convergence
#print axioms PseudoRiemannian.Penrose.Milne.flat_isometry

-- PenroseMilnePatch
#print axioms PseudoRiemannian.Penrose.Milne.localLift_centre
#print axioms PseudoRiemannian.Penrose.Milne.localLift_symm
#print axioms PseudoRiemannian.Penrose.Milne.torusPatch_centre
#print axioms PseudoRiemannian.Penrose.Milne.torusPatch_symm
#print axioms PseudoRiemannian.Penrose.Milne.wrap_patch
#print axioms PseudoRiemannian.Penrose.Milne.patch_translation

-- PenroseMilnePenrose
#print axioms PseudoRiemannian.Penrose.Milne.reaches_iff
#print axioms PseudoRiemannian.Penrose.Milne.curves_iff
#print axioms PseudoRiemannian.Penrose.Milne.diamonds
#print axioms PseudoRiemannian.Penrose.Milne.temporal
#print axioms PseudoRiemannian.Penrose.Milne.chronological
#print axioms PseudoRiemannian.Penrose.Milne.adapted_normals
#print axioms PseudoRiemannian.Penrose.Milne.trapped
#print axioms PseudoRiemannian.Penrose.Milne.milne_penrose
#print axioms PseudoRiemannian.Penrose.Milne.milne_penrose_optical
#print axioms PseudoRiemannian.Penrose.Milne.exact_lifetime

-- PenroseMilneTrapAdapted
#print axioms PseudoRiemannian.Penrose.Milne.TrapChart.RayCharts.fixed_angles
#print axioms PseudoRiemannian.Penrose.Milne.TrapChart.RayCharts.adapted
#print axioms PseudoRiemannian.Penrose.Milne.TrapChart.RayCharts.nullArc
#print axioms PseudoRiemannian.Penrose.Milne.TrapChart.RayCharts.finiteLifetime

-- PenroseMilneTrapFrame
#print axioms PseudoRiemannian.Penrose.Milne.torusLift_regular
#print axioms PseudoRiemannian.Penrose.Milne.torusLift_tangent
#print axioms PseudoRiemannian.Penrose.Milne.normal_diff
#print axioms PseudoRiemannian.Penrose.Milne.normal_deriv
#print axioms PseudoRiemannian.Penrose.Milne.tangent_orthonormal
#print axioms PseudoRiemannian.Penrose.Milne.normal_null
#print axioms PseudoRiemannian.Penrose.Milne.normal_transverse
#print axioms PseudoRiemannian.Penrose.Milne.normal_orthogonal
#print axioms PseudoRiemannian.Penrose.Milne.embed_isEmbedding

-- PenroseMilneTrapLifetime
#print axioms PseudoRiemannian.Penrose.Milne.TrapChart.RayCharts.initial_eq
#print axioms PseudoRiemannian.Penrose.Milne.TrapChart.RayCharts.continuousInitial
#print axioms PseudoRiemannian.Penrose.Milne.TrapChart.RayCharts.agrees
#print axioms PseudoRiemannian.Penrose.Milne.TrapChart.RayCharts.lifetime_lt_one
#print axioms PseudoRiemannian.Penrose.Milne.TrapChart.RayCharts.lifetime_iff

-- PenroseMilneTrapRay
#print axioms PseudoRiemannian.Penrose.Milne.ray_zero
#print axioms PseudoRiemannian.Penrose.Milne.ray_continuousAt
#print axioms PseudoRiemannian.Penrose.Milne.TrapChart.RayCharts.ray_coord
#print axioms PseudoRiemannian.Penrose.Milne.TrapChart.RayCharts.ray_deriv
#print axioms PseudoRiemannian.Penrose.Milne.TrapChart.RayCharts.ray_regular
#print axioms PseudoRiemannian.Penrose.Milne.TrapChart.RayCharts.segment

-- PenroseMilneTrapStraight
#print axioms PseudoRiemannian.Penrose.Milne.TrapChart.RayCharts.straight_prefix
#print axioms PseudoRiemannian.Penrose.Milne.TrapChart.RayCharts.fixed_angles_on_prefix

-- PenroseMilneTrapSurface
#print axioms PseudoRiemannian.Penrose.Milne.TrapChart.regularThree
#print axioms PseudoRiemannian.Penrose.Milne.TrapChart.normal_ne
#print axioms PseudoRiemannian.Penrose.Milne.TrapChart.along_eq
#print axioms PseudoRiemannian.Penrose.Milne.TrapChart.expansion_eq

-- PenroseMilneTrapVertical
#print axioms PseudoRiemannian.Penrose.Milne.TrapChart.RayCharts.timelikeLines

-- PenroseMilneWedge
#print axioms PseudoRiemannian.Penrose.Milne.plus_develop
#print axioms PseudoRiemannian.Penrose.Milne.minus_develop
#print axioms PseudoRiemannian.Penrose.Milne.develop_mem
#print axioms PseudoRiemannian.Penrose.Milne.recover_develop
#print axioms PseudoRiemannian.Penrose.Milne.develop_recover
#print axioms PseudoRiemannian.Penrose.Milne.continuous_develop
#print axioms PseudoRiemannian.Penrose.Milne.continuous_recover

-- PenroseRegularCharts
#print axioms PseudoRiemannian.Penrose.SplitAtlas.fermi_of_regular_arc_charts

-- PenroseSpacetime
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.FlowGeometry.cauchy
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.FlowGeometry.incomplete

-- PenroseSpacetimeLifetime
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.incomplete_of_lifetime

-- PenroseSplitAtlas
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.timelike_iff
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.nullArc_iff
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.step_iff
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.chronological_iff
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.leg_iff
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.reaches_iff
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.compact_diamonds
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.timelike_lines

-- PenroseSplitFlow
#print axioms PseudoRiemannian.Penrose.FlowSection.hit_mem
#print axioms PseudoRiemannian.Penrose.FlowSection.hit_eq
#print axioms PseudoRiemannian.Penrose.FlowSection.hit_shift
#print axioms PseudoRiemannian.Penrose.FlowSection.hit_zero_iff
#print axioms PseudoRiemannian.Penrose.FlowSection.lt_hit_iff
#print axioms PseudoRiemannian.Penrose.FlowSection.hit_lt_iff
#print axioms PseudoRiemannian.Penrose.FlowSection.continuous_hit
#print axioms PseudoRiemannian.Penrose.FlowSection.closed_section
#print axioms PseudoRiemannian.Penrose.FlowSection.split_apply
#print axioms PseudoRiemannian.Penrose.FlowSection.split_symm_fst
#print axioms PseudoRiemannian.Penrose.FlowSection.split_symm_snd
#print axioms PseudoRiemannian.Penrose.FlowSection.frontier_not_compact

-- PenroseSplitFlowCauchy
#print axioms PseudoRiemannian.Penrose.ClockData.escape_of_no_endpoint
#print axioms PseudoRiemannian.Penrose.ClockData.score_past_curve
#print axioms PseudoRiemannian.Penrose.ClockData.balanced_curve
#print axioms PseudoRiemannian.Penrose.ClockData.exists_cauchy

-- PenroseSplitFlowClock
#print axioms PseudoRiemannian.Penrose.ClockData.score_nonneg
#print axioms PseudoRiemannian.Penrose.ClockData.continuous_score
#print axioms PseudoRiemannian.Penrose.ClockData.score_past
#print axioms PseudoRiemannian.Penrose.ClockData.score_lt
#print axioms PseudoRiemannian.Penrose.ClockData.score_pos
#print axioms PseudoRiemannian.Penrose.ClockData.balanced
#print axioms PseudoRiemannian.Penrose.ClockData.exists_section
#print axioms PseudoRiemannian.Penrose.FlowSection.preconnected
#print axioms PseudoRiemannian.Penrose.FlowSection.noncompact_iff

-- PenroseSplitFlowOrder
#print axioms PseudoRiemannian.Penrose.ClockData.reverse
#print axioms PseudoRiemannian.Penrose.ClockData.transitive
#print axioms PseudoRiemannian.Penrose.ClockData.escape

-- PenroseSplitFlowProper
#print axioms PseudoRiemannian.Penrose.exists_chronological_minimal
#print axioms PseudoRiemannian.Penrose.chronological_future_proper

-- PenroseSplitFlowThreshold
#print axioms PseudoRiemannian.Penrose.ClockData.threshold_nonneg
#print axioms PseudoRiemannian.Penrose.ClockData.threshold_le_one
#print axioms PseudoRiemannian.Penrose.ClockData.threshold_gt
#print axioms PseudoRiemannian.Penrose.ClockData.threshold_pos
#print axioms PseudoRiemannian.Penrose.ClockData.threshold_mono
#print axioms PseudoRiemannian.Penrose.ClockData.continuous_threshold
#print axioms PseudoRiemannian.Penrose.ClockData.threshold_past

-- PenroseTheorem
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.finite_lifetime_of_proper

-- PenroseTube
#print axioms PseudoRiemannian.Penrose.exists_compact_tube

-- PenroseTubeAxis
#print axioms PseudoRiemannian.Penrose.constant_metric_axis

-- PenroseTubeFrame
#print axioms PseudoRiemannian.Penrose.exists_fundamental_matrix
#print axioms PseudoRiemannian.Penrose.exists_parallel_matrix

-- PenroseTubeFrameODE
#print axioms PseudoRiemannian.Penrose.uniform_matrix_lipschitz
#print axioms PseudoRiemannian.Penrose.solve_matrix_column
#print axioms PseudoRiemannian.Penrose.matrix_solution_unique

-- PenroseTubeSmooth
#print axioms PseudoRiemannian.Penrose.tube_jacobian
#print axioms PseudoRiemannian.Penrose.linear_equiv_of_jacobian
#print axioms PseudoRiemannian.Penrose.exists_nonsingular_neighbourhood
#print axioms PseudoRiemannian.Penrose.exists_smooth_tube

-- Intrinsic Penrose foundations

-- PenroseSpacetimeLifetime
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.IncompleteFrom.incompleteAt
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.incomplete_from_lifetime

-- PenroseNextBundle
#print axioms PseudoRiemannian.Penrose.NormalizedNull.eq_of_smul
#print axioms PseudoRiemannian.Penrose.NormalizedNull.ofVector_eq_of_smul
#print axioms PseudoRiemannian.Penrose.NormalizedNull.eq_or_eq
#print axioms PseudoRiemannian.Penrose.NormalizedNull.exists_normal_basis
#print axioms PseudoRiemannian.Penrose.NormalizedNull.exists_pair
#print axioms PseudoRiemannian.Penrose.NormalizedNull.swap_pair
#print axioms PseudoRiemannian.Penrose.NormalizedNull.compare_pairs
#print axioms PseudoRiemannian.Penrose.Surface.normalFibre_exists_pair

-- PenroseNextBundleCovariance
#print axioms PseudoRiemannian.Penrose.patchDerivative_changeChart
#print axioms PseudoRiemannian.Penrose.patchExpansion_changeChart
#print axioms PseudoRiemannian.Penrose.eventually_matching_sheet

-- PenroseNextBundleExpansion
#print axioms PseudoRiemannian.Penrose.continuousAt_patchExpansion
#print axioms PseudoRiemannian.Penrose.patchExpansion_eq_trace

-- PenroseNextBundleLocal
#print axioms PseudoRiemannian.Penrose.NormalizedNull.locally_orthonormal_screen
#print axioms PseudoRiemannian.Penrose.NormalizedNull.locally_normalized_pair
#print axioms PseudoRiemannian.Penrose.Surface.patch_normal_fields

-- PenroseNextCauchy
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.CauchyData.sectionOfFlow
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.CauchyData.comparisonInputs
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.CauchyData.incomplete_direct
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.CauchyData.incomplete_optical

-- PenroseNextCausal
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.change_velocity
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.futureTimelikeAt_of_chart
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.future_cone_nhds
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.timelike_chord_nhds
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.timelike_chord
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.isOpen_future
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.notMem_future_of_mem_frontier
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.isOpen_past
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.isOpen_past_set
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.future_of_closure_step
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.frontier_achronal
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.NullArc.futureCausalAt
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.local_push_causal
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.push_right_causal_arc
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.push_left_causal_arc
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.push_right
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.push_left
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.mem_closure_chronological_past

-- PenroseNextCausalCurve
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.curveReaches_of_reaches
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.relation_of_curveReaches
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.curveReaches_iff_of_replacement
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.compact_diamonds_of_replacement
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.reaches_antisymm_of_curveReaches
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.push_right_curveReaches
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.push_left_curveReaches
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.mem_closure_past_of_curveReaches
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.reaches_of_curveReaches_of_closed

-- PenroseNextCausalFlow
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.future_open
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.orbit_endless
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.flowSection_of_cauchy
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.flowGeometry_of_cauchy
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.flowGeometry_of_curveReaches
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.flowGeometry_of_closed_curveReaches
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.curveReaches_iff_of_compact_chain_diamonds

-- PenroseNextComplete
#print axioms PseudoRiemannian.Penrose.LocalSolution.exists_uniform_radius
#print axioms PseudoRiemannian.Penrose.LocalSolution.glue
#print axioms PseudoRiemannian.Penrose.LocalSolution.extend_right
#print axioms PseudoRiemannian.Penrose.LocalSolution.extend_left
#print axioms PseudoRiemannian.Penrose.LocalSolution.extend_open_right
#print axioms PseudoRiemannian.Penrose.LocalSolution.extend_open_left

-- PenroseNextCompleteAtlas
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_complete_timelike_flow

-- PenroseNextCompleteExhaustion
#print axioms PseudoRiemannian.Penrose.exists_smooth_exhaustion
#print axioms PseudoRiemannian.Penrose.rateScale_pos
#print axioms PseudoRiemannian.Penrose.abs_rateScale_mul_le_one
#print axioms PseudoRiemannian.Penrose.contDiff_rateScale

-- PenroseNextCompleteFlow
#print axioms PseudoRiemannian.Penrose.LocalSolution.global_unique
#print axioms PseudoRiemannian.Penrose.LocalSolution.exists_flow_of_exhaustion

-- PenroseNextCompleteGlobal
#print axioms PseudoRiemannian.Penrose.LocalSolution.exhaustion_bound
#print axioms PseudoRiemannian.Penrose.LocalSolution.exists_global_of_exhaustion

-- PenroseNextCompleteLipschitz
#print axioms PseudoRiemannian.Penrose.local_manifold_flow_of_lipschitz

-- PenroseNextCompleteManifold
#print axioms PseudoRiemannian.Penrose.local_manifold_flow_of_picard
#print axioms PseudoRiemannian.Penrose.local_manifold_flow

-- PenroseNextCompleteScaled
#print axioms PseudoRiemannian.Penrose.exists_complete_rescaling

-- PenroseNextCompleteTimelike
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.TimelikeField.exists_flow_of_tangentSection

-- PenroseNextField
#print axioms PseudoRiemannian.OrthonormalCoframe.futureTimelike_finset_sum
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.localTimelike_future
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.localTimelike_contDiffOn
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.coord_mem_domain
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.tangentChange_inner
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.tangentChange_future
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.localConstant_future
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.tangentChange_sum_future

-- PenroseNextFieldExample
#print axioms PseudoRiemannian.Penrose.Reflection.coord_apply
#print axioms PseudoRiemannian.Penrose.Reflection.mem_source
#print axioms PseudoRiemannian.Penrose.Reflection.tangentChange_reflection
#print axioms PseudoRiemannian.Penrose.Reflection.reflectionConsistent

-- PenroseNextFieldGlobal
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_timelikeField

-- PenroseNextFieldTangent
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.tangentChange_eq_mfderiv
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.TimelikeField.mfderiv_toTangentSection
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.TimelikeField.contMDiff_toTangentSection

-- PenroseNextLabelSpace
#print axioms PseudoRiemannian.Penrose.NullData.Label.val_injective
#print axioms PseudoRiemannian.Penrose.NullData.LocalPairs.exists_compact_label_topology
#print axioms PseudoRiemannian.Penrose.NullData.t2Space_of_continuousInitial
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.exists_compact_hausdorff_label_topology

-- PenroseNextLocalLabels
#print axioms PseudoRiemannian.Penrose.NullData.reindex_continuous
#print axioms PseudoRiemannian.Penrose.NullData.compact_endpoints
#print axioms PseudoRiemannian.Penrose.NullData.localPairs_of_continuous
#print axioms PseudoRiemannian.Penrose.NullData.LocalPairs.permute
#print axioms PseudoRiemannian.Penrose.NullData.compact_paired_endpoints
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.localPairs_reorder
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.finite_lifetime_of_localPairs
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.penrose_of_localPairs
#print axioms PseudoRiemannian.Penrose.Surface.InitialNormals.penrose_optical_of_localPairs

-- PenroseNextMilne
#print axioms PseudoRiemannian.Penrose.Milne.reordered_expansion
#print axioms PseudoRiemannian.Penrose.Milne.reordered_charts
#print axioms PseudoRiemannian.Penrose.Milne.reordered_pairs
#print axioms PseudoRiemannian.Penrose.Milne.milne_local_direct
#print axioms PseudoRiemannian.Penrose.Milne.milne_local_optical

-- PenroseNextSmoothCover
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.subatlas_future_iff
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.smoothCover_of_all
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_complete_timelike_flow_of_cover

-- PenroseNextSurface
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.regularArcCharts_pullback
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.pull_regular
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.pull_tangent
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.NormalGerms.pull_expansion
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.NormalGerms.pull_pairs

-- PenroseNextTheorem
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.CauchyData.splitting_of_section
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.CauchyData.curve_iff
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.CauchyData.exists_splitting
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.CauchyData.penrose_direct
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.CauchyData.penrose_optical

-- PenroseNextTransport
#print axioms PseudoRiemannian.Penrose.covariant_change
#print axioms PseudoRiemannian.Penrose.parallel_change
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.tangentJacobian_comp
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.tangentJacobian_det_ne_zero
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.tangentJacobian_self
#print axioms PseudoRiemannian.Penrose.parallelCoeff_continuousOn
#print axioms PseudoRiemannian.Penrose.velocity_parallel
#print axioms PseudoRiemannian.Penrose.parallel_inner_hasDerivAt
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.tangentJacobian_velocity
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.tangentJacobian_inner
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.parallel_change_at
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.parallel_overlap_unique
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.parallel_switch_independent

-- PenroseNextTransportArc
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_chart_subdivision
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_chart_parallel_frame
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_subdivision_parallel_frame
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_compact_arc_parallel_frame
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.subdivisions_frames_eq

-- PenroseNextTransportTest
#print axioms PseudoRiemannian.Penrose.TransportRegression.two_chart_switches

-- PenroseNextTube
#print axioms PseudoRiemannian.Penrose.FermiJet.tube_axis_nonsingular_covariant
#print axioms PseudoRiemannian.Penrose.TubeSameJet.of_covariantHessian
#print axioms PseudoRiemannian.Penrose.tubeSplice_regular
#print axioms PseudoRiemannian.Penrose.tubeSplice_eq_left
#print axioms PseudoRiemannian.Penrose.tubeSplice_eq_right
#print axioms PseudoRiemannian.Penrose.TubeSameJet.splice
#print axioms PseudoRiemannian.Penrose.tubeTimeCutoff_regular
#print axioms PseudoRiemannian.Penrose.tubeTimeCutoff_zero
#print axioms PseudoRiemannian.Penrose.tubeTimeCutoff_one
#print axioms PseudoRiemannian.Penrose.exists_timeSplice_tube
#print axioms PseudoRiemannian.Penrose.FermiJet.tube_sameJet_transition
#print axioms PseudoRiemannian.Penrose.FermiJet.exists_transition_splice
#print axioms PseudoRiemannian.Penrose.exists_glued_eventTube
#print axioms PseudoRiemannian.Penrose.FermiJet.exists_event_transition_splice

-- PenroseNextTubeAssembly
#print axioms PseudoRiemannian.Penrose.exists_oneSeam_eventTube
#print axioms PseudoRiemannian.Penrose.FermiJet.splice_pullback_christoffel_zero

-- Intrinsic surface comparison

-- PenroseIntrinsicAffine
#print axioms PseudoRiemannian.Penrose.exists_affine_parameter

-- PenroseIntrinsicCausal
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.curve_interval_achronal
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.causal_arc_achronal
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.causal_arc_null
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.curveReaches_iff_of_achronal_null_replacement

-- PenroseIntrinsicCausalVariation
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.chartEnergy_smooth
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.arcJet_continuousAt
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.causal_arc_first_variation

-- PenroseIntrinsicCausalVelocity
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.arc_velocity_extension
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.chartEnergy_horizontal
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.arc_momentum_velocity

-- PenroseIntrinsicCausalWeight
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.arc_momentum_primitive
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.arc_weight
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.arc_weighted_stationarity
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.chartEnergy_vertical
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.arc_energy_continuous
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.arc_energy_negative_direction
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.causal_arc_weighted_first_variation
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.arc_weighted_momentum
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.causal_arc_momentum
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.curveReaches_iff_of_momentum_replacement

-- PenroseIntrinsicCurveSection
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.CauchyData.of_curve_section

-- PenroseIntrinsicEuler
#print axioms PseudoRiemannian.Penrose.weighted_velocity_parallel
#print axioms PseudoRiemannian.Penrose.geodesic_of_weighted_velocity

-- PenroseIntrinsicExpansion
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.param_ortho
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.paramGram_near
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.NormalGerms.traceIn_centre
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.NormalGerms.traceIn_change
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.NormalGerms.traceIn_continuous

-- PenroseIntrinsicFermi
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.RealizedTube.adapted
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.NormalGerms.normalTubes_of_regular
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.NormalGerms.normalCharts_of_tubes
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.CauchyData.penrose_direct_of_tubes
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.CauchyData.penrose_optical_of_tubes

-- PenroseIntrinsicFermiExtension
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.Inclusion.coords
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.Inclusion.metrics
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.Inclusion.regular
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.Inclusion.expansion
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.Inclusion.segment
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.Inclusion.step
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.Inclusion.outside
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.Inclusion.convergence
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.temporaryCharts_of_normalCharts
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.temporaryCharts_of_extension
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.outsideBound_direct
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.outsideBound_optical

-- PenroseIntrinsicLift
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.nullArc_of_chart_null
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.reaches_of_chart_null

-- PenroseIntrinsicLocalPairs
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.NormalGerms.Ordered.localPairs

-- PenroseIntrinsicMatch
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.IsRay.transport
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.NormalGerms.Ordered.eventually_match
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.NormalGerms.match_params

-- PenroseIntrinsicMatchBase
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.tangentChange_eq_fderiv
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.continuousAt_tangentChange
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.tangentChange_comp
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.fderiv_tangentChange_comp
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.tangentChange_inverse
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.match_continuous_pair

-- PenroseIntrinsicObserver
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_observer

-- PenroseIntrinsicPairExistence
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.exists_ordered

-- PenroseIntrinsicPairTrapped
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.pull_acceleration
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.NormalGerms.expansion_eq
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.NegativeOnNormals.apply_germ
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.Trapped.expansion_neg

-- PenroseIntrinsicReparam
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.param_apply
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.reparam_apply
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.param_smooth
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.symm_tendsto
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.reparam_tendsto
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.reparam_germ_at
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.reparam_germ
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.param_recovery
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.reparam_smooth
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.reparam_smooth_near
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.reparam_tangent_at
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.reparam_tangent
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.reparam_injective
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.reparam_bijective

-- PenroseIntrinsicReplacement
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.curveReaches_iff_of_orientation
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.chain_diamonds_of_curve_diamonds

-- PenroseIntrinsicSection
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.achronal_of_cauchy_flow
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.achronal_of_cauchy

-- PenroseIntrinsicSingle
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.HasTube.adapted
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.RegularArcCharts.hasTube

-- PenroseIntrinsicSplice
#print axioms PseudoRiemannian.Penrose.exists_chain_eventTube
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.jet_congr
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_jet_step
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_spliced_eventTube
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.SplicedTube.adapted
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_splicedTube

-- PenroseIntrinsicSpliceAlign
#print axioms PseudoRiemannian.Penrose.FermiJet.exists_frame_at
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_splicedTube_of_jets

-- PenroseIntrinsicSpliceFrames
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.RepresentsJet.frames
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_splicedTube_of_switches

-- PenroseIntrinsicSpliceShift
#print axioms PseudoRiemannian.Penrose.FermiJet.exists_on_interval
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_splicedTube_of_windows

-- PenroseIntrinsicSpliceSingle
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.HasTube.spliced

-- PenroseIntrinsicSubdivision
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.double_subdivision

-- PenroseIntrinsicTheorem
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.tubeCondition_of_regular
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.NormalGerms.futureNormal
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.NormalGerms.normalTubes
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.CauchyData.of_section
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.CauchyData.penrose_intrinsic_direct
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.CauchyData.penrose_intrinsic_optical

-- PenroseIntrinsicTrace
#print axioms PseudoRiemannian.Penrose.continuousAt_patchGramDet
#print axioms PseudoRiemannian.Penrose.continuousAt_patchExpansion_of_det_ne
#print axioms PseudoRiemannian.Penrose.patchGramDet_changeChart
#print axioms PseudoRiemannian.Penrose.patchExpansion_reparam

-- PenroseIntrinsicTubeCover
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.NullArc.exists_regular_tube
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.SplicedTube.realized
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.tubeCondition_of_cover

-- Local metric covers and temporary comparison charts

-- PenroseLocalComparison
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.ArcExtensions.temporary
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.CauchyData.using_arc_extensions

-- PenroseLocalFrame
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_observer_coframe

-- PenroseLocalLines
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart.futureTimelikeAt_iff
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart.continuousTime
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart.timelikeLines

-- PenroseLocalLinesChart
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart.inner_forward
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart.new_chart_regular
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart.velocity_forward
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart.future_in_chart

-- PenroseLocalMetric
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart.change_jacobian
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart.exists_chartMetric

-- PenroseLocalRegular
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.SplicedTube.regularChart

-- PenroseLocalTheorem
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart.adjoin_spliced
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart.adjoin_adapted
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.MetricCover.arcExtensions
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.CauchyData.penrose_local_direct
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.CauchyData.penrose_local_optical
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.penrose_curves_direct
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.penrose_curves_optical

-- PenroseLocalTime
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart.timeRow_eq
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart.exists_chartTime

-- PenroseLocalTimeRow
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart.timeRow_pos
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart.continuousAt_timeRow
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart.chartTime_of_rows

-- Classical Penrose bridges

-- ClassicalCauchy
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.PiecewiseTimelike.before
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.timelikeCauchy_of_cauchySection
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_piecewiseTimelike_interpolation
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.piecewiseTimelike_orbit
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_piecewiseTimelike_with_orbit_tails
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.achronal_of_timelikeCauchy
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.flowSection_of_timelikeCauchy
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.cauchySection_of_timelikeCauchy_of_clockData
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.timelikeCauchy_iff_cauchySection
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.CauchyData.of_timelike_cauchy

-- ClassicalCauchyGeometry
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_normalVariation
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.hasNormalVariations_of_c3
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.localTimelikeClosure_of_metricCover
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.closed_curve_graph_of_timelikeCauchy
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.curve_diamonds_of_timelikeCauchy

-- ClassicalCausal
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.LipschitzCausalArc.locallyLipschitzOn_chart
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.lipschitzCausalArc_of_futureCausalAt
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.lipschitzReaches_refl
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.LipschitzCausalArc.translate
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.LipschitzCausalArc.append
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.LipschitzReaches.trans
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.lipschitzReaches_of_curveReaches
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.lipschitzReaches_of_reaches
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.reaches_antisymm_of_lipschitzReaches

-- ClassicalCausalConvex
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.isOpen_chronologicalDiamond
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.chronologicalDiamond_causallyConvex
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.strongCausality_of_compact_diamonds
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_chronologicalDiamond_of_compact_diamonds
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.chronologicalDiamond_basis_of_compact_diamonds
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.strongCausality_of_timelikeCauchy
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.lipschitz_strongCausality_of_timelikeCauchy
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_chronologicalDiamond_of_timelikeCauchy
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.chronologicalDiamond_basis_of_timelikeCauchy

-- ClassicalCompactLength
#print axioms PseudoRiemannian.Penrose.C4Metric.curveReaches_of_timelike
#print axioms PseudoRiemannian.Penrose.C4Metric.exists_local_length_bound
#print axioms PseudoRiemannian.Penrose.C4Metric.timelike_length_bounded_on_compact
#print axioms PseudoRiemannian.Penrose.C4Metric.timelike_length_bounded_between_compacts
#print axioms PseudoRiemannian.Penrose.C4Metric.timelike_length_bounded_between

-- ClassicalConclusion
#print axioms PseudoRiemannian.Penrose.C4Metric.penrose_conclusion_iff

-- ClassicalConfinement
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.compact_diamond_of_enclosure
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.closed_lipschitzReaches_of_diamonds
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.compact_confinement
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.compact_graph_of_local_timelike_closure
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.chain_diamonds_of_lipschitz_diamonds

-- ClassicalCrossing
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.timelikeCauchy_iff_section_of_flow
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.timelikeCauchy_iff_section

-- ClassicalDiamonds
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.chain_diamonds_of_closed_cauchy
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.curve_diamonds_of_closed_cauchy
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.curve_diamonds_iff_closed_cauchy

-- ClassicalEmbedding
#print axioms PseudoRiemannian.Penrose.C4Metric.embeddedSurface_embed
#print axioms PseudoRiemannian.Penrose.C4Metric.embeddedVector_inner
#print axioms PseudoRiemannian.Penrose.C4Metric.embeddedVector_future
#print axioms PseudoRiemannian.Penrose.C4Metric.embeddedSurface_normal_iff
#print axioms PseudoRiemannian.Penrose.C4Metric.embeddedSurface_futureNormal_iff

-- ClassicalEndpoint
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_normalVariation_of_flow

-- ClassicalEscape
#print axioms PseudoRiemannian.Penrose.escape_sequence

-- ClassicalExit
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.badPair_exit_left
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.badPair_exit_right
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.badPair_step_left
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.badPair_step_right

-- ClassicalExpansion
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.expansionIn_smul
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.trapped_iff_two_null_expansions
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.NormalGerms.expansion_eq_expansionIn
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.NormalGerms.trapped_iff_expansion_neg
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.meanCurvatureVector_normal
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.expansionIn_eq_neg_inner_meanCurvatureVector
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.trapped_iff_meanCurvatureVector_pastTimelike
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EmbeddedSpacelikeSurface.patchExpansion_eq
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EmbeddedSpacelikeSurface.trapped_iff_patchExpansion_neg

-- ClassicalFiniteChainReduction
#print axioms PseudoRiemannian.Penrose.finite_chain_reduction

-- ClassicalFirstExit
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.no_first_exit_ae

-- ClassicalGaussLemma
#print axioms PseudoRiemannian.Penrose.Variation.gauss_boundary
#print axioms PseudoRiemannian.Penrose.terminalVelocity_regular
#print axioms PseudoRiemannian.Penrose.gaussLemma

-- ClassicalIntervalEnergy
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.NormalVariation.energy_locallyLipschitz

-- ClassicalLipschitz
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.reaches_of_lipschitz
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.lipschitzReaches_iff_curveReaches_of_c3
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.lipschitzReaches_iff_curveReaches
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.lipschitz_global_hyperbolicity_of_timelikeCauchy

-- ClassicalLipschitzSubdivision
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.reaches_of_lipschitz_of_local

-- ClassicalMeanCurvature
#print axioms PseudoRiemannian.Penrose.C4Metric.embeddedMeanCurvature_normal
#print axioms PseudoRiemannian.Penrose.C4Metric.embeddedSurface_expansion_eq
#print axioms PseudoRiemannian.Penrose.C4Metric.embeddedSurface_trapped_iff

-- ClassicalMeanInvariance
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.patchAcceleration_eq_patchDerivative
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.meanCurvatureVector_changeChart
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.meanCurvatureVector_congr
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EmbeddedSpacelikeSurface.toEventSurface_meanCurvatureVector_congr
#print axioms PseudoRiemannian.Penrose.C4Metric.embeddedMeanCurvature_changeTimeOrientation

-- ClassicalMeanReparam
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.patchExpansion_eq_neg_inner_meanCurvatureVector
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.paramChange_regular
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EventSurface.meanCurvatureVector_reparam
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EmbeddedSpacelikeSurface.toEventSurface_meanCurvatureVector_reparam
#print axioms PseudoRiemannian.Penrose.C4Metric.embeddedMeanCurvature_reparam
#print axioms PseudoRiemannian.Penrose.C4Metric.embeddedMeanCurvature_eq_of_range_eq

-- ClassicalNormalNeighbourhood
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.timeRow_cont
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.timeRow_ne
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.energy_cont
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.radial_step
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.radial_reaches
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.localTimelikeClosure_of_normal
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.geodesic_velocity_ne_zero

-- ClassicalNormalVariation
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.NormalVariation.regular_left
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.NormalVariation.regular_time
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.NormalVariation.velocity_regular
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.NormalVariation.diagonal_velocity
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.NormalVariation.correction_regular
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.NormalVariation.correction_integral
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.NormalVariation.correction_derivative
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.NormalVariation.linearization
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.HasNormalVariations.hasNormalNeighbourhoods

-- ClassicalNormalizedExpansion
#print axioms PseudoRiemannian.Penrose.C4Metric.normalize_future
#print axioms PseudoRiemannian.Penrose.C4Metric.normalizedExpansions_iff_trapped
#print axioms PseudoRiemannian.Penrose.C4Metric.normalizedExpansions_iff_past

-- ClassicalNormalizedTheorem
#print axioms PseudoRiemannian.Penrose.C4Metric.normalizedNullIncompleteness_iff
#print axioms PseudoRiemannian.Penrose.C4Metric.penrose_normalized_direct
#print axioms PseudoRiemannian.Penrose.C4Metric.penrose_normalized_optical

-- ClassicalPathIFT
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_local_path_family

-- ClassicalPathIntegral
#print axioms PseudoRiemannian.Penrose.norm_pathIntegral_le
#print axioms PseudoRiemannian.Penrose.pathIntegral_apply
#print axioms PseudoRiemannian.Penrose.pathIntegral_zero
#print axioms PseudoRiemannian.Penrose.hasDerivWithinAt_pathIntegral

-- ClassicalPathOperator
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.pathOperator_apply
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.eventually_path_mem
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.pathOperator_smooth

-- ClassicalPathRescale
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.eventually_hasDerivAt_pathEnd

-- ClassicalRadialLength
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.properTime_le_radialTime_sub
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.properTime_le_radialTime
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_geodesic_properTime_eq_radialTime
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_futureTimelike_geodesic_properTime_eq_radialTime

-- ClassicalRadialLimit
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.radial_reaches_of_push

-- ClassicalRadialLipschitz
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.radial_lipschitz

-- ClassicalRayRescale
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.NullArc.rescale
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.IncompleteFrom.rescale

-- ClassicalRegularity
#print axioms PseudoRiemannian.Penrose.C4Metric.coordinateLiftEquiv_apply
#print axioms PseudoRiemannian.Penrose.C4Metric.coordinateLift_chart_mfderiv
#print axioms PseudoRiemannian.Penrose.C4Metric.chart_domain
#print axioms PseudoRiemannian.Penrose.C4Metric.chart_inner
#print axioms PseudoRiemannian.Penrose.C4Metric.chart_smooth
#print axioms PseudoRiemannian.Penrose.C4Metric.transition_mulVec
#print axioms PseudoRiemannian.Penrose.C4Metric.coordinateLift_transition
#print axioms PseudoRiemannian.Penrose.C4Metric.metricAtlas_overlap
#print axioms PseudoRiemannian.Penrose.C4Metric.metricAtlas_change
#print axioms PseudoRiemannian.Penrose.C4Metric.metricCover
#print axioms PseudoRiemannian.Penrose.C4Metric.chart_lorentzian

-- ClassicalRicci
#print axioms PseudoRiemannian.Penrose.C4Metric.ricciAt_coordinateLift
#print axioms PseudoRiemannian.Penrose.C4Metric.NullRicciConvergence.chart_nec
#print axioms PseudoRiemannian.Penrose.C4Metric.nullRicciConvergence_iff_nec

-- ClassicalScaledSpray
#print axioms PseudoRiemannian.Penrose.scaledEndpoint_regular
#print axioms PseudoRiemannian.Penrose.spray_rescale_geodesic

-- ClassicalSetDiamonds
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.compact_diamond_sets

-- ClassicalSmallPatch
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.continuousOn_radialTime
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_short_patch

-- ClassicalSmoothFlow
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.exists_flow_at_equilibrium
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.chartSpray_c2

-- ClassicalSpacetime
#print axioms PseudoRiemannian.Penrose.C4Metric.toSpacetimeAtlas_coord
#print axioms PseudoRiemannian.Penrose.C4Metric.toSpacetimeAtlas_chart
#print axioms PseudoRiemannian.Penrose.C4Metric.toSpacetimeAtlas_smoothCover
#print axioms PseudoRiemannian.Penrose.C4Metric.toSpacetimeAtlas_metricCover
#print axioms PseudoRiemannian.Penrose.C4Metric.toSpacetimeAtlas_consistentTimeOrientation
#print axioms PseudoRiemannian.Penrose.C4Metric.toSpacetimeAtlas_continuousTimeCoframe
#print axioms PseudoRiemannian.Penrose.C4Metric.toSpacetimeAtlas_future_iff

-- ClassicalSurface
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EmbeddedSpacelikeSurface.point_mem
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EmbeddedSpacelikeSurface.param_centre
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EmbeddedSpacelikeSurface.patchGramDet_pos
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EmbeddedSpacelikeSurface.frameChange_orthonormal
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EmbeddedSpacelikeSurface.frameChange_centre
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EmbeddedSpacelikeSurface.toEventSurface_param
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EmbeddedSpacelikeSurface.toEventSurface_patch_symm
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EmbeddedSpacelikeSurface.toEventSurface_fderiv
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EmbeddedSpacelikeSurface.toEventSurface_tangent
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.EmbeddedSpacelikeSurface.toEventSurface_normal_iff

-- ClassicalTangentCauchy
#print axioms PseudoRiemannian.Penrose.C4Metric.futureTimelikeAt_iff
#print axioms PseudoRiemannian.Penrose.C4Metric.piecewiseTimelike_iff
#print axioms PseudoRiemannian.Penrose.C4Metric.timelikeCauchy_iff

-- ClassicalTangentConclusion
#print axioms PseudoRiemannian.Penrose.C4Metric.nullArc_iff_futureNullGeodesicAt
#print axioms PseudoRiemannian.Penrose.C4Metric.boundedNullIncompleteness_iff_tangent

-- ClassicalTangentLength
#print axioms PseudoRiemannian.Penrose.C4Metric.properSpeed_continuousAt
#print axioms PseudoRiemannian.Penrose.C4Metric.properSpeed_continuousOn
#print axioms PseudoRiemannian.Penrose.C4Metric.integral_properSpeed_eq

-- ClassicalUniformSubdivision
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.finite_diamond_subdivision
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.uniform_causal_subdivision

-- PenroseClassical
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.timelikeCauchy_iff_curve_hypotheses
#print axioms PseudoRiemannian.Penrose.C4Metric.timelikeCauchy_iff_curve_hypotheses
#print axioms PseudoRiemannian.Penrose.C4Metric.penrose_hypotheses_iff
#print axioms PseudoRiemannian.Penrose.C4Metric.penrose_direct
#print axioms PseudoRiemannian.Penrose.C4Metric.penrose_optical

-- PenroseClassicalAtlas
#print axioms PseudoRiemannian.MetricField.pointwiseLorentzian_of_coframe
#print axioms PseudoRiemannian.MetricField.PointwiseLorentzian.exists_observer_coframe
#print axioms PseudoRiemannian.MetricField.future_iff_observer_inner_neg
#print axioms PseudoRiemannian.MetricField.continuousOn_observerRow
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.consistentTimeOrientation_of_reference
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.consistentTimeOrientation_iff_reference
#print axioms PseudoRiemannian.MetricAtlas.withTimeOrientation_row
#print axioms PseudoRiemannian.MetricAtlas.withTimeOrientation_future_iff
#print axioms PseudoRiemannian.MetricAtlas.withTimeOrientation_continuous
#print axioms PseudoRiemannian.MetricAtlas.withTimeOrientation_consistent
#print axioms PseudoRiemannian.Penrose.continuousOn_tangentSectionCoordinates
#print axioms PseudoRiemannian.Penrose.lift_tangentSectionCoordinates

-- PenroseClassicalCausality
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.cross_samples
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.join_samples
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.sampled_no_limit
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.mem_closure_future
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.reaches_antisymm_of_timelikeCauchy

-- PenroseClassicalComparison
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.closed_curve_graph_of_diamonds
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.timelikeCauchy_iff_section_of_diamonds
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.closed_pullback_of_closed_curves
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.penrose_closed_direct
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.penrose_closed_optical

-- PenroseClassicalGlobal
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.no_badPair_of_cauchy
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.closed_curve_graph_iff_local

-- PenroseClassicalLimit
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.reaches_in_closure_before
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.crossing_before_sample
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.crossing_after_sample
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.before_of_sandwich

-- PenroseClassicalOrbit
#print axioms PseudoRiemannian.Penrose.SpacetimeAtlas.orbit_endless_unconditional

-- PenroseClassicalSequence
#print axioms PseudoRiemannian.Penrose.indistinguishable_sequence

-- PenroseClassicalTheorem
#print axioms PseudoRiemannian.Penrose.C4Metric.lift_incomplete
#print axioms PseudoRiemannian.Penrose.C4Metric.canonical_inputs
#print axioms PseudoRiemannian.Penrose.C4Metric.penrose_closed_direct
#print axioms PseudoRiemannian.Penrose.C4Metric.penrose_diamonds_direct
#print axioms PseudoRiemannian.Penrose.C4Metric.penrose_local_direct
#print axioms PseudoRiemannian.Penrose.C4Metric.penrose_closed_optical
#print axioms PseudoRiemannian.Penrose.C4Metric.penrose_diamonds_optical
#print axioms PseudoRiemannian.Penrose.C4Metric.penrose_local_optical

-- Initial value completeness and singularity theorem extensions
#print axioms PseudoRiemannian.Penrose.C4Metric.futureNull_unique
#print axioms PseudoRiemannian.Penrose.C4Metric.no_solution_through_of_nonextension
#print axioms PseudoRiemannian.Penrose.C4Metric.not_futureNullComplete_of_tangent
#print axioms PseudoRiemannian.Penrose.C4Metric.penrose_not_complete_direct
#print axioms PseudoRiemannian.Penrose.C4Metric.penrose_not_complete_optical
#print axioms PseudoRiemannian.Hawking.trace_square_ge
#print axioms PseudoRiemannian.Hawking.TimelikeJacobiSystem.wronskian
#print axioms PseudoRiemannian.Hawking.TimelikeJacobiSystem.expansion_zero
#print axioms PseudoRiemannian.Hawking.TimelikeJacobiSystem.shapeAt_symmetric
#print axioms PseudoRiemannian.Hawking.TimelikeJacobiSystem.shapeAt_deriv
#print axioms PseudoRiemannian.Hawking.TimelikeJacobiSystem.expansion_riccati
#print axioms PseudoRiemannian.Hawking.TimelikeJacobiSystem.nonfocal_time_lt
#print axioms PseudoRiemannian.Hawking.TimelikeJacobiSystem.exists_focal
#print axioms PseudoRiemannian.Hawking.exists_sharp_system
#print axioms PseudoRiemannian.Hawking.timelikeTidal_symmetric
#print axioms PseudoRiemannian.Hawking.timelikeTidal_trace
#print axioms PseudoRiemannian.Hawking.exists_focal_of_timelikeConvergence
#print axioms PseudoRiemannian.Penrose.C4Metric.continuous_ricciAt
#print axioms PseudoRiemannian.Penrose.C4Metric.closure_timelike_tangent
#print axioms PseudoRiemannian.Penrose.C4Metric.TimelikeRicciConvergence.nonneg_on_causal
#print axioms PseudoRiemannian.Penrose.C4Metric.TimelikeRicciConvergence.toNullRicciConvergence
#print axioms PseudoRiemannian.Penrose.C4Metric.PiecewiseTimelikeOn.le
#print axioms PseudoRiemannian.Penrose.C4Metric.PiecewiseTimelikeOn.restrict
#print axioms PseudoRiemannian.Penrose.C4Metric.PiecewiseTimelikeOn.intervalIntegrable
#print axioms PseudoRiemannian.Penrose.C4Metric.piecewiseTimelike_properTime_le_radialTime
#print axioms PseudoRiemannian.Penrose.C4Metric.PiecewiseTimelikeOn.continuousOn
#print axioms PseudoRiemannian.Penrose.C4Metric.PiecewiseTimelikeOn.curveReaches
#print axioms PseudoRiemannian.Penrose.C4Metric.piecewiseTimelike_length_bounded_on_compact
#print axioms PseudoRiemannian.Penrose.C4Metric.piecewiseTimelike_length_bounded_between_compacts
#print axioms PseudoRiemannian.Penrose.C4Metric.form_temporalGradient
#print axioms PseudoRiemannian.Penrose.C4Metric.contMDiff_temporalGradient
#print axioms PseudoRiemannian.Penrose.C4Metric.temporalLapseSq_pos
#print axioms PseudoRiemannian.Penrose.C4Metric.form_temporalTimeField
#print axioms PseudoRiemannian.Penrose.C4Metric.mfderiv_temporalTimeField
#print axioms PseudoRiemannian.Penrose.C4Metric.form_temporalTimeField_self
#print axioms PseudoRiemannian.Penrose.C4Metric.temporalTimeField_futureTimelike
#print axioms PseudoRiemannian.Penrose.C4Metric.mfderiv_surjective_of_isTemporal
#print axioms PseudoRiemannian.Penrose.C4Metric.form_temporalTimeField_eq_zero_iff
#print axioms PseudoRiemannian.Penrose.C4Metric.mfderiv_temporalSpatialPart
#print axioms PseudoRiemannian.Penrose.C4Metric.form_temporal_split
#print axioms PseudoRiemannian.Penrose.C4Metric.form_self_pos_of_timelike_orthogonal
#print axioms PseudoRiemannian.Penrose.C4Metric.form_self_pos_of_temporal_tangent
#print axioms PseudoRiemannian.Penrose.C4Metric.contMDiff_temporalTimeField
#print axioms PseudoRiemannian.Penrose.C4Metric.contMDiff_temporalLapseSq
#print axioms PseudoRiemannian.Penrose.C4Metric.exists_isMIntegralCurveAt_temporalTimeField
#print axioms PseudoRiemannian.Penrose.C4Metric.hasDerivAt_temporal_timeField
#print axioms PseudoRiemannian.Penrose.C4Metric.temporal_eq_add_of_isMIntegralCurve

-- Transport of geodesics and the flat spacetime example.
#print axioms PseudoRiemannian.Penrose.C4Metric.geodesicAt_change_chart
#print axioms PseudoRiemannian.Penrose.Minkowski.mink
#print axioms PseudoRiemannian.Penrose.Minkowski.mink_apply
#print axioms PseudoRiemannian.Penrose.Minkowski.mink_coordinates
#print axioms PseudoRiemannian.Penrose.Minkowski.minkForm
#print axioms PseudoRiemannian.Penrose.Minkowski.minkForm_lorentz
#print axioms PseudoRiemannian.Penrose.Minkowski.minkForm_smooth
#print axioms PseudoRiemannian.Penrose.Minkowski.metric
#print axioms PseudoRiemannian.Penrose.Minkowski.metric_form
#print axioms PseudoRiemannian.Penrose.Minkowski.minkowski_lorentz
#print axioms PseudoRiemannian.Penrose.Minkowski.e0
#print axioms PseudoRiemannian.Penrose.Minkowski.W0
#print axioms PseudoRiemannian.Penrose.Minkowski.refl_mem
#print axioms PseudoRiemannian.Penrose.Minkowski.chart_refl
#print axioms PseudoRiemannian.Penrose.Minkowski.minkowski_ricciAt
#print axioms PseudoRiemannian.Penrose.Minkowski.minkowski_nullRicci
#print axioms PseudoRiemannian.Penrose.Minkowski.line
#print axioms PseudoRiemannian.Penrose.Minkowski.line_mfderiv
#print axioms PseudoRiemannian.Penrose.Minkowski.line_geodesic
#print axioms PseudoRiemannian.Penrose.Minkowski.minkowski_futureNullComplete
#print axioms PseudoRiemannian.Penrose.Minkowski.minkowski_exists_futureNull
#print axioms PseudoRiemannian.Penrose.Minkowski.slice0
#print axioms PseudoRiemannian.Penrose.Minkowski.slice_noncompact
#print axioms PseudoRiemannian.Penrose.Minkowski.slice0_noncompact
#print axioms PseudoRiemannian.Penrose.Minkowski.minkowski_timelikeCauchy_slice
#print axioms PseudoRiemannian.Penrose.Minkowski.minkowski_timelikeCauchy_slice0
#print axioms PseudoRiemannian.Penrose.Minkowski.minkowski_no_trapped_surface_direct
#print axioms PseudoRiemannian.Penrose.Minkowski.minkowski_no_trapped_surface_optical
#print axioms PseudoRiemannian.Penrose.Minkowski.minkowski_timeAxis
#print axioms PseudoRiemannian.Penrose.Minkowski.SphereTwo
#print axioms PseudoRiemannian.Penrose.Minkowski.roundEmbedding
#print axioms PseudoRiemannian.Penrose.Minkowski.roundEmbedding_contMDiff
#print axioms PseudoRiemannian.Penrose.Minkowski.roundEmbedding_isEmbedding
#print axioms PseudoRiemannian.Penrose.Minkowski.roundEmbedding_time
#print axioms PseudoRiemannian.Penrose.Minkowski.roundEmbedding_range
#print axioms PseudoRiemannian.Penrose.Minkowski.roundEmbedding_spacelike
#print axioms PseudoRiemannian.Penrose.Minkowski.round_normal
#print axioms PseudoRiemannian.Penrose.Minkowski.round_not_trapped_direct
#print axioms PseudoRiemannian.Penrose.Minkowski.round_not_trapped_optical
#print axioms PseudoRiemannian.Penrose.Minkowski.round_expansion
#print axioms PseudoRiemannian.Penrose.Minkowski.round_expansions
#print axioms PseudoRiemannian.Penrose.Minkowski.round_not_trapped_local

-- Kruskal spacetime, its two trapped directions and both Penrose comparisons.
#print axioms PseudoRiemannian.Penrose.KruskalWitness.rK_pos
#print axioms PseudoRiemannian.Penrose.KruskalWitness.kf_rK
#print axioms PseudoRiemannian.Penrose.KruskalWitness.rK_contDiffOn
#print axioms PseudoRiemannian.Penrose.KruskalWitness.rK_hasDerivAt
#print axioms PseudoRiemannian.Penrose.KruskalWitness.isOpen_dom
#print axioms PseudoRiemannian.Penrose.KruskalWitness.dom_preconnected
#print axioms PseudoRiemannian.Penrose.KruskalWitness.kr_pos
#print axioms PseudoRiemannian.Penrose.KruskalWitness.kF_pos
#print axioms PseudoRiemannian.Penrose.KruskalWitness.kG_apply
#print axioms PseudoRiemannian.Penrose.KruskalWitness.kG_smooth
#print axioms PseudoRiemannian.Penrose.KruskalWitness.kruskal
#print axioms PseudoRiemannian.Penrose.KruskalWitness.kruskal_form
#print axioms PseudoRiemannian.Penrose.KruskalWitness.kruskal_lorentz
#print axioms PseudoRiemannian.Penrose.KruskalWitness.W0_continuous
#print axioms PseudoRiemannian.Penrose.KruskalWitness.W0
#print axioms PseudoRiemannian.Penrose.KruskalWitness.sphereCoord_mem
#print axioms PseudoRiemannian.Penrose.KruskalWitness.embed_isEmbedding
#print axioms PseudoRiemannian.Penrose.KruskalWitness.embed_contMDiff
#print axioms PseudoRiemannian.Penrose.KruskalWitness.embed_spacelike
#print axioms PseudoRiemannian.Penrose.KruskalWitness.embed_tangent_iff
#print axioms PseudoRiemannian.Penrose.KruskalWitness.good_T
#print axioms PseudoRiemannian.Penrose.KruskalWitness.good_X
#print axioms PseudoRiemannian.Penrose.KruskalWitness.good_A
#print axioms PseudoRiemannian.Penrose.KruskalWitness.curve_mono
#print axioms PseudoRiemannian.Penrose.KruskalWitness.conv_future
#print axioms PseudoRiemannian.Penrose.KruskalWitness.conv_past
#print axioms PseudoRiemannian.Penrose.KruskalWitness.kruskal_timelikeCauchy
#print axioms PseudoRiemannian.Penrose.KruskalWitness.C0_noncompact
#print axioms PseudoRiemannian.Penrose.KruskalWitness.KG_isSmooth
#print axioms PseudoRiemannian.Penrose.KruskalWitness.chartG_ricci
#print axioms PseudoRiemannian.Penrose.KruskalWitness.Region.isometry
#print axioms PseudoRiemannian.Penrose.KruskalWitness.Region.ricci_zero
#print axioms PseudoRiemannian.Penrose.KruskalWitness.good_zero
#print axioms PseudoRiemannian.Penrose.KruskalWitness.KG_ricci_zero
#print axioms PseudoRiemannian.Penrose.KruskalWitness.kruskal_ricciAt_zero
#print axioms PseudoRiemannian.Penrose.KruskalWitness.kruskal_nullRicci
#print axioms PseudoRiemannian.Penrose.KruskalWitness.TrappedAux.r0_pos
#print axioms PseudoRiemannian.Penrose.KruskalWitness.r0_lt_one
#print axioms PseudoRiemannian.Penrose.KruskalWitness.TrappedAux.line_hasDerivAt
#print axioms PseudoRiemannian.Penrose.KruskalWitness.TrappedAux.KE_term
#print axioms PseudoRiemannian.Penrose.KruskalWitness.TrappedAux.KE_expansion
#print axioms PseudoRiemannian.Penrose.KruskalWitness.TrappedAux.KE_trapped
#print axioms PseudoRiemannian.Penrose.KruskalWitness.kruskal_trapped
#print axioms PseudoRiemannian.Penrose.KruskalWitness.sphereNormal_spec
#print axioms PseudoRiemannian.Penrose.KruskalWitness.sphereNormal_ne
#print axioms PseudoRiemannian.Penrose.KruskalWitness.exists_two_normalized_normals
#print axioms PseudoRiemannian.Penrose.KruskalWitness.kruskal_hypotheses
#print axioms PseudoRiemannian.Penrose.KruskalWitness.kruskal_not_futureNullComplete
#print axioms PseudoRiemannian.Penrose.KruskalWitness.kruskal_not_futureNullComplete_optical
#print axioms PseudoRiemannian.Penrose.KruskalWitness.kruskal_normalized_expansion
#print axioms PseudoRiemannian.Penrose.KruskalWitness.kruskal_normalized_direct
#print axioms PseudoRiemannian.Penrose.KruskalWitness.kruskal_normalized_optical
#print axioms PseudoRiemannian.Penrose.KruskalWitness.KruskalBoundedRay
#print axioms PseudoRiemannian.Penrose.KruskalWitness.kruskal_affine_bound_of_normalized
#print axioms PseudoRiemannian.Penrose.KruskalWitness.kruskal_affine_bound_direct
#print axioms PseudoRiemannian.Penrose.KruskalWitness.kruskal_affine_bound_optical

-- Contracting dust FLRW, strict null convergence and both comparison routes.
#print axioms PseudoRiemannian.Penrose.FLRWWitness.sa
#print axioms PseudoRiemannian.Penrose.FLRWWitness.sa_pos
#print axioms PseudoRiemannian.Penrose.FLRWWitness.sa_neg_one
#print axioms PseudoRiemannian.Penrose.FLRWWitness.sa_contDiffOn
#print axioms PseudoRiemannian.Penrose.FLRWWitness.sa_hasDerivAt
#print axioms PseudoRiemannian.Penrose.FLRWWitness.isOpen_dom
#print axioms PseudoRiemannian.Penrose.FLRWWitness.convex_dom
#print axioms PseudoRiemannian.Penrose.FLRWWitness.fG_apply
#print axioms PseudoRiemannian.Penrose.FLRWWitness.fG_smooth
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_form
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_lorentz
#print axioms PseudoRiemannian.Penrose.FLRWWitness.W0_continuous
#print axioms PseudoRiemannian.Penrose.FLRWWitness.W0
#print axioms PseudoRiemannian.Penrose.FLRWWitness.sphereCoord_mem
#print axioms PseudoRiemannian.Penrose.FLRWWitness.embed_isEmbedding
#print axioms PseudoRiemannian.Penrose.FLRWWitness.embed_contMDiff
#print axioms PseudoRiemannian.Penrose.FLRWWitness.embed_spacelike
#print axioms PseudoRiemannian.Penrose.FLRWWitness.embed_tangent_iff
#print axioms PseudoRiemannian.Penrose.FLRWWitness.good_T
#print axioms PseudoRiemannian.Penrose.FLRWWitness.good_A
#print axioms PseudoRiemannian.Penrose.FLRWWitness.curve_mono
#print axioms PseudoRiemannian.Penrose.FLRWWitness.conv_aux
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_timelikeCauchy
#print axioms PseudoRiemannian.Penrose.FLRWWitness.C0_noncompact
#print axioms PseudoRiemannian.Penrose.FLRWWitness.chartG_ricci
#print axioms PseudoRiemannian.Penrose.FLRWWitness.chr
#print axioms PseudoRiemannian.Penrose.FLRWWitness.dchr
#print axioms PseudoRiemannian.Penrose.FLRWWitness.Ric_eq
#print axioms PseudoRiemannian.Penrose.FLRWWitness.FG_ricci
#print axioms PseudoRiemannian.Penrose.FLRWWitness.key_pos
#print axioms PseudoRiemannian.Penrose.FLRWWitness.ricciAt_eq
#print axioms PseudoRiemannian.Penrose.FLRWWitness.ricciAt_null
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_nullRicci
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_nullRicci_pos
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_comoving_inner
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_comoving_unit
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_dust_density_pos
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_ricci_dust
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_ricci_null_explicit
#print axioms PseudoRiemannian.Penrose.FLRWWitness.TrappedAux.line_hasDerivAt
#print axioms PseudoRiemannian.Penrose.FLRWWitness.TrappedAux.KE_term
#print axioms PseudoRiemannian.Penrose.FLRWWitness.TrappedAux.KE_expansion
#print axioms PseudoRiemannian.Penrose.FLRWWitness.TrappedAux.KE_trapped
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_trapped
#print axioms PseudoRiemannian.Penrose.FLRWWitness.sphereNormal_spec
#print axioms PseudoRiemannian.Penrose.FLRWWitness.sphereNormal_expansion
#print axioms PseudoRiemannian.Penrose.FLRWWitness.sphereNormal_ne
#print axioms PseudoRiemannian.Penrose.FLRWWitness.exists_two_normalized_normals
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_hypotheses
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_not_futureNullComplete
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_not_futureNullComplete_optical
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_normalized_direct
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_normalized_optical
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_normalized_radial_expansion
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_normalized_expansion
#print axioms PseudoRiemannian.Penrose.FLRWWitness.FLRWBoundedRay
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_affine_bound_of_normalized
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_affine_bound_direct
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_affine_bound_optical

-- Exact cosmological solution and its relation to the comparison witnesses.
#print axioms PseudoRiemannian.Penrose.FLRWWitness.cosmicTime
#print axioms PseudoRiemannian.Penrose.FLRWWitness.time_velocity
#print axioms PseudoRiemannian.Penrose.FLRWWitness.cosmicTime_law
#print axioms PseudoRiemannian.Penrose.FLRWWitness.affine_parameter_lt
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_not_futureNullComplete_time
#print axioms PseudoRiemannian.Penrose.FLRWWitness.rayRoot
#print axioms PseudoRiemannian.Penrose.FLRWWitness.rayRoot_pos
#print axioms PseudoRiemannian.Penrose.FLRWWitness.sphereRay
#print axioms PseudoRiemannian.Penrose.FLRWWitness.sphereRay_zero
#print axioms PseudoRiemannian.Penrose.FLRWWitness.sphereRay_velocity
#print axioms PseudoRiemannian.Penrose.FLRWWitness.sphereRay_time
#print axioms PseudoRiemannian.Penrose.FLRWWitness.sphereRay_geodesic
#print axioms PseudoRiemannian.Penrose.FLRWWitness.sphere_segment_lt
#print axioms PseudoRiemannian.Penrose.FLRWWitness.sphere_solution_iff
#print axioms PseudoRiemannian.Penrose.FLRWWitness.sphere_lifetime_eq
#print axioms PseudoRiemannian.Penrose.FLRWWitness.sphereRay_time_tendsto
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_comoving_ricci
#print axioms PseudoRiemannian.Penrose.FLRWWitness.sphereRay_comoving_ricci_tendsto
#print axioms PseudoRiemannian.Penrose.FLRWWitness.sphereRay_no_endpoint
#print axioms PseudoRiemannian.Penrose.FLRWWitness.sphereRay_no_continuation
#print axioms PseudoRiemannian.Penrose.FLRWWitness.FLRWExactRay
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_exact_of_bounded
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_exact_direct
#print axioms PseudoRiemannian.Penrose.FLRWWitness.flrw_exact_optical
