import PseudoRiemannian
import PseudoRiemannian.Test.Instantiation
import PseudoRiemannian.Test.Audit
import PseudoRiemannian.Test.PenroseRoutes

/-!
# Full-environment axiom audit

`Test/Audit.lean` runs `#print axioms` on a curated list of headline theorems. This module is a
complement that does not depend on a curated list: it enumerates EVERY constant stored in the
`.olean` data of every imported module whose module name starts with `PseudoRiemannian`
(definitions, theorems, structures, constructors, recursors, instances, private declarations,
and compiler/elaborator-generated auxiliaries such as `_proof_i`, `match_i`, `eq_i` and
`_sunfold` lemmas) and checks that none of them depends on an axiom other than the three
standard ones, `propext`, `Classical.choice`, and `Quot.sound`.

Nothing is excluded: auxiliary declarations are checked too, because a non-standard axiom (or
`sorryAx`, or `Lean.ofReduceBool` from native evaluation) hidden in an auxiliary lemma would
propagate to the user-facing theorem anyway.

Two independent passes are run, and the module fails to elaborate (with an error naming the
offending constants) if either pass finds a problem:

1. **Per-constant pass** via `Lean.collectAxioms`, the same function used by `#print axioms`.
   In this Lean version it reads the per-module axiom tables precomputed when each `.olean` was
   written.
2. **Independent closure pass** that does NOT use those precomputed tables: it walks the type and
   value of every reachable constant (including all of Mathlib and core that is reachable) with a
   single shared cache, and checks the union of all axioms found.

As a positive control, the closure pass must find `propext`, `Classical.choice` and `Quot.sound`
(the library certainly uses all three), which guards against a vacuous traversal.

This audit checks axiom dependencies only. Kernel re-checking of the stored proofs is done
separately in CI by `leanchecker` (shipped with the Lean toolchain).
-/

open Lean Elab Command

namespace PseudoRiemannian.FullAudit

/-- The standard axioms accepted by the audit. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Walk the dependency closure of `roots` without the precomputed axiom tables, returning
every axiom reachable from any root, the names of constants visited, and the names that were
reached but not found in the environment (which would make the traversal incomplete). -/
def dependencyClosure (env : Environment) (roots : Array Name) : NameSet × NameSet × Array Name :=
    Id.run do
  let mut visited : NameSet := {}
  let mut axioms : NameSet := {}
  let mut missing : Array Name := #[]
  let mut stack : Array Name := roots
  while h : 0 < stack.size do
    let c := stack[stack.size - 1]
    stack := stack.pop
    if visited.contains c then continue
    visited := visited.insert c
    let push (st : Array Name) (e : Expr) : Array Name :=
      e.getUsedConstants.foldl (init := st) fun st d =>
        if visited.contains d then st else st.push d
    match env.find? c with
    | some (.axiomInfo v) =>
        axioms := axioms.insert c
        stack := push stack v.type
    | some (.defnInfo v) => stack := push (push stack v.type) v.value
    | some (.thmInfo v) => stack := push (push stack v.type) v.value
    | some (.opaqueInfo v) => stack := push (push stack v.type) v.value
    | some (.quotInfo v) => stack := push stack v.type
    | some (.ctorInfo v) => stack := push stack v.type
    | some (.recInfo v) => stack := push stack v.type
    | some (.inductInfo v) =>
        stack := push stack v.type
        stack := v.ctors.foldl (init := stack) fun st d => st.push d
    | none => missing := missing.push c
  return (axioms, visited, missing)

def closureAxioms (env : Environment) (roots : Array Name) : NameSet × Nat × Array Name :=
  let (axs, seen, missing) := dependencyClosure env roots
  (axs, seen.size, missing)

-- The model must establish the entire mathematical input independently
-- of any singularity conclusion. In particular the vacuum check must
-- reach Schwarzschild in the open regions and extend to the full domain.
open PseudoRiemannian.Penrose PseudoRiemannian.Penrose.KruskalWitness in
run_cmd do
  let env := (← getEnv).setExporting false
  let (_, inputs, missing) := dependencyClosure env #[``kruskal_hypotheses]
  unless missing.isEmpty do throwError "Unresolved Kruskal hypotheses"
  for dep in [``kruskal_lorentz, ``kG_smooth, ``W0_continuous, ``kruskal_timelikeCauchy,
      ``conv_future, ``conv_past, ``C0_noncompact, ``kruskal_nullRicci,
      ``kruskal_ricciAt_zero, ``KG_ricci_zero, ``good_zero, ``extRegion, ``intRegion,
      ``Region.ricci_zero, ``PseudoRiemannian.ChartTransition.ricci_eq,
      ``PseudoRiemannian.schwarzschild_ricci_zero, ``embed_isEmbedding,
      ``embed_contMDiff, ``embed_spacelike, ``kruskal_trapped,
      ``TrappedAux.KE_trapped, ``TrappedAux.KE_expansion, ``TrappedAux.KE_term,
      ``TrappedAux.line_hasDerivAt, ``patchExpansion_eq_trace,
      ``SpacetimeAtlas.EventSurface.patchExpansion_eq_neg_inner_meanCurvatureVector,
      ``SpacetimeAtlas.EventSurface.trapped_iff_two_null_expansions,
      ``C4Metric.normalizedExpansions_iff_trapped] do
    unless inputs.contains dep do throwError "Missing Kruskal input construction {dep}"
  for dep in [``C4Metric.FutureNullComplete, ``C4Metric.NormalizedNullIncompleteness,
      ``C4Metric.TangentNullIncompleteness, ``C4Metric.penrose_direct,
      ``C4Metric.penrose_optical, ``C4Metric.penrose_not_complete_direct,
      ``C4Metric.penrose_not_complete_optical] do
    if inputs.contains dep then throwError "Kruskal hypotheses depend on {dep}"
  logInfo "Kruskal geometry, Cauchy slice, vacuum and trapping dependencies OK"

  -- Both normalized directions are inhabited, and the explicit trace
  -- computation must be local to the sphere.
  for root in [``sphereNormal_spec, ``sphereNormal_ne, ``kruskal_normalized_expansion] do
    let (_, facts, unresolved) := dependencyClosure env #[root]
    unless unresolved.isEmpty do throwError "Unresolved Kruskal geometry for {root}"
    if root == ``kruskal_normalized_expansion then
      unless facts.contains ``TrappedAux.KE_expansion do
        throwError "Missing coordinate expansion in the normalized Kruskal calculation"
    for dep in [``C4Metric.FutureNullComplete, ``C4Metric.TangentNullIncompleteness,
        ``C4Metric.NormalizedNullIncompleteness, ``kruskal_timelikeCauchy,
        ``kruskal_nullRicci, ``kruskal_trapped] do
      if facts.contains dep then throwError "Unexpected global input {dep} for {root}"

  for (root, required, excluded) in
      [(``kruskal_not_futureNullComplete, ``C4Metric.penrose_not_complete_direct,
        ``C4Metric.penrose_optical),
       (``kruskal_not_futureNullComplete_optical, ``C4Metric.penrose_not_complete_optical,
        ``C4Metric.penrose_direct),
       (``kruskal_affine_bound_direct, ``C4Metric.penrose_normalized_direct,
        ``C4Metric.penrose_optical),
       (``kruskal_affine_bound_optical, ``C4Metric.penrose_normalized_optical,
        ``C4Metric.penrose_direct)] do
    let (_, used, unresolved) := dependencyClosure env #[root]
    unless unresolved.isEmpty do throwError "Unresolved Kruskal dependencies for {root}"
    for dep in [required, ``dom_preconnected, ``kruskal_timelikeCauchy, ``C0_noncompact,
        ``kruskal_nullRicci, ``kruskal_trapped] do
      unless used.contains dep do throwError "Missing Kruskal dependency {dep} for {root}"
    if used.contains excluded then throwError "Unexpected comparison {excluded} for {root}"
    if root == ``kruskal_affine_bound_direct || root == ``kruskal_affine_bound_optical then
      unless used.contains ``kruskal_normalized_expansion do
        throwError "Missing normalized Kruskal expansion for {root}"
    logInfo m!"Kruskal comparison dependencies OK for {root}"

-- FLRW supplies strict null convergence as a separate result. The two
-- applications only need weak convergence. The dust equation and the
-- normalized signs must follow from local geometry alone.
open PseudoRiemannian.Penrose PseudoRiemannian.Penrose.FLRWWitness in
run_cmd do
  let env := (← getEnv).setExporting false
  let independent := [``C4Metric.FutureNullComplete, ``C4Metric.TangentNullIncompleteness,
    ``C4Metric.NormalizedNullIncompleteness, ``C4Metric.penrose_direct,
    ``C4Metric.penrose_optical, ``C4Metric.penrose_not_complete_direct,
    ``C4Metric.penrose_not_complete_optical]
  let explicitSolution := [``cosmicTime_law, ``affine_parameter_lt, ``sphereRay,
    ``sphere_solution_iff, ``sphere_lifetime_eq, ``flrw_not_futureNullComplete_time]
  for (root, required) in
      [(``flrw_hypotheses, [``flrw_lorentz, ``fG_smooth, ``W0_continuous,
          ``flrw_timelikeCauchy, ``C0_noncompact, ``conv_aux, ``curve_mono, ``good_T, ``good_A,
          ``flrw_nullRicci, ``embed_isEmbedding, ``embed_contMDiff, ``embed_spacelike,
          ``flrw_trapped, ``TrappedAux.KE_trapped, ``TrappedAux.KE_expansion,
          ``C4Metric.normalizedExpansions_iff_trapped]),
       (``flrw_nullRicci, [``ricciAt_null, ``key_pos, ``FG_ricci, ``Ric_eq]),
       (``flrw_nullRicci_pos, [``ricciAt_null, ``key_pos, ``FG_ricci, ``Ric_eq]),
       (``flrw_ricci_null_explicit, [``flrw_ricci_dust, ``ricciAt_eq, ``FG_ricci, ``Ric_eq]),
       (``exists_two_normalized_normals, [``sphereNormal_spec, ``sphereNormal_ne,
          ``sphereNormal_expansion, ``embed_tangent_iff, ``TrappedAux.KE_expansion]),
       (``flrw_normalized_radial_expansion, [``sphereNormal_expansion, ``TrappedAux.KE_expansion,
          ``TrappedAux.KE_term, ``TrappedAux.line_hasDerivAt,
          ``SpacetimeAtlas.EventSurface.patchExpansion_eq_neg_inner_meanCurvatureVector,
          ``C4Metric.embeddedSurface_expansion_eq])] do
    let (_, used, unresolved) := dependencyClosure env #[root]
    unless unresolved.isEmpty do throwError "Unresolved FLRW inputs for {root}"
    for dep in required do
      unless used.contains dep do throwError "Missing FLRW geometry {dep} for {root}"
    for dep in independent ++ explicitSolution do
      if used.contains dep then throwError "FLRW input {root} depends on {dep}"
    if root != ``flrw_hypotheses then
      for dep in [``flrw_timelikeCauchy, ``flrw_trapped] do
        if used.contains dep then throwError "Unexpected global dependency {dep} for {root}"
    logInfo m!"FLRW geometry dependencies OK for {root}"

  for (root, required, excluded) in
      [(``flrw_not_futureNullComplete, ``C4Metric.penrose_not_complete_direct,
        ``C4Metric.penrose_optical),
       (``flrw_not_futureNullComplete_optical, ``C4Metric.penrose_not_complete_optical,
        ``C4Metric.penrose_direct),
       (``flrw_affine_bound_direct, ``C4Metric.penrose_normalized_direct,
        ``C4Metric.penrose_optical),
       (``flrw_affine_bound_optical, ``C4Metric.penrose_normalized_optical,
        ``C4Metric.penrose_direct)] do
    let (_, used, unresolved) := dependencyClosure env #[root]
    unless unresolved.isEmpty do throwError "Unresolved FLRW dependencies for {root}"
    for dep in [required, ``convex_dom, ``flrw_timelikeCauchy, ``C0_noncompact,
        ``flrw_nullRicci, ``flrw_trapped] do
      unless used.contains dep do throwError "Missing FLRW input {dep} for {root}"
    if used.contains excluded then throwError "Unexpected comparison {excluded} for {root}"
    if root == ``flrw_affine_bound_direct || root == ``flrw_affine_bound_optical then
      unless used.contains ``flrw_normalized_radial_expansion do
        throwError "Missing FLRW direction and expansion for {root}"
    for dep in explicitSolution do
      if used.contains dep then throwError "FLRW comparison {root} relies on {dep}"
    logInfo m!"FLRW comparison dependencies OK for {root}"

  -- Conversely, solve the geodesic equation without global or trapping inputs.
  for (root, required) in
      [(``flrw_not_futureNullComplete_time, [``affine_parameter_lt, ``cosmicTime_law]),
       (``sphere_solution_iff, [``sphere_segment_lt, ``cosmicTime_law, ``sphereRay_geodesic,
          ``C4Metric.geodesicAt_change_chart, ``sphereRay_zero, ``sphereRay_velocity]),
       (``sphere_lifetime_eq, [``sphere_segment_lt, ``cosmicTime_law, ``sphereRay_geodesic,
          ``C4Metric.no_solution_through_of_nonextension]),
       (``sphereRay_no_continuation, [``sphereRay_no_endpoint, ``sphereRay_time_tendsto]),
       (``sphereRay_comoving_ricci_tendsto, [``sphereRay_time_tendsto, ``flrw_comoving_ricci,
          ``flrw_ricci_dust])] do
    let (_, used, unresolved) := dependencyClosure env #[root]
    unless unresolved.isEmpty do throwError "Unresolved FLRW solution dependencies for {root}"
    for dep in required do
      unless used.contains dep do throwError "Missing FLRW solution step {dep} for {root}"
    for dep in independent ++ [``flrw_timelikeCauchy, ``flrw_nullRicci, ``flrw_nullRicci_pos,
        ``flrw_trapped, ``flrw_hypotheses, ``sphereNormal_expansion,
        ``TrappedAux.KE_expansion, ``TrappedAux.KE_trapped] do
      if used.contains dep && !(root == ``flrw_not_futureNullComplete_time &&
          dep == ``C4Metric.FutureNullComplete) then
        throwError "FLRW geodesic calculation {root} relies on {dep}"
    logInfo m!"FLRW geodesic dependencies OK for {root}"

  for (root, required, excluded) in
      [(``flrw_exact_direct, ``flrw_affine_bound_direct, ``C4Metric.penrose_optical),
       (``flrw_exact_optical, ``flrw_affine_bound_optical, ``C4Metric.penrose_direct)] do
    let (_, used, unresolved) := dependencyClosure env #[root]
    unless unresolved.isEmpty do throwError "Unresolved comparison witness for {root}"
    for dep in [required, ``sphere_lifetime_eq, ``flrw_exact_of_bounded] do
      unless used.contains dep do throwError "Missing FLRW endpoint step {dep} for {root}"
    if used.contains excluded then throwError "Unexpected comparison {excluded} for {root}"
    logInfo m!"FLRW exact endpoint dependencies OK for {root}"

open PseudoRiemannian.Penrose in
run_cmd do
  let env := (← getEnv).setExporting false
  let (_, curved, unresolved) := dependencyClosure env #[``SpacetimeAtlas.CauchyData.of_curve_section]
  unless unresolved.isEmpty do
    throwError "Incomplete causal comparison dependency check"
  for dep in [``SpacetimeAtlas.achronal_of_cauchy, ``SpacetimeAtlas.curveReaches_iff_of_orientation,
      ``SpacetimeAtlas.causal_arc_first_variation, ``SpacetimeAtlas.causal_arc_momentum,
      ``SpacetimeAtlas.arc_momentum_velocity, ``exists_affine_parameter,
      ``geodesic_of_weighted_velocity, ``SpacetimeAtlas.reaches_of_chart_null] do
    unless curved.contains dep do
      throwError "Missing causal replacement step {dep}"
  for dep in [``SpacetimeAtlas.reaches_of_curveReaches_of_closed,
      ``SpacetimeAtlas.curveReaches_iff_of_compact_chain_diamonds] do
    if curved.contains dep then
      throwError "Causal replacement unexpectedly uses {dep}"
  logInfo "Causal replacement dependencies OK"
  let (_, tube, absent) := dependencyClosure env #[``SpacetimeAtlas.NullArc.exists_regular_tube]
  unless absent.isEmpty do
    throwError "Incomplete multi-chart dependency check"
  for dep in [``SpacetimeAtlas.double_subdivision, ``FermiJet.exists_on_interval,
      ``SpacetimeAtlas.exists_splicedTube_of_jets, ``SpacetimeAtlas.exists_splicedTube_of_switches,
      ``SpacetimeAtlas.exists_spliced_eventTube] do
    unless tube.contains dep do
      throwError "Missing multi-chart construction {dep}"
  logInfo "Multi-chart tube dependencies OK"
  -- Prove crossing, causality and global endpoint control independently of
  -- compact diamonds, closed-graph shortcuts and either Penrose theorem.
  let crossing := ``SpacetimeAtlas.timelikeCauchy_iff_section
  let causality := ``SpacetimeAtlas.reaches_antisymm_of_timelikeCauchy
  let locality := ``SpacetimeAtlas.closed_curve_graph_iff_local
  for (root, required) in
      [(crossing, [``SpacetimeAtlas.cross_samples, ``SpacetimeAtlas.flowSection_of_timelikeCauchy]),
       (causality, [``indistinguishable_sequence, ``SpacetimeAtlas.sampled_no_limit]),
       (locality, [``escape_sequence, ``SpacetimeAtlas.badPair_exit_left,
         ``SpacetimeAtlas.badPair_exit_right, ``SpacetimeAtlas.before_of_sandwich])] do
    let (_, seen, missing) := dependencyClosure env #[root]
    unless missing.isEmpty do throwError "Unresolved dependencies of {root}"
    for dep in [``SpacetimeAtlas.orbit_endless_unconditional,
        ``SpacetimeAtlas.exists_piecewiseTimelike_interpolation,
        ``SpacetimeAtlas.achronal_of_timelikeCauchy] ++ required do
      unless seen.contains dep do throwError "Missing construction {dep} for {root}"
    for dep in [``SpacetimeAtlas.CauchyData, ``SpacetimeAtlas.closed_of_diamonds,
        ``ClockData, ``SpacetimeAtlas.orbit_endless,
        ``SpacetimeAtlas.penrose_curves_direct, ``SpacetimeAtlas.penrose_curves_optical] do
      if seen.contains dep then throwError "Unexpected reliance on {dep} for {root}"
    logInfo m!"Cauchy dependencies OK for {root}"

  let (_, lip, lipMissing) :=
    dependencyClosure env #[``SpacetimeAtlas.lipschitzReaches_iff_curveReaches_of_c3]
  unless lipMissing.isEmpty do throwError "Unresolved Lipschitz dependencies"
  for dep in [``SpacetimeAtlas.lipschitzReaches_of_curveReaches,
      ``SpacetimeAtlas.reaches_of_lipschitz_of_local, ``SpacetimeAtlas.radial_reaches_of_push,
      ``SpacetimeAtlas.radial_lipschitz, ``SpacetimeAtlas.no_first_exit_ae,
      ``SpacetimeAtlas.NormalVariation.energy_locallyLipschitz,
      ``SpacetimeAtlas.exists_normalVariation] do
    unless lip.contains dep do throwError "Missing Lipschitz bridge {dep}"
  for dep in [``SpacetimeAtlas.TimelikeCauchy, ``CauchySection, ``SpacetimeAtlas.CauchyData,
      ``SpacetimeAtlas.closed_of_diamonds, ``ClockData, ``SpacetimeAtlas.MetricCover] do
    if lip.contains dep then throwError "Unexpected global dependency {dep} for causal replacement"
  logInfo "Lipschitz causal equivalence dependencies OK"

  let normal := ``SpacetimeAtlas.localTimelikeClosure_of_metricCover
  let globalGraph := ``SpacetimeAtlas.closed_curve_graph_of_timelikeCauchy
  let intrinsicInputs := [``C4Metric.timelikeCauchy_iff, ``C4Metric.futureTimelikeAt_iff,
    ``C4Metric.piecewiseTimelike_iff, ``C4Metric.canonical_inputs,
    ``C4Metric.toSpacetimeAtlas_metricCover, ``C4Metric.toSpacetimeAtlas_smoothCover,
    ``C4Metric.toSpacetimeAtlas_consistentTimeOrientation,
    ``C4Metric.toSpacetimeAtlas_continuousTimeCoframe, ``C4Metric.ricciAt_coordinateLift,
    ``C4Metric.nullRicciConvergence_iff_nec, ``C4Metric.embeddedSurface_trapped_iff,
    ``SpacetimeAtlas.EmbeddedSpacelikeSurface.ofManifold,
    ``SpacetimeAtlas.EmbeddedSpacelikeSurface.frameChange_orthonormal,
    ``SpacetimeAtlas.EventSurface.trapped_iff_meanCurvatureVector_pastTimelike,
    locality, causality, globalGraph, normal]
  -- Local geometry must remain independent of any causal compactness,
  -- Cauchy or incompleteness statement.
  let (_, patch, absentPatch) := dependencyClosure env #[normal]
  unless absentPatch.isEmpty do throwError "Unresolved local geometry dependencies"
  for dep in [``SpacetimeAtlas.hasNormalVariations_of_c3,
      ``SpacetimeAtlas.exists_normalVariation, ``SpacetimeAtlas.chartSpray_c2,
      ``SpacetimeAtlas.exists_flow_at_equilibrium, ``SpacetimeAtlas.exists_local_path_family,
      ``SpacetimeAtlas.pathOperator_smooth, ``hasDerivWithinAt_pathIntegral,
      ``SpacetimeAtlas.eventually_hasDerivAt_pathEnd, ``scaledEndpoint_regular,
      ``spray_rescale_geodesic, ``SpacetimeAtlas.exists_normalVariation_of_flow,
      ``SpacetimeAtlas.NormalVariation.linearization, ``SpacetimeAtlas.geodesic_velocity_ne_zero,
      ``gaussLemma, ``SpacetimeAtlas.localTimelikeClosure_of_normal] do
    unless patch.contains dep do throwError "Missing local geometry construction {dep}"
  for dep in [``SpacetimeAtlas.TimelikeCauchy, ``CauchySection, ``ClockData,
      ``SpacetimeAtlas.CauchyData, ``SpacetimeAtlas.IncompleteFrom] do
    if patch.contains dep then throwError "Unexpected global dependency {dep} in local proof"
  let (_, equivalence, absentEquiv) := dependencyClosure env #[``C4Metric.penrose_hypotheses_iff]
  unless absentEquiv.isEmpty do throwError "Unresolved equivalence dependencies"
  for dep in [crossing, ``SpacetimeAtlas.curve_diamonds_of_timelikeCauchy,
      ``SpacetimeAtlas.chain_diamonds_of_closed_cauchy] ++ intrinsicInputs do
    unless equivalence.contains dep do throwError "Missing equivalence dependency {dep}"
  for dep in [``SpacetimeAtlas.IncompleteFrom, ``SpacetimeAtlas.CauchyData,
      ``SpacetimeAtlas.closed_of_diamonds, ``ClockData] do
    if equivalence.contains dep then throwError "Unexpected equivalence dependency {dep}"
  logInfo "Intrinsic input equivalence and local geometry dependencies OK"

  for (root, expected) in
      [(``C4Metric.embeddedMeanCurvature_eq_of_range_eq,
        [``SpacetimeAtlas.EventSurface.paramChange_regular,
         ``SpacetimeAtlas.EventSurface.meanCurvatureVector_reparam,
         ``SpacetimeAtlas.EventSurface.patchExpansion_eq_neg_inner_meanCurvatureVector]),
       (``SpacetimeAtlas.uniform_causal_subdivision,
        [``finite_chain_reduction, ``SpacetimeAtlas.chronologicalDiamond_causallyConvex,
         ``SpacetimeAtlas.strongCausality_of_compact_diamonds, globalGraph]),
       (``C4Metric.timelike_length_bounded_between,
        [``C4Metric.timelike_length_bounded_between_compacts, ``SpacetimeAtlas.compact_diamond_sets,
         ``C4Metric.timelike_length_bounded_on_compact, ``SpacetimeAtlas.uniform_causal_subdivision,
         ``C4Metric.integral_properSpeed_eq, ``SpacetimeAtlas.exists_short_patch,
         ``SpacetimeAtlas.properTime_le_radialTime]),
       (``C4Metric.futureNull_unique,
        [``phaseCurve_hasDerivAt, ``chartSpray_smooth,
         ``ODE_solution_unique_of_mem_Icc_left, ``ODE_solution_unique_of_mem_Icc_right]),
       (``C4Metric.piecewiseTimelike_length_bounded_between_compacts,
        [``C4Metric.piecewiseTimelike_length_bounded_on_compact,
         ``SpacetimeAtlas.compact_diamond_sets, ``SpacetimeAtlas.uniform_causal_subdivision,
         ``C4Metric.PiecewiseTimelikeOn.intervalIntegrable,
         ``C4Metric.piecewiseTimelike_properTime_le_radialTime,
         ``SpacetimeAtlas.properTime_le_radialTime_sub]),
       (``C4Metric.TimelikeRicciConvergence.toNullRicciConvergence,
        [``C4Metric.closure_timelike_tangent, ``C4Metric.continuous_ricciAt]),
       (``C4Metric.form_temporal_split,
        [``C4Metric.form_temporalTimeField_self, ``C4Metric.mfderiv_temporalSpatialPart]),
       (``C4Metric.temporal_eq_add_of_isMIntegralCurve,
        [``C4Metric.hasDerivAt_temporal_timeField, ``C4Metric.mfderiv_temporalTimeField]),
       (``C4Metric.exists_isMIntegralCurveAt_temporalTimeField,
        [``C4Metric.contMDiff_temporalTimeField, ``C4Metric.contMDiff_temporalGradient]),
       (``PseudoRiemannian.Hawking.exists_focal_of_timelikeConvergence,
        [``PseudoRiemannian.Hawking.timelikeTidal_trace,
         ``PseudoRiemannian.Hawking.TimelikeJacobiSystem.exists_focal]),
       (``PseudoRiemannian.Hawking.TimelikeJacobiSystem.exists_focal,
        [``PseudoRiemannian.Hawking.TimelikeJacobiSystem.wronskian,
         ``PseudoRiemannian.Hawking.TimelikeJacobiSystem.expansion_riccati,
         ``PseudoRiemannian.Hawking.trace_square_ge]),
       (``SpacetimeAtlas.properTime_le_radialTime,
        [``SpacetimeAtlas.properTime_le_radialTime_sub, ``SpacetimeAtlas.radial_step])] do
    let (_, used, unresolved) := dependencyClosure env #[root]
    unless unresolved.isEmpty do throwError "Unresolved dependencies for {root}"
    for dep in expected do
      unless used.contains dep do throwError "Missing geometry construction {dep} for {root}"
    for dep in [``SpacetimeAtlas.IncompleteFrom, ``SpacetimeAtlas.CauchyData, ``ClockData] do
      if used.contains dep then throwError "Unexpected comparison dependency {dep} for {root}"
    logInfo m!"Geometric bridge dependencies OK for {root}"

  -- Establish the flat example independently of the singularity theorem.
  for root in [``Minkowski.minkowski_futureNullComplete, ``Minkowski.minkowski_nullRicci,
      ``Minkowski.minkowski_exists_futureNull, ``Minkowski.minkowski_timelikeCauchy_slice0,
      ``Minkowski.slice0_noncompact, ``Minkowski.minkowski_timeAxis,
      ``Minkowski.roundEmbedding_spacelike, ``Minkowski.round_normal] do
    let (_, used, unresolved) := dependencyClosure env #[root]
    unless unresolved.isEmpty do throwError "Unresolved Minkowski dependencies for {root}"
    for dep in [``C4Metric.penrose_direct, ``C4Metric.penrose_optical,
        ``C4Metric.TangentNullIncompleteness] do
      if used.contains dep then throwError "Unexpected singularity dependency {dep} in {root}"
    if root == ``Minkowski.minkowski_futureNullComplete then
      for dep in [``Minkowski.line_geodesic, ``C4Metric.geodesicAt_change_chart] do
        unless used.contains dep do throwError "Missing affine line transport {dep}"

  -- Compute both signs from the embedded mean curvature before invoking
  -- any global theorem. In particular, completeness must play no role.
  for root in [``Minkowski.round_expansions, ``Minkowski.round_not_trapped_local] do
    let (_, used, unresolved) := dependencyClosure env #[root]
    unless unresolved.isEmpty do throwError "Unresolved sphere dependencies for {root}"
    for dep in [``Minkowski.round_expansion, ``C4Metric.embeddedMeanCurvature,
        ``SpacetimeAtlas.EventSurface.patchExpansion_eq_neg_inner_meanCurvatureVector] do
      unless used.contains dep do throwError "Missing geometric sign check {dep} in {root}"
    for dep in [``C4Metric.FutureNullComplete, ``C4Metric.TangentNullIncompleteness,
        ``C4Metric.penrose_direct, ``C4Metric.penrose_optical,
        ``Minkowski.minkowski_timelikeCauchy_slice0] do
      if used.contains dep then throwError "Unexpected global dependency {dep} in {root}"
    logInfo m!"Local sphere expansion dependencies OK for {root}"

  for (root, required, excluded) in
      [(``Minkowski.minkowski_no_trapped_surface_direct,
        ``C4Metric.penrose_not_complete_direct, ``C4Metric.penrose_not_complete_optical),
       (``Minkowski.round_not_trapped_direct,
        ``Minkowski.minkowski_no_trapped_surface_direct, ``C4Metric.penrose_not_complete_optical),
       (``Minkowski.round_not_trapped_optical,
        ``Minkowski.minkowski_no_trapped_surface_optical, ``C4Metric.penrose_not_complete_direct),
       (``Minkowski.minkowski_no_trapped_surface_optical,
        ``C4Metric.penrose_not_complete_optical, ``C4Metric.penrose_not_complete_direct)] do
    let (_, used, unresolved) := dependencyClosure env #[root]
    unless unresolved.isEmpty do throwError "Unresolved Minkowski dependencies for {root}"
    for dep in [required, ``Minkowski.minkowski_futureNullComplete, ``Minkowski.minkowski_nullRicci,
        ``Minkowski.minkowski_timelikeCauchy_slice0, ``Minkowski.slice0_noncompact] do
      unless used.contains dep do throwError "Missing model dependency {dep} in {root}"
    if used.contains excluded then throwError "Unexpected comparison {excluded} in {root}"
    logInfo m!"Minkowski dependencies OK for {root}"

  let direct := ``Surface.InitialNormals.penrose_of_chronology
  let optical := ``Surface.InitialNormals.penrose_optical_of_chronology
  let localDirect := ``Surface.InitialNormals.penrose_of_localPairs
  let localOptical := ``Surface.InitialNormals.penrose_optical_of_localPairs
  let coverDirect := ``SpacetimeAtlas.outsideBound_direct
  let coverOptical := ``SpacetimeAtlas.outsideBound_optical
  for (root, required, other) in
      [(``Milne.milne_penrose, direct, optical),
       (``Milne.milne_penrose_optical, optical, direct),
       (``Milne.milne_local_direct, localDirect, localOptical),
       (``Milne.milne_local_optical, localOptical, localDirect),
       (``SpacetimeAtlas.CauchyData.penrose_direct, localDirect, localOptical),
       (``SpacetimeAtlas.CauchyData.penrose_optical, localOptical, localDirect),
       (``SpacetimeAtlas.CauchyData.penrose_intrinsic_direct, localDirect, localOptical),
       (``SpacetimeAtlas.CauchyData.penrose_intrinsic_optical, localOptical, localDirect),
       (``C4Metric.penrose_not_complete_direct, coverDirect, coverOptical),
       (``C4Metric.penrose_not_complete_optical, coverOptical, coverDirect),
       (``C4Metric.penrose_normalized_direct, coverDirect, coverOptical),
       (``C4Metric.penrose_normalized_optical, coverOptical, coverDirect),
       (``C4Metric.penrose_direct, coverDirect, coverOptical),
       (``C4Metric.penrose_optical, coverOptical, coverDirect),
       (``C4Metric.penrose_local_direct, coverDirect, coverOptical),
       (``C4Metric.penrose_local_optical, coverOptical, coverDirect),
       (``SpacetimeAtlas.penrose_closed_direct, coverDirect, coverOptical),
       (``SpacetimeAtlas.penrose_closed_optical, coverOptical, coverDirect),
       (``SpacetimeAtlas.penrose_curves_direct, coverDirect, coverOptical),
       (``SpacetimeAtlas.penrose_curves_optical, coverOptical, coverDirect)] do
    let (_, seen, missing) := dependencyClosure env #[root]
    unless missing.isEmpty && seen.contains required do
      throwError "Incomplete comparison dependency check for {root}"
    let directCore := ``Surface.InitialNormals.generator_bound_of_fermi
    let opticalCore := ``time_le_of_screenIndex
    let isDirect := required == direct || required == localDirect || required == coverDirect
    let core := if isDirect then directCore else opticalCore
    let otherCore := if isDirect then opticalCore else directCore
    unless seen.contains core do
      throwError "Missing comparison estimate {core} for {root}"
    let intrinsic := root == ``SpacetimeAtlas.CauchyData.penrose_intrinsic_direct ||
      root == ``SpacetimeAtlas.CauchyData.penrose_intrinsic_optical
    let localCover := required == coverDirect || required == coverOptical
    if localCover then
      let curves := root == ``SpacetimeAtlas.penrose_curves_direct ||
        root == ``SpacetimeAtlas.penrose_curves_optical
      if curves then
        unless seen.contains ``SpacetimeAtlas.CauchyData.of_curve_section do
          throwError "Missing curve section for {root}"
      else
        for dep in [causality, ``SpacetimeAtlas.flowSection_of_timelikeCauchy,
            ``SpacetimeAtlas.curveReaches_iff_of_orientation,
            ``SpacetimeAtlas.CauchyData.finish_estimate_of_closed] do
          unless seen.contains dep do throwError "Missing Cauchy reduction {dep} for {root}"
        for dep in [``SpacetimeAtlas.CauchyData, ``ClockData, ``SpacetimeAtlas.closed_of_diamonds,
            ``SplitAtlas.closed_reaches_of_diamonds] do
          if seen.contains dep then throwError "Unexpected global input {dep} for {root}"
      for dep in [
          ``SpacetimeAtlas.NullArc.exists_regular_tube,
          ``SpacetimeAtlas.SplicedTube.regularChart,
          ``SpacetimeAtlas.RegularChart.exists_chartMetric,
          ``SpacetimeAtlas.exists_observer_coframe,
          ``SpacetimeAtlas.RegularChart.exists_chartTime,
          ``SpacetimeAtlas.RegularChart.adjoin, ``SpacetimeAtlas.RegularChart.timelikeLines,
          ``SpacetimeAtlas.RegularChart.adjoin_adapted,
          ``SpacetimeAtlas.Inclusion.convergence,
          ``Surface.InitialNormals.finite_lifetime_of_localPairs] do
        unless seen.contains dep do
          throwError "Missing temporary chart construction {dep} for {root}"
      for dep in [``SpacetimeAtlas.EventSurface.TubeCondition,
          ``SpacetimeAtlas.RegularArcCharts, ``SpacetimeAtlas.RealizesRegularTubes,
          ``SpacetimeAtlas.RealizedTube, ``Surface.InitialNormals.NormalCharts,
          ``SplitAtlas.RegularArcCharts, ``Surface.InitialNormals.GeneratesBoundaryByIndex,
          ``SplitAtlas.RegularOpticsAt, ``SprayLift, ``null_geodesic_incompleteness] do
        if seen.contains dep then
          throwError "Unexpected legacy dependency {dep} in {root}"
    if root == ``C4Metric.penrose_not_complete_direct ||
        root == ``C4Metric.penrose_not_complete_optical then
      let estimate := if isDirect then ``C4Metric.penrose_direct else ``C4Metric.penrose_optical
      for dep in [estimate, ``C4Metric.futureNull_unique, ``C4Metric.normalizedExpansions_iff_past,
          ``C4Metric.no_solution_through_of_nonextension] do
        unless seen.contains dep do throwError "Missing initial value argument {dep} for {root}"
      let some info := env.find? root | throwError "Missing theorem {root}"
      let signature := info.type.getUsedConstants
      for dep in [``C4Metric.TimelikeCauchy, ``C4Metric.NullRicciConvergence,
          ``C4Metric.NegativeNormalizedExpansions, ``C4Metric.FutureNullComplete] do
        unless signature.contains dep do throwError "Missing input or conclusion {dep} for {root}"
    if root == ``C4Metric.penrose_normalized_direct || root == ``C4Metric.penrose_normalized_optical then
      let estimate := if isDirect then ``C4Metric.penrose_direct else ``C4Metric.penrose_optical
      for dep in [estimate, ``C4Metric.normalizedExpansions_iff_past,
          ``C4Metric.normalizedNullIncompleteness_iff, ``C4Metric.normalize_future,
          ``SpacetimeAtlas.NullArc.rescale] do
        unless seen.contains dep do throwError "Missing normalization bridge {dep} for {root}"
    if root == ``C4Metric.penrose_direct || root == ``C4Metric.penrose_optical then
      for dep in [``C4Metric.boundedNullIncompleteness_iff_tangent,
          ``C4Metric.nullArc_iff_futureNullGeodesicAt, ``C4Metric.lift_incomplete,
          ``C4Metric.embeddedSurface_futureNormal_iff,
          ``C4Metric.embeddedSurface_expansion_eq] ++ intrinsicInputs do
        unless seen.contains dep do throwError "Missing intrinsic bridge {dep} for {root}"
      for dep in [``SpacetimeAtlas.curve_diamonds_of_timelikeCauchy,
          ``SpacetimeAtlas.closed_curve_graph_of_diamonds,
          ``SpacetimeAtlas.penrose_curves_direct, ``SpacetimeAtlas.penrose_curves_optical] do
        if seen.contains dep then throwError "Unexpected diamond route {dep} for {root}"
      let some info := env.find? root | throwError "Missing theorem {root}"
      let signature := info.type.getUsedConstants
      for dep in [``C4Metric.TimelikeCauchy, ``C4Metric.NullRicciConvergence,
          ``C4Metric.Spacelike, ``C4Metric.embeddedMeanCurvature, ``C4Metric.TangentNullIncompleteness] do
        unless signature.contains dep do throwError "Missing signature component {dep} in {root}"
      for dep in [``IsCompact, ``IsClosed, ``CauchySection, ``SpacetimeAtlas.CurveReaches,
          ``SpacetimeAtlas.LocalTimelikeClosure, ``SpacetimeAtlas.HasNormalVariations,
          ``SpacetimeAtlas.HasNormalNeighbourhoods, ``SpacetimeAtlas.MetricCover,
          ``SpacetimeAtlas.SmoothCover, ``SpacetimeAtlas.EventSurface,
          ``SpacetimeAtlas.ContinuousTimeCoframe, ``SpacetimeAtlas.ConsistentTimeOrientation] do
        if signature.contains dep then throwError "Unexpected input {dep} in {root}"
    if intrinsic then
      unless seen.contains ``SpacetimeAtlas.EventSurface.NormalGerms.normalCharts_of_tubes do
        throwError "Missing intrinsic normal charts for {root}"
    if intrinsic || localCover then
      for dep in [``SpacetimeAtlas.exists_observer,
          ``SpacetimeAtlas.EventSurface.exists_ordered,
          ``SpacetimeAtlas.EventSurface.NormalGerms.Ordered.localPairs,
          ``SpacetimeAtlas.EventSurface.NormalGerms.traceIn_change,
          ``SpacetimeAtlas.EventSurface.NormalGerms.Ordered.eventually_match,
          ``SpacetimeAtlas.EventSurface.NormalGerms.expansion_eq] do
        unless seen.contains dep do
          throwError "Missing intrinsic construction {dep} for {root}"
    if intrinsic || localCover || root == ``SpacetimeAtlas.CauchyData.penrose_direct ||
        root == ``SpacetimeAtlas.CauchyData.penrose_optical then
      unless seen.contains ``SpacetimeAtlas.exists_complete_timelike_flow_of_cover &&
          seen.contains ``SpacetimeAtlas.exists_complete_timelike_flow do
        throwError "Missing complete timelike flow construction for {root}"
    for dep in [other, otherCore, ``Milne.TrapChart.RayCharts.lifetime_lt_one,
        ``Milne.TrapChart.RayCharts.finiteLifetime, ``Milne.TrapChart.RayCharts.lifetime_iff,
        ``Milne.exact_lifetime] do
      if seen.contains dep then
        throwError "Unexpected dependency of {root} on {dep}"
    logInfo m!"Penrose comparison dependencies OK for {root}"

run_cmd do
  let env := (← getEnv).setExporting false
  let header := env.header
  -- 1. Enumerate every constant of every imported `PseudoRiemannian*` module.
  let mut targets : Array Name := #[]
  let mut nModules : Nat := 0
  for h : i in [0:header.moduleNames.size] do
    let modName := header.moduleNames[i]
    if (`PseudoRiemannian).isPrefixOf modName then
      nModules := nModules + 1
      if let some data := header.moduleData[i]? then
        targets := targets ++ data.constNames
  if nModules == 0 || targets.isEmpty then
    throwError "full audit: no PseudoRiemannian modules or constants found"
  let nNamespace := (targets.filter fun n => (`PseudoRiemannian).isPrefixOf n).size
  -- 2. Per-constant pass (same machinery as `#print axioms`).
  let mut bad : Array (Name × Array Name) := #[]
  for c in targets do
    let axs ← collectAxioms c
    let extra := axs.filter fun a => !allowedAxioms.contains a
    unless extra.isEmpty do
      bad := bad.push (c, extra)
  unless bad.isEmpty do
    throwError "full audit FAILED (per-constant pass): {bad.size} constants depend on \
      non-standard axioms: {bad.toList.take 50}"
  -- 3. Independent closure pass (no precomputed axiom tables).
  let (axs, nVisited, missing) := closureAxioms env targets
  -- A name that cannot be resolved would silently cut the traversal short, so it is an error.
  unless missing.isEmpty do
    throwError "full audit FAILED (closure pass): {missing.size} referenced constants not found \
      in the environment, so their dependencies were not checked: {missing.toList.take 50}"
  let extra := axs.toList.filter fun a => !allowedAxioms.contains a
  unless extra.isEmpty do
    throwError "full audit FAILED (closure pass): non-standard axioms reachable: {extra}"
  for a in allowedAxioms do
    unless axs.contains a do
      throwError "full audit positive control FAILED: expected to reach {a}"
  logInfo m!"full audit OK: {targets.size} constants from {nModules} PseudoRiemannian modules \
    ({nNamespace} in the PseudoRiemannian namespace) checked individually; closure pass visited \
    {nVisited} constants (no unresolved names); axioms used: {axs.toList}"

end PseudoRiemannian.FullAudit
