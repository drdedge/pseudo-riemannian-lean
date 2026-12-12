import PseudoRiemannian.Penrose

/-!
# What the two Penrose comparisons share

Reproduce the referee's project-namespace count. At each edge follow
constants in the type and body, including proof bodies. Keep private
declarations with a project user name and count each original name once.
Do not traverse through Mathlib in this descriptive statistic.
The separate FullAudit walk checks the unrestricted dependency graph.
-/

open Lean Elab Command

namespace PseudoRiemannian.Test.PenroseRoutes

private def projectClosure (env : Environment) (root : Name) : CommandElabM NameSet := do
  let mut seen : NameSet := {}
  let mut stack := #[root]
  while !stack.isEmpty do
    let n := stack[stack.size - 1]!
    stack := stack.pop
    if seen.contains n then continue
    let some ci := env.find? n | throwError "Unresolved Penrose declaration {n}"
    seen := seen.insert n
    let body := ((ci.value? true).map (·.getUsedConstants)).getD #[]
    for dep in ci.type.getUsedConstants ++ body do
      if (`PseudoRiemannian).isPrefixOf ((privateToUserName? dep).getD dep) &&
          !seen.contains dep then
        stack := stack.push dep
  return seen

open PseudoRiemannian.Penrose in
run_cmd do
  let env := (← getEnv).setExporting false
  let direct ← projectClosure env ``C4Metric.penrose_direct
  let optical ← projectClosure env ``C4Metric.penrose_optical
  let shared := (direct.toList.filter optical.contains).length
  let d := direct.toList.length
  let o := optical.toList.length
  for dep in [``SpacetimeAtlas.closed_curve_graph_of_timelikeCauchy,
      ``C4Metric.lift_incomplete, ``C4Metric.boundedNullIncompleteness_iff_tangent,
      ``C4Metric.embeddedSurface_trapped_iff] do
    unless direct.contains dep && optical.contains dep do
      throwError "Missing shared Penrose dependency {dep}"
  for (route, other, estimate) in
      [(direct, optical, ``tracedIndexForm_linear_le),
       (optical, direct, ``time_le_of_screenIndex)] do
    unless route.contains estimate && !other.contains estimate do
      throwError "Expected a route-specific focusing estimate {estimate}"
  logInfo m!"Penrose project declarations: direct {d}, optical {o}, shared {shared}, direct only {d - shared}, optical only {o - shared}"

end PseudoRiemannian.Test.PenroseRoutes
