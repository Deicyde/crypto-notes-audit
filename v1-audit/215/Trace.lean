open Lean in
private def traceProofValues (env : Environment) (root common : Name) : Except String NameSet := do
  let some origin := env.getModuleIdxFor? common | throw "Missing imported proof module"
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut todo := #[root]
  for i in [:50000] do
    let some n := todo[i]? | return seen
    let some info := env.find? n | throw s!"Missing declaration {n}"
    if let some value := info.value? (allowOpaque := true) then
      for dep in value.getUsedConstants do
        if seen.contains dep then continue
        if let some idx := env.getModuleIdxFor? dep then
          if idx != origin then continue
        seen := seen.insert dep
        todo := todo.push dep
  throw "Traversal did not reach a fixed point"

open Lean in
run_cmd do
  let env ← getEnv
  let roots := [
    `CircularFlows.jaeger_conjecture_fails,
    `CircularFlows.least_connectivity,
    `CircularFlows.least_connectivity_of_simple_graphs,
    `CircularFlows.least_odd_connectivity]
  let mainPath := [
    `CircularFlows.not_forcesOrientation,
    `CircularFlows.exists_half_large,
    `CircularFlows.Multigraph.boundary_parity,
    `CircularFlows.Multigraph.hasModuloOrientation_iff,
    `CircularFlows.Counterexample.sum_signs_parity,
    `CircularFlows.Counterexample.wheel_isLoopless,
    `CircularFlows.Counterexample.dvd_entry_add_exit,
    `CircularFlows.Counterexample.boundary_wheel,
    `CircularFlows.Counterexample.wheel_not_hasModuloOrientation,
    `CircularFlows.Counterexample.card_cut_wheel,
    `CircularFlows.Counterexample.exists_leaves,
    `CircularFlows.Counterexample.wheel_isEdgeConnected,
    `CircularFlows.Counterexample.exists_layout,
    `CircularFlows.Counterexample.card_cut_core,
    `CircularFlows.Counterexample.card_cut_gadget,
    `CircularFlows.Counterexample.le_card_cut_of_separates,
    `CircularFlows.Counterexample.IsLayout.isLoopless,
    `CircularFlows.Counterexample.IsLayout.le_card_cut,
    `CircularFlows.Counterexample.boundary_gadget_inner,
    `CircularFlows.Counterexample.gadget_cannotCarry]
  let old := [
    `CircularFlows.Counterexample.walk_visits,
    `CircularFlows.Counterexample.walk_visits_residue]
  let new := [
    `CircularFlows.Counterexample.audit_turn,
    `CircularFlows.Counterexample.audit_closed,
    `CircularFlows.Counterexample.audit_missing,
    `CircularFlows.Counterexample.audit_odd,
    `CircularFlows.Counterexample.audit_needed]
  let extra := [
    `CircularFlows.Counterexample.audit_glue,
    `CircularFlows.Counterexample.audit_odd_iff,
    `CircularFlows.Counterexample.Carries.congr,
    `CircularFlows.Counterexample.audit_even_iff]
  let upper := [
    `CircularFlows.modulo_orientations,
    `CircularFlows.strength_from_connectivity,
    `CircularFlows.Multigraph.exists_stronglyConnected,
    `CircularFlows.Multigraph.exists_orientation,
    `CircularFlows.Multigraph.exists_boundary,
    `CircularFlows.Multigraph.PartitionInequalities.exists_boundary,
    `CircularFlows.Multigraph.exists_rounding,
    `CircularFlows.Multigraph.isStronglyConnected_reverse]
  let simplePath := [
    `CircularFlows.simple_graphs_suffice,
    `CircularFlows.forcesOrientation_of_simple,
    `CircularFlows.Multigraph.withCliques_isSimple,
    `CircularFlows.Multigraph.IsEdgeConnected.withCliques,
    `CircularFlows.Multigraph.HasModuloOrientation.of_withCliques,
    `CircularFlows.Multigraph.isEdgeConnected_iff,
    `CircularFlows.Multigraph.hasModuloOrientation_of_digraph,
    `CircularFlows.Multigraph.IsOrientationOf.digraph]
  let oddPath := [
    `CircularFlows.orientation_iff_circular,
    `CircularFlows.flows_from_odd_cuts,
    `CircularFlows.hasCircularFlow_of_odd_cuts,
    `CircularFlows.Multigraph.exists_splitOff,
    `CircularFlows.Multigraph.HasCircularFlow.of_splitOff,
    `CircularFlows.Multigraph.IsStrongOn.hasCircularFlow,
    `CircularFlows.Multigraph.IsDenseOn.exists_isStrongOn,
    `CircularFlows.Multigraph.isReducible_of_degree]
  let checks := mainPath ++ old ++ new ++ extra ++ upper ++ simplePath ++ oddPath

  let revised := env.contains `CircularFlows.Counterexample.audit_needed
  for n in roots ++ checks do
    let present := if old.contains n then !revised else if new.contains n || extra.contains n then revised else true
    unless env.contains n == present do throwError "Unexpected declaration status {n}"
  for root in roots do
    let .ok seen := traceProofValues env root `CircularFlows.modulo_orientations
      | throwError "Proof traversal failed for {root}"
    logInfo m!"{root}"
    for n in checks do
      if seen.contains n then logInfo m!"  {n}"
