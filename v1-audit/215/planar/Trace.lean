open Lean in
private def traceProofValues (env : Environment) (root : Name) : Except String NameSet := do
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut todo := #[root]
  for i in [:50000] do
    let some n := todo[i]? | return seen
    let some info := env.find? n | throw s!"Missing declaration {n}"
    if let some value := info.value? (allowOpaque := true) then
      for dep in value.getUsedConstants do
        if seen.contains dep then continue
        unless (`CircularFlows).isPrefixOf dep do continue
        seen := seen.insert dep
        todo := todo.push dep
  throw "Traversal did not reach a fixed point"

open Lean in
run_cmd do
  let env ← getEnv
  let roots := [
    `CircularFlows.planar_homomorphisms,
    `CircularFlows.planar_duality,
    `CircularFlows.flows_from_odd_cuts]
  let common := [
    `CircularFlows.exists_grid_minor,
    `CircularFlows.exists_minor_of_links,
    `CircularFlows.exists_pixels,
    `CircularFlows.grid_hasDual,
    `CircularFlows.gridDual_isDualOf,
    `CircularFlows.Multigraph.HasDual.minor,
    `CircularFlows.Multigraph.Minor.isTension_iff,
    `CircularFlows.Multigraph.exists_flow_of_contract,
    `CircularFlows.Multigraph.IsDualOf.isOddEdgeConnected,
    `CircularFlows.Multigraph.IsFlow.even_card_cut,
    `CircularFlows.isBipartite_of_even_cycles,
    `CircularFlows.hasCircularFlow_of_odd_cuts,
    `CircularFlows.Multigraph.exists_isDenseOn,
    `CircularFlows.Multigraph.IsDenseOn.exists_isStrongOn,
    `CircularFlows.Multigraph.IsStrongOn.hasCircularFlow,
    `CircularFlows.Multigraph.exists_splitOff,
    `CircularFlows.Multigraph.isReducible_of_degree,
    `CircularFlows.Multigraph.PartitionInequalities.exists_boundary,
    `CircularFlows.RankInequalities.attainsAll,
    `CircularFlows.Multigraph.exists_rounding,
    `CircularFlows.orientation_iff_circular]
  let original := [
    `CircularFlows.homomorphism_of_potential]
  let added := [
    `CircularFlows.trim,
    `CircularFlows.direct_flow,
    `CircularFlows.round_scaled,
    `CircularFlows.integer_tension,
    `CircularFlows.labels_iff_flow,
    `CircularFlows.labels_iff_cycle,
    `CircularFlows.residue_step,
    `CircularFlows.cycle_iff_flow,
    `CircularFlows.cycle_iff_orientation]
  let revised := env.contains `CircularFlows.trim
  if revised then
    for n in original do
      if env.contains n then throwError "Unexpected declaration {n}"
  let checks := roots ++ common ++ (if revised then added else original)
  for n in checks do
    unless env.contains n do throwError "Missing declaration {n}"
  for root in roots do
    let .ok seen := traceProofValues env root
      | throwError "Proof traversal failed for {root}"
    logInfo m!"{root}"
    for n in checks do
      if n != root && seen.contains n then logInfo m!"  {n}"

#check CircularFlows.planar_homomorphisms
#check CircularFlows.planar_duality
#check CircularFlows.flows_from_odd_cuts
#check CircularFlows.exists_grid_minor
#print CircularFlows.PlanarHomomorphisms
#print axioms CircularFlows.planar_homomorphisms
#print axioms CircularFlows.planar_duality
#print axioms CircularFlows.flows_from_odd_cuts
#print axioms CircularFlows.exists_grid_minor
#print axioms CircularFlows.exists_minor_of_links
#print axioms CircularFlows.exists_pixels
#print axioms CircularFlows.grid_hasDual
#print axioms CircularFlows.gridDual_isDualOf
#print axioms CircularFlows.Multigraph.HasDual.minor
#print axioms CircularFlows.Multigraph.Minor.isTension_iff
#print axioms CircularFlows.Multigraph.exists_flow_of_contract
#print axioms CircularFlows.Multigraph.IsDualOf.isOddEdgeConnected
#print axioms CircularFlows.Multigraph.IsFlow.even_card_cut
#print axioms CircularFlows.isBipartite_of_even_cycles
#print axioms CircularFlows.hasCircularFlow_of_odd_cuts
#print axioms CircularFlows.Multigraph.exists_isDenseOn
#print axioms CircularFlows.Multigraph.IsDenseOn.exists_isStrongOn
#print axioms CircularFlows.Multigraph.IsStrongOn.hasCircularFlow
#print axioms CircularFlows.Multigraph.exists_splitOff
#print axioms CircularFlows.Multigraph.isReducible_of_degree
#print axioms CircularFlows.Multigraph.PartitionInequalities.exists_boundary
#print axioms CircularFlows.RankInequalities.attainsAll
#print axioms CircularFlows.Multigraph.exists_rounding
#print axioms CircularFlows.orientation_iff_circular
