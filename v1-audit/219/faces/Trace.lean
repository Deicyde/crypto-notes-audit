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
        unless (`PolyhedronDiameter).isPrefixOf dep do continue
        seen := seen.insert dep
        todo := todo.push dep
  throw "Traversal did not reach a fixed point"

open Lean in
run_cmd do
  let env ← getEnv
  let roots := [
    `PolyhedronDiameter.short_paths,
    `PolyhedronDiameter.diameter_bound,
    `PolyhedronDiameter.asymptotic_diameter_bound]
  let common := [
    `PolyhedronDiameter.IsPolyhedron.exists_irredundant,
    `PolyhedronDiameter.IsPolyhedron.exists_inequalities,
    `PolyhedronDiameter.Inequalities.Irredundant.card_le_facets,
    `PolyhedronDiameter.Inequalities.Irredundant.exists_tight_eq,
    `PolyhedronDiameter.Inequalities.facets_le_card,
    `PolyhedronDiameter.Inequalities.along_eq_bot_of_maximal,
    `PolyhedronDiameter.Inequalities.mem_vertices,
    `PolyhedronDiameter.Inequalities.exists_tight_ne_zero,
    `PolyhedronDiameter.Inequalities.Improves.exists_ray,
    `PolyhedronDiameter.Inequalities.Improves.exists_edge,
    `PolyhedronDiameter.Inequalities.exists_better_neighbor,
    `PolyhedronDiameter.Inequalities.exists_walk,
    `PolyhedronDiameter.Inequalities.isLabeling,
    `PolyhedronDiameter.IsLabeling.preconnected,
    `PolyhedronDiameter.exists_mem_support_dist_eq,
    `PolyhedronDiameter.IsLabeling.isLayerSystem,
    `PolyhedronDiameter.IsLabeling.dist_lt,
    `PolyhedronDiameter.IsLabeling.ediam_lt,
    `PolyhedronDiameter.IsMinor.isLayerSystem,
    `PolyhedronDiameter.IsLayerSystem.length_le,
    `PolyhedronDiameter.largest_length,
    `PolyhedronDiameter.long_minor,
    `PolyhedronDiameter.recursion,
    `PolyhedronDiameter.F_le_pow,
    `PolyhedronDiameter.iterated_bound,
    `PolyhedronDiameter.logarithmic_bound,
    `PolyhedronDiameter.F_le_rpow,
    `PolyhedronDiameter.length_bound,
    `PolyhedronDiameter.asymptotic_length_bound,
    `PolyhedronDiameter.Δ_le_floor,
    `PolyhedronDiameter.absorb_twos]
  let original := [
    `PolyhedronDiameter.polyhedron_bound,
    `PolyhedronDiameter.IsPolyhedron.dim_le,
    `PolyhedronDiameter.IsPolyhedron.ediam_lt]
  let added := [
    `PolyhedronDiameter.IsLabeling.link_bound,
    `PolyhedronDiameter.IsLabeling.common_dist,
    `PolyhedronDiameter.IsLabeling.pair_bound,
    `PolyhedronDiameter.IsLabeling.trim_diameter,
    `PolyhedronDiameter.Inequalities.extend_at,
    `PolyhedronDiameter.Inequalities.full_at,
    `PolyhedronDiameter.IsPolyhedron.trim,
    `PolyhedronDiameter.IsPolyhedron.by_links,
    `PolyhedronDiameter.IsPolyhedron.dim_from_basis,
    `PolyhedronDiameter.diameter_from_links,
    `PolyhedronDiameter.Inequalities.restricted_basis,
    `PolyhedronDiameter.Inequalities.on_section]
  let further := [
    `PolyhedronDiameter.Inequalities.rank_bound,
    `PolyhedronDiameter.Inequalities.section_diameter,
    `PolyhedronDiameter.excess_bound,
    `PolyhedronDiameter.fixed_excess,
    `PolyhedronDiameter.zero_excess,
    `PolyhedronDiameter.uniform_excess,
    `PolyhedronDiameter.asymptotic_excess]
  let revised := env.contains `PolyhedronDiameter.IsLabeling.link_bound
  if revised then
    for n in original do
      if env.contains n then throwError "Unexpected declaration {n}"
  let checks := roots ++ common ++ (if revised then added ++ further else original)
  for n in checks do
    unless env.contains n do throwError "Missing declaration {n}"
  for root in roots ++ (if revised then further else []) do
    let .ok seen := traceProofValues env root
      | throwError "Proof traversal failed for {root}"
    logInfo m!"{root}"
    for n in checks do
      if n != root && seen.contains n then logInfo m!"  {n}"

#check PolyhedronDiameter.short_paths
#check PolyhedronDiameter.diameter_bound
#check PolyhedronDiameter.asymptotic_diameter_bound
#print PolyhedronDiameter.ShortPaths
#print PolyhedronDiameter.DiameterBound
#print PolyhedronDiameter.AsymptoticDiameterBound
#print PolyhedronDiameter.PolyhedronBound
#print PolyhedronDiameter.Δ
#print PolyhedronDiameter.graph
#print PolyhedronDiameter.dim
#print PolyhedronDiameter.facets
#print axioms PolyhedronDiameter.short_paths
#print axioms PolyhedronDiameter.diameter_bound
#print axioms PolyhedronDiameter.asymptotic_diameter_bound
#print axioms PolyhedronDiameter.IsPolyhedron.exists_irredundant
#print axioms PolyhedronDiameter.IsPolyhedron.exists_inequalities
#print axioms PolyhedronDiameter.Inequalities.Irredundant.card_le_facets
#print axioms PolyhedronDiameter.Inequalities.Irredundant.exists_tight_eq
#print axioms PolyhedronDiameter.Inequalities.facets_le_card
#print axioms PolyhedronDiameter.Inequalities.along_eq_bot_of_maximal
#print axioms PolyhedronDiameter.Inequalities.mem_vertices
#print axioms PolyhedronDiameter.Inequalities.exists_tight_ne_zero
#print axioms PolyhedronDiameter.Inequalities.Improves.exists_ray
#print axioms PolyhedronDiameter.Inequalities.Improves.exists_edge
#print axioms PolyhedronDiameter.Inequalities.exists_better_neighbor
#print axioms PolyhedronDiameter.Inequalities.exists_walk
#print axioms PolyhedronDiameter.Inequalities.isLabeling
#print axioms PolyhedronDiameter.IsLabeling.preconnected
#print axioms PolyhedronDiameter.exists_mem_support_dist_eq
#print axioms PolyhedronDiameter.IsLabeling.isLayerSystem
#print axioms PolyhedronDiameter.IsLabeling.dist_lt
#print axioms PolyhedronDiameter.IsLabeling.ediam_lt
#print axioms PolyhedronDiameter.IsMinor.isLayerSystem
#print axioms PolyhedronDiameter.IsLayerSystem.length_le
#print axioms PolyhedronDiameter.largest_length
#print axioms PolyhedronDiameter.long_minor
#print axioms PolyhedronDiameter.recursion
#print axioms PolyhedronDiameter.F_le_pow
#print axioms PolyhedronDiameter.iterated_bound
#print axioms PolyhedronDiameter.logarithmic_bound
#print axioms PolyhedronDiameter.F_le_rpow
#print axioms PolyhedronDiameter.length_bound
#print axioms PolyhedronDiameter.asymptotic_length_bound
#print axioms PolyhedronDiameter.Δ_le_floor
#print axioms PolyhedronDiameter.absorb_twos
