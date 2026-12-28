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
        if dep == `four_functions_theorem then
          seen := seen.insert dep
          continue
        if let some idx := env.getModuleIdxFor? dep then
          if idx != origin then continue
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
    `PolyhedronDiameter.IsPolyhedron.ediam_lt,
    `PolyhedronDiameter.IsPolyhedron.exists_inequalities,
    `PolyhedronDiameter.Inequalities.isLabeling,
    `PolyhedronDiameter.Inequalities.exists_walk,
    `PolyhedronDiameter.IsLabeling.ediam_lt,
    `PolyhedronDiameter.IsComplex.mean_part_le,
    `PolyhedronDiameter.IsComplex.container_full,
    `PolyhedronDiameter.IsComplex.exists_fingerprint,
    `PolyhedronDiameter.Z_le_of_containers,
    `PolyhedronDiameter.IsComplex.smallInside_of_containers,
    `PolyhedronDiameter.IsComplex.exists_dense,
    `PolyhedronDiameter.IsComplex.exists_colors,
    `PolyhedronDiameter.exists_large_overlap,
    `PolyhedronDiameter.IsDense.three_quarters,
    `PolyhedronDiameter.le_Φ_inter,
    `PolyhedronDiameter.IsDense.share,
    `PolyhedronDiameter.share_or_split,
    `PolyhedronDiameter.AfterSteps.step,
    `PolyhedronDiameter.IsComplex.exists_small_link,
    `PolyhedronDiameter.AfterSteps.given_up_le,
    `PolyhedronDiameter.AfterSteps.few_light,
    `PolyhedronDiameter.AfterSteps.steps_le,
    `PolyhedronDiameter.InRound.step,
    `PolyhedronDiameter.InRound.steps_le,
    `PolyhedronDiameter.exists_splitting_windows,
    `PolyhedronDiameter.potential_moveDown,
    `PolyhedronDiameter.Small.moveDown,
    `PolyhedronDiameter.one_round,
    `PolyhedronDiameter.many_rounds,
    `PolyhedronDiameter.Parameters.admissible,
    `PolyhedronDiameter.Parameters.cost_le,
    `PolyhedronDiameter.Parameters.fraction_left,
    `PolyhedronDiameter.long_minor,
    `PolyhedronDiameter.recursion,
    `PolyhedronDiameter.F_le_pow,
    `PolyhedronDiameter.iterated_bound,
    `PolyhedronDiameter.logarithmic_bound]
  let old := [
    `PolyhedronDiameter.IsComplex.mean_size_le,
    `PolyhedronDiameter.sum_marginals,
    `PolyhedronDiameter.sum_containing,
    `PolyhedronDiameter.Z_containing,
    `PolyhedronDiameter.Z_mul_Z_le]
  let new := [
    `PolyhedronDiameter.audit_split,
    `PolyhedronDiameter.audit_delete,
    `PolyhedronDiameter.audit_nest,
    `PolyhedronDiameter.audit_increment,
    `PolyhedronDiameter.IsComplex.audit_profile,
    `PolyhedronDiameter.IsComplex.audit_marked,
    `PolyhedronDiameter.audit_pair_step,
    `PolyhedronDiameter.audit_harris]
  let extra := [
    `PolyhedronDiameter.audit_excess]
  let extended := [
    `PolyhedronDiameter.polyhedron_bound,
    `PolyhedronDiameter.Δ_le_floor]
  let path := [
    `PolyhedronDiameter.absorb_twos,
    `PolyhedronDiameter.IsPolyhedron.dim_le]
  let finiteBound := [
    `PolyhedronDiameter.F_le_rpow,
    `PolyhedronDiameter.length_bound]
  let second := [
    `PolyhedronDiameter.asymptotic_length_bound,
    `PolyhedronDiameter.levels_le]
  let checks := common ++ old ++ new ++ extra ++ extended ++ path ++ finiteBound ++ second ++ [`four_functions_theorem]

  let revised := env.contains `PolyhedronDiameter.IsComplex.audit_profile
  for n in roots ++ checks do
    let present := if old.contains n then !revised else if new.contains n || extra.contains n then revised else true
    unless env.contains n == present do throwError "Unexpected declaration status {n}"
  for root in roots do
    let .ok seen := traceProofValues env root `PolyhedronDiameter.polyhedron_bound
      | throwError "Failed to trace {root}"
    logInfo m!"{root}"
    for n in checks do
      if seen.contains n then logInfo m!"  {n}"
