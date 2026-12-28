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
        unless (`Lueck).isPrefixOf dep do continue
        seen := seen.insert dep
        todo := todo.push dep
  throw "Traversal did not reach a fixed point"

open Lean in
run_cmd do
  let env ← getEnv
  let roots := [
    `Lueck.main_theorem,
    `Lueck.conjecture_fails]
  let shared := [
    `Lueck.Setting.ofPrime,
    `Lueck.Setting.bijective_lift_γ,
    `Lueck.Setting.nonempty_mulEquiv_freeGroup,
    `Lueck.Setting.alternating_degrees,
    `Lueck.Setting.toMatrix_injective,
    `Lueck.Setting.N_two,
    `Lueck.Setting.N_le_H,
    `Lueck.Setting.hasPowerIndex_N,
    `Lueck.Setting.congruenceSubgroups,
    `Lueck.Setting.congruenceChain,
    `Lueck.Setting.isPChain_congruenceChain,
    `Lueck.Setting.one_le_congruenceChain,
    `Lueck.Setting.large_limit,
    `Lueck.Setting.exists_blocks,
    `Lueck.Setting.exists_representation,
    `Lueck.Setting.exists_solution,
    `Lueck.Setting.one_le_ν,
    `Lueck.Step.exists_extension,
    `Lueck.Step.exists_root_mem,
    `Lueck.Step.follows_rows,
    `Lueck.Step.follows_columns,
    `Lueck.Step.follows_telescoped,
    `Lueck.Step.telescoped_add,
    `Lueck.Step.entriesLE_telescoped,
    `Lueck.Step.W_eq_row,
    `Lueck.Step.W_eq_column,
    `Lueck.Step.telescope,
    `Lueck.Plane.root_origin,
    `Lueck.Plane.root_shift_mem,
    `Lueck.Plane.lineRoot_mem,
    `Lueck.Plane.root_swap,
    `Lueck.Setting.mem_kernel_M,
    `Lueck.Setting.bijective_point,
    `Lueck.Setting.finrank_solutions,
    `Lueck.Setting.ν_eq,
    `Lueck.exists_fixed_ne_zero,
    `Lueck.finrank_le_card_mul_finrank_invariants,
    `Lueck.nullity_mono,
    `Lueck.nullity_le_relIndex_mul,
    `Lueck.normalizedNullity_le,
    `Lueck.ResidualChain.IsPChain.antitone,
    `Lueck.ResidualChain.IsPChain.exists_hasLimit,
    `Lueck.coordinates_mem_kernel,
    `Lueck.nullity_inCoordinates,
    `Lueck.nullity_transport,
    `Lueck.Setting.isCounterexample,
    `Lueck.IsCounterexample.of_nullity_eq,
    `Lueck.Setting.exists_counterexample]
  let old := [
    `Lueck.Setting.K_antitone,
    `Lueck.Setting.hasPowerIndex_K,
    `Lueck.Setting.tendsto_index_K,
    `Lueck.Setting.d_lt_card_trace_zero,
    `Lueck.Setting.eq_zero_of_vanishes_on_block,
    `Lueck.Setting.finrank_solutions_le,
    `Lueck.Setting.ν_le,
    `Lueck.Setting.unwoundChain,
    `Lueck.Setting.isPChain_unwoundChain,
    `Lueck.Setting.unwoundChain_le,
    `Lueck.Setting.le_unwoundChain,
    `Lueck.Setting.tendsto_bound,
    `Lueck.Setting.zero_limit,
    `Lueck.Setting.small_limit]
  let new := [
    `Lueck.Setting.index_ring,
    `Lueck.Setting.eq_zero_of_vanishes_on_quarter,
    `Lueck.Setting.nullity_le_block,
    `Lueck.Setting.normalizedNullity_le_of_ring,
    `Lueck.Setting.exists_auditRing,
    `Lueck.Setting.AuditRing.movement,
    `Lueck.Setting.AuditRing.rectangles,
    `Lueck.Setting.AuditRing.cut_index,
    `Lueck.Setting.AuditRing.cut_mem,
    `Lueck.Setting.AuditRing.descending,
    `Lueck.Setting.AuditRing.chain,
    `Lueck.Setting.AuditRing.chain_power,
    `Lueck.Setting.AuditRing.upper,
    `Lueck.Setting.AuditRing.lower,
    `Lueck.Setting.AuditRing.limit_bound,
    `Lueck.Setting.AuditRing.diagonal,
    `Lueck.Setting.AuditRing.fixed]
  let revised := env.contains `Lueck.Setting.AuditRing.chain
  let checks := shared ++ (if revised then new else old)
  for n in roots ++ checks do
    unless env.contains n do throwError "Missing declaration {n}"
  for n in (if revised then old else new) do
    if env.contains n then throwError "Unexpected declaration {n}"
  for root in roots do
    let .ok seen := traceProofValues env root
      | throwError "Proof traversal failed for {root}"
    logInfo m!"{root}"
    for n in checks do
      if seen.contains n then logInfo m!"  {n}"
