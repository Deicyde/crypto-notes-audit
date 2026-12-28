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
        unless (`HyperbolicNonsofic).isPrefixOf dep do continue
        seen := seen.insert dep
        todo := todo.push dep
  throw "Traversal did not reach a fixed point"

open Lean in
run_cmd do
  let env ← getEnv
  let roots := [
    `HyperbolicNonsofic.dimension_count,
    `HyperbolicNonsofic.farFromCoboundaries,
    `HyperbolicNonsofic.Relations.mem_of_finiteIndex,
    `HyperbolicNonsofic.Relations.not_sofic]
  let shared := [
    `HyperbolicNonsofic.linearIndependent_eval,
    `HyperbolicNonsofic.linearIndependent_mul_of_fibres,
    `HyperbolicNonsofic.linearIndependent_prod_of_forall,
    `HyperbolicNonsofic.linearIndependent_monomials,
    `HyperbolicNonsofic.Exponents.exists_polynomial,
    `HyperbolicNonsofic.Exponents.card_below,
    `HyperbolicNonsofic.Extra.zBar_row,
    `HyperbolicNonsofic.Extra.zBar_column,
    `HyperbolicNonsofic.Vertex.monomial_mem_localCode,
    `HyperbolicNonsofic.Vertex.bijective_coordinates,
    `HyperbolicNonsofic.Vertex.linearIndependent_monomial,
    `HyperbolicNonsofic.dual_RS,
    `HyperbolicNonsofic.card_lowExponents_le_finrank,
    `HyperbolicNonsofic.le_card_lowExponents,
    `HyperbolicNonsofic.finrank_localCode,
    `HyperbolicNonsofic.dual_lineCode,
    `HyperbolicNonsofic.finrank_localFamily,
    `HyperbolicNonsofic.dim_two_types,
    `HyperbolicNonsofic.dim_pairs,
    `HyperbolicNonsofic.code_is_large,
    `HyperbolicNonsofic.eq_zero_of_vanishes_on_lit,
    `HyperbolicNonsofic.sum_lit_eq_sum_lampsOn,
    `HyperbolicNonsofic.code_is_small,
    `HyperbolicNonsofic.many_errors,
    `HyperbolicNonsofic.exists_pairing,
    `HyperbolicNonsofic.Pairing.exists_movePairs,
    `HyperbolicNonsofic.Pairing.card_errors_le,
    `HyperbolicNonsofic.many_fixed_points,
    `HyperbolicNonsofic.approximate_actions]
  let old := [
    `HyperbolicNonsofic.Extra.w_row,
    `HyperbolicNonsofic.Extra.w_column]
  let new := [
    `HyperbolicNonsofic.audit_fibre,
    `HyperbolicNonsofic.Extra.small_row,
    `HyperbolicNonsofic.Extra.small_column,
    `HyperbolicNonsofic.audit_errors]
  let revised := env.contains `HyperbolicNonsofic.audit_errors
  let checks := shared ++ (if revised then new else old)
  for n in roots ++ checks do
    unless env.contains n do throwError "Missing declaration {n}"
  for n in (if revised then [] else new) do
    if env.contains n then throwError "Unexpected declaration {n}"
  for root in roots do
    let .ok seen := traceProofValues env root
      | throwError "Proof traversal failed for {root}"
    logInfo m!"{root}"
    for n in checks do
      if seen.contains n then logInfo m!"  {n}"
