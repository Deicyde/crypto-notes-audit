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
        unless (`LargeCoefficients).isPrefixOf dep do continue
        seen := seen.insert dep
        todo := todo.push dep
  throw "Traversal did not reach a fixed point"

open Lean in
run_cmd do
  let env ← getEnv
  let roots := [
    `LargeCoefficients.many_values,
    `LargeCoefficients.standard_separates,
    `LargeCoefficients.game_circuits,
    `LargeCoefficients.cutting_planes_separation,
    `LargeCoefficients.circuit_separation]
  let common := [
    `LargeCoefficients.exists_spread,
    `LargeCoefficients.spread_rows,
    `LargeCoefficients.pr_lowest_le,
    `LargeCoefficients.pr_exists_lowest_le,
    `LargeCoefficients.shifting_lemma,
    `LargeCoefficients.pr_le_of_density_le,
    `LargeCoefficients.pr_sparse_le,
    `LargeCoefficients.dense_columns,
    `LargeCoefficients.ex_hit,
    `LargeCoefficients.ex_hit_mul_hit_le,
    `LargeCoefficients.SpreadWishes.le_pr_grants,
    `LargeCoefficients.spread_lemma,
    `LargeCoefficients.Game.Safe.mono,
    `LargeCoefficients.Game.Safe.bits_le,
    `LargeCoefficients.Game.Reached.layer_lt,
    `LargeCoefficients.Game.Safe.cutOff_iff,
    `LargeCoefficients.Game.Safe.shift,
    `LargeCoefficients.Game.exists_newGaps,
    `LargeCoefficients.Game.exists_fresh_numbers,
    `LargeCoefficients.Game.NewGaps.exists_answers,
    `LargeCoefficients.Game.spreadWishes_answers,
    `LargeCoefficients.Game.Admissible.pr_not_grants_le,
    `LargeCoefficients.Game.extension_lemma,
    `LargeCoefficients.Game.Harmless.no_state,
    `LargeCoefficients.Game.DagStep.harmless,
    `LargeCoefficients.Game.forgetting,
    `LargeCoefficients.Game.exists_all_harmless,
    `LargeCoefficients.Game.hasState_of_large,
    `LargeCoefficients.Game.nodeOf_contains,
    `LargeCoefficients.Game.leaf_of_axiom,
    `LargeCoefficients.Game.triangleDag_of_refutation,
    `LargeCoefficients.Game.few_values,
    `LargeCoefficients.Game.long_refutation,
    `LargeCoefficients.Game.exists_minMaxPlusCircuit,
    `LargeCoefficients.Game.triangleDag_of_circuit,
    `LargeCoefficients.Game.large_circuit,
    `LargeCoefficients.Game.large_boolean_circuit,
    `LargeCoefficients.NumberCircuit.short_refutation,
    `LargeCoefficients.NumberCircuit.exhaustive_refutation,
    `LargeCoefficients.Game.standard_admissible,
    `LargeCoefficients.Game.standard_le_R,
    `LargeCoefficients.Game.standard_m_le,
    `LargeCoefficients.aboutTenthPower,
    `LargeCoefficients.aboutTenthPower_m,
    `LargeCoefficients.le_rpow,
    `LargeCoefficients.rpow_le_sub,
    `LargeCoefficients.poly_le_two_pow,
    `LargeCoefficients.Separates.rename,
    `LargeCoefficients.exists_family,
    `LargeCoefficients.refutation_rename,
    `LargeCoefficients.semanticRefutation_rename,
    `LargeCoefficients.MonotoneRealCircuit.rename]
  let new := [
    `LargeCoefficients.uniform_part,
    `LargeCoefficients.Game.extend_fixed]
  let revised := env.contains `LargeCoefficients.Game.extend_fixed
  let checks := roots ++ common ++ (if revised then new else [])
  for n in checks do
    unless env.contains n do throwError "Missing declaration {n}"
  for root in roots do
    let .ok seen := traceProofValues env root
      | throwError "Proof traversal failed for {root}"
    logInfo m!"{root}"
    for n in checks do
      if n != root && seen.contains n then logInfo m!"  {n}"

#print LargeCoefficients.Spread
#check LargeCoefficients.cutting_planes_separation
#check LargeCoefficients.circuit_separation
#print axioms LargeCoefficients.many_values
#print axioms LargeCoefficients.standard_separates
#print axioms LargeCoefficients.game_circuits
#print axioms LargeCoefficients.cutting_planes_separation
#print axioms LargeCoefficients.circuit_separation
#print axioms LargeCoefficients.exists_spread
#print axioms LargeCoefficients.spread_rows
#print axioms LargeCoefficients.pr_lowest_le
#print axioms LargeCoefficients.pr_exists_lowest_le
#print axioms LargeCoefficients.shifting_lemma
#print axioms LargeCoefficients.pr_le_of_density_le
#print axioms LargeCoefficients.pr_sparse_le
#print axioms LargeCoefficients.dense_columns
#print axioms LargeCoefficients.ex_hit
#print axioms LargeCoefficients.ex_hit_mul_hit_le
#print axioms LargeCoefficients.SpreadWishes.le_pr_grants
#print axioms LargeCoefficients.spread_lemma
#print axioms LargeCoefficients.Game.Safe.mono
#print axioms LargeCoefficients.Game.Safe.bits_le
#print axioms LargeCoefficients.Game.Reached.layer_lt
#print axioms LargeCoefficients.Game.Safe.cutOff_iff
#print axioms LargeCoefficients.Game.Safe.shift
#print axioms LargeCoefficients.Game.exists_newGaps
#print axioms LargeCoefficients.Game.exists_fresh_numbers
#print axioms LargeCoefficients.Game.NewGaps.exists_answers
#print axioms LargeCoefficients.Game.spreadWishes_answers
#print axioms LargeCoefficients.Game.Admissible.pr_not_grants_le
#print axioms LargeCoefficients.Game.extension_lemma
#print axioms LargeCoefficients.Game.Harmless.no_state
#print axioms LargeCoefficients.Game.DagStep.harmless
#print axioms LargeCoefficients.Game.forgetting
#print axioms LargeCoefficients.Game.exists_all_harmless
#print axioms LargeCoefficients.Game.hasState_of_large
#print axioms LargeCoefficients.Game.nodeOf_contains
#print axioms LargeCoefficients.Game.leaf_of_axiom
#print axioms LargeCoefficients.Game.triangleDag_of_refutation
#print axioms LargeCoefficients.Game.few_values
#print axioms LargeCoefficients.Game.long_refutation
#print axioms LargeCoefficients.Game.exists_minMaxPlusCircuit
#print axioms LargeCoefficients.Game.triangleDag_of_circuit
#print axioms LargeCoefficients.Game.large_circuit
#print axioms LargeCoefficients.Game.large_boolean_circuit
#print axioms LargeCoefficients.NumberCircuit.short_refutation
#print axioms LargeCoefficients.NumberCircuit.exhaustive_refutation
#print axioms LargeCoefficients.Game.standard_admissible
#print axioms LargeCoefficients.Game.standard_le_R
#print axioms LargeCoefficients.Game.standard_m_le
#print axioms LargeCoefficients.aboutTenthPower
#print axioms LargeCoefficients.aboutTenthPower_m
#print axioms LargeCoefficients.le_rpow
#print axioms LargeCoefficients.rpow_le_sub
#print axioms LargeCoefficients.poly_le_two_pow
#print axioms LargeCoefficients.Separates.rename
#print axioms LargeCoefficients.exists_family
#print axioms LargeCoefficients.refutation_rename
#print axioms LargeCoefficients.semanticRefutation_rename
#print axioms LargeCoefficients.MonotoneRealCircuit.rename
