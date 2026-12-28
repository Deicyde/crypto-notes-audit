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
        unless (`MatrixMortality).isPrefixOf dep || dep == `Complexity.exists_undecidable_counterMachine do continue
        seen := seen.insert dep
        todo := todo.push dep
  throw "Traversal did not reach a fixed point"

open Lean in
run_cmd do
  let env ← getEnv
  let roots := [
    `MatrixMortality.specialLinearSemigroup,
    `MatrixMortality.scalar_specialLinearSemigroup,
    `MatrixMortality.SL3.translation_pattern_iff_int,
    `MatrixMortality.SL3.Endpoint.scalar,
    `MatrixMortality.SL3.Cut.endpoints,
    `MatrixMortality.SL3.sum_eq_zero_iff_carries]
  let steps := [
    `Complexity.exists_undecidable_counterMachine,
    `MatrixMortality.SL3.halts_iff_mem,
    `MatrixMortality.SL3.scalar_halts_iff_mem,
    `MatrixMortality.SL3.computable_target,
    `MatrixMortality.SL3.target_mem_iff,
    `MatrixMortality.SL3.basis_free,
    `MatrixMortality.SL3.spells_of_halts,
    `MatrixMortality.SL3.halts_of_spells,
    `MatrixMortality.SL3.scalar_spells_of_halts,
    `MatrixMortality.SL3.scalar_halts_of_spells,
    `MatrixMortality.SL3.Spells.remains,
    `MatrixMortality.SL3.halts_iff_guesses,
    `MatrixMortality.SL3.translation_pattern_iff,
    `MatrixMortality.SL3.correct_of_leaves,
    `MatrixMortality.SL3.leaves_cons,
    `MatrixMortality.SL3.leaves_of_correct,
    `MatrixMortality.SL3.not_persistent,
    `MatrixMortality.SL3.Persistent.next,
    `MatrixMortality.SL3.Carries.active,
    `MatrixMortality.SL3.Carries.passive,
    `MatrixMortality.SL3.Endpoint.original,
    `MatrixMortality.SL3.Endpoint.exactOne,
    `MatrixMortality.SL3.Endpoint.scalar,
    `MatrixMortality.SL3.Endpoint.test_iff,
    `MatrixMortality.SL3.Endpoint.coord,
    `MatrixMortality.SL3.Endpoint.recover,
    `MatrixMortality.SL3.Endpoint.excludes,
    `MatrixMortality.SL3.Endpoint.at_cons,
    `MatrixMortality.SL3.Endpoint.at_nil,
    `MatrixMortality.SL3.Cut.agreement,
    `MatrixMortality.SL3.Cut.independent,
    `MatrixMortality.SL3.Cut.residual,
    `MatrixMortality.SL3.det_ξ,
    `MatrixMortality.SL3.blocks_smul,
    `MatrixMortality.SL3.translation_blocks,
    `MatrixMortality.SL3.sum_eq_zero_iff_carries,
    `MatrixMortality.SL3.lambda_pow_smul]

  for n in roots ++ steps do
    unless env.contains n do throwError "Missing declaration {n}"
  for root in roots do
    let .ok seen := traceProofValues env root
      | throwError "Proof traversal failed for {root}"
    logInfo m!"{root}"
    for n in steps do
      if seen.contains n then logInfo m!"  {n}"

#print MatrixMortality.SpecialLinearSemigroup
#print MatrixMortality.SL3.Endpoint.test
#check MatrixMortality.SL3.Endpoint.coord
#check MatrixMortality.SL3.Endpoint.scalar
#check MatrixMortality.SL3.Cut.residual
#check MatrixMortality.SL3.Cut.agreement
#check MatrixMortality.SL3.Cut.endpoints
#check MatrixMortality.SL3.scalar_halts_iff_mem
#check MatrixMortality.scalar_specialLinearSemigroup
#print axioms MatrixMortality.specialLinearSemigroup
#print axioms MatrixMortality.scalar_specialLinearSemigroup
#print axioms MatrixMortality.SL3.translation_pattern_iff_int
#print axioms MatrixMortality.SL3.Endpoint.scalar
#print axioms MatrixMortality.SL3.Cut.endpoints
#print axioms MatrixMortality.SL3.sum_eq_zero_iff_carries
#print axioms Complexity.exists_undecidable_counterMachine
#print axioms MatrixMortality.SL3.halts_iff_mem
#print axioms MatrixMortality.SL3.scalar_halts_iff_mem
#print axioms MatrixMortality.SL3.computable_target
#print axioms MatrixMortality.SL3.target_mem_iff
#print axioms MatrixMortality.SL3.basis_free
#print axioms MatrixMortality.SL3.spells_of_halts
#print axioms MatrixMortality.SL3.halts_of_spells
#print axioms MatrixMortality.SL3.scalar_spells_of_halts
#print axioms MatrixMortality.SL3.scalar_halts_of_spells
#print axioms MatrixMortality.SL3.Spells.remains
#print axioms MatrixMortality.SL3.halts_iff_guesses
#print axioms MatrixMortality.SL3.translation_pattern_iff
#print axioms MatrixMortality.SL3.correct_of_leaves
#print axioms MatrixMortality.SL3.leaves_cons
#print axioms MatrixMortality.SL3.leaves_of_correct
#print axioms MatrixMortality.SL3.not_persistent
#print axioms MatrixMortality.SL3.Persistent.next
#print axioms MatrixMortality.SL3.Carries.active
#print axioms MatrixMortality.SL3.Carries.passive
#print axioms MatrixMortality.SL3.Endpoint.original
#print axioms MatrixMortality.SL3.Endpoint.exactOne
#print axioms MatrixMortality.SL3.Endpoint.test_iff
#print axioms MatrixMortality.SL3.Endpoint.coord
#print axioms MatrixMortality.SL3.Endpoint.recover
#print axioms MatrixMortality.SL3.Endpoint.excludes
#print axioms MatrixMortality.SL3.Endpoint.at_cons
#print axioms MatrixMortality.SL3.Endpoint.at_nil
#print axioms MatrixMortality.SL3.Cut.agreement
#print axioms MatrixMortality.SL3.Cut.independent
#print axioms MatrixMortality.SL3.Cut.residual
#print axioms MatrixMortality.SL3.det_ξ
#print axioms MatrixMortality.SL3.blocks_smul
#print axioms MatrixMortality.SL3.translation_blocks
#print axioms MatrixMortality.SL3.lambda_pow_smul
