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
        unless (`GowersFour).isPrefixOf dep do continue
        seen := seen.insert dep
        todo := todo.push dep
  throw "Traversal did not reach a fixed point"

open Lean in
run_cmd do
  let env ← getEnv
  let roots := [
    `GowersFour.rankLinearityTest,
    `GowersFour.worstCaseLinearityTest,
    `GowersFour.linearity_test_hom,
    `GowersFour.round_average,
    `GowersFour.round_pointwise,
    `GowersFour.via_rounds_hom,
    `GowersFour.Rounds.tiedMinimum,
    `GowersFour.precise_round]
  let steps := [
    `GowersFour.linearity_test_worst_case,
    `GowersFour.linearity_test,
    `GowersFour.via_rounds_worst_case,
    `GowersFour.via_rounds,
    `GowersFour.Rounds.terminate,
    `GowersFour.Rounds.noLastTie,
    `GowersFour.Rounds.cost,
    `GowersFour.Rounds.stop,
    `GowersFour.Rounds.halving,
    `GowersFour.Rounds.smaller,
    `GowersFour.Rounds.scaled,
    `GowersFour.Rounds.trajectory,
    `GowersFour.Rounds.additive,
    `GowersFour.linearOfAdd,
    `GowersFour.exists_additive,
    `GowersFour.exists_odd_part,
    `GowersFour.defect_eq,
    `GowersFour.exists_correction,
    `GowersFour.cross_nearly_empty,
    `GowersFour.exists_blocks,
    `GowersFour.exists_odd_choice,
    `GowersFour.estimate_close,
    `GowersFour.rankMod_sub_estimate,
    `GowersFour.cocycle,
    `GowersFour.exists_side,
    `GowersFour.exists_glue,
    `GowersFour.exists_recurring,
    `GowersFour.exists_popular]

  for n in roots ++ steps do
    unless env.contains n do throwError "Missing declaration {n}"
  for root in roots do
    let .ok seen := traceProofValues env root
      | throwError "Proof traversal failed for {root}"
    logInfo m!"{root}"
    for n in steps do
      if seen.contains n then logInfo m!"  {n}"

#print GowersFour.RankLinearityTest
#print GowersFour.WorstCaseLinearityTest
#print GowersFour.Rounds.Step
#check GowersFour.Rounds.stop
#check GowersFour.Rounds.terminate
#check GowersFour.Rounds.tiedMinimum
#check GowersFour.precise_round
#check GowersFour.via_rounds_hom
#print axioms GowersFour.rankLinearityTest
#print axioms GowersFour.worstCaseLinearityTest
#print axioms GowersFour.linearity_test_hom
#print axioms GowersFour.round_average
#print axioms GowersFour.round_pointwise
#print axioms GowersFour.via_rounds_hom
#print axioms GowersFour.Rounds.tiedMinimum
#print axioms GowersFour.precise_round
#print axioms GowersFour.linearity_test_worst_case
#print axioms GowersFour.linearity_test
#print axioms GowersFour.via_rounds_worst_case
#print axioms GowersFour.via_rounds
#print axioms GowersFour.Rounds.terminate
#print axioms GowersFour.Rounds.noLastTie
#print axioms GowersFour.Rounds.cost
#print axioms GowersFour.Rounds.stop
#print axioms GowersFour.Rounds.halving
#print axioms GowersFour.Rounds.smaller
#print axioms GowersFour.Rounds.scaled
#print axioms GowersFour.Rounds.trajectory
#print axioms GowersFour.Rounds.additive
#print axioms GowersFour.linearOfAdd
#print axioms GowersFour.exists_additive
#print axioms GowersFour.exists_odd_part
#print axioms GowersFour.defect_eq
#print axioms GowersFour.exists_correction
#print axioms GowersFour.cross_nearly_empty
#print axioms GowersFour.exists_blocks
#print axioms GowersFour.exists_odd_choice
#print axioms GowersFour.estimate_close
#print axioms GowersFour.rankMod_sub_estimate
#print axioms GowersFour.cocycle
#print axioms GowersFour.exists_side
#print axioms GowersFour.exists_glue
#print axioms GowersFour.exists_recurring
#print axioms GowersFour.exists_popular
