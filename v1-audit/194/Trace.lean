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
        unless (`RelationGap).isPrefixOf dep do continue
        seen := seen.insert dep
        todo := todo.push dep
  throw "Traversal did not reach a fixed point"

open Lean in
run_cmd do
  let env ← getEnv
  let roots := [
    `RelationGap.gap_of_one,
    `RelationGap.deficiency_zero,
    `RelationGap.circular_proof,
    `RelationGap.not_independent_of_presents_G]
  let common := [
    `RelationGap.least_module_generators,
    `RelationGap.four_generate,
    `RelationGap.fifth_relator_mem,
    `RelationGap.FourRelations.circle,
    `RelationGap.card_generators_le,
    `RelationGap.independent_of_few_relators,
    `RelationGap.cochain_eq_zero,
    `RelationGap.howie_for_presentations,
    `RelationGap.Tower.exists_faces,
    `RelationGap.Tower.exists_top,
    `RelationGap.Tower.IsLevel.isPerfect,
    `RelationGap.Tower.IsLevel.hom_eq_one,
    `RelationGap.Tower.IsLevel.unroll,
    `RelationGap.Tower.IsLevel.trim,
    `RelationGap.Tower.image_fg,
    `RelationGap.Tower.isLevel_bottom,
    `RelationGap.Tape.exists_action,
    `RelationGap.Tape.exists_le_rightOf,
    `RelationGap.Tape.exists_reach,
    `RelationGap.Tape.multiplier_congr,
    `RelationGap.G.exists_hom]
  let original := [
    `RelationGap.G.eq_bot_of_perfect,
    `RelationGap.G.orderOf_a,
    `RelationGap.G.isFreeGroup,
    `RelationGap.Tape.isFreeGroup_of_fixes,
    `RelationGap.Tape.peel,
    `RelationGap.Tape.smul_eq_of_perfect]
  let added := [
    `RelationGap.three_steps,
    `RelationGap.Tape.layer_add,
    `RelationGap.Tape.advance,
    `RelationGap.Tape.advance_many,
    `RelationGap.Tape.cutoff,
    `RelationGap.Tape.a_outside,
    `RelationGap.Tape.exclude,
    `RelationGap.Tape.quaternion,
    `RelationGap.Tape.gain,
    `RelationGap.Tape.survives,
    `RelationGap.Tape.clear_first,
    `RelationGap.Tape.shifted_fails,
    `RelationGap.Tape.segment_exact,
    `RelationGap.Tape.suffix_bound,
    `RelationGap.direct_order,
    `RelationGap.obstruction_from_tower]
  let revised := env.contains `RelationGap.Tape.exclude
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

#print RelationGap.GapOfOne
#print RelationGap.DeficiencyZero
#print RelationGap.CircularProof
#print RelationGap.HowiesTower
#print RelationGap.Obstruction
#check RelationGap.gap_of_one
#check RelationGap.deficiency_zero
#check RelationGap.circular_proof
#check RelationGap.not_independent_of_presents_G
#print axioms RelationGap.gap_of_one
#print axioms RelationGap.deficiency_zero
#print axioms RelationGap.circular_proof
#print axioms RelationGap.not_independent_of_presents_G
#print axioms RelationGap.least_module_generators
#print axioms RelationGap.four_generate
#print axioms RelationGap.fifth_relator_mem
#print axioms RelationGap.FourRelations.circle
#print axioms RelationGap.card_generators_le
#print axioms RelationGap.independent_of_few_relators
#print axioms RelationGap.cochain_eq_zero
#print axioms RelationGap.howie_for_presentations
#print axioms RelationGap.Tower.exists_faces
#print axioms RelationGap.Tower.exists_top
#print axioms RelationGap.Tower.IsLevel.isPerfect
#print axioms RelationGap.Tower.IsLevel.hom_eq_one
#print axioms RelationGap.Tower.IsLevel.unroll
#print axioms RelationGap.Tower.IsLevel.trim
#print axioms RelationGap.Tower.image_fg
#print axioms RelationGap.Tower.isLevel_bottom
#print axioms RelationGap.Tape.exists_action
#print axioms RelationGap.Tape.exists_le_rightOf
#print axioms RelationGap.Tape.exists_reach
#print axioms RelationGap.Tape.multiplier_congr
#print axioms RelationGap.G.exists_hom
