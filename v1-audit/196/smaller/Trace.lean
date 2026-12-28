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
        unless (`GroupDiameter).isPrefixOf dep do continue
        seen := seen.insert dep
        todo := todo.push dep
  throw "Traversal did not reach a fixed point"

open Lean in
run_cmd do
  let env ← getEnv
  let roots := [
    `GroupDiameter.diameter_bound,
    `GroupDiameter.cayley_diameter_bound,
    `GroupDiameter.doubling_theorem,
    `GroupDiameter.whole_group,
    `GroupDiameter.diameter_from_mixing,
    `GroupDiameter.jordan_bound,
    `GroupDiameter.diameter_if_logarithmic_threshold]
  let common := [
    `GroupDiameter.WholeGroupFrom.words,
    `GroupDiameter.WholeGroupFrom.words_of_large,
    `GroupDiameter.WholeGroupFrom.words_of_mixes,
    `GroupDiameter.WholeGroupFrom.uniform_pow,
    `GroupDiameter.IsProductOfAtMost.card,
    `GroupDiameter.IsProductOfAtMost.of_walk,
    `GroupDiameter.UniformUpToSign.near_support,
    `GroupDiameter.transitive_of_alternatingGroup_le,
    `GroupDiameter.some_walk_mixes_few_points,
    `GroupDiameter.mixes_pow_of_transitive,
    `GroupDiameter.sum_pr_sq_le_two,
    `GroupDiameter.sum_sq_afterStep_pow_le,
    `GroupDiameter.edge_sq_le,
    `GroupDiameter.sum_sq_le_of_edges,
    `GroupDiameter.threshold_order,
    `GroupDiameter.third_of_the_points,
    `GroupDiameter.exists_doublings,
    `GroupDiameter.exists_blocks,
    `GroupDiameter.Mixes.doubling,
    `GroupDiameter.collisions_mul_le_fixedTuples_sq,
    `GroupDiameter.collisions_eq_fixedTuples,
    `GroupDiameter.positiveDefinite_symmetrize,
    `GroupDiameter.transform_symmetrize,
    `GroupDiameter.holder,
    `GroupDiameter.high_level,
    `GroupDiameter.fixedTuples_eq_sum_levels,
    `GroupDiameter.PositiveDefinite.levelTrace_sq_le,
    `GroupDiameter.adding_entries,
    `GroupDiameter.fixedTuples_sq_le_ex_twistedTrace_sq,
    `GroupDiameter.twistedTrace_le_numCycles,
    `GroupDiameter.trace_sq_le_ex_twisted_sq,
    `GroupDiameter.third_to_whole_group,
    `GroupDiameter.uniformUpToSign_remainder,
    `GroupDiameter.strong_bound,
    `GroupDiameter.sum_high_levels_le,
    `GroupDiameter.sum_low_levels_le,
    `GroupDiameter.weak_bound,
    `GroupDiameter.adding_entries_repeatedly]
  let original := [
    `GroupDiameter.PositiveDefinite.choose_mul_levelTrace_le,
    `GroupDiameter.mul_choose_le_choose_sq,
    `GroupDiameter.low_level,
    `GroupDiameter.giving_entries_back,
    `GroupDiameter.PositiveDefinite.doubling]
  let added := [
    `GroupDiameter.compare_copies,
    `GroupDiameter.aggregate,
    `GroupDiameter.ReducedThreshold.entryCost_le,
    `GroupDiameter.PositiveDefinite.sharp,
    `GroupDiameter.sharp_doubling,
    `GroupDiameter.recover_doubling,
    `GroupDiameter.recover_more,
    `GroupDiameter.recover_third,
    `GroupDiameter.recover_whole,
    `GroupDiameter.recover_mixing,
    `GroupDiameter.recover_jordan,
    `GroupDiameter.eventual_directed]
  let revised := env.contains `GroupDiameter.aggregate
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

#check GroupDiameter.diameter_bound
#check GroupDiameter.cayley_diameter_bound
#check GroupDiameter.doubling_theorem
#check GroupDiameter.whole_group
#check GroupDiameter.diameter_from_mixing
#check GroupDiameter.jordan_bound
#check GroupDiameter.diameter_if_logarithmic_threshold
#print GroupDiameter.DiameterBound
#print GroupDiameter.CayleyDiameterBound
#print GroupDiameter.PastThreshold
#print GroupDiameter.DoublingTheorem
#print GroupDiameter.WholeGroup
#print GroupDiameter.LogarithmicThreshold
#print axioms GroupDiameter.diameter_bound
#print axioms GroupDiameter.cayley_diameter_bound
#print axioms GroupDiameter.doubling_theorem
#print axioms GroupDiameter.whole_group
#print axioms GroupDiameter.diameter_from_mixing
#print axioms GroupDiameter.jordan_bound
#print axioms GroupDiameter.diameter_if_logarithmic_threshold
#print axioms GroupDiameter.WholeGroupFrom.words
#print axioms GroupDiameter.WholeGroupFrom.words_of_large
#print axioms GroupDiameter.WholeGroupFrom.words_of_mixes
#print axioms GroupDiameter.WholeGroupFrom.uniform_pow
#print axioms GroupDiameter.IsProductOfAtMost.card
#print axioms GroupDiameter.IsProductOfAtMost.of_walk
#print axioms GroupDiameter.UniformUpToSign.near_support
#print axioms GroupDiameter.transitive_of_alternatingGroup_le
#print axioms GroupDiameter.some_walk_mixes_few_points
#print axioms GroupDiameter.mixes_pow_of_transitive
#print axioms GroupDiameter.sum_pr_sq_le_two
#print axioms GroupDiameter.sum_sq_afterStep_pow_le
#print axioms GroupDiameter.edge_sq_le
#print axioms GroupDiameter.sum_sq_le_of_edges
#print axioms GroupDiameter.threshold_order
#print axioms GroupDiameter.third_of_the_points
#print axioms GroupDiameter.exists_doublings
#print axioms GroupDiameter.exists_blocks
#print axioms GroupDiameter.Mixes.doubling
#print axioms GroupDiameter.collisions_mul_le_fixedTuples_sq
#print axioms GroupDiameter.collisions_eq_fixedTuples
#print axioms GroupDiameter.positiveDefinite_symmetrize
#print axioms GroupDiameter.transform_symmetrize
#print axioms GroupDiameter.holder
#print axioms GroupDiameter.high_level
#print axioms GroupDiameter.fixedTuples_eq_sum_levels
#print axioms GroupDiameter.PositiveDefinite.levelTrace_sq_le
#print axioms GroupDiameter.adding_entries
#print axioms GroupDiameter.fixedTuples_sq_le_ex_twistedTrace_sq
#print axioms GroupDiameter.twistedTrace_le_numCycles
#print axioms GroupDiameter.trace_sq_le_ex_twisted_sq
#print axioms GroupDiameter.third_to_whole_group
#print axioms GroupDiameter.uniformUpToSign_remainder
#print axioms GroupDiameter.strong_bound
#print axioms GroupDiameter.sum_high_levels_le
#print axioms GroupDiameter.sum_low_levels_le
#print axioms GroupDiameter.weak_bound
#print axioms GroupDiameter.adding_entries_repeatedly
