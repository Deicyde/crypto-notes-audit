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
        unless (`Froberg).isPrefixOf dep do continue
        seen := seen.insert dep
        todo := todo.push dep
  throw "Traversal did not reach a fixed point"

open Lean in
run_cmd do
  let env ← getEnv
  let roots := [
    `Froberg.boolean_bound,
    `Froberg.SquareZeroTuple.truncation_le_series,
    `Froberg.SquareZeroTuple.exists_roundTrip,
    `Froberg.SquareZeroTuple.exists_stepUp,
    `Froberg.SquareZeroTuple.exists_stepDown]
  let common := [
    `Froberg.ModSquares.exists_isSpanningHom,
    `Froberg.IsSpanningHom.hilbertSeries_le,
    `Froberg.IsSpanningHom.normalizedSeries_le,
    `Froberg.CommutingTuple.series_ofForms,
    `Froberg.SquareZeroTuple.ofForms,
    `Froberg.ModSquares.mul_self_eq_zero,
    `Froberg.SquareZeroTuple.exists_add_variable,
    `Froberg.SquareZeroTuple.eventually_seriesModulo_mix_le,
    `Froberg.normalizedSeries_skipVar_le,
    `Froberg.coeff_le_withVar,
    `Froberg.SquareZeroTuple.exists_add_matrix,
    `Froberg.IsCoprimeFamily.exists_isExpansion,
    `Froberg.IsExpansion.isAlternating,
    `Froberg.IsExpansion.dimModulo_le,
    `Froberg.IsCoprimeFamily.isAlternating_of_curve,
    `Froberg.IsCoprimeFamily.exists_expansion,
    `Froberg.neighbours_mul_self,
    `Froberg.cokerDim_neighbours_le,
    `Froberg.tmul_twice_mem,
    `Froberg.IsModuleModSquares.dropVariable,
    `Froberg.IsModuleModSquares.derived_isSplit,
    `Froberg.IsModuleModSquares.exists_matrices,
    `Froberg.roundTrip_booleanSeries,
    `Froberg.roundTrip_isAveraging,
    `Froberg.stepDown_booleanSeries,
    `Froberg.stepUp_booleanSeries,
    `Froberg.SquareZeroTuple.exists_le_both,
    `Froberg.CommutingTuple.exists_mix_le,
    `Froberg.eventually_pencil_le,
    `Froberg.eventually_cokerDim_le,
    `Froberg.truncation_le_of_averaging,
    `Froberg.exists_close_to_best,
    `Froberg.comparison,
    `Froberg.ratios_never_drop,
    `Froberg.IsAveraging.lt]
  let new := [
    `Froberg.addPoint_mem,
    `Froberg.takeSection_spans,
    `Froberg.lift_mono,
    `Froberg.section_coefficients,
    `Froberg.SquareZeroTuple.all_sections,
    `Froberg.finite_moves,
    `Froberg.finite_error,
    `Froberg.finite_comparison]
  let revised := env.contains `Froberg.finite_comparison
  let checks := roots ++ common ++ (if revised then new else [])
  for n in checks do
    unless env.contains n do throwError "Missing declaration {n}"
  for root in roots do
    let .ok seen := traceProofValues env root
      | throwError "Proof traversal failed for {root}"
    logInfo m!"{root}"
    for n in checks do
      if n != root && seen.contains n then logInfo m!"  {n}"

#print Froberg.BooleanBound
#check Froberg.boolean_bound
#check Froberg.SquareZeroTuple.truncation_le_series
#print axioms Froberg.boolean_bound
#print axioms Froberg.SquareZeroTuple.truncation_le_series
#print axioms Froberg.SquareZeroTuple.exists_roundTrip
#print axioms Froberg.SquareZeroTuple.exists_stepUp
#print axioms Froberg.SquareZeroTuple.exists_stepDown
#print axioms Froberg.ModSquares.exists_isSpanningHom
#print axioms Froberg.IsSpanningHom.hilbertSeries_le
#print axioms Froberg.IsSpanningHom.normalizedSeries_le
#print axioms Froberg.CommutingTuple.series_ofForms
#print axioms Froberg.SquareZeroTuple.ofForms
#print axioms Froberg.ModSquares.mul_self_eq_zero
#print axioms Froberg.SquareZeroTuple.exists_add_variable
#print axioms Froberg.SquareZeroTuple.eventually_seriesModulo_mix_le
#print axioms Froberg.normalizedSeries_skipVar_le
#print axioms Froberg.coeff_le_withVar
#print axioms Froberg.SquareZeroTuple.exists_add_matrix
#print axioms Froberg.IsCoprimeFamily.exists_isExpansion
#print axioms Froberg.IsExpansion.isAlternating
#print axioms Froberg.IsExpansion.dimModulo_le
#print axioms Froberg.IsCoprimeFamily.isAlternating_of_curve
#print axioms Froberg.IsCoprimeFamily.exists_expansion
#print axioms Froberg.neighbours_mul_self
#print axioms Froberg.cokerDim_neighbours_le
#print axioms Froberg.tmul_twice_mem
#print axioms Froberg.IsModuleModSquares.dropVariable
#print axioms Froberg.IsModuleModSquares.derived_isSplit
#print axioms Froberg.IsModuleModSquares.exists_matrices
#print axioms Froberg.roundTrip_booleanSeries
#print axioms Froberg.roundTrip_isAveraging
#print axioms Froberg.stepDown_booleanSeries
#print axioms Froberg.stepUp_booleanSeries
#print axioms Froberg.SquareZeroTuple.exists_le_both
#print axioms Froberg.CommutingTuple.exists_mix_le
#print axioms Froberg.eventually_pencil_le
#print axioms Froberg.eventually_cokerDim_le
#print axioms Froberg.truncation_le_of_averaging
#print axioms Froberg.exists_close_to_best
#print axioms Froberg.comparison
#print axioms Froberg.ratios_never_drop
#print axioms Froberg.IsAveraging.lt
