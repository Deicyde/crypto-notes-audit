open Lean in
run_cmd do
  let env ← getEnv
  for n in [`Froberg.best, `Froberg.exists_close_to_best, `Froberg.comparison,
            `Froberg.ratios_never_drop, `Froberg.truncation_le_of_averaging, `Froberg.skipVar,
            `Froberg.SquareZeroTuple.skip, `Froberg.SquareZeroTuple.eventually_seriesModulo_mix_le,
            `Froberg.SquareZeroTuple.exists_add_variable] do
    if env.contains n then throwError "Unexpected declaration {n}"
    logInfo m!"Absent: {n}"

#check Froberg.SquareZeroTuple.all_sections
#check Froberg.finite_comparison
#check Froberg.boolean_bound
#print axioms Froberg.boolean_bound
