import Apply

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
        unless (`WordEquations).isPrefixOf dep do continue
        seen := seen.insert dep
        todo := todo.push dep
  throw "Traversal did not reach a fixed point"

open Lean in
run_cmd do
  let env ← getEnv
  let roots := [
    `WordEquations.Double.from_main,
    `WordEquations.Double.via_construction,
    `WordEquations.Double.ordinary,
    `WordEquations.Double.stronger]
  let checks := [
    `WordEquations.Double.from_statement,
    `WordEquations.Double.from_construction,
    `WordEquations.Double.consequence,
    `WordEquations.Double.all_lengths,
    `WordEquations.Double.fixed,
    `WordEquations.Double.move,
    `WordEquations.Double.positions,
    `WordEquations.Double.undo,
    `WordEquations.Double.preserves,
    `WordEquations.Double.word,
    `WordEquations.Double.distinct,
    `WordEquations.Double.sameNames,
    `WordEquations.Double.strict,
    `WordEquations.Double.solution,
    `WordEquations.Double.first,
    `WordEquations.Double.exactLengths,
    `WordEquations.Double.test_regular,
    `WordEquations.Double.test_correct,
    `WordEquations.Double.test_prim,
    `WordEquations.Double.decides,
    `WordEquations.ConstrainedEquation.isSolution_pad,
    `WordEquations.ConstrainedEquation.isStrictlyRegular_pad,
    `WordEquations.ConstrainedEquation.variables_subset_pad,
    `WordEquations.WordEquation.isSolution_concat_iff,
    `WordEquations.eval_lengthForm,
    `WordEquations.substitute_renameVars,
    `WordEquations.occurrences_renameVars,
    `WordEquations.Gadget.isSolution_toEquation,
    `WordEquations.Gadget.Defines.lengths_toEquation,
    `WordEquations.Gadget.Defines.isStrictlyRegular_toEquation,
    `WordEquations.Gadget.Defines.all,
    `WordEquations.Gadget.Defines.project,
    `WordEquations.Gadget.Defines.on,
    `WordEquations.Gadget.Defines.and,
    `WordEquations.eq_sq_iff,
    `WordEquations.Bound.le_cube,
    `WordEquations.bound_of_le_sq,
    `WordEquations.product_dvd_of_four_conditions,
    `WordEquations.Arithmetic.large_square,
    `WordEquations.Arithmetic.square,
    `WordEquations.Arithmetic.product,
    `WordEquations.Arithmetic.definable,
    `WordEquations.divides_iff,
    `WordEquations.admissible_iff,
    `WordEquations.definable_product,
    `WordEquations.eval_formInMonomials,
    `WordEquations.eq_monomialValue,
    `WordEquations.defines_monomialGadget,
    `WordEquations.defines_polynomialGadget,
    `WordEquations.reduction_correct]
  for n in roots ++ checks do
    unless env.contains n do throwError "Missing declaration {n}"
  for n in [`WordEquations.regular_equations_are_undecidable, `WordEquations.computable_reduction,
            `WordEquations.exists_polynomial_of_rePred] do
    if env.contains n then throwError "Unexpected declaration {n}"
  for root in roots do
    let .ok seen := traceProofValues env root
      | throwError "Proof traversal failed for {root}"
    logInfo m!"{root}"
    for n in checks do
      if seen.contains n then logInfo m!"  {n}"

#check WordEquations.Double.from_main
#check WordEquations.Double.via_construction
#print WordEquations.Double.PolynomialRepresentation
#print WordEquations.Double.Projection

#print axioms WordEquations.Double.from_main
#print axioms WordEquations.Double.via_construction
#print axioms WordEquations.Double.ordinary
#print axioms WordEquations.Double.stronger
#print axioms WordEquations.Double.from_statement
#print axioms WordEquations.Double.from_construction
#print axioms WordEquations.Double.consequence
#print axioms WordEquations.Double.all_lengths
#print axioms WordEquations.Double.fixed
#print axioms WordEquations.Double.move
#print axioms WordEquations.Double.positions
#print axioms WordEquations.Double.undo
#print axioms WordEquations.Double.preserves
#print axioms WordEquations.Double.word
#print axioms WordEquations.Double.distinct
#print axioms WordEquations.Double.sameNames
#print axioms WordEquations.Double.strict
#print axioms WordEquations.Double.solution
#print axioms WordEquations.Double.first
#print axioms WordEquations.Double.exactLengths
#print axioms WordEquations.Double.test_regular
#print axioms WordEquations.Double.test_correct
#print axioms WordEquations.Double.test_prim
#print axioms WordEquations.Double.decides
#print axioms WordEquations.ConstrainedEquation.isSolution_pad
#print axioms WordEquations.ConstrainedEquation.isStrictlyRegular_pad
#print axioms WordEquations.ConstrainedEquation.variables_subset_pad
#print axioms WordEquations.WordEquation.isSolution_concat_iff
#print axioms WordEquations.eval_lengthForm
#print axioms WordEquations.substitute_renameVars
#print axioms WordEquations.occurrences_renameVars
#print axioms WordEquations.Gadget.isSolution_toEquation
#print axioms WordEquations.Gadget.Defines.lengths_toEquation
#print axioms WordEquations.Gadget.Defines.isStrictlyRegular_toEquation
#print axioms WordEquations.Gadget.Defines.all
#print axioms WordEquations.Gadget.Defines.project
#print axioms WordEquations.Gadget.Defines.on
#print axioms WordEquations.Gadget.Defines.and
#print axioms WordEquations.eq_sq_iff
#print axioms WordEquations.Bound.le_cube
#print axioms WordEquations.bound_of_le_sq
#print axioms WordEquations.product_dvd_of_four_conditions
#print axioms WordEquations.Arithmetic.large_square
#print axioms WordEquations.Arithmetic.square
#print axioms WordEquations.Arithmetic.product
#print axioms WordEquations.Arithmetic.definable
#print axioms WordEquations.divides_iff
#print axioms WordEquations.admissible_iff
#print axioms WordEquations.definable_product
#print axioms WordEquations.eval_formInMonomials
#print axioms WordEquations.eq_monomialValue
#print axioms WordEquations.defines_monomialGadget
#print axioms WordEquations.defines_polynomialGadget
#print axioms WordEquations.reduction_correct
