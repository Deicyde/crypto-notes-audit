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
        unless (`SizeDepth).isPrefixOf dep do continue
        seen := seen.insert dep
        todo := todo.push dep
  throw "Traversal did not reach a fixed point"

open Lean in
run_cmd do
  let env ← getEnv
  let roots := [
    `SizeDepth.LegalCalls.fixed_exponent,
    `SizeDepth.LegalCalls.lower_bound,
    `SizeDepth.LegalCalls.Generator.representative,
    `SizeDepth.LegalCalls.strict_single,
    `SizeDepth.LegalCalls.different]
  let steps := [
    `SizeDepth.ram_speedup,
    `SizeDepth.RAM.IsUniform.definable_job,
    `SizeDepth.RAM.Job.bigO_size,
    `SizeDepth.inTime_toUnary,
    `SizeDepth.Definable.mem_ATIME,
    `SizeDepth.ram_lower_bound,
    `SizeDepth.AgreesWithQBF.not_decides,
    `SizeDepth.atime_of_reduction,
    `SizeDepth.quick_of_reduction,
    `SizeDepth.RAM.IsUniform.quick_after,
    `SizeDepth.RAM.IsUniform.definable,
    `SizeDepth.RAM.IsUniform.checkableMaps,
    `SizeDepth.RAM.CheckableMaps.isShallow,
    `SizeDepth.RAM.checkable_initialMemory,
    `SizeDepth.RAM.leading_bits,
    `SizeDepth.InPolySpace.definable,
    `SizeDepth.LegalCalls.ceil_fit,
    `SizeDepth.LegalCalls.clean_ptime,
    `SizeDepth.LegalCalls.admissible_clean,
    `SizeDepth.LegalCalls.answers_extend,
    `SizeDepth.LegalCalls.extend_run,
    `SizeDepth.LegalCalls.Implements.five,
    `SizeDepth.LegalCalls.Implements.uniform,
    `SizeDepth.LegalCalls.Call.agree,
    `SizeDepth.LegalCalls.same_run,
    `SizeDepth.LegalCalls.one_processor,
    `SizeDepth.LegalCalls.transport,
    `SizeDepth.LegalCalls.generator_iff,
    `SizeDepth.LegalCalls.null_code,
    `SizeDepth.LegalCalls.emits,
    `SizeDepth.LegalCalls.const_call,
    `SizeDepth.LegalCalls.actual]
  for n in [`SizeDepth.LegalCalls.OnLegal,`SizeDepth.LegalCalls.totalize,`SizeDepth.LegalCalls.no_stable_legal] do
    if env.contains n then throwError "Unexpected prior generator result {n}"
  for n in roots ++ steps do
    unless env.contains n do throwError "Missing declaration {n}"
  for root in roots do
    let .ok seen := traceProofValues env root
      | throwError "Proof traversal failed for {root}"
    logInfo m!"{root}"
    for n in steps do
      if seen.contains n then logInfo m!"  {n}"

#print SizeDepth.RAMSpeedup
#print SizeDepth.RAMLowerBound
#print SizeDepth.RAM.IsUniform
#print SizeDepth.RAM.Decides
#print SizeDepth.LegalCalls.Call
#print SizeDepth.LegalCalls.Implements
#print SizeDepth.LegalCalls.Generator
#check SizeDepth.LegalCalls.fixed_exponent
#check SizeDepth.LegalCalls.lower_bound
#check SizeDepth.LegalCalls.Generator.representative
#check SizeDepth.LegalCalls.strict_single
#check SizeDepth.LegalCalls.different
#print axioms SizeDepth.LegalCalls.fixed_exponent
#print axioms SizeDepth.LegalCalls.lower_bound
#print axioms SizeDepth.LegalCalls.Generator.representative
#print axioms SizeDepth.LegalCalls.strict_single
#print axioms SizeDepth.LegalCalls.different
#print axioms SizeDepth.ram_speedup
#print axioms SizeDepth.RAM.IsUniform.definable_job
#print axioms SizeDepth.RAM.Job.bigO_size
#print axioms SizeDepth.inTime_toUnary
#print axioms SizeDepth.Definable.mem_ATIME
#print axioms SizeDepth.ram_lower_bound
#print axioms SizeDepth.AgreesWithQBF.not_decides
#print axioms SizeDepth.atime_of_reduction
#print axioms SizeDepth.quick_of_reduction
#print axioms SizeDepth.RAM.IsUniform.quick_after
#print axioms SizeDepth.RAM.IsUniform.definable
#print axioms SizeDepth.RAM.IsUniform.checkableMaps
#print axioms SizeDepth.RAM.CheckableMaps.isShallow
#print axioms SizeDepth.RAM.checkable_initialMemory
#print axioms SizeDepth.RAM.leading_bits
#print axioms SizeDepth.InPolySpace.definable
#print axioms SizeDepth.LegalCalls.ceil_fit
#print axioms SizeDepth.LegalCalls.clean_ptime
#print axioms SizeDepth.LegalCalls.admissible_clean
#print axioms SizeDepth.LegalCalls.answers_extend
#print axioms SizeDepth.LegalCalls.extend_run
#print axioms SizeDepth.LegalCalls.Implements.five
#print axioms SizeDepth.LegalCalls.Implements.uniform
#print axioms SizeDepth.LegalCalls.Call.agree
#print axioms SizeDepth.LegalCalls.same_run
#print axioms SizeDepth.LegalCalls.one_processor
#print axioms SizeDepth.LegalCalls.transport
#print axioms SizeDepth.LegalCalls.generator_iff
#print axioms SizeDepth.LegalCalls.null_code
#print axioms SizeDepth.LegalCalls.emits
#print axioms SizeDepth.LegalCalls.const_call
#print axioms SizeDepth.LegalCalls.actual
