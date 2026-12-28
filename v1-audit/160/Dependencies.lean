
-- Append to the audit's PromiseUse.lean. Walk both types and proof bodies.
namespace IndependentCheck
open Lean

private partial def visit (env : Environment) (n : Name) :
    StateT NameSet (Except String) Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some info := env.find? n | throw s!"missing declaration {n}"
  for child in info.getUsedConstantsAsSet do
    visit env child

private def check (env : Environment) (root : Name) (yes no : List Name) : Except String Unit := do
  let (_, reach) ← (visit env root).run {}
  for n in yes do
    unless reach.contains n do throw s!"{root}: missing required {n}"
  for n in no do
    unless (env.find? n).isSome do throw s!"negative control not in environment: {n}"
    if reach.contains n then throw s!"{root}: depends on {n}"

open SizeDepth SizeDepth.Strict SizeDepth.Strict.Audit
run_cmd do
  let strict := [``fixed_sparse, ``ready_reduction, ``narrow_reduction, ``from_machine, ``from_table]
  let original := [``qbf_lower_bound, ``ram_lower_bound, ``AgreesWithQBF.not_mem_DTIME,
    ``AgreesWithQBF.not_decides, ``AgreesWithQBF.reduces, ``reduces_to_qbf]
  let cases := [
    (``numbered, ``sparse_first_bit_errors :: ``alternating_linear_time :: strict, original),
    (``numbered_ram, ``sparse_ram_errors :: strict, original),
    (``qbf_lower_bound, [``AgreesWithQBF.not_mem_DTIME, ``reduces_to_qbf], strict),
    (``ram_lower_bound, [``AgreesWithQBF.not_decides, ``reduces_to_qbf], strict)]
  for (root, yes, no) in cases do
    match check (← getEnv) root yes no with
    | .error msg => throwError "{msg}"
    | .ok _ => logInfo m!"{root}: {yes.length} required and {no.length} excluded dependencies verified"

end IndependentCheck
