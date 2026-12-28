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
        unless (`QuantumEntropy).isPrefixOf dep do continue
        seen := seen.insert dep
        todo := todo.push dep
  throw "Traversal did not reach a fixed point"

open Lean in
run_cmd do
  let env ← getEnv
  let roots := [
    `QuantumEntropy.inequality_holds,
    `QuantumEntropy.inequality_is_independent,
    `QuantumEntropy.basic_inequalities_are_incomplete,
    `QuantumEntropy.cones_differ]
  let shared := [
    `QuantumEntropy.State.basic,
    `QuantumEntropy.State.exists_restriction,
    `QuantumEntropy.State.exists_purification,
    `QuantumEntropy.exists_normalized,
    `QuantumEntropy.exists_setting,
    `QuantumEntropy.eventually_hasTypicalProjectors,
    `QuantumEntropy.IsCut.isTypical,
    `QuantumEntropy.exists_secondSample,
    `QuantumEntropy.economicalLayout,
    `QuantumEntropy.Setting.exists_threeProperties,
    `QuantumEntropy.Setting.exists_equalityTest,
    `QuantumEntropy.Ties.isEqualityTest,
    `QuantumEntropy.Setting.exists_flattened,
    `QuantumEntropy.Setting.exists_flat,
    `QuantumEntropy.HasTypicalProjectors.exists_flat,
    `QuantumEntropy.Setting.le_norm_glue,
    `QuantumEntropy.Allows.le_norm_glue,
    `QuantumEntropy.Setting.IsFlattened.agreement,
    `QuantumEntropy.Setting.IsFlattened.marginals,
    `QuantumEntropy.Setting.IsFlattened.independence,
    `QuantumEntropy.schmidt_glue_mirror,
    `QuantumEntropy.maxEntropyLE_glue_half,
    `QuantumEntropy.ThreeProperties.copies,
    `QuantumEntropy.ThreeProperties.exchange,
    `QuantumEntropy.ThreeProperties.independent,
    `QuantumEntropy.ThreeProperties.isSecondSample,
    `QuantumEntropy.IsSecondSample.div,
    `QuantumEntropy.Basic.replace,
    `QuantumEntropy.Basic.five_systems,
    `QuantumEntropy.Basic.five_systems_collected,
    `QuantumEntropy.originals_eq_image,
    `QuantumEntropy.sum_nonneg_of_pairs,
    `QuantumEntropy.basic_vamosTable,
    `QuantumEntropy.penalizedZY_vamosTable,
    `QuantumEntropy.nonneg_on_quantumCone,
    `QuantumEntropy.quantumCone_subset_basicCone,
    `QuantumEntropy.card_system,
    `QuantumEntropy.penalizedForm]
  let old := [
    `QuantumEntropy.Basic.penalty_dominates,
    `QuantumEntropy.penalty_dominates,
    `QuantumEntropy.IsSecondSample.zhangYeung,
    `QuantumEntropy.zhangYeung_of_copies]
  let new := [
    `QuantumEntropy.Basic.audit_cross,
    `QuantumEntropy.Basic.audit_rows,
    `QuantumEntropy.IsSecondSample.audit_swap,
    `QuantumEntropy.audit_copies,
    `QuantumEntropy.audit_linear]
  let revised := env.contains `QuantumEntropy.audit_linear
  let checks := shared ++ (if revised then new else old)
  for n in roots ++ checks do
    unless env.contains n do throwError "Missing declaration {n}"
  for n in (if revised then old else new) do
    if env.contains n then throwError "Unexpected declaration {n}"
  for root in roots do
    let .ok seen := traceProofValues env root
      | throwError "Proof traversal failed for {root}"
    logInfo m!"{root}"
    for n in checks do
      if seen.contains n then logInfo m!"  {n}"
