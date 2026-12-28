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
        unless (`PartitionRank).isPrefixOf dep do continue
        seen := seen.insert dep
        todo := todo.push dep
  throw "Traversal did not reach a fixed point"

open Lean in
run_cmd do
  let env ← getEnv
  let roots := [
    `PartitionRank.main,
    `PartitionRank.main_large_field,
    `PartitionRank.biased_forms_are_short_sums,
    `PartitionRank.exponential_constant_suffices]
  let shared := [
    `PartitionRank.Map.prank_le_of_large,
    `PartitionRank.Map.exists_tensor,
    `PartitionRank.Map.IsRestriction.exists_splitting,
    `PartitionRank.Tensor.exists_splitting,
    `PartitionRank.Tensor.isRestriction_derivative,
    `PartitionRank.Tensor.sum_rank_system_le,
    `PartitionRank.sum_rank_le_of_blockTriangular,
    `PartitionRank.taylor_decomposition,
    `PartitionRank.exists_expansion,
    `PartitionRank.exists_inverse,
    `PartitionRank.Expansion.prank_main_le,
    `PartitionRank.Expansion.arank_rem_le,
    `PartitionRank.pr_zero_le_pr_derivative_zero,
    `PartitionRank.pr_zero_le_pr_leadingPart_zero,
    `PartitionRank.exists_isFamily,
    `PartitionRank.exists_isSweep,
    `PartitionRank.exists_sequential,
    `PartitionRank.IsSweep.stages,
    `PartitionRank.IsSweep.isFamily,
    `PartitionRank.IsSweep.ex_finrank_le_condEntropy,
    `PartitionRank.le_finrank_solutions,
    `PartitionRank.interpolates_aeval,
    `PartitionRank.interpolates_jetAt,
    `PartitionRank.finrank_le_mul_ex_values,
    `PartitionRank.degreeBound_le,
    `PartitionRank.sum_degreeBound_le,
    `PartitionRank.IsFamily.stages_point,
    `PartitionRank.IsFamily.entropy_jet_le,
    `PartitionRank.condEntropy_le_of_mulVec_eq_zero,
    `PartitionRank.condEntropy_le_of_determines,
    `PartitionRank.entropy_chain_tuple,
    `PartitionRank.tolerance_mul,
    `PartitionRank.prank_le_prank_curryRight,
    `PartitionRank.arank_curryRight]
  let old := [
    `PartitionRank.solutions_nearly_fill,
    `PartitionRank.IsFamily.point_lower,
    `PartitionRank.IsFamily.jet_lower,
    `PartitionRank.IsFamily.stepRank_le,
    `PartitionRank.IsFamily.shortfall_step,
    `PartitionRank.IsFamily.le_entropy_jet,
    `PartitionRank.IsFamily.entropy_point_le,
    `PartitionRank.IsFamily.excess_add_defect_le,
    `PartitionRank.Tensor.halving,
    `PartitionRank.halving,
    `PartitionRank.Map.exists_worst]
  let new := [
    `PartitionRank.audit_jet_grid,
    `PartitionRank.IsFamily.pool,
    `PartitionRank.IsFamily.audit_gap_nonneg,
    `PartitionRank.IsFamily.audit_step,
    `PartitionRank.IsFamily.audit_charge,
    `PartitionRank.Tensor.audit_sum,
    `PartitionRank.IsFamily.audit_pool,
    `PartitionRank.audit_account,
    `PartitionRank.Tensor.audit_expected,
    `PartitionRank.Tensor.audit_peel,
    `PartitionRank.audit_peel,
    `PartitionRank.Map.audit_descent]
  let extra := [
    `PartitionRank.Map.prank_le_mul_arank,
    `PartitionRank.Tensor.arank_baseChange_le,
    `PartitionRank.Tensor.prank_le_baseChange,
    `PartitionRank.Map.prank_le_two_pow_mul_arank,
    `PartitionRank.Tensor.mul_arank_baseChange_le,
    `PartitionRank.Multiplies.exponential,
    `PartitionRank.Multiplies.groups,
    `PartitionRank.Multiplies.interpolate,
    `PartitionRank.partition_rank_is_attained,
    `PartitionRank.bias_eq_expect]

  let revised := env.contains `PartitionRank.IsFamily.pool
  let checks := shared ++ (if revised then new else old) ++ extra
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
