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
        unless (`OrDegree).isPrefixOf dep do continue
        seen := seen.insert dep
        todo := todo.push dep
  throw "Traversal did not reach a fixed point"

open Lean in
run_cmd do
  let env ← getEnv
  let roots := [
    `OrDegree.lower_bound,
    `OrDegree.lower_bound_for_any_distribution,
    `OrDegree.logarithmic,
    `OrDegree.tight_at_every_error,
    `OrDegree.least_degree_of_any_function,
    `OrDegree.one_polynomial_at_many_scales]
  let common := [
    `OrDegree.pdeg_le_iff_exists_pmf,
    `OrDegree.pdeg_le_of_measure,
    `OrDegree.le_pdeg_OR,
    `OrDegree.logb_le_pdeg_OR,
    `OrDegree.exists_κ,
    `OrDegree.variables_last,
    `OrDegree.le_pdeg_of_one_scale,
    `OrDegree.lt_pdeg_of_many_scales,
    `OrDegree.pr_scaleMixture_origin_le,
    `OrDegree.exists_small_support,
    `OrDegree.pr_isGood_ge,
    `OrDegree.card_not_good_le,
    `OrDegree.bestScore_succ,
    `OrDegree.IsGood.le_μ_support,
    `OrDegree.admissible_of_best,
    `OrDegree.degree_deriv_of_mem_candidates,
    `OrDegree.Multilinear.degree_deriv,
    `OrDegree.derivUnion_subset_cylinder,
    `OrDegree.derivUnion_subset_support,
    `OrDegree.ex_totalLoss_le,
    `OrDegree.ex_loss_le,
    `OrDegree.ex_lifetime_le,
    `OrDegree.ex_log_maxGrowth_le,
    `OrDegree.card_admissibleUnions_le,
    `OrDegree.mem_admissibleUnions,
    `OrDegree.IsSupport.biUnion,
    `OrDegree.ex_μ_support_atRound,
    `OrDegree.pr_le_lifetime]
  let original := [
    `OrDegree.mul_exp_le_ex,
    `OrDegree.le_pr_scaleMixture]
  let added := [
    `OrDegree.paper_scales,
    `OrDegree.conditional_tangent,
    `OrDegree.average_true,
    `OrDegree.true_budget,
    `OrDegree.interior_mass,
    `OrDegree.geometric_sum,
    `OrDegree.finite_transfer,
    `OrDegree.Printed.toTest,
    `OrDegree.DerivativeTest.toPrinted,
    `OrDegree.shift_up]
  let further := [
    `OrDegree.guess_conditions,
    `OrDegree.derivative_criterion,
    `OrDegree.true_loss,
    `OrDegree.no_loss_later]
  let revised := env.contains `OrDegree.paper_scales
  if revised then
    for n in original do
      if env.contains n then throwError "Unexpected declaration {n}"
  let checks := roots ++ common ++ (if revised then added ++ further else original)
  for n in checks do
    unless env.contains n do throwError "Missing declaration {n}"
  for root in roots ++ (if revised then further else []) do
    let .ok seen := traceProofValues env root
      | throwError "Proof traversal failed for {root}"
    logInfo m!"{root}"
    for n in checks do
      if n != root && seen.contains n then logInfo m!"  {n}"

#check OrDegree.lower_bound
#check OrDegree.lower_bound_for_any_distribution
#check OrDegree.logarithmic
#check OrDegree.tight_at_every_error
#check OrDegree.least_degree_of_any_function
#check OrDegree.one_polynomial_at_many_scales
#print OrDegree.LowerBound
#print OrDegree.LowerBoundForAnyDistribution
#print OrDegree.Logarithmic
#print OrDegree.TightAtEveryError
#print OrDegree.LeastDegreeOfAnyFunction
#print OrDegree.OnePolynomialAtManyScales
#print OrDegree.scaleMixture
#print OrDegree.candidates
#print OrDegree.derivUnion
#print OrDegree.admissibleUnions
#print axioms OrDegree.lower_bound
#print axioms OrDegree.lower_bound_for_any_distribution
#print axioms OrDegree.logarithmic
#print axioms OrDegree.tight_at_every_error
#print axioms OrDegree.least_degree_of_any_function
#print axioms OrDegree.one_polynomial_at_many_scales
#print axioms OrDegree.pdeg_le_iff_exists_pmf
#print axioms OrDegree.pdeg_le_of_measure
#print axioms OrDegree.le_pdeg_OR
#print axioms OrDegree.logb_le_pdeg_OR
#print axioms OrDegree.exists_κ
#print axioms OrDegree.variables_last
#print axioms OrDegree.le_pdeg_of_one_scale
#print axioms OrDegree.lt_pdeg_of_many_scales
#print axioms OrDegree.pr_scaleMixture_origin_le
#print axioms OrDegree.exists_small_support
#print axioms OrDegree.pr_isGood_ge
#print axioms OrDegree.card_not_good_le
#print axioms OrDegree.bestScore_succ
#print axioms OrDegree.IsGood.le_μ_support
#print axioms OrDegree.admissible_of_best
#print axioms OrDegree.degree_deriv_of_mem_candidates
#print axioms OrDegree.Multilinear.degree_deriv
#print axioms OrDegree.derivUnion_subset_cylinder
#print axioms OrDegree.derivUnion_subset_support
#print axioms OrDegree.ex_totalLoss_le
#print axioms OrDegree.ex_loss_le
#print axioms OrDegree.ex_lifetime_le
#print axioms OrDegree.ex_log_maxGrowth_le
#print axioms OrDegree.card_admissibleUnions_le
#print axioms OrDegree.mem_admissibleUnions
#print axioms OrDegree.IsSupport.biUnion
#print axioms OrDegree.ex_μ_support_atRound
#print axioms OrDegree.pr_le_lifetime
