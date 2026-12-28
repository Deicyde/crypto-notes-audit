set_option exponentiation.threshold 530000 in
theorem Reads.at_reduced_order {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E}
    (cubic : G.IsRegularOfDegree 3) (large : 2 ^ 262418 ≤ Fintype.card V) :
    HasBisection G (0.1202 * Fintype.card V) :=
  Reads.improved good_rule_exists cubic large

theorem Reads.replayed : SmallBisections := Reads.original good_rule_exists
theorem Reads.replayed_simple : SmallBisectionsOfSimpleGraphs := Reads.simple good_rule_exists

end Bisection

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
        unless (`Bisection).isPrefixOf dep do continue
        seen := seen.insert dep
        todo := todo.push dep
  throw "Traversal did not reach a fixed point"

open Lean in
run_cmd do
  let env ← getEnv
  let roots := [
    `Bisection.small_bisections,
    `Bisection.small_bisections_of_simple_graphs,
    `Bisection.Reads.at_reduced_order,
    `Bisection.Reads.replayed,
    `Bisection.Reads.replayed_simple]
  let checks := [
    `Bisection.good_rule_exists,
    `Bisection.isGoodRule_minSumRule,
    `Bisection.isLocalRule_minSumRule,
    `Bisection.ideal_le_minSumRule,
    `Bisection.cutProbability_eq,
    `Bisection.bias_le,
    `Bisection.Certificate.one_end,
    `Bisection.Certificate.both_ends,
    `Bisection.Certificate.probability_of_lastStep,
    `Bisection.Certificate.reaches_finalState,
    `Bisection.Certificate.reaches_corner,
    `Bisection.Certificate.reaches_round,
    `Bisection.Certificate.reaches_zero,
    `Bisection.Certificate.Reaches.next,
    `Bisection.Certificate.Reaches.segment,
    `Bisection.Certificate.Reaches.lastStep_le,
    `Bisection.Certificate.red_rounds,
    `Bisection.Certificate.blue_rounds,
    `Bisection.Certificate.red_corners,
    `Bisection.Certificate.red_middles,
    `Bisection.Certificate.blue_corners,
    `Bisection.Certificate.blue_middles,
    `Bisection.Certificate.redLast_eq,
    `Bisection.Certificate.blueLast_eq,
    `Bisection.Certificate.one_red,
    `Bisection.Certificate.one_blue,
    `Bisection.Certificate.both_red,
    `Bisection.Certificate.both_blue,
    `Bisection.transfer,
    `Bisection.exists_cover,
    `Bisection.exists_ports,
    `Bisection.Cover.exists_step,
    `Bisection.Cover.exists_deck,
    `Bisection.Cover.image_ball,
    `Bisection.IsLocalRule.lifts_agree,
    `Bisection.same_everywhere,
    `Bisection.trade_comp,
    `Bisection.dependsOn_trade,
    `Bisection.uniforms_trade,
    `Bisection.uniforms_trade_diff_le,
    `Bisection.lintegral_settle_diff_le,
    `Bisection.exists_law,
    `Bisection.exists_ball,
    `Bisection.three_mul_card_vertices,
    `Bisection.rebalancing,
    `Bisection.GoodRuleExists.smallBisections,
    `Bisection.IsLocalRule.hasBisection,
    `Bisection.bisection_from_rule,
    `Bisection.ex_imbalance_le,
    `Bisection.variance_reds_le,
    `Bisection.Reads.improved,
    `Bisection.Reads.budget,
    `Bisection.Reads.bisection,
    `Bisection.Reads.deviation,
    `Bisection.Reads.count_variance,
    `Bisection.Reads.read_bound,
    `Bisection.Reads.table_law,
    `Bisection.Reads.signs,
    `Bisection.Reads.split_sq,
    `Bisection.SmallBisections.simpleGraphs,
    `Bisection.exists_multigraph,
    `Bisection.Reads.original,
    `Bisection.Reads.simple,
    `Bisection.indepFun_of_dependsOn]

  for n in roots ++ checks do
    unless env.contains n do throwError "Missing declaration {n}"
  for root in roots do
    let .ok seen := traceProofValues env root
      | throwError "Proof traversal failed for {root}"
    logInfo m!"{root}"
    for n in checks do
      if seen.contains n then logInfo m!"  {n}"

#print axioms Bisection.small_bisections
#print axioms Bisection.small_bisections_of_simple_graphs
#print axioms Bisection.Reads.at_reduced_order
#print axioms Bisection.Reads.replayed
#print axioms Bisection.Reads.replayed_simple
#print axioms Bisection.good_rule_exists
#print axioms Bisection.isGoodRule_minSumRule
#print axioms Bisection.isLocalRule_minSumRule
#print axioms Bisection.ideal_le_minSumRule
#print axioms Bisection.cutProbability_eq
#print axioms Bisection.bias_le
#print axioms Bisection.Certificate.one_end
#print axioms Bisection.Certificate.both_ends
#print axioms Bisection.Certificate.probability_of_lastStep
#print axioms Bisection.Certificate.reaches_finalState
#print axioms Bisection.Certificate.reaches_corner
#print axioms Bisection.Certificate.reaches_round
#print axioms Bisection.Certificate.reaches_zero
#print axioms Bisection.Certificate.Reaches.next
#print axioms Bisection.Certificate.Reaches.segment
#print axioms Bisection.Certificate.Reaches.lastStep_le
#print axioms Bisection.Certificate.red_rounds
#print axioms Bisection.Certificate.blue_rounds
#print axioms Bisection.Certificate.red_corners
#print axioms Bisection.Certificate.red_middles
#print axioms Bisection.Certificate.blue_corners
#print axioms Bisection.Certificate.blue_middles
#print axioms Bisection.Certificate.redLast_eq
#print axioms Bisection.Certificate.blueLast_eq
#print axioms Bisection.Certificate.one_red
#print axioms Bisection.Certificate.one_blue
#print axioms Bisection.Certificate.both_red
#print axioms Bisection.Certificate.both_blue
#print axioms Bisection.transfer
#print axioms Bisection.exists_cover
#print axioms Bisection.exists_ports
#print axioms Bisection.Cover.exists_step
#print axioms Bisection.Cover.exists_deck
#print axioms Bisection.Cover.image_ball
#print axioms Bisection.IsLocalRule.lifts_agree
#print axioms Bisection.same_everywhere
#print axioms Bisection.trade_comp
#print axioms Bisection.dependsOn_trade
#print axioms Bisection.uniforms_trade
#print axioms Bisection.uniforms_trade_diff_le
#print axioms Bisection.lintegral_settle_diff_le
#print axioms Bisection.exists_law
#print axioms Bisection.exists_ball
#print axioms Bisection.three_mul_card_vertices
#print axioms Bisection.rebalancing
#print axioms Bisection.GoodRuleExists.smallBisections
#print axioms Bisection.IsLocalRule.hasBisection
#print axioms Bisection.bisection_from_rule
#print axioms Bisection.ex_imbalance_le
#print axioms Bisection.variance_reds_le
#print axioms Bisection.Reads.improved
#print axioms Bisection.Reads.budget
#print axioms Bisection.Reads.bisection
#print axioms Bisection.Reads.deviation
#print axioms Bisection.Reads.count_variance
#print axioms Bisection.Reads.read_bound
#print axioms Bisection.Reads.table_law
#print axioms Bisection.Reads.signs
#print axioms Bisection.Reads.split_sq
#print axioms Bisection.SmallBisections.simpleGraphs
#print axioms Bisection.exists_multigraph
#print axioms Bisection.Reads.original
#print axioms Bisection.Reads.simple
#print axioms Bisection.indepFun_of_dependsOn
