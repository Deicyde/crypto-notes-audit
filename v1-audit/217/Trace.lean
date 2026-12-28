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
        unless (`HypercubeSlicing).isPrefixOf dep do continue
        seen := seen.insert dep
        todo := todo.push dep
  throw "Traversal did not reach a fixed point"

open Lean in
run_cmd do
  let env ← getEnv
  let roots := [
    `HypercubeSlicing.vertex_on_few_sliced_edges,
    `HypercubeSlicing.many_hyperplanes_needed,
    `HypercubeSlicing.vertex_on_few_affinely_sliced_edges,
    `HypercubeSlicing.many_affine_hyperplanes_needed,
    `HypercubeSlicing.every_bit_feeds_many_gates,
    `HypercubeSlicing.parity_needs_many_gates_and_wires,
    `HypercubeSlicing.admissible_exponents_find_vertex,
    `HypercubeSlicing.admissible_exponents_are_large]
  let common := [
    `HypercubeSlicing.admissible_exponents_exist,
    `HypercubeSlicing.admissible_coinTosses,
    `HypercubeSlicing.expectedDegree_coinTosses_le,
    `HypercubeSlicing.exists_vertex_of_missesVertices,
    `HypercubeSlicing.Hyperplane.exists_off_vertices,
    `HypercubeSlicing.sum_pr_sliced_le,
    `HypercubeSlicing.pr_sliced_le,
    `HypercubeSlicing.sum_Inf_le,
    `HypercubeSlicing.degreeLE_P,
    `HypercubeSlicing.P_eq_mul_quotient,
    `HypercubeSlicing.eq_of_sub_e_eq,
    `HypercubeSlicing.exists_prefers,
    `HypercubeSlicing.eq_of_same_partner,
    `HypercubeSlicing.no_collision,
    `HypercubeSlicing.normSq_midpoint,
    `HypercubeSlicing.exists_isEquationOf,
    `HypercubeSlicing.slices_iff_sOppSide,
    `HypercubeSlicing.slicesEveryEdge_iff,
    `HypercubeSlicing.exists_square,
    `HypercubeSlicing.exists_constant_edge,
    `HypercubeSlicing.IsThreshold.diagonals,
    `HypercubeSlicing.every_bit_is_wired_to_many_gates,
    `HypercubeSlicing.exists_wire_of_dependsOnBit,
    `HypercubeSlicing.topLayer_firstLayer,
    `HypercubeSlicing.le_sum_pr_large_exponent,
    `HypercubeSlicing.sum_pr_onlyZeroAt_le,
    `HypercubeSlicing.pr_small_exponent_le,
    `HypercubeSlicing.pr_le_of_partners,
    `HypercubeSlicing.pr_changesSign_le]
  let original := [
    `HypercubeSlicing.quotient_reveals,
    `HypercubeSlicing.quotient_keeps_weight,
    `HypercubeSlicing.pr_hidden_le,
    `HypercubeSlicing.pr_sliced_of_large_spread_le,
    `HypercubeSlicing.le_Inf_of_thin_slab,
    `HypercubeSlicing.le_Inf_quotient,
    `HypercubeSlicing.pr_smallSpread_le]
  let added := [
    `HypercubeSlicing.cut_energy,
    `HypercubeSlicing.slab_energy,
    `HypercubeSlicing.endpoint_energy,
    `HypercubeSlicing.lower_cost,
    `HypercubeSlicing.combine_energy,
    `HypercubeSlicing.draw_energy,
    `HypercubeSlicing.charge_edges]
  let revised := env.contains `HypercubeSlicing.cut_energy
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

#check HypercubeSlicing.vertex_on_few_sliced_edges
#check HypercubeSlicing.many_hyperplanes_needed
#check HypercubeSlicing.vertex_on_few_affinely_sliced_edges
#check HypercubeSlicing.many_affine_hyperplanes_needed
#check HypercubeSlicing.every_bit_feeds_many_gates
#check HypercubeSlicing.parity_needs_many_gates_and_wires
#check HypercubeSlicing.admissible_exponents_find_vertex
#check HypercubeSlicing.admissible_exponents_are_large
#check HypercubeSlicing.pr_sliced_le
#check HypercubeSlicing.sum_pr_sliced_le
#print axioms HypercubeSlicing.vertex_on_few_sliced_edges
#print axioms HypercubeSlicing.many_hyperplanes_needed
#print axioms HypercubeSlicing.vertex_on_few_affinely_sliced_edges
#print axioms HypercubeSlicing.many_affine_hyperplanes_needed
#print axioms HypercubeSlicing.every_bit_feeds_many_gates
#print axioms HypercubeSlicing.parity_needs_many_gates_and_wires
#print axioms HypercubeSlicing.admissible_exponents_find_vertex
#print axioms HypercubeSlicing.admissible_exponents_are_large
#print axioms HypercubeSlicing.admissible_exponents_exist
#print axioms HypercubeSlicing.admissible_coinTosses
#print axioms HypercubeSlicing.expectedDegree_coinTosses_le
#print axioms HypercubeSlicing.exists_vertex_of_missesVertices
#print axioms HypercubeSlicing.Hyperplane.exists_off_vertices
#print axioms HypercubeSlicing.sum_pr_sliced_le
#print axioms HypercubeSlicing.pr_sliced_le
#print axioms HypercubeSlicing.sum_Inf_le
#print axioms HypercubeSlicing.degreeLE_P
#print axioms HypercubeSlicing.P_eq_mul_quotient
#print axioms HypercubeSlicing.eq_of_sub_e_eq
#print axioms HypercubeSlicing.exists_prefers
#print axioms HypercubeSlicing.eq_of_same_partner
#print axioms HypercubeSlicing.no_collision
#print axioms HypercubeSlicing.normSq_midpoint
#print axioms HypercubeSlicing.exists_isEquationOf
#print axioms HypercubeSlicing.slices_iff_sOppSide
#print axioms HypercubeSlicing.slicesEveryEdge_iff
#print axioms HypercubeSlicing.exists_square
#print axioms HypercubeSlicing.exists_constant_edge
#print axioms HypercubeSlicing.IsThreshold.diagonals
#print axioms HypercubeSlicing.every_bit_is_wired_to_many_gates
#print axioms HypercubeSlicing.exists_wire_of_dependsOnBit
#print axioms HypercubeSlicing.topLayer_firstLayer
#print axioms HypercubeSlicing.le_sum_pr_large_exponent
#print axioms HypercubeSlicing.sum_pr_onlyZeroAt_le
#print axioms HypercubeSlicing.pr_small_exponent_le
#print axioms HypercubeSlicing.pr_le_of_partners
#print axioms HypercubeSlicing.pr_changesSign_le
