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
        unless (`EssentialCovers).isPrefixOf dep || (`List123).isPrefixOf dep do continue
        seen := seen.insert dep
        todo := todo.push dep
  throw "Traversal did not reach a fixed point"

open Lean in
run_cmd do
  let env ← getEnv
  let roots := [
    `EssentialCovers.smallest_cover,
    `EssentialCovers.characteristic_zero,
    `EssentialCovers.smallest_arrangement,
    `EssentialCovers.smallest_system,
    `EssentialCovers.cover_has_crowded_set,
    `EssentialCovers.irredundant_cover_is_crowded,
    `EssentialCovers.nondegenerate_cover]
  let common := [
    `EssentialCovers.isEssentialCover_pairing,
    `EssentialCovers.card_pairing,
    `EssentialCovers.exists_arrangement_iff,
    `EssentialCovers.exists_system_iff,
    `EssentialCovers.IsEssentialCover.le_card,
    `EssentialCovers.IsCover.crowded,
    `EssentialCovers.IsCover.exists_crowded,
    `EssentialCovers.staircase,
    `EssentialCovers.IsCover.freeze,
    `EssentialCovers.IsCover.image_freeze,
    `EssentialCovers.exists_unfrozen,
    `EssentialCovers.le_card_of_nondegenerate,
    `List123.exists_refined_split,
    `List123.exists_basis_kept_without,
    `List123.exists_basis_kept,
    `EssentialCovers.exists_survives_of_two_each,
    `EssentialCovers.exists_multiple_matching,
    `EssentialCovers.exists_permanent_submatrix_ne_zero,
    `EssentialCovers.Survives.not_isCover,
    `EssentialCovers.survives_iff_permanent,
    `EssentialCovers.coeff_product,
    `List123.splitting_theorem,
    `List123.HasNonzeroDiagonal.splits,
    `List123.exists_split_of_hall]
  let original := [
    `EssentialCovers.enough_columns,
    `EssentialCovers.exists_survives,
    `List123.counting_criterion,
    `List123.canBeMet_of_count,
    `List123.hasMonomialDividing_of_count,
    `List123.hasFullPermanentRank_of_count,
    `List123.exists_mem_of_surplus_neg,
    `List123.sum_occurring_submodular]
  let added := [
    `EssentialCovers.Bridge.upgrade,
    `EssentialCovers.Bridge.proper_count,
    `EssentialCovers.Bridge.covers_splice,
    `EssentialCovers.Bridge.splice_count,
    `EssentialCovers.Bridge.sum_support,
    `EssentialCovers.Bridge.weak_of_splitting,
    `EssentialCovers.Bridge.extra_row,
    `EssentialCovers.Bridge.full_support]
  let revised := env.contains `EssentialCovers.Bridge.upgrade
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

#check EssentialCovers.smallest_cover
#check EssentialCovers.characteristic_zero
#check EssentialCovers.smallest_arrangement
#check EssentialCovers.smallest_system
#check EssentialCovers.cover_has_crowded_set
#check EssentialCovers.irredundant_cover_is_crowded
#check EssentialCovers.nondegenerate_cover
#print EssentialCovers.SmallestCover
#print EssentialCovers.CharacteristicZero
#print EssentialCovers.SmallestArrangement
#print EssentialCovers.SmallestSystem
#print EssentialCovers.CoverHasCrowdedSet
#print EssentialCovers.IrredundantCoverIsCrowded
#print EssentialCovers.NondegenerateCover
#print EssentialCovers.Crowded
#print axioms EssentialCovers.smallest_cover
#print axioms EssentialCovers.characteristic_zero
#print axioms EssentialCovers.smallest_arrangement
#print axioms EssentialCovers.smallest_system
#print axioms EssentialCovers.cover_has_crowded_set
#print axioms EssentialCovers.irredundant_cover_is_crowded
#print axioms EssentialCovers.nondegenerate_cover
#print axioms EssentialCovers.isEssentialCover_pairing
#print axioms EssentialCovers.card_pairing
#print axioms EssentialCovers.exists_arrangement_iff
#print axioms EssentialCovers.exists_system_iff
#print axioms EssentialCovers.IsEssentialCover.le_card
#print axioms EssentialCovers.IsCover.crowded
#print axioms EssentialCovers.IsCover.exists_crowded
#print axioms EssentialCovers.staircase
#print axioms EssentialCovers.IsCover.freeze
#print axioms EssentialCovers.IsCover.image_freeze
#print axioms EssentialCovers.exists_unfrozen
#print axioms EssentialCovers.le_card_of_nondegenerate
#print axioms List123.exists_refined_split
#print axioms List123.exists_basis_kept_without
#print axioms List123.exists_basis_kept
#print axioms EssentialCovers.exists_survives_of_two_each
#print axioms EssentialCovers.exists_multiple_matching
#print axioms EssentialCovers.exists_permanent_submatrix_ne_zero
#print axioms EssentialCovers.Survives.not_isCover
#print axioms EssentialCovers.survives_iff_permanent
#print axioms EssentialCovers.coeff_product
#print axioms List123.splitting_theorem
#print axioms List123.HasNonzeroDiagonal.splits
#print axioms List123.exists_split_of_hall
