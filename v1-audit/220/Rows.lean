/-- The conditional entropy of i given j can be charged to i given k
and two terms from row k. The fourth site compensates for a possibly
negative conditional entropy of k given the pair i,j. -/
theorem Basic.audit_cross {α : Type} [DecidableEq α] {S : Finset α → ℝ} (basic : Basic S)
    {i j k l : α} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k) :
    condEntropy S {i} {j} ≤ condEntropy S {i} {k} + (condEntropy S {k} {j} + condEntropy S {k} {l}) := by
  have upper := basic.strong_subadditivity {i} {j} {k} (by simp [ij]) (by simp [ik]) (by simp [jk])
  have lower := basic.weak_monotonicity {k} {i,j} {l} (by simp [ik.symm, jk.symm]) (by simp [lk.symm])
    (by simp [li, lj, li.symm, lj.symm])
  simp only [condInfo, condEntropy, insert_eq, union_comm, union_assoc, union_left_comm] at upper lower ⊢
  linarith

/-- A family with at least six members contributes at least five times
any one of its directed terms, even when other terms are negative. -/
theorem Basic.audit_rows {V : Type} [Fintype V] [DecidableEq V] {n : V → ℕ} {S : Finset (Families n) → ℝ}
    (basic : Basic S) (six : ∀ v, 6 ≤ n v) : 0 ≤ penalty S ∧ CopiesUpTo S (penalty S / 5) := by
  let cost (v : V) (i j : Fin (n v)) := condEntropy S {⟨v,i⟩} {⟨v,j⟩}
  let row (v : V) (i : Fin (n v)) := ∑ j ∈ univ.erase i, cost v i j
  have few (v : V) (i : Fin (n v)) (J : Finset (Fin (n v))) (hi : i ∉ J) (several : 1 < J.card) :
      0 ≤ ∑ j ∈ J, cost v i j :=
    sum_nonneg_of_pairs several fun j hj k hk ne => basic.weak_monotonicity _ _ _
      (disjoint_singleton.2 (sigma_mk_injective.ne (ne_of_mem_of_not_mem hj hi).symm))
      (disjoint_singleton.2 (sigma_mk_injective.ne (ne_of_mem_of_not_mem hk hi).symm))
      (disjoint_singleton.2 (sigma_mk_injective.ne ne))
  have good (v : V) (i : Fin (n v)) : 0 ≤ row v i :=
    few v i _ (by simp) (by simp [card_erase_of_mem]; have := six v; omega)
  have nonneg : 0 ≤ penalty S := sum_nonneg fun v _ => sum_nonneg fun i _ => good v i
  refine ⟨nonneg, fun v i j ij => ?_⟩
  change cost v i j ≤ penalty S / 5
  have nv := six v
  have charge (k : Fin (n v)) (mem : k ∈ univ.erase i) : cost v i j ≤ cost v i k + row v k := by
    by_cases kj : k = j
    · subst k; exact le_add_of_nonneg_right (good v j)
    have ki := ne_of_mem_erase mem
    have mj : j ∈ (univ.erase k) := mem_erase.2 ⟨(Ne.symm kj), mem_univ _⟩
    have many : 1 < ((univ.erase k).erase j).card := by
      rw [card_erase_of_mem mj, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
    obtain ⟨l, ml, li⟩ := exists_mem_ne many i
    have lj := ne_of_mem_erase ml
    have lk := ne_of_mem_erase (mem_of_mem_erase ml)
    have rest := few v k (((univ.erase k).erase j).erase l) (by simp) (by
      rw [card_erase_of_mem ml, card_erase_of_mem mj, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega)
    have up : cost v i j ≤ cost v i k + (cost v k j + cost v k l) :=
      basic.audit_cross (sigma_mk_injective.ne ij) (sigma_mk_injective.ne ki.symm)
        (sigma_mk_injective.ne (Ne.symm kj)) (sigma_mk_injective.ne li) (sigma_mk_injective.ne lj)
        (sigma_mk_injective.ne lk)
    unfold row
    rw [← add_sum_erase _ _ mj, ← add_sum_erase _ _ ml]
    linarith
  have all := sum_le_sum charge
  rw [sum_const, nsmul_eq_mul, sum_add_distrib] at all
  have full : (∑ k, row v k) ≤ penalty S :=
    single_le_sum (f := fun w => ∑ k, row w k) (fun w _ => sum_nonneg fun k _ => good w k) (mem_univ v)
  rw [← add_sum_erase _ _ (mem_univ i)] at full
  have five : (5 : ℝ) ≤ (univ.erase i).card := by
    exact_mod_cast show 5 ≤ (univ.erase i).card by simp [card_erase_of_mem]; omega
  rcases le_total (cost v i j) 0 with small | pos
  · exact small.trans (by positivity)
  change _ ≤ row v i + _ at all
  linarith [mul_le_mul_of_nonneg_right five pos]
