import Original

/-! Additional crossing edges that pay for changing the two side sizes.
The forward cycle and transpose sums, and the two port sums, adapt the
arguments of Note 185, Graphs/Cubic.lean lines 70–99 and 198–237. -/

noncomputable section
namespace MinimumBisection.Cubic.IsLongCycle
open Finset

theorem pay {a b u d r e : ℕ} (order : b ≤ a) (cover : d ≤ a+b+u)
    (stray : r ≤ u+b) (ports : e ≤ r) (localPorts : e+2 ≤ d) :
    r+e ≤ 2*u+a*b := by
  by_cases ge : 2 ≤ a
  · have := Nat.mul_le_mul_right b ge
    omega
  by_cases zero : b = 0
  · rw [zero,Nat.mul_zero]
    omega
  rw [show a = 1 by omega,show b = 1 by omega]
  omega

variable {I X : Type} [Fintype I] {next : Equiv.Perm I}

open Classical in
theorem both_exits (h : IsLongCycle next) (S : Finset X) (node : I → I → X)
    (external : I → Prop) (room : #{i | external i} + 2 ≤ Fintype.card I) :
    ∃ side : Prop,
      #{i | ∃ j, ¬(node i j ∈ S ↔ side)} +
        #{i | (∃ j, ¬(node i j ∈ S ↔ side)) ∧ external i} ≤
        (∑ i, ∑ j, leaves S (node i j) (node i (next j))) +
        (∑ i, ∑ j, leaves S (node i j) (node i (next.symm j))) +
        ∑ i, ∑ j, leaves S (node i j) (node j i) := by
  let inside : Finset I := {i | ∀ j, node i j ∈ S}
  let outside : Finset I := {i | ∀ j, node i j ∉ S}
  let split : Finset I := {i | (∃ j, node i j ∈ S) ∧ ∃ j, node i j ∉ S}
  have cover : Fintype.card I ≤ #inside + #outside + #split := by
    have hs : univ ⊆ (inside ∪ outside) ∪ split := by
      intro i _
      simp only [inside,outside,split,mem_union,mem_filter,mem_univ,true_and]
      grind
    rw [← card_univ]
    exact (card_le_card hs).trans ((card_union_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) _))
  have forward : #split ≤ ∑ i, ∑ j, leaves S (node i j) (node i (next j)) := by
    rw [card_eq_sum_ones]
    refine (sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset (subset_univ split))
    obtain ⟨⟨j, hj⟩, j', hj'⟩ := (mem_filter.1 hi).2
    obtain ⟨l, exit⟩ := h.exists_exit (node i · ∈ S) hj hj'
    exact (ite_eq_left exit).ge.trans
      (single_le_sum (f := fun j => leaves S (node i j) (node i (next j))) (fun _ _ => Nat.zero_le _) (mem_univ l))
  have backward : #split ≤ ∑ i, ∑ j, leaves S (node i j) (node i (next.symm j)) := by
    rw [card_eq_sum_ones]
    refine (sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset (subset_univ split))
    obtain ⟨⟨j, hj⟩, j', hj'⟩ := (mem_filter.1 hi).2
    obtain ⟨l, left, right⟩ := h.exists_exit (node i · ∉ S) hj' (not_not_intro hj)
    have cross : leaves S (node i (next l)) (node i (next.symm (next l))) = 1 := by
      rw [next.symm_apply_apply]
      exact ite_eq_left ⟨not_not.mp right,left⟩
    exact cross.ge.trans
      (single_le_sum (f := fun j => leaves S (node i j) (node i (next.symm j))) (fun _ _ => Nat.zero_le _) (mem_univ (next l)))
  have across : #inside * #outside ≤ ∑ i, ∑ j, leaves S (node i j) (node j i) := by
    rw [← card_product, card_eq_sum_ones, ← Fintype.sum_prod_type']
    refine (sum_le_sum fun p hp => ?_).trans (sum_le_sum_of_subset (subset_univ (inside ×ˢ outside)))
    obtain ⟨hi,hj⟩ := mem_product.mp hp
    exact (ite_eq_left ⟨(mem_filter.1 hi).2 _, (mem_filter.1 hj).2 _⟩).ge
  have finish (q : Prop) (r : #{i | ∃ j, ¬(node i j ∈ S ↔ q)} ≤ #split + min #inside #outside) :
      #{i | ∃ j, ¬(node i j ∈ S ↔ q)} +
        #{i | (∃ j, ¬(node i j ∈ S ↔ q)) ∧ external i} ≤ 2 * #split + #inside * #outside := by
    have small : #{i | (∃ j, ¬(node i j ∈ S ↔ q)) ∧ external i} ≤
        #{i | ∃ j, ¬(node i j ∈ S ↔ q)} :=
      card_le_card fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩
    have limited : #{i | (∃ j, ¬(node i j ∈ S ↔ q)) ∧ external i} + 2 ≤ Fintype.card I :=
      (Nat.add_le_add_right (card_le_card fun _ hi =>
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.2⟩) 2).trans room
    rcases le_total #inside #outside with le|le
    · rw [min_eq_left le] at r
      rw [Nat.mul_comm #inside #outside]
      exact pay le (by omega) r small limited
    · rw [min_eq_right le] at r
      exact pay le cover r small limited
  rcases le_total #inside #outside with le|le
  · refine ⟨False, (finish False ?_).trans (by omega)⟩
    rw [min_eq_left le]
    refine (card_le_card fun i => ?_).trans (card_union_le split inside)
    simp only [split,inside,mem_union,mem_filter,mem_univ,true_and]
    grind
  · refine ⟨True, (finish True ?_).trans (by omega)⟩
    rw [min_eq_right le]
    refine (card_le_card fun i => ?_).trans (card_union_le split outside)
    simp only [split,outside,mem_union,mem_filter,mem_univ,true_and]
    grind

variable {V : Type} {t : ℕ} [Fintype V]
open Classical in
theorem two_local (G : SimpleGraph V) (v : V) :
    #{i : Index V t | (link G (v,i)).1 ≠ v} + 2 ≤ Fintype.card (Index V t) := by
  let fixed : Finset (Index V t) := {(.inl v,false),(.inl v,true)}
  have hs : fixed ⊆ ({i : Index V t | ¬ (link G (v,i)).1 ≠ v} : Finset (Index V t)) := by
    intro i hi
    simp only [fixed,mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [link]
  have pair : #fixed = 2 := by simp [fixed]
  have count := card_filter_add_card_filter_not (s := (univ : Finset (Index V t)))
    (fun i => (link G (v,i)).1 ≠ v)
  rw [card_univ] at count
  have := card_le_card hs
  omega

#print axioms pay
#print axioms both_exits
#print axioms two_local

end MinimumBisection.Cubic.IsLongCycle
end
