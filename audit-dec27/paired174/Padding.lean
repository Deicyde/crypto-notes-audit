import Pair

/-! Amplify the nine-clause example to arbitrary input length and arbitrary
first variable. Keep every literal distinct within a clause and all clauses
distinct even after reordering their literals. -/

namespace Audit174.Pair

/-- The variable names of successive prefix clauses occupy disjoint triples. -/
def extra (k m : Nat) : Clause :=
  [(k + 6 + 3*m, true), (k + 7 + 3*m, true), (k + 8 + 3*m, true)]

def pad (k : Nat) (F : Formula) : Nat → Formula
  | 0 => F
  | m+1 => extra k m :: pad k F m

/-- Uniform syntactic promises for the padded pairs. -/
def Valid (F : Formula) : Prop :=
  (∀ C ∈ F, C.length = 3 ∧ (C.map Prod.fst).Nodup) ∧
  F.Pairwise (fun A B => ¬ A.Perm B)

theorem pad_counts (k m : Nat) (F : Formula) :
    (pad k F m).length = m + F.length ∧
    (pad k F m).flatten.length = 3*m + F.flatten.length := by
  induction m with
  | zero => simp [pad]
  | succ m ih =>
    simp only [pad, List.length_cons, List.flatten_cons, List.length_append, ih.1, ih.2]
    have : (extra k m).length = 3 := rfl
    omega

def Below (F : Formula) (b : Nat) : Prop :=
  ∀ C ∈ F, ∀ l ∈ C, l.1 < b

theorem pad_valid {F : Formula} (k m : Nat) (initial : Valid F) (small : Below F 6) :
    Valid (pad k F m) ∧ Below (pad k F m) (k + 6 + 3*m) := by
  induction m with
  | zero =>
    exact ⟨initial,fun C h l hl => Nat.lt_of_lt_of_le (small C h l hl) (by omega)⟩
  | succ m ih =>
    obtain ⟨⟨width,unique⟩,bound⟩ := ih
    rw [pad]
    refine ⟨⟨?_,List.pairwise_cons.mpr ⟨?_,unique⟩⟩,?_⟩
    · intro C h
      rcases List.mem_cons.mp h with rfl | tail
      · exact ⟨rfl,by simp [extra] <;> omega⟩
      · exact width C tail
    · intro C tail same
      have first : (k + 6 + 3*m,true) ∈ C := same.mem_iff.mp (by simp [extra])
      exact (Nat.lt_irrefl _) (bound C tail _ first)
    · intro C h l hl
      rcases List.mem_cons.mp h with rfl | tail
      · simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at hl
        rcases hl with rfl | rfl | rfl <;> simp only <;> omega
      · exact Nat.lt_of_lt_of_le (bound C tail l hl) (by omega)

theorem valid_U (k m : Nat) : Valid (pad k U m) :=
  (pad_valid k m ⟨proper_U.2.2.2.1,proper_U.2.2.2.2⟩ (by unfold Below; decide)).1

theorem valid_S (k m : Nat) : Valid (pad k S m) :=
  (pad_valid k m ⟨proper_S.2.2.2.1,proper_S.2.2.2.2⟩ (by unfold Below; decide)).1

theorem padded_sat (k m : Nat) : Satisfiable (pad k S m) := by
  refine ⟨fun i => decide (3 ≤ i),?_⟩
  induction m with
  | zero => rw [pad]; unfold Holds; decide
  | succ m ih =>
    intro C mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨(k + 6 + 3*m,true),by simp [extra],by simp; omega⟩
    · exact ih _ tail

theorem padded_unsat (k m : Nat) : ¬ Satisfiable (pad k U m) := by
  induction m with
  | zero => exact unsat
  | succ m ih =>
    rintro ⟨x,hx⟩
    exact ih ⟨x,fun C mem => hx _ (List.mem_cons_of_mem _ mem)⟩

theorem padded_perm (k m : Nat) : (pad k U m).flatten.Perm (pad k S m).flatten := by
  induction m with
  | zero => exact signed_perm
  | succ m ih =>
    simp only [pad,List.flatten_cons]
    exact ih.append_left _

theorem padded_bits (k m : Nat) (w : Literal → Nat) (clause : Nat → Nat) (fixed : Nat) :
    bits w clause fixed (pad k U m) = bits w clause fixed (pad k S m) := by
  induction m with
  | zero => exact equal_bits w clause fixed
  | succ m ih =>
    unfold bits at *
    simp only [pad,List.map_cons,List.sum_cons,List.flatten_cons,List.map_append,List.sum_append]
    omega

/-- Regardless of the budget function, a pair can be placed above any
required literal count with a shared first variable beyond that budget. -/
theorem long_first (T : Nat → Nat) (minL : Nat) :
    ∃ k m : Nat, minL ≤ 3*(m+1)+27 ∧ T (3*(m+1)+27) ≤ k + 6 + 3*m ∧
      (pad k U (m+1)).flatten.length = 3*(m+1)+27 ∧
      (pad k S (m+1)).flatten.length = 3*(m+1)+27 ∧
      ¬ Satisfiable (pad k U (m+1)) ∧ Satisfiable (pad k S (m+1)) := by
  let k := T (3*(minL+1)+27)
  refine ⟨k,minL,by omega,by unfold k; omega,?_,?_,padded_unsat k (minL+1),padded_sat k (minL+1)⟩
  · rw [(pad_counts k (minL+1) U).2,proper_U.2.1]
  · rw [(pad_counts k (minL+1) S).2,proper_S.2.1]

#print axioms pad_counts
#print axioms pad_valid
#print axioms valid_U
#print axioms valid_S
#print axioms padded_sat
#print axioms padded_unsat
#print axioms padded_perm
#print axioms padded_bits
#print axioms long_first

end Audit174.Pair
