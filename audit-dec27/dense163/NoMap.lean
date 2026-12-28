import Threshold
import SatTimeSpace.Definitions.Classes

/-! There are arbitrarily long negative inputs to the two fixed-width
problems. The answer-preservation clause alone prevents reduction to
the regularized single and paired problems, even with a finite cutoff. -/
namespace Dense163
open SatTimeSpace
open ProofSystems (CNF Clause)

def copies (b : Bool) : Clause ℕ := [(0,b),(0,b),(0,b)]

def exampleAt (k : ℕ) (b : Bool) : CNF ℕ :=
  copies true :: copies b :: List.replicate (2^k-2) (copies true)

theorem size_example (k : ℕ) (hk : 1 ≤ k) (b : Bool) :
    IsFixedSize k (exampleAt k b) := by
  have two : 2 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  constructor
  · simp only [exampleAt,List.length_cons,List.length_replicate]
    omega
  · intro C mem
    simp only [exampleAt,List.mem_cons,List.mem_replicate] at mem
    rcases mem with rfl | rfl | ⟨_,rfl⟩ <;> simp [copies]

theorem value_example (k : ℕ) (b : Bool) :
    (exampleAt k b).Satisfiable ↔ b = true := by
  constructor
  · rintro ⟨v,valid⟩
    have yes := valid (copies true) (List.mem_cons_self ..)
    have other := valid (copies b) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp [Clause.Holds,copies] at yes other
    exact other.symm.trans yes
  · rintro rfl
    refine ⟨fun _ => true,fun C mem => ?_⟩
    simp only [exampleAt,List.mem_cons,List.mem_replicate] at mem
    rcases mem with rfl | rfl | ⟨_,rfl⟩ <;> simp [copies,Clause.Holds]

theorem long_example (k : ℕ) :
    k ≤ (fixedWidth k (exampleAt k false)).length := by
  simp only [fixedWidth,exampleAt,copies,List.flatten_cons,List.cons_append,
    List.flatMap_cons,List.length_append,List.length_cons,binary,List.length_map,
    List.length_reverse,List.length_range]
  omega

def long_negatives (A : Problem) : Prop := ∀ n : ℕ, ∃ x : List Bool, n ≤ x.length ∧ A x false

theorem negatives : long_negatives SAT₀ ∧ long_negatives xSAT₀ := by
  have bad (k : ℕ) : (false = true ↔ (exampleAt k false).Satisfiable) :=
    (value_example k false).symm
  constructor
  · intro n
    exact ⟨fixedWidth (n+1) (exampleAt (n+1) false),
      Nat.le_trans (Nat.le_succ n) (long_example _), n+1,_,size_example _ (by omega) false,rfl,bad _⟩
  · intro n
    refine ⟨fixedWidth (n+1) (exampleAt (n+1) false) ++ fixedWidth (n+1) (exampleAt (n+1) true),
      ?_,n+1,_,_,size_example _ (by omega) false,size_example _ (by omega) true,rfl,
      bad _, ?_⟩
    · rw [List.length_append]
      exact Nat.le_trans ((Nat.le_succ n).trans (long_example _)) (Nat.le_add_right _ _)
    · simp [value_example]

theorem no_local {A B : Problem} (large : long_negatives A)
    (none : ∀ x, ¬ B x false) : ¬ ReducesLocally A B := by
  rintro ⟨f,_,_,_,n,_,reduce⟩
  obtain ⟨x,len,no⟩ := large n
  exact none (f x) (reduce x false no len).1

theorem obstruction (D : SatTimeSpace.Format) :
    (¬ ReducesLocally SAT₀ (single D)) ∧ (¬ ReducesLocally xSAT₀ (paired D)) :=
  ⟨no_local negatives.1 (fun _ h => Bool.false_ne_true (single_yes h).2),
   no_local negatives.2 (fun x => paired_empty D x false)⟩

#print axioms size_example
#print axioms value_example
#print axioms long_example
#print axioms negatives
#print axioms no_local
#print axioms obstruction
end Dense163
