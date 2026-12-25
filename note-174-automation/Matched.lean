import Minimum

/-!
# The read cost survives equal input and proof lengths

The two tapes have the same length, the same number of clauses and
literals, and equal optimum costs in proof bits and proof lines.
Even a different deterministic machine at each length must distinguish
the two. The clauses are lists, as in the original definition.
-/

namespace DenseCNF.Search.ReadCost.Matched
open Complexity ProofSystems

def idx (b : Bool) : ℕ := if b then 3 else 0

def filler (b : Bool) : Clause ℕ :=
  if b then [(0,true),(0,true),(0,true)] else unit 8 true

def neg (b : Bool) : Clause ℕ :=
  if b then unit 3 false else [(0,false),(0,false),(0,false)]

def tail (b : Bool) : CNF ℕ := [filler b, unit (idx b) true, neg b]
def pair (k : ℕ) (b : Bool) : CNF ℕ := unit (k+9) true :: tail b
def lines (b : Bool) : List (LinearClause ℕ) :=
  [[],(unit (idx b) true).toLinear,(neg b).toLinear]

theorem valid (k : ℕ) (b : Bool) :
    ParityResolution.Refutation (pair k b).toLinear (lines b) := by
  have A : (unit (idx b) true).toLinear ∈ (pair k b).toLinear := by
    simp [pair,tail,CNF.toLinear]
  have B : (neg b).toLinear ∈ (pair k b).toLinear := by
    simp [pair,tail,CNF.toLinear]
  have prior : Derivation (ParityResolution.Infers (pair k b).toLinear)
      [(unit (idx b) true).toLinear,(neg b).toLinear] :=
    (.cons (.cons .nil (.clause B) (by simp)) (.clause A) (by simp))
  refine ⟨prior.cons (.implied (A := (unit (idx b) true).toLinear)
    (B := (neg b).toLinear) ?_) (by simp),List.mem_cons_self⟩
  intro x hp hn
  cases b <;> simp [unit,neg,idx,Clause.Holds] at hp hn <;> grind

theorem required {k : ℕ} {b : Bool} {R : List (LinearClause ℕ)}
    (h : ParityResolution.Refutation (pair k b).toLinear R) : lines b ⊆ R := by
  have pos : (unit (idx b) true).toLinear ∈ R := by
    refine needed h (fun j => decide (j ≠ idx b)) ?_
    intro C sub ne
    simp only [CNF.toLinear,pair,tail,List.map_cons,List.map_nil,List.mem_cons,
      List.not_mem_nil,or_false] at sub
    rcases sub with rfl | rfl | rfl | rfl
    · have different : k+9 ≠ idx b := by cases b <;> simp [idx] <;> omega
      simp [unit,Clause.Holds,different]
    · cases b <;> simp [filler,idx,unit,Clause.Holds]
    · exact (ne rfl).elim
    · cases b <;> simp [neg,idx,unit,Clause.Holds]
  have negative : (neg b).toLinear ∈ R := by
    refine needed h (fun _ => true) ?_
    intro C sub ne
    simp only [CNF.toLinear,pair,tail,List.map_cons,List.map_nil,List.mem_cons,
      List.not_mem_nil,or_false] at sub
    rcases sub with rfl | rfl | rfl | rfl
    · simp [unit,Clause.Holds]
    · cases b <;> simp [filler,unit,Clause.Holds]
    · simp [unit,Clause.Holds]
    · exact (ne rfl).elim
  intro C mem
  simp only [lines,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact h.2
  · exact pos
  · exact negative

private theorem cost_perm {V : Type} [Coded V] {U W : List V} (h : U.Perm W) :
    codeLength U = codeLength W := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [codeLength_cons,ih]
  | swap => simp only [codeLength_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem profile (k : ℕ) (b : Bool) :
    (pair k b).size = 6 ∧ (pair k b).length = 4 ∧ codeLength (pair k b) = 2*k+73 ∧
      Shortest (pair k b) 33 ∧
      IsLeast {n : ℕ | ∃ R, ParityResolution.Refutation (pair k b).toLinear R ∧ R.length = n} 3 := by
  have bits : codeLength (lines b) = 33 := by cases b <;> rfl
  have lower (R : List (LinearClause ℕ)) (h : ParityResolution.Refutation (pair k b).toLinear R) :
      3 ≤ R.length ∧ 33 ≤ codeLength R := by
    have unique : (lines b).Nodup := by cases b <;> decide
    obtain ⟨l,perm,sub⟩ := List.subperm_iff.mp (unique.subperm (required h))
    have len : 3 ≤ l.length := sub.length_le
    have cost := codeLength_le_of_sublist sub
    rw [cost_perm perm,bits] at cost
    exact ⟨len.trans_eq perm.length_eq,cost⟩
  refine ⟨by cases b <;> rfl,rfl,?_,⟨⟨_,valid k b,bits⟩,?_⟩,⟨⟨_,valid k b,rfl⟩,?_⟩⟩
  · have p : (prefixBits (k+9)).length = 2*k+26 := by
      have big := front_length (k+9)
      rw [front,List.length_append] at big
      change (prefixBits (k+9)).length + 21 = _ at big
      omega
    have t : (encode (tail b)).length = 47 := by cases b <;> rfl
    change (prefixBits (k+9) ++ encode (tail b)).length = _
    rw [List.length_append,p,t]
  · rintro _ ⟨R,h,rfl⟩
    exact (lower R h).2
  · rintro _ ⟨R,h,rfl⟩
    exact (lower R h).1

theorem separate (k : ℕ) {R S : List (LinearClause ℕ)}
    (a : ParityResolution.Refutation (pair k false).toLinear R)
    (b : ParityResolution.Refutation (pair k true).toLinear S) : encode R ≠ encode S := by
  intro same
  obtain rfl := encode_injective same
  refine incompatible (fun _ => true) ?_ a b
  intro C hv hw
  simp only [CNF.toLinear,pair,tail,List.map_cons,List.map_nil,List.mem_cons,
    List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · simp [unit,Clause.Holds]
  · simp [filler,unit,Clause.Holds]
  · simp [unit,Clause.Holds]
  · simp [CNF.toLinear,pair,tail,idx,neg,filler,unit,Clause.toLinear] at hw

/-- The bit following the first clause must be reached on both inputs.
This applies separately to every k, with no uniformity in the chosen machine. -/
theorem read_both (k : ℕ) (M : TuringMachine) (t u : ℕ)
    (a : Writes M (pair k false) t) (b : Writes M (pair k true) u) :
    2*k+27 ≤ t ∧ 2*k+27 ≤ u ∧
      (∃ i < t, (M.run (encode (pair k false)) i).inputHead = 2*k+27) ∧
      (∃ i < u, (M.run (encode (pair k true)) i).inputHead = 2*k+27) := by
  obtain ⟨r,hr,run⟩ := a
  obtain ⟨s,hs,other⟩ := b
  have diff := separate k hr hs
  have tapes (b : Bool) : encode (pair k b) = prefixBits (k+9) ++ encode (tail b) := rfl
  rw [tapes] at run other
  obtain ⟨lt,i,hi,hit⟩ := must_visit run other diff
  obtain ⟨lt',j,hj,hit'⟩ := must_visit other run (Ne.symm diff)
  have len := front_length (k+9)
  rw [front,List.length_append] at len
  change (prefixBits (k+9)).length + 21 = _ at len
  refine ⟨by omega,by omega,⟨i,hi,?_⟩,⟨j,hj,?_⟩⟩
  · rw [tapes,hit]; omega
  · rw [tapes,hit']; omega

#print axioms valid
#print axioms required
#print axioms profile
#print axioms separate
#print axioms read_both
end DenseCNF.Search.ReadCost.Matched

namespace DenseCNF.Search.ReadCost
open Complexity ProofSystems

/-- Even knowing *both* optimal proof costs for purposes of setting a
deadline does not pay for reading the original formula. -/
theorem joint_obstruction (M : TuringMachine) (B : ℕ → ℕ → ℕ → ℕ) (K : ℕ) :
    ∃ (F : CNF ℕ) (n : ℕ), K ≤ codeLength F ∧ F.size = 4 ∧ (n = 21 ∨ n = 25) ∧
      Shortest F n ∧
      IsLeast {j : ℕ | ∃ R, ParityResolution.Refutation F.toLinear R ∧ R.length = j} 3 ∧
      ¬ Writes M F (B 4 3 n) := by
  let k := K + B 4 3 21 + B 4 3 25
  have long (v : ℕ) : K ≤ codeLength (late k v) := by
    have initial : codeLength (unit k true) ≤ codeLength (late k v) := by
      let tail := [unit 0 true,unit 1 true,unit v false]
      change codeLength (unit k true) ≤ codeLength (unit k true :: tail)
      exact ((Nat.le_add_right _ (codeLength tail)).trans (Nat.le_succ _)).trans_eq
        (codeLength_cons _ _).symm
    have eq : codeLength (unit k true) + 1 = 2*k+8 := by
      have pair : codeLength (k,true) = codeLength k + codeLength true + 1 :=
        congrArg (·+1) List.length_append
      rw [unit,codeLength_cons,pair,codeLength_eq k,size_enc_nat,
        show codeLength true = 3 by rfl,show codeLength ([] : Clause ℕ) = 1 by rfl]
    have big : K ≤ k := by unfold k; omega
    have cost : k ≤ codeLength (unit k true) := by omega
    exact (big.trans cost).trans initial
  by_cases first : Writes M (late k 0) (B 4 3 21)
  · have exactOne := exact_minima k 1 (Or.inr rfl)
    refine ⟨late k 1,25,long 1,rfl,Or.inr rfl,exactOne.1,exactOne.2,?_⟩
    intro second
    obtain ⟨len,_,limit,_⟩ := final_name first second
    unfold k at len
    omega
  · have exactZero := exact_minima k 0 (Or.inl rfl)
    exact ⟨late k 0,21,long 0,rfl,Or.inl rfl,exactZero.1,exactZero.2,first⟩

#print axioms joint_obstruction
end DenseCNF.Search.ReadCost
