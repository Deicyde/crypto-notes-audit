import Padding

/-! The unary encoding of note 174 uses a list of n empty trees for n,
one tree node for each pair, and one node per list member. A true bit takes
three tree bits and a false one takes one. The claim here is about that
explicit cost formula. An independent evaluation of the bits is in check.py. -/

namespace Audit174.Pair

def unaryBits : Formula → Nat :=
  bits (fun l => 2*l.1 + if l.2 then 6 else 4) (fun _ => 2) 1

theorem add_extra (k m : Nat) (F : Formula) :
    unaryBits (extra k m :: F) = unaryBits F + 62 + 6*k + 18*m := by
  unfold unaryBits bits
  simp only [extra,List.flatten_cons,List.map_cons,List.sum_cons,List.map_append,List.sum_append,
    List.map_nil,List.sum_nil,ite_true]
  omega

theorem exact_bits (k m : Nat) :
    unaryBits (pad k S m) = 229 + 9*m*m + (53+6*k)*m ∧
    unaryBits (pad k U m) = 229 + 9*m*m + (53+6*k)*m := by
  have h : unaryBits (pad k S m) = 229 + 9*m*m + (53+6*k)*m := by
    induction m with
    | zero => simp only [pad,Nat.mul_zero,Nat.add_zero]; rfl
    | succ m ih =>
      rw [pad,add_extra,ih]
      simp only [Nat.mul_succ,Nat.add_mul]
      omega
  exact ⟨h,(padded_bits k m _ _ _).trans h⟩

theorem consecutive (m i : Nat) :
    (∃ l ∈ (pad 0 S m).flatten, l.1 = i) ↔ i < 6 + 3*m := by
  induction m with
  | zero =>
    change (∃ l ∈ S.flatten, l.1 = i) ↔ i < 6 + 3*0
    simp [S,common,lastTwo,triple] <;> omega
  | succ m ih =>
    rw [pad,List.flatten_cons]
    constructor
    · rintro ⟨l,mem,rfl⟩
      rcases List.mem_append.mp mem with left | right
      · simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at left
        rcases left with rfl | rfl | rfl <;> simp only <;> omega
      · have := ih.mp ⟨l,right,rfl⟩
        omega
    · intro bound
      by_cases small : i < 6 + 3*m
      · obtain ⟨l,h,e⟩ := ih.mpr small
        exact ⟨l,List.mem_append_right _ h,e⟩
      · refine ⟨(i,true),List.mem_append_left _ ?_,rfl⟩
        simp [extra] <;> omega

theorem same_names (m i : Nat) :
    (∃ l ∈ (pad 0 U m).flatten, l.1 = i) ↔ i < 6 + 3*m := by
  rw [← consecutive m i]
  exact exists_congr fun l => and_congr (padded_perm 0 m).mem_iff Iff.rfl

#print axioms add_extra
#print axioms exact_bits
#print axioms consecutive
#print axioms same_names

end Audit174.Pair
