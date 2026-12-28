import Local

/-! Why a pivot can only be a constant or a variable under negations. -/
namespace Bare171
open ProofSystems ProofSystems.Frege Formula

def Atom : Form → Prop
  | .const _ | .var _ => True
  | .not P => Atom P
  | _ => False

abbrev Low (A : Form) := A.alternations ≤ 1

/-- The allowance for an operand of a disjunction. -/
def Room (A : Form) (sign : Bool) : Prop :=
  let W := A.pushNot sign
  (if W.isOr then W.depth else W.depth+1) ≤ 1

variable {P Q R : Form}

theorem low_or : Low (.or P Q) ↔ Room P true ∧ Room Q true :=
  Nat.max_le

theorem room_or : Room (.or P Q) true ↔ Room P true ∧ Room Q true :=
  low_or

theorem room_neg_and : Room (.and P Q) false ↔ Room P false ∧ Room Q false :=
  Nat.max_le

theorem room_not {b : Bool} : Room (.not P) b ↔ Room P (!b) := Iff.rfl

theorem and_depth_pos (P Q : Form) : 0 < (P.and Q).depth := by
  have step (A : Form) : 0 < (if A.isAnd then A.depth else A.depth + 1) := by
    induction A with
    | and A B h _ =>
      change 0 < (A.and B).depth
      exact Nat.lt_of_lt_of_le h (Nat.le_max_left _ _)
    | _ => exact Nat.succ_pos _
  exact Nat.lt_of_lt_of_le (step P) (Nat.le_max_left _ _)

theorem no_and (h : Room (.and P Q) true) : False := by
  have pos := and_depth_pos (P.pushNot true) (Q.pushNot true)
  change (Formula.and (P.pushNot true) (Q.pushNot true)).depth + 1 ≤ 1 at h
  omega

theorem no_neg_or (h : Room (.or P Q) false) : False := by
  have pos := and_depth_pos (P.pushNot false) (Q.pushNot false)
  change (Formula.and (P.pushNot false) (Q.pushNot false)).depth + 1 ≤ 1 at h
  omega

theorem no_neg_imp (h : Room (.imp P Q) false) : False := by
  have pos := and_depth_pos (P.pushNot true) (Q.pushNot false)
  change (Formula.and (P.pushNot true) (Q.pushNot false)).depth + 1 ≤ 1 at h
  omega

theorem both (pos : Room P true) (neg : Room P false) : Atom P := by
  induction P with
  | var | const => trivial
  | not P ih => exact ih neg pos
  | and => exact False.elim (no_and pos)
  | or => exact False.elim (no_neg_or neg)
  | imp => exact False.elim (no_neg_imp neg)

theorem cut_atom (a : Low (.or P Q)) (b : Low (.or (.not P) R)) : Atom P :=
  both (low_or.mp a).1 (low_or.mp b).1

theorem Atom.view (h : Atom P) :
    P.vars = [] ∨ ∃ i, P.vars = [i] ∧ ∀ b, ∃ x, P.eval x = b := by
  induction P with
  | var i => exact .inr ⟨i,rfl,fun b => ⟨fun _ => b,rfl⟩⟩
  | const => exact .inl rfl
  | not P ih =>
    rcases ih h with e | ⟨i,e,v⟩
    · exact .inl e
    refine .inr ⟨i,e,fun b => ?_⟩
    obtain ⟨x,hx⟩ := v (!b)
    exact ⟨x,by simp [eval,hx]⟩
  | _ => contradiction

theorem Atom.one (h : Atom P) : ∃ i : Nat, P.vars ⊆ [i] := by
  rcases h.view with e | ⟨i,e,_⟩
  · exact ⟨0,by rw [e]; simp⟩
  · exact ⟨i,by rw [e]; exact List.Subset.refl _⟩

/-- A tautology on two atoms with a nonconstant second argument cannot
introduce a new variable in the first argument. -/
theorem atom_subset (a : Atom P) (b : Atom Q) (ne : Q.vars ≠ [])
    (h : (P.or Q).Tautology) : P.vars ⊆ Q.vars := by
  rcases a.view with e | ⟨i,ei,all_i⟩
  · rw [e]; simp
  obtain ⟨j,ej,all_j⟩ := b.view.resolve_left ne
  by_cases same : i = j
  · rw [ei,ej,same]; exact List.Subset.refl _
  obtain ⟨x,hx⟩ := all_i false
  obtain ⟨y,hy⟩ := all_j false
  let z := fun v => if v = i then x v else y v
  have p : P.eval z = false := by
    refine Eq.trans (eval_congr ?_) hx
    intro v hv
    rw [ei,List.mem_singleton] at hv
    simp [z,hv]
  have q : Q.eval z = false := by
    refine Eq.trans (eval_congr ?_) hy
    intro v hv
    rw [ej,List.mem_singleton] at hv
    simp [z,hv,Ne.symm same]
  have := h z
  simp [eval,p,q] at this

#print axioms cut_atom
#print axioms atom_subset
end Bare171
