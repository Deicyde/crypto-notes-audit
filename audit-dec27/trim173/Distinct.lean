import DepthHierarchy.Formulas.Lift

/-! With at least one color, two ordered literals recover the entire
clause index. No assumptions on the input clause list are needed. -/
namespace Trim173
open ProofSystems DepthHierarchy DepthHierarchy.Lift

variable {A : ThreeCNF} {q K : ℕ}

/-- Read the first and third literals. On data outside the lift the
decoder may fail or return an index with different literals. -/
def readEnds (l n : Literal (Var A q K)) : Option (Lift.Clause A q K) :=
  match l.1 with
  | .color _ r w => some (.root r w)
  | .carried c _ _ r => some (.row c r)
  | .value _ _ => none
  | .aux ch i b r s =>
    if l.2 then
      if h : s.val < K then some (.somePartner ch i b r (.step ⟨s.val, h⟩))
      else some (.somePartner ch i b r .last)
    else some (.somePartner ch i b r .first)
  | .matched ch i r s =>
    match n.1 with
    | .color _ _ w => some (.sameColor ch i r s w n.2)
    | .carried c j _ _ => some (.sameValue c j i r s n.2)
    | .matched _ _ r' s' =>
      if h : s ≠ s' then some (.onePartner ch i true r s s' h)
      else if h : r ≠ r' then some (.onePartner ch i false s r r' h)
      else none
    | _ => none

theorem readEnds_lit (pos : 0 < q) (c : Lift.Clause A q K) :
    readEnds (Lift.lit c 0) (Lift.lit c 2) = some c := by
  cases c with
  | root => rfl
  | somePartner ch i b r p =>
    cases p with
    | first => rfl
    | step s =>
      change (if h : s.val < K then some (Lift.Clause.somePartner ch i b r (.step ⟨s.val, h⟩))
        else some (.somePartner ch i b r .last)) = _
      rw [dite_eq_left s.isLt]
    | last =>
      change (if h : K < K then some (Lift.Clause.somePartner ch i b r (.step ⟨K, h⟩))
        else some (.somePartner ch i b r .last)) = _
      rw [dite_eq_right (lt_irrefl K)]
  | onePartner ch i b r s t h =>
    cases b with
    | false =>
      change (if h' : r ≠ r then some (Lift.Clause.onePartner ch i true s r r h')
        else if h' : s ≠ t then some (.onePartner ch i false r s t h')
        else none) = _
      rw [dite_eq_right (not_not.mpr rfl), dite_eq_left h]
    | true =>
      change (if h' : s ≠ t then some (Lift.Clause.onePartner ch i true r s t h')
        else if h' : r ≠ r then some (.onePartner ch i false s r r h')
        else none) = _
      rw [dite_eq_left h]
  | sameColor => rfl
  | sameValue => rfl
  | row c r =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rfl

theorem distinct (A : ThreeCNF) (q M : ℕ) (pos : 0 < q) :
    Function.Injective (lift q M A).clause := by
  intro c d eq
  have first := (List.cons.inj eq).1
  have last := (List.cons.inj (List.cons.inj (List.cons.inj eq).2).2).1
  apply Option.some.inj
  rw [← readEnds_lit pos c, ← readEnds_lit pos d]
  exact congrArg₂ readEnds first last

#print axioms readEnds_lit
#print axioms distinct
end Trim173
