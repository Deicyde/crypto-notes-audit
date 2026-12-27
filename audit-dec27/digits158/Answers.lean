import Machine

namespace RangeAvoidance.Stack

abbrev Oracle := List Bool → Bool
def EqualThrough (A B : Oracle) (q : Nat) : Prop := ∀ x : List Bool, x.length ≤ q → A x = B x

/-- Every operation adds at most one bit to the pending oracle query. -/
theorem grow (S : State) (b : Bool) (op : Nat) : (step b S op).2.1.length ≤ S.2.1.length + 1 := by
  unfold step
  repeat' split
  all_goals simp

theorem stable {A B : Oracle} {q : Nat} (same : EqualThrough A B q)
    (ops : List Nat) (S : State) (room : S.2.1.length + ops.length ≤ q+1) :
    run A ops S = run B ops S := by
  induction ops generalizing S with
  | nil => rfl
  | cons op ops ih =>
    rw [List.length_cons] at room
    change run A ops (step (A S.2.1) S op) = run B ops (step (B S.2.1) S op)
    rw [same S.2.1 (by omega)]
    exact ih _ (by have := grow S (B S.2.1) op; omega)

/-- Includes arbitrary opcode lists and malformed stack programs. -/
theorem bounded {A B : Oracle} (s : Nat) (same : EqualThrough A B (4*s))
    (ops addresses : List Nat) (x : List Bool) (short : ops.length ≤ 4*s+1) :
    result A ops addresses x = result B ops addresses x := by
  unfold result
  rw [stable same ops _ (by simpa using short)]

theorem empty_moves (A : Oracle) (n : Nat) (args : List Bool) (rest : List Bool × List Nat) :
    run A (List.replicate n 2) ([],args,rest) = ([],List.replicate n false ++ args,rest) := by
  induction n generalizing args with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change run A (List.replicate n 2) ([],false :: args,rest) = _
    rw [ih, List.replicate_succ', List.append_assoc]
    rfl

/-- 4s moves followed by one query attain the bound. -/
def lastQuery (s : Nat) : List Nat := List.replicate (4*s) 2 ++ [3]

theorem endpoint (A : Oracle) (s : Nat) (addresses : List Nat) (x : List Bool) :
    (lastQuery s).length = 4*s+1 ∧ (∀ op ∈ lastQuery s, op < 20) ∧
    result A (lastQuery s) addresses x = A (List.replicate (4*s) false) := by
  refine ⟨by simp [lastQuery], ?_, ?_⟩
  · intro op h
    simp [lastQuery] at h
    omega
  · unfold result lastQuery
    rw [run_append, empty_moves, List.append_nil]
    rfl

def target (s : Nat) (A : Oracle) := A (List.replicate (4*s+1) false)

/-- Each fixed oracle has a padded constant program. -/
theorem pointwise (s : Nat) (A : Oracle) :
    ∃ ops : List Nat, ops.length = 4*s+1 ∧ (∀ op ∈ ops, op < 20) ∧
      ∀ addresses x, result A ops addresses x = target s A := by
  refine ⟨(if target s A then 5 else 4) :: List.replicate (4*s) 0, by simp, ?_, ?_⟩
  · intro op h
    split at h <;> simp at h <;> omega
  · intro addresses x
    unfold result
    rw [show ∀ (v : Nat) (l : List Nat), v :: l = [v] ++ l from fun _ _ => rfl, run_append, run_idle]
    cases target s A <;> simp [run,step,gateValue] <;> decide

/-- Even on a single fixed input no one program of that length works for all oracles. -/
theorem no_common (s : Nat) (ops addresses : List Nat) (x : List Bool) (short : ops.length ≤ 4*s+1) :
    ¬∀ A : Oracle, result A ops addresses x = target s A := by
  let A : Oracle := fun _ => false
  let B : Oracle := fun y => decide (y.length = 4*s+1)
  have same : EqualThrough A B (4*s) := by
    intro y hy
    simp [A, B, show y.length ≠ 4*s+1 by omega]
  intro all
  have h := bounded s same ops addresses x short
  rw [all A, all B] at h
  simp [target,A,B] at h

#print axioms grow
#print axioms stable
#print axioms bounded
#print axioms empty_moves
#print axioms endpoint
#print axioms pointwise
#print axioms no_common
end RangeAvoidance.Stack
