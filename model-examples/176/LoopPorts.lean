import Std

/-!
Note 176, specialized to the origin of a Margulis graph with side at least two.
Four edges cross the singleton cut. The other four ports come in two loop pairs.
The two Boolean address labels denote any two distinct addresses. This is an
independent specialization, not an import of the Mathlib development.
-/

namespace LoopPorts

-- The four crossing ports read common addresses in both selected equations.
-- Only their parity is needed. Each loop uses two ports and one table.
structure Table where
  crossing : Bool
  first : Bool → Bool
  second : Bool → Bool

def portSum (y : Table) (a b c d : Bool) : Bool :=
  y.crossing ^^ y.first a ^^ y.first b ^^ y.second c ^^ y.second d

theorem same_addresses (y : Table) (a c : Bool) :
    portSum y a a c c = y.crossing := by
  unfold portSum
  cases y.crossing <;> cases y.first a <;> cases y.second c <;> decide

-- Each equation in the original family ignores every loop entry.
theorem cut_unsolvable :
    ¬ ∃ y : Table, y.crossing = false ∧ y.crossing = true := by
  rintro ⟨y, a, b⟩
  simp [a] at b

-- Each table entry is zero except for the second address of the first loop.
def witness : Table := ⟨false, id, fun _ => false⟩

theorem ports_solvable :
    ∃ y : Table, portSum y false false false false = false ∧
      portSum y false true false false = true :=
  ⟨witness, rfl, rfl⟩

-- Within the port family itself, two equations with the same addresses
-- and opposite targets are inconsistent. Changing just one address gives
-- the solvable pair above. Both pairs have the same loop-erased equations.
theorem ports_same_address_unsolvable :
    ¬ ∃ y : Table, portSum y false false false false = false ∧
      portSum y false false false false = true := by
  rintro ⟨y, a, b⟩
  simp [a] at b

-- The second sum cannot be a function of the crossing parity alone.
theorem changes_when_only_loop_changes :
    ∃ y z : Table, y.crossing = z.crossing ∧ y.second = z.second ∧
      y.first false = z.first false ∧
      portSum y false true false false ≠ portSum z false true false false :=
  ⟨witness, ⟨false, fun _ => false, fun _ => false⟩, rfl, rfl, rfl, by decide⟩

#print axioms same_addresses
#print axioms cut_unsolvable
#print axioms ports_solvable
#print axioms ports_same_address_unsolvable
#print axioms changes_when_only_loop_changes

end LoopPorts
