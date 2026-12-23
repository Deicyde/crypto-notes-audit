import Bisection.Certificate.Program

/-! Reproduce just the first saved red state of Note 216. Use statements about the
decoded value and the Boolean check, independent of the interpreter generating it. -/

namespace Bisection.Certificate
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- Same first iteration and first save as runRounds true storedRounds.
store redPrefix58 := runRounds true [1]

-- Table.value x z uses row 448+x+z and digit 176-x, in units of 2^(-40).
noncomputable def atOne58 (A : Table) : Nat := digit (A.rows.row 512) 144
noncomputable def mass58 (n : Nat) : Nat := atOne58 ((State.load redPrefix58 n).mass 5)

theorem generated58 : redPrefix58 = runRounds true [1] := by decide +kernel
theorem exact58 : mass58 1 = 8186470865 := by decide +kernel
theorem empty58 : State.load redPrefix58 0 = [] := rfl
theorem positive58 : 0 < mass58 1 := by decide +kernel
theorem fromPins58 : atOne58 (pinnedTable true) = mass58 1 + 8 := by decide +kernel
theorem round58 :
    exceeds (nextTails true (.load redPrefix58 0) (.load redPrefix58 0))
      (.load redPrefix58 0) (.load redPrefix58 1) 1000000 = true := by decide +kernel

#print axioms generated58
#print axioms exact58
#print axioms empty58
#print axioms positive58
#print axioms fromPins58
#print axioms round58
end Bisection.Certificate
