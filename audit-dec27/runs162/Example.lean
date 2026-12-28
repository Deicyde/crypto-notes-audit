import Transfer

namespace Runs162
open RamSpace.LogarithmicCost

def singleton (z : ℤ) : Program := [.const z 1]

theorem admissible (z : ℤ) (f : Layout) (x : List Bool) :
    separated (fun a => a = z) f ∧ within (fun a => a = z) (singleton z) x 1 := by
  refine ⟨fun a b ha hb _ => ha.trans hb.symm, ?_⟩
  intro j hj i fetch
  obtain rfl : j = 0 := by omega
  change some (Instruction.const z 1) = some i at fetch
  cases fetch
  rfl

theorem actual (z : ℤ) (nz : z ≠ 0) (x : List Bool) :
    let a := step (singleton z) x start
    a.pc = 1 ∧ a.time = 1 ∧ a.X 0 = 0 := by
  refine ⟨rfl,rfl,?_⟩
  exact Function.update_of_ne (Ne.symm nz) _ _

theorem circular (z : ℤ) (nz : z ≠ 0) (x : List Bool) (f : Layout) :
    let b := circle f (singleton z) x start
    b.pc = 1 ∧ b.time = 1 ∧ (0 < b.X 0 ↔ f 0 = f z) := by
  refine ⟨rfl, rfl, ?_⟩
  change 0 < (if f 0 = f z then Function.update (0 : ℤ → ℤ) z 1 z
    else Function.update (0 : ℤ → ℤ) z 1 0) ↔ _
  rw [Function.update_self, Function.update_of_ne (Ne.symm nz)]
  change 0 < (if f 0 = f z then (1 : ℤ) else 0) ↔ _
  split <;> simp_all

theorem primeTest (z m : ℤ) (nz : z ≠ 0) (x : List Bool) :
    (0 < (circle (fun a => a % m) (singleton z) x start).X 0) ↔ m ∣ z := by
  rw [(circular z nz x _).2.2]
  rw [Int.zero_emod, Int.dvd_iff_emod_eq_zero]
  exact eq_comm

theorem rejects (z : ℤ) (nz : z ≠ 0) : Decides (singleton z) ∅ (fun _ => 1) := by
  intro x
  have a := actual z nz x
  refine ⟨1, le_of_eq a.1.symm, le_of_eq a.2.1, ?_⟩
  change (0 < (step (singleton z) x start).X 0 ↔ False)
  simp [a.2.2]

#print axioms admissible
#print axioms actual
#print axioms circular
#print axioms primeTest
#print axioms rejects
end Runs162
