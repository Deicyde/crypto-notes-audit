import Std

namespace Lift181

/-- This is the postprocessing in NamedClass.lean. The replay checks the text. -/
def negate (r : List Nat) : List Nat := (List.range r.length).map fun k => k.pred * r.getD k 0

theorem same_length (r : List Nat) : (negate r).length = r.length := by simp [negate]

theorem entry (r : List Nat) (k : Nat) (hk : k < r.length) :
    (negate r).getD k 0 = k.pred * r.getD k 0 := by
  simp [negate, List.getD_eq_getElem?_getD, List.getElem?_range hk]

theorem opposite (r : List Nat) (k : Nat) (pos : 0 < k) (hk : k < r.length) :
    (r.getD k 0 + (negate r).getD k 0) % k = 0 := by
  rw [entry r k hk, Nat.add_comm, ← Nat.succ_mul, Nat.succ_pred_eq_of_pos pos, Nat.mul_mod_right]

/-- Feed in the step sum before passage to the quotient, using the signed convention
    of the proof. A multiple of the shift contribution at a missing coordinate is zero. -/
theorem exact_print (r : List Nat) (k a shift inv : Nat) (pos : 0 < k) (hk : k < r.length)
    (missing : shift % k = 0) (coordinate : (inv + r.getD k 0) % k = (a * shift) % k) :
    (negate r).getD k 0 % k = inv % k := by
  rw [Nat.mul_mod,missing,Nat.mul_zero,Nat.zero_mod] at coordinate
  have h := opposite r k pos hk
  calc
    _ = ((inv + r.getD k 0) % k + (negate r).getD k 0) % k := by rw [coordinate,Nat.zero_add]
    _ = (inv + (r.getD k 0 + (negate r).getD k 0)) % k := by rw [Nat.mod_add_mod,Nat.add_assoc]
    _ = _ := by rw [← Nat.add_mod_mod, h, Nat.add_zero]

#print axioms same_length
#print axioms entry
#print axioms opposite
#print axioms exact_print
end Lift181
