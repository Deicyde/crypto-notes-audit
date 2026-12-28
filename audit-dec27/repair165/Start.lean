import Interface
namespace Widen
variable {n W : Nat}

abbrev bits (n : Nat) := n.log2 + 1

theorem shift_exact (nn : n < 2^W) (i : Nat) :
    (BitVec.ofNat W (n >>> i) >>> (1 : BitVec W).toNat) = BitVec.ofNat W (n >>> (i+1)) := by
  by_cases pos : 0 < W
  · have hi := Nat.lt_of_le_of_lt (Nat.shiftRight_le n i) nn
    have hj := Nat.lt_of_le_of_lt (Nat.shiftRight_le n (i+1)) nn
    have one : (1 : BitVec W).toNat = 1 := BitVec.toNat_one pos
    rw [BitVec.toNat_eq, BitVec.toNat_ushiftRight, one, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, Nat.shiftRight_add]
  · have z : W = 0 := by omega
    subst W
    exact Subsingleton.elim _ _

theorem remaining (pos : 0 < n) (nn : n < 2^W) (i : Nat) :
    (0 : BitVec W) < BitVec.ofNat W (n >>> i) ↔ i < bits n := by
  have hi := Nat.lt_of_le_of_lt (Nat.shiftRight_le n i) nn
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
  change 0 < n >>> i ↔ i < bits n
  rw [Nat.shiftRight_eq_div_pow, Nat.div_pos_iff, ← Nat.le_log2 (by omega)]
  exact ⟨fun z => Nat.lt_succ_of_le z.2, fun z => ⟨Nat.two_pow_pos _, Nat.le_of_lt_succ z⟩⟩

theorem finished (pos : 0 < n) (nn : n < 2^W) (i : Nat) :
    BitVec.ofNat W (n >>> i) = 0 ↔ bits n ≤ i := by
  rw [← Nat.not_lt, ← remaining pos nn, BitVec.lt_def, BitVec.toNat_eq]
  change _ = 0 ↔ ¬ 0 < _
  omega

theorem mod_cell (w a : Nat) : BitVec.ofNat w (a % 2^w) = BitVec.ofNat w a := by
  rw [BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]

theorem iter_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    iterate165 f (a+b) x = iterate165 f b (iterate165 f a x) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, iterate165, iterate165, ih]

#print axioms shift_exact
#print axioms remaining
#print axioms finished
end Widen
