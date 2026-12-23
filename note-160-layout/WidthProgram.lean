import Shared.Complexity.Definitions.WordRAM

/-!
# A fixed textbook Word RAM reads the parity of its width

The registers start at zero. Set register 0 to one and subtract it from
untouched register 1, leaving the all-ones word in register 0. Load three
into register 1, reduce register 0 modulo three, and print. No instruction
accesses input, data memory, or the random word stream.
-/

namespace SizeDepth.WidthProgram
open Complexity.WordRAM

def program : Program :=
  [.const 0 1, .op .sub 0 1 0, .const 1 3, .op .mod 0 0 1, .print 0]

theorem residue (w : Nat) : (2^w - 1) % 3 = w % 2 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have pos := Nat.two_pow_pos w
    rw [Nat.pow_succ, show 2^w * 2 - 1 = (2^w - 1)*2 + 1 by omega,
      Nat.add_mod, Nat.mul_mod, ih, Nat.add_mod w 1 2]
    rcases Nat.mod_two_eq_zero_or_one w with h|h <;> rw [h] <;> rfl

theorem word_result (w : Nat) (hw : 2 ≤ w) :
    (((0 : BitVec w) - BitVec.ofNat w 1) % BitVec.ofNat w 3).toNat = w % 2 := by
  have big : 4 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  rw [BitVec.toNat_umod,BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    show (0 : BitVec w).toNat = 0 by rfl, Nat.add_zero,
    Nat.mod_eq_of_lt (by omega : 1 < 2^w),Nat.mod_eq_of_lt (by omega : 3 < 2^w),
    Nat.mod_eq_of_lt (by omega : 2^w-1 < 2^w),residue]

theorem outputs (w : Nat) (hw : 2 ≤ w) (x : List Nat) :
    program.Outputs w x [] [w % 2] 5 := by
  constructor
  · exact Nat.le_refl 5
  · change [(((0 : BitVec w) - BitVec.ofNat w 1) % BitVec.ofNat w 3).toNat] = [w % 2]
    rw [word_result w hw]

theorem stable (w : Nat) (x : List Nat) (t : Nat) :
    program.run w x [] (5+t) = program.run w x [] 5 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.add_succ,Program.run,ih]
    rfl

theorem outputs_after (w : Nat) (hw : 2 ≤ w) (x : List Nat) (t : Nat) (ht : 5 ≤ t) :
    program.Outputs w x [] [w % 2] t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  unfold Program.Outputs
  rw [stable]
  exact outputs w hw x

theorem no_memory (w : Nat) (x : List Nat) : program.UsesSpace w x [] 0 := by
  intro t i _
  match t with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | k + 5 => rw [Nat.add_comm k,stable]; rfl

#print axioms outputs
#print axioms outputs_after
#print axioms no_memory

end SizeDepth.WidthProgram
