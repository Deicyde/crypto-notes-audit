namespace RamLinearTime.Budget
open Complexity.WordRAM

/-- Read the deadline from word 1. Compare with 255, which becomes
    the largest word when there are fewer than eight bits. -/
def fast : Machine :=
  ⟨[.const 0 1, .input 1 0, .const 2 255, .op .less 3 2 1, .print 3], 1⟩

private theorem threshold_word {w t : ℕ} (fit : t < 2 ^ w) :
    BitVec.ofNat w 255 < BitVec.ofNat w t ↔ 256 ≤ t := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  by_cases wide : 8 ≤ w
  · have full : 255 < 2 ^ w :=
      lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) wide)
    rw [Nat.mod_eq_of_lt full]
    omega
  · have small : w < 8 := Nat.lt_of_not_le wide
    have last : 255 % 2 ^ w + 1 = 2 ^ w ∧ 2 ^ w ≤ 256 := by
      interval_cases w <;> decide
    omega

theorem fast_iff (x : Input) (t : ℕ) (ht : t ≤ x.length ^ 2) (tail : List ℕ)
    (b : ℕ) (hb : 5 ≤ b) :
    fast.program.Outputs (fast.wordLength x.entries) (x.length :: t :: tail) []
      [if 256 ≤ t then 1 else 0] b := by
  let w := fast.wordLength x.entries
  have cap : x.length ^ 2 < 2 ^ w := by
    dsimp only [w]
    rw [Machine.wordLength, x.scale_eq, Nat.mul_comm, Nat.pow_mul]
    change x.length ^ 2 < (2 ^ (x.length.log2 + 1)) ^ 2
    have room : x.length + 1 ≤ 2 ^ (x.length.log2 + 1) := Nat.lt_log2_self
    nlinarith [Nat.pow_le_pow_left room 2]
  have one : 1 < 2 ^ w := by
    have two : 2 ≤ x.length := x.two_le
    have le : x.length ≤ x.length ^ 2 := Nat.le_self_pow two_ne_zero _
    omega
  have addr : (BitVec.ofNat w 1).toNat = 1 := Nat.mod_eq_of_lt one
  have value : (Op.less.eval (BitVec.ofNat w 255)
      (BitVec.ofNat w ((x.length :: t :: tail).getD (BitVec.ofNat w 1).toNat 0))).toNat =
      if 256 ≤ t then 1 else 0 := by
    rw [addr]
    change (Op.less.eval (BitVec.ofNat w 255) (BitVec.ofNat w t)).toNat = _
    simp only [Op.eval, threshold_word (ht.trans_lt cap)]
    split
    · exact Nat.mod_eq_of_lt one
    · exact BitVec.toNat_zero
  refine Program.Outputs.mono (t := 5) ?_ hb
  exact ⟨Nat.le_refl 5, congrArg (fun a : ℕ => [a]) value⟩

#print axioms fast_iff
end RamLinearTime.Budget
