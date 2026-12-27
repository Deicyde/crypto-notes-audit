import Counter

/-!
Compare against the ripple clock without running it or overflowing a word.
A register can hold floor((t+8)/14) even when it cannot hold t+8.
-/

namespace Audit165.Ripple
open Complexity.WordRAM

def check : Program :=
  [.const 1 1, .input 2 1, .const 3 2, .input 4 3,
   .const 5 14, .op .div 6 2 5, .op .mod 7 2 5,
   .const 8 5, .op .less 9 8 7, .op .add 10 6 9,
   .op .shiftRight 11 10 4, .op .less 12 0 11, .print 12]

def score {w : Nat} (t : BitVec w) : BitVec w :=
  t / BitVec.ofNat w 14 +
   (if BitVec.ofNat w 5 < t % BitVec.ofNat w 14 then 1 else 0)

def result {w : Nat} (t k : BitVec w) : BitVec w :=
  if 0 < score t >>> k.toNat then 1 else 0

theorem run_check {w : Nat} (room : 14 < 2^w) (n t k : Nat) (rest : List Nat) :
    check.Outputs w (n::t::k::rest) []
      [(result (BitVec.ofNat w t) (BitVec.ofNat w k)).toNat] 13 := by
  have one : 1 < 2^w := by omega
  have two : 2 < 2^w := by omega
  simp [Program.Outputs, check, Program.run, Instr.exec, Config.assign, Op.eval,
    Nat.mod_eq_of_lt one, Nat.mod_eq_of_lt two, result, score]

theorem quotient {w : Nat} (room : 14 < 2^w) (t : BitVec w) :
    (score t).toNat = (t.toNat + 8) / 14 := by
  have pos : 0 < w := by
    by_cases hw : w = 0
    · rw [hw] at room; contradiction
    · omega
  have cond : (BitVec.ofNat w 5 < t % BitVec.ofNat w 14) ↔ 5 < t.toNat % 14 := by
    rw [BitVec.lt_def, BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt room, Nat.mod_eq_of_lt (by omega : 5 < 2^w)]
  have fits := t.isLt
  rw [score, BitVec.toNat_add, BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt room]
  split
  · rename_i h
    have := cond.mp h
    erw [BitVec.toNat_one pos, Nat.mod_eq_of_lt (by omega : t.toNat / 14 + 1 < 2^w)]
    omega
  · rename_i h
    have := mt cond.mpr h
    erw [BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : t.toNat / 14 + 0 < 2^w)]
    omega

theorem right_answer {w t k : Nat} (room : 14 < 2^w) (ht : t < 2^w) (hk : k < 2^w) :
    (result (BitVec.ofNat w t) (BitVec.ofNat w k)).toNat =
      if 3 + delay k + 3 ≤ t then 1 else 0 := by
  have pos : 0 < w := by
    by_cases hw : w = 0
    · rw [hw] at room; contradiction
    · omega
  have cond : (0 < score (BitVec.ofNat w t) >>> (BitVec.ofNat w k).toNat) ↔
      3 + delay k + 3 ≤ t := by
    rw [BitVec.lt_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, quotient room,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hk]
    change 1 ≤ ((t+8)/14) / 2^k ↔ _
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), Nat.one_mul, Nat.le_div_iff_mul_le (by decide : 0 < 14)]
    have := Nat.two_pow_pos k
    unfold delay
    omega
  unfold result
  split
  · rename_i h
    rw [ite_eq_left (cond.mp h)]
    exact BitVec.toNat_one pos
  · rename_i h
    rw [ite_eq_right (mt cond.mpr h)]
    rfl

/-- The longer word is used only by the checker. The input to the original
counter can have a different word length v. The suffix is arbitrary. -/
theorem verifies {v w n t k : Nat} (room : 14 < 2^w) (ht : t < 2^w) (hk : k < 2^w)
    (pos : 0 < v) (sourceFits : k < 2^v) (xs rest : List Nat) :
    (check.Outputs w (n::t::k::rest) [] [1] 13 ∨ check.Outputs w (n::t::k::rest) [] [0] 13) ∧
    (code.Outputs v (k::xs) [] [1] t ↔ check.Outputs w (n::t::k::rest) [] [1] 13) := by
  have out := run_check room n t k rest
  rw [right_answer room ht hk] at out
  rw [exact_time pos sourceFits]
  by_cases h : 3 + delay k + 3 ≤ t
  · rw [ite_eq_left h] at out
    exact ⟨.inl out, fun _ => out, fun _ => h⟩
  · rw [ite_eq_right h] at out
    refine ⟨.inr out, fun bad => False.elim (h bad), fun bad => ?_⟩
    have eq := out.2.symm.trans bad.2
    contradiction

/-- The verifier can in fact read every argument, including the final
test name, even though its code only needs the deadline and the first word. -/
theorem room_for {n d : Nat} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    n^d + n + 3 < 2^(d * (n.log2+1)) ∧ 14 < 2^(d * (n.log2+1)) := by
  let b := 2^(n.log2+1)
  have lt : n < b := Nat.lt_log2_self
  have four : 4 ≤ b := by
    by_cases two : n = 2
    · subst n; decide
    · omega
  rw [Nat.mul_comm d, Nat.pow_mul]
  have size : 16 ≤ b^d := Nat.le_trans (Nat.pow_le_pow_left four 2)
    (Nat.pow_le_pow_right (by omega : b > 0) hd)
  refine ⟨?_, Nat.lt_of_lt_of_le (by decide : 14 < 16) size⟩
  change n^d + n + 3 < b^d
  clear size
  induction hd with
  | refl =>
    by_cases eq : n = 2
    · subst n; decide
    have lower : (n+1)^2 ≤ b^2 := Nat.pow_le_pow_left lt 2
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at lower
    rw [Nat.pow_two]
    omega
  | @step e _ ih =>
    have a := Nat.mul_lt_mul_of_pos_right ih (by omega : 0 < n)
    have h := Nat.mul_le_mul_left (b^e) (Nat.le_of_lt lt)
    have p := Nat.le_mul_of_pos_right (n+3) (by omega : 0 < n)
    rw [Nat.add_assoc, Nat.add_mul] at a
    rw [Nat.pow_succ, Nat.pow_succ]
    omega

theorem after_thirteen {w : Nat} (x y : List Nat) {t : Nat} (long : 13 ≤ t)
    (halt : check.length ≤ (check.run w x [] 13).pc) :
    check.Outputs w x [] y t ↔ check.Outputs w x [] y 13 := by
  have same : check.run w x [] t = check.run w x [] 13 := by
    induction long with
    | refl => rfl
    | step _ ih => rw [Program.run, ih, List.getElem?_eq_none halt]
  unfold Program.Outputs
  rw [same]

/-- Any nonzero certificate length gives the time budget for this verifier.
The certificate and the test name never influence the comparison. -/
theorem full_check {n d t k m : Nat} (hn : 2 ≤ n) (hd : 2 ≤ d) (ht : t ≤ n^d)
    (hk : k < n) (hm : 1 ≤ m) (xs rest : List Nat) :
    let v := n.log2+1
    let w := d * v
    (check.Outputs w (n::t::k::rest) [] [1] (13*m) ∨ check.Outputs w (n::t::k::rest) [] [0] (13*m)) ∧
    (code.Outputs v (k::xs) [] [1] t ↔ check.Outputs w (n::t::k::rest) [] [1] (13*m)) := by
  dsimp only
  obtain ⟨big, room⟩ := room_for hn hd
  have fit : k < 2^(n.log2+1) := Nat.lt_trans hk Nat.lt_log2_self
  have halt := (run_check room n t k rest).1
  rw [after_thirteen _ [1] (by omega : 13 ≤ 13*m) halt, after_thirteen _ [0] (by omega : 13 ≤ 13*m) halt]
  exact verifies room (by omega) (by omega) (Nat.succ_pos _) fit xs rest

#print axioms run_check
#print axioms quotient
#print axioms right_answer
#print axioms verifies
#print axioms room_for
#print axioms full_check
end Audit165.Ripple
