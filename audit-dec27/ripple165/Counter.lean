import Std
import Shared.Complexity.Definitions.WordRAM

/-!
One fixed 13-instruction library program. Its input starts with k.
The program increments a k-bit binary counter, one bit per memory cell.
Each bit change costs exactly seven steps including its branch.
-/
namespace Audit165.Ripple
open Complexity.WordRAM

def code : Program :=
  [.input 2 0, .const 1 1, .const 3 0,
   .op .xor 4 3 2, .jumpIfZero 4 12,
   .load 4 3, .jumpIfZero 4 10,
   .store 3 0, .op .add 3 3 1, .jumpIfZero 0 3,
   .store 3 1, .jumpIfZero 0 2,
   .print 1]

variable {w : Nat}

def Ready (k i : Nat) (c : Config w) : Prop :=
  c.pc = 3 ∧ c.reg 0 = 0 ∧ c.reg 1 = BitVec.ofNat w 1 ∧
    c.reg 2 = BitVec.ofNat w k ∧ c.reg 3 = BitVec.ofNat w i ∧ c.output = []

def step (x : List Nat) (c : Config w) : Config w :=
  match code[c.pc]? with
  | some op => op.exec x c
  | none => c

def seven (x : List Nat) (c : Config w) : Config w :=
  step x (step x (step x (step x (step x (step x (step x c))))))

theorem block (x : List Nat) (s : Nat) :
    code.run w x [] (s+7) = seven x (code.run w x [] s) := rfl

theorem setup (w k : Nat) (xs : List Nat) :
    Ready k 0 (code.run w (k :: xs) [] 3) ∧
      (code.run w (k :: xs) [] 3).mem = fun _ => 0 := by
  simp [Ready, code, Program.run, Instr.exec, Config.assign]

theorem distinct {k i : Nat} (fits : k < 2^w) (lt : i < k) :
    (BitVec.ofNat w i ^^^ BitVec.ofNat w k) ≠ (0 : BitVec w) := by
  intro e
  have eq := BitVec.xor_eq_zero_iff.mp e
  rw [BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans lt fits), Nat.mod_eq_of_lt fits] at eq
  omega

set_option maxHeartbeats 1500000
theorem set_bit {k i : Nat} (x : List Nat) {c : Config w}
    (fits : k < 2^w) (lt : i < k) (h : Ready k i c)
    (cell : c.mem (BitVec.ofNat w i) = 0) :
    Ready k 0 (seven x c) ∧ (seven x c).mem =
      fun a => if a = BitVec.ofNat w i then BitVec.ofNat w 1 else c.mem a := by
  obtain ⟨pc, z, o, limit, pos, out⟩ := h
  have ne : BitVec.ofNat w i ≠ BitVec.ofNat w k := fun eq => distinct fits lt (BitVec.xor_eq_zero_iff.mpr eq)
  simp [seven, step, code, Ready, Instr.exec, Op.eval, Config.assign,
    pc, z, o, limit, pos, out, cell, ne]

theorem clear_bit {k i : Nat} (x : List Nat) {c : Config w}
    (fits : k < 2^w) (lt : i < k) (h : Ready k i c)
    (cell : c.mem (BitVec.ofNat w i) = BitVec.ofNat w 1) :
    Ready k (i+1) (seven x c) ∧ (seven x c).mem =
      fun a => if a = BitVec.ofNat w i then 0 else c.mem a := by
  obtain ⟨pc, z, o, limit, pos, out⟩ := h
  have ne : BitVec.ofNat w i ≠ BitVec.ofNat w k := fun eq => distinct fits lt (BitVec.xor_eq_zero_iff.mpr eq)
  have posw : 0 < w := by
    by_cases zero : w = 0
    · rw [zero] at fits; simp at fits; omega
    · omega
  simp [seven, step, code, Ready, Instr.exec, Op.eval, Config.assign,
    pc, z, o, limit, pos, out, cell, ne, Nat.ne_of_gt posw, BitVec.ofNat_add]

theorem finish (x : List Nat) {k : Nat} {c : Config w} (h : Ready k k c) (pos : 0 < w) :
    let d := step x (step x (step x c))
    d.pc = 13 ∧ d.output = [1] := by
  obtain ⟨pc, z, o, limit, cursor, out⟩ := h
  have one : (BitVec.ofNat w 1).toNat = 1 := BitVec.toNat_one pos
  simp [step, code, Instr.exec, Op.eval, Config.assign, pc, o, limit, cursor, out, one]

def delay (i : Nat) := 14 * (2^i - 1)

theorem recurrence (i : Nat) : delay (i+1) = delay i + 7 + delay i + 7 := by
  unfold delay
  rw [Nat.pow_succ]
  have := Nat.two_pow_pos i
  omega

/-- When the first i bits start clear, a carry reaches i after exactly
delay i steps. At that point all memory is back in its original state. -/
theorem carry (w k : Nat) (x : List Nat) (fits : k < 2^w) (i : Nat) (le : i ≤ k)
    (s : Nat) (start : Ready k 0 (code.run w x [] s))
    (empty : ∀ j < i, (code.run w x [] s).mem (BitVec.ofNat w j) = 0) :
    Ready k i (code.run w x [] (s+delay i)) ∧
      (code.run w x [] (s+delay i)).mem = (code.run w x [] s).mem := by
  induction i generalizing s with
  | zero => exact ⟨start, rfl⟩
  | succ i ih =>
    have ilt : i < k := le
    obtain ⟨atI, same⟩ := ih (by omega) s start (fun j lt => empty j (by omega))
    have cell : (code.run w x [] (s+delay i)).mem (BitVec.ofNat w i) = 0 := by
      rw [same]; exact empty i (by omega)
    have first := set_bit x fits ilt atI cell
    rw [← block, same] at first
    obtain ⟨beginAgain, written⟩ := first
    have below : ∀ j < i,
        (code.run w x [] (s+delay i+7)).mem (BitVec.ofNat w j) = 0 := by
      intro j hj
      have ne : BitVec.ofNat w j ≠ BitVec.ofNat w i := fun eq =>
        distinct (Nat.lt_trans ilt fits) hj (BitVec.xor_eq_zero_iff.mpr eq)
      simp only [written, ite_eq_right ne]
      exact empty j (by omega)
    obtain ⟨atIAgain, sameAgain⟩ := ih (by omega) _ beginAgain below
    have one : (code.run w x [] (s+delay i+7+delay i)).mem (BitVec.ofNat w i) = BitVec.ofNat w 1 := by
      simp only [sameAgain, written, ite_true]
    have second := clear_bit x fits ilt atIAgain one
    rw [← block, sameAgain, written] at second
    rw [show s+delay (i+1) = s+delay i+7+delay i+7 by rw [recurrence]; omega]
    refine ⟨second.1, ?_⟩
    rw [second.2]
    funext a
    by_cases eq : a = BitVec.ofNat w i
    · rw [eq, ite_eq_left rfl, empty i (by omega)]
    · simp only [ite_eq_right eq]

theorem stationary {x : List Nat} {s t : Nat} (le : s ≤ t)
    (h : code.length ≤ (code.run w x [] s).pc) :
    code.run w x [] t = code.run w x [] s := by
  induction le with
  | refl => rfl
  | step _ ih => rw [Program.run, ih, List.getElem?_eq_none h]

theorem exact_time {k w : Nat} (pos : 0 < w) (fits : k < 2^w) (xs : List Nat) (t : Nat) :
    code.Outputs w (k :: xs) [] [1] t ↔ 3 + delay k + 3 ≤ t := by
  let x := k :: xs
  let s := 3 + delay k
  obtain ⟨init, blank⟩ := setup w k xs
  have ck : Ready k k (code.run w x [] s) :=
    (carry w k x fits k (Nat.le_refl _) 3 init (by intro j _; rw [show (code.run w x [] 3).mem = _ from blank])).1
  have last : (code.run w x [] (s+3)).pc = 13 ∧
      (code.run w x [] (s+3)).output = [1] := finish x ck pos
  have before : (code.run w x [] (s+2)).pc = 12 := by
    change (step x (step x (code.run w x [] s))).pc = 12
    have at_print (c : Config w) (h : Ready k k c) : (step x (step x c)).pc = 12 := by
      obtain ⟨pc, _, _, limit, cursor, _⟩ := h
      simp [step, code, Instr.exec, Config.assign, Op.eval, pc, cursor, limit]
    exact at_print _ ck
  change code.Outputs w x [] [1] t ↔ s+3 ≤ t
  have len : code.length = 13 := rfl
  constructor
  · intro out
    apply Nat.le_of_not_lt
    intro lt
    have still := stationary (by omega : t ≤ s+2) out.1
    have halt := out.1
    rw [← still, before, len] at halt
    omega
  · intro lo
    have halted : code.length ≤ (code.run w x [] (s+3)).pc := by rw [last.1, len]; exact Nat.le_refl _
    unfold Program.Outputs
    rw [stationary lo halted]
    exact ⟨halted, last.2⟩

theorem power_pair {w a : Nat} (ha : 4 ≤ a) (fits : a < 2^w) (xs : List Nat) :
    ¬ code.Outputs w ((a-3)::xs) [] [1] (2^a) ∧
    code.Outputs w ((a-3)::xs) [] [1] (2*2^a) := by
  have pos : 0 < w := by
    by_cases zero : w = 0
    · rw [zero] at fits; simp at fits; omega
    · omega
  have ok : a-3 < 2^w := by omega
  rw [exact_time pos ok, exact_time pos ok]
  have bound : 2 ≤ 2^(a-3) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ a-3)
  have split : 2^a = 2^(a-3)*8 := by
    rw [show 8 = 2^3 by decide, ← Nat.pow_add, Nat.sub_add_cancel (by omega : 3 ≤ a)]
  unfold delay
  omega

#print axioms setup
#print axioms set_bit
#print axioms clear_bit
#print axioms finish
#print axioms carry
#print axioms exact_time
#print axioms power_pair
end Audit165.Ripple
