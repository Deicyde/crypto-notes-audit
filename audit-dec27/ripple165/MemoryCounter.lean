import RamLinearTime.Definitions.InMemory

/-!
A fixed in-memory program for the two-clock test. Unlike a library
program, this machine starts with the length in register zero and the
input in memory. Register five stays zero. The first two instructions
read the bit count and erase its old memory cell. Four steps of setup
and two final steps bring the counter to the accept instruction, which
does not cost a step. All memory accesses in the loop use the actual
in-memory load and store instructions.
-/

noncomputable section
namespace Audit165.MemoryRipple
open RamLinearTime RamLinearTime.InMemory

def code : Program :=
  [.load 2 5, .store 5 5, .const 1 1, .const 3 0,
   .op .xor 4 3 2, .branchIfEq 4 5 13,
   .load 4 3, .branchIfEq 4 5 11,
   .store 3 5, .op .add 3 3 1, .branchIfEq 5 5 4,
   .store 3 1, .branchIfEq 5 5 3,
   .accept]

def source : Machine := ⟨code, 0⟩

theorem no_guesses (d : Nat) : Instr.guess d ∉ source.program := by
  simp [source, code]

variable {w : Nat}

def Ready (k i : Nat) (c : Config w) : Prop :=
  c.pc = 4 ∧ c.reg 5 = 0 ∧ c.reg 1 = BitVec.ofNat w 1 ∧
    c.reg 2 = BitVec.ofNat w k ∧ c.reg 3 = BitVec.ofNat w i

def step (c : Config w) : Config w := (code.fetch c).exec c

def seven (c : Config w) : Config w :=
  step (step (step (step (step (step (step c))))))

theorem block (x : Input) (s : Nat) :
    code.run w x [] (s+7) = seven (code.run w x [] s) := rfl

private theorem update_eq {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) :
    Function.update f k v = fun a => if a = k then v else f a := by
  funext a
  rw [Function.update_apply]

private theorem zero_tail (m i : Nat) : (List.replicate m (0 : Nat)).getD i 0 = 0 := by
  induction m generalizing i with
  | zero => cases i <;> rfl
  | succ m ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

set_option maxHeartbeats 1800000

theorem setup {k m : Nat} (x : Input) (entries : x.entries = k :: List.replicate m 0)
    (fits : k < 2^w) :
    Ready k 0 (code.run w x [] 4) ∧
      ∀ j < k, (code.run w x [] 4).mem (BitVec.ofNat w j) = 0 := by
  constructor
  · simp [Ready, code, Program.run, Program.fetch, Instr.exec, Config.assign,
      update_eq, List.getD_eq_getElem?_getD, entries]
  · intro j hj
    have stored : (code.run w x [] 4).mem =
        Function.update (fun i : BitVec w => BitVec.ofNat w (x.entries.getD i.toNat 0)) 0 0 := by
      simp [code, Program.run, Program.fetch, Instr.exec, Config.assign, update_eq,
        List.getD_eq_getElem?_getD]
    rw [stored, Function.update_apply]
    split
    · rfl
    · next ne =>
      rw [entries, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hj fits)]
      cases j with
      | zero => exact (ne rfl).elim
      | succ j =>
        change BitVec.ofNat w ((List.replicate m 0).getD j 0) = 0
        rw [zero_tail]
        rfl

theorem distinct {k i : Nat} (fits : k < 2^w) (lt : i < k) :
    (BitVec.ofNat w i ^^^ BitVec.ofNat w k) ≠ (0 : BitVec w) := by
  intro e
  have eq := BitVec.xor_eq_zero_iff.mp e
  rw [BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans lt fits), Nat.mod_eq_of_lt fits] at eq
  omega

theorem set_bit {k i : Nat} {c : Config w} (fits : k < 2^w) (lt : i < k) (h : Ready k i c)
    (cell : c.mem (BitVec.ofNat w i) = 0) :
    Ready k 0 (seven c) ∧ (seven c).mem =
      fun a => if a = BitVec.ofNat w i then BitVec.ofNat w 1 else c.mem a := by
  obtain ⟨pc, z, o, limit, pos⟩ := h
  have ne : BitVec.ofNat w i ≠ BitVec.ofNat w k := fun eq => distinct fits lt (BitVec.xor_eq_zero_iff.mpr eq)
  simp [seven, step, code, Ready, Program.fetch, List.getD_eq_getElem?_getD,
    Instr.exec, Op.eval, Config.assign, update_eq, pc, z, o, limit, pos, cell, ne]

theorem clear_bit {k i : Nat} {c : Config w} (fits : k < 2^w) (lt : i < k) (h : Ready k i c)
    (cell : c.mem (BitVec.ofNat w i) = BitVec.ofNat w 1) :
    Ready k (i+1) (seven c) ∧ (seven c).mem =
      fun a => if a = BitVec.ofNat w i then 0 else c.mem a := by
  obtain ⟨pc, z, o, limit, pos⟩ := h
  have ne : BitVec.ofNat w i ≠ BitVec.ofNat w k := fun eq => distinct fits lt (BitVec.xor_eq_zero_iff.mpr eq)
  have posw : 0 < w := by
    by_cases zero : w = 0
    · rw [zero] at fits; simp at fits; omega
    · omega
  simp [seven, step, code, Ready, Program.fetch, List.getD_eq_getElem?_getD,
    Instr.exec, Op.eval, Config.assign, update_eq, pc, z, o, limit, pos, cell, ne,
    Nat.ne_of_gt posw, BitVec.ofNat_add]

theorem finish {k : Nat} {c : Config w} (h : Ready k k c) :
    code.fetch (step (step c)) = .accept ∧ code.fetch (step c) ≠ .accept := by
  obtain ⟨pc, z, _, limit, cursor⟩ := h
  simp [step, code, Program.fetch, List.getD_eq_getElem?_getD, Instr.exec,
    Op.eval, Config.assign, update_eq, pc, z, limit, cursor]

def delay (i : Nat) := 14 * (2^i - 1)

theorem recurrence (i : Nat) : delay (i+1) = delay i + 7 + delay i + 7 := by
  unfold delay
  rw [Nat.pow_succ]
  have := Nat.two_pow_pos i
  omega

/-- When the first i bits start clear, a carry reaches i after exactly
delay i steps. At that point all memory is back in its original state. -/
theorem carry (w k : Nat) (x : Input) (fits : k < 2^w) (i : Nat) (le : i ≤ k)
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
    have first := set_bit fits ilt atI cell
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
    have second := clear_bit fits ilt atIAgain one
    rw [← block, sameAgain, written] at second
    rw [show s+delay (i+1) = s+delay i+7+delay i+7 by rw [recurrence]; omega]
    refine ⟨second.1, ?_⟩
    rw [second.2]
    funext a
    by_cases eq : a = BitVec.ofNat w i
    · rw [eq, ite_eq_left rfl, empty i (by omega)]
    · simp only [ite_eq_right eq]

theorem stationary {x : Input} {s t : Nat} (le : s ≤ t)
    (h : code.fetch (code.run w x [] s) = .accept) :
    code.run w x [] t = code.run w x [] s := by
  induction le with
  | refl => rfl
  | step _ ih => rw [Program.run, ih, h]; rfl

theorem exact_time {k m : Nat} (x : Input) (entries : x.entries = k :: List.replicate m 0)
    (fits : k < 2^w) (t : Nat) :
    code.fetch (code.run w x [] t) = .accept ↔ 4 + delay k + 2 ≤ t := by
  let s := 4 + delay k
  obtain ⟨init, blank⟩ := setup x entries fits
  have ck : Ready k k (code.run w x [] s) := (carry w k x fits k (Nat.le_refl _) 4 init blank).1
  have last : code.fetch (code.run w x [] (s+2)) = .accept := (finish ck).1
  have before : code.fetch (code.run w x [] (s+1)) ≠ .accept := (finish ck).2
  constructor
  · intro out
    apply Nat.le_of_not_lt
    intro lt
    have still := stationary (by omega : t ≤ s+1) out
    exact before (by rw [still]; exact out)
  · intro le
    rw [stationary le last]
    exact last

theorem power_pair {a n : Nat} (ha : 4 ≤ a) (lt : a < n) (x : Input)
    (entries : x.entries = (a-3) :: List.replicate (n-1) 0) :
    source.after x [] (2^a) ≠ .accept ∧ source.after x [] (2*2^a) = .accept := by
  have len : x.length = n := by unfold Input.length; rw [entries, List.length_cons, List.length_replicate]; omega
  let w := (source.factor + 1) * (x.length.log2 + 1)
  have ok : a-3 < 2^w := by
    have width : w = x.length.log2 + 1 := Nat.one_mul _
    rw [width]
    exact Nat.lt_trans (by omega) Nat.lt_log2_self
  change (¬ code.fetch (code.run w x [] (2^a)) = .accept) ∧
    code.fetch (code.run w x [] (2*2^a)) = .accept
  rw [exact_time x entries ok, exact_time x entries ok]
  have bound : 2 ≤ 2^(a-3) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ a-3)
  have split : 2^a = 2^(a-3)*8 := by
    rw [show 8 = 2^3 by decide, ← Nat.pow_add, Nat.sub_add_cancel (by omega : 3 ≤ a)]
  unfold delay
  omega

theorem exists_input {a n : Nat} (ha : 4 ≤ a) (lt : a < n) :
    ∃ x : Input, x.length = n ∧ source.after x [] (2^a) ≠ .accept ∧
      source.after x [] (2*2^a) = .accept := by
  let xs := (a-3) :: List.replicate (n-1) 0
  have len : xs.length = n := by simp only [xs, List.length_cons, List.length_replicate]; omega
  have small : ∀ b ∈ xs, b < xs.length := by
    intro b hb
    simp only [xs, List.mem_cons, List.mem_replicate] at hb
    omega
  let x : Input := ⟨xs, by omega, small⟩
  exact ⟨x, len, power_pair ha lt x rfl⟩

#print axioms no_guesses
#print axioms setup
#print axioms set_bit
#print axioms clear_bit
#print axioms finish
#print axioms carry
#print axioms exact_time
#print axioms power_pair
#print axioms exists_input
end Audit165.MemoryRipple
end
