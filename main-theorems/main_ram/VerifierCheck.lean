import Std

/- Standalone check. The extraction script inserts the pinned source below.
The following notation, set membership function update and iteration are the only Mathlib
dependencies of the extracted definitions. No arithmetic on reals is needed
because we establish the property for every possible certificate length. -/
notation "ℕ" => Nat
def Iter {α : Type} (f : α → α) : Nat → α → α
  | 0 => id
  | n + 1 => (Iter f n) ∘ f
notation:max f "^[" n "]" => Iter f n

def Function.update {α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β) : α → β :=
  fun x => if x = a then v else f x

namespace RamLinearTime
/-- An input of length `n ≥ 2` is a sequence of `n` integers less than `n`. -/
structure Input where
  entries : List ℕ
  two_le : 2 ≤ entries.length
  small : ∀ a ∈ entries, a < entries.length

abbrev Input.length (x : Input) : ℕ := x.entries.length

-- Implement membership for the predicate underlying the set of strings.
local instance : Membership (List ℕ) (List ℕ → Prop) := ⟨fun P y => P y⟩
def strings (W m : ℕ) : List ℕ → Prop := fun y => y.length = m ∧ ∀ a ∈ y, a < W
end RamLinearTime
noncomputable section

namespace RamLinearTime.InMemory

/-- The operations on two words. -/
inductive Op
  | add | sub | mul | div | shiftLeft | shiftRight | and | or | xor

/-- Arithmetic is modulo `2 ^ w`, and `a / 0 = 0`. -/
def Op.eval {w : ℕ} : Op → BitVec w → BitVec w → BitVec w
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .shiftLeft, a, b => a <<< b.toNat
  | .shiftRight, a, b => a >>> b.toNat
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b

/-- An instruction. Here `d`, `a` and `b` are names of registers. -/
inductive Instr
  /-- `d := c` -/
  | const (d c : ℕ)
  /-- `d := a op b` -/
  | op (o : Op) (d a b : ℕ)
  /-- `d := memory[a]` -/
  | load (d a : ℕ)
  /-- `memory[a] := b` -/
  | store (a b : ℕ)
  /-- Go to the instruction with the number `target` if `a = b`. -/
  | branchIfEq (a b target : ℕ)
  /-- Go to the instruction with the number `target` if `a < b`. -/
  | branchIfLess (a b target : ℕ)
  /-- `d :=` any word. -/
  | guess (d : ℕ)
  | accept
  | reject

abbrev Program := List Instr

structure Config (w : ℕ) where
  /-- The number of the next instruction. -/
  pc : ℕ
  reg : ℕ → BitVec w
  mem : BitVec w → BitVec w
  /-- The guesses to come. An empty list gives zeros. -/
  guesses : List ℕ

variable {w : ℕ}

/-- Write `v` to the register `d` and go to the next instruction. -/
def Config.assign (c : Config w) (d : ℕ) (v : BitVec w) : Config w := { c with pc := c.pc + 1, reg := Function.update c.reg d v }

/-- The effect of an instruction. A machine that has accepted or rejected stays as it is. -/
def Instr.exec (c : Config w) : Instr → Config w
  | .const d v => c.assign d (.ofNat w v)
  | .op o d a b => c.assign d (o.eval (c.reg a) (c.reg b))
  | .load d a => c.assign d (c.mem (c.reg a))
  | .store a b => { c with pc := c.pc + 1, mem := Function.update c.mem (c.reg a) (c.reg b) }
  | .branchIfEq a b target => { c with pc := if c.reg a = c.reg b then target else c.pc + 1 }
  | .branchIfLess a b target => { c with pc := if c.reg a < c.reg b then target else c.pc + 1 }
  | .guess d => { c.assign d (.ofNat w (c.guesses.headD 0)) with guesses := c.guesses.tail }
  | .accept | .reject => c

/-- The next instruction. To run past the end of the program is to reject. -/
def Program.fetch (p : Program) (c : Config w) : Instr := p.getD c.pc .reject

/-- The configuration after `t` steps. At the start register 0 holds `n`, the first `n` cells hold `x`, and everything else is zero. -/
def Program.run (p : Program) (w : ℕ) (x : Input) (guesses : List ℕ) : ℕ → Config w
  | 0 => { pc := 0, reg := fun r => if r = 0 then .ofNat w x.length else 0, mem := fun i => .ofNat w (x.entries.getD i.toNat 0), guesses }
  | t + 1 => (p.fetch (p.run w x guesses t)).exec (p.run w x guesses t)

/-- The configuration after `t` steps of a program that does not guess and has arguments besides `x`: single words in the registers
after the first, and a string in the cells that follow `x`. -/
def Program.runOn (p : Program) (w : ℕ) (x : Input) (words string : List ℕ) (t : ℕ) : Config w :=
  (fun c => (p.fetch c).exec c)^[t]
    { pc := 0, reg := fun r => .ofNat w ((x.length :: words).getD r 0), mem := fun i => .ofNat w ((x.entries ++ string).getD i.toNat 0),
      guesses := [] }

/-- A program, and the constant `c = factor + 1` in the word length `c λ`. -/
structure Machine where
  program : Program
  factor : ℕ

/-- The instruction at which the machine stands after `t` steps. To accept is to stand at `accept`, which takes no step of its own. -/
def Machine.after (M : Machine) (x : Input) (guesses : List ℕ) (t : ℕ) : Instr :=
  M.program.fetch (M.program.run ((M.factor + 1) * (x.length.log2 + 1)) x guesses t)

end RamLinearTime.InMemory
end

namespace RamLinearTime
open InMemory
local instance : Membership (List ℕ) (List ℕ → Prop) := ⟨fun P y => P y⟩

def rejector : Machine := ⟨[.reject], 0⟩

theorem deterministic : ∀ r, .guess r ∉ rejector.program := by
  intro r
  simp [rejector]

theorem always_reject {w : ℕ} (c : Config w) :
    rejector.program.fetch c = .reject := by
  rcases c with ⟨pc, reg, mem, guesses⟩
  cases pc <;> rfl

-- Keep the body of InMemorySpeedup from the paper's artifact verbatim.
-- M = V = rejector and K = 1. The universal m includes every C, e.g. C = 1.
def VerifierBody (M V : Machine) (K : ℕ) (x : Input) (t m : ℕ) : Prop :=
      let w := (V.factor + 1) * (x.length.log2 + 1)
      let after (y : List ℕ) (u : ℕ) := V.program.fetch (V.program.runOn w x [t, u] y (K * m))
      (∀ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, after y u ∈ [.accept, .reject]) ∧
      (M.after x [] t = .accept ↔ ∃ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, after y u = .accept)

theorem admissible (x : Input) (t m : ℕ) : VerifierBody rejector rejector 1 x t m := by
  unfold VerifierBody
  dsimp only
  constructor
  · intro y _ u _
    rw [always_reject]
    simp
  · constructor
    · intro h
      unfold Machine.after at h
      rw [always_reject] at h
      cases h
    · rintro ⟨y, _, pass⟩
      have bad := pass 0 (Nat.two_pow_pos _)
      rw [always_reject] at bad
      cases bad

def x4 : Input := ⟨[0,0,0,0], by decide, by simp⟩
def width : ℕ := (rejector.factor + 1) * (x4.length.log2 + 1)

theorem parameters :
    16 = 2 ^ 4 ∧ x4.length ≤ 16 ∧ 16 ≤ x4.length ^ 2 ∧
    width = 3 ∧ ¬ (16 < 2 ^ width) := by decide

theorem time_truncated (y : List ℕ) (u : ℕ) :
    ((rejector.program.runOn width x4 [16,u] y 0).reg 1).toNat = 0 := by
  change (BitVec.ofNat width 16).toNat = 0
  decide

/-- Even with K = 1 and the prescribed length for any positive C, the two
displayed conclusions for d = 2 do not imply that t fits in the register. -/
theorem bad_witness (length : ℕ → ℕ) :
    (∀ r, .guess r ∉ rejector.program) ∧
    (∀ (x : Input) (t : ℕ), x.length ≤ t → t ≤ x.length ^ 2 →
      VerifierBody rejector rejector 1 x t (length t)) ∧
    (∃ (x : Input) (t : ℕ), x.length ≤ t ∧ t ≤ x.length ^ 2 ∧ t = 2 ^ 4 ∧
      ¬t < 2 ^ ((rejector.factor + 1) * (x.length.log2 + 1))) := by
  exact ⟨deterministic, fun x t _ _ => admissible x t (length t),
    x4, 16, parameters.2.1, parameters.2.2.1, parameters.1, parameters.2.2.2.2⟩

#print axioms bad_witness
#print axioms deterministic
#print axioms admissible
#print axioms parameters
#print axioms time_truncated
end RamLinearTime
