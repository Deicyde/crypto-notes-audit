import Std
notation "ℕ" => Nat
def Function.update {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) (i : α) : β :=
  if i = k then v else f i
def iterate165 {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k+1, x => f (iterate165 f k x)
local notation:max f:max "^[" k "]" => iterate165 f k
namespace RamLinearTime
/-- An input of length `n ≥ 2` is a sequence of `n` integers less than `n`. -/
structure Input where
  entries : List ℕ
  two_le : 2 ≤ entries.length
  small : ∀ a ∈ entries, a < entries.length

abbrev Input.length (x : Input) : ℕ := x.entries.length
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
