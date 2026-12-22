import Std
import Shared.Complexity.Definitions.WordRAM

/- This file imports the unmodified shared core. The replay script extracts
the deterministic Machine interface, the Input type and the verifier body
from the sources at the audited commit. -/
notation "ℕ" => Nat
namespace Complexity.WordRAM
/-- The largest of the length of `x` and its entries. -/
def scale (x : List ℕ) : ℕ := x.foldr max x.length

/-- One machine serves all inputs. -/
structure Machine where
  program : Program
  factor : ℕ

namespace Machine

/-- A word has `factor + 1` times as many bits as the number `scale x`. -/
def wordLength (M : Machine) (x : List ℕ) : ℕ := (M.factor + 1) * ((scale x).log2 + 1)

/-- The deterministic run on `x`, in which every draw gives 0, halts within `t` steps with the output `y`. -/
def Outputs (M : Machine) (x y : List ℕ) (t : ℕ) : Prop := M.program.Outputs (M.wordLength x) x [] y t

end Machine
end Complexity.WordRAM
namespace RamLinearTime
open Complexity.WordRAM
/-- An input of length `n ≥ 2` is a sequence of `n` integers less than `n`. -/
structure Input where
  entries : List ℕ
  two_le : 2 ≤ entries.length
  small : ∀ a ∈ entries, a < entries.length

abbrev Input.length (x : Input) : ℕ := x.entries.length

-- Predicate version of the set of certificate strings in Definitions.lean:43.
local instance : Membership (List ℕ) (List ℕ → Prop) := ⟨fun P y => P y⟩
def strings (W m : ℕ) : List ℕ → Prop := fun y => y.length = m ∧ ∀ a ∈ y, a < W

-- Lines 41–44 of Statements.lean, generalized to any positive m.
def VerifierBody (M V : Machine) (K : ℕ) (x : Input) (t m : ℕ) : Prop :=
    let w := V.wordLength x.entries
    let Says (y : List ℕ) (u answer : ℕ) := V.program.Outputs w ([x.length, t] ++ x.entries ++ y ++ [u]) [] [answer] (K * m)
    (∀ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, Says y u 1 ∨ Says y u 0) ∧
    (M.Outputs x.entries [1] t ↔ ∃ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, Says y u 1)

def printer : Machine := ⟨[.print 0], 0⟩

theorem stopped (w : ℕ) (x : List ℕ) (k : ℕ) :
    printer.program.run w x [] (k+1) = printer.program.run w x [] 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Program.run, ih]
    rfl

theorem prints_zero (w : ℕ) (x : List ℕ) (s : ℕ) (hs : 1 ≤ s) :
    printer.program.Outputs w x [] [0] s ∧ ¬printer.program.Outputs w x [] [1] s := by
  cases s with
  | zero => omega
  | succ k =>
    unfold Program.Outputs
    rw [stopped w x k]
    change (1 ≤ 1 ∧ [0] = [0]) ∧ ¬ (1 ≤ 1 ∧ [0] = [1])
    decide

theorem admissible (x : Input) (t m : ℕ) (ht : x.length ≤ t) (hm : 1 ≤ m) :
    VerifierBody printer printer 1 x t m := by
  unfold VerifierBody
  dsimp only
  have pos : 1 ≤ t := Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_trans x.two_le ht)
  have budget : 1 ≤ 1 * m := by omega
  constructor
  · intro y _ u _
    exact Or.inr (prints_zero _ _ _ budget).1
  · constructor
    · intro accepts
      exact False.elim ((prints_zero _ _ _ pos).2 accepts)
    · rintro ⟨y, _, h⟩
      exact False.elim ((prints_zero _ _ _ budget).2 (h 0 (Nat.two_pow_pos _)))

-- This assumes only the integer characterization in Background/Growth.lean:30
-- for C = 1. There is no local definition or approximation of log*.
theorem positive_length (t m star : ℕ) (ht : 2 ≤ t)
    (h : ∀ q : ℕ, m ≤ q ↔ 1 * t ≤ q * star) : 1 ≤ m := by
  have h0 := h 0
  simp at h0
  omega

theorem length_at_16 (m : ℕ)
    (h : ∀ q : ℕ, m ≤ q ↔ 1 * 16 ≤ q * 3) : m = 6 := by
  have a := h 5
  have b := h 6
  omega

def x4 : Input := ⟨[0,0,0,0], by decide, by simp⟩
def width : ℕ := printer.wordLength x4.entries
def payload (y : List ℕ) (u : ℕ) : List ℕ := [x4.length, 16] ++ x4.entries ++ y ++ [u]

theorem parameters :
    16 = 2 ^ 4 ∧ x4.length ≤ 16 ∧ 16 ≤ x4.length ^ 2 ∧
    width = 3 ∧ ¬16 < 2 ^ width ∧ ¬(2 + x4.length + 6) < 2 ^ width := by decide

theorem bad_witness (length : ℕ → ℕ) (h : ∀ t, 2 ≤ t → 1 ≤ length t) :
    (∀ (x : Input) (t : ℕ), x.length ≤ t → t ≤ x.length ^ 2 →
      VerifierBody printer printer 1 x t (length t)) ∧
    (∃ (x : Input) (t : ℕ), x.length ≤ t ∧ t ≤ x.length ^ 2 ∧ t = 2 ^ 4 ∧
      ¬t < 2 ^ printer.wordLength x.entries) := by
  exact ⟨fun x t ht _ => admissible x t _ ht (h _ (Nat.le_trans x.two_le ht)),
    x4, 16, parameters.2.1, parameters.2.2.1, parameters.1, parameters.2.2.2.2.1⟩

-- Execute an actual read of index 1, the time argument, using two instructions.
theorem time_read (y : List ℕ) (u : ℕ) :
    let probe : Program := [.const 0 1, .input 1 0]
    ((probe.run width (payload y u) [] 2).reg 1).toNat = 0 := by
  change (BitVec.ofNat width 16).toNat = 0
  decide

-- The name of the test sits at index 12. No 3-bit address reaches it.
theorem same_read (y : List ℕ) (hy : y.length = 6) (u v : ℕ) (i : BitVec width) :
    (payload y u).getD i.toNat 0 = (payload y v).getD i.toNat 0 := by
  have hi : i.toNat < 8 := by
    have h := i.isLt
    rw [show 2 ^ width = 8 by decide] at h
    exact h
  have short : i.toNat < ([x4.length,16] ++ x4.entries ++ y).length := by
    simp [hy, x4]
    omega
  simp only [payload, List.getD_eq_getElem?_getD, List.getElem?_append_left short]

-- Every program has exactly the same run for every choice of test name,
-- even with arbitrary guesses and an unbounded external step allowance.
theorem blind_to_test (y : List ℕ) (hy : y.length = 6) (u v : ℕ)
    (p : Program) (r : List ℕ) (s : ℕ) :
    p.run width (payload y u) r s = p.run width (payload y v) r s := by
  have len : (payload y u).length = (payload y v).length := by simp [payload]
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [Program.run, ih]
    split
    · rename_i i hi
      cases i <;> simp only [Instr.exec, same_read y hy u v, len]
    · rfl

-- Two distinct admissible names and a valid certificate really do occur.
theorem two_valid_tests :
    ∃ y ∈ strings (2 ^ width) 6, 0 < 2 ^ width ∧ 1 < 2 ^ width ∧
      payload y 0 ≠ payload y 1 ∧
      ∀ (p : Program) (r : List ℕ) (s : ℕ),
        p.run width (payload y 0) r s = p.run width (payload y 1) r s := by
  refine ⟨[0,0,0,0,0,0], ?_, by decide, by decide, by decide, blind_to_test _ rfl 0 1⟩
  change ([0,0,0,0,0,0] : List ℕ).length = 6 ∧ ∀ a ∈ ([0,0,0,0,0,0] : List ℕ), a < 2 ^ width
  exact ⟨rfl, by simp [Nat.two_pow_pos]⟩

#print axioms two_valid_tests
#print axioms prints_zero
#print axioms positive_length
#print axioms length_at_16
#print axioms bad_witness
#print axioms parameters
#print axioms time_read
#print axioms blind_to_test
end RamLinearTime
