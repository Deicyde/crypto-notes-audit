import Shared.Complexity.Definitions.WordRAM

/- A regression check for the input layout in note 162 at a9d52cd.
   The shared machine is imported unmodified. The concrete input arrays below are
   the direct evaluations of the two input formats in RamSpace/Definitions.lean.
   In packed mode, [false, false] and [false, true] at w=1 become
   [2,0,0] and [2,0,1]. In bitwise mode each false becomes 0.
   This file does not import that Mathlib-dependent module. -/

namespace RamReview
open Complexity.WordRAM

/-- The machine's interface observes an array through a word-sized length and word-sized addresses. -/
structure SameView (w : Nat) (x y : List Nat) : Prop where
  length : BitVec.ofNat w x.length = BitVec.ofNat w y.length
  read : ∀ i : BitVec w, BitVec.ofNat w (x.getD i.toNat 0) = BitVec.ofNat w (y.getD i.toNat 0)

theorem same_run {w : Nat} {x y : List Nat} (e : SameView w x y)
    (p : Program) (r : List Nat) (t : Nat) :
    p.run w x r t = p.run w y r t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Program.run, ih]
    split
    · rename_i i hi
      cases i <;> simp only [Instr.exec, e.length, e.read]
    · rfl

/-- At w=1, a length header takes one of the two addressable words. -/
theorem packed_collision (p : Program) (r : List Nat) (t : Nat) :
    p.run 1 [2,0,0] r t = p.run 1 [2,0,1] r t :=
  same_run (w := 1) (x := [2,0,0]) (y := [2,0,1]) ⟨rfl, by decide⟩ p r t

/-- At each fixed width, the bitwise array of 2^w zeros looks like the empty array. -/
theorem bitwise_collision (w : Nat) (p : Program) (r : List Nat) (t : Nat) :
    p.run w [] r t = p.run w (List.replicate (2 ^ w) 0) r t := by
  apply same_run
  constructor
  · simp [BitVec.ofNat]
  · intro i
    have lt : i.toNat < 2 ^ w := i.isLt
    simp [List.getD_eq_getElem?_getD, lt]


/-- The two packed inputs cannot receive different Boolean verdicts at a common time bound. -/
theorem packed_verdict_impossible (p : Program) (t : Nat) :
    ¬(p.Outputs 1 [2,0,0] [] [0] t ∧ p.Outputs 1 [2,0,1] [] [1] t) := by
  rintro ⟨⟨_, a⟩, ⟨_, b⟩⟩
  rw [packed_collision] at a
  exact (by decide : ([0] : List Nat) ≠ [1]) (a.symm.trans b)

/-- A sufficient condition on the *encoded* array. Every entry and its length fit. -/
def FitsInput (w : Nat) (x : List Nat) : Prop :=
  x.length < 2 ^ w ∧ ∀ a ∈ x, a < 2 ^ w

private theorem recover_word {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (e : BitVec.ofNat w a = BitVec.ofNat w b) : a = b := by
  have hv := congrArg BitVec.toNat e
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hv

/-- Under the sufficient guard, distinct arrays have distinct machine input views. -/
theorem same_view_injective {w : Nat} {x y : List Nat}
    (hx : FitsInput w x) (hy : FitsInput w y) (e : SameView w x y) : x = y := by
  have len := recover_word hx.1 hy.1 e.length
  apply List.ext_getElem len
  intro i xi yi
  have small := Nat.lt_trans xi hx.1
  have a := e.read (BitVec.ofNat w i)
  apply recover_word (hx.2 _ (List.getElem_mem xi)) (hy.2 _ (List.getElem_mem yi))
  simpa [Nat.mod_eq_of_lt small, List.getD_eq_getElem?_getD, xi, yi] using a

/-- This width schedule satisfies the numerical guard on every length and selects 1 at length 2. -/
def width (n : Nat) : Nat := if n ≤ 2 then 1 else n

theorem width_allowed (n : Nat) : 1 ≤ width n ∧ n ≤ 2 ^ width n := by
  unfold width
  split
  · omega
  · exact ⟨by omega, Nat.le_of_lt (Nat.lt_two_pow_self)⟩

#print axioms packed_collision
#print axioms bitwise_collision
#print axioms packed_verdict_impossible
#print axioms same_view_injective
#print axioms width_allowed
end RamReview
