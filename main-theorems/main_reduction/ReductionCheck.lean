import Shared.Complexity.Definitions.Circuit
import Shared.Complexity.Definitions.WordRAM
import Std

/-!
A test of the quantifiers in note 187.  This file uses the upstream Circuit and
WordRAM definitions.  It checks the deterministic diagonal argument with two
abstract tables.  It does not formalize machine enumeration, probability,
uniform sampling or the full Mathlib-based Reduces predicate.  See README.md.
-/

namespace Audit187
open Complexity

/-- In the concrete list example the threshold is met exactly at size L.
The constant "no" answer fails the desired worst-case guarantee at every n ≥ 2.
This proof checks the resulting quantifiers. Counting the successes is separate. -/
def spike (L n : Nat) : Prop := n = L

theorem cutoff_after_spike (L : Nat) :
    ∃ cutoff, ∀ n ≥ cutoff, spike L n → False := by
  exact ⟨L + 1, fun n hn eq => by unfold spike at eq; omega⟩

theorem no_common_cutoff_for_these_answers (length : Nat → Nat)
    (unbounded : ∀ c, ∃ k, c ≤ length k) :
    ¬ ∃ cutoff, ∀ k, ∀ n ≥ cutoff, spike (length k) n → False := by
  rintro ⟨c, h⟩
  obtain ⟨k, hk⟩ := unbounded c
  exact h k (length k) hk rfl

/-- A separate circuit for each size can hardwire any desired answer. -/
def hardwire (b : Bool) : Circuit (Fin 1) (Fin 1) where
  size := 0
  gate := Fin.elim0
  arg := fun j => Fin.elim0 j
  out := fun _ => .const b
  acyclic := fun j => Fin.elim0 j

theorem constant_circuit (b : Bool) :
    MapInSize GateSet.binary (fun _ : Fin 1 → Bool => fun _ : Fin 1 => b) 0 := by
  exact ⟨hardwire b, fun j => Fin.elim0 j, Nat.le_refl 0, rfl⟩

/-- The uniform answer program starts with all registers zero. -/
def zeroProgram : WordRAM.Program := [.print 0]

theorem zero_output (w : Nat) (x coins : List Nat) :
    zeroProgram.Outputs w x coins [0] 1 := by
  unfold WordRAM.Program.Outputs
  simp [zeroProgram, WordRAM.Program.run, WordRAM.Instr.exec]

/-- A table of outputs on the all-zero tape. Row i represents machine i.
Invalid outputs and timeouts can be filled by any bits. -/
abbrev Table := Nat → (n : Nat) → Fin n → Bool

def answer (a : Table) (n : Nat) (i : Fin n) : Bool :=
  if n % 2 = 0 then false else !(a i.val n i)

/-- For all large n, machine i can be perfect only at even lengths. -/
theorem perfect_only_even (a : Table) (i n : Nat) (large : i < n)
    (perfect : a i n = answer a n) : n % 2 = 0 := by
  by_cases odd : n % 2 = 0
  · exact odd
  have h := congrFun perfect (⟨i, large⟩ : Fin n)
  simp [answer, odd] at h

/-- A schedule visiting each machine index arbitrarily far out. -/
def slot (n : Nat) : Nat :=
  if n = 0 ∨ n % 2 = 1 then 0 else 1 + slot (n / 2)
termination_by n
decreasing_by omega

theorem slot_mul (i r : Nat) : slot (2 ^ i * (2 * r + 1)) = i := by
  induction i with
  | zero => rw [Nat.pow_zero, Nat.one_mul, slot, ite_eq_left (by omega)]
  | succ i ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ i), Nat.mul_assoc]
    have hp : 0 < 2 ^ i * (2 * r + 1) := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    rw [slot, ite_eq_right (by omega), Nat.mul_div_cancel_left _ (by decide), ih, Nat.add_comm]

/-- Row i is the majority prediction of the i-th bounded candidate, supplied
with the correct length-n oracle answer. -/
abbrev Predictions := Nat → Nat → Bool

def target (p : Predictions) (n : Nat) : Bool :=
  if n % 2 = 0 then false else !(p (slot (n / 2)) n)

/-- The zero program suffices for each fixed machine on all large lengths
where its all-zero tape succeeds. This includes all lengths where it is perfect. -/
theorem time_transfer (a : Table) (p : Predictions) (i n : Nat) (large : i < n)
    (perfect : a i n = answer a n) : target p n = false := by
  simp [target, perfect_only_even a i n large perfect]

theorem size_transfer (p : Predictions) (n : Nat) (large : 2 ≤ n) :
    1 + 1 ≤ n ^ 2 ∧
    MapInSize GateSet.binary (fun _ : Fin 1 → Bool => fun _ : Fin 1 => target p n) 0 := by
  exact ⟨Nat.le_trans (show 2 ≤ 2 ^ 2 by decide) (Nat.pow_le_pow_left large 2), constant_circuit _⟩

/-- Despite both implications, each candidate gets the majority answer wrong
at arbitrarily large odd lengths. -/
theorem no_single_predictor (p : Predictions) (i cutoff : Nat) :
    ∃ n ≥ cutoff, n % 2 = 1 ∧ p i n ≠ target p n := by
  let k := 2 ^ i * (2 * cutoff + 1)
  have h : 2 * cutoff + 1 ≤ k := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos i)
  have s : slot k = i := slot_mul i cutoff
  refine ⟨2 * k + 1, by omega, by omega, ?_⟩
  have hi : (2 * k + 1) / 2 = k := by omega
  simp [target, hi, s]

#print axioms cutoff_after_spike
#print axioms no_common_cutoff_for_these_answers
#print axioms constant_circuit
#print axioms zero_output
#print axioms time_transfer
#print axioms size_transfer
#print axioms no_single_predictor
end Audit187
