import RamSpace.Programs.Packing

/-!
# Completing the next-state map in note 162

This check uses the original script compiler. It changes only `next`.
On the forward run every query uses a bounded packed state and a padded
short word. On all other arguments the replacement can be arbitrary.

The conclusion is equality of actual states and memories at every time,
including after the first halt. It neither equates intermediate evaluations
at field-valued arguments nor gives a uniform space bound for an arbitrary
replacement. The concrete zero rule is the one compared in finding 98.
-/

namespace RamSpace.Completion
open Processor

/-- Keep all the maps except the next-state function. -/
def withNext {W : ℕ} (M : Machine W) (f : Word W → Word W → Word W) : Machine W :=
  { M with next := f }

/-- It suffices for the two maps to agree on the original forward queries. -/
theorem run_eq_of_reached {W : ℕ} (M : Machine W) (f : Word W → Word W → Word W)
    (agree : ∀ i, f (M.state i) (M.memory i (M.raddr (M.state i))) =
      M.next (M.state i) (M.memory i (M.raddr (M.state i)))) (t : ℕ) :
    (withNext M f).run t = M.run t := by
  induction t with
  | zero => rfl
  | succ i ih =>
    rw [Machine.run, ih, Machine.run]
    exact congrArg (fun y => (y, Function.update (M.memory i) (M.waddr y) (M.wdata y))) (agree i)

variable {p : Script} {N w : ℕ} {x : List Bool}

/-- On every bounded encoding the next-state map agrees with the compiler. -/
def Agrees (p : Script) (N w : ℕ) (x : List Bool)
    (f : Long N w → Long N w → Long N w) : Prop :=
  ∀ s : Processor w, s.Below N → ∀ v : Word w,
    f (s.pack p N) (pad N v) = (machine p N w x).next (s.pack p N) (pad N v)

variable {f : Long N w → Long N w → Long N w}

/-- For every script and input, all forward states and all memory cells
are identical under such a change, even beyond the halting time. -/
theorem run_eq (names : NamesBelow p N) (pos : 0 < w) (ok : Agrees p N w x f) (t : ℕ) :
    (withNext (machine p N w x) f).run t = (machine p N w x).run t := by
  apply run_eq_of_reached
  intro i
  let M := machine p N w x
  let s := unpack N (M.state i)
  let α := s.source p.code[s.pc]?
  obtain ⟨state, memory⟩ := run_machine (x := x) names pos i
  have read : M.memory i (M.raddr (M.state i)) = pad N ((p.run w x i).mem α) :=
    memory α
  change f (M.state i) (M.memory i (M.raddr (M.state i))) =
    M.next (M.state i) (M.memory i (M.raddr (M.state i)))
  rw [read]
  change M.state i = _ at state
  rw [state]
  exact ok _ (below_run names i) _

theorem state_eq (names : NamesBelow p N) (pos : 0 < w) (ok : Agrees p N w x f) (t : ℕ) :
    (withNext (machine p N w x) f).state t = (machine p N w x).state t :=
  congrArg Prod.fst (run_eq names pos ok t)

theorem memory_eq (names : NamesBelow p N) (pos : 0 < w) (ok : Agrees p N w x f) (t : ℕ) :
    (withNext (machine p N w x) f).memory t = (machine p N w x).memory t :=
  congrArg Prod.snd (run_eq names pos ok t)

/-- The same first-halt condition and output hold at every deadline. -/
theorem haltsWith_iff (names : NamesBelow p N) (pos : 0 < w)
    (ok : Agrees p N w x f) (b : Bool) (t : ℕ) :
    (withNext (machine p N w x) f).HaltsWith b t ↔ (machine p N w x).HaltsWith b t := by
  simp only [Machine.HaltsWith, state_eq names pos ok]

/-- A valid script answer still gives the very same bit within the
original time. This is the conclusion used in the language transfer. -/
theorem script_answer {b : Bool} {t : ℕ} (names : NamesBelow p N) (pos : 0 < w)
    (ok : Agrees p N w x f) (h : p.Answers w x b t) :
    (withNext (machine p N w x) f).HaltsWith b t :=
  (haltsWith_iff names pos ok b t).2 (haltsWith_machine names pos h)

/-- Exact criterion used by the source-level comparison in finding 98. -/
def zeroNext (p : Script) (N w : ℕ) (x : List Bool) (u v : Long N w) : Long N w :=
  if (unpack N u).pc < N ∧ (unpack N u).pack p N = u ∧ v.toNat < 2 ^ w then
    (machine p N w x).next u v
  else 0

theorem zero_agrees (names : NamesBelow p N) (pos : 0 < w) (x : List Bool) :
    Agrees p N w x (zeroNext p N w x) := by
  intro s below v
  unfold zeroNext
  rw [unpack_pack names pos below, toNat_pad names]
  exact ite_eq_left ⟨below.1, rfl, v.isLt⟩

theorem zero_run (names : NamesBelow p N) (pos : 0 < w) (x : List Bool) (t : ℕ) :
    (withNext (machine p N w x) (zeroNext p N w x)).run t = (machine p N w x).run t :=
  run_eq names pos (zero_agrees names pos x) t

theorem zero_haltsWith (names : NamesBelow p N) (pos : 0 < w) (x : List Bool) (b : Bool) (t : ℕ) :
    (withNext (machine p N w x) (zeroNext p N w x)).HaltsWith b t ↔
      (machine p N w x).HaltsWith b t :=
  haltsWith_iff names pos (zero_agrees names pos x) b t

/-- The decoder cannot leave nonzero registers above the last field. -/
theorem below_unpack (u : Long N w) (pc : (unpack N u).pc < N) : (unpack N u).Below N := by
  refine ⟨pc, fun r hr => ?_⟩
  have all : 2 ^ ((N + 4) * N * w) = (2 ^ (N * w)) ^ (N + 4) := by
    rw [mul_assoc, pow_mul']
  have lt : u.toNat < (2 ^ (N * w)) ^ (r + 4) :=
    u.isLt.trans_le (all.le.trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.add_le_add_right hr 4)))
  simp only [unpack, field, Nat.div_eq_of_lt lt, Nat.zero_mod]
  rfl

/-- A concrete off-run discrepancy. Its counter is seven and its low
halt bit is zero. This works for every five-instruction script satisfying
the compiler's bound, independently of its instructions and input. -/
def badState : Long 9 2 := .ofNat _ 1835008

theorem off_run {p : Script} (names : NamesBelow p 9) (len : p.code.length = 5) (x : List Bool) :
    ((machine p 9 2 x).next badState 0).getLsbD 0 = true ∧
    zeroNext p 9 2 x badState 0 = 0 ∧
    (∀ t : ℕ, (machine p 9 2 x).state t ≠ badState) := by
  let q := unpack 9 badState
  have pc : q.pc = 7 := by change (unpack 9 badState).pc = 7; decide
  have flag : badState.getLsbD 0 = false := by decide
  have bounded : q.Below 9 := below_unpack badState (by change q.pc < 9; rw [pc]; decide)
  have none : p.code[q.pc]? = Option.none := List.getElem?_eq_none (by rw [len, pc]; decide)
  have raw : (machine p 9 2 x).next badState 0 = q.pack p 9 := by
    change (q.exec x (.ofNat 2 (0 : Long 9 2).toNat) p.code[q.pc]?).pack p 9 = q.pack p 9
    simp only [none, Processor.exec]
  have halt : (q.pack p 9).getLsbD 0 = true := by
    rw [(getLsbD_pack names (by decide) bounded).1, len, pc]
    decide
  have wrong : q.pack p 9 ≠ badState := by
    intro h
    rw [h, flag] at halt
    contradiction
  refine ⟨by rw [raw]; exact halt, ?_, fun t hit => ?_⟩
  · unfold zeroNext
    exact ite_eq_right (fun h => wrong h.2.1)
  · have h := (run_machine (x := x) names (show 0 < 2 by decide) t).1.symm.trans hit
    apply wrong
    change (unpack 9 badState).pack p 9 = badState
    rw [← h, unpack_pack names (show 0 < 2 by decide) (below_run (x := x) (w := 2) names t)]

#print axioms run_eq
#print axioms state_eq
#print axioms memory_eq
#print axioms haltsWith_iff
#print axioms script_answer
#print axioms zero_agrees
#print axioms zero_run
#print axioms zero_haltsWith
#print axioms off_run
end RamSpace.Completion
