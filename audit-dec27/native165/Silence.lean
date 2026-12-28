import Std
import Shared.Complexity.Definitions.WordRAM

/- Double the instruction addresses. Before printing a zero, the first
   instruction of the pair loops forever. Otherwise it falls through. -/
namespace Silence165
open Complexity.WordRAM

private def guardAt (i : Nat) : Instr → Instr
  | .print a => .jumpIfZero a (2 * i)
  | _ => .jumpIfZero 0 (2 * i + 1)

private def body : Instr → Instr
  | .jumpIfZero a t => .jumpIfZero a (2 * t)
  | instr => instr

private def assemble : Nat → Program → Program
  | _, [] => []
  | i, instr :: p => guardAt i instr :: body instr :: assemble (i + 1) p

def mute (p : Program) : Program := assemble 0 p

private theorem assemble_length (p : Program) (i : Nat) :
    (assemble i p).length = 2 * p.length := by
  induction p generalizing i with
  | nil => rfl
  | cons a p ih => simp [assemble, ih, Nat.mul_succ]

theorem mute_length (p : Program) : (mute p).length = 2 * p.length :=
  assemble_length p 0

private theorem fetch (p : Program) (i j : Nat) (instr : Instr) (h : p[j]? = some instr) :
    (assemble i p)[2 * j]? = some (guardAt (i + j) instr) ∧
    (assemble i p)[2 * j + 1]? = some (body instr) := by
  induction p generalizing i j with
  | nil => simp at h
  | cons a p ih =>
    cases j with
    | zero =>
      have eq : a = instr := Option.some.inj h
      subst a
      exact ⟨rfl, rfl⟩
    | succ j =>
      have step := ih (i + 1) j h
      rw [show i + 1 + j = i + j.succ by omega] at step
      rw [Nat.mul_succ]
      exact step

variable {w : Nat}

private def tick (p : Program) (z : List Nat) (c : Config w) : Config w :=
  match p[c.pc]? with
  | some instr => instr.exec z c
  | none => c

private theorem run_succ (p : Program) (w : Nat) (z r : List Nat) (k : Nat) :
    p.run w z r (k+1) = tick p z (p.run w z r k) := by
  rw [Program.run]
  rfl

private theorem tick_read {p : Program} {z : List Nat} {c : Config w} {instr : Instr}
    (h : p[c.pc]? = some instr) : tick p z c = instr.exec z c := by
  unfold tick
  rw [h]

private theorem tick_stop {p : Program} {z : List Nat} {c : Config w}
    (h : p.length ≤ c.pc) : tick p z c = c := by
  unfold tick
  rw [List.getElem?_eq_none h]

private abbrev evenPC (c : Config w) : Config w := {c with pc := 2 * c.pc}
private abbrev oddPC (c : Config w) : Config w := {c with pc := 2 * c.pc + 1}

private theorem exec_body (z : List Nat) (c : Config w) (instr : Instr) :
    (body instr).exec z (oddPC c) = evenPC (instr.exec z c) := by
  cases instr <;> simp only [body, Instr.exec, Config.assign, evenPC, Nat.mul_succ]
  all_goals first | rfl | (split <;> first | rfl | rw [Nat.mul_succ])

private theorem exec_guard (z : List Nat) (c : Config w) (instr : Instr) (safe : 0 ∉ c.output) :
    ((guardAt c.pc instr).exec z (evenPC c) = oddPC c ∧ 0 ∉ (instr.exec z c).output) ∨
    ((guardAt c.pc instr).exec z (evenPC c) = evenPC c ∧ 0 ∈ (instr.exec z c).output) := by
  cases instr with
  | print a =>
    by_cases h : c.reg a = 0
    · right
      simp [guardAt, Instr.exec, evenPC, h]
    · left
      have nz : 0 ≠ (c.reg a).toNat := fun eq => h (BitVec.eq_of_toNat_eq eq.symm)
      constructor
      · simp only [guardAt, Instr.exec, oddPC, ite_eq_right h]
      · simp [Instr.exec, safe, nz]
  | _ =>
    left
    exact ⟨by simp only [guardAt, Instr.exec, oddPC, ite_self], safe⟩

private def Stuck (p : Program) (z : List Nat) (c : Config w) : Prop :=
  c.pc < p.length ∧ tick p z c = c

private def Sync (p : Program) (z : List Nat) (old new : Config w) : Prop :=
  (0 ∉ old.output ∧ new = evenPC old) ∨ (0 ∈ old.output ∧ Stuck (mute p) z new)

private theorem tick_clean (p : Program) (z : List Nat) (c : Config w) (safe : 0 ∉ c.output) :
    Sync p z (tick p z c) (tick (mute p) z (tick (mute p) z (evenPC c))) := by
  cases h : p[c.pc]? with
  | none =>
    have stop := List.getElem?_eq_none_iff.mp h
    have stopped : (mute p).length ≤ (evenPC c).pc := by
      rw [mute_length]
      exact Nat.mul_le_mul_left 2 stop
    rw [tick_stop stop, tick_stop stopped, tick_stop stopped]
    exact Or.inl ⟨safe, rfl⟩
  | some instr =>
    obtain ⟨front, back⟩ := fetch p 0 c.pc instr h
    rw [Nat.zero_add] at front
    have start : tick (mute p) z (evenPC c) = (guardAt c.pc instr).exec z (evenPC c) :=
      tick_read front
    have finish : tick (mute p) z (oddPC c) = (body instr).exec z (oddPC c) :=
      tick_read back
    rw [tick_read h]
    rcases exec_guard z c instr safe with ⟨go, out⟩ | ⟨loop, out⟩
    · rw [start, go, finish, exec_body]
      exact Or.inl ⟨out, rfl⟩
    · have fixed := start.trans loop
      rw [fixed, fixed]
      obtain ⟨valid, _⟩ := List.getElem?_eq_some_iff.mp h
      exact Or.inr ⟨out, by rw [mute_length]; exact Nat.mul_lt_mul_of_pos_left valid (by decide), fixed⟩

private theorem keep_zero (p : Program) (z : List Nat) (c : Config w)
    (seen : 0 ∈ c.output) : 0 ∈ (tick p z c).output := by
  unfold tick
  cases p[c.pc]? with
  | none => exact seen
  | some instr => cases instr <;> simp [Instr.exec, Config.assign, seen]

private theorem sync_run (p : Program) (w : Nat) (z r : List Nat) (k : Nat) :
    Sync p z (p.run w z r k) ((mute p).run w z r (2 * k)) := by
  induction k with
  | zero => exact Or.inl ⟨by simp [Program.run], rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ, run_succ, run_succ, run_succ]
    rcases ih with ⟨safe, eq⟩ | ⟨seen, stuck⟩
    · rw [eq]
      exact tick_clean p z _ safe
    · rw [stuck.2, stuck.2]
      exact Or.inr ⟨keep_zero p z _ seen, stuck⟩

private theorem fixed_after {p : Program} {z r : List Nat} {k l : Nat}
    (fixed : tick p z (p.run w z r k) = p.run w z r k) (late : k ≤ l) :
    p.run w z r l = p.run w z r k := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le late
  clear late
  induction s with
  | zero => rfl
  | succ s ih => rw [← Nat.add_assoc, run_succ, ih, fixed]

/-- A successful one-bit output is preserved within twice the time. -/
theorem yes {p : Program} {w k : Nat} {z r : List Nat} (h : p.Outputs w z r [1] k) :
    (mute p).Outputs w z r [1] (2 * k) := by
  rcases sync_run p w z r k with ⟨_, eq⟩ | ⟨bad, _⟩
  · unfold Program.Outputs
    rw [eq, mute_length]
    exact ⟨Nat.mul_le_mul_left 2 h.1, h.2⟩
  · rw [h.2] at bad
    simp at bad

/-- On a zero answer the transformed program never halts, even at times
    before the simulated program would have printed the zero. -/
theorem no {p : Program} {w k : Nat} {z r : List Nat} (h : p.Outputs w z r [0] k) (l : Nat) :
    ((mute p).run w z r l).pc < (mute p).length := by
  rcases sync_run p w z r k with ⟨safe, _⟩ | ⟨_, stuck⟩
  · rw [h.2] at safe
    simp at safe
  rcases Nat.le_total (2 * k) l with later | earlier
  · rw [fixed_after stuck.2 later]
    exact stuck.1
  · apply Nat.lt_of_not_le
    intro halted
    have same := fixed_after (z := z) (tick_stop halted) earlier
    have active := stuck.1
    rw [same] at active
    exact Nat.not_lt.mpr halted active

#print axioms mute_length
#print axioms yes
#print axioms no
end Silence165
