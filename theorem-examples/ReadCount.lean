import Shared.Complexity.Definitions.WordRAM
open Complexity.WordRAM
namespace ReadCount
def delay : Program :=
  [.length 0, .const 1 1, .op .mul 0 0 0, .jumpIfZero 0 6,
   .op .sub 0 0 1, .jumpIfZero 2 3, .input 0 2, .print 0]
variable {w : Nat} {x r : List Nat} {t k : Nat}
def advance (x : List Nat) (c : Config w) : Config w :=
  match delay[c.pc]? with
  | some i => i.exec x c
  | none => c
theorem succ : delay.run w x r (t+1) = advance x (delay.run w x r t) := rfl
def AtLoop (c : Config w) (k : Nat) : Prop :=
  c.pc = 3 ∧ c.reg 0 = BitVec.ofNat w k ∧ c.reg 1 = BitVec.ofNat w 1 ∧
  c.reg 2 = 0 ∧ c.output = []
theorem start : AtLoop (delay.run w x r 3) (x.length*x.length) := by
  unfold AtLoop
  refine ⟨rfl, ?_, rfl, rfl, rfl⟩
  rw [BitVec.ofNat_mul]
  rfl
theorem loop {c : Config w} (s : AtLoop c (k+1)) (h : k+1 < 2^w) :
    AtLoop (advance x (advance x (advance x c))) k := by
  obtain ⟨pc, a, b, z, out⟩ := s
  have ne : BitVec.ofNat w (k+1) ≠ BitVec.ofNat w 0 := by
    intro e
    have h' := congrArg BitVec.toNat e
    simp [Nat.mod_eq_of_lt h] at h'
  have dec : BitVec.ofNat w (k+1) - BitVec.ofNat w 1 = BitVec.ofNat w k := by
    rw [BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  simp [AtLoop, advance, delay, pc, a, b, z, out, Instr.exec, Config.assign, Op.eval, ne, dec]
theorem countdown {c : Config w} (s : AtLoop c k) (h : k < 2^w)
    (e : delay.run w x r t = c) :
    AtLoop (delay.run w x r (t+3*k)) 0 := by
  induction k generalizing t c with
  | zero => simpa [e]
  | succ k ih =>
    rw [show t+3*(k+1) = t+3+3*k by omega]
    apply ih (loop (x := x) s h) (by omega)
    simp only [succ, e]

theorem past {c : Config w} (h : 6 ≤ c.pc) : 6 ≤ (advance x c).pc := by
  by_cases h6 : c.pc = 6
  · simp [advance, delay, h6, Instr.exec, Config.assign]
  by_cases h7 : c.pc = 7
  · simp [advance, delay, h7, Instr.exec]
  have hh : delay.length ≤ c.pc := by change 8 ≤ c.pc; omega
  simp [advance, List.getElem?_eq_none hh, h]

theorem stillPast {j : Nat} (h : 6 ≤ (delay.run w x r j).pc) (le : j ≤ t) :
    6 ≤ (delay.run w x r t).pc := by
  induction le with
  | refl => exact h
  | step _ ih => rw [succ]; exact past ih

theorem untouched (w : Nat) (x r : List Nat) (t : Nat) :
    (delay.run w x r t).mem = (fun _ => 0) ∧ (delay.run w x r t).stream = r := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    rw [succ]
    generalize delay.run w x r t = c at *
    unfold advance
    cases hg : delay[c.pc]? with
    | none => exact ih
    | some i =>
      have hi := List.mem_of_getElem? hg
      simp [delay] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ih

theorem noSpace (w : Nat) (x r : List Nat) : delay.UsesSpace w x r 0 := by
  intro t i _
  rw [(untouched w x r t).1]

def endLoop (x : List Nat) := 3+3*(x.length*x.length)

theorem trace (r : List Nat) (h : x.length*x.length < 2^w) :
    (∀ i ≤ endLoop x, (delay.run w x r i).pc < 6) ∧
    (delay.run w x r (endLoop x + 1)).pc = 6 ∧
    (delay.run w x r (endLoop x + 1)).reg 2 = 0 ∧
    (delay.run w x r (endLoop x + 2)).pc = 7 ∧
    delay.Outputs w x r [(BitVec.ofNat w (x.getD 0 0)).toNat] (endLoop x + 3) := by
  have state : AtLoop (delay.run w x r (endLoop x)) 0 :=
    countdown start h rfl
  obtain ⟨pc, a, _, z, out⟩ := state
  constructor
  · intro i le
    apply Nat.lt_of_not_ge
    intro bad
    have impossible := stillPast bad le
    omega
  unfold Program.Outputs
  simp only [succ]
  generalize delay.run w x r (endLoop x) = c at *
  simp [advance, delay, pc, a, z, out, Instr.exec, Config.assign]

#print axioms trace
#print axioms noSpace
#print axioms untouched
end ReadCount
