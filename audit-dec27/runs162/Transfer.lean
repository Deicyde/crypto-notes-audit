import Pinned

namespace Runs162
open RamSpace.LogarithmicCost

abbrev Program := List Instruction
abbrev Region := ℤ → Prop
abbrev Layout := ℤ → ℤ

/-- All reads and writes of the instruction, excluding the external answer test. -/
def touches (S : Region) (X : ℤ → ℤ) : Instruction → Prop
  | .const d _ | .read d => S d
  | .add d i j | .sub d i j => S d ∧ S i ∧ S j
  | .load d i => S d ∧ S i ∧ S (X i)
  | .store i j => S (X i) ∧ S i ∧ S j
  | .jumpIfPositive i _ => S i

def dst (X : ℤ → ℤ) : Instruction → Option ℤ
  | .const d _ | .read d | .load d _ | .add d .. | .sub d .. => some d
  | .store i _ => some (X i)
  | .jumpIfPositive .. => none

/-- Lift the memory back to signed addresses. Writes affect every alias. -/
def broadcast (f : Layout) (d : Option ℤ) (c : Config) : Config :=
  match d with
  | none => c
  | some a => { c with X := fun z => if f z = f a then c.X a else c.X z }

def circle (f : Layout) (p : Program) (x : List Bool) (c : Config) : Config :=
  broadcast f (p[c.pc]?.bind (dst c.X)) (step p x c)

def separated (S : Region) (f : Layout) : Prop :=
  ∀ a b, S a → S b → f a = f b → a = b

structure Agree (S : Region) (c d : Config) : Prop where
  pc : c.pc = d.pc
  pos : c.position = d.position
  tm : c.time = d.time
  mem : ∀ a, S a → c.X a = d.X a

variable {S : Region} {f : Layout} {p : Program} {x : List Bool} {c d : Config}

theorem identical (p : Program) (x : List Bool) : circle id p x = step p x := by
  funext c
  unfold circle
  generalize p[c.pc]?.bind (dst c.X) = a
  generalize step p x c = e
  cases a with
  | none => rfl
  | some a =>
    have h : (fun z => if id z = id a then e.X a else e.X z) = e.X := by
      funext z
      split
      · rename_i h
        change z = a at h
        rw [h]
      · rfl
    simp only [broadcast, h]

theorem Agree.update (h : Agree S c d) (a v : ℤ) :
    ∀ z, S z → Function.update c.X a v z = Function.update d.X a v z := by
  intro z m
  by_cases e : z = a
  · subst z; simp
  · rw [Function.update_of_ne e, Function.update_of_ne e, h.mem z m]

def tick (x : List Bool) (i : Instruction) (c : Config) : Config :=
  {i.exec x c with time := c.time + i.cost c.X}

theorem locality (h : Agree S c d) (i : Instruction) (t : touches S c.X i) :
    Agree S (tick x i c) (tick x i d) ∧ ∀ a, dst d.X i = some a → S a := by
  cases i with
  | const a v =>
    exact ⟨⟨congrArg Nat.succ h.pc, h.pos, congrArg Nat.succ h.tm, h.update a v⟩,
      by simpa [dst,touches] using t⟩
  | read a =>
    simp only [tick, Instruction.exec, Instruction.cost, Config.assign, dst, h.pos]
    exact ⟨⟨congrArg Nat.succ h.pc, rfl, congrArg Nat.succ h.tm, h.update _ _⟩, by simpa [touches] using t⟩
  | jumpIfPositive j k =>
    simp only [tick, Instruction.exec, Instruction.cost, dst, h.mem j t, h.pc, h.tm]
    exact ⟨⟨rfl, h.pos, rfl, h.mem⟩, by simp⟩
  | load a j =>
    obtain ⟨ha,hj,hv⟩ := t
    rw [h.mem j hj] at hv
    simp only [tick, Instruction.exec, Instruction.cost, Config.assign, dst, h.mem j hj,
      h.mem _ hv, h.tm, h.pc]
    exact ⟨⟨rfl, h.pos, rfl, h.update _ _⟩, by simpa using ha⟩
  | add a j k | sub a j k | store j k =>
    obtain ⟨ha,hj,hk⟩ := t
    simp only [tick, Instruction.exec, Instruction.cost, Config.assign, dst, h.mem j hj,
      h.mem k hk, h.tm, h.pc]
    exact ⟨⟨rfl, h.pos, rfl, h.update _ _⟩, by simpa [h.mem j hj] using ha⟩

def covers (S : Region) (p : Program) (c : Config) : Prop :=
  ∀ i, p[c.pc]? = some i → touches S c.X i

theorem one (sep : separated S f) (h : Agree S c d) (ok : covers S p c) :
    Agree S (step p x c) (circle f p x d) := by
  unfold circle step
  rw [← h.pc]
  cases e : p[c.pc]? with
  | none => exact h
  | some i =>
    obtain ⟨same,whereTo⟩ := locality (x:=x) h i (ok i e)
    change Agree S (tick x i c) (broadcast f (dst d.X i) (tick x i d))
    cases dest : dst d.X i with
    | none => exact same
    | some a =>
      refine ⟨same.pc, same.pos, same.tm, ?_⟩
      intro z hz
      simp only [broadcast, same.mem z hz]
      split
      · rename_i eq
        rw [sep z a hz (whereTo a dest) eq]
      · rfl

def within (S : Region) (p : Program) (x : List Bool) (k : ℕ) : Prop :=
  ∀ j < k, covers S p ((step p x)^[j] start)

theorem transfer (sep : separated S f) {k : ℕ} (ok : within S p x k) :
    Agree S ((step p x)^[k] start) ((circle f p x)^[k] start) := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact one sep (ih fun j hj => ok j (by omega)) (ok k (by omega))

theorem verdict (sep : separated S f) {k : ℕ} (ok : within S p x k) (out : S 0) :
    let a := (step p x)^[k] start
    let b := (circle f p x)^[k] start
    (p.length ≤ a.pc ↔ p.length ≤ b.pc) ∧ a.time = b.time ∧ (0 < a.X 0 ↔ 0 < b.X 0) := by
  have r := transfer sep ok
  exact ⟨by rw [r.pc], r.tm, by rw [r.mem 0 out]⟩

#print axioms identical
#print axioms locality
#print axioms one
#print axioms transfer
#print axioms verdict
end Runs162
