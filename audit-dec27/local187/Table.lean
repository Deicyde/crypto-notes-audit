import Shared.Complexity.Definitions.WordRAM

/-! A finite table compiler for one input length. The program counter
and jump targets in the original RAM have type Nat. Data registers have
only w bits. Register zero is never assigned and no randomness is used. -/

namespace Local187
open Complexity.WordRAM

def Located (p : Program) (a : Nat) (q : Program) : Prop :=
  ∀ i v, q[i]? = some v → p[a+i]? = some v

variable {p q r : Program} {a t w : Nat} {x coins : List Nat}

theorem Located.left (h : Located p a (q ++ r)) : Located p a q := by
  intro i v e
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp e
  exact h i v (by rwa [List.getElem?_append_left lt])

theorem Located.right (h : Located p a (q ++ r)) : Located p (a+q.length) r := by
  intro i v e
  rw [Nat.add_assoc]
  apply h
  simpa [List.getElem?_append_right] using e

theorem step {i : Instr} (pc : (p.run w x coins t).pc = a) (atPC : p[a]? = some i) :
    p.run w x coins (t+1) = i.exec x (p.run w x coins t) := by
  rw [Program.run, pc, atPC]

def emit (stop : Nat) : List Nat → Program
  | [] => [.jumpIfZero 0 stop]
  | b :: bs => [.const 1 b,.print 1] ++ emit stop bs

theorem emits (stop : Nat) (out : List Nat) (loc : Located p a (emit stop out))
    (pc : (p.run w x coins t).pc = a) (zero : (p.run w x coins t).reg 0 = 0)
    (fits : ∀ b ∈ out, b < 2^w) :
    let last := p.run w x coins (t+2*out.length+1)
    last.pc = stop ∧ last.output = (p.run w x coins t).output ++ out := by
  induction out generalizing t a with
  | nil =>
    have s := step pc (loc 0 (.jumpIfZero 0 stop) rfl)
    simp [s, Instr.exec, zero]
  | cons b bs ih =>
    rw [emit] at loc
    have one := step pc (loc 0 (.const 1 b) rfl)
    have two := step (a := a+1) (t := t+1) (p := p) (w := w) (x := x) (coins := coins)
      (by rw [one]; simp [Instr.exec, Config.assign, pc]) (loc 1 (.print 1) rfl)
    have fit : b < 2^w := fits b (by simp)
    have later := ih loc.right (t := t+2)
      (by rw [two,one]; simp [Instr.exec, Config.assign, pc])
      (by rw [two,one]; simp [Instr.exec, Config.assign, zero])
      (fun v mem => fits v (List.mem_cons_of_mem _ mem))
    have printed : (p.run w x coins (t+2)).output = (p.run w x coins t).output ++ [b] := by
      rw [two,one]
      simp [Instr.exec, Config.assign, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
    rw [List.length_cons, show t+2*(bs.length+1)+1 = t+2+2*bs.length+1 by omega]
    simpa only [printed, List.append_assoc, List.singleton_append] using later

def testBit (offset right : Nat) : Program :=
  [.const 1 offset, .input 1 1, .jumpIfZero 1 right]

theorem branch (pre tail : List Nat) (b right : Nat) (eq : x = pre ++ b :: tail)
    (loc : Located p a (testBit pre.length right))
    (pc : (p.run w x coins t).pc = a) (zero : (p.run w x coins t).reg 0 = 0)
    (fits : pre.length < 2^w) (small : b < 2^w) :
    let last := p.run w x coins (t+3)
    last.pc = (if b = 0 then right else a+3) ∧ last.reg 0 = 0 ∧
    last.output = (p.run w x coins t).output := by
  have s1 := step pc (loc 0 (.const 1 pre.length) rfl)
  have s2 := step (a := a+1) (t := t+1) (p := p) (w := w) (x := x) (coins := coins)
    (by rw [s1]; simp [Instr.exec, Config.assign, pc]) (loc 1 (.input 1 1) rfl)
  have s3 := step (a := a+2) (t := t+2) (p := p) (w := w) (x := x) (coins := coins)
    (by rw [s2,s1]; simp [Instr.exec, Config.assign, pc]) (loc 2 (.jumpIfZero 1 right) rfl)
  have val : x[pre.length]?.getD 0 = b := by
    rw [eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have same : BitVec.ofNat w b = 0#w ↔ b = 0 := by
    constructor
    · intro e
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.zero_mod] using congrArg BitVec.toNat e
    · rintro rfl; rfl
  rw [s3,s2,s1]
  simp [Instr.exec, Config.assign, pc, zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, val, same]

abbrev Table := List Nat → List Nat

def build (stop : Nat) : Nat → Nat → Nat → Table → Program
  | 0, _, _, f => emit stop (f [])
  | m+1, pc, offset, f =>
    let one := build stop m (pc+3) (offset+1) (fun xs => f (1::xs))
    let right := pc+3+one.length
    testBit offset right ++ one ++ build stop m right (offset+1) (fun xs => f (0::xs))

theorem length_emit (s : Nat) (out : List Nat) : (emit s out).length = 2*out.length+1 := by
  induction out with
  | nil => rfl
  | cons b bs ih => simp [emit,ih]; omega

theorem length_build (s a offset m : Nat) (f : Table) :
    (build s m a offset f).length = (build 0 m a offset f).length := by
  induction m generalizing a offset f with
  | zero => simp [build,length_emit]
  | succ m ih => simp only [build,List.length_append,testBit,List.length_cons,List.length_nil,ih]

def Bits (l : List Nat) := ∀ b ∈ l, b = 0 ∨ b = 1

theorem runs (stop : Nat) (pre data : List Nat) (f : Table) (eq : x = pre ++ data)
    (loc : Located p a (build stop data.length a pre.length f))
    (pc : (p.run w x coins t).pc = a) (zero : (p.run w x coins t).reg 0 = 0)
    (fits : x.length ≤ 2^w) (wide : 1 < 2^w) (bits : Bits data) (out : Bits (f data)) :
    let last := p.run w x coins (t+3*data.length+2*(f data).length+1)
    last.pc = stop ∧ last.output = (p.run w x coins t).output ++ f data := by
  induction data generalizing pre f t a with
  | nil =>
    exact emits stop _ loc pc zero (fun b mem => by have := out b mem; omega)
  | cons b bs ih =>
    rw [List.length_cons, build] at loc
    let left := build stop bs.length (a+3) (pre.length+1) (fun rest => f (1::rest))
    let right := a+3+left.length
    have fit : pre.length < 2^w := by rw [eq,List.length_append,List.length_cons] at fits; omega
    have value := bits b (by simp)
    obtain ⟨pos,clean,printed⟩ := branch pre bs b right eq loc.left.left pc zero fit (by omega)
    have next : x = (pre ++ [b]) ++ bs := by simp [eq]
    have rest : Bits bs := fun i mem => bits i (List.mem_cons_of_mem _ mem)
    rw [List.length_cons, show t+3*(bs.length+1) = t+3+3*bs.length by omega]
    rcases value with rfl | rfl
    · have start : (p.run w x coins (t+3)).pc = right := pos
      have here : Located p right (build stop bs.length right (pre++[0]).length (fun s => f (0::s))) := by
        rw [List.length_append]
        have h := loc.right
        rw [List.length_append, ← Nat.add_assoc] at h
        exact h
      have later := ih _ _ next here start clean rest out
      simpa only [printed] using later
    · have start : (p.run w x coins (t+3)).pc = a+3 := pos
      have here : Located p (a+3) (build stop bs.length (a+3) (pre++[1]).length (fun s => f (1::s))) := by
        rw [List.length_append]
        exact loc.left.right
      have later := ih _ _ next here start clean rest out
      simpa only [printed] using later

/-- One program for the entire finite input slice, on every random tape.
    It reads all data words, ignoring the single header word. -/
theorem table (m : Nat) (f : Table) :
    ∃ program : Program, ∀ (w header : Nat) (data coins : List Nat),
      data.length = m → m+1 ≤ 2^w → 1 < 2^w → Bits data → Bits (f data) →
      program.Outputs w (header::data) coins (f data) (3*m+2*(f data).length+1) := by
  let stop := (build 0 m 0 1 f).length
  let program := build stop m 0 1 f
  refine ⟨program, fun w header data coins len fit wide bits out => ?_⟩
  have loc : Located program 0 (build stop data.length 0 [header].length f) := by
    rw [len]
    intro i v h
    rw [Nat.zero_add]
    exact h
  have run := runs (t := 0) (w := w) (coins := coins) (x := header::data)
    stop [header] data f rfl loc rfl rfl (by simpa only [List.length_cons,len]) wide bits out
  rw [len, Nat.zero_add] at run
  have size : program.length = stop := length_build _ _ _ _ _
  exact ⟨Nat.le_of_eq (size.trans run.1.symm), run.2⟩

#print axioms emits
#print axioms branch
#print axioms length_build
#print axioms runs
#print axioms table

theorem later {y : List Nat} (finished : p.Outputs w x coins y t) (extra : Nat) :
    p.Outputs w x coins y (t+extra) := by
  induction extra with
  | zero => exact finished
  | succ k ih =>
    unfold Program.Outputs
    have no := List.getElem?_eq_none ih.1
    rw [Nat.add_succ,Program.run,no]
    exact ih

/-- At a given length every bit-valued table with a fixed output width
    can be implemented within any budget above this explicit threshold. -/
theorem within (m k : Nat) (f : Table) (outputs : ∀ data, Bits data → data.length = m →
    Bits (f data) ∧ (f data).length = k) :
    ∃ program : Program, ∀ (w header : Nat) (data coins : List Nat) (budget : Nat),
      data.length = m → m+1 ≤ 2^w → 1 < 2^w → Bits data → 3*m+2*k+1 ≤ budget →
      program.Outputs w (header::data) coins (f data) budget := by
  obtain ⟨program,h⟩ := table m f
  refine ⟨program, fun w header data coins budget len fit wide bits time => ?_⟩
  obtain ⟨values,length⟩ := outputs data bits len
  have result := h w header data coins len fit wide bits values
  rw [length] at result
  have endRun := later result (budget-(3*m+2*k+1))
  rwa [show 3*m+2*k+1+(budget-(3*m+2*k+1)) = budget by omega] at endRun

/-- The same answer D and the same threshold are required for every
    incoming code A. The assumption allows a different A at every length. -/
theorem common_iff {InCode OutCode : Type}
    (admissible : InCode → Nat → Prop) (fast correct : OutCode → Nat → Prop)
    (available : ∃ L, ∀ N ≥ L, ∃ A, admissible A N) :
    (∃ D L, ∀ N ≥ L, fast D N ∧ ∀ A, admissible A N → correct D N) ↔
    (∃ D L, ∀ N ≥ L, fast D N ∧ correct D N) := by
  constructor
  · rintro ⟨D,L,h⟩
    obtain ⟨K,all⟩ := available
    refine ⟨D,max L K,fun N ge => ?_⟩
    obtain ⟨A,ok⟩ := all N (by omega)
    exact ⟨(h N (by omega)).1,(h N (by omega)).2 A ok⟩
  · rintro ⟨D,L,h⟩
    exact ⟨D,L,fun N ge => ⟨(h N ge).1,fun _ _ => (h N ge).2⟩⟩

#print axioms later
#print axioms within
#print axioms common_iff
end Local187
