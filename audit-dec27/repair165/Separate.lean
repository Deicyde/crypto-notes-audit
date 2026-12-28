import Interface
namespace Widen.Library
open Complexity.WordRAM
def pair (b : Nat) : Instr → Instr × Instr
  | .const d v => (.const 1 v, .op .and (d+6) 1 0)
  | .op o d a r => (.op o 1 (a+6) (r+6), .op .and (d+6) 1 0)
  | .load d a => (.load 1 (a+6), .op .and (d+6) 1 0)
  | .store a r => (.const 1 0, .store (a+6) (r+6))
  | .input d a => (.input 1 (a+6), .op .and (d+6) 1 0)
  | .length d => (.length 1, .op .and (d+6) 1 0)
  | .draw d => (.const 1 0, .op .and (d+6) 1 0)
  | .print a => (.const 1 0, .print (a+6))
  | .jumpIfZero a target => (.const 1 0, .jumpIfZero (a+6) (pos b target))

def compile (pre p : Program) : Program := pre ++ expand (pair pre.length) p

variable {w W : Nat} {x y : List Nat}

structure Rel (off : Nat) (s : Config w) (b : Config W) : Prop where
  pc : b.pc = pos off s.pc
  reg : RegOK s.reg b.reg
  mem : MemOK s.mem b.mem
  dry : s.stream = []
  out : b.output = s.output

def step (p : Program) (x : List Nat) (s : Config w) :=
  match p[s.pc]? with
  | some i => i.exec x s
  | none => s

theorem run_step (p : Program) (x : List Nat) (t : Nat) :
    p.run w x [] (t+1) = step p x (p.run w x [] t) := rfl

theorem one_pair (h : w ≤ W) (aok : ArrayOK w x y) {off : Nat}
    {s : Config w} {b : Config W} (r : Rel off s b) (i : Instr) :
    Rel off (i.exec x s) ((pair off i).2.exec y ((pair off i).1.exec y b)) := by
  have addr := r.reg.2
  have next : b.pc+1+1 = pos off (s.pc+1) := by rw [r.pc, pos_succ]
  cases i with
  | const d x =>
    refine ⟨next, ?_, r.mem, r.dry, r.out⟩
    have a := assign_ok h r.reg d (BitVec.ofNat W x)
    rw [BitVec.setWidth_ofNat_of_le h] at a
    exact a
  | op o d a v =>
    refine ⟨next, ?_, r.mem, r.dry, r.out⟩
    have k := assign_ok h r.reg d (o.eval (b.reg (a+6)) (b.reg (v+6)))
    rw [addr, addr, library_op h] at k
    simp only [pair, Instr.exec, Config.assign, addr]
    exact k
  | load d a =>
    refine ⟨next, ?_, r.mem, r.dry, r.out⟩
    have k := assign_ok h r.reg d (b.mem (b.reg (a+6)))
    rw [addr, r.mem] at k
    simp only [pair, Instr.exec, Config.assign, addr]
    exact k
  | store a v =>
    refine ⟨next, scratch_ok r.reg, ?_, r.dry, r.out⟩
    simp only [pair, Instr.exec, Config.assign, addr,
      show a+6 ≠ 1 by omega, show v+6 ≠ 1 by omega, ite_false]
    exact store_ok h r.mem (s.reg a) (s.reg v)
  | input d a =>
    refine ⟨next, ?_, r.mem, r.dry, r.out⟩
    have z := assign_ok h r.reg d (BitVec.ofNat W (y.getD (b.reg (a+6)).toNat 0))
    rw [addr, BitVec.toNat_setWidth_of_le h, BitVec.setWidth_ofNat_of_le h, aok.2] at z
    simp only [pair, Instr.exec, Config.assign, addr, BitVec.toNat_setWidth_of_le h]
    exact z
  | length d =>
    refine ⟨next, ?_, r.mem, r.dry, r.out⟩
    have z := assign_ok h r.reg d (BitVec.ofNat W y.length)
    rw [BitVec.setWidth_ofNat_of_le h, ← aok.1] at z
    simp only [pair, Instr.exec, Config.assign, ← aok.1]
    exact z
  | draw d =>
    refine ⟨next, ?_, r.mem, ?_, r.out⟩
    · simp only [Instr.exec, r.dry, List.headD_nil]
      have a := assign_ok h r.reg d (BitVec.ofNat W 0)
      rw [BitVec.setWidth_ofNat_of_le h] at a
      exact a
    · simp [Instr.exec, r.dry]
  | print a =>
    refine ⟨next, scratch_ok r.reg, r.mem, r.dry, ?_⟩
    simp only [pair, Instr.exec, Config.assign, addr, show a+6 ≠ 1 by omega, ite_false,
      BitVec.toNat_setWidth_of_le h, r.out]
  | jumpIfZero a target =>
    refine ⟨?_, scratch_ok r.reg, r.mem, r.dry, r.out⟩
    have zero : (s.reg a).setWidth W = 0 ↔ s.reg a = 0 := by
      rw [BitVec.toNat_eq, BitVec.toNat_setWidth_of_le h, BitVec.toNat_eq (x := s.reg a)]
      simp
    simp only [pair, Instr.exec, Config.assign,
      show a+6 ≠ 1 by omega, ite_false, addr, zero]
    split <;> first | rfl | exact next

theorem two_steps (h : w ≤ W) (aok : ArrayOK w x y) (pre p : Program)
    {s : Config w} {b : Config W} (r : Rel pre.length s b) :
    Rel pre.length (step p x s)
      (step (compile pre p) y (step (compile pre p) y b)) := by
  obtain ⟨f₁,f₂⟩ := code_fetch (pair pre.length) pre p s.pc
  rw [← r.pc] at f₁ f₂
  cases a : p[s.pc]? with
  | none =>
    rw [a] at f₁
    rw [step, a]
    have fixed : step (compile pre p) y b = b := by rw [step, compile, f₁]; rfl
    rw [fixed,fixed]
    exact r
  | some i =>
    rw [a] at f₁ f₂
    have pc : ((pair pre.length i).1.exec y b).pc = b.pc+1 := by cases i <;> rfl
    have first : step (compile pre p) y b = ((pair pre.length i).1.exec y b) := by
      rw [step, compile, f₁]; rfl
    rw [first, step, a, step, compile, pc, f₂]
    exact one_pair h aok r i

theorem simulate (h : w ≤ W) (aok : ArrayOK w x y) (pre p : Program) (k : Nat)
    (r : Rel pre.length (p.run w x [] 0) ((compile pre p).run W y [] k)) (t : Nat) :
    Rel pre.length (p.run w x [] t) ((compile pre p).run W y [] (k+2*t)) := by
  induction t with
  | zero => exact r
  | succ t ih =>
    rw [show k+2*(t+1) = k+2*t+2 by omega, run_step, run_step, run_step]
    exact two_steps h aok pre p ih

theorem verdict (h : w ≤ W) (aok : ArrayOK w x y) (pre p : Program) (k : Nat)
    (r : Rel pre.length (p.run w x [] 0) ((compile pre p).run W y [] k)) (t : Nat)
    (v : List Nat) (out : p.Outputs w x [] v t) {budget : Nat} (time : k+2*t ≤ budget) :
    (compile pre p).Outputs W y [] v budget := by
  have a := simulate h aok pre p k r t
  have halt : (compile pre p).length ≤ ((compile pre p).run W y [] (k+2*t)).pc := by
    rw [a.pc, compile, List.length_append, expand_len, pos]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ out.1) _
  have same : (compile pre p).run W y [] budget = (compile pre p).run W y [] (k+2*t) := by
    induction time with
    | refl => rfl
    | step _ ih => rw [run_step, ih, step, List.getElem?_eq_none halt]
  rw [Program.Outputs, same]
  exact ⟨halt, a.out.trans out.2⟩

#print axioms one_pair
#print axioms two_steps
#print axioms simulate
#print axioms verdict
end Widen.Library
