import Interface

/-! In-memory simulation against the source instructions.
Every compiled slot has two instructions. Slot zero writes scratch register 1,
and slot one commits the masked result, performs a store or branches. -/
namespace Widen.Memory
open RamLinearTime RamLinearTime.InMemory
noncomputable section

def pair (b : Nat) : Instr → Instr × Instr
  | .const d v => (.const 1 v, .op .and (d+6) 1 0)
  | .op o d a r => (.op o 1 (a+6) (r+6), .op .and (d+6) 1 0)
  | .load d a => (.load 1 (a+6), .op .and (d+6) 1 0)
  | .store a r => (.const 1 0, .store (a+6) (r+6))
  | .branchIfEq a r target => (.const 1 0, .branchIfEq (a+6) (r+6) (pos b target))
  | .branchIfLess a r target => (.const 1 0, .branchIfLess (a+6) (r+6) (pos b target))
  | .accept => (.accept,.accept)
  | .reject => (.reject,.reject)
  | .guess d => (.const 1 0, .op .and (d+6) 1 0)

def compile (pre p : Program) : Program := pre ++ expand (pair pre.length) p

variable {w W : Nat}

structure Rel (off : Nat) (s : Config w) (b : Config W) : Prop where
  pc : b.pc = pos off s.pc
  reg : RegOK s.reg b.reg
  mem : MemOK s.mem b.mem
  dry : s.guesses = []

def step (p : Program) (s : Config w) := (p.fetch s).exec s

theorem fetch_pair (pre p : Program) {s : Config w} {b : Config W} (r : Rel pre.length s b) :
    (compile pre p).fetch b = (pair pre.length (p.fetch s)).1 ∧
    (compile pre p).getD (b.pc+1) .reject = (pair pre.length (p.fetch s)).2 := by
  simp only [Program.fetch, compile, List.getD_eq_getElem?_getD, r.pc,
    (code_fetch (pair pre.length) pre p s.pc).1, (code_fetch (pair pre.length) pre p s.pc).2]
  cases p[s.pc]? <;> exact ⟨rfl,rfl⟩

theorem twice (pre p : Program) {s : Config w} {b : Config W} (r : Rel pre.length s b) :
    step (compile pre p) (step (compile pre p) b) =
      (pair pre.length (p.fetch s)).2.exec ((pair pre.length (p.fetch s)).1.exec b) := by
  obtain ⟨a,z⟩ := fetch_pair pre p r
  unfold step
  rw [a]
  cases i : p.fetch s <;> rw [i] at a z
  all_goals first
    | (change ((compile pre p).getD (b.pc+1) .reject).exec _ = _; rw [z])
    | (change ((compile pre p).fetch b).exec b = _; rw [a]; rfl)

theorem one_pair (h : w ≤ W) {off : Nat} {s : Config w} {b : Config W} (r : Rel off s b)
    (i : Instr) :
    Rel off (i.exec s) ((pair off i).2.exec ((pair off i).1.exec b)) := by
  have addr := r.reg.2
  have next : b.pc+1+1 = pos off (s.pc+1) := by rw [r.pc, pos_succ]
  cases i with
  | accept | reject => exact r
  | const d x =>
    refine ⟨next, ?_, r.mem, r.dry⟩
    have a := assign_ok h r.reg d (BitVec.ofNat W x)
    rw [BitVec.setWidth_ofNat_of_le h] at a
    exact a
  | op o d a v =>
    refine ⟨next, ?_, r.mem, r.dry⟩
    have k := assign_ok h r.reg d (o.eval (b.reg (a+6)) (b.reg (v+6)))
    rw [addr, addr, memory_op h] at k
    simp only [pair, Instr.exec, Config.assign, addr]
    exact k
  | load d a =>
    refine ⟨next, ?_, r.mem, r.dry⟩
    have k := assign_ok h r.reg d (b.mem (b.reg (a+6)))
    rw [addr, r.mem] at k
    simp only [pair, Instr.exec, Config.assign, addr]
    exact k
  | store a v =>
    refine ⟨next, scratch_ok r.reg, ?_, r.dry⟩
    simp only [pair, Instr.exec, Config.assign, Function.update, addr,
      show a+6 ≠ 1 by omega, show v+6 ≠ 1 by omega, ite_false]
    exact store_ok h r.mem (s.reg a) (s.reg v)
  | branchIfEq a v target | branchIfLess a v target =>
    refine ⟨?_, scratch_ok r.reg, r.mem, r.dry⟩
    simp only [pair, Instr.exec, Config.assign, Function.update,
      show a+6 ≠ 1 by omega, show v+6 ≠ 1 by omega, ite_false, addr, wide_eq h, wide_lt h]
    split <;> first | rfl | exact next
  | guess d =>
    refine ⟨next, ?_, r.mem, ?_⟩
    · simp only [Instr.exec, r.dry, List.headD_nil]
      have a := assign_ok h r.reg d (BitVec.ofNat W 0)
      rw [BitVec.setWidth_ofNat_of_le h] at a
      exact a
    · simp [Instr.exec, r.dry]

theorem simulate (h : w ≤ W) (pre p : Program) {s : Config w} {b : Config W}
    (r : Rel pre.length s b) (t : Nat) :
    Rel pre.length (iterate165 (step p) t s)
      (iterate165 (step (compile pre p)) (2*t) b) := by
  induction t with
  | zero => exact r
  | succ t ih =>
    rw [show 2*(t+1) = 2*t+2 by omega, iterate165, iterate165, iterate165, twice pre p ih]
    exact one_pair h ih _

theorem end_verdict (pre p : Program) {s : Config w} {b : Config W}
    (r : Rel pre.length s b) (halt : p.fetch s ∈ [.accept,.reject]) (extra : Nat) :
    (compile pre p).fetch (iterate165 (step (compile pre p)) extra b) = p.fetch s := by
  have a := (fetch_pair pre p r).1
  have same : (compile pre p).fetch b = p.fetch s := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at halt
    rw [a]; rcases halt with z|z <;> rw [z] <;> rfl
  have fixed : step (compile pre p) b = b := by
    rw [step, same]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at halt
    rcases halt with z|z <;> rw [z] <;> rfl
  have still : iterate165 (step (compile pre p)) extra b = b := by
    induction extra with
    | zero => rfl
    | succ _ ih => rw [iterate165, ih, fixed]
  rw [still, same]

#print axioms fetch_pair
#print axioms twice
#print axioms one_pair
#print axioms simulate
#print axioms end_verdict
end
end Widen.Memory
