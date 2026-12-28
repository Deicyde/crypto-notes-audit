import Separate
import Start
namespace Widen.Library
open Complexity.WordRAM

def prelude165 (c : Nat) : Program :=
  [.input 0 5, .const 2 1, .const 3 c,
   .op .shiftRight 0 0 2, .op .add 4 4 3, .op .less 1 0 2, .jumpIfZero 1 3,
   .op .shiftLeft 0 2 4, .op .sub 0 0 2]

def widen (c : Nat) (p : Program) := compile (prelude165 c) p

variable {W : Nat} (c : Nat) (p : Program) (n : Nat) (tail : List Nat)

def frame (i : Nat) : Config W where
  pc := if i < bits n then 3 else 7
  reg := fun
    | 0 => BitVec.ofNat W (n >>> i)
    | 1 => if i < bits n then 0 else 1
    | 2 => 1
    | 3 => BitVec.ofNat W c
    | 4 => BitVec.ofNat W (c*i)
    | _ => 0
  mem := fun _ => 0
  stream := []
  output := []

theorem cfg_eq {a b : Config W} (pc : a.pc = b.pc) (regs : ∀ j, a.reg j = b.reg j)
    (mem : a.mem = b.mem) (dry : a.stream = b.stream) (out : a.output = b.output) : a = b := by
  cases a; cases b
  simp only [Config.mk.injEq]
  exact ⟨pc, funext regs, mem, dry, out⟩

theorem setup : (widen c p).run W (n::tail) [] 3 = frame c n 0 := by
  apply cfg_eq
  · rfl
  · intro j
    match j with
    | 0 => exact congrArg (BitVec.ofNat W) Nat.shiftRight_zero.symm
    | 1 | 2 | 3 | 4 | _+5 => rfl
  · rfl
  · rfl
  · rfl

theorem less_one {n : Nat} (positive : 0 < n) (nn : n < 2^W) (i : Nat) :
    Op.less.eval (BitVec.ofNat W (n >>> i)) 1 = if i < bits n then 0 else 1 := by
  have wp : 0 < W := by
    by_cases h : W = 0
    · simp [h] at nn; omega
    · omega
  have one : (1 : BitVec W).toNat = 1 := BitVec.toNat_one wp
  have comp : (BitVec.ofNat W (n >>> i) < 1) ↔ ¬ i < bits n := by
    rw [← remaining positive nn i, BitVec.lt_def, BitVec.lt_def, one]
    change _ < 1 ↔ ¬ 0 < _
    omega
  simp only [Op.eval, comp, ite_not]

theorem cycle (positive : 0 < n) (nn : n < 2^W) {i : Nat} (more : i < bits n) :
    iterate165 (step (widen c p) (n::tail)) 4 (frame (W := W) c n i) = frame c n (i+1) := by
  let a := frame (W := W) c n i
  let b := (Instr.op .shiftRight 0 0 2).exec (n::tail) a
  let d := (Instr.op .add 4 4 3).exec (n::tail) b
  let e := (Instr.op .less 1 0 2).exec (n::tail) d
  let f := (Instr.jumpIfZero 1 3).exec (n::tail) e
  have ia : a.pc = 3 := ite_eq_left more
  have first : step (widen c p) (n::tail) a = b := by rw [step, ia]; rfl
  have second : step (widen c p) (n::tail) b = d := by
    rw [step, show b.pc = 4 by change a.pc+1 = 4; rw [ia]];rfl
  have third : step (widen c p) (n::tail) d = e := by
    rw [step, show d.pc = 5 by change a.pc+1+1 = 5; rw [ia]];rfl
  have fourth : step (widen c p) (n::tail) e = f := by
    rw [step, show e.pc = 6 by change a.pc+1+1+1 = 6; rw [ia]];rfl
  have z : f.reg 0 = BitVec.ofNat W (n >>> (i+1)) := shift_exact nn i
  have val : e.reg 1 = if i+1 < bits n then 0 else 1 := by
    change Op.less.eval (f.reg 0) 1 = _
    rw [z, less_one positive nn]
  change iterate165 _ _ a = _
  simp only [iterate165,first,second,third,fourth]
  apply cfg_eq
  · change (if e.reg 1 = 0 then 3 else a.pc+1+1+1+1) = if i+1 < bits n then 3 else 7
    rw [val, ia]
    by_cases h : i+1 < bits n
    · simp [h]
    · have wp : 0 < W := by
        by_cases zz : W = 0
        · simp [zz] at nn; omega
        · omega
      simp [h, Nat.ne_of_gt wp]
  · intro j
    match j with
    | 0 => exact z
    | 1 => exact val
    | 2 | 3 | _+5 => rfl
    | 4 =>
      change BitVec.ofNat W (c*i) + BitVec.ofNat W c = BitVec.ofNat W (c*(i+1))
      rw [Nat.mul_succ, BitVec.ofNat_add]
  · rfl
  · rfl
  · rfl

theorem run_add (q : Program) (x : List Nat) (j k : Nat) :
    q.run W x [] (j+k) = iterate165 (step q x) k (q.run W x [] j) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, run_step, iterate165, ih]

theorem reach (positive : 0 < n) (nn : n < 2^W) (i : Nat) (hi : i ≤ bits n) :
    (widen c p).run W (n::tail) [] (3+4*i) = frame c n i := by
  induction i with
  | zero => exact setup c p n tail
  | succ i ih =>
    rw [show 3+4*(i+1) = 3+4*i+4 by omega, run_add, ih (by omega)]
    exact cycle c p n tail positive nn hi

#print axioms setup
#print axioms cycle
#print axioms reach
end Widen.Library
