import InPlace
import Start
namespace Widen.Memory
open RamLinearTime RamLinearTime.InMemory
noncomputable section

def prelude165 (c : Nat) : Program :=
  [.const 3 1, .op .or 6 0 0, .const 4 c,
   .op .shiftRight 0 0 3, .op .add 5 5 4, .branchIfLess 9 0 3,
   .op .shiftLeft 0 3 5, .op .sub 0 0 3, .op .and 7 1 0, .op .and 8 2 0]

def widen (c : Nat) (p : Program) : Program := compile (prelude165 c) p
variable {w W : Nat} (c : Nat) (p : Program) (x : Input) (t u : Nat) (y : List Nat)

def frame (i : Nat) : Config W where
  pc := if i < bits x.length then 3 else 6
  reg := fun
    | 0 => BitVec.ofNat W (x.length >>> i)
    | 1 => BitVec.ofNat W t
    | 2 => BitVec.ofNat W u
    | 3 => 1
    | 4 => BitVec.ofNat W c
    | 5 => BitVec.ofNat W (c*i)
    | 6 => BitVec.ofNat W x.length
    | _ => 0
  mem := fun a => BitVec.ofNat W ((x.entries ++ y).getD a.toNat 0)
  guesses := []

theorem cfg_eq {a b : Config W} (pc : a.pc = b.pc) (regs : ∀ j, a.reg j = b.reg j)
    (mem : a.mem = b.mem) (dry : a.guesses = b.guesses) : a = b := by
  cases a; cases b
  simp only [Config.mk.injEq]
  exact ⟨pc, funext regs, mem, dry⟩

theorem setup :
    (widen c p).runOn W x [t,u] y 3 = frame c x t u y 0 := by
  apply cfg_eq
  · rfl
  · intro j
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 =>
      simp [Program.runOn, iterate165, widen, compile, prelude165, Instr.exec, Program.fetch,
        List.getD_eq_getElem?_getD, Config.assign, Function.update, Op.eval, frame]
  · rfl
  · rfl

theorem cycle (nn : x.length < 2^W) {i : Nat} (more : i < bits x.length) :
    iterate165 (step (widen c p)) 3 (frame (W := W) c x t u y i) = frame c x t u y (i+1) := by
  let a := frame (W := W) c x t u y i
  have at3 : (widen c p).fetch a = .op .shiftRight 0 0 3 := by
    rw [Program.fetch, show a.pc = 3 by exact ite_eq_left more]
    rfl
  let b := (Instr.op .shiftRight 0 0 3).exec a
  have at4 : (widen c p).fetch b = .op .add 5 5 4 := by
    rw [Program.fetch, show b.pc = 4 by change a.pc+1 = 4; rw [show a.pc = 3 by exact ite_eq_left more]]
    rfl
  let d := (Instr.op .add 5 5 4).exec b
  have at5 : (widen c p).fetch d = .branchIfLess 9 0 3 := by
    rw [Program.fetch, show d.pc = 5 by change a.pc+1+1 = 5; rw [show a.pc = 3 by exact ite_eq_left more]]
    rfl
  have first : step (widen c p) a = b := by rw [step, at3]
  have second : step (widen c p) b = d := by rw [step, at4]
  change step (widen c p) (step (widen c p) (step (widen c p) a)) = _
  rw [first,second,step,at5]
  apply cfg_eq
  · change (if (0 : BitVec W) < (BitVec.ofNat W (x.length >>> i) >>> (1 : BitVec W).toNat)
              then 3 else a.pc+1+1+1) = _
    rw [shift_exact nn, show a.pc = 3 by exact ite_eq_left more]
    have pos : 0 < x.length := Nat.lt_of_lt_of_le (by decide) x.two_le
    simp only [remaining pos nn, frame]
  · intro j
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 =>
      simp [a, b, d, frame, Instr.exec, Config.assign, Function.update, Op.eval,
        Nat.mul_succ, BitVec.ofNat_add] <;> exact shift_exact nn i
  · rfl
  · rfl

theorem reach (nn : x.length < 2^W) (i : Nat) (hi : i ≤ bits x.length) :
    (widen c p).runOn W x [t,u] y (3+3*i) = frame c x t u y i := by
  induction i with
  | zero => exact setup c p x t u y
  | succ i ih =>
    have add (j k : Nat) : (widen c p).runOn W x [t,u] y (j+k) =
        iterate165 (step (widen c p)) k ((widen c p).runOn W x [t,u] y j) := iter_add _ j k _
    rw [show 3+3*(i+1) = 3+3*i+3 by omega, add, ih (by omega)]
    exact cycle c p x t u y nn hi

#print axioms setup
#print axioms cycle
#print axioms reach
end
end Widen.Memory
