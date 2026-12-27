import RamLinearTime.Statements
import RamLinearTime.Background.Growth
import RamLinearTime.Background.Polynomial
import Shared.Complexity.WordRAM.Basic

/-!
At n = 16, a source whose acceptance changes from t = 128 to t = 256
forces a verifier with word multiplier at least two. Both deadlines are
powers of two in the d = 2 window. We use the actual certificate lengths
and both forms of the verifier contract in Statements.lean.
-/
namespace RamLinearTime.Clock165

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem lengths (C : ℕ) :
    certificateLength C 128 = 32*C ∧ certificateLength C 256 = 64*C := by
  have t3 : tower 3 = 16 := by
    rw [tower_succ 2, tower_succ 1, tower_succ 0, tower_zero]
    decide
  have t4 : tower 4 = 65536 := by rw [tower_succ 3, t3]; decide
  have a : 3 < logStar 128 := lt_logStar_iff.mpr (by rw [t3]; decide)
  have b : logStar 128 ≤ 4 := logStar_le_iff.mpr (by rw [t4]; decide)
  have c : 3 < logStar 256 := lt_logStar_iff.mpr (by rw [t3]; decide)
  have d : logStar 256 ≤ 4 := logStar_le_iff.mpr (by rw [t4]; decide)
  rw [certificateLength_eq, certificateLength_eq, show logStar 128 = 4 by omega,
    show logStar 256 = 4 by omega]
  omega

theorem truncate {C : ℕ} (y : List ℕ) (hy : y ∈ strings 32 (64*C)) :
    y.take (32*C) ∈ strings 32 (32*C) := by
  have len := hy.1
  refine ⟨by rw [List.length_take, len, min_eq_left (by omega)], ?_⟩
  exact fun a h => hy.2 a (List.mem_of_mem_take h)

theorem visible (front suffix y : List ℕ) (C : ℕ) (len : y.length = 64*C) (i : BitVec 5) :
    (front ++ y.take (32*C) ++ suffix).getD i.toNat 0 =
      (front ++ y ++ suffix).getD i.toNat 0 := by
  by_cases zero : C = 0
  · have nil : y = [] := List.length_eq_zero_iff.mp (by omega)
    simp [nil]
  have small : i.toNat < 32 := i.isLt
  have hi : i.toNat < (front ++ y.take (32*C)).length := by
    rw [List.length_append, List.length_take, len]
    omega
  conv_rhs =>
    rw [← List.take_append_drop (32*C) y, ← List.append_assoc front,
      List.append_assoc (front ++ y.take (32*C))]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wrapped : BitVec.ofNat 5 128 = BitVec.ofNat 5 256 := by
  rw [BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]

namespace Library
open Complexity.WordRAM

def Body (M V : Machine) (K : ℕ) (x : Input) (t m : ℕ) : Prop :=
    let w := V.wordLength x.entries
    let Says (y : List ℕ) (u answer : ℕ) := V.program.Outputs w ([x.length, t] ++ x.entries ++ y ++ [u]) [] [answer] (K * m)
    (∀ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, Says y u 1 ∨ Says y u 0) ∧
    (M.Outputs x.entries [1] t ↔ ∃ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, Says y u 1)

theorem same_run (p : Program) (x : Input) (y : List ℕ) (C : ℕ)
    (hy : y.length = 64*C) (u s : ℕ) :
    p.run 5 ([x.length,128] ++ x.entries ++ y.take (32*C) ++ [u]) [] s =
      p.run 5 ([x.length,256] ++ x.entries ++ y ++ [u]) [] s := by
  have len : BitVec.ofNat 5 ([x.length,128] ++ x.entries ++ y.take (32*C) ++ [u]).length =
      BitVec.ofNat 5 ([x.length,256] ++ x.entries ++ y ++ [u]).length := by
    rw [BitVec.toNat_eq]
    simp only [BitVec.toNat_ofNat, List.length_append, List.length_take, hy, List.length_cons, List.length_nil]
    omega
  have cell (i : BitVec 5) :
      BitVec.ofNat 5 (([x.length,128] ++ x.entries ++ y.take (32*C) ++ [u]).getD i.toNat 0) =
      BitVec.ofNat 5 (([x.length,256] ++ x.entries ++ y ++ [u]).getD i.toNat 0) := by
    rw [visible _ _ _ C hy i]
    simp only [List.append_assoc]
    generalize i.toNat = j
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => exact wrapped
      | succ _ => rfl
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [Program.run, ih]
    split
    · rename_i instr h
      cases instr <;> simp only [Instr.exec, cell, len]
    · rfl

theorem need_width (M V : Machine) (C K : ℕ) (x : Input) (n : x.length = 16)
    (early : ¬M.Outputs x.entries [1] 128) (late : M.Outputs x.entries [1] 256)
    (v0 : Body M V K x 128 (certificateLength C 128))
    (v1 : Body M V K x 256 (certificateLength C 256)) : 1 ≤ V.factor := by
  by_contra! small
  have narrow : V.factor = 0 := by omega
  have width : V.wordLength x.entries = 5 := by
    rw [Machine.wordLength, narrow, x.scale_eq, n]
    rfl
  rw [(lengths C).1] at v0
  rw [(lengths C).2] at v1
  have total := v0.1
  obtain ⟨y, hy, pass⟩ := v1.2.mp late
  apply early
  apply v0.2.mpr
  rw [width] at hy pass total ⊢
  have hz := truncate y hy
  refine ⟨y.take (32*C), hz, ?_⟩
  intro u hu
  rcases total _ hz u hu with a|b
  · exact a
  have good : V.program.Outputs 5 ([x.length,256] ++ x.entries ++ y ++ [u]) [] [1] (K * (64*C)) := pass u hu
  unfold Program.Outputs at good
  rw [← same_run V.program x y C hy.1 u _] at good
  have good' : V.program.Outputs 5 ([x.length,128] ++ x.entries ++ y.take (32*C) ++ [u]) [] [1] (K * (64*C)) := good
  have eq := Program.Outputs.unique b good'
  simp at eq

#print axioms need_width
end Library

namespace Memory
open InMemory

def Body (M V : Machine) (K : ℕ) (x : Input) (t m : ℕ) : Prop :=
      let w := (V.factor + 1) * (x.length.log2 + 1)
      let after (y : List ℕ) (u : ℕ) := V.program.fetch (V.program.runOn w x [t, u] y (K * m))
      (∀ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, after y u ∈ [.accept, .reject]) ∧
      (M.after x [] t = .accept ↔ ∃ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, after y u = .accept)

theorem same_run (p : Program) (x : Input) (y : List ℕ) (C : ℕ)
    (hy : y.length = 64*C) (u s : ℕ) :
    p.runOn 5 x [128,u] (y.take (32*C)) s = p.runOn 5 x [256,u] y s := by
  have reg : (fun r => BitVec.ofNat 5 ((x.length::[128,u]).getD r 0)) =
      (fun r => BitVec.ofNat 5 ((x.length::[256,u]).getD r 0)) := by
    funext r
    cases r with
    | zero => rfl
    | succ r =>
      cases r with
      | zero => exact wrapped
      | succ _ => rfl
  have mem : (fun i : BitVec 5 => BitVec.ofNat 5 ((x.entries ++ y.take (32*C)).getD i.toNat 0)) =
      (fun i : BitVec 5 => BitVec.ofNat 5 ((x.entries ++ y).getD i.toNat 0)) := by
    funext i
    have eq := visible x.entries [] y C hy i
    simp only [List.append_nil] at eq
    rw [eq]
  unfold Program.runOn
  rw [reg, mem]

theorem reject_stays (p : Program) (x : Input) (w u s t : ℕ) (y : List ℕ)
    (reject : p.fetch (p.runOn w x [128,u] y s) = .reject) (le : s ≤ t) :
    p.fetch (p.runOn w x [128,u] y t) = .reject := by
  induction le with
  | refl => exact reject
  | @step t _ ih =>
    have step : p.runOn w x [128,u] y (t+1) =
        (p.fetch (p.runOn w x [128,u] y t)).exec (p.runOn w x [128,u] y t) :=
      Function.iterate_succ_apply' _ _ _
    rw [step, ih]
    exact ih

theorem need_width (M V : Machine) (C K : ℕ) (x : Input) (n : x.length = 16)
    (early : M.after x [] 128 ≠ .accept) (late : M.after x [] 256 = .accept)
    (v0 : Body M V K x 128 (certificateLength C 128))
    (v1 : Body M V K x 256 (certificateLength C 256)) : 1 ≤ V.factor := by
  by_contra! small
  have narrow : V.factor = 0 := by omega
  have width : (V.factor + 1) * (x.length.log2 + 1) = 5 := by rw [narrow, n]; rfl
  rw [(lengths C).1] at v0
  rw [(lengths C).2] at v1
  have total := v0.1
  obtain ⟨y, hy, pass⟩ := v1.2.mp late
  apply early
  apply v0.2.mpr
  rw [width] at hy pass total ⊢
  have hz := truncate y hy
  refine ⟨y.take (32*C), hz, ?_⟩
  intro u hu
  have answer := total _ hz u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at answer
  rcases answer with a|b
  · exact a
  have good : V.program.fetch (V.program.runOn 5 x [256,u] y (K * (64*C))) = .accept := pass u hu
  rw [← same_run V.program x y C hy.1 u _] at good
  have bad := reject_stays V.program x 5 u _ _ _ b (Nat.mul_le_mul_left K (by omega : 32*C ≤ 64*C))
  rw [bad] at good
  contradiction

#print axioms need_width
end Memory
end RamLinearTime.Clock165

namespace RamLinearTime.Clock165
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- The two deadlines in the power-of-two restriction to Theorem 1.3. -/
def sample : Input := ⟨List.replicate 16 0, by decide, by simp⟩

def OnPowers (P : Input → ℕ → Prop) : Prop :=
  ∀ x : Input, ∀ t : ℕ, x.length ≤ t → t ≤ x.length ^ 2 → (∃ i : ℕ, t = 2^i) → P x t

theorem pair {P : Input → ℕ → Prop} (h : OnPowers P) : P sample 128 ∧ P sample 256 :=
  ⟨h sample 128 (by decide) (by decide) ⟨7, rfl⟩,
   h sample 256 (by decide) (by decide) ⟨8, rfl⟩⟩

theorem decrement (k : ℕ) (lt : k < 63) :
    BitVec.ofNat 10 (64-k) - BitVec.ofNat 10 1 = BitVec.ofNat 10 (64-(k+1)) ∧
    BitVec.ofNat 10 (63-k) ≠ BitVec.ofNat 10 0 := by
  constructor
  · rw [BitVec.toNat_eq, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  · rw [Ne, BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

namespace Library
open Complexity.WordRAM

/-- The exact d = 2 library clock of verifier-width/Clocks.md. -/
def code : Program :=
  [Instr.length 0, Instr.const 1 1, Instr.op Op.mul 1 1 0, Instr.op Op.mul 1 1 0, Instr.const 2 4,
   Instr.op Op.div 1 1 2, Instr.const 2 1, Instr.op Op.sub 1 1 2, Instr.jumpIfZero 1 10,
   Instr.jumpIfZero 3 7, Instr.print 2]

def clock : Machine := ⟨code, 1⟩

def Ready (c : Config 10) (k : ℕ) : Prop :=
  c.pc = 7 ∧ c.reg 1 = BitVec.ofNat 10 (64-k) ∧ c.reg 2 = BitVec.ofNat 10 1 ∧ c.reg 3 = 0 ∧ c.output = []

theorem sub : code[7]? = some (Instr.op Op.sub 1 1 2) := rfl
theorem test : code[8]? = some (Instr.jumpIfZero 1 10) := rfl
theorem jump : code[9]? = some (Instr.jumpIfZero 3 7) := rfl
theorem print_one : code[10]? = some (Instr.print 2) := rfl

theorem advance (s k : ℕ) (lt : k < 63) (h : Ready (code.run 10 sample.entries [] s) k) :
    Ready (code.run 10 sample.entries [] (s+3)) (k+1) := by
  obtain ⟨pc, counter, one, zero, out⟩ := h
  obtain ⟨dec, nz⟩ := decrement k lt
  simp [Ready, Program.run, pc, sub, test, jump, Instr.exec, Config.assign, Op.eval, counter, one,
    zero, out, dec, nz]

theorem ready (k : ℕ) (le : k ≤ 63) : Ready (code.run 10 sample.entries [] (3*k+7)) k := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    rw [show 3*(k+1)+7 = 3*k+7+3 by omega]
    exact advance _ k le (ih (by omega))

theorem finish (s : ℕ) (h : Ready (code.run 10 sample.entries [] s) 63) :
    ¬code.Outputs 10 sample.entries [] [1] (s+2) ∧ code.Outputs 10 sample.entries [] [1] (s+3) := by
  obtain ⟨pc, counter, one, _, out⟩ := h
  have len : code.length = 11 := rfl
  have endValue : BitVec.ofNat 10 (64-63) - BitVec.ofNat 10 1 = 0 := rfl
  unfold Program.Outputs
  rw [len]
  simp [Program.run, pc, sub, test, print_one, Instr.exec, Config.assign,
    Op.eval, counter, one, out, endValue]

theorem threshold : ¬clock.Outputs sample.entries [1] 198 ∧ clock.Outputs sample.entries [1] 199 :=
  finish _ (ready 63 le_rfl)

theorem clock_lower_bound (V : Machine) (C K : ℕ)
    (h : OnPowers fun x t => Body clock V K x t (certificateLength C t)) :
    1 ≤ V.factor := by
  have no : ¬clock.Outputs sample.entries [1] 128 := fun h =>
    threshold.1 (Program.Outputs.mono h (by decide : 128 ≤ 198))
  have yes : clock.Outputs sample.entries [1] 256 :=
    Program.Outputs.mono threshold.2 (by decide : 199 ≤ 256)
  exact need_width clock V C K sample rfl no yes (pair h).1 (pair h).2

#print axioms threshold
#print axioms clock_lower_bound
end Library

namespace Memory
open InMemory

/-- The exact d = 2 memory clock of verifier-width/Clocks.md. -/
def code : Program :=
  [Instr.const 1 1, Instr.op Op.mul 1 1 0, Instr.op Op.mul 1 1 0, Instr.const 2 4, Instr.op Op.div 1 1 2,
   Instr.const 2 1, Instr.op Op.sub 1 1 2, Instr.branchIfEq 1 3 9, Instr.branchIfEq 3 3 6, Instr.accept]

def clock : Machine := ⟨code, 1⟩

theorem deterministic (r : ℕ) : Instr.guess r ∉ clock.program := by simp [clock, code]

def Ready (c : Config 10) (k : ℕ) : Prop :=
  c.pc = 6 ∧ c.reg 1 = BitVec.ofNat 10 (64-k) ∧ c.reg 2 = BitVec.ofNat 10 1 ∧ c.reg 3 = 0

theorem fetch6 (c : Config 10) (h : c.pc = 6) : code.fetch c = Instr.op Op.sub 1 1 2 := by
  rw [Program.fetch, h]; rfl
theorem fetch7 (c : Config 10) (h : c.pc = 7) : code.fetch c = Instr.branchIfEq 1 3 9 := by
  rw [Program.fetch, h]; rfl
theorem fetch8 (c : Config 10) (h : c.pc = 8) : code.fetch c = Instr.branchIfEq 3 3 6 := by
  rw [Program.fetch, h]; rfl
theorem fetch9 (c : Config 10) (h : c.pc = 9) : code.fetch c = Instr.accept := by
  rw [Program.fetch, h]; rfl

theorem advance (s k : ℕ) (lt : k < 63) (h : Ready (code.run 10 sample [] s) k) :
    Ready (code.run 10 sample [] (s+3)) (k+1) := by
  obtain ⟨pc, counter, one, zero⟩ := h
  obtain ⟨dec, nz⟩ := decrement k lt
  have sub := fetch6 _ pc
  have pc7 : (code.run 10 sample [] (s+1)).pc = 7 := by
    rw [Program.run, sub]; exact congrArg Nat.succ pc
  have test := fetch7 _ pc7
  have pc8 : (code.run 10 sample [] (s+2)).pc = 8 := by
    rw [Program.run, test, Program.run, sub]
    simp [Instr.exec, Config.assign, Op.eval, pc, counter, one, zero, dec, nz]
  rw [Program.run, fetch8 _ pc8, Program.run, test, Program.run, sub]
  simp [Ready, Instr.exec, Config.assign, Op.eval, pc, counter, one, zero, dec, nz]

theorem ready (k : ℕ) (le : k ≤ 63) : Ready (code.run 10 sample [] (3*k+6)) k := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    rw [show 3*(k+1)+6 = 3*k+6+3 by omega]
    exact advance _ k le (ih (by omega))

theorem finish (s : ℕ) (h : Ready (code.run 10 sample [] s) 63) :
    code.fetch (code.run 10 sample [] (s+1)) ≠ Instr.accept ∧
    code.fetch (code.run 10 sample [] (s+2)) = Instr.accept := by
  obtain ⟨pc, counter, one, zero⟩ := h
  have sub := fetch6 _ pc
  have pc7 : (code.run 10 sample [] (s+1)).pc = 7 := by
    rw [Program.run, sub]; exact congrArg Nat.succ pc
  have test := fetch7 _ pc7
  constructor
  · intro eq
    rw [test] at eq
    cases eq
  · apply fetch9
    rw [Program.run, test, Program.run, sub]
    simp [Instr.exec, Config.assign, Op.eval, pc, counter, one, zero]

theorem threshold : clock.after sample [] 196 ≠ Instr.accept ∧ clock.after sample [] 197 = Instr.accept :=
  finish _ (ready 63 le_rfl)

theorem persists (s t : ℕ) (h : clock.after sample [] s = Instr.accept) (le : s ≤ t) :
    clock.after sample [] t = Instr.accept := by
  unfold Machine.after at h ⊢
  induction le with
  | refl => exact h
  | step _ ih => rw [Program.run, ih]; exact ih

theorem clock_lower_bound (V : Machine) (C K : ℕ)
    (h : OnPowers fun x t => Body clock V K x t (certificateLength C t)) :
    1 ≤ V.factor := by
  have no : clock.after sample [] 128 ≠ Instr.accept := fun h => threshold.1 (persists 128 196 h (by decide))
  have yes := persists 197 256 threshold.2 (by decide)
  exact need_width clock V C K sample rfl no yes (pair h).1 (pair h).2

#print axioms deterministic
#print axioms threshold
#print axioms clock_lower_bound
end Memory
end RamLinearTime.Clock165

namespace RamLinearTime.Clock165

/-- Check that the body used in the library lower bound really is the one
returned by the original statement, including its rounding rule. -/
theorem Library.from_speedup (h : Speedup) :
    ∃ (V : Complexity.WordRAM.Machine) (C K : ℕ), 1 ≤ V.factor ∧
      ∀ (x : Input) (t : ℕ), x.length ≤ t → t ≤ x.length ^ 2 →
        Library.Body Library.clock V K x t (certificateLength C t) := by
  obtain ⟨V, C, K, good⟩ := h Library.clock 2
  exact ⟨V, C, K, Library.clock_lower_bound V C K (fun x t lo hi _ => good x t lo hi), good⟩

/-- The same check for the memory model. The actual source and verifier
no-guess requirements are retained. -/
theorem Memory.from_speedup (h : InMemorySpeedup) :
    ∃ (V : InMemory.Machine) (C K : ℕ), (∀ r, InMemory.Instr.guess r ∉ V.program) ∧ 1 ≤ V.factor ∧
      ∀ (x : Input) (t : ℕ), x.length ≤ t → t ≤ x.length ^ 2 →
        Memory.Body Memory.clock V K x t (certificateLength C t) := by
  obtain ⟨V, C, K, det, good⟩ := h Memory.clock 2 Memory.deterministic
  exact ⟨V, C, K, det, Memory.clock_lower_bound V C K (fun x t lo hi _ => good x t lo hi), good⟩

#print axioms Library.from_speedup
#print axioms Memory.from_speedup
end RamLinearTime.Clock165
