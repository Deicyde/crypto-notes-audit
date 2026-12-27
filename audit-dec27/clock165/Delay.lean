import Clock165

/-!
For every fixed k ≥ 2, a finite deterministic source can separate the
deadlines k and 2k on every input. The program may depend on k. No
uniform machine for varying deadlines is asserted.
-/
namespace RamLinearTime.Clock165.Delay

namespace LibCode
open Complexity.WordRAM

def code (k : ℕ) : Program :=
  List.replicate k (Instr.const 0 0) ++ [Instr.const 0 1, Instr.print 0]

theorem prefix_run (k w : ℕ) (xs : List ℕ) (s : ℕ) (le : s ≤ k) :
    ((code k).run w xs [] s).pc = s ∧ ((code k).run w xs [] s).output = [] := by
  induction s with
  | zero => exact ⟨rfl, rfl⟩
  | succ s ih =>
    obtain ⟨pc, out⟩ := ih (by omega)
    have lt : s < k := le
    have next : (code k)[s]? = some (Instr.const 0 0) := by
      unfold code
      rw [List.getElem?_append_left (by simpa using lt)]
      simp [List.getElem?_replicate, lt]
    simp only [Program.run, pc, next, Instr.exec, Config.assign, out] <;> simp

theorem answers (k w : ℕ) (xs : List ℕ) (hk : 2 ≤ k) (pos : 0 < w) :
    ¬(code k).Outputs w xs [] [1] k ∧ (code k).Outputs w xs [] [1] (2*k) := by
  obtain ⟨pc, out⟩ := prefix_run k w xs k le_rfl
  have len : (code k).length = k + 2 := by simp [code]
  constructor
  · intro yes
    have halted := yes.1
    rw [pc, len] at halted
    omega
  · have setup : (code k)[k]? = some (Instr.const 0 1) := by
      unfold code
      rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
      rfl
    have print : (code k)[k+1]? = some (Instr.print 0) := by
      unfold code
      rw [List.getElem?_append_right (by simp), List.length_replicate,
        show k + 1 - k = 1 by omega]
      rfl
    have one : 1 < 2 ^ w := Nat.one_lt_two_pow pos.ne'
    refine Program.Outputs.mono (t := k+2) ?_ (by omega)
    unfold Program.Outputs
    rw [len]
    simp only [Program.run, pc, setup, print, Instr.exec, Config.assign, out, if_true,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt one]
    exact ⟨le_rfl, rfl⟩

end LibCode

theorem lib (k : ℕ) (hk : 2 ≤ k) :
    ∃ M : Complexity.WordRAM.Machine, ∀ x : Input,
      ¬ M.Outputs x.entries [1] k ∧ M.Outputs x.entries [1] (2*k) := by
  let M : Complexity.WordRAM.Machine := ⟨LibCode.code k, 0⟩
  refine ⟨M, fun x => LibCode.answers k (M.wordLength x.entries) x.entries hk ?_⟩
  simp [M, Complexity.WordRAM.Machine.wordLength]

namespace MemCode
open InMemory

def code (k : ℕ) : Program :=
  List.replicate (k+1) (Instr.const 0 0) ++ [Instr.accept]

theorem next {k w : ℕ} (c : Config w) (lt : c.pc < k+1) :
    (code k).fetch c = Instr.const 0 0 := by
  unfold Program.fetch code
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using lt)]
  simp [List.getElem?_replicate, lt]

theorem prefix_run (k w : ℕ) (x : Input) (s : ℕ) (le : s ≤ k+1) :
    ((code k).run w x [] s).pc = s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have pc := ih (by omega)
    have lt : ((code k).run w x [] s).pc < k+1 := by omega
    rw [Program.run, next _ lt]
    exact congrArg Nat.succ pc

theorem accepted (k w : ℕ) (x : Input) (t : ℕ) (late : k+1 ≤ t) :
    (code k).fetch ((code k).run w x [] t) = Instr.accept := by
  induction late with
  | refl =>
    unfold Program.fetch
    rw [prefix_run k w x _ le_rfl]
    unfold code
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
      List.length_replicate, Nat.sub_self]
    rfl
  | step _ ih =>
    rw [Program.run, ih]
    exact ih

theorem answers (k w : ℕ) (x : Input) (hk : 2 ≤ k) :
    (code k).fetch ((code k).run w x [] k) ≠ Instr.accept ∧
    (code k).fetch ((code k).run w x [] (2*k)) = Instr.accept := by
  constructor
  · have lt : ((code k).run w x [] k).pc < k+1 := by
      rw [prefix_run k w x k (by omega)]
      omega
    intro h
    rw [next _ lt] at h
    cases h
  · exact accepted k w x (2*k) (by omega)

end MemCode

theorem mem (k : ℕ) (hk : 2 ≤ k) :
    ∃ M : InMemory.Machine, (∀ r, InMemory.Instr.guess r ∉ M.program) ∧
      ∀ x : Input, M.after x [] k ≠ .accept ∧ M.after x [] (2*k) = .accept := by
  let M : InMemory.Machine := ⟨MemCode.code k, 0⟩
  refine ⟨M, ?_, fun x => MemCode.answers k ((M.factor+1)*(x.length.log2+1)) x hk⟩
  intro r
  simp [M, MemCode.code, List.mem_replicate]

#print axioms lib
#print axioms mem
end RamLinearTime.Clock165.Delay
