namespace RamLinearTime.Budget
open Complexity.WordRAM

def slow : Machine := ⟨List.replicate 255 (Instr.const 0 1) ++ [Instr.print 0], 0⟩

private def delayed (d : ℕ) : Program :=
  List.replicate d (Instr.const 0 1) ++ [Instr.print 0]

private theorem prefix_run (d w : ℕ) (z : List ℕ) (k : ℕ) (le : k ≤ d) :
    ((delayed d).run w z [] k).pc = k ∧
    ((delayed d).run w z [] k).output = [] ∧
    (0 < k → ((delayed d).run w z [] k).reg 0 = BitVec.ofNat w 1) := by
  induction k with
  | zero => exact ⟨rfl, rfl, fun h => (Nat.lt_irrefl _ h).elim⟩
  | succ k ih =>
    obtain ⟨pc,out,_⟩ := ih (by omega)
    have fetch : (delayed d)[k]? = some (Instr.const 0 1) := by
      unfold delayed
      rw [List.getElem?_append_left (by rw [List.length_replicate]; exact le)]
      exact List.getElem?_replicate_of_lt le
    simp [Program.run, pc, fetch, Instr.exec, Config.assign, out]

private theorem delayed_iff (d : ℕ) (hd : 0 < d) (w : ℕ) (pos : 0 < w)
    (z : List ℕ) (t : ℕ) : (delayed d).Outputs w z [] [1] t ↔ d + 1 ≤ t := by
  have len : (delayed d).length = d + 1 := by simp [delayed]
  constructor
  · intro h
    by_contra! lt
    have halted := h.1
    rw [len, (prefix_run d w z t (by omega)).1] at halted
    exact lt.not_ge halted
  · intro le
    obtain ⟨pc,out,reg⟩ := prefix_run d w z d le_rfl
    have one : (((delayed d).run w z [] d).reg 0).toNat = 1 := by
      rw [reg hd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow pos.ne')]
    have fetch : (delayed d)[d]? = some (Instr.print 0) := by
      unfold delayed
      rw [List.getElem?_append_right (by simp)]
      simp
    refine Program.Outputs.mono ?_ le
    unfold Program.Outputs
    rw [len]
    simp [Program.run, pc, fetch, Instr.exec, out, one]

theorem slow_iff (w : ℕ) (pos : 0 < w) (z : List ℕ) (t : ℕ) :
    slow.program.Outputs w z [] [1] t ↔ 256 ≤ t :=
  delayed_iff 255 (by decide) w pos z t

#print axioms slow_iff
end RamLinearTime.Budget
