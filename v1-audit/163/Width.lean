namespace AuditWidth
open Complexity.WordRAM

/-- Register 1 stays zero. The first packed word is the input length. -/
def detect : Program :=
  [.input 0 1, .store 1 0, .op .add 2 0 0, .op .less 3 2 0, .print 3]

def doubled (w n : Nat) : BitVec w := BitVec.ofNat w n + BitVec.ofNat w n

theorem answer {w n : Nat} (tail : List Nat) (hn : n < 2 ^ w) (pos : 0 < n) :
    detect.Outputs w (n :: tail) [] [if 2 ^ w ≤ n+n then 1 else 0] 5 := by
  refine ⟨by exact Nat.le_refl 5, ?_⟩
  change [(Op.eval .less (doubled w n) (BitVec.ofNat w n)).toNat] = _
  have val : (BitVec.ofNat w n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have db : (doubled w n).toNat = (n+n) % 2 ^ w := by
    rw [doubled, BitVec.toNat_add, val]
  have small : (doubled w n < BitVec.ofNat w n) ↔ 2 ^ w ≤ n+n := by
    rw [BitVec.lt_def, val, db]
    by_cases h : 2 ^ w ≤ n+n
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (show n+n-2^w < 2^w by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega : n+n < 2^w)]
      omega
  simp only [Op.eval, small]
  split
  · change [(BitVec.ofNat w 1).toNat] = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 1 < 2 ^ w by omega)]
  · rfl

theorem memory {w n : Nat} (tail : List Nat) (hn : n < 2 ^ w) (pos : 0 < n) :
    detect.UsesSpace w (n :: tail) [] 1 ∧ ¬ detect.UsesSpace w (n :: tail) [] 0 := by
  constructor
  · intro t i hi
    have ne : i ≠ 0 := by
      intro h
      subst i
      simp at hi
    have stay : ∀ u, 5 ≤ u → detect.run w (n :: tail) [] u = detect.run w (n :: tail) [] 5 := by
      intro u h
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      clear h
      induction k with
      | zero => rfl
      | succ k ih => rw [← Nat.add_assoc, Program.run, ih]; rfl
    by_cases h : 5 ≤ t
    · rw [stay t h]
      exact ite_eq_right ne
    · have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · exact ite_eq_right ne
      · exact ite_eq_right ne
      · exact ite_eq_right ne
  · intro h
    have z := h 2 0 (Nat.zero_le _)
    change (if (0 : BitVec w) = 0 then BitVec.ofNat w n else 0) = 0 at z
    have e := congrArg BitVec.toNat z
    simp [Nat.mod_eq_of_lt hn] at e
    omega

#print axioms answer
#print axioms memory
end AuditWidth

namespace AuditWidth
open SatTimeSpace SatTimeSpace.RAM
open scoped Classical

/-- The bit used on the entire length interval starting at 2^k. -/
noncomputable def extra (P : List Instruction) (z : List Bool) (k : ℕ) : ℕ :=
  if RAM.Answers P z true (2 ^ k) (2 ^ k) then 1 else 0

/-- At the left endpoint, the detector has a one-word run that the selected
program P cannot match even with the entire input length in time and space. -/
theorem mismatch (P : List Instruction) (z : List Bool) (k : ℕ) (hz : z.length = 2 ^ k) :
    let n := 2 ^ k
    let w := k + 1 + extra P z k
    let x := packed w z
    ∃ b : Bool, detect.Outputs w x [] [b.toNat] 5 ∧
      detect.UsesSpace w x [] 1 ∧ ¬detect.UsesSpace w x [] 0 ∧
      ∀ T s : ℕ, T ≤ n → s ≤ n → ¬ RAM.Answers P z b T s := by
  intro n w x
  have pos : (0 : ℕ) < 2 ^ k := Nat.pow_pos (by decide)
  have next : (2 : ℕ) ^ (k+1) = 2 ^ k + 2 ^ k := by rw [pow_succ, Nat.mul_two]
  have bound : n < 2 ^ w :=
    Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (by unfold w; omega)
  have head : ∃ tail, x = n :: tail := by
    unfold x packed
    rw [hz]
    exact ⟨_, rfl⟩
  obtain ⟨tail, first⟩ := head
  rw [first]
  have result := answer tail bound pos
  have space := memory tail bound pos
  by_cases yes : RAM.Answers P z true (2 ^ k) (2 ^ k)
  · have big : ¬2 ^ w ≤ n + n := by
      have hw : w = k + 1 + 1 := by simp [w, extra, yes]
      rw [hw, pow_succ, next]
      unfold n
      omega
    rw [ite_eq_right big] at result
    refine ⟨false, result, space.1, space.2, fun T s ht hs no => ?_⟩
    have conflict := yes.1.symm.trans (RAM.answers_mono no ht hs).1
    cases conflict
  · have small : 2 ^ w ≤ n + n := by
      have hw : w = k + 1 := by simp [w, extra, yes]
      rw [hw, next]
    rw [ite_eq_left small] at result
    exact ⟨true, result, space.1, space.2, fun T s ht hs h => yes (RAM.answers_mono h ht hs)⟩

#print axioms mismatch
end AuditWidth
