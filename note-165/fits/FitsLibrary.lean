import RamLinearTime.Speedup

-- Adapted from note 165 at a9d52cd52f439085d5bcb306a8c318cd258878e9.
-- See assemble.py for every change to the statement and final proof.

namespace RamLinearTime

open Complexity.WordRAM

/-- Any cell may be read, and the length instruction returns the exact size.
This is an interface guarantee. No requirement to inspect all these cells is imposed. -/
def LibraryReads (w : ℕ) (z : List ℕ) : Prop :=
  (∀ c : Config w, (((Instr.length 0).exec z c).reg 0).toNat = z.length) ∧
  ∀ i, ∀ hi : i < z.length, ∃ a : BitVec w, a.toNat = i ∧
    ∀ c : Config w, c.reg 1 = a → (((Instr.input 0 1).exec z c).reg 0).toNat = z[i]

theorem library_reads {x : Input} {w t m : ℕ}
    (room : x.length + m + 3 < 2 ^ w) (timeFits : t < 2 ^ w) :
    ∀ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, LibraryReads w ([x.length, t] ++ x.entries ++ y ++ [u]) := by
  intro y hy u hu
  let z := [x.length, t] ++ x.entries ++ y ++ [u]
  have n : x.length < 2 ^ w := by omega
  have len : z.length < 2 ^ w := by
    rw [show z.length = x.length + m + 3 by simp [z, hy.1, Input.length]; omega]
    exact room
  have small : ∀ a ∈ z, a < 2 ^ w := by
    intro a ha
    simp only [z, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with (((h | h) | h) | h) | h
    · exact h.symm ▸ n
    · exact h.symm ▸ timeFits
    · exact Nat.lt_trans (x.small a h) n
    · exact hy.2 a h
    · exact h.symm ▸ hu
  constructor
  · intro c
    change (BitVec.ofNat w z.length).toNat = z.length
    exact Nat.mod_eq_of_lt len
  · intro i hi
    have addr : (BitVec.ofNat w i).toNat = i := Nat.mod_eq_of_lt (Nat.lt_trans hi len)
    refine ⟨BitVec.ofNat w i, addr, ?_⟩
    intro c hc
    change (BitVec.ofNat w (z.getD (c.reg 1).toNat 0)).toNat = z[i]'hi
    rw [hc, addr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact Nat.mod_eq_of_lt (small _ (List.getElem_mem hi))

def LibraryRoom (x : Input) (t m w : ℕ) : Prop :=
  x.length + m + 3 < 2 ^ w ∧ t < 2 ^ w ∧
  ∀ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, LibraryReads w ([x.length, t] ++ x.entries ++ y ++ [u])

def SpeedupWithRoom : Prop :=
  ∀ (M : Machine) (d : ℕ), ∃ (V : Machine) (C K : ℕ), 0 < C ∧ 0 < K ∧ ∀ (x : Input) (t : ℕ), x.length ≤ t → t ≤ x.length ^ d →
    let m := ⌈(C * t / logStar t : ℝ)⌉₊
    let w := V.wordLength x.entries
    let Says (y : List ℕ) (u answer : ℕ) := V.program.Outputs w ([x.length, t] ++ x.entries ++ y ++ [u]) [] [answer] (K * m)
    LibraryRoom x t m w ∧
    (∀ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, Says y u 1 ∨ Says y u 0) ∧
    (M.Outputs x.entries [1] t ↔ ∃ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, Says y u 1)

theorem speedup_with_room : SpeedupWithRoom := by
  intro M d
  obtain ⟨V⟩ := (follower M).nonempty_verifier
  -- The names of the tests and the words of an honest certificate are less than some `R = n ^ 2 ^ k`.
  obtain ⟨k, short⟩ := V.exists_power d
  obtain ⟨M', K, machine⟩ := V.exists_machine k
  refine ⟨M', V.C + 1, K * 5 + 1, Nat.succ_pos _, Nat.succ_pos _, fun x t lower upper => ?_⟩
  intro m w Says
  have two : 2 ≤ t := x.two_le.trans lower
  have long : (V.C + 1) * t ≤ m * logStar t := (certificateLength_le_iff two).1 le_rfl
  rw [Nat.add_one_mul] at long
  replace short := short x t m upper (certificateLength_le two)
  obtain ⟨word : _ ≤ 2 ^ w, tests⟩ := machine x
  generalize x.length ^ 2 ^ k = R at short word tests
  have answers {y u} (hy : y ∈ strings (2 ^ w) m) (hu : u < 2 ^ w) := (tests t m (by omega) y hy u hu).mono (t' := (K * 5 + 1) * m) <| by
    have := log2_le_of_le_mul_logStar (n := x.length) (m := m) x.two_le lower (by omega)
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right m (Nat.le_succ (K * 5)))
    exact (Nat.mul_le_mul_left K (by omega)).trans_eq (Nat.mul_assoc ..).symm
  have enough : x.length + m + 3 < 2 ^ w := by
    have slack : 0 < (t + 1) * (t + 1) := Nat.mul_pos t.succ_pos t.succ_pos
    omega
  have timeFits : t < 2 ^ w := by omega
  have fits : LibraryRoom x t m w := ⟨enough, timeFits, library_reads enough timeFits⟩
  refine ⟨fits, fun y hy u hu => outputs_one_or_zero (answers hy hu), fun accepts => ?_, fun ⟨y, hy, passes⟩ => ?_⟩
  · obtain ⟨y, ⟨length, small⟩, passes⟩ := V.exists_certificate (x := x) (m := m) two (by omega) accepts
    have hy : y ∈ strings (2 ^ w) m := ⟨length, fun a mem => (small a mem).trans_le (by omega)⟩
    have same : y.map (· % R) = y := map_mod_of_lt fun a mem => (small a mem).trans (by omega)
    exact ⟨y, hy, fun u hu => (outputs_one_iff (answers hy hu)).2 (same.symm ▸ passes _)⟩
  · refine V.accepts_of_tests (y := y.map (· % R)) fun u lt => ?_
    simpa only [Nat.mod_eq_of_lt (show u < R by omega)] using (outputs_one_iff (answers hy (by omega))).1 (passes u (by omega))

theorem SpeedupWithRoom.forget (h : SpeedupWithRoom) : Speedup := by
  intro M d
  obtain ⟨V, C, K, _, _, allInputs⟩ := h M d
  exact ⟨V, C, K, fun x t lo hi => (allInputs x t lo hi).2⟩

#print axioms library_reads
#print axioms speedup_with_room
#print axioms SpeedupWithRoom.forget

end RamLinearTime
