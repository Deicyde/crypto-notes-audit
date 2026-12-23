import RamLinearTime.InMemory.Speedup

-- Adapted from note 165 at a9d52cd52f439085d5bcb306a8c318cd258878e9.
-- See assemble.py for every change to the statement and final proof.

namespace RamLinearTime

/-- Initial register contents and the ability to fetch every argument word. -/
def MemoryReads (p : InMemory.Program) (w : ℕ) (x : Input) (t u : ℕ) (y : List ℕ) : Prop :=
  let c := p.runOn w x [t, u] y 0
  (c.reg 0).toNat = x.length ∧ (c.reg 1).toNat = t ∧ (c.reg 2).toNat = u ∧
  ∀ i, ∀ hi : i < (x.entries ++ y).length, ∃ a : BitVec w, a.toNat = i ∧
    (c.mem a).toNat = (x.entries ++ y)[i]

theorem memory_reads (p : InMemory.Program) {x : Input} {w t m : ℕ}
    (room : x.length + m + 3 < 2 ^ w) (timeFits : t < 2 ^ w) :
    ∀ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, MemoryReads p w x t u y := by
  intro y hy u hu
  have n : x.length < 2 ^ w := by omega
  have len : (x.entries ++ y).length < 2 ^ w := by
    rw [List.length_append, hy.1]
    change x.length + m < 2 ^ w
    omega
  have small : ∀ a ∈ x.entries ++ y, a < 2 ^ w := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact Nat.lt_trans (x.small a h) n
    · exact hy.2 a h
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (BitVec.ofNat w x.length).toNat = x.length
    exact Nat.mod_eq_of_lt n
  · change (BitVec.ofNat w t).toNat = t
    exact Nat.mod_eq_of_lt timeFits
  · change (BitVec.ofNat w u).toNat = u
    exact Nat.mod_eq_of_lt hu
  · intro i hi
    have addr : (BitVec.ofNat w i).toNat = i := Nat.mod_eq_of_lt (Nat.lt_trans hi len)
    refine ⟨BitVec.ofNat w i, addr, ?_⟩
    change (BitVec.ofNat w ((x.entries ++ y).getD (BitVec.ofNat w i).toNat 0)).toNat =
      (x.entries ++ y)[i]
    rw [addr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact Nat.mod_eq_of_lt (small _ (List.getElem_mem hi))

def MemoryRoom (p : InMemory.Program) (x : Input) (t m w : ℕ) : Prop :=
  x.length + m + 3 < 2 ^ w ∧ t < 2 ^ w ∧
  ∀ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, MemoryReads p w x t u y

def InMemorySpeedupWithRoom : Prop :=
  ∀ (M : InMemory.Machine) (d : ℕ), (∀ r, .guess r ∉ M.program) → ∃ (V : InMemory.Machine) (C K : ℕ), 0 < C ∧ 0 < K ∧ (∀ r, .guess r ∉ V.program) ∧
    ∀ (x : Input) (t : ℕ), x.length ≤ t → t ≤ x.length ^ d →
      let m := ⌈(C * t / logStar t : ℝ)⌉₊
      let w := (V.factor + 1) * (x.length.log2 + 1)
      let after (y : List ℕ) (u : ℕ) := V.program.fetch (V.program.runOn w x [t, u] y (K * m))
      MemoryRoom V.program x t m w ∧
      (∀ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, after y u ∈ [.accept, .reject]) ∧
      (M.after x [] t = .accept ↔ ∃ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, after y u = .accept)

open InMemory in
theorem inMemorySpeedup_with_room : InMemorySpeedupWithRoom := by
  intro M d _
  obtain ⟨V⟩ := (InMemory.follower M).nonempty_verifier
  obtain ⟨k, short⟩ := V.exists_power d
  obtain ⟨M', K, deterministic, wide, machine⟩ := exists_verifier V (V.C + 1) (2 ^ k + 2)
  refine ⟨M', V.C + 1, K * 5 + 1, Nat.succ_pos _, Nat.succ_pos _, deterministic, fun x t lower upper => ?_⟩
  intro m w after
  have two : 2 ≤ t := x.two_le.trans lower
  have long : (V.C + 1) * t ≤ m * logStar t := (certificateLength_le_iff two).1 le_rfl
  rw [Nat.add_one_mul] at long
  replace short := short x t m upper (certificateLength_le two)
  have word : 2 ^ ((2 ^ k + 2) * (x.length.log2 + 1)) ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_right _ (by omega))
  have room : x.length ^ 2 ^ k * 4 ≤ 2 ^ ((2 ^ k + 2) * (x.length.log2 + 1)) := by
    rw [add_mul, pow_add, pow_mul']
    exact Nat.mul_le_mul (Nat.pow_le_pow_left Nat.lt_log2_self.le _) (Nat.pow_le_pow_right (n := 2) Nat.two_pos (show 2 ≤ _ by omega))
  replace machine := machine x t
  generalize 2 ^ ((2 ^ k + 2) * (x.length.log2 + 1)) = R, x.length ^ 2 ^ k = P at short word room machine
  have answers {y} (hy : y ∈ strings (2 ^ w) m) (u) :
      after y u = if verdict (V.Test x t (y.map (· % R)) (u % R)) = [1] then .accept else .reject := by
    refine machine u y hy.1 (by rw [hy.1]; omega) _ ?_
    have := log2_le_of_le_mul_logStar (n := x.length) (m := m) x.two_le lower (by omega)
    rw [hy.1]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right m (Nat.le_succ (K * 5)))
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left K (by omega)
  have accepts {y} (hy : y ∈ strings (2 ^ w) m) (u) : after y u = .accept ↔ V.Test x t (y.map (· % R)) (u % R) := by
    rw [answers hy]
    by_cases h : V.Test x t (y.map (· % R)) (u % R) <;> simp [verdict, h]
  have enough : x.length + m + 3 < 2 ^ w := by
    have slack : 0 < (t + 1) * (t + 1) := Nat.mul_pos t.succ_pos t.succ_pos
    omega
  have timeFits : t < 2 ^ w := by omega
  have fits : MemoryRoom M'.program x t m w := ⟨enough, timeFits, memory_reads _ enough timeFits⟩
  refine ⟨fits, fun y hy u _ => ?_, fun accepted => ?_, fun ⟨y, hy, passes⟩ => ?_⟩
  · rw [answers hy]
    split_ifs <;> simp
  · obtain ⟨y, ⟨length, small⟩, passes⟩ := V.exists_certificate (x := x) (m := m) two (by omega) accepted
    have hy : y ∈ strings (2 ^ w) m := ⟨length, fun a mem => (small a mem).trans_le (by omega)⟩
    have same : y.map (· % R) = y := map_mod_of_lt fun a mem => (small a mem).trans (by omega)
    exact ⟨y, hy, fun u _ => (accepts hy u).2 (same.symm ▸ passes _)⟩
  · refine V.accepts_of_tests (y := y.map (· % R)) fun u lt => ?_
    simpa only [Nat.mod_eq_of_lt (show u < R by omega)] using (accepts hy u).1 (passes u (by omega))

theorem InMemorySpeedupWithRoom.forget (h : InMemorySpeedupWithRoom) : InMemorySpeedup := by
  intro M d det
  obtain ⟨V, C, K, _, _, clean, allInputs⟩ := h M d det
  exact ⟨V, C, K, clean, fun x t lo hi => (allInputs x t lo hi).2⟩

#print axioms memory_reads
#print axioms inMemorySpeedup_with_room
#print axioms InMemorySpeedupWithRoom.forget

end RamLinearTime
