namespace RamLinearTime.InMemory

/-! Charge the last instruction in the input machine and in the verifier. -/
namespace Charged

def relocate : Instr → Instr
  | .branchIfEq a b t => .branchIfEq a b (t+1)
  | .branchIfLess a b t => .branchIfLess a b (t+1)
  | i => i

def pad (p : Program) : Program := .branchIfEq 0 0 1 :: p.map relocate
def delayed (M : Machine) : Machine := ⟨pad M.program, M.factor⟩
def bump {w} (c : Config w) : Config w := {c with pc := c.pc+1}

theorem read {w} (p : Program) (c : Config w) :
    (pad p).fetch (bump c) = relocate (p.fetch c) := by
  simp only [Program.fetch, bump, pad, List.getD, List.getElem?_cons_succ, List.getElem?_map]
  cases p[c.pc]? <;> rfl

theorem execute {w} (c : Config w) (i : Instr) :
    (relocate i).exec (bump c) = bump (i.exec c) := by
  cases i <;> simp [relocate, bump, Instr.exec, Config.assign] <;> grind

theorem trace (p : Program) (w : ℕ) (x : Input) (t : ℕ) :
    (pad p).run w x [] (t+1) = bump (p.run w x [] t) := by
  induction t with
  | zero => simp [Program.run, Program.fetch, pad, List.getD, Instr.exec, bump]
  | succ t ih => rw [Program.run, ih, read, execute, ← Program.run]

theorem acceptance (M : Machine) (x : Input) (t : ℕ) (pos : 0 < t) :
    (delayed M).after x [] t = .accept ↔ M.after x [] (t-1) = .accept := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have good (j : Instr) : relocate j = .accept ↔ j = .accept := by cases j <;> simp [relocate]
  simp only [Machine.after, delayed, trace, read, good]
  rfl

theorem deterministic (M : Machine) (h : ∀ r, .guess r ∉ M.program) :
    ∀ r, .guess r ∉ (delayed M).program := by
  intro r bad
  simp only [delayed, pad, List.mem_cons, List.mem_map] at bad
  rcases bad with impossible | ⟨i, hi, eq⟩
  · cases impossible
  · cases i <;> simp [relocate] at eq
    subst_vars
    exact h _ hi

/-- The original accepts within t charged instructions iff the tests pass.
    The verifier reaches its last instruction after s steps and has time to execute it. -/
theorem speedupCounted (M : Machine) (d : ℕ) (h : ∀ r, .guess r ∉ M.program) :
    ∃ (V : Machine) (C K : ℕ), 1 ≤ C ∧ 1 ≤ K ∧ (∀ r, .guess r ∉ V.program) ∧
    ∀ (x : Input) (t : ℕ), x.length ≤ t → t ≤ x.length ^ d →
      let m := ⌈(C * t / logStar t : ℝ)⌉₊
      let w := (V.factor + 1) * (x.length.log2 + 1)
      x.length + t + m + (t + 1) * (t + 1) < 2 ^ w ∧
      ∃ s : ℕ, s+1 ≤ K*m ∧
        let after (y : List ℕ) (u : ℕ) := V.program.fetch (V.program.runOn w x [t, u] y s)
        (∀ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, after y u ∈ [.accept, .reject]) ∧
        (M.after x [] (t-1) = .accept ↔ ∃ y ∈ strings (2 ^ w) m, ∀ u < 2 ^ w, after y u = .accept) := by
  obtain ⟨V, C, K, hc, det, ok⟩ := wideInMemorySpeedup (delayed M) d (deterministic M h)
  refine ⟨V,C,K+1,hc,Nat.succ_pos _,det,fun x t lower upper => ?_⟩
  intro m w
  have ht : 2 ≤ t := x.two_le.trans lower
  have hm : 0 < m := by
    have le : C * t ≤ m * logStar t := (certificateLength_le_iff ht).1 le_rfl
    exact Nat.pos_of_mul_pos_right (lt_of_lt_of_le (Nat.mul_pos hc (by omega)) le)
  obtain ⟨wide, answers, accepts⟩ := ok x t lower upper
  exact ⟨wide,K*m,by rw [Nat.add_one_mul]; omega,answers,(acceptance M x t (by omega)).symm.trans accepts⟩

#print axioms speedupCounted
end Charged
end RamLinearTime.InMemory
