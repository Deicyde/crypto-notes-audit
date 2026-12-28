import SatTimeSpace.Encodings.DistinctVariables

/-! Compare the three ranges in Appendix B.1 with the formal variable-number ceiling.
The first printed name is a + 1. The number of input clauses is m, independently of a. -/
namespace SatTimeSpace.Audit
open ProofSystems (CNF)
open DistinctVariables

def row (a m : ℕ) (c : Clause) : ProofSystems.Clause ℕ :=
  [(copy a m c.1 0, true), (copy a m c.2.1 1, true), (copy a m c.2.2 2, true)]

def extra (a m k p q : ℕ) (s : Bool) : ProofSystems.Clause ℕ :=
  [(copy a m (false, k) p, false), (copy a m (true, k) q, false), (a + 6 * m, s)]

def checks (a m : ℕ) (s : Bool) : CNF ℕ :=
  (List.range m).flatMap fun k => (List.range 3).flatMap fun p =>
    (List.range 3).map fun q => extra a m k p q s

def printed (a m : ℕ) (φ : ℕ → Clause) : CNF ℕ :=
  (List.range m).map (fun k => row a m (φ k)) ++ checks a m true ++ checks a m false

variable {a b m la : ℕ} {φ : ℕ → Clause}

theorem allRows {P : ProofSystems.Clause ℕ → Prop} :
    (∀ C ∈ printed a m φ, P C) ↔ ∀ k < m, ∀ C ∈ block a m k (φ k), P C := by
  simp only [printed, List.forall_mem_append, checks, List.forall_mem_flatMap,
    List.forall_mem_map, List.mem_range, forall_mem_block, row, extra]
  constructor
  · rintro ⟨⟨h, t⟩, f⟩ k hk
    refine ⟨h k hk, fun p hp q hq s => ?_⟩
    cases s
    · exact f k hk p hp q hq
    · exact t k hk p hp q hq
  · intro h
    exact ⟨⟨fun k hk => (h k hk).1, fun k hk p hp q hq => (h k hk).2 p hp q hq true⟩,
      fun k hk p hp q hq => (h k hk).2 p hp q hq false⟩

theorem counts (hm : 0 < m) :
    numVariables (printed a m φ) = a + 6*m + 1 ∧ (printed a m φ).length = 19*m := by
  constructor
  · refine le_antisymm (numVariables_le.2 <| allRows.2 fun k _ C hC l hl =>
      Nat.lt_succ_of_le (variables_between hm C hC l hl).2) ?_
    have first := allRows.1 (numVariables_le.1 (le_refl (numVariables (printed a m φ)))) 0 hm
    exact (forall_mem_block.1 first).2 0 (by decide) 0 (by decide) true (a + 6*m, true) (by simp)
  · have size : ∀ s, (checks a m s).length = m * 9 := by
      intro s
      have len : ∀ k, ((List.range 3).flatMap fun p =>
          (List.range 3).map fun q => extra a m k p q s).length = 9 := fun _ => rfl
      simp [checks, len, List.map_const']
    rw [printed, List.length_append, List.length_append, List.length_map, List.length_range,
      size, size]
    omega

theorem admissible (hm : 0 < m) :
    IsThreeCNF (printed a m φ) ↔ a + 1 ≤ 13*m := by
  have h := counts (a := a) (φ := φ) hm
  constructor
  · intro ok
    have bound := ok.2
    omega
  · intro bound
    exact ⟨allRows.2 fun _ _ => three_distinct hm, by omega⟩

theorem move (b : ℕ) (sat : (printed a m φ).Satisfiable) :
    (printed b m φ).Satisfiable := by
  obtain ⟨v, hv⟩ := sat
  refine ⟨fun i => v (a + (i - b)), allRows.2 fun k hk => ?_⟩
  have h := forall_mem_block.1 (allRows.1 hv k hk)
  rw [forall_mem_block]
  simp only [ProofSystems.Clause.Holds, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, copy, Nat.add_sub_cancel_left] at h ⊢
  exact h

theorem equivalent (below : ∀ i, (φ i).Below la) :
    (printed a (2^la) φ).Satisfiable ↔ Satisfiable φ la := by
  have same : (printed (2^la) (2^la) φ).Satisfiable ↔
      (formula (2^la) (2^la) φ).Satisfiable := by
    unfold ProofSystems.CNF.Satisfiable ProofSystems.CNF.Holds
    apply exists_congr
    intro v
    rw [allRows, forall_mem_formula]
    exact forall_congr' fun k => forall_congr' fun hk => by rw [Nat.mod_eq_of_lt hk]
  exact ⟨fun h => of_satisfiable below le_rfl (same.mp (move _ h)),
    fun h => move _ (same.mpr (satisfiable_of below h))⟩

/-- Pick the previous power if the next one would exceed the ceiling. -/
def first (B m : ℕ) : ℕ :=
  let Q := B ^ Nat.log B (6*m)
  if Q * B ≤ 13*m then Q * B else Q

theorem band {B : ℕ} (hB : 2 ≤ B) (hm : 0 < m) :
    0 < first B m ∧ first B m ≤ 13*m ∧
    ∃ j : ℕ, first B m = B^j ∧ first B m + 6*m < B^(j+1) := by
  have lo : B^(Nat.log B (6*m)) ≤ 6*m := Nat.pow_log_le_self B (by omega)
  have hi : 6*m < B^(Nat.log B (6*m)) * B := by rw [← pow_succ]; exact Nat.lt_pow_succ_log_self hB _
  have pos : 0 < B^(Nat.log B (6*m)) := pow_pos (by omega) (Nat.log B (6*m))
  unfold first
  dsimp only
  split
  · have twice := Nat.mul_le_mul_left (B^(Nat.log B (6*m)) * B) hB
    refine ⟨by omega, by omega, (Nat.log B (6*m)) + 1, (pow_succ B (Nat.log B (6*m))).symm, ?_⟩
    rw [pow_succ, pow_succ]
    omega
  · refine ⟨pos, by omega, (Nat.log B (6*m)), rfl, ?_⟩
    rw [pow_succ]
    omega

theorem corrected {B : ℕ} (hB : 2 ≤ B) (below : ∀ i, (φ i).Below la) :
    let m := 2^la
    let ψ := printed (first B m - 1) m φ
    IsThreeCNF ψ ∧ (ψ.Satisfiable ↔ Satisfiable φ la) ∧
      ∃ j, ∀ C ∈ ψ, ∀ l ∈ C, Nat.log B (l.1 + 1) = j := by
  have hm := Nat.two_pow_pos la
  obtain ⟨pos, bound, j, ej, last⟩ := band hB hm
  refine ⟨(admissible hm).2 (by omega), equivalent below, j,
    allRows.2 fun k _ C hC l hl => ?_⟩
  have h := variables_between hm C hC l hl
  exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)

end SatTimeSpace.Audit
