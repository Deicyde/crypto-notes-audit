import Core

/- Bounds for the filtered printer. The comparison at a single lift
uses the unfiltered lift of the same incoming listing. No claim about
filtering an already generated final listing is needed. -/
namespace Print173
open DepthHierarchy DepthHierarchy.Listing DepthHierarchy.Lift ProofSystems

theorem clause_count (q K : ℕ) (L : Listing ℕ) :
    (step q K L).2.length = (lifted q K L).2.length := by
  rw [step, lifted, length_renumber, length_renumber]

theorem length_step (q K : ℕ) (L : Listing ℕ) :
    L.2.length * K ≤ (step q K L).2.length :=
  (le_length_lifted q K L).trans_eq (clause_count q K L).symm

theorem weight_le (q K : ℕ) (L : Listing ℕ) :
    (step q K L).weight ≤ (lifted q K L).weight := by
  rw [step, lifted, weight_renumber, weight_renumber, weight, weight]
  exact Nat.succ_le_succ (Nat.add_le_add_right List.filter_sublist.length_le _)

theorem weight_step {q K : ℕ} (hq : q ≤ K) (hK : 9 ≤ K) (L : Listing ℕ) :
    (step q K L).weight ≤ L.weight * K ^ 6 :=
  (weight_le q K L).trans (weight_lifted hq hK L)

/-- Each generated row contains three literals even on arbitrary input.
In particular this count does not assume the correctness of the new names. -/
theorem triple {q K : ℕ} {L : Listing ℕ} {C : Word × ProofSystems.Clause Word}
    (h : C ∈ liftedClauses q K L) : C.2.length = 3 := by
  simp only [liftedClauses, List.mem_append, List.mem_flatMap, List.mem_map] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · obtain ⟨_, _, _, _, rfl⟩ := h
    rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := h
    simp only [somePartnerEntry, pieceAt]
    split
    · rfl
    · split <;> rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := h
    rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
    rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
    rfl
  · obtain ⟨_, _, _, _, rfl⟩ := h
    rfl

theorem step_size (q K : ℕ) (L : Listing ℕ) :
    (step q K L).toCNF.size = (step q K L).2.length * 3 := by
  have width : ∀ x ∈ (step q K L).2, x.2.length = 3 := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact (List.length_map _).trans (triple hc)
  rw [CNF.size, toCNF, List.map_map, List.map_congr_left
    (f := List.length ∘ Prod.snd) (g := fun _ => 3) width]
  simp

/- Adapted from the size estimates in Note 173, Numbering.lean. -/
section
variable {d k n : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
include hn hk hkn

theorem build_size (d : ℕ) : n ^ (d + 1) ≤ (build d k n).2.length ∧
    (build d k n).weight ≤ (height k n ^ 6) ^ (d + 1) := by
  obtain ⟨nine, low, le, -, -⟩ := parameters hn hk hkn
  induction d with
  | zero =>
    simp only [build, Function.iterate_zero, id, length_renumber, weight_renumber, zero_add, pow_one]
    exact ⟨low.trans (le_length_ordering _),
      (weight_ordering nine).trans ((Nat.pow_le_pow_left le 4).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))⟩
  | succ d ih =>
    rw [build_succ, pow_succ n, pow_succ (height k n ^ 6)]
    exact ⟨(Nat.mul_le_mul ih.1 (low.trans le)).trans (length_step _ _ _),
      (weight_step le (nine.trans le) _).trans (Nat.mul_le_mul_right _ ih.2)⟩

theorem build_weight {i : ℕ} (hi : i ≤ d) :
    (build i k n).weight ≤ (n ^ (d + 1)) ^ 192 :=
  calc (build i k n).weight ≤ (height k n ^ 6) ^ (i + 1) := (build_size hn hk hkn i).2
    _ ≤ ((n ^ 32) ^ 6) ^ (i + 1) := by gcongr; exact (parameters hn hk hkn).2.2.2.2
    _ ≤ (n ^ (d + 1)) ^ 192 := by simp only [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)

theorem output_size (d : ℕ) : n ^ (d + 1) ≤ (output d k n).toCNF.size ∧
    (output d k n).toCNF.size ≤ n ^ (386 * (d + 1)) := by
  obtain ⟨-, -, -, last, top⟩ := parameters hn hk hkn
  have wide : 10 * k ≤ 10 * (2 ^ 14 * k) * k := Nat.mul_le_mul_right k (by omega)
  have size : (output d k n).toCNF.size = (output d k n).2.length * 3 := step_size _ _ _
  rw [size]
  constructor
  · have le : (build d k n).2.length ≤ (output d k n).2.length :=
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (length_step _ _ _)
    have := (build_size hn hk hkn d).1
    omega
  · calc (output d k n).2.length * 3 ≤ (output d k n).weight * 2 ^ 2 := by rw [weight]; omega
      _ ≤ (build d k n).weight * rows k (2 ^ 14 * k) ^ 6 * n ^ 2 :=
        Nat.mul_le_mul (weight_step (by unfold rows; omega) (by unfold rows; omega) _) (Nat.pow_le_pow_left hn 2)
      _ ≤ (n ^ (d + 1)) ^ 192 * (n ^ 32) ^ 6 * n ^ 2 := by
        grw [build_weight hn hk hkn le_rfl, last, top]
      _ ≤ n ^ (386 * (d + 1)) := by
        simp only [← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)

end

#print axioms clause_count
#print axioms length_step
#print axioms weight_le
#print axioms weight_step
#print axioms triple
#print axioms step_size
#print axioms build_size
#print axioms build_weight
#print axioms output_size
end Print173
