import Std

/-! Separate finite ingredients of the one-label argument in Endpoint.md. -/
namespace Weak187.Probes

/-- After all other labels and the tape are frozen, each successful
value through this edge is marked and occurs among the completions.
Multiple third vertices with the same target only loosen the bound. -/
theorem charge {A : Type} (alphabet targets : List A) (win mark : A → Bool)
    (distinct : alphabet.Nodup)
    (valid : ∀ a ∈ alphabet, win a → a ∈ targets ∧ mark a) :
    (alphabet.filter win).length ≤ (targets.filter mark).length := by
  apply (distinct.sublist List.filter_sublist).length_le_of_subset
  intro a ha
  obtain ⟨mem, won⟩ := List.mem_filter.mp ha
  exact List.mem_filter.mpr (valid a mem won)

/-- For a run, charge marks to the probes at each edge or membership in
the one reported triangle. The list of edges is enumerated once. -/
theorem marks {E : Type} (edges : List E) (times : E → Nat) (used : E → Bool) (d : Nat) :
    d * (edges.filter (fun e => decide (d ≤ times e) || used e)).length ≤
      (edges.map times).sum + d * (edges.filter used).length := by
  induction edges with
  | nil => simp
  | cons e edges ih =>
    by_cases h : d ≤ times e <;> cases u : used e <;>
      simp [h, u, Nat.mul_succ] <;> omega

/-- Number of subsets of D positions of size at most k. -/
def masks : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | D+1, k+1 => masks D (k+1) + masks D k

theorem weighted (D k : Nat) : masks D k * 32^D ≤ 33^D * 32^k := by
  induction D generalizing k with
  | zero => simpa [masks] using (Nat.pow_le_pow_right (n := 32) (by decide) (Nat.zero_le k))
  | succ D ih =>
    cases k with
    | zero => simpa [masks] using Nat.pow_le_pow_left (show 32 ≤ 33 by decide) (D+1)
    | succ k =>
      have a := ih (k+1)
      have b := ih k
      rw [Nat.pow_succ, ← Nat.mul_assoc] at a
      rw [masks, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.add_mul,
        ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_right_comm (33^D) 33]
      omega

/-- At k = floor(log₂ n / 24) ≥ 1, a label uses at most 144k bits.
Then the dimension budget B has B² ≤ n. -/
theorem dimension (D k n : Nat) (width : D ≤ 144*k) (size : 2^(24*k) ≤ n) :
    (masks D k)^2 ≤ n := by
  have main : masks D k ≤ (2^12)^k := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (show 0 < 32 by decide) (n := 144*k))
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le width
    calc
      masks D k * 32^(144*k) = masks D k * 32^D * 32^j := by
        rw [hj, Nat.pow_add, Nat.mul_assoc]
      _ ≤ (33^D * 32^k) * 33^j :=
        Nat.mul_le_mul (weighted D k) (Nat.pow_le_pow_left (by decide) _)
      _ = (33^144 * 32)^k := by
        rw [Nat.mul_pow, ← Nat.pow_mul, hj, Nat.pow_add, Nat.mul_right_comm]
      _ ≤ (2^12 * 32^144)^k :=
        Nat.pow_le_pow_left (by decide) _
      _ = (2^12)^k * 32^(144*k) := by rw [Nat.mul_pow, Nat.pow_mul 32]
  apply Nat.le_trans (Nat.pow_le_pow_left main 2)
  rw [← Nat.pow_mul, ← Nat.pow_mul, show 12*(k*2) = 24*k by omega]
  exact size

#print axioms charge
#print axioms marks
#print axioms weighted
#print axioms dimension

end Weak187.Probes
