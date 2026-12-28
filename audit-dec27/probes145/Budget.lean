import Std

namespace Probes145

/-- A fixed tuple of capped trees wins on a of N inputs. The batch simulation
    covers all a^U jointly successful tuples by at most 2^E small circuits.
    Here best counts the successes of a best circuit on all N^U tuples. -/
theorem fixed_batch (N a best E U B : Nat) (nonempty : 0 < U)
    (cover : a^U ≤ 2^E * best) (overhead : E ≤ B*U)
    (hard : best * 2^(8*B*U) < N^U) : a * 2^(7*B) < N := by
  apply (Nat.pow_lt_pow_iff_left (Nat.ne_of_gt nonempty)).mp
  rw [Nat.mul_pow,← Nat.pow_mul]
  refine Nat.lt_of_le_of_lt ?_ hard
  calc
    _ ≤ (2^E * best) * 2^(7*B*U) := Nat.mul_le_mul_right _ cover
    _ = best * 2^(E+7*B*U) := by rw [Nat.mul_comm (2^E), Nat.mul_assoc, Nat.pow_add]
    _ ≤ best * 2^(8*B*U) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (by rw [Nat.mul_assoc, Nat.mul_assoc 8]; omega))

/-- The exact free-bit budget of the paper, with l = L^15 and 8*l*B = ν. -/
theorem free_bits (n ν l r B : Nat) (pos : 0 < l) (length : n < 6*ν)
    (budget : 13*l*r ≤ n) (block : ν = 8*l*B) : r ≤ 4*B := by
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm]
  rw [Nat.mul_assoc] at budget block
  omega

/-- Cost of the menu and the choices of the small error set. -/
theorem exceptional (N good strings masks B : Nat)
    (cover : good * 2^(7*B) ≤ strings * (masks * N))
    (menu : strings ≤ 2^(4*B)) (codes : masks ≤ 2^B) :
    good * 2^(2*B) ≤ N := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 2) (n := 5*B) (by decide))
  calc
    _ = good * 2^(7*B) := by rw [Nat.mul_left_comm, ← Nat.pow_add, show 5*B+2*B=7*B by omega]
    _ ≤ strings * (masks * N) := cover
    _ ≤ 2^(4*B) * (2^B * N) := Nat.mul_le_mul menu (Nat.mul_le_mul_right _ codes)
    _ = 2^(5*B) * N := by rw [← Nat.mul_assoc, ← Nat.pow_add, show 4*B+B=5*B by omega]

theorem restrict_event (N N' good good' B : Nat) (sub : good' ≤ good)
    (exceptional : good * 2^(2*B) ≤ N) (large : N ≤ N' * 2^B) :
    good' * 2^B ≤ N' := by
  have h := Nat.le_trans (Nat.mul_le_mul_right _ sub) (Nat.le_trans exceptional large)
  rw [show 2*B=B+B by omega, Nat.pow_add, ← Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by decide))

/-- A deterministic inequality on a single path table. Each bad entry
    is either wrong or takes more than a probes. -/
theorem work (xs : List Nat) (wrong : Nat) (a : Nat) (bad : Nat)
    (cover : bad ≤ wrong + xs.countP (fun p => decide (a < p))) :
    (a+1)*bad ≤ (a+1)*wrong + xs.sum := by
  have charge : (a+1)*xs.countP (fun p => decide (a < p)) ≤ xs.sum := by
    clear cover
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.sum_cons,List.countP_cons,Nat.mul_add]
      split
      · rename_i h
        have := of_decide_eq_true h
        rw [Nat.mul_one]
        omega
      · rw [Nat.mul_zero]
        omega
  have := Nat.mul_le_mul_left (a+1) cover
  rw [Nat.mul_add] at this
  omega

end Probes145

#print axioms Probes145.fixed_batch
#print axioms Probes145.free_bits
#print axioms Probes145.exceptional
#print axioms Probes145.restrict_event
#print axioms Probes145.work
