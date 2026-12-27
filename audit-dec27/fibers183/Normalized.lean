import Aggregate
import Digits

/-! Combine the digit estimate with the aggregate bound, canceling
the auxiliary integer scale. No assumption on the grid size or the
number of coordinates is needed. -/

namespace Fibers183

private theorem pow_swap (x d : Nat) : (x^d)^2 = (x^2)^d :=
  (Nat.pow_mul x d 2).symm.trans (Nat.pow_mul' x d 2)

/-- For one fixed pair of suffixes, the squared number of exceptions
is bounded by L*M times (267² q³ / 200²)^d, with denominators cleared.
The dummy digit has capacity zero, so its words cannot contribute. -/
theorem normalized_prefix_bound (q d L M : Nat) (u : List (Nat × Bool) → Nat)
    (small : ∀ s ∈ words (Digits.alphabet q) d, u s ≤ weight Prod.fst s ∧ u s ≤ L*M) :
    (((words (Digits.alphabet q) d).map u).sum * 200^d)^2 ≤
      L*M * (267^2 * q^3)^d := by
  let T := 10000*q + 1
  let U := ((words (Digits.alphabet q) d).map u).sum
  let S := Digits.S T q
  have big : 0 < T := Nat.succ_pos _
  have digit : (200*S)^2 ≤ 267^2 * T^2 * q^3 :=
    Digits.multiset_bound T q big (Nat.le_succ _)
  have agg : (U * T^d)^2 ≤ L*M * (S^d)^2 :=
    prefix_bound (Digits.alphabet q) d u Prod.fst (fun p => Digits.weight T p.1)
      L M T small (fun a _ => Digits.covers T a.1)
  apply Nat.le_of_mul_le_mul_right (c := (T^d)^2) _ (Nat.pow_pos (Nat.pow_pos big))
  calc
    (U * 200^d)^2 * (T^d)^2 = (U * T^d)^2 * (200^d)^2 := by
      rw [Nat.mul_pow U, Nat.mul_pow U]
      ac_rfl
    _ ≤ L*M * (S^d)^2 * (200^d)^2 := Nat.mul_le_mul_right _ agg
    _ = L*M * ((200*S)^2)^d := by
      rw [← pow_swap, Nat.mul_pow 200, Nat.mul_pow (200^d)]
      ac_rfl
    _ ≤ L*M * (267^2 * T^2 * q^3)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left digit d)
    _ = L*M * (267^2 * q^3)^d * (T^d)^2 := by
      rw [show 267^2 * T^2 * q^3 = 267^2 * q^3 * T^2 by ac_rfl,
        Nat.mul_pow (267^2 * q^3), pow_swap T, Nat.mul_assoc (L*M)]

#print axioms normalized_prefix_bound
end Fibers183
