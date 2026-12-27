import Energy

/-! For each coordinate, the ordered pairs with different symbols
and those with equal symbols partition the square. The second lemma
uses the summed distance bounds after clearing denominators. -/
namespace Fibers183.Distance
open Energy

theorem coordinate (counts : List Nat) (different : Nat)
    (partition : different + squares counts = counts.sum^2) :
    counts.length*different + counts.sum^2 ≤ counts.length*counts.sum^2 := by
  have h := Nat.add_le_add_left (cauchy counts) (counts.length*different)
  rwa [← Nat.mul_add, partition] at h

theorem bounded (t K E : Nat)
    (limits : t*(t-1)*K + t*t*E ≤ t*t*K) : t*E ≤ K := by
  cases t with
  | zero => simp
  | succ t =>
    rw [Nat.succ_sub_one, Nat.mul_assoc _ t K, Nat.mul_assoc _ (t+1) E,
        Nat.mul_assoc _ (t+1) K, ← Nat.mul_add] at limits
    have less := Nat.le_of_mul_le_mul_left limits (Nat.succ_pos t)
    rw [Nat.succ_mul t K] at less
    omega

#print axioms coordinate
#print axioms bounded
end Fibers183.Distance
